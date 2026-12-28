import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s29105 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 206161) (lf 16789597644836) (lf 3589)) (node (lf 61429410) (lf 14045667956808) (lf 61429410) (lf 61429410)) (node (lf 106063) (lf 16800812) (lf 106063) (lf 106063)) (node (lf 15195216429) (lf 8953353282838624) (lf 15195216429) (lf 15195216429))) (node (node (lf 27015844485) (lf 13420736819216) (lf 6486180168229936) (lf 27015844485)) (node (lf 7933291059) (lf 8737288508952592) (lf 7933291059) (lf 7933291059)) (node (lf 7895689420968080) (lf 17488066179116) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 16593130201264) (lf 15971289976900) (lf 16593130201264) (lf 16593130201264))) (node (node (lf 91795) (lf 26216519720) (lf 91795) (lf 91795)) (node (lf 16257413657) (lf 8950868644239376) (lf 16257413657) (lf 16257413657)) (node (lf 63059) (lf 16521157978164) (lf 63059) (lf 63059)) (node (lf 130811) (lf 8317823746088968) (lf 130811) (lf 130811))) (node (node (lf 15690632610948) (lf 51150900) (lf 15690632610948) (lf 15690632610948)) (node (lf 27038279) (lf 16513104904216) (lf 27038279) (lf 27038279)) (node (lf 64342693) (lf 14595931543616) (lf 64342693) (lf 64342693)) (node (lf 200999) (lf 31977430028) (lf 200999) (lf 200999)))) (node (node (node (lf 99979) (lf 217441) (lf 12254380581926) (lf 99979)) (node (lf 6589011471) (lf 17482170301516) (lf 6589011471) (lf 6589011471)) (node (lf 14321487285390) (lf 24442858540) (lf 14321487285390) (lf 14321487285390)) (node (lf 14925209135) (lf 28366102540) (lf 14925209135) (lf 14925209135))) (node (node (lf 44899979) (lf 19344949264) (lf 8601228238968880) (lf 44899979)) (node (lf 21181182798386) (lf 19342580752) (lf 21181182798386) (lf 21181182798386)) (node (lf 64334533) (lf 27669332014) (lf 64334533) (lf 64334533)) (node (lf 33484564181) (lf 13487288883208) (lf 33484564181) (lf 33484564181))) (node (node (lf 77459) (lf 26220194860) (lf 77459) (lf 77459)) (node (lf 11056284949046314) (lf 6415121007530008) (lf 11056284949046314) (lf 11056284949046314)) (node (lf 115297) (lf 17066889347126) (lf 115297) (lf 115297)) (node (lf 34290392767) (lf 13491046991884) (lf 34290392767) (lf 34290392767))) (node (node (lf 15829951136902) (lf 34134096948) (lf 15829951136902) (lf 15829951136902)) (node (lf 5911824443228325896) (lf 8458838260885528) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 119401) (lf 17484844941376) (lf 119401) (lf 119401)) (node (lf 212277) (lf 6204153822991396) (lf 212277) (lf 212277)))) (node (node (node (lf 69127) (lf 203117) (lf 8597104265027626) (lf 69127)) (node (lf 5444222897855681574) (lf 16522768597027) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 10891858449) (lf 26862452780) (lf 10891858449) (lf 10891858449)) (node (lf 17486886587598) (lf 28362997796) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 38084231) (lf 17064345530384) (lf 16241720875058) (lf 38084231)) (node (lf 25684176551) (lf 17061789067280) (lf 25684176551) (lf 25684176551)) (node (lf 108183) (lf 16522768597038) (lf 108183) (lf 108183)) (node (lf 65400503) (lf 6203875186985992) (lf 65400503) (lf 65400503))) (node (node (lf 14868143221896) (lf 30107549740) (lf 14868143221896) (lf 14868143221896)) (node (lf 66682550) (lf 17475181238296) (lf 66682550) (lf 66682550)) (node (lf 117443) (lf 28476211258) (lf 117443) (lf 117443)) (node (lf 206083) (lf 16240641856524) (lf 206083) (lf 206083))) (node (node (lf 14103628297) (lf 17479217511478) (lf 14103628297) (lf 14103628297)) (node (lf 8177644761352328) (lf 14178781255720) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 32407670441) (lf 8742243827507272) (lf 32407670441) (lf 32407670441)) (node (lf 217403) (lf 8315628480913444) (lf 217403) (lf 217403)))) (node (node (node (lf 5509489161) (lf 219513) (lf 12667234316330) (lf 5509489161)) (node (lf 15179471401) (lf 6414020422152208) (lf 15179471401) (lf 15179471401)) (node (lf 32401366729) (lf 17069842143276) (lf 32401366729) (lf 32401366729)) (node (lf 6633810031208865840) (lf 16383600024618) (lf 6633810031208865840) (lf 6633810031208865840))) (node (node (lf 21242381) (lf 21917368344) (lf 16383186361424) (lf 21242381)) (node (lf 7664855577) (lf 14175560040464) (lf 7664855577) (lf 7664855577)) (node (lf 59093717) (lf 27400372276) (lf 59093717) (lf 59093717)) (node (lf 6777679273082794040) (lf 8174887233413128) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 26147) (lf 26894700590) (lf 26147) (lf 26147)) (node (lf 11428729413) (lf 12527362665496) (lf 11428729413) (lf 11428729413)) (node (lf 27576901) (lf 17070110579770) (lf 27576901) (lf 27576901)) (node (lf 210195) (lf 13493731356684) (lf 210195) (lf 210195))) (node (node (lf 31317117577) (lf 34142485562) (lf 31317117577) (lf 31317117577)) (node (lf 14651005509) (lf 17477328732200) (lf 14651005509) (lf 14651005509)) (node (lf 8742248285049000) (lf 8953900354302028) (lf 8742248285049000) (lf 8742248285049000)) (node (lf 206151) (lf 12666429009956) (lf 206151) (lf 206151))))) (node (node (node (node (lf 4650039322884967428) (lf 218453) (lf 8315216432485414) (lf 4650039322884967428)) (node (lf 6588487205) (lf 16519560749128) (lf 6588487205) (lf 6588487205)) (node (lf 6020121941324106766) (lf 28476202028) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 62248653) (lf 14521856968712) (lf 62248653) (lf 62248653))) (node (node (lf 27022140041) (lf 19344940048) (lf 12255722759216) (lf 27022140041)) (node (lf 15450532403) (lf 19342579728) (lf 15450532403) (lf 15450532403)) (node (lf 43603) (lf 28476205102) (lf 43603) (lf 43603)) (node (lf 64349875) (lf 16246171031632) (lf 64349875) (lf 64349875))) (node (node (lf 78469) (lf 22591337512) (lf 78469) (lf 78469)) (node (lf 33468804777) (lf 7895887229528080) (lf 33468804777) (lf 33468804777)) (node (lf 63003) (lf 17072526508084) (lf 63003) (lf 63003)) (node (lf 66975467) (lf 8389841758244872) (lf 66975467) (lf 66975467))) (node (node (lf 7394316839) (lf 27691621428) (lf 7394316839) (lf 7394316839)) (node (lf 52792967) (lf 7261744967225368) (lf 52792967) (lf 52792967)) (node (lf 27577895) (lf 17482160576576) (lf 27577895) (lf 27577895)) (node (lf 197931) (lf 11289086674958) (lf 197931) (lf 197931)))) (node (node (node (lf 3412485) (lf 197987) (lf 12666697445414) (lf 3412485)) (node (lf 8468585999) (lf 15420862808142) (lf 8468585999) (lf 8468585999)) (node (lf 10892384841) (lf 14180660309036) (lf 10892384841) (lf 10892384841)) (node (lf 34288819947) (lf 31730751500) (lf 34288819947) (lf 34288819947))) (node (node (lf 10346570253) (lf 14038120564240) (lf 6908805221740594) (lf 10346570253)) (node (lf 8470687271) (lf 16512031153168) (lf 8470687271) (lf 8470687271)) (node (lf 61017) (lf 33317486638) (lf 61017) (lf 61017)) (node (lf 33484557013) (lf 7328125834763272) (lf 33484557013) (lf 33484557013))) (node (node (lf 48049799) (lf 42762284) (lf 48049799) (lf 48049799)) (node (lf 8740697655) (lf 20413175832) (lf 8740697655) (lf 8740697655)) (node (lf 59093200) (lf 8739767510407222) (lf 59093200) (lf 59093200)) (node (lf 17347441249) (lf 16377276024844) (lf 17347441249) (lf 17347441249))) (node (node (lf 5513169417) (lf 24470388790) (lf 5513169417) (lf 5513169417)) (node (lf 27030030985) (lf 8741137873420312) (lf 27030030985) (lf 27030030985)) (node (lf 16270021193) (lf 7262026287585352) (lf 16270021193) (lf 16270021193)) (node (lf 210231) (lf 7330053738222628) (lf 210231) (lf 210231)))) (node (node (node (lf 10231303) (lf 209263) (lf 7330604299346986) (lf 10231303)) (node (lf 6589012521) (lf 17072537792608) (lf 6589012521) (lf 6589012521)) (node (lf 15192072777) (lf 30089969708) (lf 15192072777) (lf 15192072777)) (node (lf 15195755089) (lf 14527770435622) (lf 15195755089) (lf 15195755089))) (node (node (lf 54337159) (lf 17474107508240) (lf 14318380818488) (lf 54337159)) (node (lf 25683650199) (lf 7471613176998928) (lf 25683650199) (lf 25683650199)) (node (lf 16934037458070) (lf 17486992433198) (lf 16934037458070) (lf 16934037458070)) (node (lf 66973367) (lf 8174200038640648) (lf 66973367) (lf 66973367))) (node (node (lf 76942) (lf 32263430188) (lf 76942) (lf 76942)) (node (lf 33849919) (lf 17062862806040) (lf 33849919) (lf 33849919)) (node (lf 118467) (lf 34124365882) (lf 118467) (lf 118467)) (node (lf 220075) (lf 12255702310924) (lf 220075) (lf 220075))) (node (node (lf 23800925861) (lf 27431573562) (lf 23800925861) (lf 23800925861)) (node (lf 20748875) (lf 17477328721960) (lf 20748875) (lf 20748875)) (node (lf 32407669449) (lf 7895482965728332) (lf 32407669449) (lf 32407669449)) (node (lf 211265) (lf 6908391025828900) (lf 211265) (lf 211265)))) (node (node (node (lf 4757210232804084740) (lf 213919) (lf 8317828309491754) (lf 4757210232804084740)) (node (lf 8737018385) (lf 7188076613873680) (lf 8737018385) (lf 8737018385)) (node (lf 32401366673) (lf 16520352668716) (lf 32401366673) (lf 32401366673)) (node (lf 32409246385) (lf 14524551819312) (lf 32409246385) (lf 32409246385))) (node (node (lf 23794622089) (lf 14178129583128) (lf 16799261321324) (lf 23794622089)) (node (lf 16257413687) (lf 17061789073424) (lf 16257413687) (lf 16257413687)) (node (lf 59093705) (lf 32241647668) (lf 59093705) (lf 59093705)) (node (lf 33484559033) (lf 6486174799520776) (lf 33484559033) (lf 33484559033))) (node (node (lf 91811) (lf 30107549742) (lf 91811) (lf 91811)) (node (lf 5840189336398889988) (lf 8949357889481752) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 28625445) (lf 16522768597050) (lf 28625445) (lf 28625445)) (node (lf 214297) (lf 16792278822924) (lf 214297) (lf 214297))) (node (node (lf 31321313929) (lf 27700010048) (lf 31321313929) (lf 31321313929)) (node (lf 14649952781) (lf 8739765631359016) (lf 14649952781) (lf 14649952781)) (node (lf 6525512327493358634) (lf 8951426721556558) (lf 6525512327493358634) (lf 6525512327493358634)) (node (lf 216393) (lf 8177090014781476) (lf 216393) (lf 216393))))) (node (node (node (node (lf 83589) (lf 217431) (lf 6486041387098150) (lf 83589)) (node (lf 14641550885) (lf 14183643782220) (lf 14641550885) (lf 14641550885)) (node (lf 32132931275) (lf 34124356652) (lf 32132931275) (lf 32132931275)) (node (lf 62245581) (lf 14527762571272) (lf 62245581) (lf 62245581))) (node (node (lf 7048438653193348) (lf 26210232336) (lf 8316179847344176) (lf 7048438653193348)) (node (lf 16654588003474) (lf 14175560030224) (lf 16654588003474) (lf 16654588003474)) (node (lf 108179) (lf 34124359726) (lf 108179) (lf 108179)) (node (lf 8813030826419378) (lf 16386402865235) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 77335) (lf 15419379335208) (lf 77335) (lf 77335)) (node (lf 33334586536) (lf 8459661820870672) (lf 33334586536) (lf 33334586536)) (node (lf 128715) (lf 15417615610934) (lf 128715) (lf 128715)) (node (lf 65661164) (lf 16785839548424) (lf 65661164) (lf 65661164))) (node (node (lf 5299825134215644166) (lf 30089963555) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 14112034373) (lf 8950594840072216) (lf 14112034373) (lf 14112034373)) (node (lf 64869095) (lf 17070110579776) (lf 64869095) (lf 64869095)) (node (lf 210223) (lf 6203878945082404) (lf 210223) (lf 210223)))) (node (node (node (lf 18094597) (lf 209251) (lf 16789866080294) (lf 18094597)) (node (lf 6319525391) (lf 17482447125582) (lf 6319525391) (lf 6319525391)) (node (lf 13040393801) (lf 17479207775276) (lf 13040393801) (lf 13040393801)) (node (lf 34288819919) (lf 14523474927652) (lf 34288819919) (lf 34288819919))) (node (node (lf 73231) (lf 14590444349456) (lf 8597655094587442) (lf 73231)) (node (lf 5588619561984091174) (lf 19342583824) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 60951) (lf 16520084232238) (lf 60951) (lf 60951)) (node (lf 33354359) (lf 6274106492733448) (lf 33354359) (lf 33354359))) (node (node (lf 9857679021583368) (lf 26894700588) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 17062723127) (lf 20417894424) (lf 17062723127) (lf 17062723127)) (node (lf 52837) (lf 8459666921144374) (lf 52837) (lf 52837)) (node (lf 17347428929) (lf 14315952294924) (lf 17347428929) (lf 17347428929))) (node (node (lf 7661178377) (lf 14592999467062) (lf 7661178377) (lf 7661178377)) (node (lf 31329718981) (lf 8953893374980120) (lf 31329718981) (lf 31329718981)) (node (lf 6489413298765219912) (lf 8950876160432200) (lf 6489413298765219912) (lf 6489413298765219912)) (node (lf 219447) (lf 8596691142857764) (lf 219447) (lf 219447)))) (node (node (node (lf 52236935) (lf 219505) (lf 8597241703982122) (lf 52236935)) (node (lf 8737021481) (lf 17074685276272) (lf 8737021481) (lf 8737021481)) (node (lf 6056784125626454032) (lf 14045636759596) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 15195230801) (lf 12667222519850) (lf 15195230801) (lf 15195230801))) (node (node (lf 4464141) (lf 26212325400) (lf 16242526181432) (lf 4464141)) (node (lf 25683644055) (lf 19344159760) (lf 25683644055) (lf 25683644055)) (node (lf 31765077) (lf 15417615608884) (lf 31765077) (lf 31765077)) (node (lf 17345867369) (lf 6485625043702792) (lf 17345867369) (lf 17345867369))) (node (node (lf 17052177) (lf 34142485548) (lf 17052177) (lf 17052177)) (node (lf 11267803901882416) (lf 13764315342872) (lf 11267803901882416) (lf 11267803901882416)) (node (lf 120483) (lf 16519547359290) (lf 120483) (lf 120483)) (node (lf 206089) (lf 16241447165964) (lf 206089) (lf 206089))) (node (node (lf 23800925833) (lf 30107549754) (lf 23800925833) (lf 23800925833)) (node (lf 54368971) (lf 15415736559656) (lf 54368971) (lf 54368971)) (node (lf 33483510441) (lf 8458845240207436) (lf 33483510441) (lf 33483510441)) (node (lf 219457) (lf 8597240898675748) (lf 219457) (lf 219457)))) (node (node (node (lf 4758337233298133510) (lf 215423) (lf 8389846321647658) (lf 4758337233298133510)) (node (lf 5478632320136138768) (lf 8736188997316624) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 32405562061) (lf 16521157978156) (lf 32405562061) (lf 32405562061)) (node (lf 32408720081) (lf 12668296261682) (lf 32408720081) (lf 32408720081))) (node (node (lf 23660403848) (lf 15419375140888) (lf 23660403848) (lf 23660403848)) (node (lf 8739121705) (lf 7895062595801104) (lf 8739121705) (lf 8739121705)) (node (lf 56988313) (lf 14595394670644) (lf 56988313) (lf 56988313)) (node (lf 17144231350456) (lf 12250354050056) (lf 17144231350456) (lf 17144231350456))) (node (node (lf 13569907237) (lf 33328787502) (lf 13569907237) (lf 13569907237)) (node (lf 30791801541) (lf 16513104901144) (lf 30791801541) (lf 30791801541)) (node (lf 62247653) (lf 14045636759616) (lf 62247653) (lf 62247653)) (node (lf 203041) (lf 16383181627404) (lf 203041) (lf 203041))) (node (node (lf 8175442375035016) (lf 30115938368) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 5984586550283110412) (lf 8459665042096168) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 62248619) (lf 8742244632813646) (lf 62248619) (lf 62248619)) (node (lf 216397) (lf 8319476771639332) (lf 216397) (lf 216397))))) (node (node (node (node (lf 83591) (lf 207763) (lf 6486178826052646) (lf 83591)) (node (lf 14642600461) (lf 15420594372684) (lf 14642600461) (lf 14642600461)) (node (lf 27836386959) (lf 27669325868) (lf 27836386959) (lf 27836386959)) (node (lf 17075330639) (lf 28355657736) (lf 17075330639) (lf 17075330639))) (node (node (lf 3938827) (lf 19344946192) (lf 8177091625394224) (lf 3938827)) (node (lf 15718443571) (lf 17061789063184) (lf 15718443571) (lf 15718443571)) (node (lf 11970670340647506) (lf 30089966638) (lf 11970670340647506) (lf 11970670340647506)) (node (lf 16271059509) (lf 32804503668) (lf 16271059509) (lf 16271059509))) (node (node (lf 40185491) (lf 42753068) (lf 40185491) (lf 40185491)) (node (lf 33334579352) (lf 8953342545420304) (lf 33334579352) (lf 33334579352)) (node (lf 24422989) (lf 14180660314166) (lf 24422989) (lf 24422989)) (node (lf 6886012574028577854) (lf 12116652214284) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 12529537205382) (lf 32255041588) (lf 12529537205382) (lf 12529537205382)) (node (lf 10890807817) (lf 8950869717981208) (lf 10890807817) (lf 10890807817)) (node (lf 62770855) (lf 17070915889216) (lf 62770855) (lf 62770855)) (node (lf 219439) (lf 8174203796737060) (lf 219439) (lf 219439)))) (node (node (node (lf 51712645) (lf 207209) (lf 7330466860392490) (lf 51712645)) (node (lf 8468057615) (lf 16521179750484) (lf 8468057615) (lf 8468057615)) (node (lf 13040393745) (lf 30089966636) (lf 13040393745) (lf 13040393745)) (node (lf 17487022118118) (lf 14527769911332) (lf 17487022118118) (lf 17487022118118))) (node (node (lf 9505146761387530) (lf 15412515341840) (lf 14317575512114) (lf 9505146761387530)) (node (lf 25684176563) (lf 14175560034320) (lf 25684176563) (lf 25684176563)) (node (lf 126681) (lf 17070110579758) (lf 126681) (lf 126681)) (node (lf 31247927) (lf 8174062599686152) (lf 31247927) (lf 31247927))) (node (node (lf 48575113) (lf 27700010028) (lf 48575113) (lf 48575113)) (node (lf 17062196783) (lf 14588952205336) (lf 17062196783) (lf 17062196783)) (node (lf 6381115388755739682) (lf 8953897401511990) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 17343758913) (lf 12667215434764) (lf 17343758913) (lf 17343758913))) (node (node (lf 6587435529) (lf 15419383005238) (lf 6587435529) (lf 6587435529)) (node (lf 31327621769) (lf 22563805224) (lf 31327621769) (lf 31327621769)) (node (lf 6489413298765205544) (lf 8740319682144328) (lf 6489413298765205544) (lf 6489413298765205544)) (node (lf 205113) (lf 6697147352768548) (lf 205113) (lf 205113)))) (node (node (node (lf 43855495) (lf 213369) (lf 8175441552633898) (lf 43855495)) (node (lf 15183667759) (lf 17488084270200) (lf 15183667759) (lf 15183667759)) (node (lf 30253883085) (lf 17069305270316) (lf 30253883085) (lf 30253883085)) (node (lf 17343763025) (lf 14526160865322) (lf 17343763025) (lf 17343763025))) (node (node (lf 12853775) (lf 12528862129176) (lf 16244136794180) (lf 12853775)) (node (lf 8668436843023510) (lf 16512031159312) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 25473561) (lf 27400369204) (lf 25473561) (lf 25473561)) (node (lf 17345860185) (lf 8385581150655496) (lf 17345860185) (lf 17345860185))) (node (node (lf 38671495184) (lf 42759214) (lf 38671495184) (lf 38671495184)) (node (lf 101059) (lf 15413589075992) (lf 101059) (lf 101059)) (node (lf 8530729332999330) (lf 16520084232250) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 206093) (lf 14317562913804) (lf 206093) (lf 206093))) (node (node (lf 23800924809) (lf 32263430202) (lf 23800924809) (lf 23800924809)) (node (lf 54367883) (lf 13766462832680) (lf 54367883) (lf 54367883)) (node (lf 8742248285587624) (lf 8741144852742220) (lf 8742248285587624) (lf 8742248285587624)) (node (lf 200005) (lf 8175440747327524) (lf 200005) (lf 200005)))) (node (node (node (lf 22722974343) (lf 203137) (lf 8601227433662506) (lf 22722974343)) (node (lf 63005352) (lf 11564216242192) (lf 63005352) (lf 63005352)) (node (lf 30253879953) (lf 17072526508076) (lf 30253879953) (lf 30253879953)) (node (lf 16593399697616) (lf 16795918985266) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 14317311564936) (lf 17068642594840) (lf 14317311564936) (lf 14317311564936)) (node (lf 16255314473) (lf 7473125005498384) (lf 16255314473) (lf 16255314473)) (node (lf 47691) (lf 15420568410164) (lf 47691) (lf 47691)) (node (lf 17143959761080) (lf 7331424369671176) (lf 17143959761080) (lf 17143959761080))) (node (node (lf 5263726380768838660) (lf 24470383668) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 8036632260609156) (lf 14039194304536) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64346853) (lf 16519547359296) (lf 64346853) (lf 64346853)) (node (lf 204069) (lf 31172120588) (lf 204069) (lf 204069))) (node (node (lf 14376787499) (lf 33337176128) (lf 14376787499) (lf 14376787499)) (node (lf 27971130564) (lf 8953345766645800) (lf 27971130564) (lf 27971130564)) (node (lf 65918635) (lf 8742245438120020) (lf 65918635) (lf 65918635)) (node (lf 216399) (lf 8390120394250276) (lf 216399) (lf 216399)))))) (node (node (node (node (node (lf 5637) (lf 211285) (lf 6204154091426854) (lf 5637)) (node (lf 31451858058) (lf 14183106911304) (lf 31451858058) (lf 31451858058)) (node (lf 14919441991) (lf 26862443564) (lf 14919441991) (lf 14919441991)) (node (lf 12814822679300140) (lf 8953903038656608) (lf 12814822679300140) (lf 12814822679300140))) (node (node (lf 27017941637) (lf 21915260944) (lf 7330605104653360) (lf 27017941637)) (node (lf 7395894803) (lf 19339434000) (lf 7395894803) (lf 7395894803)) (node (lf 8459670569719952) (lf 24441808942) (lf 8459670569719952) (lf 8459670569719952)) (node (lf 124531) (lf 16246167885892) (lf 124531) (lf 124531))) (node (node (lf 47001235) (lf 22591331368) (lf 47001235) (lf 47001235)) (node (lf 16255308313) (lf 7473262444452880) (lf 16255308313) (lf 16255308313)) (node (lf 42523) (lf 17070915889204) (lf 42523) (lf 42523)) (node (lf 128755) (lf 8388192490790920) (lf 128755) (lf 128755))) (node (node (lf 15690632610948) (lf 26886311988) (lf 15690632610948) (lf 15690632610948)) (node (lf 5876288089845695494) (lf 17062862815256) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 60132005) (lf 15420568410176) (lf 60132005) (lf 60132005)) (node (lf 202023) (lf 32782739468) (lf 202023) (lf 202023)))) (node (node (node (lf 83603) (lf 218465) (lf 7331016079339558) (lf 83603)) (node (lf 14911036971) (lf 17482178690124) (lf 14911036971) (lf 14911036971)) (node (lf 16383207115918) (lf 24444431404) (lf 16383207115918) (lf 16383207115918)) (node (lf 17074789935) (lf 28371355660) (lf 17074789935) (lf 17074789935))) (node (node (lf 53288587) (lf 26210238480) (lf 16241452439600) (lf 53288587)) (node (lf 21181182798372) (lf 19344153616) (lf 21181182798372) (lf 21181182798372)) (node (lf 16796599297220) (lf 28476211246) (lf 16796599297220) (lf 16796599297220)) (node (lf 64349909) (lf 14311925749768) (lf 64349909) (lf 64349909))) (node (node (lf 48049811) (lf 42759212) (lf 48049811) (lf 48049811)) (node (lf 11056284949046298) (lf 11565289984024) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 33866321) (lf 17479207780406) (lf 33866321) (lf 33866321)) (node (lf 34291182830) (lf 14315683858444) (lf 34291182830) (lf 34291182830))) (node (node (lf 86569) (lf 34142485556) (lf 86569) (lf 86569)) (node (lf 5912387943877872648) (lf 8740313239693336) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 16270021223) (lf 17074673999936) (lf 16270021223) (lf 16270021223)) (node (lf 214325) (lf 6274522567693348) (lf 214325) (lf 214325)))) (node (node (node (lf 3936775) (lf 197999) (lf 12117478498346) (lf 3936775)) (node (lf 5444222897855681550) (lf 16522781974624) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 15192072781) (lf 27400372268) (lf 15192072781) (lf 15192072781)) (node (lf 123505) (lf 14522670142502) (lf 123505) (lf 123505))) (node (node (lf 27821153927) (lf 17061789074960) (lf 16791476693042) (lf 27821153927)) (node (lf 25684176535) (lf 17474107500560) (lf 25684176535) (lf 25684176535)) (node (lf 126663) (lf 17072526508078) (lf 126663) (lf 126663)) (node (lf 66973427) (lf 6274243931687944) (lf 66973427) (lf 66973427))) (node (node (lf 15480339) (lf 30089971244) (lf 15480339) (lf 15480339)) (node (lf 8740696625) (lf 20414749720) (lf 8740696625) (lf 8740696625)) (node (lf 117411) (lf 30089969722) (lf 117411) (lf 117411)) (node (lf 208131) (lf 16378081334284) (lf 208131) (lf 208131))) (node (node (lf 7663276553) (lf 42762298) (lf 7663276553) (lf 7663276553)) (node (lf 8177645701663880) (lf 15415736555560) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 33481412265) (lf 8953350061613128) (lf 33481412265) (lf 33481412265)) (node (lf 220475) (lf 8597103459721252) (lf 220475) (lf 220475)))) (node (node (node (lf 9804456457) (lf 221561) (lf 13079551179818) (lf 9804456457)) (node (lf 8737020433) (lf 10464703033360) (lf 8737020433) (lf 8737020433)) (node (lf 28105872017) (lf 17482160576556) (lf 28105872017) (lf 28105872017)) (node (lf 6633810030940430384) (lf 16795916888106) (lf 6633810030940430384) (lf 6633810030940430384))) (node (node (lf 12853769) (lf 26212335640) (lf 16795503224912) (lf 12853769)) (node (lf 16255315509) (lf 14587878473744) (lf 16255315509) (lf 16255315509)) (node (lf 56994505) (lf 27669332020) (lf 56994505) (lf 56994505)) (node (lf 6777925770114281528) (lf 8315624722817032) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 84643) (lf 27431573550) (lf 84643) (lf 84643)) (node (lf 13578310213) (lf 7893826718952472) (lf 13578310213) (lf 13578310213)) (node (lf 27576869) (lf 15421642156090) (lf 27576869) (lf 27576869)) (node (lf 208151) (lf 14318368223244) (lf 208151) (lf 208151))) (node (node (lf 24876765833) (lf 26894700608) (lf 24876765833) (lf 24876765833)) (node (lf 10891856397) (lf 7895065817026600) (lf 10891856397) (lf 10891856397)) (node (lf 29153899) (lf 7895895551027278) (lf 29153899) (lf 29153899)) (node (lf 211273) (lf 7331840444631076) (lf 211273) (lf 211273))))) (node (node (node (node (lf 69253) (lf 221525) (lf 8596691411293222) (lf 69253)) (node (lf 6588487181) (lf 16519569137736) (lf 6588487181) (lf 6588487181)) (node (lf 6020685853485732878) (lf 30089960492) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 63298277) (lf 14522662278152) (lf 63298277) (lf 63298277))) (node (node (lf 27022144137) (lf 26210229264) (lf 6908804953305136) (lf 27022144137)) (node (lf 15450533427) (lf 19344152592) (lf 15450533427) (lf 15450533427)) (node (lf 109267) (lf 30089963566) (lf 109267) (lf 109267)) (node (lf 65924851) (lf 16383609986128) (lf 65924851) (lf 65924851))) (node (node (lf 109209) (lf 22591340584) (lf 109209) (lf 109209)) (node (lf 33468804761) (lf 8458837187143696) (lf 33468804761) (lf 33468804761)) (node (lf 6237280849675981850) (lf 17484844941364) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 128757) (lf 15961205821448) (lf 128757) (lf 128757))) (node (node (lf 7394315783) (lf 27700010036) (lf 7394315783) (lf 7394315783)) (node (lf 60661447) (lf 7472851201331224) (lf 60661447) (lf 60661447)) (node (lf 29150791) (lf 14596199980096) (lf 29150791) (lf 29150791)) (node (lf 199979) (lf 6485625849009166) (lf 199979) (lf 199979)))) (node (node (node (lf 9703941) (lf 200035) (lf 8177090283216934) (lf 9703941)) (node (lf 14914708015) (lf 16520374444110) (lf 14914708015) (lf 14914708015)) (node (lf 13040393805) (lf 15417615608876) (lf 13040393805) (lf 13040393805)) (node (lf 32409245391) (lf 55377932) (lf 32409245391) (lf 32409245391))) (node (node (lf 9432437527680004) (lf 14044983498768) (lf 7331017689952306) (lf 9432437527680004)) (node (lf 7395364375) (lf 17061789064208) (lf 7395364375) (lf 7395364375)) (node (lf 45591) (lf 34124365870) (lf 45591) (lf 45591)) (node (lf 64342741) (lf 5851894024521736) (lf 64342741) (lf 64342741))) (node (node (lf 78361) (lf 17596460) (lf 78361) (lf 78361)) (node (lf 8740697647) (lf 20414748696) (lf 8740697647) (lf 8740697647)) (node (lf 115416) (lf 7895480012938294) (lf 115416) (lf 115416)) (node (lf 17347441217) (lf 16789594458124) (lf 17347441217) (lf 17347441217))) (node (node (lf 14103629349) (lf 26220199990) (lf 14103629349) (lf 14103629349)) (node (lf 31327621831) (lf 8952244107526168) (lf 31327621831) (lf 31327621831)) (node (lf 16270021161) (lf 7473132521691208) (lf 16270021161) (lf 16270021161)) (node (lf 213303) (lf 8174478674646052) (lf 213303) (lf 213303)))) (node (node (node (lf 37556871) (lf 211313) (lf 8175029235770410) (lf 37556871)) (node (lf 8737021485) (lf 17072546181216) (lf 8737021485) (lf 8737021485)) (node (lf 13040390673) (lf 32241647660) (lf 13040390673) (lf 13040390673)) (node (lf 17343766097) (lf 28363522086) (lf 17343766097) (lf 17343766097))) (node (node (lf 14175577117830) (lf 17480957361168) (lf 8319479455993912) (lf 14175577117830)) (node (lf 33201942195) (lf 7893825645210640) (lf 33201942195) (lf 33201942195)) (node (lf 111193) (lf 17488066179118) (lf 111193) (lf 111193)) (node (lf 64868023) (lf 8385306272746504) (lf 64868023) (lf 64868023))) (node (node (lf 97430) (lf 33328787500) (lf 97430) (lf 97430)) (node (lf 17331155505) (lf 12527360043032) (lf 17331155505) (lf 17331155505)) (node (lf 118435) (lf 14045636759610) (lf 118435) (lf 118435)) (node (lf 222127) (lf 12668020744204) (lf 222127) (lf 222127))) (node (node (lf 24874667685) (lf 27700010042) (lf 24874667685) (lf 24874667685)) (node (lf 28088907) (lf 22562233384) (lf 28088907) (lf 28088907)) (node (lf 33481411241) (lf 8458432923343948) (lf 33481411241) (lf 33481411241)) (node (lf 213313) (lf 7330603494040612) (lf 213313) (lf 213313)))) (node (node (node (lf 4758336132710927364) (lf 210303) (lf 8388197054193706) (lf 4758336132710927364)) (node (lf 15183667753) (lf 7469551592681488) (lf 15183667753) (lf 15183667753)) (node (lf 30253882057) (lf 17070110579756) (lf 30253882057) (lf 30253882057)) (node (lf 32409244369) (lf 14527773057072) (lf 32409244369) (lf 32409244369))) (node (node (lf 28089589385) (lf 14182424550424) (lf 28089589385) (lf 28089589385)) (node (lf 7664849433) (lf 17474107506704) (lf 7664849433) (lf 7664849433)) (node (lf 65389273) (lf 33317486644) (lf 65389273) (lf 65389273)) (node (lf 33484550841) (lf 7330599735944200) (lf 33484550841) (lf 33484550841))) (node (node (lf 84517) (lf 30115938350) (lf 84517) (lf 84517)) (node (lf 28642218693) (lf 13764315345944) (lf 28642218693) (lf 28642218693)) (node (lf 30722629) (lf 17072526508090) (lf 30722629) (lf 30722629)) (node (lf 217369) (lf 24729645068) (lf 217369) (lf 217369))) (node (node (lf 6486041818646664) (lf 28496930880) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 5984586550283113540) (lf 7895478133890088) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62773995) (lf 8459670142369870) (lf 62773995) (lf 62773995)) (node (lf 211277) (lf 8317827504185380) (lf 211277) (lf 211277))))) (node (node (node (node (lf 99973) (lf 218455) (lf 7330466323521574) (lf 99973)) (node (lf 14641550861) (lf 14595952257100) (lf 14641550861) (lf 14641550861)) (node (lf 28105873039) (lf 15231020) (lf 28105873039) (lf 28105873039)) (node (lf 16524545476812) (lf 14311929716744) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 7048439726935172) (lf 12528860032016) (lf 8386548592046128) (lf 7048439726935172)) (node (lf 32527697042) (lf 14587878463504) (lf 32527697042) (lf 32527697042)) (node (lf 109141) (lf 24444431406) (lf 109141) (lf 109141)) (node (lf 125557) (lf 31193890920) (lf 125557) (lf 125557))) (node (node (lf 14430743) (lf 17065021599784) (lf 14430743) (lf 14430743)) (node (lf 33334586520) (lf 8741136799678480) (lf 33334586520) (lf 33334586520)) (node (lf 65643722) (lf 16517131433014) (lf 65643722) (lf 65643722)) (node (lf 130687) (lf 16236883745804) (lf 130687) (lf 130687))) (node (node (lf 5299825683971458054) (lf 30107549748) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 9816541705) (lf 7473126079240216) (lf 9816541705) (lf 9816541705)) (node (lf 61198023) (lf 17482429013056) (lf 61198023) (lf 61198023)) (node (lf 213295) (lf 6274247689784356) (lf 213295) (lf 213295)))) (node (node (node (lf 18106885) (lf 199017) (lf 6274935689863210) (lf 18106885)) (node (lf 14910510631) (lf 15421659725908) (lf 14910510631) (lf 14910510631)) (node (lf 15187877449) (lf 16806956) (lf 15187877449) (lf 15187877449)) (node (lf 34288293583) (lf 14523743364132) (lf 34288293583) (lf 34288293583))) (node (node (lf 10615529999) (lf 14594739316752) (lf 12668308058162) (lf 10615529999)) (node (lf 5588619561984091158) (lf 19344156688) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 6165082517612825622) (lf 17482160576558) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 31780407) (lf 6485212726839304) (lf 31780407) (lf 31780407))) (node (node (lf 40185481) (lf 27423184940) (lf 40185481) (lf 40185481)) (node (lf 17062723119) (lf 13764315338776) (lf 17062723119) (lf 17062723119)) (node (lf 54885) (lf 8741141899952182) (lf 54885) (lf 54885)) (node (lf 17345864289) (lf 16240104983564) (lf 17345864289) (lf 17345864289))) (node (node (lf 14107824679) (lf 14594749278262) (lf 14107824679) (lf 14107824679)) (node (lf 29178038921) (lf 22560659496) (lf 29178038921) (lf 29178038921)) (node (lf 6489413298765219880) (lf 7895482428857416) (lf 6489413298765219880) (lf 6489413298765219880)) (node (lf 220471) (lf 11704356328484) (lf 220471) (lf 220471)))) (node (node (node (lf 39657095) (lf 205173) (lf 12254917452842) (lf 39657095)) (node (lf 6589010449) (lf 17074693664880) (lf 6589010449) (lf 6589010449)) (node (lf 6056785156821784592) (lf 14183076237356) (lf 6056785156821784592) (lf 6056785156821784592)) (node (lf 15195230769) (lf 14524550246442) (lf 15195230769) (lf 15195230769))) (node (node (lf 6581132813) (lf 21917359128) (lf 16792281999416) (lf 6581132813)) (node (lf 33201942183) (lf 14038120559632) (lf 33201942183) (lf 33201942183)) (node (lf 23374361) (lf 16517131430964) (lf 23374361) (lf 23374361)) (node (lf 17345866345) (lf 6907837511914504) (lf 17345866345) (lf 17345866345))) (node (node (lf 25440785) (lf 42756142) (lf 25440785) (lf 25440785)) (node (lf 35395) (lf 14039194298392) (lf 35395) (lf 35395)) (node (lf 124611) (lf 17069305270330) (lf 124611) (lf 124611)) (node (lf 208137) (lf 16791205077004) (lf 208137) (lf 208137))) (node (node (lf 31319216807) (lf 30089971258) (lf 31319216807) (lf 31319216807)) (node (lf 61709003) (lf 17065010292776) (lf 61709003) (lf 61709003)) (node (lf 32407655081) (lf 8740320219015244) (lf 32407655081) (lf 32407655081)) (node (lf 220481) (lf 12254112146468) (lf 220481) (lf 220481)))) (node (node (node (lf 4758337233298133508) (lf 217471) (lf 8600952555753514) (lf 4758337233298133508)) (node (lf 5480322201191733288) (lf 8947295231422480) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 30253882001) (lf 17070915889196) (lf 30253882001) (lf 30253882001)) (node (lf 32408720049) (lf 14524552343602) (lf 32408720049) (lf 32408720049))) (node (node (lf 27955371144) (lf 16514591809560) (lf 27955371144) (lf 27955371144)) (node (lf 8739121689) (lf 8458012553416720) (lf 8739121689) (lf 8739121689)) (node (lf 65385113) (lf 15420031537204) (lf 65385113) (lf 65385113)) (node (lf 17144231342264) (lf 7331012052807688) (lf 17144231342264) (lf 17144231342264))) (node (node (lf 5262036981152760836) (lf 33337176110) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 8036632798268098) (lf 17062862812184) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 64344805) (lf 14183076237376) (lf 64344805) (lf 64344805)) (node (lf 198949) (lf 16795500060684) (lf 198949) (lf 198949))) (node (node (lf 7931189803) (lf 32255041600) (lf 7931189803) (lf 7931189803)) (node (lf 31864494795) (lf 8741140020903976) (lf 31864494795) (lf 31864494795)) (node (lf 65920747) (lf 8953350866919502) (lf 65920747) (lf 65920747)) (node (lf 210255) (lf 8389845516341284) (lf 210255) (lf 210255))))) (node (node (node (node (lf 99975) (lf 211297) (lf 7330603762476070) (lf 99975)) (node (lf 14641547789) (lf 16520097620044) (lf 14641547789) (lf 14641547789)) (node (lf 32132404879) (lf 30089963564) (lf 32132404879) (lf 32132404879)) (node (lf 17075330607) (lf 18287214088) (lf 17075330607) (lf 17075330607))) (node (node (lf 11278859) (lf 26210235408) (lf 8599304093605936) (lf 11278859)) (node (lf 15717393957) (lf 17474107496464) (lf 15717393957) (lf 15717393957)) (node (lf 11970669802988612) (lf 33317483566) (lf 11970669802988612) (lf 11970669802988612)) (node (lf 15729994293) (lf 11288257239048) (lf 15729994293) (lf 15729994293))) (node (node (lf 78487) (lf 51141676) (lf 78487) (lf 78487)) (node (lf 8471205403) (lf 8953892301238288) (lf 8471205403) (lf 8471205403)) (node (lf 49759) (lf 14592978747446) (lf 49759) (lf 49759)) (node (lf 6886012574026480702) (lf 12254091692044) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 15829951401634) (lf 32263430196) (lf 15829951401634) (lf 15829951401634)) (node (lf 14112033289) (lf 8458425944022040) (lf 14112033289) (lf 14112033289)) (node (lf 64868007) (lf 17483234322496) (lf 64868007) (lf 64868007)) (node (lf 220463) (lf 8314941286140964) (lf 220463) (lf 220463)))) (node (node (node (lf 84613) (lf 209257) (lf 8174891796815914) (lf 84613)) (node (lf 14914706983) (lf 17070935568468) (lf 14914706983) (lf 14914706983)) (node (lf 15187877393) (lf 32241644588) (lf 15187877393) (lf 15187877393)) (node (lf 16524813913294) (lf 16246159497252) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 9505146761387526) (lf 15419373043728) (lf 8600953629495346) (lf 9505146761387526)) (node (lf 24878343847) (lf 14587878467600) (lf 24878343847) (lf 24878343847)) (node (lf 111255) (lf 15421642156078) (lf 111255) (lf 111255)) (node (lf 65400563) (lf 8314800089090056) (lf 65400563) (lf 65400563))) (node (node (lf 56963721) (lf 28496930860) (lf 56963721) (lf 56963721)) (node (lf 17062194735) (lf 15413589071896) (lf 17062194735) (lf 17062194735)) (node (lf 118501) (lf 26862452794) (lf 118501) (lf 118501)) (node (lf 13519680637558880) (lf 13079533868044) (lf 13519680637558880) (lf 13519680637558880))) (node (node (lf 14105727525) (lf 16517144830006) (lf 14105727525) (lf 14105727525)) (node (lf 8177645701663940) (lf 22565378088) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 6489413298764681256) (lf 8459669337063496) (lf 6489413298764681256) (lf 6489413298764681256)) (node (lf 210235) (lf 6908253586874404) (lf 210235) (lf 210235)))) (node (node (node (lf 52252295) (lf 214393) (lf 8316179042037802) (lf 52252295)) (node (lf 15179472401) (lf 10464699363344) (lf 15179472401) (lf 15179472401)) (node (lf 32401366733) (lf 17481623703596) (lf 32401366733) (lf 32401366733)) (node (lf 17343762993) (lf 14527771484202) (lf 17343762993) (lf 17343762993))) (node (node (lf 4463113) (lf 13424765463576) (lf 16381575748676) (lf 4463113)) (node (lf 94777) (lf 17061789070352) (lf 94777) (lf 94777)) (node (lf 31765065) (lf 30089966644) (lf 31765065) (lf 31765065)) (node (lf 17345860153) (lf 11700598232072) (lf 17345860153) (lf 17345860153))) (node (node (lf 18979) (lf 51147822) (lf 18979) (lf 18979)) (node (lf 102083) (lf 16513104898072) (lf 102083) (lf 102083)) (node (lf 117349) (lf 17482160576570) (lf 117349) (lf 117349)) (node (lf 208141) (lf 16241715602444) (lf 208141) (lf 208141))) (node (node (lf 31319216805) (lf 33328787514) (lf 31319216805) (lf 31319216805)) (node (lf 61707915) (lf 15415736565800) (lf 61707915) (lf 61707915)) (node (lf 8460291869348008) (lf 8952251086848076) (lf 8460291869348008) (lf 8460291869348008)) (node (lf 202053) (lf 8316178236731428) (lf 202053) (lf 202053)))) (node (node (node (lf 27017941639) (lf 21915272720) (lf 16240647133226) (lf 27017941639)) (node (lf 63005328) (lf 7470651104317456) (lf 63005328) (lf 63005328)) (node (lf 32401363601) (lf 17484844941356) (lf 32401363601) (lf 32401363601)) (node (lf 16593399697584) (lf 28366667826) (lf 16593399697584) (lf 16593399697584))) (node (node (lf 27963499144) (lf 17476664491032) (lf 27963499144) (lf 27963499144)) (node (lf 16255314457) (lf 7895337473710096) (lf 16255314457) (lf 16255314457)) (node (lf 63069) (lf 17069842143284) (lf 63069) (lf 63069)) (node (lf 128635) (lf 7331836686534664) (lf 128635) (lf 128635))) (node (node (lf 5263726381305709572) (lf 42759220) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 8036632797480068) (lf 14176633782296) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 62245573) (lf 17069305270336) (lf 62245573) (lf 62245573)) (node (lf 207141) (lf 16386939738124) (lf 207141) (lf 207141))) (node (node (lf 5372024291182269986) (lf 34134096960) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 31730014922) (lf 13655084) (lf 31730014922) (lf 31730014922)) (node (lf 61707947) (lf 8953351672225876) (lf 61707947) (lf 61707947)) (node (lf 218447) (lf 8601226628356132) (lf 218447) (lf 218447)))))) (node (node (node (node (node (lf 5639) (lf 212309) (lf 6274522836128806) (lf 5639)) (node (lf 31451858058) (lf 14595423774792) (lf 31451858058) (lf 31451858058)) (node (lf 14919441935) (lf 27400363052) (lf 14919441935) (lf 14919441935)) (node (lf 12814616116631596) (lf 8953905186140272) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 22722978441) (lf 26210228240) (lf 8315767530480688) (lf 22722978441)) (node (lf 15449483827) (lf 19341006864) (lf 15449483827) (lf 15449483827)) (node (lf 8459670569717904) (lf 16803886) (lf 8459670569717904) (lf 8459670569717904)) (node (lf 30729779) (lf 28371386436) (lf 30729779) (lf 30729779))) (node (node (lf 78483) (lf 22591334440) (lf 78483) (lf 78483)) (node (lf 5624718865320142888) (lf 8739899849088016) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 63051) (lf 17483234322484) (lf 63051) (lf 63051)) (node (lf 128747) (lf 8599298724896776) (lf 128747) (lf 128747))) (node (node (lf 30644978820) (lf 26894700596) (lf 30644978820) (lf 30644978820)) (node (lf 54366919) (lf 17475181248536) (lf 54366919) (lf 54366919)) (node (lf 8601235784829092) (lf 16520084232256) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 207143) (lf 6274107298039822) (lf 207143) (lf 207143)))) (node (node (node (lf 99987) (lf 220075) (lf 8175441015762982) (lf 99987)) (node (lf 6589009423) (lf 14596229081166) (lf 6589009423) (lf 6589009423)) (node (lf 16383071587470) (lf 13768341875756) (lf 16383071587470) (lf 16383071587470)) (node (lf 6597710796861000750) (lf 28374507532) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 53302923) (lf 13763241608720) (lf 16378891394096) (lf 53302923)) (node (lf 93751) (lf 14587878464528) (lf 93751) (lf 93751)) (node (lf 48729) (lf 30089969710) (lf 48729) (lf 48729)) (node (lf 65399525) (lf 16236078438408) (lf 65399525) (lf 65399525))) (node (node (lf 77447) (lf 51147820) (lf 77447) (lf 77447)) (node (lf 11056284949042202) (lf 8455814603886616) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 6345578553394901072) (lf 7895067696074806) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 34291182782) (lf 15964957591564) (lf 34291182782) (lf 34291182782))) (node (node (lf 6587436581) (lf 24470385718) (lf 6587436581) (lf 6587436581)) (node (lf 5912387943877871624) (lf 8951419473799192) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 16270021221) (lf 17486992433216) (lf 16270021221) (lf 16270021221)) (node (lf 219445) (lf 6485628801799204) (lf 219445) (lf 219445)))) (node (node (node (lf 10228231) (lf 205711) (lf 6486179362923562) (lf 10228231)) (node (lf 5444222897855679502) (lf 16522768597059) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 13040392721) (lf 27669332012) (lf 13040392721) (lf 13040392721)) (node (lf 17343766125) (lf 14523475451942) (lf 17343766125) (lf 17343766125))) (node (node (lf 54338191) (lf 17068640497680) (lf 8317005554812984) (lf 54338191)) (node (lf 33201943223) (lf 12526287350800) (lf 33201943223) (lf 33201943223)) (node (lf 102039) (lf 17484844941358) (lf 102039) (lf 102039)) (node (lf 64874167) (lf 6485350165793800) (lf 64874167) (lf 64874167))) (node (node (lf 15480331) (lf 30115938348) (lf 15480331) (lf 15480331)) (node (lf 17331158585) (lf 20417895448) (lf 17331158585) (lf 17331158585)) (node (lf 120551) (lf 32241647674) (lf 120551) (lf 120551)) (node (lf 209815) (lf 16790399767564) (lf 209815) (lf 209815))) (node (node (lf 14105727497) (lf 51150906) (lf 14105727497) (lf 14105727497)) (node (lf 8177645701662856) (lf 16515252377640) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 31333388969) (lf 8953899817431112) (lf 31333388969) (lf 31333388969)) (node (lf 197951) (lf 12116673191972) (lf 197951) (lf 197951)))) (node (node (node (lf 9808650761) (lf 199555) (lf 8317003675764778) (lf 9808650761)) (node (lf 15183667757) (lf 10464704606224) (lf 15183667757) (lf 15183667757)) (node (lf 32405562063) (lf 14596199980076) (lf 32405562063) (lf 32405562063)) (node (lf 32409246441) (lf 28364570666) (lf 32409246441) (lf 32409246441))) (node (node (lf 21242377) (lf 13770107686936) (lf 16248968632424) (lf 21242377)) (node (lf 8739122729) (lf 15412515340304) (lf 8739122729) (lf 8739122729)) (node (lf 65385173) (lf 28476211252) (lf 65385173) (lf 65385173)) (node (lf 6777925769845846072) (lf 8385993467518984) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 85667) (lf 28496930862) (lf 85667) (lf 85667)) (node (lf 11427678725) (lf 8456776676568088) (lf 11427678725) (lf 11427678725)) (node (lf 30726757) (lf 16521157978170) (lf 30726757) (lf 30726757)) (node (lf 211225) (lf 15967641956364) (lf 211225) (lf 211225))) (node (node (lf 31321318057) (lf 27431573568) (lf 31321318057) (lf 31321318057)) (node (lf 14651005453) (lf 8739490753450024) (lf 14651005453) (lf 14651005453)) (node (lf 28628523) (lf 8458845508642894) (lf 28628523) (lf 28628523)) (node (lf 213321) (lf 8317002870458404) (lf 213321) (lf 213321))))) (node (node (node (node (lf 71301) (lf 210263) (lf 11704624763942) (lf 71301)) (node (lf 14642600491) (lf 17069324955720) (lf 14642600491) (lf 14642600491)) (node (lf 6020685853485730830) (lf 32241638444) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 32408718029) (lf 14526151952392) (lf 32408718029) (lf 32408718029))) (node (node (lf 5921439234722948) (lf 21915265040) (lf 7331017421516848) (lf 5921439234722948)) (node (lf 24474633362) (lf 13763241596944) (lf 24474633362) (lf 24474633362)) (node (lf 108227) (lf 32241641518) (lf 108227) (lf 108227)) (node (lf 64874163) (lf 16795926849616) (lf 64874163) (lf 64874163))) (node (node (lf 109189) (lf 26216529960) (lf 109189) (lf 109189)) (node (lf 33468797593) (lf 8740312165951504) (lf 33468797593) (lf 33468797593)) (node (lf 108235) (lf 17486992433204) (lf 108235) (lf 108235)) (node (lf 128749) (lf 16236083730440) (lf 128749) (lf 128749))) (node (node (lf 5298136284355380230) (lf 28496930868) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8106588688450694) (lf 8458013627158552) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 29150759) (lf 15420836846656) (lf 29150759) (lf 29150759)) (node (lf 203051) (lf 12251159356430) (lf 203051) (lf 203051)))) (node (node (node (lf 18092549) (lf 202083) (lf 8389845784776742) (lf 18092549)) (node (lf 14911036943) (lf 17070121873486) (lf 14911036943) (lf 14911036943)) (node (lf 15187877453) (lf 16517131430956) (lf 15187877453) (lf 15187877453)) (node (lf 34288819943) (lf 14522132745252) (lf 34288819943) (lf 34288819943))) (node (node (lf 9434636550935556) (lf 14175560042000) (lf 8175442626375730) (lf 9434636550935556)) (node (lf 15986353703) (lf 17474107497488) (lf 15986353703) (lf 15986353703)) (node (lf 60999) (lf 15420031537198) (lf 60999) (lf 60999)) (node (lf 17075377129684) (lf 5992631513925640) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 6565385) (lf 51150892) (lf 6565385) (lf 6565385)) (node (lf 17062723131) (lf 12527360038936) (lf 17062723131) (lf 17062723131)) (node (lf 115408) (lf 8739904949361718) (lf 115408) (lf 115408)) (node (lf 17347437153) (lf 22045280268) (lf 17347437153) (lf 17347437153))) (node (node (lf 6587436553) (lf 14180682603574) (lf 6587436553) (lf 6587436553)) (node (lf 31327621829) (lf 8742237385056280) (lf 31327621829) (lf 31327621829)) (node (lf 15194165801) (lf 7895344989902920) (lf 15194165801) (lf 15194165801)) (node (lf 214327) (lf 8315216164049956) (lf 214327) (lf 214327)))) (node (node (node (lf 39654023) (lf 216433) (lf 8315766725174314) (lf 39654023)) (node (lf 6589012497) (lf 17484854656096) (lf 6589012497) (lf 6589012497)) (node (lf 15187874321) (lf 33317486636) (lf 15187874321) (lf 15187874321)) (node (lf 17343766065) (lf 14523476500522) (lf 17343766065) (lf 17343766065))) (node (node (lf 74257) (lf 13422886408216) (lf 15967648272440) (lf 74257)) (node (lf 24608853655) (lf 8456775602826256) (lf 24608853655) (lf 24608853655)) (node (lf 25473621) (lf 24444431412) (lf 25473621) (lf 25473621)) (node (lf 8953906156129462) (lf 11425720323080) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 97422) (lf 33337176108) (lf 97422) (lf 97422)) (node (lf 33849913) (lf 20416325656) (lf 33849913) (lf 33849913)) (node (lf 124651) (lf 14183076237370) (lf 124651) (lf 124651)) (node (lf 198921) (lf 13080339177484) (lf 198921) (lf 198921))) (node (node (lf 31317118629) (lf 28496930874) (lf 31317118629) (lf 31317118629)) (node (lf 20223499) (lf 15415736556584) (lf 20223499) (lf 20223499)) (node (lf 31332864681) (lf 8951014136257612) (lf 31332864681) (lf 31332864681)) (node (lf 215361) (lf 8175028430464036) (lf 215361) (lf 215361)))) (node (node (node (lf 4758337232222555140) (lf 211867) (lf 8599303288299562) (lf 4758337232222555140)) (node (lf 15179469329) (lf 7891764060893200) (lf 15179469329) (lf 15179469329)) (node (lf 32401365705) (lf 17482429013036) (lf 32401365705) (lf 32401365705)) (node (lf 32409244337) (lf 15971284734000) (lf 32409244337) (lf 32409244337))) (node (node (lf 28097979023) (lf 14594741413912) (lf 28097979023) (lf 28097979023)) (node (lf 16255315497) (lf 7191375148781584) (lf 16255315497) (lf 16255315497)) (node (lf 59093657) (lf 34124365876) (lf 59093657) (lf 59093657)) (node (lf 33481405113) (lf 8175024672367624) (lf 33481405113) (lf 33481405113))) (node (node (lf 7125357093) (lf 32255041582) (lf 7125357093) (lf 7125357093)) (node (lf 30789702341) (lf 14176633779224) (lf 30789702341) (lf 30789702341)) (node (lf 30722597) (lf 17484844941370) (lf 30722597) (lf 30722597)) (node (lf 218393) (lf 26340263948) (lf 218393) (lf 218393))) (node (node (lf 8174891678910600) (lf 28505319488) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 5984022775292528652) (lf 8739903070313512) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 65919723) (lf 8741145121177678) (lf 65919723) (lf 65919723)) (node (lf 212301) (lf 8599302482993188) (lf 212301) (lf 212301))))) (node (node (node (node (lf 71303) (lf 221527) (lf 8174891259944998) (lf 71303)) (node (lf 6588484109) (lf 14595960645708) (lf 6588484109) (lf 6588484109)) (node (lf 32132931271) (lf 16803884) (lf 32132931271) (lf 32132931271)) (node (lf 122479) (lf 15971274248200) (lf 122479) (lf 122479))) (node (node (lf 7048439728771718) (lf 12526289710096) (lf 8597654826151984) (lf 7048439728771718)) (node (lf 16654588003474) (lf 15412515330064) (lf 16654588003474) (lf 16654588003474)) (node (lf 6128983214411523140) (lf 15417615608878) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 16271074869) (lf 31730761836) (lf 16271074869) (lf 16271074869))) (node (node (lf 14429703) (lf 17068646789160) (lf 14429703) (lf 14429703)) (node (lf 17067308306584) (lf 8952243033784336) (lf 17067308306584) (lf 17067308306584)) (node (lf 25475669) (lf 17066889344054) (lf 25475669) (lf 25475669)) (node (lf 17347436095) (lf 11429454825484) (lf 17347436095) (lf 17347436095))) (node (node (lf 5299825684776764422) (lf 30089971252) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 14112034313) (lf 8458288505067544) (lf 14112034313) (lf 14112034313)) (node (lf 61197991) (lf 15421642156096) (lf 61197991) (lf 61197991)) (node (lf 215343) (lf 6485353923890212) (lf 215343) (lf 215343)))) (node (node (node (lf 70277) (lf 201065) (lf 6486041923969066) (lf 70277)) (node (lf 8468059663) (lf 15421668114516) (lf 8468059663) (lf 8468059663)) (node (lf 10892382737) (lf 27400369196) (lf 10892382737) (lf 10892382737)) (node (lf 34288291535) (lf 14524548673572) (lf 34288291535) (lf 34288291535))) (node (node (lf 9502943711335430) (lf 15412515325456) (lf 13492941785138) (lf 9502943711335430)) (node (lf 5588619561984085014) (lf 13763241601040) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 111315) (lf 14596199980078) (lf 111315) (lf 111315)) (node (lf 31254071) (lf 6907425195051016) (lf 31254071) (lf 31254071))) (node (node (lf 48575127) (lf 27431573548) (lf 48575127) (lf 48575127)) (node (lf 8471211567) (lf 14039194294296) (lf 8471211567) (lf 8471211567)) (node (lf 54887) (lf 8742241411588150) (lf 54887) (lf 54887)) (node (lf 17345864257) (lf 12117457523724) (lf 17345864257) (lf 17345864257))) (node (node (lf 14103629321) (lf 15417633194038) (lf 14103629321) (lf 14103629321)) (node (lf 31325522569) (lf 22562232360) (lf 31325522569) (lf 31325522569)) (node (lf 6489131342348980264) (lf 8458432386473032) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 198969) (lf 6274934884556836) (lf 198969) (lf 198969)))) (node (node (node (lf 43851399) (lf 203659) (lf 6908804147998762) (lf 43851399)) (node (lf 15179472425) (lf 17487010528368) (lf 15179472425) (lf 15179472425)) (node (lf 6056785156821782544) (lf 15420031537196) (lf 6056785156821782544) (lf 6056785156821782544)) (node (lf 17343765073) (lf 12667225665578) (lf 17343765073) (lf 17343765073))) (node (node (lf 6581132809) (lf 26212326424) (lf 14319991431236) (lf 6581132809)) (node (lf 8668024526163094) (lf 14587878470672) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 25473609) (lf 17066889342004) (lf 25473609) (lf 25473609)) (node (lf 17345866297) (lf 7330049980126216) (lf 17345866297) (lf 17345866297))) (node (node (lf 25461273) (lf 51144750) (lf 25461273) (lf 25461273)) (node (lf 36419) (lf 14176633776152) (lf 36419) (lf 36419)) (node (lf 124579) (lf 14183613110330) (lf 124579) (lf 124579)) (node (lf 199949) (lf 23655899148) (lf 199949) (lf 199949))) (node (node (lf 31317118601) (lf 30115938362) (lf 31317118601) (lf 31317118601)) (node (lf 53843595) (lf 12529510149160) (lf 53843595) (lf 53843595)) (node (lf 33481396905) (lf 8951426453121100) (lf 33481396905) (lf 33481396905)) (node (lf 222127) (lf 6908803342692388) (lf 222127) (lf 222127)))) (node (node (node (lf 20573393543) (lf 219519) (lf 15965769224234) (lf 20573393543)) (node (lf 32392958609) (lf 11564210999312) (lf 32392958609) (lf 32392958609)) (node (lf 32401365649) (lf 17483234322476) (lf 32401365649) (lf 32401365649)) (node (lf 32408707761) (lf 14527773581362) (lf 32408707761) (lf 32408707761))) (node (node (lf 14317311564936) (lf 16518886776856) (lf 14317311564936) (lf 14317311564936)) (node (lf 16257413685) (lf 8739487532224528) (lf 16257413685) (lf 16257413685)) (node (lf 8741146621743256) (lf 17069305270324) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 8777846451450040) (lf 8316174478635016) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 5263726381306497570) (lf 34134096942) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 7473132551373956) (lf 17475181245464) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 61196997) (lf 14595394670656) (lf 61196997) (lf 61196997)) (node (lf 199973) (lf 16248963387404) (lf 199973) (lf 199973))) (node (node (lf 6320051723) (lf 32263430208) (lf 6320051723) (lf 6320051723)) (node (lf 31863445189) (lf 8952246255009832) (lf 31863445189) (lf 31863445189)) (node (lf 62772939) (lf 8953900622737486) (lf 62772939) (lf 62772939)) (node (lf 213327) (lf 8600951750447140) (lf 213327) (lf 213327))))) (node (node (node (node (lf 75403) (lf 213345) (lf 8175028698899494) (lf 75403)) (node (lf 6589011495) (lf 16520106008652) (lf 6589011495) (lf 6589011495)) (node (lf 32132402831) (lf 32241641516) (lf 32132402831) (lf 32132402831)) (node (lf 15195741743) (lf 28362950668) (lf 15195741743) (lf 15195741743))) (node (node (lf 11279883) (lf 19344147984) (lf 14317307076656) (lf 11279883)) (node (lf 15718443557) (lf 19341007888) (lf 15718443557) (lf 15718443557)) (node (lf 56994501) (lf 26862452782) (lf 56994501) (lf 56994501)) (node (lf 13096848487663668) (lf 11700575672328) (lf 13096848487663668) (lf 13096848487663668))) (node (node (lf 40185479) (lf 42756140) (lf 40185479) (lf 40185479)) (node (lf 16525325867) (lf 11565284741144) (lf 16525325867) (lf 16525325867)) (node (lf 48719) (lf 15417615614006) (lf 48719) (lf 48719)) (node (lf 6886012573489609790) (lf 12666410125324) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 15828072088710) (lf 33328787508) (lf 15828072088710) (lf 15828072088710)) (node (lf 14114132489) (lf 8739900922829848) (lf 14114132489) (lf 14114132489)) (node (lf 60657319) (lf 16522768597056) (lf 60657319) (lf 60657319)) (node (lf 201009) (lf 8385310030842916) (lf 201009) (lf 201009)))) (node (node (node (lf 100997) (lf 221547) (lf 8315629286219818) (lf 100997)) (node (lf 14910508559) (lf 17483244043348) (lf 14910508559) (lf 14910508559)) (node (lf 13040392777) (lf 33317483564) (lf 13040392777) (lf 13040392777)) (node (lf 17487022118094) (lf 16383598451748) (lf 17487022118094) (lf 17487022118094))) (node (node (lf 38084235) (lf 16512031163920) (lf 15966842966066) (lf 38084235)) (node (lf 24878343831) (lf 15412515334160) (lf 24878343831) (lf 24878343831)) (node (lf 108231) (lf 16521157978158) (lf 108231) (lf 108231)) (node (lf 66974455) (lf 8385168833792008) (lf 66974455) (lf 66974455))) (node (node (lf 56980121) (lf 28505319468) (lf 56980121) (lf 56980121)) (node (lf 11197297584794670) (lf 16513104893976) (lf 11197297584794670) (lf 11197297584794670)) (node (lf 120549) (lf 27400372282) (lf 120549) (lf 120549)) (node (lf 197891) (lf 14316489167884) (lf 197891) (lf 197891))) (node (node (lf 7661177353) (lf 16518894641206) (lf 7661177353) (lf 7661177353)) (node (lf 7614145052117128) (lf 13766462822440) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 33483510503) (lf 8741144315871304) (lf 33483510503) (lf 33483510503)) (node (lf 212283) (lf 7330466055086116) (lf 212283) (lf 212283)))) (node (node (node (lf 70153) (lf 215971) (lf 8386547786739754) (lf 70153)) (node (lf 8737020457) (lf 10464699887632) (lf 8737020457) (lf 8737020457)) (node (lf 28105874065) (lf 15420568410156) (lf 28105874065) (lf 28105874065)) (node (lf 6633810031209926736) (lf 15971283161130) (lf 6633810031209926736) (lf 6633810031209926736))) (node (node (lf 10876099081) (lf 21917365272) (lf 16793892612164) (lf 10876099081)) (node (lf 8739122741) (lf 13763241607184) (lf 8739122741) (lf 8739122741)) (node (lf 23368217) (lf 32241644596) (lf 23368217) (lf 23368217)) (node (lf 6777925770117435448) (lf 6486037360566280) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 20003) (lf 42762286) (lf 20003) (lf 20003)) (node (lf 104131) (lf 17062862809112) (lf 104131) (lf 104131)) (node (lf 28627557) (lf 15420836846650) (lf 28627557) (lf 28627557)) (node (lf 203023) (lf 16791473513484) (lf 203023) (lf 203023))) (node (node (lf 24874666633) (lf 33337176122) (lf 24874666633) (lf 24874666633)) (node (lf 8247326714725514) (lf 16515252387880) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 8741766846058664) (lf 8742244364378188) (lf 8741766846058664) (lf 8741766846058664)) (node (lf 206149) (lf 8386546981433380) (lf 206149) (lf 206149)))) (node (node (node (lf 27022135943) (lf 11221713563664) (lf 16378086087722) (lf 27022135943)) (node (lf 32258740368) (lf 7892863572529168) (lf 32258740368) (lf 32258740368)) (node (lf 32405562001) (lf 17074673999916) (lf 32405562001) (lf 32405562001)) (node (lf 8495820645179568) (lf 16795920558136) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 9646159667145747) (lf 17480959458328) (lf 9646159667145747) (lf 9646159667145747)) (node (lf 8739115545) (lf 8458287431325712) (lf 8739115545) (lf 8739115545)) (node (lf 47643) (lf 15420836846644) (lf 47643) (lf 47643)) (node (lf 33355323) (lf 8176261622958088) (lf 33355323) (lf 33355323))) (node (node (lf 22591915140) (lf 51147828) (lf 22591915140) (lf 22591915140)) (node (lf 101959) (lf 14588952215576) (lf 101959) (lf 101959)) (node (lf 62245541) (lf 17481623703616) (lf 62245541) (lf 62245541)) (node (lf 208165) (lf 16799258171404) (lf 208165) (lf 208165))) (node (node (lf 5372023466279846922) (lf 34142485568) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 31729226948) (lf 24441805868) (lf 31729226948) (lf 31729226948)) (node (lf 8812479994762410) (lf 8953901428043860) (lf 8812479994762410) (lf 8812479994762410)) (node (lf 221519) (lf 16239841826852) (lf 221519) (lf 221519)))))) (node (node (node (node (node (lf 34315) (lf 217429) (lf 6485629070234662) (lf 34315)) (node (lf 31451858058) (lf 15420057501768) (lf 31451858058) (lf 31451858058)) (node (lf 6020685853485732934) (lf 27669322796) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 63298283) (lf 28355598344) (lf 63298283) (lf 63298283))) (node (node (lf 27017945737) (lf 21915261968) (lf 8597242509288496) (lf 27017945737)) (node (lf 7932765715) (lf 12526286297104) (lf 7932765715) (lf 7932765715)) (node (lf 8459670569193616) (lf 27669325870) (lf 8459670569193616) (lf 8459670569193616)) (node (lf 64875251) (lf 15971293122640) (lf 64875251) (lf 64875251))) (node (node (lf 109203) (lf 12529536101416) (lf 109203) (lf 109203)) (node (lf 24878338713) (lf 8951006083193872) (lf 24878338713) (lf 24878338713)) (node (lf 38427) (lf 16522768597044) (lf 38427) (lf 38427)) (node (lf 66975475) (lf 14311938367496) (lf 66975475) (lf 66975475))) (node (node (lf 85543) (lf 27423184948) (lf 85543) (lf 85543)) (node (lf 60658375) (lf 7191376222523416) (lf 60658375) (lf 60658375)) (node (lf 29151847) (lf 17069842143296) (lf 29151847) (lf 29151847)) (node (lf 208167) (lf 6485213532145678) (lf 208167) (lf 208167)))) (node (node (node (lf 6836920372497540) (lf 221537) (lf 8316178505166886) (lf 6836920372497540)) (node (lf 14911036967) (lf 15420854419534) (lf 14911036967) (lf 14911036967)) (node (lf 107089) (lf 14043220831276) (lf 107089) (lf 107089)) (node (lf 6597218146260130862) (lf 31193878540) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 27156618379) (lf 13770105589776) (lf 16791208257584) (lf 27156618379)) (node (lf 7664854567) (lf 15412515331088) (lf 7664854567) (lf 7664854567)) (node (lf 45639) (lf 32241647662) (lf 45639) (lf 45639)) (node (lf 65399509) (lf 18287171592) (lf 65399509) (lf 65399509))) (node (node (lf 93847) (lf 16799779) (lf 93847) (lf 93847)) (node (lf 97855) (lf 8737289582694424) (lf 97855) (lf 97855)) (node (lf 59093200) (lf 8739492632498230) (lf 59093200) (lf 59093200)) (node (lf 17347441265) (lf 16239836547084) (lf 17347441265) (lf 17347441265))) (node (node (lf 7661178405) (lf 26220196918) (lf 7661178405) (lf 7661178405)) (node (lf 31325523653) (lf 8459662894612504) (lf 31325523653) (lf 31325523653)) (node (lf 15194180169) (lf 17488066179136) (lf 15194180169) (lf 15194180169)) (node (lf 220469) (lf 6696735035905060) (lf 220469) (lf 220469)))) (node (node (node (lf 18616839) (lf 207215) (lf 6697285597029418) (lf 18616839)) (node (lf 90673) (lf 16522790363232) (lf 90673) (lf 90673)) (node (lf 15187876369) (lf 28476211244) (lf 15187876369) (lf 15187876369)) (node (lf 15195757105) (lf 14524549197862) (lf 15195757105) (lf 15195757105))) (node (node (lf 54337163) (lf 17476662393872) (lf 8177092699136056) (lf 54337163)) (node (lf 25683650215) (lf 12526288923664) (lf 25683650215) (lf 25683650215)) (node (lf 126615) (lf 17074673999918) (lf 126615) (lf 126615)) (node (lf 66973415) (lf 7329775102217224) (lf 66973415) (lf 66973415))) (node (node (lf 50146959) (lf 32255041580) (lf 50146959) (lf 50146959)) (node (lf 17071665) (lf 16513104895000) (lf 17071665) (lf 17071665)) (node (lf 124647) (lf 33317486650) (lf 124647) (lf 124647)) (node (lf 218023) (lf 22850589708) (lf 218023) (lf 218023))) (node (node (lf 14107824649) (lf 26894700602) (lf 14107824649) (lf 14107824649)) (node (lf 104011) (lf 17065010288680) (lf 104011) (lf 104011)) (node (lf 33483510501) (lf 7473270497516620) (lf 33483510501) (lf 33483510501)) (node (lf 209815) (lf 6486178557617188) (lf 209815) (lf 209815)))) (node (node (node (lf 9808654857) (lf 201607) (lf 13491868043306) (lf 9808654857)) (node (lf 15179471377) (lf 7047339124469776) (lf 15179471377) (lf 15179471377)) (node (lf 30253883025) (lf 15420836846636) (lf 30253883025) (lf 30253883025)) (node (lf 32409246417) (lf 14523746509872) (lf 32409246417) (lf 32409246417))) (node (node (lf 21258769) (lf 14044985595928) (lf 16386407586920) (lf 21258769)) (node (lf 8739122713) (lf 16512031162384) (lf 8739122713) (lf 8739122713)) (node (lf 56994457) (lf 30089969716) (lf 56994457) (lf 56994457)) (node (lf 33485083321) (lf 12112915095560) (lf 33485083321) (lf 33485083321))) (node (node (lf 87715) (lf 28505319470) (lf 87715) (lf 87715)) (node (lf 5840188786643076100) (lf 8738251655375896) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 28625477) (lf 17070915889210) (lf 28625477) (lf 28625477)) (node (lf 213273) (lf 16242520911884) (lf 213273) (lf 213273))) (node (node (lf 31319216777) (lf 27691621440) (lf 31319216777) (lf 31319216777)) (node (lf 14654151237) (lf 7895340694935592) (lf 14654151237) (lf 14654151237)) (node (lf 29152811) (lf 8740320487450702) (lf 29152811) (lf 29152811)) (node (lf 214345) (lf 13491062736932) (lf 214345) (lf 214345))))) (node (node (node (node (lf 75397) (lf 214359) (lf 6274935152992294) (lf 75397)) (node (lf 6051088909) (lf 17481641819208) (lf 6051088909) (lf 6051088909)) (node (lf 6020685853350202382) (lf 33317477420) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 63298253) (lf 14311926571016) (lf 63298253) (lf 63298253))) (node (node (lf 7047339141565572) (lf 19344943120) (lf 8175442357940272) (lf 7047339141565572)) (node (lf 32528492194) (lf 14038120552464) (lf 32528492194) (lf 32528492194)) (node (lf 124627) (lf 33317480494) (lf 124627) (lf 124627)) (node (lf 65922739) (lf 28374532176) (lf 65922739) (lf 65922739))) (node (node (lf 28494079108) (lf 15415754145832) (lf 28494079108) (lf 28494079108)) (node (lf 24878076056) (lf 8951418400057360) (lf 24878076056) (lf 24878076056)) (node (lf 128723) (lf 17488066179124) (lf 128723) (lf 128723)) (node (lf 125677) (lf 16373522684936) (lf 125677) (lf 125677))) (node (node (lf 5299825684777029154) (lf 28505319476) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 102985) (lf 8739488605966360) (lf 102985) (lf 102985)) (node (lf 62771943) (lf 16520352668736) (lf 62771943) (lf 62771943)) (node (lf 208171) (lf 5992772710976548) (lf 208171) (lf 208171)))) (node (node (node (lf 9705989) (lf 207203) (lf 16240110262310) (lf 9705989)) (node (lf 8468059687) (lf 17070130262094) (lf 8468059687) (lf 8468059687)) (node (lf 10892384785) (lf 17066889341996) (lf 10892384785) (lf 10892384785)) (node (lf 32409243343) (lf 14522669618212) (lf 32409243343) (lf 32409243343))) (node (node (lf 9434640309819908) (lf 14182422453264) (lf 8316180115779634) (lf 9434640309819908)) (node (lf 5586648824694721558) (lf 12526286301200) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 36375) (lf 15420568410158) (lf 36375) (lf 36375)) (node (lf 126583) (lf 6203737748031496) (lf 126583) (lf 126583))) (node (node (lf 14955017) (lf 26886311980) (lf 14955017) (lf 14955017)) (node (lf 8740695599) (lf 20416321560) (lf 8740695599) (lf 8740695599)) (node (lf 59093200) (lf 7895892329801782) (lf 59093200) (lf 59093200)) (node (lf 17347437121) (lf 12666678561804) (lf 17347437121) (lf 17347437121))) (node (node (lf 14105727527) (lf 14182432414774) (lf 14105727527) (lf 14105727527)) (node (lf 28104297097) (lf 8953343619162136) (lf 28104297097) (lf 28104297097)) (node (lf 16267907625) (lf 8458294947518536) (lf 16267907625) (lf 16267907625)) (node (lf 217399) (lf 8385584908751908) (lf 217399) (lf 217399)))) (node (node (node (lf 43848327) (lf 218023) (lf 8386135469876266) (lf 43848327)) (node (lf 15179472429) (lf 17484863044704) (lf 15179472429) (lf 15179472429)) (node (lf 15192072721) (lf 34124365868) (lf 15192072721) (lf 15192072721)) (node (lf 17343765097) (lf 14523744937002) (lf 17343765097) (lf 17343765097))) (node (node (lf 2285640201) (lf 21917358104) (lf 8601229312710712) (lf 2285640201)) (node (lf 33199842983) (lf 8738250581634064) (lf 33199842983) (lf 33199842983)) (node (lf 23374409) (lf 14043220831284) (lf 23374409) (lf 23374409)) (node (lf 127609) (lf 6204150064894984) (lf 127609) (lf 127609))) (node (node (lf 49884302) (lf 34134096940) (lf 49884302) (lf 49884302)) (node (lf 33849905) (lf 20417898520) (lf 33849905) (lf 33849905)) (node (lf 120515) (lf 15420031537210) (lf 120515) (lf 120515)) (node (lf 200969) (lf 14317294477324) (lf 200969) (lf 200969))) (node (node (lf 24876765863) (lf 28505319482) (lf 24876765863) (lf 24876765863)) (node (lf 28089931) (lf 22565382184) (lf 28089931) (lf 28089931)) (node (lf 33483510473) (lf 7895895282591820) (lf 33483510473) (lf 33483510473)) (node (lf 217409) (lf 8315765919867940) (lf 217409) (lf 217409)))) (node (node (node (lf 4758337233296296964) (lf 213375) (lf 8319477576945706) (lf 4758337233296296964)) (node (lf 15183667729) (lf 8454714018508816) (lf 15183667729) (lf 15183667729)) (node (lf 28105347729) (lf 15421642156076) (lf 28105347729) (lf 28105347729)) (node (lf 32409232049) (lf 28366143536) (lf 32409232049) (lf 32409232049))) (node (node (lf 28097979017) (lf 15415080173592) (lf 28097979017) (lf 28097979017)) (node (lf 16255315481) (lf 7472850127589392) (lf 16255315481) (lf 16255315481)) (node (lf 65385161) (lf 14183076237364) (lf 65385161) (lf 65385161)) (node (lf 17144231350488) (lf 8597237140579336) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 7125355013) (lf 32263430190) (lf 7125355013) (lf 7125355013)) (node (lf 30791799493) (lf 14588952212504) (lf 30791799493) (lf 30791799493)) (node (lf 26511909) (lf 17074673999930) (lf 26511909) (lf 26511909)) (node (lf 220441) (lf 16245742149644) (lf 220441) (lf 220441))) (node (node (lf 8175441434724488) (lf 30107549760) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 5984585725245949964) (lf 8740315387177000) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 62248651) (lf 8952251355283534) (lf 62248651) (lf 62248651)) (node (lf 215373) (lf 14315696463908) (lf 215373) (lf 215373))))) (node (node (node (node (lf 75399) (lf 212315) (lf 12116941627430) (lf 75399)) (node (lf 14642600485) (lf 15420585984076) (lf 14642600485) (lf 14642600485)) (node (lf 32132931215) (lf 27400366124) (lf 32132931215) (lf 32132931215)) (node (lf 15195756079) (lf 16246152157192) (lf 15195756079) (lf 15195756079))) (node (node (lf 7048439728771716) (lf 21915268112) (lf 12668039622704) (lf 7048439728771716)) (node (lf 7664330277) (lf 16512031152144) (lf 7664330277) (lf 7664330277)) (node (lf 11969020535546948) (lf 16517131430958) (lf 11969020535546948) (lf 11969020535546948)) (node (lf 15733664309) (lf 31999197294) (lf 15733664309) (lf 15733664309))) (node (node (lf 9784969519703046) (lf 17477338463272) (lf 9784969519703046) (lf 9784969519703046)) (node (lf 17067308306584) (lf 8742236311314448) (lf 17067308306584) (lf 17067308306584)) (node (lf 25475661) (lf 13768341880886) (lf 25475661) (lf 25475661)) (node (lf 6886012574028586078) (lf 11704333781004) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 31052354215) (lf 30115938356) (lf 31052354215) (lf 31052354215)) (node (lf 14114132549) (lf 8739763483875352) (lf 14114132549) (lf 14114132549)) (node (lf 62770887) (lf 16521157978176) (lf 62770887) (lf 62770887)) (node (lf 216367) (lf 7329778860313636) (lf 216367) (lf 216367)))) (node (node (node (lf 43324037) (lf 204137) (lf 6697148158074922) (lf 43324037)) (node (lf 14910510607) (lf 16521171361876) (lf 14910510607) (lf 14910510607)) (node (lf 15192072783) (lf 27669328940) (lf 15192072783) (lf 15192072783)) (node (lf 8953355324476622) (lf 14526159292452) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 4866635141830415366) (lf 15415078076432) (lf 8177091893829682) (lf 4866635141830415366)) (node (lf 5588619561848556566) (lf 14038120556560) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 111303) (lf 15420836846638) (lf 111303) (lf 111303)) (node (lf 33353271) (lf 7329637663262728) (lf 33353271) (lf 33353271))) (node (node (lf 24870465161) (lf 27691621420) (lf 24870465161) (lf 24870465161)) (node (lf 17062196791) (lf 14176633772056) (lf 17062196791) (lf 17062196791)) (node (lf 58987) (lf 8953347645694006) (lf 58987) (lf 58987)) (node (lf 17345856065) (lf 12254897001484) (lf 17345856065) (lf 17345856065))) (node (node (lf 7663276581) (lf 15417615615542) (lf 7663276581) (lf 7663276581)) (node (lf 31329723081) (lf 12529507522600) (lf 31329723081) (lf 31329723081)) (node (lf 6489412817325690920) (lf 7895894745720904) (lf 6489412817325690920) (lf 6489412817325690920)) (node (lf 201017) (lf 6486041118662692) (lf 201017) (lf 201017)))) (node (node (node (lf 52240007) (lf 211321) (lf 7331016616210474) (lf 52240007)) (node (lf 8737021457) (lf 17488075881592) (lf 8737021457) (lf 8737021457)) (node (lf 28105874121) (lf 16519547359276) (lf 28105874121) (lf 28105874121)) (node (lf 17343765041) (lf 14525355555882) (lf 17343765041) (lf 17343765041))) (node (node (lf 10876100105) (lf 21917362200) (lf 15969258885188) (lf 10876100105)) (node (lf 8668436978551958) (lf 15412515337232) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 31769177) (lf 16806964) (lf 31769177) (lf 31769177)) (node (lf 16271069753) (lf 8315212405953544) (lf 16271069753) (lf 16271069753))) (node (node (lf 25461265) (lf 24470383662) (lf 25461265) (lf 25461265)) (node (lf 38467) (lf 14588952209432) (lf 38467) (lf 38467)) (node (lf 100003) (lf 15420568410170) (lf 100003) (lf 100003)) (node (lf 203021) (lf 12668289180684) (lf 203021) (lf 203021))) (node (node (lf 24876765861) (lf 32255041594) (lf 24876765861) (lf 24876765861)) (node (lf 61710027) (lf 8738253802859560) (lf 61710027) (lf 61710027)) (node (lf 8742248285587656) (lf 8459669873934412) (lf 8742248285587656) (lf 8742248285587656)) (node (lf 198981) (lf 7331015810904100) (lf 198981) (lf 198981)))) (node (node (node (lf 22720877191) (lf 221567) (lf 8390121199556650) (lf 22720877191)) (node (lf 46485648) (lf 11564213096464) (lf 46485648) (lf 46485648)) (node (lf 32405562057) (lf 16522768597036) (lf 32405562057) (lf 32405562057)) (node (lf 32407659185) (lf 15971285258290) (lf 32407659185) (lf 32407659185))) (node (node (lf 27963499150) (lf 17064347627544) (lf 27963499150) (lf 27963499150)) (node (lf 7664325145) (lf 8950593766330384) (lf 7664325145) (lf 7664325145)) (node (lf 48733) (lf 14595931543604) (lf 48733) (lf 48733)) (node (lf 17144228196536) (lf 12662670913544) (lf 17144228196536) (lf 17144228196536))) (node (node (lf 5263725831013024772) (lf 34142485550) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8036082504795268) (lf 13764315349016) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 61196965) (lf 15420031537216) (lf 61196965) (lf 61196965)) (node (lf 202021) (lf 16798721298444) (lf 202021) (lf 202021))) (node (node (lf 14373640747) (lf 33328787520) (lf 14373640747) (lf 14373640747)) (node (lf 16245767640260) (lf 8742239532539944) (lf 16245767640260) (lf 16245767640260)) (node (lf 62772907) (lf 8459670947676244) (lf 62772907) (lf 62772907)) (node (lf 215375) (lf 15964963917860) (lf 215375) (lf 215375))))) (node (node (node (node (lf 83595) (lf 215393) (lf 8315766188303398) (lf 83595)) (node (lf 8468586027) (lf 17069861826636) (lf 8468586027) (lf 8468586027)) (node (lf 16383207118022) (lf 33317480492) (lf 16383207118022) (lf 16383207118022)) (node (lf 14926257711) (lf 28364526604) (lf 14926257711) (lf 14926257711))) (node (node (lf 19682827) (lf 21915271184) (lf 15966574530608) (lf 19682827)) (node (lf 21173128946724) (lf 12526286298128) (lf 21173128946724) (lf 21173128946724)) (node (lf 64336597) (lf 27400372270) (lf 64336597) (lf 64336597)) (node (lf 65399539) (lf 12662652016648) (lf 65399539) (lf 65399539))) (node (node (lf 48050839) (lf 24470383660) (lf 48050839) (lf 48050839)) (node (lf 11052161375425562) (lf 11565286838296) (lf 11052161375425562) (lf 11052161375425562)) (node (lf 65119) (lf 16517131436086) (lf 65119) (lf 65119)) (node (lf 6885977045520137278) (lf 13078728558604) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 8104935117636742) (lf 33337176116) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 5912387943877872708) (lf 8951007156935704) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 8671741968485542) (lf 17072526508096) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 211253) (lf 11429478419492) (lf 211253) (lf 211253)))) (node (node (node (lf 51726981) (lf 199021) (lf 8385998030921770) (lf 51726981)) (node (lf 5442533085787212814) (lf 17483252431956) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 15187876425) (lf 34124362796) (lf 15187876425) (lf 15187876425)) (node (lf 17487022116046) (lf 16795915315236) (lf 17487022116046) (lf 17487022116046))) (node (node (lf 27821153931) (lf 16518884679696) (lf 8601228507404338) (lf 27821153931)) (node (lf 33200369331) (lf 16512031156240) (lf 33200369331) (lf 33200369331)) (node (lf 126675) (lf 17483234322478) (lf 126675) (lf 126675)) (node (lf 65400551) (lf 11288281368584) (lf 65400551) (lf 65400551))) (node (node (lf 29173822089) (lf 30089959459) (lf 29173822089) (lf 29173822089)) (node (lf 66944695) (lf 17062862805016) (lf 66944695) (lf 66944695)) (node (lf 124645) (lf 27669332026) (lf 124645) (lf 124645)) (node (lf 203659) (lf 15965762901004) (lf 203659) (lf 203659))) (node (node (lf 14107824677) (lf 17066900647990) (lf 14107824677) (lf 14107824677)) (node (lf 8177095005538440) (lf 14041341777960) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 32407670473) (lf 8952250549977160) (lf 32407670473) (lf 32407670473)) (node (lf 215355) (lf 8174890991509540) (lf 215355) (lf 215355)))) (node (node (node (lf 9804452357) (lf 217465) (lf 8597654020845610) (lf 9804452357)) (node (lf 6588486161) (lf 10464701460496) (lf 6588486161) (lf 6588486161)) (node (lf 30253883081) (lf 16520084232236) (lf 30253883081) (lf 30253883081)) (node (lf 6633810031209914416) (lf 16246161070122) (lf 6633810031209914416) (lf 6633810031209914416))) (node (node (lf 12853773) (lf 26212332568) (lf 8600957656027216) (lf 12853773)) (node (lf 7664855593) (lf 14038120562704) (lf 7664855593) (lf 7664855593)) (node (lf 31765017) (lf 26862452788) (lf 31765017) (lf 31765017)) (node (lf 6777925770117427256) (lf 7330462296989704) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 22051) (lf 51150894) (lf 22051) (lf 22051)) (node (lf 100933) (lf 17475181242392) (lf 100933) (lf 100933)) (node (lf 30724709) (lf 16520352668730) (lf 30724709) (lf 30724709)) (node (lf 206095) (lf 23924335628) (lf 206095) (lf 206095))) (node (node (lf 31321313957) (lf 34134096954) (lf 31321313957) (lf 31321313957)) (node (lf 105037) (lf 17065010298920) (lf 105037) (lf 105037)) (node (lf 8742248285573288) (lf 8953350598484044) (lf 8742248285573288) (lf 8742248285573288)) (node (lf 209221) (lf 8597653215539236) (lf 209221) (lf 209221)))) (node (node (node (lf 22720877189) (lf 10464705392656) (lf 16790402951210) (lf 22720877189)) (node (lf 32258740368) (lf 8455813530144784) (lf 32258740368) (lf 32258740368)) (node (lf 8459670569720008) (lf 17486992433196) (lf 8459670569720008) (lf 8459670569720008)) (node (lf 16593398636720) (lf 14527778299972) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 77459) (lf 22591330344) (lf 77459) (lf 77459)) (node (lf 16257413673) (lf 8739762410133520) (lf 16257413673) (lf 16257413673)) (node (lf 42571) (lf 15421642156084) (lf 42571) (lf 42571)) (node (lf 32298555) (lf 8177086256685064) (lf 32298555) (lf 32298555))) (node (node (lf 30645766818) (lf 42762292) (lf 30645766818) (lf 30645766818)) (node (lf 20746823) (lf 15413589082136) (lf 20746823) (lf 20746823)) (node (lf 64342725) (lf 14183613110336) (lf 64342725) (lf 64342725)) (node (lf 197927) (lf 31708993548) (lf 197927) (lf 197927))) (node (node (lf 44909706) (lf 14045659568200) (lf 44909706) (lf 44909706)) (node (lf 31730014916) (lf 15227948) (lf 31730014916) (lf 31730014916)) (node (lf 121453) (lf 8742247048732768) (lf 121453) (lf 121453)) (node (lf 201041) (lf 16377280781348) (lf 201041) (lf 201041)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ea8de918ac2d2344852111dc39e13c445f0d59d8d102c39e0cf41578ae82d207a9d6e0ada262152857215d9df2763a2520559dfe2b18b120d582ee3b990ca3bf83260c780921178476754a25676a41570b4a29a18a83ca894a26215f857a8ae82d207a9d6e7088ada0809d461498a7e2a38a9a2a98d1e289a2c277d86a68b2871e8b187be1ff87aa1b38ce63ef840a13f8f8e76a819a3ad813605562c734983ca708a2ce8b18bb18b3c6162778992251870a087801a1ee62cb34983ca2eda2c73398e218b0cd26708874e01e86ee667d06238842f766782f58aec2d207a9d6e8ae9daa8afc41e75162bb07a9d6e8a5dc2289c9d4610d9e023b7ce1a2894a6b1c4804d18addbe07a9d6e29a834a763834615d82d20dd9dfe2ca833e02c80b600b9c221488a7e3468992376862a2788bb929aca6a15d82d28a58a8e3b783418a5c2d215d851d897ce261a0621f0b48a8a2a6834200b8529110c2d2110844700a803a0d08a8e14a44430b484460d0802e02a852a7548a9a110a21d111ca8a2cc840e781844676a4a6b76f82d2763a25e76f81ea75b82b629a90ca3b9a2ba8a5999e0bb629707a9d6e2b69e0a07a9d6e2b4a295894c1ea75b999f0179d4529add8e76fa2623c48efe0b481ea75b82b6152999e0c68a6a2c6800a0249e06754a2ba0fea25276a62bb07a9d6e10a9d45898c2d20808519887c40e76a599f07a9d6e0ad854a15d9d8e0d2831d3b7c02e1464de3271899132dc0b60cf439b01ea21d0c2cde225c8df107accb607a8ede0e6a2620c2999e60e8d028adcafa8764cb707a999e76f8ede0e68cb677f62ab02a834107add4607a999e888830a8aa9dbd3aad0ce3aa4e7b39e80118aac1f606f9539876c2c687650631fa8a253b7c2c60bf9062667a2aa76f4e973a58edd8acca221fd43070b1830541fca7241f90ca41443072bb83058abc2c60c146f71ac86f58a7c0b6264625b42290a5418c30a0c09df61138afa7809d461ff87d260b4f1f02a83392c1d0ce3ce444f0b182fd0c2c2fa0b1830a779a2ae8a79dd50c2c2c68969e0a3c783be77f8abe0e59d8e2c48346418844e66782c6144850201d830a2be8b067809df61a981ea76aa2222f2831e29c8f02433905507ae1de01d82c6102a2b207a629b782a283080a281899d0ca3bf50630b08f1f8a89dd5113c44e0bec2c601d82f93c1c2c62c082fd113e2a2775844e8ab9de5113c07689883be77f83967638b12113a2a277582c60c28ab62be8b062c09e0277d9e0a1a98d0a3c781ea76a4e7f39f8f0507ac2c60c28b0677d8afa780999e76f9d461ff87d289981e93c7c3f62f28f1e3a2ca723a29061898d99e76fa2628a69da9898c2c68ac807689862b36679dbe0b1801a0c2a2ab7518afa10c9e01113e2a2775999e0b1844e88883968aa9de5113d99e76f82c68ab9de60e5844e76362af0b1a2ab14c9e0a896c0762c08309115c6b602b883a2cb8719114c456114a2598a9c14210162a30b1a29f01d82020c28a7e14943f72f283f532dccb67834bdb2f68bde289629b1059d453c5cf024338f158a5ce1e78044731179daa11d8472896626f0b18309893c2c6893626b0b18aee0bf599f0b180766679e022be8309667dd462ff807689f82c60c282fa89b8a7e2bb8b062c0839277d87fe1f4a26a7829de677f8dae67d9d8e775854e667a29336085aa25d8de98a3c6b21bd804e8a2c7aa1fd628700b871208789e21e14eb340c8eb13edceae42a8fb58a0cd12149627f01d83ae89ec2c60be43030b1807e2c18301420d08289dd0aa3bb62732fd814a102626f01d82fa0c283ae29f8b027799e0a14c9dd689ac20214962670509266898c30a29e8405416ce7e4168a71897e222113c44a113a25b754a257781a2530508c7d893c51a147801e29f830907add461239d5207a81a65474a532708a51892c2be02484620c862472bd8e21890c08a2c4832188fc2d2080804d88edaf65c785e667a623725aa2330528a2588bc96a0518a253f4cbe21034e9342d90ba3e64e8f42f90c23a38e923f48eda1d1a22b2578261889d09e3f462237639dbe10e9da975cc9d223c8a512f0c1820a44bbf2f08a762ef4d9b12d849a6254d170d7834a75c47632758a551d3c7621d389912fccbf2101478b2648a263458ab23848d991dfc78a25b877d887c6b22508afe1bd621b0b18b060c24be72fa8be628962171eb8a262f98849884c9e20a0620f40e8b7743490092dccb762988b711f6c7921f64ff73a48ff5882c9d222f8a4d881c70a1e888ae21048d72358a4d880c7a21fb4c7f2fb840d31ecc7e2a28c7987fc61627982813ffcfb24338ffd301cbca30161fb2c38bce31361f72b98bad87ccc123088ab187bc5ba194a1eb1408565879c22609861e3045878166ac50215049ef26f85de36f494b244894a27b89315b3d6ce66a9a4217099d55b3d7065b385ba5ae59ab17985ce66a61df2a88a7a876c0760c261d70808521790c2b60bb5d6b75a805e0159d4175ade420149d69) (ReplayFast.packedGroup 6 0x7849d7a0d59d9587acfe62045e0f4368fe5781c4d6134952d780c0c2032966577cca3e3589df13f4c2ce3f45df7379830a25f8d7e35d8ae22898bde2ac563b19d963977ccc363308e3a18a909576acd7a1f39d8f3778c9a1105d5323687fd2cdc9162cd5d472d789b603286fe21a8745709ccc2426d09e426579325d898e379578f3078e215e1ca263888f1230787b95decd7e2de8ddd5ddcb5637157731b789455dacd7a392576713584a26064f373ea8f3558ec31215a54eb43992034278f2d47fc932154c55236f4fbb1e88a25341cb52330459f043a211154cb7642c451f341859e5e3824e0a5977619f97923588e561549786147963a0a8860253a9d725de8fba296451f341824e0a5864e19f979228f859e5e38d625dd8e565dc8dfa38c90d64368f925d991fe480851e53a84ae1a885ea5da5c1f17a982734c8dbd5fdc56619197973d58f7b4348f795e2d0da3d457832768a555dfc62a42b501b436901a259576f3618d8e2ac50ab23b90a72748a4d3e9cfaa3e9508b43990474278ff140bcf921a84fbb167978e26d884e23e88ce239978a5e0977e2d48a3a1bf879237190ae4368fe62038c3a5d94d071549786341976e167978e5dd85d22958a5a25d89da0a4963a18b82a253a88fa076978a5d984b284b45535dd91fe48085513e2cc1e3dcc8ea1fd4d07167978e5dd8e6a39b978a5e18a5629689da23e8d0658e4f6f35985c687a4f6b23e8a593d9c9b62d48dc53d6c9aa2248a49211c8d22114f3b2388a4d3c6cb8e2ac8f133038e0a3884eff29e8bb53bbd0ba3d64ed342e8ed13bacd7e3b6cd762ac4e13083804d341c2a253a43f70fd90d532dc2363294caf08d8616329c6820a54c9b2478e0e3484b3b06288412cdc6d62514b0722e87a21fc4a6f1e387f9299c9162514a634129045285cbd6332800d04bc712264412b04a801604b44432e384411f3cd7a34f8d4a3808e461a5cc523168ab11a2c5c215946870928bc119ec17a0a4463b3ea8f6518dc9de2e78ded18ad0da435460b28f8d6e1988e31167d1fe48097761d89786154c2aa0ab963a53a852b08d851f2f0829205e84e7084820a01344e31c2878511cc74a11ad00a114d0d23f2444b40290d23b344472c78e45110cd7a2de8ab23848c52391443f34f8d4a2ac440f411904a43043f74368f910e9c7b628942ef2728de5019c0660bb436f0368efe4328e990c6cb3a2cd89910bdcd9239242eb18a8d120128ab10b9c2ca2ce8cb5069d0c2055d04a3b6413f2b88bb1003cae230940070559de607a9d6e0ba9dbe0db80060f5800e888a2ca5e5400f0038452754400f0019d8e0559de60ba9dbe1129e0e751869600340078b2a2ba0b98ef242290a63b990ca3c482ea76f815677982d207a9d6e0ad800677c858e110a21e0bd813e1039d5276a813a8a683fa7818a6629b8b320d0802e14a8d12783a2c278240078b2a2ba0b98eea4338f3a0559de607a9d6e0ba9dbe0db82d21a1800615284421389d460699d5204fc0aa0df83e20cc400f8b2815677981ea75b82ea76f836e11140070559de60ba9dbe1a1a2ca07a9d6e0db83a676a841210f82e63ba90ce3ce84e6001831a78140070559de607a9d6e0ba9dbe0db83a676a843e1a184128b282e63ba90ce3ce84e63218f6e1828d9e3bd90323ee8ee64328f8a3c482d20ad9c267089c1e30a8b3211a9e022b48ca62f283f632b9dfe0fe863618e8006003813e04e9d520df859a167867a3898d6231c8e2e29e90de2eb90d21c7874e40b9df628587ce1b3446b2cc82ea76f83a676a843e0559de61a181ea75b84120dba2ca0b98eea4338f3a1398c863b990ca3e28bd631c8e2619e43a70559de60ba9dbe1a1a2ca07a9d6e0db83a61149d52751844710a81a60b9844613844530b481420ff44472c18ee90e9c2ea76f82d2114437f2caa2a90c6cc9a78342e70559de607a9d6e0ba9dbe0db82e50bae2ca07a9d6e751805e0ba815677982d20ad82028a085267828d062b682f23bc908a429a2c278342f70b484450bac2ea0559de607a9d6e0d3837e763a2c677f42eb07a9d6e77c82f60c69dfe05583468b29de68ae97f6609866a19582ea783431f2f884010c6c3468b2815677982d207a9d6e0e99d8e15484720c69e0e1a2a2550bdddf211a815677981ea75b834e763837e77f8b2a0bd9e020c78ce62b88bb627782d23878de6346859e147446b07a9d6e2989daa8af8469298c2d207a9d6e8a5846b8b297690c7cce62b88b2a0e98bb10c6c2b63da8f72432908a3bf8ef20c7831a29880020bc42f707a9d6e2b4a2ca0559de60b482b60d1834e7638b2a8949d528b3a2d276a8bca04e846a0fe8f1a42a8eee0bd62d30ff802a0ce62cf07a9d6e10d9d458b2c15677981ea75b853a8a09e098b1c2d21638b2a0e983358a0c2d28a062c336a8d398a6cbce11b813a0fe62532ca83a63c742e707a9d6e0ada2520b9451b0b48519895c15677982d21828daa8a642eb0ad8ac636d82ea1828eea4338f6d347c9de)) (q (ReplayFast.packedGroup 6 0x58881106cd6621d8989a26f81b214798962d58e4e6278e021d2951613f80c21368ece1dcc9d2295474b75c8a56296988225c89c221388ce23980ce391988e622988630a86c228e86fe1e4880e8aa874906cd662147876262687723da951603090aa620812a2d79c367858a5a2139d4623288e233b8fc6622988678090da1bf879206ca1e91dcc762626966214798962d58bbe54584fe03084da7809dce84f89d21dc8a4d2efd89a14798962d5925a2959d7229689c26208bbe239988e0339e1662186c237ca1ad3b3c12a2ef9dc137cc0721ba42ff598851e62482fe3fc82a65458f528c08a4637c9882033900a61185d63b3500b37c988226c8a368c1824e6278292058818a600988a31186fe2068fe64368fc640187468668b420c24ecf1478df262080ce1a192526118ece25d829260083320c4a0460759d893b3c22626c925249682623b390d2402a19a8c7cde60c2977a35d8f198c0cf5259898920a99516147a31e1a19662147a32218da3018c8c68614792523608d7e611833e81483126004f5362496620a995161a1851e49498963d48e5a627982a8c185ee61184f2600833212aa0213d4d6621478f528c7c5ee60a4f5362496620a995161a1851e3d4a30362080ce77ba12701a81253d4d8920a995168499846089989688889b228d851e277a192237988628b8a4a40d903a43690d23d4900a8c0989e35ea19a3796127625851e8c1824e0a4818a60084f231e988a12a8c3a849630335b963a6004df3494925a2778b9e23d8dee37c897e2618d7e35d87762bf8ab2303a3018c4c64e0a54ff30bf8ff2624630b089a3098afc70e26448c71c288c61e1622321ba2be88850d700b821d3fcc5b659889b228d851e4359882033a312187a30662782a6291951609382920a58162062864e61998026228dfa3fc63178b5978e1bb631359890d66208a3618782a6545824e8c182920a5989e058818a193986637e98026228c4621886fe38d908a2064ff331186fe2068fe63fc90da4278eca43982622588e3d435ca3659890d61878d828c1989e39698968b8a19a0a98a464029516434824e0a482963fa90de058818a1939866600988a37e8c46206895a38f63032f98cf18bdce5a62750d759889b228d82a6545861e09382928c182963608162062989e1939866600988a37e8c4638d90d643990da427900640d8ff2866a2e2625886e29289f220562e3277a29b2e78ddd866c9b23498d4e623a12f2448a2a24c51ff19e804d0bfc6320bf4cd75df8dbd0d2c84e23688c28b898850bfd8920bf89720d28cd627a434b6269892271988e1479662181834a39998960a995161a1a3110d2ca2a244851e598860626c982a8c383490bfd66262482fe8bd434b34c91fd0bfc51e6268606494a31662397720bfa29a6258b56399a19a7f08bb22caa0520d4834a77ba12e1dc84fe074a222864629b494a31662397720bf8916147860626c8a360a995161a1a30e23da3027f098668c790da3d490d68a6989e38082f660098460c4866a08985698a6cdfa8a68e318c7c60642b8eca37183820d5826281482220c683395dcc9163559771111cd8e111631b3558d461a56317147860626c891228a82a6545982a1a18d3224c900a43490b28c38dc236f8b56625a31323da3018c3cd62359989e8c2d8468c1ce020bd630314792523948a466278e020bd98020cc98460c4a0458bfcd3260a62f7624a2fe6239662494925a335898e0a995168aec68619ea04b0868e11335c51e598989a181891662080ce26c82a65458686086812677ba2f6626851e6208b5e28d92523948a466278e0239182f62898c5a600833a611878e35983128ae8cd681262ff598851e62080ce6268b5e18189b22448a2a60a8d3224c900a43490b23b38dc225882618becc0e5db62f7626851e6208b5e6258bbe399a1998bcc70a26462ef2d08775114c6fe1f687421148fd98bac50261162e711a873d060c17a060804d8b8c7da6224e933a486a18b7cfa61a862db0fd86a18b5ce0a3818ab1808c3128084fcf42e8fcd736cc1673662d38aa873d736cc0e2ac4eff21498b920acdc642b837f4368a3e4358e310b9c51e61198020c4989612a84f249498822248b5a809837e2648b2e20a82e631d8efe80a437f7369c8a0df8291809dcd680982e626462cf37e8a3e19b8d6e38c62cb360861637b4cbb32e880e2ff8a6d8b1c70a2318b398b0cd6637162bf06298890bdc67e0bd62bb380884662298821bf989a1478b5e8ae8c2a2038fe643690ae3f18dc21d18d2602e8e2233481f58aec51e38092523918d92363984660083360c486228114847318818a391898621162ab7838fc524bc91224b629b19c9801251c9462cd86de30962971bf87453cbd09e3cb8489751d0aa23298827519889895cd7a3796223221889221b9886620a206622621f35e989d3a0c01240c8e81709ce5262750bf3718c3270990bd404d04a4045e03147812a7809dcd765ca26264882605180ae0655d7b) (ReplayFast.packedGroup 6 0x1e5868606c88fe2778baa73b988e086820e353804e19e9de72638ddd73bc1b2200879600188fe2ea89de59898926259d6e62187926198a2e26c89122499cee1be87821af807a24b821e40181fe7838292058881573bdd6e26c8a362039cee3fa8fee6118b76089a19a3b08d5e3774797598989260a8686001925249688de22e88ea620988a62586fe6199d6e73b984617087966238916086820e01387aa05e814e775ca26762ce0a1005cef093a3060a4829662781621938e5a37e8cbb206908a38d47976248a2a598800622e988a23a989675b986623798821bf982a26c81b2494925a1e58e5a6278d7a293a30a8c18e02193984689898021408cba3b2900624ba19a3888c9a1f9a1f22898b8673b87360984cbb5e28f76783855e203881a2838a0a11886491e5ca2a1bf89b2292903640e903e4109e0e18a8b763b4909a1e5892e09886be1cd8cb975bcc3a6004fc33f08291751c92e2dd903a2925c3728c86c28b9892d428cff64285c2762397672708a5542dc24201350931a1824e47f4b4f25d82911e5c222258a30a627829630c8e5a1938e3902fc2220a4400759880be00187962d39899001d66202f80062d3c5f660a4007624966202f85b606c925a6268b4e1a1982a1709846360824e8c1829219e989e058818a600988a311800603f8112620a23e1bf85aa20683aa3fa8b768668309001c00614b81e92d3d66209780bf29680bd1e5c9d629740bf06c9662494925a62480be62687961a18b4e623821a408820e779804e044817a62081ee13a83ce6258b528634b4f26c8a2a60a8d3224c90162dd8e9640e8262292a30a7094797494925a02e8b4e62386861e550771e48811408c686086820e013862609386792d3d89228a80ba02f989a59889b206c982a34c89322dd903a2928e6607e98951e6ca4a883893102fd89206c925249680be1a1879a62389ca353821a083804e05e867a07981ee26383ce0f18de91e6d66260a89b206c925a2498a2a1e680fe0449882087803a24882420a4816206281d262298021bf8b4e6258ba23408e1a38797852d3c9b230e881a3fb9e0e3b490360988a4a8c2a2f51e6c1b25989de600181ea18485366118932112902111ac46a1d040bf02e9892494925a1a180be6238797086820e013817a07940bf02e81b202f81fb13a81f5057cb320d040bf59889b228a81b202e9076292891260a825a495924e6258e5a6278d7a8c18a4e38098461938e4661985020579886424892e401900e5e2a2263f88566157895a35c8d6a02290b662080be1cf8b4e32787d6283879a1e581fa3a050b72778baa1e188c625e870e3abcbe631d415f02e819a0d187be07da2628559eb20eb83ca014815e7e5a16e3ab8ac689d9e4141dd03640e9e0e2dd892e1af909241d98866208b061fc90b6079988a1e38fc305888113a0ce823f0563b37e8e311c1c7063f050db2ba86ed01fc07e88650d331890cf3808e45432c79220350bb01e86ed42dc6fa1bf988a062909f1e88841424c6be1b0907662050871f98a2541ecc3220350772ea877d3accef63ac815d417c70a1dd50570288991091c2460134fd71f5880e7838fd532eca3a32e505301ea28d3c6cb7a3c649472458945412ce4e77c4e8f26e8e8d40cc0168a1502b35b96390bac2d20ba502716e99a9408c9a6879501f12e9e05345c4ba5d940672b780650c7c2ce0c7435b0d68d15366c4ae3664fab0daa2410c8c2ba0c8432b0ae83290fec2be0fe46cf1a986cd1b4c6a61b449372448935204ca3a2044933244893124ac91224a4a4b28d8a4938cca3e38c4e3728f8e3538bca3e38b4e3f28f8e3d207ca3a207481b28e8819203ca3a203481728e88150bcc2b60bc4f873ea8f853d3cfaa3d34e874128e853d6d0ce3d64fb34338fb13f8d09e3f84ec342e8ec1402d0ba42d4f4742e8f453f6d0d23f64f434348f4107ed0da07e4f774368f753c8d0da3c84f8f3e39091400cf8e41d4fbf3e38fbd1c1d0321c14ff340c90013afd0323af4ea340c8ea129cd0ca29c4e7b4328e793f9d0ca4214bd341e8bd129cd05229c4fc34178a713d6d05629c496740889653b1d02a2594ec340789653a1d02625947073f0870508bcec608b41fb3b081f9004ce8600443270ae83253d4ca363d64b372718b353c7c2360a54e3b28f8e3927bcd6627b4ecf279a2c937cc2ce8a94d230b28f1d2fcc2ce2fc4c7f0b38c7d1b9c6b21b946f31ac86f1326c91e348433f0b2833d0d0c2ca0d043ff0b383fd0cec2ca0ce43370b283350ccc2ca0cc47bb1ae87b91bac6b21ba46ef1ac86ed1c6c6b61c644030b38401101c2ce10141eb07a9d6d001c00677545270b48525148c2d21484bbf0b4a1d52d5c23e87f4a4f3809769235cd86326474b0b2a251102c2ce89c438f27488d50bfc9e62d0838e0da83820e2877e1e1830226287121c39fae7de9f2e87f840906cc51e0bf876262681b242a98823da95162958a5a25d884e75188ca2388fc662298864368a3a1bf87920a48fe6))) (q (q (ReplayFast.packedGroup 6 0x230988a1e49d966268d3289d89323949006627978a78382363c78292094864e05898666119d6e3db5d97278861a18d8dcf263828113fd252001834a2e9988e0bf988608489e228a899a1e1877e1be870a1af86f6622892e30588561e49006783880e30a8cf10bfcc1e23682fd136d046410434b00189e26238a2a266851e136821260aa27a13f884e0d2989a89d8e52627823609486220a0434b62188c2622879223d9516213800660a89e228a899a494925a2d58b9e61185be37387821af839a24ba2e2401900e3578d7a619978a7838fe2627866e140834a15981a275bc95e2044dcf261897a1c4870e8b884e6352843e8b583a513fd88600189e26238a2a266925249684fe62685f234c89324018b7678390b23738b422e48b7e37086f68b58d5e2568d621de989e1c28e466228c2a414c8564324dcf621800627887861df870a0e6988a2159e0a7f6838286f44ff2e787861df89860e6a2e1136c51e62380064948c1e236982a0bf8b422e7989a34c85f224c8b7642ca30e37042ff082877e40c86da414410762598926239662545889e041a2a5091c2360014107624989659895162278006494925a0bf8246041811603d851e13f84da08d8292373890606384e5373d25249680067358272139a11a60aa27a0519f7a289853a385a135091d8920bf989659895162278006494925a08d8292884861a084a27a09189061d7c18e06484e50bfd89659895162278006278925249682360a482fe025811614784fe1368dce1d7827213987aa1fe8e1e3869df5373c006494925a73584e61ea88af3b787f50bfc00659882360a48162625951622789e22d59846884861a084851e13f982a89e84da09188ae6229d6e0bf8e5a6278e0235e9d96619a2621409ccd0bfca2a2668a4a40d903a4109e0e2dd909a206892e33086fa87942476259516001a212186851e13684fe2d589e249482467de82fe0d4a132373a0258b0c23a13962ab1c289058a9d89a399a277266879a60a56630019252496852911acbd6309425319f8295001c00654596628a9825289d876242a989a6208a5629680c6270884e238988e6218a328bf84698a9d66226c89be6248762626425389d976609450a741190e638e425389d8762626989642980065459662623877262080c62d4847262182523938a56296989e25c897622c8e0239182926228c2a05886fe8aa425362590a6623a2761dc9882598800654580c61d8989a2d4847262182526278a5625d8292058a2a609188b262286fe30ca2ab1d1a2aa20662a7025a28f01a811d094c7620018a56380825225a897228988b239187a61f98c763888a762a38d5911cc6c228c847224b6287154893189dc00654596620a9989189cc2261708261894ca3e0898d6e3a190ea38b616f85b90e5429c84e0019516227889a62490a66206243203908a38b623f064829111ac8e2232988662286c21bf846a24a622328887f9887c32e3658b3d87acbaa2e586ed04bcd6287a40a7029812d886e2d6289620f26c879987fcc3638d61eb30c8e2d879c6be2d08781875c7a62ac61af87c87a61fb619b2828e2d094d8965458a5e27498822268251863cab21eb8c5620f616f411881539ece7a3b9613b2578741781cdfa3588e5238c5e032f988361ee5dbf177a2c1738ce5a8878ded709c7aa1fc50931bf88113d6cb663d69069384c0721ba4253545980213d8d9a84e4247545980213d8d9a76f41b30948245001c1b200188c72138a5906cc00621381b26248e1213a88c6621887a2159882622811206281f1231c1b23849892001884e494925a4249882218988a13a81f603b80fe231509306c8e1213a8006213811207d50238838929384d892001a22262548c71e88b061fd81ee306817e38486f102fc1122778baa2314007598800602f88e623c88fa2339886620989662289ba1bf90226268b5270d9c25408c76202f4ed7422880d1f5c6c224b87d61e5cfe240340bf001966262489b21e580ba07580be0a4829a093864e6118ed662685de0988eca60a978a3db98653b5d66262480061e581d60a4824e611829a193824225d80be06c811262080fe02e89b260a821e1708d4e619826229985023b28ed61af978a889856625687411e5c006598989226c8796626982a619902262288d222e818a625988602f82920a68e6628b824e1938a4a61190365e28f6d408d66262480061e5989a619982a17d89b228d81b240888f623a84ea620988607886fe28b879205888123fb9e0e40d8a4a394a30e627a30a8c18ec261186268988502738502359898921e5989a4969252619982a17d89b26258e661e6988e086902208390926119df38989cef140a1651e6ca2a34c87991e5c0061e5988a06282920a68982263824e1a08e0239188222894797598989200198661e5988660a81b21e49cee2e888f613a988207886fe05888126008fea3fb8f422dd8eee866830a16d86126118226140866a14f855e0b5830e0f65cef200925a4948006) (ReplayFast.packedGroup 6 0x38b4fdf0c68341092c98a09288421ec804d3f6cbde1ee4ed731186fe1e48ed638f40ff8ba80fd259c8124118965060cae20f640ff060829903bc0fe03b804d3bec18a07b41f304481f11f6cb6a4008ef91cfc6c21bf8a2a59887da3f78fda3f3903a1cf8da6292635f37e837d8d6ca9a3566337044a3358cacd628ca62cb8b3863a8b262eb090829566ac9328ba99a98d5cb6a036a3533a890718d3c79220550b709290b541ec87e1e486fe41e5bd32338a595c5c9a226d971565fdbd230e997d430d0c2371634b30a8e458d1c8e629663432a68c258cfc7ba289479728c86c21e54e7b0238e79808e02224c633b7a9841e8206173871a17214d9fdd8cdcba623d877d8cce0828218da681d50d7104842a7a250c700590d5412c076406cb0289b4dc32d490492c9d91a66e83e660e472b006803a0874723244872240190162dd901a3a590b2098872a370494b01e86f51f5ca321e49c3632787d51c9ce3a5df8dc51c8c91225289361c982623b28e9640690c61c847271c9873640690ae370476f28c89311d5c76e1d589912c8cb262c889918cbc502565632b394a3218c9c50256d437f0df8a49841c4b6841632328aa2858c3c2263db630b080821d8c0cd3228ca2858bfc6c224b440f1038a498becd1a2ef62f72328a5918ec63a43b62eb4048f498b9c8e229662cb19b8f6d8a9c70a23087858a2c116183823e884627736086350dfc37e40d4edb8b8977a3b6621b30787ed880c4da20661ff2778b9e1dd61e72ca834186fc01a047613726787d584ccc3638e602737e867238c5ec73398309777d2821f347231c88dc1627cc6220f589b19ca1fd624cd6236f588f2e28b9a2ac588b2f58ab1621cbaa37b5883620967226c98dd620c9a62669675619cba20c2584731a8c662ac46ef2bd86ed60ac18e0a442e72d489b63588a3e1e486fe30c880e3fb90460b990e62808e2d600c1620a441071c68991001c0065e081051e5c92a1e587e1598ca321f6879624a42e74028fce3b08dc61d1822216d82e5068c1a220450c33a190c1545cd6e3b090e1496dec614e9e45494cafe1b9524f1ea87f9306cc1e30586ed2c2c5c636f4107001821604142e702e8281091c70a20f410730682e60419882624988e28a899a0019252496982a2c289324019e0e49382461c0989a394989e38098023918d92611a0266194e0b305a2f91c0c9e6782861a4958d4a263897e35f828210fa2d603c83a61394247493988e28a899a2c289322dd90b24019e0e60a988214782466268e522d785f26278dc238098023578e45091c006147988e28a899a2c28932493900e889982a0829882494925a27987022878e0638298661499dde62186c259895160328246622874210f86fa35f8991777ce06001820a1499866288982a3078f7254580ca385988b00189e6494925a8c78272185a2ea777524f620924e00147036238a2a2668b0a24c900e889900678380066209252496870262186c2598951603287421bf82360a4875e6224703001821262092524968c1e3888d4a1bc87021fe988a1e387aa1bf8812139816208e82912c2c00660a8212620988e494925a3498d3262689e6782a31e5de851e89e8616898a1322888e068b58f1a3058b0a1af86ea1fd892e23a88b64039516622a22603286fe213874184ccf123888c162ac8d76326580300192524968c2a318988a60086fe206816614a9515846cc1e23a8d01809c502171a0234058f4e1505e0b279861a8c75df72bf86f1751c6fe43252572798ba21868ded306c2e60419882624988e28a899a00192566269ce26219d4624c8b7640e8a4a213889621895163069889751e2fe6235ce328a899a21e86c27514187061804d495d8826238a2a26692563498d4a24c8b7640e8a4a218887a62298863078702625c07a1bc525700189e65de9252496820a084a31e60a98661868272185851e89e984614685027789fa60d48336810524f2138896218887a545988a6218c1b1e882122c187f630686f141fcb061e88d9b1bc8af61fd4c0b02a83411c0c8b688046c735e8ded0b9c10662098926239896224a2a6624810662098962248006494925a27986c6396989e3808d7a391966254582360bd82e6619984660084f61868d9a8959ce28a08b8660a843e1408c66242a1051b1d89204198826239662545899a6258a2a3d4903a2dd892e1b0988624c8d261b186be410909a40f8fce00189e62249256494924e496982a34b82366008d9a1c0851e186a2560a0989e03c8c361398cbe1ea8b5b2ff87f91c0cb5a03287463318cc21c08bc641f8c09765ce0213fcd7a39142ff20681aa33042532e58ab1041c106624988e001925249682fe043811603d951614784fe626826609c84e660a85f275b9886222a276394989e094980213b833261184a68085d6f30788da8a244ff494925a00180f62e7826609c84e60c286360a48d4a25f8d7e051a2190d2c2360a442ff6238a2a2668006494834a2e9982a0bf988613f884e)) (q (ReplayFast.packedGroup 6 0x942c7922158c467558e39941c8568e141872bea26d05fc17e06162af2c0a2ad378c3e6830470b1c28de18c0c5f68c065030f9a085408c9ae28b8d32408476f34c876d77cc88a21596051e6ddf24f99b3a4fa821614a99d26cb879a5735df35c08d9e9409a3e17799d21899df26a265036ce97020938a2e0a982960a495ce6a2818a94088566c7650326b864e19fa3be6d264ff06282918aac7828aa877d1e6c88a1e664fb2bd89492c2cd662c2502321e86c24088a4993dc87a0df55e721e95e593ccd3224c64ef0f98649251c9c62514f9f12c865630e86a2330909a3e764eb17a86025a864e712c84ca594634b357a349938d01e131851d135c4d6132851d92cc7921bfa4b1937c40629ea26d936c6b62468991935ca2624587298cfc03a248a33d934cc0232f64cf7c185367af64cb8e3844e2c08e2191ec2d20b285a9609c97e247852616a50bf08fa47a0a04bb30438bb291b4dcb67f82ae55d40e72689825038cd6242f400303880020394dbb36e8952372447321f8b5211c64c742ba4c318a9b9592fcc3238e908a8d364bb08f810a1838281154c9b628c86c234c855192dca261ae87ba5e1a35b29ea35992ccd6237e8c3289064af28c86c226f8f6642c8b7624b64ab13286a1929cd9236185218c0c9be8c064a325d8a5d07cc8f607c649f13186a1280ca024104b4f2d38a5d8bfca328bf632b26ba3291e6c9ae1e64473267847170dc99e70d5b6b6d49b698f2c86e8f2649b090829176fc9be76f5b97395a499417ca2a41746432bf864102cc0b26e5639f01ba39d5c5c9be5c542b705083fd019c2b601957732719771926cdfa1969041925cc328dc8e35410cd6238c4cc73d48892410909a3314de32458de1154c55224a6493218a48f1bf880d922ca26780c1467804fd71e48fd5921c7928f5648324686b62798d7a2645d8337e9d8191fc9b2269946991ec97216a4bb32a48a822ee83762ec602b2728a657cec9c22995e131ae8a9e1ad8a92233a02923cc6b21ad8a922a089d223c87761de81122ec5d7b7849d7a0da83827ce6477237a45591cc6b21ae87f98efcd628d7602b31c883d7f9c8de1fc5f3331c8849784de1281683527f95d938ef948d0ddc8f6915435b0dda02a0d69f320dc9d9191bc6b21ad89e21e0646b23aa219919e46282d842e81a6463104842284861e327886b21ad8ba6878645f213a1fe886a45b916885621e9405916d4222189401886c6b21aea219915c6b21ad810e2788779914c8d2627644f9138e6e39894b1913d3f239493f9912c6b21ae8c1e1fe64437a59ece1069e71627c6ba1ad989d80ac3767709f7e0d4a02987fc6b21ada1fd90ee43a3968e729108ab1911c9e624686b6360823e264644390c93f990fc91a35e86b62798236264643b2ac93e2397a437527a433380a42f1ae891a289642b39a8e664f864274f286c24f66423511941e1b0947d1ecc17e1ec8841417c99a2924a13230905d250cc2a2d08cf5190c9421bc463f1908a1218f42532e1825131fc14231f641f2209aed906d94a6558e5265464176d38c466c84fab0ae8fa9904c2ce1018a9e013575739597550e2c9b60e243c32bb83c201ba2ad3f9cfe64194ef73a88ef5903c7d2628640b2cc83350ccc0aa0cc6407202a1f9900c06a04863ff02783398fec19e02180d134ecada3428d398f9c08a8f963f72cc83398fcc09211ea3e58fbc09e01363eb215837d8f9cb1a0c863e32da89634008f0d158c9e637b455f15889621575e4327789e60494fb701886ce3ed815937cc0567904ac72f88df11f6cb0e2b187da8f7c05e79063db3118e358f5c6fe21888118f4cc3a21b88158f3cd623938e2d6e5c98e3918e4a2cc85a20d05b6b6da9b5e2189b956d4c8866d463cb21688666d65b5321b88926d45b6b215887a6da63c7026826684963c32728d4e29963a3317871620f476b1da8aea01c86f11e5c99e1e563632b88af2377603b26a8862292589b37e9899760c86e30c9d5638b89522568a4a136880d755d0e643a9046298880e2538a49429cc3241e8d6e429473f358a3610e2c87a1cf437776083760d7838a7555d8380e83820d59d8180ee3a27575ddb77683820d59d85776e03a0d49dd98efd4962d4940d8eee3ba8ef941622194018efc89221e94398eed48e503886651463b748e923e1409245891d83e1409879355cd568918a658ecc2c60b39f658ebc3e612463ab7e29e5a10c9ff9103c40e37163a764583e666d4bef2fb84018e8c36a7c844931249f418e7c3b289e639b6849ad61409a6585de1768e684221079eb58e6df9e1099e3585de09a7d1843679b6163858a1668618dae85e6163858a17636aa159858cdb6369a1618e5e39678d84127a4639710784167da639379ba06610a9f458e3cafa1134c0b2cc8c098e2cc163558e2158ecd6258e638728b8a498e0ca2e2218a498dfc192063804d8decd0220b8cf58ddc9c68a96373282880d8dbd00a3d9636b439904641e636723d8ba61e1636336f977e) (ReplayFast.packedGroup 6 0x25c8d9234395263ce95922ef83e6584850239ba0a59a4d76e433668f56a87a2581954a5858c3a1ea87a61019616571954a12c952613d83e681f668b2b88309373c672373666b1f087321b366676fa9b2639b9bdd40ad02a999a66a3998e4e6d0668768799da39b9a1504fcce604f641f90795c95f7daee21a9b195f6c02a00681215f4c02a00681193bdc05a3bd80d95f2c9e229a804e03d8779489d22659397ca54082a25ef57cb9a197e6295a6865f99d725f29bd25f6a68a5f488521e486fe25d89c20a497de058a2fe94e88119a2e6868d197e59a1d22659382aa5ef52275e097e69a192265ef668754097be0ab97825f96403025a40148ac07a1ba522748a92260aa852a59366833faa67f2dda2fd2f0c23a2f064bf216a4bd99ece029228e4599dc57214666735ac94be0ab969d8aac0060a882aa54a490f8aa890d8cbd5ae8cb957999bc02e00e819540ad02a99b8e5e39c9c0599bdbfe3989c0999ae6666d28e526ce66673958e6a39b9c0140ad02a6cf4ef73bd8065103c9ae103579b5e684a212e9815998c9a226b99fd997e4824cf665b6689916995c3125e8438b0548389994cd122ef664f0ff9d8a19e898288c664b2b08faa1b38fb23c066470068195990c2822608a2598fc5be0c4850280c663b1489cf598dde0e18aa2d198cc312122662f3189d95955c62a7838c469558e2d937c9e6379580f603852600ea4dd98ac31a04144d313484ba53d662796296cd974cd6e398837d92bce023884597165973184cc66684c62d32068816256a199604ce3a422881d603c01e00684062a68525602c0522ae87d2601c7361b34a53066a5d26bb889a6ce41a326f980a3da950629590aa27098068bd981222086c2031980e28c845293886fe1e48fc678381a10b9d81a8b498223938d626029d7260182e6594a62660388ce294a4ae604662721f8e4e92c97fd0b9dd726018e4e27682e629788ce60362d3606980a5e08a56380976675c971625c8a5a6049806391884e2338b521b08c2a6039d461bfa2d1988cd7a495661f8a2851d986c23e985cd82185a479984c7ce96a660f2368b9e3078cf184bc99a84b650f26ba50d8bfc99e8bf578790b97851c8c9ba1c842e721682e50bfc8760bf47d721987d53b5c8523b5424b09082498c8c9a28c844532148451760ce5a760660b1e98bf9981cd4e2cd66035748e7258b65ff97f8e6239c963197fd5d639695cd97ec76a01c86f22bf8de997dcae22c78ab197cc92208765ef35f8ded97ac04a009821d970caee8764523248891e1485b4f35ea2563778ba2187502b6d38e5a6d145d7175902930be5c230b9af1970c89297064f326ba4f1955c8569556553954969e17196c1979c5ea18096a5978c5ea18096bd2e4e50a5704b7f2e48b7d8d9c6fa8d94b7f2df8ab1977c8726b965d397495ba2279af1976cb2e31d65d77d99ffa1099e59974c89622495cd754cc1e75447ef30788da1fb4b0b27b8b0a5a765cf34c8b0993cca2a93c48b71e888b61fd44d313184d214747772e98775881e2062eb65cb40da385971de0e8f560570f9848530bc89230b5dff77f9fd20d4a05596fe5be43765c321b9ae594cc716264650b28ba5098e2ce028e2a31a86bc8d61a54dcf37e8829351c972373484738088451b5c8de0448b361b58d461df8b8a86b988d92be53292b65bf3de864996ee46a4fa4c2f2189b1d1c1cc2e1c165b72bd86f5952e54a59185f25a7654b17d86065e761f7111a54a87d8e2196cc5d218096c5965cd32132a5a1190c07a19064e7939968e125967958fc8ea07e4f8f3e38f0d20acd6220a507f1bf886696548bb22e907d17fc5ea17f860258f65af5df80e5335cd323588cd66e541f313a81f196ace025e364e31bf88521d05abf30ea595430c9be1778d66430509f22e909d6a6da9a22488626af5a9b6a6886e6a841fb04281f953fcbfe910842610ca069366cd9a1fc501f2398a51135d01e93884d653f492b1b0892a751c85275165a75e08625968ce9236e659f3fb8819966c4b212b957d965ccc24288819964c8f6340658f3fd8fa1962c5d217a86025a5492b94e8929961d566171958d957c79295765834048f3124ac9a228c892995fcd968af657b1408bbe85965772bd86e595cccca388656f3348e2195adb96959c3f692a54eb53a8485958c4ca9344bf72fd87b9957c85e20456fb5d996f976fcb5276f655b29d8c75955c95a4324a6b1ad8a69954c5f6177999988ce2320ff654f35985d236f654b2b88bad951cfaa022836d950e54212c84ca6056543660849663b579b5e68496147653f2d4887e330653b411900d94dca822a48bad7ccca921ad8a9e1ae9f318a1c9a28a16533097847194bc6c294ac3e683365272b883e1948c20214963432a18aa230947e329fa3411f7c7de27c87e1947c97225d85a9946d77e3d950db05187b91d6c75a43665172098a251c4c07608740fb1c480fa1e065130258119165d74a1b09721164c5961648991943c9a226d9b6d)))) (q (q (q (ReplayFast.packedGroup 6 0xe299c296a8c1e349864224c87fa401878e9715cd790c92fe14a9566642a306898871e8b0978208d82922798d7a7659daa11599d2242899212d84f67355a1f35e9d8d383d03640e8f222dd848a84b8c2a3498e0d647d91e3119a1d383c9e638366b70ab957d383cd7a3838ddd4c2d30a4c1887214a95699a8ce5226b88629a8a3d6783904640d90e629289f641066af155847d9a8c9ae3588a0a27c837d9a5cc461bf879260466330ab99c5976c2ae54e659b12899154cfd33e4ce84e5961ce623959a11920c2ae55a63df125a0558d2c2ae56162f327885b6172828204592098b0c2360a4818a8b097821d7932644682ae4bf62c35e0932e44882ae4c061eb0ab95811d7c2361d78291866c2ae6765cd30a480360108195733dcd2733854e7225a6f80e8c4640d9e0e18aa19a9245a6b2458d4e8f08e22698c07a41886ed68fca36414a34a3b05a274019e0e75159a73778de6094861d64bc86a424559b2c88bb54dece62199a5094ddd92e4dd937a14a959a698a2c268f599f08d82923c784e60518a26380868164bd59a8bc9a615b2e3c201e8d4e27289163798dde1878aea2e1a1ea8b5999d566da3e66997825b2992e69b8fc28d1959964bda261d89a6a68f8e565e096ca179865a6e590ee3e986a2616849664b559b0a895998bcd6ca0aa9a3d2facbea1ee62c30ab95998a9c9de8bc628728b88569b1623f8b0828188acd4693761b719c8c4637e8e3d3a5c6c221ea2fe40390168898e9688a8741601c9de1e14b672b098050b5c2d67cb836a77f42d70b5838277f49630c889622d95e1f787a1ce1cda1b585bce563588e3977cc7367f147271998c463958d621c95abf17a8d623958d328a15817045a211587c4a698c44ab12a8c3a122561b92093f9585c23a88f561334c85f68a1560700c803e06555f30599abd135d56612d9909130e59a64644bf135800612f97ba13394f112fc4be13095cd577c5ea16e959d3acc1460654ad310d8eb22b455c71cd8fb556ac23a415559396195d155dc4267d0554b2648be6976552735880e553dcc3631198d10b9d816068d78259481a28d19525068d4f60b9978206896510b9d782594876260782e6549d5060a8800553dc76260754d708d8282074829109bc3b689a4247315824503ac0ea043826e0415167279861a6214ad32b484368f75163311816685b8e2d382de0e18a90ca2568e2d276ce0a33490cd0fdd5c627696120aa94d63c7864e55d91625868e6e17a83f6587a30656a954a564850245986a23e48f7618f83e654951679ad9549373d0de43890ee3de8eee3e9863e9a8855d0fdc9da58482aa5359576458961a17a89ae39b8f1e19383f657ca6ba35895aa5528dfa6e58dce942837e43b8b42581888621e8fa658595de1a889e28a9811612894f5458c9da58482aa5358f1e19383f657c82360a4a6ba45991629ab961e398a6962d595aa5528212082809637e804e063960677ca6c73118792755a3d99aec9da5848a2e9ae66c3256881d9afcba237766bb0fd95f19a8c43a1a849db1dc95de0fd8762586a6ba56489da5858e6a1748d663d990ae18aa6a25878fc3295896a25c897699e8291280c6fe1e48fc1276c76258690aa57789b69ae959235983f6295a2f657c896a25c8976276960621482960a494d628e86fe1e4864e058a67a08988125878fee4118e563b090e628066bb1d8961a09382968c1954a193961e56a9b9639590ee3e9978253586021a8a6b712595259acc4b237040b702d8339383c44238384fd9abd78258489e6459916235e82360a4a30656a959255d85020fda67a98e852239c9daa58566ab1868d1d9a9e63640d6697584a6969a6ce2632d4f3b09382950fdcf3a587a69a5868d6254983f658595c61328e5e9a994d63c7864e55d85ea1a88f9218aa13255266a73ce961e9a6961a35883f658595c639786020aa96120e395de3d990ae18aa6a36e595a99a6d5c69a694d60aaa6a19a6cf3a58783f658595c6397952645991621d895aa55d865a959959208f8d829a6a4aa17894f6185a5fb0a489e60a0811603c84e697e818e2429c259a6ce5e3e4862a6269549959c65a39785ba959a2cd03dc23a03da211134d4ea38f43f70fd8f3a58795aa571865a55d952645991628b996129a68e62586a6a6535870253d84d293285e20b686a27f08f92185862a8b395919a9c2aa57143f7571a2e6584a6963858f3a587952656a9576571a2e69a6961a4588e064598f1a0c285b65848e6219687023b384d256486a20fda2cd9a6d612398865a17a9b9643b8fa61a884965524f3b45991629a6961a984952655295aa0f98f3a2fb95c6125a69a586961613da08639ca6a31d896119a6e69a8c195919a7d0c6065669b3cea69e2fba6999a7d5265719576552865e96a8d2656a83e6140863e3df8f46409669b54995c6552849658584f639aa0860f995a99a5c2aa5354f3b3cea68f38090ce25f8a253ced54a38087a61ea95c69a3a5aa13f95aa10190ce55d961a) (ReplayFast.packedGroup 6 0x5e0932e4c9852a55e82360a4991612ba2c267e81623c7864e155881a3fe8f3612183325e0871b8e99835155d7820cc82360a481628b099fa6458c4630e9a16683a306898838a963847d130cc4632e44a75e0a2c20cc99fa4cb932614a957a21a86fe08d829264581623c7864e66d838a41190e61299a163118dfa38d44a70cc978208599fe08d8292058a2c267e932e4c986fe14a957a21a838a3fa8b768bf99f23fe8f363e9991612b8f1e193a30689899a211f9a0e30e95f25878b525e89a1235e861a97e447f5e083328c199a24cb932614a957a64584ae3c7864e2c99a1217486a10e2d916206881230a8c461e3a68e68543330e284a60cc99be4c1852a9204333129833264292a614aa5d90ccc4a61c6a3063c984c228d821608d82920588f1e19383324bf931a4bd92f2244899a8bc923a12583e61a88f923e68fa23c88f76298847e121863e4178806135c55a1558ec1129e4321c64333085978214a833237299c90ccc52a1c6a3063c984c23c7864e2668a2a12992aa5578332213886e215957e55b93121af892e4058fa638384d653b4e0f1c6a30627882160458ba61e190323ca43331c6a30614a84a655792aa3c98f1e193905e40e8b7684b8d260cc8d7a383a6aa53b4e0f4138fa6135c4a217286a10ccc99a28a8f26417903a2dd892e1af871a8c1852a129955e4aa82360a4958235985d21038b4212a94ee18883320c480f6723999d12ac9e204590d9129ca2a266852a1c68f261308872417903a2dd892e1af82ae12a84a6135979e6748116988911912ac71a8c182363c7864e0a481623c984c221c905e0ab999a2668a2a40e8b7624b86be14aa26212a911a09c8096045999e0cc84ee73344ab40e8b7684b8d2635e84aa9aa979d12ad0363c8831212a8e0e674511b08da21216d871a8c1999a2788f266758622359840e2d090db03e87823cac97a667471b44887193c9d1220e282163c99a0a678931e4c699ca8c189e239c8e6e8989a0276a9a053c9d1220e282363c7899a28a8f263caa30689892aa39c8e6e436a65e30a8e424468236997a3060a481623c7864e1a1867a14a933e4c192a64cc92f2988a2e24828d26128831224ca58212252ab4bf92a9436d1223caa306898838a08d8e7239ba65e436911b55a911a55f95822789da9436c2361a1867a765933d3cad3464d0852a5614f270ab8f2630a9122130838a085a2c208d829267699be6428c3a6748f2a7658e029a390ce2868146361a4b635686da7544f2b8b082360a4a68e3c4a5aa4364f273c982ae6424f270ab84c221c8a2a26691220e282360a481623c7864e67699be8c199ae6668f2a6758e66674800612683e61218f263cc8b763fd892e205a34e1af878e1fb99c13cac9e221c8d7a459979e0c4961e3c98f323ca8b763fd8eee84b881a349895e2568de616d8569448c4c20e2821608d82920588f1e38991224c2887267299be6428c464c38e5239699d66748b9e3b386814c3e6a6417530b44892fe44892ab559930214a5123130838a39892aa213886e21588724c297ca2668a2a4c3953a91591214c3ce268b082362a582ca0b18aa2446930e4cc859e043963e16d92a6320920a3119d7a2d08b9e1c9933954ed7ca08d82920588f1e193852a54e956e31193121af892e4019e0e18a8e3638e9907282a6c14aace6213082360a481620ab97ca417903698d8c4654e92a64aa85295f2c2164c7931a55cc52a0fd44c38b084c14c4c20a0849c265f2460b18682810e2e2c20e284c34c5931214aa63255c438b130838a398990a130838a398860a37e99ad0e2c38a1c6d3464d0852a8669585182c60a13088621bf82360a481623c7864e398a6a2311881a3fa90462dd90e684b8e3e3498d5e35b99d69378616666460b130838a0859a0a39899c9130c38a218821608d82920588f1e19384c280e905e27d89f2682a3d64119912439a3d9130c38a08d82920588f1e1939036783862a8f58a0a130860a8f693464d0852a8d2460b3c782360a482160e284c20589036783a3d628286fe218881a40e8b7618a864e4a992aa64899129a8860a925a12e64799066468d2627986168c744c30589036783a3d6282862a193990a8f699d90e2c8621bf821608d8292058838a13099ca642905e738903640e99c27838b76206a12e30e8d2696a99d1130c38a90ca306218821608d82920588f1e19384c214a92a64bc92f64c6923a41784960f990364138f223dd8fa611f863e15386a1130c38a8c1a26290c8f1e218871e085a2c25e082360a48162193871a32184c20ab8dca54e955e542905e17484968b7904d1c6c8621bfa6b60ab8dca54e905e30ea2010e2c8621c7838a39c8e6e8c1a26290ca2c25e082360a482b6130868619e852a4cf8a960b292a64bc92f64cc923a2798d7a988871a0f9920a264831272144c30ad9606130a1ea2c9c9e676a44c324284c22c984f681c438b90c886226a871e08582360a481624bf99ca14a8a2a5599cd66758e666748006)) (q (ReplayFast.packedGroup 6 0x3218e7261598f60899d9630a8c6663383f23498d4e62098de61c85024098f3e3d2978a3dd9e0e404a1ee157863e24c895a11889f220743f3321800631998ce7658c2a35e8e02615864e61c83f23fb8e222f58c762c78dde25a89de28998aa1e3886692343f3140822649f92863d18ed23bb902687b853e2548d6a35c8ada0988df23b98e2229c8bfe37f879e0fc863e3e18bd1319dd9631a928a4a08c6610f8d7a380a2aa0628e220a48976260a3623ee8c2540cc00640c91220019d96318911940cc00640c82aa63350334599d9630a9031459c006448c2aa63d50330019032446c2aa63b5033001911a96a9031446c2aa436d28a777503335e80066d3a2e240c4eff43688623bf50db62a8856628503340c82aa62a503327282aa62e8556637502f00187623e8c2aa60d4f273c980061868f293b6d67626e988262aa3c235386de3c496764a0928a26589ba62098aa3538ed93e7c2aa5a04f2b0b982aa5944f270b9981e39b8005383ce0e6408e6e63d4e0f3958e6263c4dcb0a8953132fc2a254d4cbb1188092892816a3af8f092e6cbd63348c252e2d94e6608e6e398998e7659991273c9ce2994b5b0da8b121cd805a2b3a64a3ea8c028f84b270228b120da8325003cce600349632c4896129ac3c609c8631257c0721bb490b2af8da62d849070eb83091e2d446510878a14a9731201c10a11f478b1e287ee1d89bc11fbc8065cc87ee201973218099662419bb66f49d723da9b9a6d89bbe39a88662d48f9e6ad490720182aa5cc480751194425e09bb60ab852a58047ef0a896011e2c2aa6ed460b08586e9172c9de360861262144fb67384fa68399b68c19a16093865a17290e6480991612c86091c6c6fe130460b6859a0e6458c360a481621c68485172c4fa683a3066858e5e66d989a64544fb66da306685824e3ce864e673991613e867a02996b21a1829206299fa18285ca684a5866e5860243b8fa61a8849660d47271e38f89182cc464c9932e23d88ea67999f2812855667f45cb8c184fa09399ce0a4868619e93264cb85ca2e789de18281f6040811201397a2248a59a95f833a5e898360ada27a8e9a07680183567d0460b2778b9e685991606299fa31181d213a87861df97a225e870e0c0833a75e8be632045cb8c19a163ce991613e824e02996b20a4818a67e8c46058868619e864e4c9932e67986fe172848e07484ea60d82b65e8a04a8e980ce67f848676c85563cc8cd267c8ff61fd878e20745cb13e81f613e824e0298292062868619ea306849861267e99e63609a166458c464c9932e849806a8128ba201399fe08085aa0cb855667c8d9a1e98c8233f4557689a2fd13ed9ce55e82a202996b1135d0b626444a71028bee9a3447f2798609029d7820cc80a667344571bf886a206438b35e881220586fa30a899228784fd029d7820cc84a68c199a2898847e4cb932614a957a08d829264584ae08599fe8b085566838e6a68489e635e9d96302838a45984fa9969c8a029999d0e2d9fa55e9a0e21d891228e8162679890a11586fe26789920e29c9273a84d63fb45575e08332129a306668a26266d932e4c9852a55e82360a4991612b821667f89128b099fa28e81623c7864e2c99836684a3a69988d6615599e61bf886a0e28fea3fb8ffa3de8ec23cda6ae18f45575e083324cb82360a4932612998368e9852a0ada3068988b26380957a085a2c2278855600a809603d80ae1888ba61e188da67ca4b60549c3d155d7820cc932e08d82924c984a660da3a614a82b68c1957a8b081966679d6e70f815267c44a711f97820cc932e4c9852a08d82920848f1e685a5863979a0e1c086822d58616360809618d812111fc3325e0932e4c9852a55e82360a4820a08482168b099fa12999e6155884e21d885e68399f211f9a1675b89e264599fa4c9819629a809603d878616d8b422e79a12998872511fd7820cc932e4c984a66798556213852a55ea2c267e885e67c93121af8876683821667f847e3e58b7696aa6123499a12998893511fd7820cca306898a2c267e932e4c9852a55e855621d847e68345570cc978212999e64cb932614a957a08d829264584ae08599fe8b099fa3c7864e155895e253895a1fb9a168c199b666885ca201878a27e89f627c902e058978a3dd9e0e15a88161198649201c2365e0833212999e60a48f1e193a2c208599fe4cb932614a957a64584ae155894e25687ee685a30666885ca8b790151e2c2365e0833212999e60a48f1e193a2c208599fe4cb932614a957a64584ae27885561be894e25687ee685a30666885ca898895e24b89321af8d2623588065e2856a996811612aa2121de8b8a2e68ba66238baa0f289061e99cde1e2480708d97820cc84a667982923c7864e8b0821667f932e4c9852a55e991612b8556253895a1fb9a168c199a2172902d1fbd91667e8162311a63638e900642590e6411a34e20599f227c878e24b86be1fb9a0e2d68cbd172c5b6172a21204597a1155c332) (ReplayFast.packedGroup 6 0x206c6fe00e8a5625d875e2908292058881220687922d982e6301c80253d8c3a63f4b671d7803a290a2e66318c460b948fb1228d9e1d7803a23e8e561e78f6a54d4a07122875e281448b00e9782122803a1d7967e00188fa63e8f6a372446b2f5a55a11a475f00e875e20ee3463f0475f00e97823808a563f0896a25d89c228982923ee87aa9a7448b1d880390c3e29e98a40574969ee500ec30e015803a122800639892a24a7852919dc7a63e2448b015803a0018e620ab9535015c03a0c38cb60c3823e00e98f601580063838e5e2798d823b3a4de63b848a2e88b568ffa28216a454330788b508ec23a0a0448b35f8b7a37b430f19d800600e98f639798ee15098de59d928a4a08e0e0159836179830e0c28f1a2e78e0662a8e225e3869e95d8ce662e86c2845430f00e800619d98f660d8d2661c848a8a0830d122c222093985635ba1ee4098f423d5430f015800619d803a63d8e5e63b8e0e59da2aa1a786920a58292058818a63386823ca8d8216a8c4618d830e12298aa3cc8ff61c946975e2a1ed19dc00600e8e623e7454300e8e0e015a3c21ac85423988e724a7806663f454300e8e0e8f086b2015928263d806639798ed03dc67619b97fd019c9ca353a31d00ec00603d805639b8e7200e8f4a63e8d7a2939d9619f806693783f30aa9679019ce7261d985a4a48e6e63e8056994983a14085ba7398be610f82aa2c7856259e403b03d8e6e0fc806600e8ee5019c3f238080560198e223328309019c0f60fca43201587ce0b4869a8c1a3b6150403b38082f62fb8e6e4a692963168e7201986962478e6e6178c62380805660fa24616e8542344851a00e9785150ca461a7a156337a101019d85e6078e020158a7e2ad8c16388868660f8bbe8918afe2c0834216ea15e822a0327e3a152301831242080650fcc0f676583f239b929a12ad2960aa852a59f43f303d8e6e7658ee503dc0f663c9d9638082f6615800661c928a4a0805660d85ba14083f27398be612a90da3f58e1e63b8b1e8578c9e85644ab7658e020c28e22235a5f50fcc05638082f6001985603d98f260d85ba35e82e67658a4e3898bbe9948a7e2a3a4de0c2a25638896762778cca0fc8bb503dc0060158e020bd9856174854259d928239a98ee4a2821663798361a7823661c85021d7829263384aa058a6527398a26051852a54a819603d8d6a62a454338082f66158d66001983661c822687b8f563d0850239a98ee174928a4a080568aa869e21184aa349854112ace023c4a5aa388a33e276851a84044530168b650bac6c2114405712a8cae35e80561479d963c9861627980060ba978290284f2345901239c985620e82e5404c006345981a616883b0c49c8a08d82922648be62cb883a31d4fd73528d3e10fa43a4a44f4b4a38e724a042eb2939d9635e8f4a3168c5243489e61858e02147a4ca3f58dde35282ea0018e0208da42e0a487ce48c923e8ed960612883128079f260749dd93f5cdd295c4f4b160a4093c9c05632b8e020bd861d3bfc022011821d39ec06a0874caf32b876212a4caf12a800639e8efe3988cae5a04eff39e84aa32b96753b6c2720e6878139ec0560958cbe63d861e0018e5e63b80564a2928209584aa3608df2637a2aa09382960a48f2a160818a6338c4639ea2e262a855662e978e2888f8939ec18a633928a4a0851e3748dd63c18e7a62a855662e8c1e23a86421ff4e7b23d8e7a0748e1e3404e7b75e878625e870e2f9843d37cc9ca8f08d4e5de8dde2baa2e2086a315306cc1a3884cbf0aa800512ac4aa0158621319c27a09a89910cdc3369028d8e4334a076318e4e62f44ab015863212a800524ac78e1e48f8a62e47271bf9d46207872662e44ab5e0a306383444b1128261015c4aa3ce892a5e0805524ac6261d8805523ece6a39799011e7d8fa39598fd015c05612a8e023928d922938f1e189405700185b638386121868c660aa80063838c660d1928649f98f6615983628f8e5e35b866208998ee3b6987287b850237e8f563d897f63d0815628182860a2902614fa2723a18ada0158e7a37c44ab12a879e96984aa001879e3c9860e15c858a3bf8e6a39588fa595919e468967a5a090aa43490ce599966e30aa38a59c8d3224aa2e659a48fb0018a5a19f98fe23e8cbd3bfc0065d998e619f990239798fa42a98b22968e5e63e88ca23898d66308c4615544ab001879e3838e020bd879e001862612a8e6e4a5929a14a8ee70ab953112ac79e189800638398f239a98ee61c821663798f260d8d32268862608d98564a0928a00182921d784aa62a852a633816235a952912acba612a90261af8f4a404893535acd3238086fe21a8d6a4338c2a2068fea3b4cf424094d6b25f8a261e390262048ff63d2479f18686121e78762319d1a2467800659d8e72398967a5a0a6123809d9635e87ce59a8c2a3189b4e8b88a2e59b89ca5998efe59c86fe1b08fd62ff8e211e7c61289785b63c9861218687620fcd02e001864e0d19032))) (q (q (ReplayFast.packedGroup 6 0x49a847115bd26e49c852a59b42b328b85028b390ea29890e641190e23bb866e35b88561e4a5067558956253a1ee159856e20482b216fa3f239f8ee10ccc332595492b00ea2ce43a8a624388eee19b8d6e26c868a60ca50660b40f7038987261f986a61b80f635b803a94297fd13ec10293f818a0a6864e25984fa492924624a9875259e4fe062929e4a898fe24ac8d2079806a09244fb93f8236038803a35ba2ce4388eee13e85d759d868a60d44fb00ea2ce4388eee35ba4fe08d8222001a1ee0aa9655040c0e213e9856490923e618984e610852a59689b20409036175985206287271a08299175cdfa00ea5565fe44fb1a180e200e824e19e82920a5a4fe001816219384fa17598ee62e98720b998f26338dfa3118d8224aa3da43990461c9a34e20798aa21386fa2778b9e17289921e1979a0749cdd175c006259926649a85d532fc2aa59a496709382961938292058a4fe19e868600e88fa635986e49b92726348d828128dfa632899a040903640e862a2dd8e3630a89668bf98a5259c8f62e7a2e23878cf123ec03a21588fa783904640d90e68e189529428e3237e97fd23ec7922158a2e00ea34e2048c46253895a8d797fd13ec0e200e98f6640929e4a898fe63198da360a04a215879263a905e40d9e0e921881262d86fa27788f67478991068c0e206884fa1a347b30aa852a5a044fb0388d6213e9872610986a09397fe93f80064de986d13ec4fa19386720a5824e5fe44fb37e8d62038803a41090e243990ee40290463e9875e63b98ba615824e13e82e60a4a4fe00185ea05898ce1a8952624a8ed6311979a637881e62a8112271a3651d7c03a37e904243a8a6226b8102499926a00185d70aa847314a9669040c03a8e1884e215887a040926e49c852a00181f30aa966d040c68693f818a262824e09087b2490923e612804e04081e5068cd66038803a1d7847207c81a21ae928a90b924a498926a8b189ae37d866e28ba3ea49c41f3359803a4a0928e497924649989ae8b38dfa19b8a2e438837e3bb885649ba4fe062822208d81f248c919e175851d068c75e00e852a068965e595a2ce19b85c6140800637396511d7c0e21a3d8f64a792a214a8cbe5a0447326d8d66038875e11c852a0388d6626d803a0689676597868e59a447300e928a90b924a49a8df611c475f00e928249192661a3cdfa11cc66e28ba4f5068c0e200181a20aa9871068c22600ea2ca3e840e300e80e21a38f6a1d8883a06898fa63f928e4a4852a59e983a089a2ca61d41a38d1883a1d884726f48f6a2958a5a25d88fa1d781a123ee312259475f213800600e88fa1fb875e6364b674399046751496700e990263e98d642998c11c6cb5220a468f1c680e200197821d8803a1a394b654c8a560898d6626f84725d98a5a25d83f60a48912058896654b8b522d988b25488a3a1bf90c12d9ca5625d82963f08681259d7660fd8912296884e11ca2f68b995225478a3a1bf8792259468f5e0876229082e619782a259f868e8b997822d98fc25a0468f29082e612b847200e84f60a8967a3458dca5a040e31c68006038950e0a8978259640e31d8985e11c803a3da9bd261698525e0965a038883a61840e318088662d489b630c80e21a38a05301ce0287d471b1c6a3063014dcb3808d9e1c78b5287da13d301c0063728a420b9824e0a48162301978254d82a25a04c0711c803a3da9bd263f98da12c8b52301907d372e3061d8990135ac6fe2198c328dca3cd1c6c71a35a97821d8967d35ac006345ca420b997823458f6a11c8a5a59e884e23e4d175e08a420b98666389803a52d84ae2d9967a13d8c368528c7a32ba20a5994caf22688f92d9d782358803a42a96668bda2e659b966a059a6951c6c71a00148c73608ba21848ded1c6ca420b986661c684721d882a22318f6a8bda2e654c9512548951e3588dfa3b548c71d88472199803a61d98fa54b8dfa6e58d621809bd243898d260e900a3b5952662f901e638471b09382922318719281cd62180a51a85b471b0588a420b98762001847200e82a219988fa61e953237e9bd21c698d523ec6669ac463b18e868b08985021a2481b34c8d66171a3211d6c07a1d6479f34c87211d7c6fe21484b230ea53e42890c91d0c11611f44735e0877211c98ae59980060a88f6a54644731dc9666001875e1dc874211c475f0a895191d0c7721d898b21ef8a4200e8fc262d8d62599800618082e6122c4b2199a2da84c44738d198a100ec48a32b803a11c875e1dc98b511cc03a5d98742122875e5e08a5a1e7881a63a98da23388b2232953628198fe0318471206ccae122479f122875e00e968259b8e4e23296791d0c48a1d7803a5e0879e1d08cae5a0479f23180391d0c74223e80051d0c0c61bf848a26d8d9e1d7881a3fb90463f390e61d187423688b522d9879e0014b6700e9766122875e2d986c263a8caf39580052d9c03a8b98a5625d8296193829225a9766200848a367875e2d998c638f8df688ba4b5) (ReplayFast.packedGroup 6 0x31d8fa13f5e4323824fa330e8c8628ea5364f1a0e28169d221bf88661188ec29674f9f0448c8612e81022a780422a48f9e1c7a5364af840631d8c3a83883e60014f9f12e93f226f8dce45193c68c18e0b04084ba32188f24f8886e2a793f290a8a924fe8c6e37e8c328f3a1c243a88de298a3864f241133218dce45184ba4fc81021ac86b62d08b524f188f204493e290a878221b89c64f6a20e4c04dcf373a4323824f4b0a993e1382c1024fa887612e93f24fe8dfa3938c328f390ea2988e0a4f8905e3e74e0b4fa810212e93f24fe8e4e30c8dfa8f390e23f390e6411909a0bf93c60e38e0a4f242ff21d89b62d486fe0bf4e0b393887692c87724f14dcf12e810290c8f4a1dd80064f1819a1ac802600d8a56382978227093ca471811e90981523734f4b4fc93fa35893e29138f493e7d3da0858ee53d2d3fa3d2a1e23b94f4b21c8dfa4f18f2a27c91624af4f2b69b92bd1ddc6b21ad89d223b87753c9c19a3c4c04200d8a5625d8cbd0a7c67e093829d3b9c2a647144bb12e86b2009804a8f0821d33ec6b21ae9fe5201c8067dc9f4e1059e3d12ec4ba19dc04200d8cf912ec76212e867604049677e3a102104a08919dc6b22a78aa62ab8a922a093e28f093da244899a28a89664f1a456043a4760dd884e91b93ca4fa8baa1e4a43a4869d82417961a4fe903640f822208f8a4e380978a7839a3e4d5864e4c0895a19d49674f886b28f093da2a78aa62ab8a922a0896690ea5ba4f28ee6401a2fd3b9de0e9218ee30588349259c6b28f093da11c9ce24f244bb25984ba38d87624784e37911a43e32d4d171968d15259e4322594e0f0ab83f5259ce0e12e81021aca3c225991fa4768dfa1968e36417903618aa3da46a4e37040886e91791e9383e43239884ba47e89679118cb512ec2aa1d889662a98aae2a084ba2a78a92040876290e948e90c949e383940e0a8917691a94321558c462534e330939cd1383e1fe23d8dcb0a8917512ecdca1968dfa040876212e90ee8f6894f0aa92d512ec6b28f081021d8a47e372865a28e8fa63cd82a20aa917625989124a284ba50386fe383937209382924b58162311a3dd12ec6b2277894e4dc85ce1a8a4aa12e948e8cd9221383c226545a2cd372e4321d882aa5274d1737e8c3238d49671aca3c251a493719f8a4d040cdca383896647593d24e5865a24d935e040931524dcee224d90ae383896647593d21ac824e345945e1808d6226f8dbe3499f3a51295264c54d173608d1524dcee238393d218a939637e865a6e5a2ce38c945e4d78d5e27589353b8c9664758ee24f44e0f25991d64f48e0e3b8c2aa5144e0f4f4a4325188e561d8945d382c8e28864dcf0319d41259c9665e09451259c966372e4325184967259945e3588dca085944a4f48f1e90b864e37d931638c85ea96b4967085944a28a899a4f4896690c94623c7a42e911864e37da5d24d74dcb4f48e6239b946290f945d345c9d69364cfb08d8cbf0658291259e45e5158886224889e508940691d915d253cd8224dc24e936492b213a45691648fb2878991201c80610a841e81b48077a6841279d47b378e9e721089ecd1d9d98a1959ad91d7db2630e99551afded236d9eed1a3c3ba8ab467714085be15942ff0bfa295112c99e112a2fd190e2ae377463b005a645175de9678e841279c456f08da4fd12ac2da7e343f317099a90f5c3d687983e107cc23620140f7038868e00180f619686665ff40f703d83f207c84a913ecc3238241f313e85d600e86820a68162062856e07c982e59a810261345d7093829293f816232f81f323e81f115bd86a23e986d13ec2360a48f1e93f81621a0854a15b84fa1d78d6261a986e4de97fd15bc236985a44614a44fb63088fa63544ab03892824a2987260d84aa14a967512acc8600e84a90fccc86038803a11c83f24a0987260d852a59d84ab17982e6950a2da626447390b8e1a91c43f30aa8332038803a0fc965e4678dfa11c867a1ca8222263824e596a2ca5b2967d11cc3f24678686812988259c8a2a11c824e42d965a01ea5d22c1886e59b447300e829293f81620ac966d0fcc03a08d852a0a4821693f816249d926e0acc86e30c930d03dc0e203d80060ac98ee4a3929214a83f10acc0061a180e200e8c1e23aa46a3e287fe28887aa1e886be0ac928263d9872633852a8128dfa19698de62082e68f690de2dd89363498e210ace46a00182b24a787b10acc8ea30787fe01e8f8a1eaa46a001803a0ac824e08d90b6491923e467923a19681010accf8a1e887aa2888a1a23a8c1e1ff867691a80060a586820ac84aa5e3864298389de95f8c810acc296193868600e89ae35882b243890ee4028fa611c860217a833111cc07a37186a22d0848e33e81f63208a762a58d962cba04a26487661bc42b3358803a6e58e3a61b8c465ff41a319b810335b863a8b340f7038868e068810213e80f6038803a35b866e8b390e23bb82b24a0928a14a85d50acc03a066892a0cc856e0ac9266)) (q (ReplayFast.packedGroup 6 0x432434304293910bfc9de1e0412f049812e042913619d82a646f412f042812e46f82aa4e2412f04281024e28aa62ab8a822908a9e2a4a46a4eca43a91d938e21882164e7905e40d862a78386fe911934e04ba43e4f0412f198a495049c10a4ee411b37e812d044c3e6311a0f9042c10a049811206682a20468676478411b1dc8119044c4ba042811a0bf811204981021dc835e39a91760dd885a90c949e6e58c32439909a95883410ddd17633e94310d7d17e23c948d0d0c8f24a24127042812619d833f0aa8341049c1260bf89ae0428e6e044811a0408cfa043847a0cfa50621b94390cfc9ae39ba3860aa91cd043ccfa26b8e6e085810e24aa46e2d080a617a833e40f900a36e8dc634c8d664d9433f8e1905e50a41270bf810a39b811a12e81020aa8e321018c6e37e865a11c91aa8a191cd044c2fe046810a040833e044812638c43430ab9101049c37626b8e6e0aa8342941a30640da4c247e41130cf82fe046810a1ac878a04491e2180835e8cd9222049824e8c18296253949e19384a2103e2da6e5435f042878a046811237291e10cfc2fe046810a0cf87760449372478a5b219482a245d88f604989be1ac86b690ca42e5278ca637d882a25da2ed044dd72044433f0bf811a04284ba040878a0cf82aa46d433f19485d235989ae39b86b22a480360aa82ae440a33623d83420cf862e4668a2e215a506103a046413835e8b7478b04687770dd8675044c6b200986b600d89d21dd88ee0444407278a4ba2ec42ff12e810a0bf9496040811a280840651d94961e294a60dd82ae462478b5258a9e2a98aae2a48a8290e886e1e242ff12e811a0bf91f275c8675281ce5e34542ff04284ba0bf8119101ccc6525821647c82ff42a88f2101411b04284ba0bf8a060469496331c216280411b28182160464bbb3b490b1046c4ba042811a0bfa5362ee810212e8b5e26b847a94182aa11c91cd11ed03618a9b9611e4c6f90c91f92d7ca9e2a98aae2a48a8290e8c6e5294a070bf811a0428a062d78e6a31bce6e5234b5f0bf811a2d7810a2818c6e505948e51c943a408933531bc2fe0468b5e90ca3ba23f81021ac8a9e2a48c6e870a1aa30ca4212d7c10a04682fe28184ba94d81022a78aa62ab8a922a08cc6502947290e8b5290c8c6e2d7947d331c10a04682fe2818102331940e505886e39b905e40d862a6e5a4325074cc70bf810a0468a0694381023418e6e28a8862292903618a9b96331a43252a4cc739b8b5291c8bfe33184b21329235341c2fe12e811a94d8bbb764a4322a98aae2a08a9e2a4948e90e81025278c6e2d7cc328734a0712e8102529949639c886e51d878b417903618a8d1690c94b10bfc11a042a4322d782fe12e810250694b23978d16439904641e847250f42ff2d784ba94d810239a878a19d8bba1969b9630c90e24398fce411909a28191020bf91c9281cc3239a8a060a8914d2eed1960a891f91e2ce6a2a78a8211c8c260388bba1e2941e3008b528724bbb1328e6a6e58c32439909a2ee9402216a4d12eec8663414b5f90b8df612e810250594a652a865a358847250e8ed64b749ab7fe9efe107a0f5204cb52785411b0468f6a3c444070a891890d0e46a473411b04284ba040811a0d0941a50389ae90c941e6e590ea298a506500a46a0ab914d0d0c342101810204689aa9419036783a486058810a12e88120d28a030aa91f1204c9aa941903618a9b96783a486058834a11ee4320aa91f9101c1020d0811a04284ba101a44a0ab9155101c86291a943e101903641782aa50a8216473440718a9b9690c87ed0d0c11a0d0943291a8405116c65693b440704086fe042917621a84063b8845a3e48f7678388122838a0a4b5865693b9289116d17612e949601080364b58196195845a174937208f8291116e49e4a244070a891e10d0c4ba040811a0d081090dfc8522804343214879252586fe0d08292058881241190e66e5a4350d0d496088824e4dca4324cba2ca527411b04284ba0468e6e049ce5690d411b1019495044c11a1de410b04493e204291463b9810a19d41130428f26451410b04284ba04493e248693f21ac80262a48a8200d978275ca3465d991c64f18bba049a4262d780ce77e411312e810290c837e0d081110dfc86e2158f9d0d0ca2e11c93c9044d3f24fe8d6237ea44e26b837e19c92bd042c4ba4fc8102373914604491c65e093e20428342101e43291343431aca3364f1886211690360d0862a4fe84064af445b41782164f643431aca3364f1a30613a8a9200d903678392be0d086fe91a93ca414a48611e845a80b410b90c810212e8dce451811247197822a793f24faa42a4f889ae04286b22a493fa31b8e0a30ca53678793c5044cdce45184ba04081124fa8f2a3da93e13e7e5ba4f24f2b4faa5ba4f28a2e1aca3364f193f290c93fa9138d623ca440737e8d623118e2d044ca9e0108406373914612e93f226f81123e793563f582264af93f24d58d6632181022a78a9200d8342) (ReplayFast.packedGroup 2 0x43938e9a8a4324f0410f0498d9e19d8406043435f311866638e412f30c8e5e38e4127049812e04293a9049c762049412f049812e04293c24e2a43e0d0c2aa46f412f040812e0d0810a11e837611c835e4de92b511ec10a4e2447339893890ddcc464ad435f2158a2e254895a29284da))))) (ReplayFast.packedGroup 1 0xd0c10204297824ea410f3fb90e235a4103042938a0d0810a4e2812604082363c782921938162))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,9293627408785417),(1,32812),(3,16317984118961),(4,7316170302288301060),(14,66092),(21,4402844252124506636),(25,8777498683338914),(31,101029),(41,78388),(44,34291142295),(45,30922330279),(47,17138985554577),(56,115244),(57,6777925770109284405),(58,1163827428867386590438025),(59,3500750621911618697),(61,66658860),(62,8177644760814215),(63,13357122396804),(64,54101601),(65,2273100447006618365062),(66,54101563),(67,14786179920862793),(68,2198229504855668186669),(70,6886012573893041723),(73,54101624),(74,13766483845257),(75,6885976769963000382),(79,8742042127131304),(85,219929),(87,32125832838),(95,3735817411837107844),(96,4277481785309874312),(97,62212740),(104,4512334934207001),(105,193305),(108,6838365632402564),(122,14311925762056),(124,33464595089),(126,16589355561617),(139,14288569147073542),(142,14868143214727),(145,8495610722096329),(146,3754291408356056196),(148,4494115958587740834),(155,61170341),(167,66940558),(172,2310319202811289102),(173,87695),(181,2143575159334315774473),(185,25189420),(186,850138490570293909512),(187,17144231340728),(188,10280715587439108),(189,66974903),(190,86181),(191,8776878598490248),(192,51728549),(193,31316855428),(194,33484296376),(195,4439156316495236758),(198,15903245291158),(199,121515),(200,10351220965264902),(201,10351222039006726),(202,10351222040579590),(204,13032773656),(205,34273317031),(206,30914203270),(207,13420736856641),(208,54101657),(210,78478),(214,8174891275718697),(215,6886012573481468463),(219,5316783586016496644),(223,22972458637897),(226,1579626858343231381083150),(227,59087561),(230,64329925),(233,33616143499),(240,61164169),(245,3321064998818615430),(252,1071571583011858967065),(253,28491950096),(254,10492233332577802),(255,87690),(256,119979),(258,104107),(259,1182883711112241246256),(271,8777776389260450),(272,4602449191089046690),(273,34291176167),(274,1533938094001368072),(275,59855013),(276,22279223282185),(277,11759150042456590),(278,5660818100069358106),(279,1921456566119264700936),(282,16524814687436),(285,32260842151),(287,17133872688264),(290,2310319548550901807),(292,1626381699705941283364),(297,130731),(298,1700312791808406477353),(303,32256368689),(304,605636478632801317969422),(308,600867924286513335784462),(309,2272848033494998783108),(312,8177645703238280),(313,13353361937542),(318,3811562971044455161421),(319,34291184366),(326,47802002),(327,44062760),(328,55405747),(329,63530642),(330,26080785041),(336,63282893),(340,1182775520544474558517),(341,7570571696713),(343,10911423485731878),(344,17144228180121),(347,54342289),(356,7614282086575795),(357,2346562741221358864920),(359,13837351070865),(370,33472999081),(373,3320853479569775116),(383,11565304939065),(386,14045668520580),(394,211839),(397,17144230548152),(398,27686674053),(399,21586252686378),(400,4494256556348623492),(414,39395979),(417,74375),(418,5588619562386745881),(419,16861145404036),(421,7444102815021820438),(431,4403688672367798284),(433,17556947710136),(435,11406618723912196),(436,11406619797654020),(437,3844293517495321745),(441,15696548434117),(442,14595962014340),(443,16313948932740),(444,15696547383940),(445,15696548432516),(448,8777496126637209),(449,72396240301585404421688241439750),(450,16933634019990),(452,28497490066),(454,605636480077699454630968),(456,572496795310984978772502),(457,66677902),(458,55652491),(463,1182883750152165175352),(464,17138171851414),(466,31319215759),(467,8671395410446998),(469,8671395412546198),(470,31327623365),(471,8951003663883840),(472,127713),(473,8952240609985087),(474,31328406153),(475,11971013400369717),(476,115401),(479,15970888681608),(485,2093475991198667276),(486,4331345753986341440),(487,572496398676731505160726),(492,4257883677039548940),(494,16108059989642),(499,8989158978978978),(501,1191853721862360306246),(502,1035020965675075127821),(503,11688643994617868),(504,32677944012),(507,8950866227009601),(513,6697148184820781),(515,11759150178276422),(516,4184134341166928392),(517,11759150178276366),(518,4511927725485621),(519,11759150042745870),(522,1182883750150548782136),(526,66962065),(529,34288803473),(555,28240353994),(557,32408444621),(558,7473339381654148),(561,17143552896681),(565,34289608370),(574,17281662946454),(577,8777707387441829),(578,6489730302651714632),(579,1135511821040745456935048),(587,23376993233476),(588,23380215509077),(589,66974391),(592,16593115471465),(593,8601511335144137),(594,30657321157),(599,16313948932745),(600,1108825958292836601350),(601,1700313221869791634477),(618,8315216169326637),(627,32805062809),(630,8988608137093794),(635,13238136269205017),(641,13449172698825275),(644,8495405637407428),(645,32140284620),(658,12393708111573072),(659,66974398),(660,8459669328920593),(664,220001),(665,32805857988),(666,33334583945),(667,31729223755),(668,7011619336587609122),(689,62215823),(692,1966246203561613828),(705,27836909713),(706,3470730586361113378871),(712,16042699105430),(713,20217633197577),(717,32805067465),(718,14321487285393),(723,59089038),(725,33468265096),(726,1967268544432590345),(727,8742247068402241),(729,26334344288841),(732,12674635349135400),(733,213845),(735,4367979984651125922),(738,8460634635427886),(740,255364424365244523034896260624),(742,16455824414897),(750,13272488476438069),(751,63532211),(752,40182407),(756,7786520223157097514),(758,62248658),(761,62772946),(762,16451657373322),(763,122539),(764,65885834),(765,14183645927050),(769,17556815598280),(770,32125832847),(774,8812892973533828),(779,8458432382542400),(793,16933228999321),(798,34154340046),(799,62740111),(806,17212950832818),(809,66677910),(811,2292093694842789393),(813,66677913),(814,1838984329984744970),(815,14176382686342),(821,605636460900289430188085),(839,8777846443307177),(840,30914203279),(846,13096848471385637),(849,33200091784),(853,33614573781),(858,6893260554543341129),(870,7473408101683332),(880,1173551972241622196271),(888,3320639473026358829),(892,8777846043804834),(899,14587881891905),(900,14595962014345),(907,13449243308649582),(909,65373849),(911,13449173917031486),(926,28494079113),(927,203559),(928,276136600307031751799606276),(929,7732335187937758230),(930,7335878509758284834),(931,6795092920142672392),(932,13273313110945840),(933,896255350616587514376),(936,207625),(938,201485),(939,16524812854478),(940,14183496228486),(943,207631),(944,7588219999861902358),(945,7786378383466204182),(947,33481125529),(949,1173570162493812407343),(950,2263913103353794097817),(951,62235850),(954,8777913827689634),(955,215863),(957,665327331016819347974),(958,27971641489),(959,55658136),(961,64311461),(965,153383),(966,4494186878171710626),(967,97433),(968,211759),(971,7659993914521963534),(973,221999),(974,97463),(976,213813),(977,215861),(978,15419352035857),(979,222005),(980,12393710260369481),(982,290681581417453893118873634),(985,6777925770116633144),(986,63292049),(987,5588725115503012374),(988,16593123120273),(989,211771),(990,213819),(993,222011),(994,32400315537),(995,188199),(1001,222017),(1002,20217631100425),(1004,201541),(1005,1804118820294498826),(1006,33609588429),(1007,208709),(1008,66962124),(1011,215881),(1012,62215818),(1014,16314218419850),(1015,7614279932783750),(1016,217933),(1017,188265),(1020,207697),(1021,219983),(1023,172869),(1024,208745),(1026,215929),(1030,64309892),(1033,10844766802308661),(1034,17488096116865),(1040,13449243308651070),(1041,217935),(1042,125605),(1045,8670227165942407),(1046,7155734524663464994),(1047,24206461151824),(1048,17211733940933),(1053,11757088459230222),(1057,17211733942989),(1058,196431),(1060,11757088458445326),(1063,14252498297486),(1066,63292105),(1069,13353361413252),(1070,30655221957),(1071,6486524062937736),(1073,55652487),(1075,66972910),(1076,34290131663),(1077,8596684682844709),(1151,3500503506673273988),(1152,217903),(1161,33330098216),(1162,28507738309),(1171,31729223819),(1172,16864779538629),(1173,17144230531737),(1219,1182883326286264049166),(1245,32260022326),(1246,2291987043023356463),(1333,14868149514897),(1338,6903389177123722254),(1343,6486041937866797),(1353,6777926182828798005),(1362,4440002735635012758),(1372,7472440244742160),(1373,1626381703966952278029),(1380,8738250566955536),(1382,2217814680606336962710),(1386,8670227166728839),(1393,970258182476773200905),(1399,4473984290415471120),(1401,2217217242806245169680),(1409,27691655311),(1412,2310108439505037849),(1413,54342279),(1422,13449243308358715),(1432,1071499419523797518348),(1459,17066897764409),(1470,15482305413144),(1477,14595412521561),(1493,2346777079532872565272),(1497,115413),(1498,34291184318),(1499,8989020060222626),(1500,60140233),(1501,3470297994299720101929),(1502,17143962128088),(1503,196473),(1504,115353),(1505,8812892976159882),(1506,211767),(1507,33618518733),(1508,33484271767),(1509,161591),(1510,15415736566321),(1524,11565311006345),(1526,13766481745545),(1527,4042487003575779345),(1533,577218187782886806533142),(1536,76815),(1537,8776879538801800),(1538,11407241090701833),(1539,32527701669),(1540,605636407630738981682190),(1541,13837355266710),(1545,7436571499900050),(1546,54340747),(1553,4602202692574348450),(1561,17143962103977),(1570,4367909821669803170),(1572,6777926182836940856),(1573,30657319109),(1574,13449243306260015),(1575,17555867672259),(1601,11760048774094350),(1611,11757019067589134),(1631,4583130481444576852),(1641,603209015193380706147976344),(1642,1071571583011859230261),(1671,2356454056204054389922),(1688,17211733938373),(1690,33619815112),(1702,8458432382542394),(1711,4476742682313269),(1747,4602449328523537560),(1748,7262026296771153),(1754,8458432946422353),(1765,26267917517371),(1780,59088529),(1799,3470297994296363876917),(1805,3665026610401862),(1846,8531211309384866),(1848,8809134463561),(1851,3320920948003073589),(1882,13491064834053),(1884,59085457),(1888,2291811122908271675),(1890,128683),(1893,66974446),(1898,4602449119003894946),(1903,6777925769435049497),(1909,55153835),(1913,17143959761047),(1916,1921997983236976035849),(1917,16864778488452),(1919,2143575159334322085929),(1920,16452194244239),(1921,13449173777284155),(1922,4494186803127207065),(1923,211791),(1924,8953353438332561),(1936,8775843361131652),(1969,8777708611137713),(1996,17487013709454),(1998,32808217284),(2056,2092913248069249586),(2057,13449243307570735),(2058,33484286660),(2066,14663329322118),(2069,2787442124458158742030),(2113,1921674146826020216337),(2118,16592586236049),(2121,13766483841670),(2123,45664485973),(2125,1948797853169390665),(2126,5911824443227778568),(2136,8600954451063346),(2140,4402843839820242997),(2141,8315766739854381),(2147,1145039672863351646028962),(2155,2356363878522562372770),(2157,13449173369910831),(2159,7047339142091398),(2165,4367592540483716258),(2166,116901),(2167,120485),(2171,5588619768545176086),(2172,8530935485400226),(2174,6597218146119605291),(2177,2291727934577092434574),(2178,59088585),(2181,16177317121166),(2183,8389854532038313),(2184,33750620868),(2185,217929),(2186,17143947145864),(2188,65643691),(2189,33611404939),(2190,8739488605966393),(2191,3897948512400512136),(2192,605636479971939107771462),(2195,47802021),(2196,605636479688952568639001),(2197,17556950855864),(2198,204661),(2200,93363),(2201,199463),(2202,61165733),(2203,59853444),(2204,9857678894707208),(2205,17143548965047),(2206,44124804),(2207,48587429),(2208,125619),(2209,1182883748497923013679),(2210,27025822361),(2211,13764334260870),(2212,4494186183313417382),(2214,8777846453809353),(2216,91813),(2217,8777841881485974),(2218,30102542361),(2220,33750622413),(2221,121509),(2222,14663329328273),(2223,8671258779161238),(2225,27836125841),(2227,26268053304887),(2228,3529349439522477219342),(2229,17279518606498),(2232,17144231355081),(2233,63292109),(2234,97427),(2237,63292111),(2238,64842931),(2239,45656349257),(2240,2310108438563416601),(2241,130743),(2242,28501160068),(2243,5588725115503012377),(2246,4602308384607536290),(2247,4494186806086561954),(2249,4472645633665426960),(2250,4476745906694712),(2251,7893825645209104),(2252,4403688128114876458),(2254,4401717383694146085),(2255,17211330238611),(2256,32274487459),(2257,59087505),(2260,185097),(2261,271296174662301883736263684),(2262,33350342356),(2263,605636407174237379394619),(2264,17144229513944),(2266,13484357070920265),(2267,7588573703043322424),(2269,8495405234754184),(2270,8495682662785167),(2271,7296518382493316),(2272,12393710260367437),(2275,62214309),(2276,3212767088511310378),(2277,6274934884555307),(2278,8741141899952179),(2279,46484105),(2280,16592452820682),(2281,15406061345323),(2282,8315628486154788),(2283,1626381700530844226084),(2284,21911065636),(2287,605636461217432907840571),(2288,65383108),(2289,26887663241),(2290,7895344994361935),(2292,6020791612624887310),(2293,11758256689549838),(2294,6886012574018337839),(2297,10351839440555529),(2299,3500680253165605508),(2301,32122162822),(2302,4757210232670917124),(2304,13766481747593),(2305,3377775690813640562191),(2307,3681981670456842253),(2308,11770662554756),(2309,4584397118033920047),(2310,8953903039414318),(2311,4042272049052555840),(2315,128195),(2316,130755),(2318,2236279510273802961521),(2320,4257884090161715724),(2322,63281859),(2323,17488084271713),(2324,17555867403921),(2328,4257884074858010149),(2329,4257884090161715749),(2332,61971139),(2334,16929735394966),(2338,17212002375823),(2340,11759152459977801),(2342,75406),(2344,59089047),(2345,34290362002),(2346,5769118896702910509),(2347,66971884),(2349,2310319074074487789706),(2351,1182883608859946286094),(2353,25924320133691),(2354,65622181),(2355,8597236050315788),(2357,33607463051),(2358,33074284182),(2359,17144231325849),(2360,5911824375046506504),(2361,16513092575768),(2362,7047336037483065),(2363,5660817893910927898),(2364,23380887906869),(2366,31865280709),(2367,54340753),(2368,3176524284948405805),(2369,12393708110519885),(2372,5921439236297348),(2373,17208109801103),(2375,14936870577318),(2376,124083),(2377,4277482336005998728),(2378,3536812256348888621),(2379,927154112727697828109869),(2380,8671258779164310),(2382,174927),(2384,16522764386865),(2385,969752721797568008708),(2386,11565304938553),(2387,6777925769841639991),(2388,12527377612857),(2389,3811562971042307414575),(2391,11757019469455886),(2393,2291808919449528877),(2394,605636461778523940220973),(2395,17212681608881),(2397,16315023724741),(2398,2235377094604347174453),(2401,8741134788231732),(2402,12527377613369),(2404,8495682661212305),(2405,310057460283305052101175853),(2408,1182775451479786942512),(2413,16315023723140),(2415,13484006623171610),(2416,119461),(2418,14504770435850317),(2419,6777925766082752053),(2420,600867545352616945155127),(2421,8315216169294372),(2423,3718009644050841617),(2424,8947292814213689),(2425,7188073526886969),(2426,55674520),(2427,17142348886200),(2428,28509548676),(2431,8953342546199056),(2432,4476024992603095568),(2433,33476156105),(2434,8812479994763946),(2436,8989158432670882),(2438,33468270233),(2439,13837216798760),(2440,17556950045337),(2441,17066897736249),(2443,34290918095),(2446,28367716402),(2447,1700312862383578308137),(2448,8810963589477000),(2451,87697),(2452,64318643),(2453,4041142845100285479),(2457,4584398366531976270),(2458,5840507096467247620),(2459,27687461007),(2460,15413601658904),(2461,25684174482),(2462,17556539283599),(2463,55991114313),(2464,44985260617),(2465,8953903039446068),(2466,17143961078456),(2468,8988401584932002),(2470,47788671),(2475,1426727519482543702814222),(2479,8777846453809321)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29105,get4 s29105 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29105 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc086e6706873a74080de0c9887a214887e6f594862b6883d037c1d2706873a74081da28687f203788928f2942e6e4883e2b69d0632a9d091b9c1da0748a1a1fc87c61cc872e70a86e6037c0de6eb46e70768a1a1fc81d2224a3ca50b9b9220f8ada70b8caa70c451f0768a1a1fc81d21de8a5e7129c0e71187320c0c0de6dda3ca0629b65037c18a6da407326481da29781d2286a4da01c877a1fc83020379c4a7039c5271187c214740df23e899201c81d2076877a0c08a1a1fc84ea29786e600e878229183266579b5a0379d061cc9c2d037c03a286842610d80de31f883e3919b926ed8c469329c791e0c1da74484360be9c711b9ca5e06680d5147c7320e0dae26d693fe0aa852a5c340d70c99d0a70c9d1e74a80622b387323ef9ae26d68eb63a982aa035800a056430307684ea3218a5e0748cd22b18ce6017a38e28687f20c09c4a7039c4670e9c56713873229183825f143030c0803a1079c1271c9c6e1cc87c62919b590c0dd0a7209c327479d2e749841e1cc83821f6407326481da0748a1a245a4da23e80721fd8ce62bd8786625407313a8302076851e1b980720ad805e3b484261bdc41e71d46e7286891e2458cda3398aea0ad86e61bd8bfa0088b7d147c4ea0c081da074803a1478d3a1e1874a1e04ed37149c3a108803a7154e3b34f8c9938cc0529514e2b38a994a6608e6a6614e2f27289912edcaee0ed8bb538ace2a6538e6e6634e2b3998e726544e0b8349ede1079fd537ae61a4da4bc308d8bc247f4d531409a392b9c9ca2b98d523774dbb27e97f52ecc9762ec97912b9caea2b98a65048c01e0484bb32b98ded060cafa0604b3b18f8b033dd8f910c9c3262ec9d111e0dc96720835270c4073245897a25aa5b695d80721e143271f18b39017c05e71783260f083262808dba0179c5e0c98b027319cba7298dae0379c9a25a897e37a9c3e1e09cb22868afa72f87fa10c87d26304dbb0179c5e0c9806e89b4b03247891625f896a2c0868e37b8d591e0c05e01f9c5d0c9c05e717832672987820efc3be89a478372e805e7179c1625e896a01f9cb21e087368ad9cb270f80de7268a1a72f87fa10ca40d0c9c05e71785b60c943070ef83050c9c916248898225a80760a0821d037c05e717904a36e805e717897e25a9cc638283460e483ae0ed9c867299cba37a8abe36b807e72e8b12705808a25e896a72c878201687362db906641ca2663a8832603785c267a4e0b01782fa7174dbb017a39e7174d3b24592292b6cb1e3824a032458922242c27239e405f0178e327328dba3498e2e34e9ca62878a1a247891625e897e25a8e222b68c86334978e33a8ce67309cb620f9cba3778b0e3698e3a38a9cae2679c9e280a25a41b890a1c7872e95d9cb138ee6666f088567014adb0178e327328dba3498e2e34e9ca625f896a40a8dde0bcc3ca13c405f7328dba2b68d2638b8d3a7298a1e247897e3918e4a2679c9e14d8e220178cd213c83460f282f272e8ef2369a25a2804e3325a8a5536ecdba3879cc536edcbe36e843670f4e2f7268dba10a9c3d382c91e2468ae26224dcf3348dcb2f58c7534ecd3a3729cc616d897e25a9cca379869a36a99d50ccc2aa0cc4dcb70f8e1e72f843636ec03a7324d3b247852e9489c9d345c91e24885251baca1a2458d9a1ba405f0179c3d228c96a28946cf1b38ffe2284d073aa815933ed4fe910841682d4cc753fa12131bcc6e10a84321059f5931bcbf679384127a04bf7106842e78b48cf2339b112ecc7d273f45fb17e97a52cec7ca74149e3225889e6d7493b2458a25045c9e204584e1223c93a2238886578493b576889e6d6483325e883228948cf1fb9bc10fecbce119a3e63c583f911cc3a211c45d717588ce7db84167d248cf10a841e81a48bf6119d95047c10204788be23392d62348bb1233c8be4b592be23382ae44548cf04086ba1ad8b3922fc1028bd811f0408bf604792c6204c8b2296411f2048bf64b781021ac802600d876229597824b9a20a2708c0629691aa4b092ce2338b521b0911604780c677e48132fd87620408bf61ad86ba2a78a9231c883e22f92c224e911631b91aa0318036009811e4bb92de2a092e62eb8e4e2044c6f5e08bf74b58bf64af81020aa856e46a4bf74b58bb344582ae4af46d31cd86d11ddc6fe1dd4b43014a3f9049c1ca049411b39381192c2e44a9844acf2b3a669280c53634e46772488675267c5722ef42471eb8245253df32040493b784810124aca1a780468f01b868d052c14a2fd48f3627810123be45204047d712b849a001478b9538b091ddc99e1f54677260982518bca3284d45ff268a5cd158c5fe95244db38b84bb422845511ecd7e2ca856111cc09e8fd4407080893a01e821d0dddfc27ec8da67ef434328989820a5412707181b67a7410b25c90cd040e42e380810a04093aa0498976295412704281024ea81260d091be4e286024f08e5690b8df60a5864e41090e240286b226f8d6236f8d267ce939e54992f9) (ReplayFast.packedGroup 6 0x3f381aa1d14c9b3f48c4b10da145174cd661748dc5253c1020628c9a2534b1b12584ca554495745789550c8cbce0228b1a11983223e38c49330c65219799312ebd92a0f99a21254c01a330475725490ad08ac31608a456b1d58bad08ac22a15a4d9b2198caf2d48cad35ac5d23a4a54d330c7aa3664caf30c8cc24259e0e18a8d692fdccae5a14af72bd84322fd46d32b086d1324cc924594e3b35d8e392ecc98e2ec42472308245316dd963148c5a98b810210f509b16ea5793b6c27a3b64e972668e951d9d09a1d94cbb04e8cb9459c46e90142d702e82d5458c986362a18d457c6521979541455d3766949a5a6939a7244d9a29453d636397962d44de36a28141673118165436cd9694c49db1e490d923cc9da33a88f1212c6b61ae8849448c3e663c511b5d983f5306cd4e306a3c1445c5e666850db2149091318cc6213f4b673118b668f648432108101432dada66283e663d50c3198865a68a50b328298112dcc6661969935115c2361158291047d2ea047804d12bcb7212b84c66084b7354d849655640032dca35200050a738182923c690a325d9de5427c612619509b199865a64c435f1998c460d799068f6508b02b899102dc0b616a508342d82911b6c7fe1fd86da87540b7264831a02d50771bf88527839075254d78a3dd8951191ca0a191491f13284de54c44431bf885270d423308c84ae131981d08cd5561259531041c61604089e635e8b9e3748442687891e146802e08c810541fd6b216e96c53cfd1760aa91012a6ca8e2a64957562865654f4953157843a18f469714090268088f3e25589521a5507b99599a12bae262844474f2ba874e566506f6a69ad26a69a9e6a688666ae48632189719419c9de3774a9b2a68c75414c18a4274bfb30ea491115d82a064804d059c16611547af1eb8bf91c3c70e320503f414903e6f28c3665a505365f9bf540fcc4630c99793b5c6723b544bb86d8c4605984b9136cc32136503376284fd40bc3e6140a0a53a3c616360a4dd169ce8e1698e526cc484b21281013ffde0e8f44f673c683093a3ce62169db3639b9bf9168db021689b9e50a942616997260ab9571169c5a26e782aa6c045a316897825c98e8e1699ba23da8f660fd4e8f5e0972617d99ed169cfc26ea8e4e3588e8e16983f53a3cfc26ea8e4e35897825c98e8e1dc9b553d9c2a26c04e8f2d4889a0318e8e3d945a76f49d726e39b568db810d168c7626e9430f16885a60c349ff89089fe8944fd75e5863d20cce6239b94ad02bc0ae25e8a2620c8eb13e7cffe17e48472118fd53cad2263ca8f9d408e68696199ce39499d5407c42677a501340485e616e9641404d7aa17096453ffc56217985e259347b31ec8e6e39899951ecd98a3959985128c4a282d87b21079fb53f5c18a93f872709387253e8c2aa47d45fb15896ba17e99d53e7d7be5ed8e525f04f2b39b8e565fa4f276a49a863949a8d09fe1ae9a440eb09f80e9147c51e8599fa614ea1853c5de367da84327e7451f1479fc214da1a53c4e3968e44ef31758ef20c946ef3058c1e8f08eea01ea2e21bb4ef314b85322b64ee70228b128d54c9b1ae8c9920fc6b61ae883e0404c9b1ad8c9a0404ee3288a3a28b54ad33878e1a2b44c9b23488412b4cc9a73647f32b487f13b4cd325b747f31fc9f6d1bacc6e1ba4eb70ad829134ecdfa0f9867296fa02531fc07e31f4d1310ca065341c53233ee0827a2843283c4cc70618cab33e8cc531fd04a299442b104842a7a34bb77e2a0861079ea91bac6ea2bdcaf610d95752bdde321089e692b4e4662b44adb79584167d84ad37d2841a7ed4acf14c9c652b1de5a7e284167d94a5f102840224ea35923ec06e89e47f3918a0691f6c79218b442f123a3aa10b842a7bf410b0428a551f3c18a0a647c308680fd1cfc9f61cf42f31f382f11e0c66297446eb31b9f8281e841e7a846e77af9fa6107a0a5147c52e14ca001128c7b210984367d243fb30887f90c9c3260fea10e14b9f850fec53a14c9f690e0de9214c9ea50c9e12a7db853684042f32778d7a8a6428317884a21a840df344899d01cc97e2f98ee9018c99201c80620a0807a037428307481da0a0807a1ba82f21e143033418e9d037c91697c40d70da846638c406307481da26480de7089cfe93680721478a1a1fc877a29783020e0873674380626c294366eb82aa14a9729018c1d20769c221d29c9273f806228687f21de8a5e066832674583fa7448c8a03543fb1d29c922b1805e0fe9c722ed8a8a00343fb04d835210783f90c9c19a2c78bb671c83522b49d122b88b990c0c1d207689920379c2273fa4da01c851e28687f21de8a5e24583260c086e61e087c206284691f0ca1a20f9d166d98c3a65647832b1805e24587361b09d0e519874a2b69c92745846665d46e72b1805e07686e68ad80061079c711b9ce7274743030c086e61b094126bc82aa14a97191b9db2e51b82aa14a97410c0db761b09bed037c99201c851e0768a1a1fc81d21de8a5e)) (q (ReplayFast.packedGroup 6 0x5338a5a29588e225d89c20a594de0fd864e39a8b5296544df1378a5a295a306238896a25d82924a780e298986260ad84f632a44df06a8a5a29588e225a89760a481be4a782b613d80e213284b639a914d12de08685184267aa41bf29589c258c962e39586022fd952d06ac76206a838e15a81be5bb97061378b52321a3065a284b6301926a18984f684741ab13781be15a97065c28d62393838e5bb8a5a29588b225d82965bd829219386fe30c81aa05890b1137c56a06fa2e65c041bf1d881be1b7856a2c786de1378c864a484f62754b1f39a8e5e5d849d777381b67aa46df1d886de06fca5a4a4a306238a62618981bd1b7c56a1b78762275a2e65d749d7395a2e65d6479f5c88e565c746df15a80e21d88a5a29588e2270975e1b797591cfcfc63f29e0e2dd91d5177dafa3939af515ac2a21e78c862968a564a4896a25c897627582921cf85de031929e00182b613d84ce7679dc61088c9e3229d5e7709dca2bb8b1e15a473f4a482a21e785de0318c8600184f61339dcd177ca5625d829227589c229688b24a482a21e78c860e39af66b99aea1cf9afa8c19a2e69da66e17799be189851a13d8502430473f1cf99bd475d29a203479f0e38a5a29588e222c89c227592aa8c1937608982a26d19af26c79b2e47599d23598a3a1e752ab29589d629688b2238838e0a89b466d29af26c79a8a12e994d4a7c7e63b7473f17d8c32393873d12ecd6212e529b27c89314a4c38e465424309082911e2e47a8fb9161069c22609589be09881a61e2491f24784c658b528f710841e7184e7b1a88f923e6862a4029b9654999b1090c24239e4cc733185d5465d19600da28d465e28e465801600c8096420473f26f8d625848d321cf528701aa30949fd9c217d9b0d476d1da53252735c299da1709a4549bd5b656781a2560475f1d79b4949ae5525b351db55985f657451d76d185f66744b6737e8b65455d1d6476475f32b875d071d5d6568956657483f658e977e54941bf13d915606f81c674f526757483f634c9565455ddba06d9e95430e1020719dd12dcc2a25ad4b4f0938681281cc465cd48e76f49d72239812e3e48b721a8412f783862a04b824e0a48162281412f45590c235ba2ce04b9ac1239dbd275c88e62d38b7205886a23e49e0e18a8a07499989a2819971499dac26a98c32219a2d11dbc9be1db4d9b1328d9e233923a6a58d9a6aa4ed33b49699498d6be34c9749497c586189525b1808d624969b9643b8fa61a88496646a30265e525b6b29aa215499b9490c6026ef9ab21969b9643b8fa61a88496658523b196a56948dcfa692a521b978975e5d296ea5af97221328d322d4a5a219386523ce96d12fdc3f62fd865a6e590e243b900a3e9952692a957d2fdcd6256c848a55046df0e384c61b7865a6e590ee3e986a217aa4ea2fd96b51b7d6de5a696e25b585ea34c8b52366a5a25b6864e22c9219136c6de13642eb28c82e948ce53a276522399f90dd407dd3e4079da1486e4a20a5520b5749af62209b0d47fdd36752842274e51fb9059951475d1d6108841e7bd51db83b9e8610d9f5d475dff21099e512e6cae22e68b1e8818dcd2bccaf23ba8635473dafa3949af51b4c05a1b4498725b89868d851cb217888a6c651b76da9b766eb88526f5506746d9066399a601419d5ca39a962521fcd7a41942070818519210db5221f46b71ad86ba21051bf46fa5fe5728e5e58a519b46688ce3958e626ec519700aa1bd2d7d1962d78e5639b96292d7d6363989625190c06e1904b3f90e8b5e4fa416f05b8b3d46fe5fe58851b7573962e39b9621467c7b246788f12bccaf29a2519f4b492ba39b92e12e2cb8a38a9d964678e723979989226c89a46d8e6a39c97e546dd7e239b97ed1c3c70e46d8e7239797e946dd7e239897f146ac6726d046437908641468ce46982976d026c09a41540db02280d9467d9563969949466db126c18e526c3519757495d639495c9226d7ba5ed8e665ef470f5ee97b639697c1138c9de60184e21c3488f226888d462c01629d8339459c5623e785ee5c15117279861d38bc91638b4d4304c819e44542ef35082ed1ecc7b2906516306c85a9457e44e52793e2395949541fcd821874a1f25f8a1e39141af4319e41036c052036416f25b8ddd021c08606b816d0eac3aa0ce4fb709ca125221c886278c88a27841bb06e87c63ed488741f888657951231cb87c62b08fb5445caba1f495c541fd5fa22495d93f9e4ea88e4efb2348ef9173d07e17391152d8cfe62d8487f8f29b6621f9b91425c87e57d4fd3380a5153e3cfd230d8f8d3f4dbde30e9989032d4ca5bb80ca5914d533549a853f3dad64489985326df8a7aa8c9a2ed4f8f30c996d3b5d9c21b099bd1f6cc021f64dc76a29af26c29b1e6538dfa3b540c303094f203395b9030c0c603097b132bccae30d8c326504caf6c78c4665349ff21989ba35b89fd2d9c6722d949ff30c86fe27f44db23091621c241ab2d489b62268d62136810e1bf8cae) (ReplayFast.packedGroup 6 0x4a0928a00e84560b998ce8f690e643b90463e981660a0a61e62a430f066838d071c1c603898dd071c00607182aa59c41c70018e0e49e927614a410b04281c502dc0b68a2830d0b5c2d677f845e07a49972a290da1ee432f0cba51d006dd8a006494305088e71028bf22894887800a1d210d9f051acc6b22c181011e7c79e22195e24259621238ca065a348cf28a9611137c9be137479f278879e6dd88826eb437b8149d9a0de9f3d08ecb8697b40f303c8239224c9de224434f0d39d7d232c9a624c412300b8121138cbe613841072798c5a35ea62e89581063774443155894211048c3185a27522cc8726c7489335fa2bd223c8c21df4863223886e218488f5cd88925c4485b2e7a591210d05225e8fb9204d70639497091feded636b9f0513ec85a13e473339392391adc34645941bb1cc81b9122ce5e122424b1ad82490acce5a0ac47ef962a5511f7e62649a47db21091b51e7c19a22342ef35d82ed1e5ce0638e41072de81051b6e4721b647777628a5d1dcc54a426476f0da8ee51d7c36a38c46f34358ad9006c40a0c78019156c55a12044033878c16303827d006c4020ff87fa29e801a24e86f11d1c87a56e473f0f986561258c3662690e6480980212147270f98496177472310a831e1b7c42e8ea8c4a7aa442b2ed842a2b146077a384367d945df31194ea8f645976268c360f9849e19c90e6480848615ac162154c7260a444df1819775116c9fa27d8459131cbee40c44bb2728ddd12bcfba3ab444b93f898a414438f8aa96750dfdb3e0a997050bada421409a8d096c3fe762a235071c62649a84a1042c62698984a1031c0c60428fc106fc3c637b41ab3338bee1ba40c71d880c504bc2da7e240c704281aa04b80c675c8f6a6f4976607188ce6fe81be6e241c70719b323979bf1071c1c675c825a39785de1dd9b21096dd726f89b821558c4666341c76c38e5e6ee40c704280c606a812e57f95d245390aa57a911a453a2fe2968a5640188ca25d9e0e0df960906fdc0a1dd9be904bc10a06a978206f9d723da9bd25d98a5a21380e204b88ce6fe9bea6e287da702412f75c825a04b9b326dc9bf26f391366b3412f75c825a0ba8c02071a2fe18b90061e4812e6c841c775c9af63f981c50badbe26e09ade2d9998d096d72e6c399f66ee85e6071c4ca23941bf04280c606a978257f963653895b649b80e2295824e27089d248a95563ad83f694b95e906ad7820428a5a295884e25d89c227482960a4864e05881aa3da9bd219e81da99380e206f88ce09681c639a85de6cd87766c941c76fd81c65d7425b31e825a1d78c7a096903e5e0921a07184ca12da2b632641c76869be66e192321db41bf35881be3958e4e37141bf31e825a32b903e06f8a326af81c5096e14a7c0841683e41c735881c692f84ca6778dc264341c749696b506fe5e60968d9a490a4e506aca5625d8292058829619389d204289c22658a5a5e080c60fd81aa23394e6575958657ba5e21db90064059e0e3e989da12b960e1a8a2f639a81bd06ac3f606a8e56393956653295be56e95ce1db88ca401907657041ab06a91da07141ab35883f60ba838e52f81aa533438f0fd8a323589612558956a4889b950bad56e569a5e633540c75e097660e3844a5c187726bd80c6066810a4829b0e6cc89a61b08006054a2fe0ba900e6c88fe21f78c028bd9b45112c38e11287725bb96fa04296f222089a21b0969e0018d3205496621e596f6300a2f65c0444b5d989be0e3810a12e9b126cd99da17d876e403a2261dc9afa03188821b0a13a11244bb0e384c60428e4e1378772154856a6a09b2e8bd9b1612e994515ac10a0e384c639384de1dc855222080c600181523588a3e26f86c20ba856a17d876e34c900e1c8a22684e456b671a2f6674455335899be6ba9a766bc876e401862a8bd9ae686d9939137da7a6c290aa6b88a5a64f88ca12e9afd131c38e04284de5d985526cd8a5627484c66be4553001819a3588772295919625d82920ad85526a09aea0319db60f99945154e30266f84c7001815213144df04288ce69e8d6229589762708296168864e58e90e240299c249f80e5131c0c61b09d4e3849ed90e3c10a0e382a259f972e5b98a5a295897627089d248a82925d1971e05882b61b084c62c7975a232973a1bfa68295744c783383e65a4438f04282a2038838e39a8e565d787ee42a81521e789b622097668bd92625d28596598973d0e3c38e1fb81522968a56213899627089d2498974a486859659888ca5cf438f1318a5625d97661dc97160a5829248a864e0ad825a0e385ea3f9969a5ab86c294a96850e3cd621a88f923e6862a4029b963b48dbd096e5e639e85a106ac5ea154410b5e08109043cd8208f861616a410b8d1876206a84de532838e56e89ba574881247695c228e86fe04397660fd92668b995ce2198b520428c2a1cf87460968722359a306563410f0e395ba5758d628b995ce0438e4e8db44df1d881aa13794e203894be17a838e))) (q (q (ReplayFast.packedGroup 6 0x140a08a819861e0a8916e13a80423bf430f03193dd03dc0c603d42e739585ea10341a718485a903dd3de52681a64c980f6152949a00193a20b98cb647742e71408d6e1a28f563de863e098c3e64b440f74c993de03d848e5268aa20b382c60b28a960b4936a0988e56397949252180064e88d8209392d216a83e6184921e13b82da211944e32082833119f5d098c28204086a23e49e0e18a82610a0cdfa4e842634da90425248dea47782a245b824e0a492d293f81620d7944d040c5ba0409369069c65a4e840f7031949a03d82ce0b181a6071c6ea00141a74f793260b382c600882d24e88e1a387865a001842a2018f123958e5e1409492521936a37a858a3bfa2e230640f703180f64c993de4da81020b380223318005040c5ea179949298691dd03dc0f603193de16e80c60b382c60b480064e8850225940f7031932502dc40a762a4d60ff404f00d80c6683404b012957e00d9a0e67497822dc404b00d883a68340433808916353a4ae69a8bda251403767480a60aa96b5009c0360108026085804e040a4324e291c64c093fa0689356093a4fe03d403701080364f84043012804200d93a9010c04202d860226f804a01381021ae82a290ca42e37d803645d949e8b18846196940e1c6948d02dc04a00982165d991e1012c026085833e90c894d010c02602d80425d99495010c02602d821647c82aa4fc40375d9802700d804a0108026904800690b804e1ae8aa62468a823b78e16876852697a80a685da5d614d8885013c04e040a2f690c80b6457404f2a78aa62ab8a922a0804e031a439013c04e52381026f4978245f91ea0a893e9013c0b6290804d02dc0b60698a9e2a4a43231c40b707180b620f81da21241c702d86b206980262a7804a0108a8200d8006309a26e90486e9069c0b623b894d03dc2a645140b738d80b647191021d882ae47840b71d88e3602d8f3e45140b70a88f49013ca9e2a98aae2a48a822cf403b084834a0ad800685d901a388401f08d8f1e185a61a0828212948845602d85a9001c03a007804e09880f600181a60ab8f1e0d2823654d867e544950e14081c654c89e635e845d071c01e00182ae03d804e54d81a63c7950619f950e544864e098803a26b830e059c5ba1408d3217f875635a40f70598262007803a03da30600182aa59685ba07186268989cee59741c703d8e02098a30600e816600780060aa965a597850298e8a261e39d962fb8686057965219785ba898a0a6859a042187846210e9f1a2ba86a206284ea3e4966e3ff9679059c262007803a0018166082821208581c628a834a03da3062f0818a380923e2a58aa249185ba20686964a58d262798d7a7658e223778cca31d426300183320074167013a4324a8404f0138005038c9ae8ef404f00782aa0ab8e26059830e38980e2013826203d9531098c0060ab801d013c04e001801e2668e2600e9b960ab90e240280ba03d9509069c00600782aa0ab94b5013c006007804e0ab9511038c00600782aa0ab80e24929246597852a54440e3001801e0ab82aa38980e2059c0f652d40e33898f1e038854a1a040e3001801e0ab834a05880061968dfa2498e26007803a03d910a441950e2d59506084820a025845613995220ac8c468a1952e4c3951e230884e25440bb3589c1d013ce2603d401f038816654a801e8c180f5007c16654a80f6069816654a804e007828259d983661585c21a180ba4a0928a00e82e6765a63a057851a01d806a01e8be681087968599fa6778a16a0c483161878ef6094873685e41a761598361409871013c16654a80f64a0816654a86864a281a619e804e24882920b9a4fe633816203f864e0a0967660d985617080ba00e8d7a00198720e382623e486a2123979a2e8a11a99e426314085c25e28f76783868a157863e2568466098438f60d85020b9828259d85c200e98ee9508c3a1a88f925e28f76783868a25682632078a0e19141a74a2816654a928203f864e0a0967660d9856170803a0a381a663b82e661c820600184b214086a23e4978a3dd868a157863e35c831232e9f19069d28225d80ba0a081a63169b4d069c16603d952902ed8f20a09676059952a4a0928a00e86861f580ba60d85f6098867a81280f6071a30634c81a661542630a0967660d85f64a2816654a92821f5806a03f864e02e89be088824e09898560e38ec91f5c16654a86860a096764a0928a00e98361f5867a81280f6071a30634c800661598722ee89ed1f5c24e615828259d983600e87d607185fe42b978a61c8006330a30d1f5c24e61592824a2816654a828259d85f61a1803a086a04a03f817a19381e212380061a88f920e3d78a8c398710a0c16654a92824a28529059d836059819a0a0a2aa59d82e61f582360d2a306615800661c803a16e85021a88f9a402838e63c8d7a279803a117e63a38090890e3c03a17f830f08581c50a0c00661c8652615a306059c166066a2aa32d9675059d8f600198720c3983608282121968dfa) (ReplayFast.packedGroup 6 0x6d3804100fc22617085020b382c60b48d6e19b81a21598e5a3d593e63d08f7a001a17614f863e3c4841e2918cea7ac403b008938600880324fba61a4708d824bf80f60b282d2098824e16a8612485803a0a9913d00ed2ba4fd8aa20b382c62a5a4fe00193ce32083e60b6828100cc02203d803a39493f636792fe00c91c217d82ce0b482624e1935218992ba1408102822403b00880f64bf8032470803a4e18d9e0b182d20a9913e001803e189851d00fc0224bf8aa20b382c62a582d2098824e00f93f693f92ba4f38c820f98c4682785367d7403b0089386349803a00fc0224bf803247085f603d89ae09893f6358989242b862a80992b900ec0224bf803247085f636782d200f935100cc0224bf80f600c82164f58f1e193938600e93f6011d63a0e390dd00ec2164f5a306206935100cc02203d8d9e4bf8aaa0b38a860b48e524fda3064e182164d492ba00193d635685020f98d32828402300882aa03d402302f80220cf803a00ca30601180060b382d203982da03aa622469902e46c40eb0b382d2481902e48340e70b182d27e9a3b214083e603a404738982c60b2831646e92b2988800648483120b69f3d00cc02200c81a646e403300880f600181a60b591f602f803a2a882ce2a5884647491a63208111008c33e00e80224ed91ee059803252b800637e834a05880be00e80f60ab9182211945a1c992e100cd3b60b382d28c180064b8902e4df40230cf803a03d89ae0088e26001803246e83163c782164ac864e4e6849634c8d6900cc0220cf85ea00e82d28c1803246c803f1899ced00cc02202fa306001833e00e80f62aa82ce0b18a860b48216356851e18882ae00c85021b9403303a9362449849634c84ea85340230cf80f600e843a17a80be2aa82ce0b18046008803e0b28a8600c816603991f60858d5a51e8d320ab918e047800612583e6968a0168209f6213a835648b40e7059833e17a803a35882e66e590e240280e600184960cc443b17a91ba4ef82164e68d328ca440f093a4fd0ccd1a608592c9059c64e194865619680ea3c791f503ac2624ab40bf05980be03d80ea0aa8cb646e40eb05980be4bd803a03d8aaa2a182aa46e821698680e9059c0f60cc816602f803a03d840e10e82aa479800695991b2093873e469443b103843a06994a110ec23632da61a001873e4b8440f52b82aa47d81a79868cb5059c0be03d81663e885ea0aa91e61cc8005059c0be367803a2aa8a8608580eb35682c60b4851e0018cb618384f21c840bf03d833205980ea02f81a50b5c2ae43e41a709881a6085843a03d41a700e8aaa08586261dc416703a80f60aa821646e40eb06980ea389803a03d92f64e6881a0c540eb03d81a626b803a03a804e51b82624dd865205992d903ac0f60cc85ea00e8262115840e4d885020b592ca00180ea1a8445719486564ab440f17a80f600e82d61a88f960e3cb7693c42d71328005069c0be00e933a52893b6098937e16e865214092e2001a4aa03ac3e62ce40bf03d8aa22a59d9631d80be0ab82aa44b856e46e40bf03a803a0109d962a58aa231d82ce0b1802200184960f9a08613d84f202f88ba8d0860683d40eb7658a962a88c7603d82ae0aa910e15b91a500ec69e03d8e6e3988e720b182ca2a582d200e92ea4b892a64b68d7a765a62e4ac800609892ae16e85020aa91a60d2a62258192060b69f8e71980ea7da403b03d8e6e3988e72069803a4bd93ae0c593b616e8d7a765a62e001838e4bd80f60b182ca2a5834a495960648483120b69f2a7c89c5a03ac0ea3368cde29182d500ec0f60cc81a6098803a03d8e6e39c82ce00f85024df937635ea62e38080060f9805e5e1840e988843b0aa91b1103c2ce01780060b182ca2a5920e17882da7d29f427c7861e37484ee03a9f560c3c36a75641a700e80f639888324d093be14093829868fa100ec0f639882ce0b182ca0b4803a20c93424ef865600183e68239f461a082da0938d82069922d00ec30e03d8e6239b8e7200e93ae0c593b60c49212988838f0aa91b900ec0f60cf8e6e39c82ce0b480060f9a06600e94a213d84f207c82aa479403b03d80060b382c60b49f460b6a0660988e6e00e937e4839d9698b84ea337935a4498872824403b0b382d281980f6380826216ea08a291a0923378cea765803a189433f03d833302982aa46b43174ef82624d2430f0b482ca0b3a00a03d8e7204093ae03d82ce0b482ca80282c67c9a01e291a03633aa03e1088005040c3e600140f703180f6040936a098cd920b282d219f824e16c410300180c64c993a2140854a098830e04082c60b483320c5921e18884a90ccc0c64c993a214082d20b382c63c4431712393a2194850252481020b382d24b483e6822863e0f28f7e3dea0963d18f961a88da6409426303193a24c9830e04082ce0b483164778dea14080060cc921e186826282243330b382c60b482da0989f450c5c0f60c380c64c982564e881020b382d200189364b4936a12583e6)) (q (ReplayFast.packedGroup 6 0x30687de189810a33a8cc509fc0221f080320a38686191821607b81e613aa12605387b600887c200c824e898828e26385525dc827e15990cd053c93a762814d044c686008811219187aa3e2411323a811207d8c1e1ff876a340447b7d49e461059f79044cc1e04443138339eda1079fcd044c00613a802214a872a23a88461ff8f728ac80e628687a610287321aea30a0be872a00897862bf9df6044810a18c8d5a2a38d0e3488741088c0c617399cd073c006012c0c6073975e19997025b8968e93983e619582228c1a64e4dd804a01785ba140863e3df8f823de8eee4808f9615786a20c48e6e592975a7658d7a30a8be612181620a489760818796819a08a00f83ae387a175088d70253782ae19941cf5b880ef20b8e2607393760938292058968e5c08e621968dfa088a4fe5cd80ee8f690e60019202939a055073d7023988e261528d6e8b390e23bb81ce01342230ab94dd073e1ee0888ca500dc83e6a29782199883e00d81ce573883e4f98529073d78211e866620f9b4a0668f1e08583aa1939b2e6d1879a2668a2a34c8d628d784f621c81ce6c7a14e73787a216b483f5e083aa199883e21294a20ab88a5212c5ea013483f5e0847a19983aa0018022085883e3c7864e00d802221282ae22188a714a962d221d52642b862a781852a56c484b6fc9aca0b9849665e479b6c2879a6d1483f0ab852a58c483b898a2823a3447b40a83ab32d802b3608ece185823e3a38b56084820a8a0875e16a802a11e83a920bc0c6199c006007c04e6ce99826b48656950801e1999bfe8c182e670046670079bfe6cea5426609376359865e6b483e6140863e3df8eee3db868a088974e3ad82162069bee13d8d32819a652820401f6609b3a20e9c02199801e20b483b2938936193882f6cea542660937620b974e3c7834a0589ad21a0803a0f9850218f8f82480848630a90cd20bdb3a095822620b9bee6ce99826b483e6140863e3df8eee87b8d6e0109c01007db3a6b4824e24d9c02660a5420f98eb6017801e5d385e60a8962293f9bd631e8c4682ea07e20cc61213c401f36089e63a38d3e007482f5d3882e660865e5d385e6520948a6b48502993800695083e6017863e3df8f7a3e18f463bb8f96409a30e1a286a23498d3634b8d5e35b8d7239d9c024338e0243c8c2a3888a264168bfe1e38dfe2f4482f0a89621206c02214a48075f487311f5c31e7628e2116bce1628943330cc9f467d885327d241b31078351009cd8206c85ad007c02600747c300987c11e2c0262f04773009a37d100c026100475f0098789136c02613647570098af11d4c02646847430099161135c026135473300990811c9c02642947230098ee109fc02609f471b0098ad11bbc0261bb47030098ee90bcc0260bc407300980711bcc02622f46eb0099cd9019c02601946d70098df11b1c02688f417f009817d1aec02642d46b30099a1d1a5c0262df467f00986d5191c02681241b300981b1094c02609440ff00980fd14ac02614a4607009870117fc02661145bf0099e0916cc0268c7456f009a2d5159c0268c645630099da9149c0263c644e700984e510fc02610f44b3009976d12ac02687c448f0098ab1092c9aa975842218140ef238975d02cc02608181fe386898e25d8de6031848e40a80b239290ce2608022001a232289816613d84f20a38b9a0f781de01a80ee09287aa11a448f898851d117c5be17c9a41115d01216f85e217b96c110ecc2e6bb9b1a2199b390c6c31a16a438f1588f9e5ef437b0dc9c6a73e853673943730dc8ace71f437314b853a73c436314ea1ba7c19e22871a0fe2b7813606e43572ef81650d4c3527b485367ab435314b853a7ae434f800841e7c1433f7bc9fee107a0e90ccc33282f852e828433314e853682240d72cc8dcd021c19a13a800678e83327d284a23398cd233a9fb27ee9fae0219f0e0749d661ce80d67ca8d220098a8e7f08a4600880c63878f660dd8fcd0ccdc6a04ec40a77540870019f4a021846e04e9fb9021c3327ee880a0214333001813b33484a1021dfc22919f4a04e819a3219fba0cc8ce67eca1fa4238ebe3fc808622988aa75987be1c7872e2579fa90ccc4a200143170de83160d8834d0c5ddee0d49fc10b5ccaa0b4841a10983810b4cd1279b42cf1cd875d0b2ccaa0b285328509efa105a0f10b2e10a7ad841682642c71d48e2d0a0df62098dff61099e5507cdc7228941a77e59fda14c9fad059cef23c4411f3878309044c026224843d03de0c286884267b540eb1bca33a7e140e701e87fd02fc41e7f0403f0098022669403b35e8d821a04033009a2b9008c02200c93ee4bf80f6290803a4d4938600f8f1e1a0834a0588f1e193823627985022a882c60b28a960b49d964ae8c2a02f9216988861a11f81f21d093e631d86c644f8a5220b83ce84140bf14085be98f831209c9f261579d860dc8f2e3d7403f3bf802203d938600e93524bf821647080be00f93f502fc02200c93ee2728216353803a) (ReplayFast.packedGroup 6 0x311800600799b68e9811212199f23cc92021e48ff6439881e256a1b5013c032031811a06299fa05e816267380721a4869e02996b2013811205299f267f810267980c600c802200184a638082f28e9805e92d404f00c80c667e991605899ce0138e6a30e9a1200184a6380976a765a3a60a3805e1218a263ab8f321e388923fd99e62198815046c072031803267380a65ac829225d8982263824e154991666d8206046804e39a9a1200190ce38080421e582422898c2a2f999fe1ca81e61e388221ee803e269884e23799fa34999e61bf880e3fa8f7a2dd845a24c411b00c80c66738552645829209380721a680a6046800613a84a68e98336187907a803411b05280a619e4073001811a0a4829a0318032029824e088897601c80228e982061a0a64e1588229046c00600c80c6673807221199fa05299fe04499f202996b2058810264599e6125811a668822219786a23e49e0e18a835e68599b600883e60ad82f208ac626830411b00c80c66739916125816201c884667ea30666da3a61d99a1637e85dd040c9a628c86c2276a53a24b4073001804e00c80c666d991601c8596685407300c80c667399b66458656993a3a613280a68c199a2088a4aa3e48f9a3e98f225e28f76402863e145807230a8486120816241e829225d898e821a0c20eb83ca189824a033ce1e377407300c80c65ac99a2089822267399b6195932a4c89d96684862626f85d276f8d667289caa82e8b4a2d18ec608a8c3a1c1403300c848a03199ae67589ae029969e15a80726769022033804e211811267199c213e885697240cf35880a65a789ae008840e670844a671811a21b8c3243890e643a900a4118a62137905e292979e67289f219fa49266f407312280a600c99ae00199d68c187ee189990a12983e601c804e399a0c101cc48a029969e15a814a044a0c26728a4682b88f63b5922a82a403300185ce180848a00880a65a789b201c804e00c99be03399c210399da3809d961298042192990a3528d3e0f985fe0178a261ca8be9033c48a00c99be277807201380a600185ce1808022981844a23781021ca8e5a6768d7a76584a61928a9a6428e1e1b683e60398b2e01784d500cc072013848a029969e26c8006173860228d80ce670844a67186fe00c99da3808a4e765893612980421938c2a642999a67283e608989120178a261e3a4923fa8fee3fe8f7a3b08f3616b855a18f4033122844a67180a65a7802237e8e5a04089fe00c824e66640cf01380a65a789b203399c6062a4fe260898a093a21620f99da103ce5a10340cf28b804e1e49d826769d960108c2a15599c901cc48a029969e26c80061738602052884604499ca67199c2215807266f8ed699f8fca93880ce5e784ea110407321199c600882f22e788f66768072642a64e15483e6311805e83581d2138407323d8b9e008885a33f8e1e30580728b844431e4862e2ff8441173c48a173460366b848b008865212286460408e7201386023809d96316a62e2c28e2231484028cf8519180e306194448b029848a18086520088d7a1b58042194c0a61948e621d0467b09081e1194c0a6122802203182aa5ae810299c87c22d38031191c0a612286030aa96b9122c2ae122860239b8d9e02986460aa969a5afa3061899686001a64e37846470298731122c2aa0298d6218094be38985525a1818a12296aa013937a04496a5180ce6e367802218080a61f7824e0ab94be1a1a3060a5829293f867a5a696be19381621db86465ab45cf029969e15ac2aa173454f263803a0a54103029854e040969d0e2c9823ab4103194854e029879a67299ae040811221199c2671a506215879240d9e0e13e99da8c1856a0a48162276838a27799bd15ac02225d820615844fb37ea556642410366b804e04099da10399c211299c615a82b1103cdfa8e0903618a84fa8b399c61039999040c04e66b990a04099be1928d261da99c2001a64e38783e6300a0f51dae12e2dd903a417886e6718e02210464b8c180a6192861e2ea887d192c9de89541038c1999a642866a28a8f5240d8f76783876a6718bfa2838a0a04086491dae4fe262905273899c1194c54e173c2a6559454f0aa85ce029879a5ab87a628a80a65a6969615396be1548dfa06287825aa885621b8769153c0a65a186865a6969619487aa01380069939d960f9805e0578be6806883e5aa8a9a21b8bbe417a0a6413854e48d483f7658d7a008a4fe31a8976081843e1ffc79600f47ab029811221196a65aaa50640e8b7600882f28bf96a11e9c0c699c45cf02980c617382aa99c479b26689b25ab45cf02985ce0aa9699173c0a6173824e0a481620a5864e93fa30602987421dbc0a637e82aa5a196aa8a182b21dad6a6044804d1d0c2aa5af47330aa94bd173c2aa5ab45af12784ca64245672ae8b120da8b69157c2aa073427f33ea1421099ea5053cac21cd876d052c0221f0821608681121a1884600c864625d824e0a3827e0538a22052800623d8c7e)))) (q (q (q (ReplayFast.packedGroup 6 0x45285560fd440b0ac91428c18006007912a444895644c850216e83e6125863e2c086a10acd1420e3840a46491420e382160fd911e28a82b26af91850acc38e0d2816246483b245682160fd82b245e8f1e193914239890f61aa86ae181849e44a8d6e6048c46444449f2d588c290043b345090f612790fe08d83b1127c2aa0e3440b0aa90fd0f8c24e0ecd61660a84e50e3c0c645c42cf24589221c4414f06d82ce127814d0ddc3760e3a00236d9fe90e3cdae36a9fed0bdca4656b9aae2209a9d0a7c29e13d838e821429f13d838e5728a4681c91be380805e17395a20bd829e5638fd299b83b10a7d5a2926829e56383b31468502819438f125849e573438713989e603c437f06582990dec37a7bb9eca36a9ef10dec7fa36986bd0dccc5e315843d091c24624589c61c290da36284da1a58a1105bcd7e05b40e339480e102ece5602e43532868995053c05a05342e719682e5098cc0e098432715fa2f9041ce025da8c5a1ac8d7a377a25615c810615a431b397873d06accde06a426335386ed072cc5e07240cb2e983b201f877d030c0c2032413304c85f9072c7162e0a21d06ccb2212341a74dd85c2073419f3ec86d102cde8e1069efd028c5a66ca404b0ee88f9009c24e2508291000c0b6000853206c85b60088332059804a09880a200986ea1c68d8a1f7409f2088be9012c5b60cc809e09840270cc81667b18261000c04a000806a00981d202c819e926821e0528042154419f16d819d02cc5b6000802602c8132067c27653541331ad838d02cc5b606c800200981de06980b20019fa213a83ce0279f9a7e7a17636b8ca21f2840a1fd9bb9009c1b27e880c604c81ca009819e0df91d907ec2a66cf41cb16d800200881ca46589de16c84f5072c02213d85be13b419f03185e605082ae5d4402706c9fa200081320318266009819e0ab8fce3ad9f45067c00616d83720d289426548332056c3e66a3413336a9fa5009c02657485f236b94f20f39f99009c69a7e9400306c85b600081a60098131050d1da17a94e104cdd627e880c616d851e072825e36a8a46536a22a5894027012800200181b216d81e60ada176009809d012c5b6001837204e8165000c1b2758800616d83720509f0a02c819e0008f16078929e0c640030dc800605081b2758800233a813a85d400316d825e7c280b206781320149fa20279f9e0c98b423a78eaa05687be07e8c021f49f9a0129f9236b8212182871e00043270d184f10c6c31a75885b60c98f160e18be20d48c2694984bd0d4cce20f8830a8589501050c0060c681420dc88e50c6c31a16da17633a809d0c6c5b605941fb1ef87d21f29f921d681a506cc00614b853a0dc85b602c81b210da0a285f8e1a88c40a30279ec6031851e0088402307919a33a8cd23398e1a001837a02880b20548b5e07ea2324678f2a0cc83e617885f26a340b30d48561028c6b61f78f2a0cb8d96887898a0c6409f1478e1a031837a008809e2b880a240a88d61118bda12340a32b880221e58bda1c082521238de69378b2a9478455027c30a14780c602c9029009cce6147a1621a680c67b18cea6cf8a46069401736089e608f8022005809e02880261d7867616445af42e89cd168c30a4458ddd165c5a26f188526db456b1878ba2189456378d8532795455f09e8631156c8027fb8c8675f80521ce855a7f3a4fa8dd90b9156c7c61b345230fd95ba1b095bd145e1268f1905513ede327d081367dd9f7e78c81c244844e356895d619c954502ac0aa3f744d700784d698e44df0078d1613740cf25a80cd137dcf6135dc8214d9d3105fc8fe05f81e1122cd160de44870aa8861120c4e656a86c5116cd1a948444b39c855d110dee614d9eb107cca2607c9cea14d9d19103e41e22287450d7c35622c95cd0d5c3566c688765724357227886e570433708a9f5610d9e7d08ac4221099e49088e0b286584267b2411b38082f602ca6523878d26001877604686263c7881a193800613d822208a8e6e26b82ae2c6a08635a958a0f9953d08ac0c6199a54239a84b5088c4f6031891e08882ae8e68fce819422313d95b6419a502555418f088959d046c77600780c6046881a13d818e16e85ea57782230ab9a65063d04a1fc411b1dd904a04240b38c1811a3808e2200180223c78236206834a3ad84f602b822a39080b230286220638446088827a2644223280a2b60f6418f2f5834a31d818e088422b380834a0088a1e4338a262f68d86363814612a87ba088d616139411b8c18e023888006007802218987d602c8a1e4338a262f689722638d8636384b212a8d562be872a0a483561ee818a13d40b302c85222ef8a8e04640b38ad88d6007837a02c8a260a48356302883613d84f237381d211183dd081e0a614da0fd046c4ae1f8410318384ed029d04a09240738189f3e14da04100cd7d65f385565f1401f031803267380a65ac801e0a89579013c82633c401f031803267380721a786920468162062991667e804e6858e5e) (ReplayFast.packedGroup 6 0x279861a08e422b13384ca00642270d3a0fd009c026574958e031822657289ae56482160fd92665688a2a66a422700a80065688502551866a0f98fd68c3402744f801a00983f608a801a1d880065689546131822508ac01a7658c2a44f8b0a98b82f256f95c215595b9089c3e60a74223153a2a5055c2da055421b466821a2d7401700595d5086c85e22291ca6f68e566f7420f2d7888a220840e6de8e566df41bf2c388722258b6231341a306885e217a85ba5eb41a311797be17197a9065c01a0319b3e3079b0e054888a79141937d5822a7f841577fb9f3e0da9d7d050c9ca0858dde41f830904ed7de225a5dd006c01a5754123008870218585a1043c1220438336109830e7c7412f7ffa0fa1079f01048df367f8836a75d410f7929e2a0da91fd03bdf521099e45038c4a20888caa038a39e40740e3038812232a84a203b810e109a00e0e4844e29d8d223509f15043de5e0e4844e462a27903bc0e2048805a1a98aba12882ba2c4808a2d6810e2c9854a04b9e722f283ea007a24e03b9ead04bc0e2048836a1cd80ba1598c9e03d41231288122109807e82a4123128807e7b0410f3c390023c08fb21cd84523008565038ccaa128a0b67b3a39e40780e2412a19d03bc5061428e81038c07e8628ac20be873600786a60af83460e4a04e2c480ba2db8d3234a86d23eba26629c83ee3ea40bb1cd906a41c8fb23a8845205480d9023c3ce06f40470f0868e37b402b532802a53880c65368e6e00694e600194ba52f8142531a3060f98626129a0c100ac02a52f90fa006800653194ca53989361298e0235e94c289894ba14084960f9a06601784f64348c5a5e1402b43e801a1ca94e6009c9ca0418041006c026006804600a94c20aa958d011c046007850219b80168b390de3de863e00183e606880269a694b9011c046531802b9a680270068026568802a0aa94c500ac02a00995a2006801e00595b626b85ea001808e53182163c783f6193954202e84963a4408f009804700682aa5684027005804602380260fd801a0aa802a001824e36082923ad90c61ca94ba06583e60c6805e03ba2a65339ce215094d1009c01636089ca245802200186d631f802613d8429023c0463608dfa00880c6005824e02386d638b821a083829657386fa0a487721938356551816213095c1023c01a00583f602383f6093800636080c6431872a0a481960ff95460f9829e017a2a656e9ce215095bd023c00637e801a00880162d58f1e0d283e219381620ad809655195c213983e68a18c464c3814601795be21388ad011c08e0fd801a007801603895d235888ce5328f1e1938045038c01a02383f6266801e038a4c602e40e300682aa1968dfa0088016538800608f834a058955608c83e6177960a60a8192139408f006821602395d20aa94e1023c08e4768006358801a26b824e2458dfa00880c600582960a4864e04e9546058963a20a83e634e90e2439829e27e8a0e40290460389892349810e2cd82462e495bd043c84e24595ba465840e8f5873a1cb95be5709da61b887223ee408f006801e0aa82e6001849652e401b031801e00195ca56b808e589801a20ba566565824e0c6954d023c0c657295ae001801e0b98496553401b031800600695ca56b865a0058e2655387d612583e6831a0861a0909e13b401b031801656b95ca0018022007954e0f9801a18194da17981a2565824e1848eb6830401b03195ca553849600794fa3c184ee04b401738982b20318b5e46f8016398916a45b801a565866200780068cb85ba56b80c20fd808e32d94d9023cdfa35b89a60898dba023401b38980c62d7801639891be007800600694da179810e42786122318e1e096904a128410f00794fa0b694fa09395ae5538eb613b82fa8eb401b36092561278349005ce2603191be2d7801a27981563a38ece18588c22318b562dea2825f6812204380160ce41573898cb6006c0c644f8e2646f8b5e00680c30988d4e2728e225de856e1538ae5006d4ca559913e38980c646f8b5e0fd80c200698660c294f22e38b7a17b856e0e38e21006c0c253295660fd80c65728a2a26c8e2646f8b5e3498e1623290063dd9e0e00195a237e8a460fc958e360863656895460f9824e3ad94ca465801a148925282a825e769401b56e95a2093829255184e2006816293b83e60178a0e3ee909257040c353295660fd80c65728a2a26c8e262d780c234988ca4058f4e16d8006808854656885020b6958e18494f1030c0c63898b5e46f83f6532956616d838e5728a2a26c913a44f82b238880065688df6023958e36086128b880c256e8e9656f872a431872622d8195023c91228f8d6e19b850208999aa1a297f634d8d2e3d58f623bb82860a28f423de81563a190e214f863e89c8e3e0b78bce0238b163a0438f53295ca44f8bfe3058c1e3038e1a56f87028b895ba103862e3a5878e03088a29af42b345083b2456838e43d82b21028e7239b917a4618d7a7658b0a0bc86d630a9152)) (q (ReplayFast.packedGroup 6 0xdd9fde2af846655581be66141d301b80b610a800a13d416b002806e02d800610a83ce13b400b001800a01b80b610a8232092409333984f1002c22a04d819a01b80b6001842a107833e07481de7c49fde00281d27c4819a11c9f3e2c4846202482660d183667f0816a3ae8e7e0ca854a0a1c61e00d8621099cb120668cb9002c12e11b8c92202908e3af800908ac22a01b80b683d800610a8266387820702d9f66007820683f820214ea0c22428a6a0c984b9099c0b608aa0f601b800610a823333983ce13c422b01b80b62ff81b3092800501be39e01b8006061c18602c41af06b81b202cc0b602c84b506cc1ae02da2b610a41af0318b5e06b81b207ec2a20ab97565d441b303181ae2d7801e0ae81b207ac5f607e41b303181ae0ae8b5e07e80c606b80063c982ba2d782a66d08d6237e81ea33d8c2a06c824e0a487b20a1816212683e613441eb0318f2638787b202d849a0f9a33106cc0b61898ca906bc1b206b8f1e1a0860e0be41b30d2800602d8022071823a3078ede082821205187723f641af06b904a01f8236031834a0bea2b66058d02388a37a18e8a2224083fa89b41af02d834a0718c1e3878e1a0ac8a2692281463f6882633f41a31409a89067e4a699d8e4905dc21e242807a0bf41230488106374824e3608e1e3858f063ad81c613b81121548062076897a9228cf105cc1060018e1e3c186de092a64e13b4123041824e3c18e1e13c8175041c1223608dde093802200d82960ef872a15c80060ff879614984f2071823a0414123360824e00886d604840d7068999a5e785da67540cf0ed890500ec4f200187d600e814200780c6066817210e80ce7d4a0da14e81ad033c0061f580c610e80ee00780d669d9a8600d80c600780061f580ee035817e3868e5a6a484fe11a8dce2a682422e1a52207480ce06c90627f49df207a40d70f98b8a0358dce2a68b8694882c606c99261409f9505fda8a0f9994d05cc0361a6817e11287d606b80ee386803a0d1801e031866639790ca13f8c2a035846a3738a9a05c8b8626783c6033906206c9fd207a9e467f69f2e7f18abe06741b3107844106bc01e82b9f52836861214da262824417f1a687d600d801e031906e121866632c8c96397817218483ca898817e0f99f568258536839417f65b88666564173031830a1288b863868dca13f90ca82e414300d84f20018022031803a1f581720c281423798d1e2e18b960ed83ce345856e388840694887e23ee84ae13f812e05f81ae1218c2d06bc01e7f78362864417f3e3866505cc4f200187d600e803600780c618483ae0f183ca1a084d63778e0213f887e25d81e62898e2293f833e24aa2621faa1721b9831210e906e1cb84861409a49050c01e0c283b6147412324589ca050874e80a41072f68045023c9ca06b4047008a36206c8ddd00dc03602380463c140f379681b675f408f00d8e1e011881a13b81c608d8eb500dc04605c804604184f200180363888e0203c403720e8796084820a023827209a821604189e6008801e031831e08e8f1203a85360488bda12a848e96da3622b8898635e82fe00d817e08a890e1e79f79048c08e01189e629d8a8a2c8812105cc21289e410700889e604180f33a38cb5023c9e63a3a25632d4047186808e0118b5611f979241280f1011c08e18689e60998172379804638781773ad81c505ccd7a0ea408f008861a0e1823227981760f3808e0c28d4a05c4177008861a0e18232279847e2ec979215b843e1eda64105cc97e008870215b83a503cc61a27980f20f5400b05c800a05d417f00880c605f81f50b1c6128a4409b02692863ed82c629942df76b9e82837a0ca80480bb2b080b90b5c05e1bd9c51043c2da04342d3431872a32f4243010824207942cb00780c635442b70d78356199427f09f82c90a1c76665291aa6a1427f0b580e20a1853210c827d02dc2b60d280b5067c73602e80da34c819e3a7405b01687360afc08a0db8b2504ac75604a4277008928609d84810aec8125bf429f8c186250a0c2820a7841e10da0f102bc0ae0a442b3122801d034c052034414f01d830612e8dde09e821d02cc42e05380b20ac8bee7c0414f01d843201fa1b2412a1d2007841683da26e89e8a7e2bb980e872a18214ca1a20128396786814e81742b310b80b27bf8c8e2f1801e412807e7c19eda2b286a60be834601da26e29f8aee6039ef27af8b0e0b085323429ed63d68a720ee8d323eb86d2753428732a82ca0e0841a34182d103bce0a0a1843603b40bb1cd8b1202e8b6d0a7de8a1089ef90a2c1c60079e4e0b882da03183c60e783ca47f9e667ba808a0a2819a0a784f63218cde09289624558d9e0c88e261ec428b07183c647f839e799808a0f29eea2c4801e79382de0b680c60a2801a0a78faa3c28ea203482aa553429f11984f63379ef5006c01e006a306009428b0768cba78942877919ede1089e79096c2aa0a98025091c35a1c3423b017928e104841670e408713b82da0214233) (ReplayFast.packedGroup 6 0x5ce1e13f8bd62938022318978e100a33e99d400f0038022316800e380a56e13f400f00084f20f2800e428887e00e400f000800613c83ca0f184f611d80020028a4e38780de184803602d801e031a176003833632781ce19993760aa81a1003c036010872a0088a4e00080de1e58d4a1bc8dd6387834638084fe35e8d9e02d82d6552828e1ae824201e82de0a2841e7f2819275d80ba7cd400300180b600081c638780b6000823a1758af6071800a00780c605980ea36a853a3868a26948845a1e3869a0038016006902a6cf8c1e2919b0e11e88f66bd862e05280a1006ca7e2898bde00d82ee0c2872a09d81f63389086309401702d800200781668c1a261003c0b6000801e059a2628c180b600081c6007816694885d603a853a08e8e1a289800a1a6801a1f88bde36a801600a8ce211e812606581c274d9866003402b0c281ad006c0b60718e1a08e80c63078fba1f982b611e400300a80b6016801a12880220078002019810a1158ba23168682153829625d8ded019c02a02d84a20068002385805a093a30601984ee04c86861548d828a081da16a874a8fd8cf1019c02a02d84a2002869a019406f5d88e625d44067002805a13aa306005802a38880b600684a200780c68a0806607a82b9019ce2209380b6008806623182d20cb83721eb843d016c0b600a84a213c805a8c1824e00280b6031902a17284f6154a4fe076869a10e80ed016c02a00680b6128801e069805a01ba26285d406f002869a49c8e5a0b2405b00a80b6006810a12884f200280223809d9613d8e221a1a28234f8d4a057a17617f869a0b28a4603b81de07683de0a48b860e2401b006805720684f5006c23600d80b600a84a20028022031834a1a68212082852a006877213b981604e80ee06a8cee455805638090ce2878d460258a25015c00a02d80c63c987b247e8db60f9802f0cda0dd000c01e3888002381a52100ac02200b88f23078e1e7b18cea339802a00280c613a8b5e4668152007837a015821a222820e045800a03181fa6cf402f00280c600b902a00a8e1e0c28baa5e4803b13d82960a4a4fe076803900bce1a387802e0c284f68959d96111896e2f58a164148c7500bc11a3868e1e02d80220168c2230484b23918052017802e28987a22a6405b0468e1e0164053031800a0148e29016c7e2031800a38a802e014c3e605f9a8e3999a8500bc0b6007a5220cc402b13c802223c8cea33984ee007802a02182da17885f217b802e014811e04c405300280c600d80d608f8e1e3058c1e167919a16b91ce2529b3221e86c27f1402f0319b3e00d96fd00ac00a031811e3ca400f008803604a400b02d800a003802a7c180a6001402b02d800e06c800e00a802e001402b001802a00380b201b82f900ac00e002a1d2412800e02d81b1003c00a001a2b6387812d002c00600a8d2600280b600780be14e853201c84de092851e0269d7e79680f2386a522898825e2a3854a00384ee01481e634883167cf808a0348e9a8998b26024833d014ccea42187e1003c02a001805a00780be14e853201c9e5a04d800a75f8d26097851e89884de02d824a2f680f2026800e163859a0a5400f0d19d7e0149f3e0f7808a00380d21ef830101cc00a01da2b60bea2a20619de2860806e7af405b02d801e830853a14c9f668a8a0a500ac02a8ad80da001402b0168d2600a81420a1807202d800634984de0928ede10a802a066805a00d800a008801e1b98536796817230582623078ce633a872a3f6833e85c8abe156417302d800610a84f2050c00602d842a0f284ea42882960a481da050402b0168172184800600d800a02d801e031a2621b9853603c802a096a32d05cc4ee026405b0168005055c236497413f0a58f1e0938625016c0b610a813e18c83ca0cf839e0d18626152824a386805a01cc20215ea6760a5405b02d824a34984de002801e1b9807214d9e5a75f80f2014805a0af9fce1c79a6104fc0b60928e1a10a8d26137800a008801e031821605c820a084827a2f6814e0c48ad604f86e614d9e5a7d99d7e04d81ba7f78cea421800e1e2890d04fc0b610a824a002801e898a52215d860e2a3813e055922505cc0b6007820a084817214d86e689885723c741730078d32085800a00880f21e283f5053d06296d406f06d806d03dd0a20a540db89f80b102fc0b603d9ed6830a2b602f406f01f80b60018426833826e83a980a3ef8ea61cd83460e480da806402f00280b676d8426786400b01b800a00b9ed60079e5a14e852e7c1a2827af409b02d81d100bc27200b820618c402f002817209c801e081861e360809a9339e5a0f0864200b814d026cd8209c8a0201a857a8c289ca026420702d83c60ee81d105cc0b61a381720f181d310a800505ccdd609c817218741bf02b899105ac0229448805025c0963ac400b002800504bc0b6089400b01b80b60928e1e01b80b610a800a13b83a20f1824a0748cd204b8cea321816a0cf80c67b18206107834e2f39f3e))) (ReplayFast.packedGroup 6 0x180c6002801a000904a40aa5c20be80420c240070058006008801e00080120ef800e009829e06b4027003800241280120ef801e01d802201f90a280a8292087a37a99b4023007800e00080120ef8cf6340804a23488ea078817a0038002876a1de0b38a7600a8e02320401f003800200483be33d904a0d2a37a876a1de29da4ae3204013003800241280b6007a5c28a8827d003c01a003800209b800a0318022004a38e38784ea0c29029008e27e0004013000801a003826e00280c60048e160c2902a13a82f9004c012000401b0008e0200480178ad8001003c02213d800e23c80020038e02004d04a388400f000800613b839213d800e3348cea032801238780cd004c00a02d80c62d787b2307919a054820e7989ee21199e79003c00e00084ee0eb83928e7a2a242f8cb5003c002001826e00384ee0eb800a03180ce2d7807e388a22246681520de80b6038a39e00480260ae825e74e4013002801e03185e601b400f4128003005800e1a080120008016387801a00b800e00280c61848d82093857216081060a4896a376803213c824500cce1a3878022307871a922816d006c0020058012001802e003800a02d802200780c640a81563878e1a3038c1e0a487b21a0858a15c871a0068a2624e88a225e805e08ea4fa01883e633a877a0bd81f1006c1461ee8352072855d005c0120a589822f6898e25da2ea3c78f3a000813e1468e1e1ff4013003800202d802207180123c7852a0408681004c00202d81c60038022005801200c8832006868215480fe07680e500cc0b6004801607188b6000800e04484ee18480221a080c200e4013001801600080b6071800e00880c600488320a183ca00686821f3855232987c28ba81da26281761f680ed006c0b613d81c5004c0b60058002071800e006801200c83ca184868238580f500cc0b6071884613b401302d81c6005800200b800a00780c600d828613b801225d8dda27289de0a48296076858203b8cf20438a461658c2a00c403702d81c6005801a385800200883ca13a90a203082d1006c0b60718016000800e388801a00d84ea1848d4e1a0803b1ca90c60df403700580020038dd2006861200886820dc83420138299005c00202d81c600b800e00280c640a863218980060f284ea1ec8b5e3ce824e07e858a15c82ba3c982a60f99b3e01780160a08e1606f893e27a82d222388b60e6402f00080b600d8a6a071800200d8a6a003800a031902a00b827218c83d28468c0e3868efa052a33e24240370008a02003803a00d8e1e2f6803e0f4804318490a2329403f28082720a1803e360a36237785162e78c2500fc06a023403701a800209c80b607180360f1808d00ec06a000827202d803a431803e07180360f19e4100fc00209c803a4a1879624281fe431800e280806a0088c123878c221c080467908612329403b0008a02272a3c200d8e1a418403700080b607183c6004402f02d800209c806a05a83c603181c646583d2280800e00280223b7802e025814620988361ae8cfe088902900bc29a0a485861a0401b0008dd6004c0020a18122003c00600380020088e02006826a0858212082827209e819e0048e1e100811a00b8056000860e00280b600780c608e8f1203a8bda05382ca14d8a4611e90863098ae2060890e02a81e100bc00e00280b600780c622682da38a84f20148491004c002004a3060a1401300680023808036082819e02da176071800e007860e13a80120ba80c68e6801e06382ae8c940270569951004c01a08582123808e22000803602d81c60f2860e09a84ea02b803a77d820a008834a1dc8162067a17600280c600b80122918e6e03b802629b8901004c0020068e02388803602d81c60f2860e09a84ea02b803a084820a008834a1dc819e85d821600780c68cb8bae141850a14093a66ae9ac664c9a9e0fa83ee004403b09e82721e188da3b6401302d80023808e22006821208280220d28772071803613a819e85d82c209c8216031871e21a9df603b81aa24091561d4924e3108ab61398e8a02080121b29d6900bc0b60008e02388801a183821208280220d28772058800e04f864e09a81c609e803613a80ae0f282168d6819e85d82c231b8256002801e031805e00b8a263198db2368878e0518e4212c84e64558cf22ad8afe02080fa2c3884e0098e6e8cb803a697992a688936e6959a4a244850e1448a3a64b8c3e1bf8fee3a2822e3b0403b00780c61409a9e6ae9ac664c86fe4248a3a2448fee3fe8ec23cda6ad009c01e0b2802600e85026a09a7669fa4f294ea3d500eda3268d9a2e64ba53a93c403702d8056071401b003829e000401700280b60078da67d58536825400f00180b60038002002823a38084fe0068bd635e8036008801e0318e1e005804203a90c68c1815e0a1a2622358f1200f825214d897627783da0a4806a465818a075814e11e8a4613ea54210e402b289a48a02781ed006c00e02d81c5)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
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
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z533:=zl 10 0 [11,8,14,2,26] (by decide)
  have Z545:=zu 10 1 [11,14,42] (by decide)
  have Z551:=zu 10 1 [8,14,42] (by decide)
  have Z556:=zu 10 1 [14,2,42] (by decide)
  have Z557:=zu 10 1 [14,26,42] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z900:=zu 17 0 [21,25,1] (by decide)
  have Z901:=zu 17 0 [21,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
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
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1046:=zu 20 0 [21,22,52] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1375:=zu 26 0 [24,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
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
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1480:=zu 28 0 [30,20,12] (by decide)
  have Z1481:=zu 28 0 [30,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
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
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2002:=zu 38 0 [39,34,54] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2073:=zl 39 0 [38,37,47,55,7] (by decide)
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
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2705:=zl 52 0 [53,54,60,36,20] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2791:=zu 54 0 [55,52,22] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2803:=zu 54 0 [52,38,22] (by decide)
  have Z2806:=zu 54 0 [50,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3069:=zu 59 0 [63,51,43] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3285:=zl 63 0 [62,61,59,55,47] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3401:=zb 8 0 (by decide)
  have Z3430:=zb 10 5 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3471:=zb 15 2 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3536:=zb 22 0 (by decide)
  have Z3538:=zb 22 1 (by decide)
  have Z3539:=zb 22 2 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3542:=zb 22 4 (by decide)
  have Z3543:=zb 22 5 (by decide)
  have Z3546:=zb 23 1 (by decide)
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
  have Z3581:=zb 27 0 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  have Z3594:=zb 28 3 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3606:=zb 30 0 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3617:=zb 31 3 (by decide)
  have Z3618:=zb 31 4 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3649:=zb 34 4 (by decide)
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
  have Z3688:=zb 38 5 (by decide)
  have Z3690:=zb 39 1 (by decide)
  intro h16 h70 h78 h79 h87 h90 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u15 := (R u79 (m.sepC 14 (by decide)) 79)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 126)
  have u111 := (R u109 (R u107 (R u79 (zu 46 1 [44,42,14] (by decide)) 79) 107) 109)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u77 := (R u109 (R u79 (R u78 (zu 12 1 [13,14,44] (by decide)) 78) 79) 109)
  have u74 := (R (R (R u78 (R (R (zl 13 1 [12,15,9,5,45] (by decide)) u70 70) u77 77) 78) u80 80) u110 110)
  have u94 := (R (R (R u78 (R (R (zl 13 1 [12,15,5,29,45] (by decide)) u70 70) u77 77) 78) u80 80) u110 110)
  have u30 := (R u94 (m.sepC 29 (by decide)) 94)
  have u93 := (R u126 (R u94 (R u78 (zu 29 1 [28,13,61] (by decide)) 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 (zu 29 1 [31,13,61] (by decide)) 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 (zu 29 1 [21,13,61] (by decide)) 78) 94) 126)
  have u10 := (R u74 (m.sepC 9 (by decide)) 74)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29105 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 39 4 (by decide)),(R (zp false [17,57,63] [] 0 0 (by decide)) u128 128),bk1.1.1.1.1.2.1⟩,⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(zp true [35,37] [32] 0 1 (by decide)),(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨Z1996,(R (R (R (zp true [21,22,31] [] 0 0 (by decide)) u86 86) u87 87) u96 96),Z1996,Z1996⟩,⟨Z2750,(zp true [47,55,62] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨Z180,(zp true [7,11] [32] 0 1 (by decide)),(zp false [23,24,27] [] 0 0 (by decide)),Z180⟩,⟨Z1255,(zp true [7,19,59] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨Z2097,(R (zp true [21,59,62] [] 0 0 (by decide)) u86 86),Z2097,Z2097⟩,⟨(R Z2892 u128 128),(zp false [33,51] [40] 1 0 (by decide)),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u74 bk65.2.2.2.2.1.2 74),(R (zp true [19,21] [32] 0 1 (by decide)) u86 86),(R u74 bk65.2.2.2.2.1.2 74),(R u74 bk65.2.2.2.2.1.2 74)⟩,⟨Z1432,(zp true [7,37,62] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk45.1.2.2.1.2.1,(R (zp true [25,41,55] [] 0 0 (by decide)) u90 90),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(zp false [3,39,53] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩,⟨⟨(R Z932 u86 86),(R (R (zp true [25,31] [32] 0 1 (by decide)) u90 90) u96 96),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨bk43.1.1.2.2.1.2,(R (zp true [11,31,55] [] 0 0 (by decide)) u96 96),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk113.1.2.2.2.2.2,(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3500,(R (R (zp false [5,54,63] [] 0 0 (by decide)) u70 70) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 47 3 (by decide)),(R (zp false [18,24,63] [] 0 0 (by decide)) u128 128),bk65.1.1.2.2.1.2⟩,⟨Z1151,(zp true [37,62] [16] 1 0 (by decide)),Z1151,Z1151⟩,⟨(R Z2044 u111 111),(R (R (zp true [21,26,28] [] 0 0 (by decide)) u86 86) u93 93),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2806,(R (zp false [5,23] [40] 1 0 (by decide)) u70 70),Z2806,Z2806⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [7,31] [32] 0 0 (by decide)) u96 96),(zp false [23,53,57] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨(R (R Z1330 u10 10) u30 30),(R (R (zp true [7,22,28] [] 0 0 (by decide)) u87 87) u93 93),(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨(R u74 Z2201 74),(R (R (zp true [22,31,38] [] 0 0 (by decide)) u87 87) u96 96),(R u74 Z2201 74),(R u74 Z2201 74)⟩,⟨Z2975,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),Z2975,Z2975⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),(R (zp true [21,26] [32] 0 1 (by decide)) u86 86),(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨(R Z1488 u30 30),(zp true [11,19,26] [] 0 0 (by decide)),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨Z2435,(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),Z2435,Z2435⟩,⟨Z3255,(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),Z3255,Z3255⟩⟩,⟨⟨(R Z988 u87 87),(R (zp true [25,62] [16] 1 0 (by decide)) u90 90),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1859,(zp true [11,41,55] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2628,(R (zp true [31,47,62] [] 0 0 (by decide)) u96 96),Z2628,Z2628⟩,⟨Z3564,(zp false [17,20,23] [] 0 0 (by decide)),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z88,(zb 53 2 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),Z88⟩,⟨Z1170,(zp true [47,55] [16] 0 0 (by decide)),Z1170,Z1170⟩,⟨Z2062,(R (R (zp true [21,31,35] [] 0 0 (by decide)) u86 86) u96 96),Z2062,Z2062⟩,⟨(R Z2839 u87 87),(R (zp false [17,63] [40] 1 0 (by decide)) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u79 Z331 79),(zp true [7,59] [16] 1 0 (by decide)),(R (zp false [24,53,63] [] 0 0 (by decide)) u128 128),(R u79 Z331 79)⟩,⟨Z1391,(R (zp true [7,25,59] [] 0 0 (by decide)) u90 90),Z1391,Z1391⟩,⟨bk107.1.2.2.1.1,(R (zp true [22,47,55] [] 0 0 (by decide)) u87 87),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk107.2.2.2.1.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R Z616 u80 80),(R (zp true [21,47] [16] 1 0 (by decide)) u86 86),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),(R (zp true [11,21,62] [] 0 0 (by decide)) u86 86),(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,⟨bk113.1.1.1.1.2.2,(R (R (zp true [28,31,41] [] 0 0 (by decide)) u93 93) u96 96),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3325,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),Z3325,Z3325⟩⟩,⟨⟨Z1005,(zp true [26,62] [16] 1 0 (by decide)),Z1005,Z1005⟩,⟨Z1887,(R (zp true [19,21,38] [] 0 0 (by decide)) u86 86),Z1887,Z1887⟩,⟨Z2661,(zp true [35,55,59] [] 0 0 (by decide)),Z2661,Z2661⟩,⟨Z3594,(zp false [17,23,53] [] 0 0 (by decide)),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z158,(zb 59 4 (by decide)),(R (zp false [20,27,63] [] 0 0 (by decide)) u128 128),Z158⟩,⟨Z1214,(zp true [7,11,26] [] 0 0 (by decide)),Z1214,Z1214⟩,⟨Z2081,(R (zp true [21,37,59] [] 0 0 (by decide)) u86 86),Z2081,Z2081⟩,⟨Z2865,(zp false [20,54] [40] 1 0 (by decide)),Z2865,Z2865⟩⟩,⟨⟨(R u16 Z368 16),(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),(R (zp false [39,54,63] [] 0 0 (by decide)) u128 128),(R u16 Z368 16)⟩,⟨Z1416,(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),Z1416,Z1416⟩,⟨bk107.2.1.2.1.2.2,(R (R (zp true [25,31,37] [] 0 0 (by decide)) u90 90) u96 96),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3076,(zp false [3,23,51] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1742,(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),Z1742,Z1742⟩,⟨bk49.1.2.1.2.2.1,(R (zp true [28,38,59] [] 0 0 (by decide)) u93 93),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3401,(R (zp false [5,27,33] [] 0 0 (by decide)) u70 70),Z3401,Z3401⟩⟩,⟨⟨Z1031,(R (zp true [28,62] [32] 0 1 (by decide)) u93 93),Z1031,Z1031⟩,⟨Z1955,(R (zp true [19,31,62] [] 0 0 (by decide)) u96 96),Z1955,Z1955⟩,⟨Z2680,(zp true [37,59,62] [] 0 0 (by decide)),Z2680,Z2680⟩,⟨Z3649,(R (zp false [17,27,63] [] 0 0 (by decide)) u128 128),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 41 4 (by decide)),(zp false [18,20,53] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z1096,(zp true [35,55] [16] 1 0 (by decide)),Z1096,Z1096⟩,⟨Z2018,(R (R (zp true [21,22,41] [] 0 0 (by decide)) u86 86) u87 87),Z2018,Z2018⟩,⟨(R u126 Z2768 126),(zp false [3,17] [40] 1 0 (by decide)),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z186,(R (zp true [7,22] [32] 0 0 (by decide)) u87 87),(R (zp false [23,24,63] [] 0 0 (by decide)) u128 128),Z186⟩,⟨Z1261,(R (R (zp true [7,21,28] [] 0 0 (by decide)) u86 86) u93 93),Z1261,Z1261⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp true [22,25,41] [] 0 0 (by decide)) u87 87) u90 90),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk113.2.2.2.1.2.1,(zp false [39,53] [40] 1 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u78 (R u74 Z496 74) 78),(R (zp true [19,28] [16] 1 0 (by decide)) u93 93),(R u78 (R u74 Z496 74) 78),(R u78 (R u74 Z496 74) 78)⟩,⟨Z1448,(zp true [7,41,47] [] 0 0 (by decide)),Z1448,Z1448⟩,⟨bk45.2.1.1.2.2.2,(R (zp true [25,47,59] [] 0 0 (by decide)) u90 90),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨bk109.2.2.2.2.2.1,(zp false [3,51,54] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z941,(R (zp true [25,38] [16] 1 0 (by decide)) u90 90),Z941,Z941⟩,⟨bk107.1.1.2.2.1.1,(zp true [11,35,38] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.2.1.1.2.2.2,(R (zp true [31,37,62] [] 0 0 (by decide)) u96 96),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3517,(R (zp false [6,17,63] [] 0 0 (by decide)) u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 48 0 (by decide)),(R (zp false [18,27,63] [] 0 0 (by decide)) u128 128),bk1.1.2.1.2.1.2⟩,⟨Z1156,(zp true [38,47] [32] 0 1 (by decide)),Z1156,Z1156⟩,⟨Z2050,(R (zp true [21,26,38] [] 0 0 (by decide)) u86 86),Z2050,Z2050⟩,⟨Z2815,(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),Z2815,Z2815⟩⟩,⟨⟨Z263,(zp true [7,37] [32] 0 0 (by decide)),(zp false [24,27,33] [] 0 0 (by decide)),Z263⟩,⟨Z1365,(R (zp true [7,22,55] [] 0 0 (by decide)) u87 87),Z1365,Z1365⟩,⟨bk43.2.1.1.1.1,(R (R (zp true [22,31,59] [] 0 0 (by decide)) u87 87) u96 96),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2986,(zp false [3,6,39] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [21,31] [16] 1 0 (by decide)) u86 86) u96 96),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1573,(R (R (zp true [11,21,22] [] 0 0 (by decide)) u86 86) u87 87),Z1573,Z1573⟩,⟨(R (R (R Z2483 u80 80) u110 110) u111 111),(zp true [26,37,59] [] 0 0 (by decide)),(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R (R Z2483 u80 80) u110 110) u111 111)⟩,⟨Z3270,(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),Z3270,Z3270⟩⟩,⟨⟨Z992,(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),Z992,Z992⟩,⟨Z1867,(zp true [11,47,59] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨Z2645,(zp true [35,37,38] [] 0 0 (by decide)),Z2645,Z2645⟩,⟨Z3572,(zp false [17,20,39] [] 0 0 (by decide)),Z3572,Z3572⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 54 5 (by decide)),(zp false [20,24,39] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1202,(zp true [47,59] [16] 1 0 (by decide)),Z1202,Z1202⟩,⟨Z2066,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u86 86) u96 96),Z2066,Z2066⟩,⟨Z2846,(zp false [18,39] [40] 1 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨(R u79 Z344 79),(zp true [7,62] [32] 0 0 (by decide)),(R (zp false [27,39,63] [] 0 0 (by decide)) u128 128),(R u79 Z344 79)⟩,⟨Z1398,(zp true [7,26,41] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨(R (R u107 Z2241 107) u111 111),(R (zp true [22,55,62] [] 0 0 (by decide)) u87 87),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨bk107.2.2.2.2.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (zp true [21,55] [32] 0 1 (by decide)) u86 86),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u16 Z1635 16),(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp true [28,31,62] [] 0 0 (by decide)) u93 93) u96 96),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3337,(R (zp false [5,23,24] [] 0 0 (by decide)) u70 70),Z3337,Z3337⟩⟩,⟨⟨Z1016,(R (zp true [28,37] [32] 0 1 (by decide)) u93 93),Z1016,Z1016⟩,⟨bk45.1.1.2.2.1,(R (zp true [19,21,62] [] 0 0 (by decide)) u86 86),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2666,(zp true [37,38,47] [] 0 0 (by decide)),Z2666,Z2666⟩,⟨Z3614,(zp false [17,24,33] [] 0 0 (by decide)),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z162,(m.conC 7 (by decide)),(zp false [20,39,53] [] 0 0 (by decide)),Z162⟩,⟨Z1218,(zp true [7,11,37] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨Z2085,(R (zp true [21,38,55] [] 0 0 (by decide)) u86 86),Z2085,Z2085⟩,⟨Z2870,(zp false [23,27] [40] 1 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨Z385,(zp true [11,38] [16] 1 0 (by decide)),(R (zp false [53,57,63] [] 0 0 (by decide)) u128 128),Z385⟩,⟨Z1420,(R (zp true [7,31,59] [] 0 0 (by decide)) u96 96),Z1420,Z1420⟩,⟨bk107.2.1.2.2.2.1,(R (R (zp true [25,31,55] [] 0 0 (by decide)) u90 90) u96 96),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3093,(zp false [3,24,27] [] 0 0 (by decide)),Z3093,Z3093⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [22,47] [16] 1 0 (by decide)) u87 87),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1755,(zp true [11,26,62] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk49.1.2.2.1.2.1,(R (zp true [28,47,55] [] 0 0 (by decide)) u93 93),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3434,(R (zp false [5,27,57] [] 0 0 (by decide)) u70 70),Z3434,Z3434⟩⟩,⟨⟨Z1035,(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),Z1035,Z1035⟩,⟨Z1962,(zp true [19,37,59] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨Z2705,(zp true [38,41,62] [] 0 0 (by decide)),Z2705,Z2705⟩,⟨Z3656,(zp false [17,39,51] [] 0 0 (by decide)),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 42 3 (by decide)),(zp false [18,23,27] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z1102,(zp true [37,38] [32] 0 1 (by decide)),Z1102,Z1102⟩,⟨Z2025,(R (R (zp true [21,22,62] [] 0 0 (by decide)) u86 86) u87 87),Z2025,Z2025⟩,⟨(R u126 Z2777 126),(zp false [3,39] [40] 1 0 (by decide)),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z190,(R (zp true [7,25] [32] 0 1 (by decide)) u90 90),(zp false [23,27,53] [] 0 0 (by decide)),Z190⟩,⟨(R Z1304 u90 90),(R (zp true [7,21,38] [] 0 0 (by decide)) u86 86),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp true [22,25,62] [] 0 0 (by decide)) u87 87) u90 90),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2942,(zp false [51,54] [40] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z512,(zp true [19,47] [32] 0 1 (by decide)),Z512,Z512⟩,⟨(R (R Z1461 u90 90) u96 96),(zp true [7,47,55] [] 0 0 (by decide)),(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨bk109.1.2.1.2.1,(R (zp true [26,28,47] [] 0 0 (by decide)) u93 93),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R (R u126 (R Z3205 u110 110) 126) u128 128),(R (zp false [3,57,63] [] 0 0 (by decide)) u128 128),(R (R u126 (R Z3205 u110 110) 126) u128 128),(R (R u126 (R Z3205 u110 110) 126) u128 128)⟩⟩,⟨⟨Z959,(R (zp true [25,47] [16] 0 0 (by decide)) u90 90),Z959,Z959⟩,⟨Z1840,(zp true [11,35,62] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨bk113.2.1.2.2.1,(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3536,(zp false [17,18,23] [] 0 0 (by decide)),Z3536,Z3536⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 48 5 (by decide)),(R (zp false [18,57,63] [] 0 0 (by decide)) u128 128),bk1.1.2.2.1.1⟩,⟨Z1160,(zp true [38,62] [32] 0 1 (by decide)),Z1160,Z1160⟩,⟨Z2054,(R (zp true [21,26,62] [] 0 0 (by decide)) u86 86),Z2054,Z2054⟩,⟨Z2821,(zp false [17,23] [40] 1 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨Z300,(zp true [7,41] [16] 1 0 (by decide)),(zp false [24,27,57] [] 0 0 (by decide)),Z300⟩,⟨Z1382,(R (R (zp true [7,25,28] [] 0 0 (by decide)) u90 90) u93 93),Z1382,Z1382⟩,⟨bk43.2.1.1.2.1.2,(R (zp true [22,37,55] [] 0 0 (by decide)) u87 87),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk43.2.2.2.2.1.2,(zp false [3,17,24] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R Z589 u10 10),(R (zp true [21,35] [32] 0 1 (by decide)) u86 86),(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1579,(R (R (zp true [11,21,31] [] 0 0 (by decide)) u86 86) u96 96),Z1579,Z1579⟩,⟨bk49.1.1.1.1.2.2,(zp true [26,47,55] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3274,(R (zp false [5,18,39] [] 0 0 (by decide)) u70 70),Z3274,Z3274⟩⟩,⟨⟨Z997,(zp true [26,41] [16] 1 0 (by decide)),Z997,Z997⟩,⟨Z1877,(zp true [11,59,62] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨Z2649,(zp true [35,37,62] [] 0 0 (by decide)),Z2649,Z2649⟩,⟨Z3578,(zp false [17,20,57] [] 0 0 (by decide)),Z3578,Z3578⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 55 4 (by decide)),(zp false [20,24,57] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1206,(zp true [55,59] [16] 1 0 (by decide)),Z1206,Z1206⟩,⟨Z2072,(R (zp true [21,35,37] [] 0 0 (by decide)) u86 86),Z2072,Z2072⟩,⟨Z2852,(zp false [20,27] [40] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨(R u16 Z355 16),(R (zp true [11,21] [32] 0 1 (by decide)) u86 86),(R (zp false [27,53,63] [] 0 0 (by decide)) u128 128),(R u16 Z355 16)⟩,⟨Z1403,(R (R (zp true [7,28,31] [] 0 0 (by decide)) u93 93) u96 96),Z1403,Z1403⟩,⟨bk43.2.1.2.2.1.1,(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3057,(zp false [3,20,27] [] 0 0 (by decide)),Z3057,Z3057⟩⟩,⟨⟨(R u16 Z794 16),(R (zp true [21,62] [32] 0 1 (by decide)) u86 86),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R Z1647 u30 30),(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨bk113.1.1.2.2.2.1,(R (zp true [28,35,55] [] 0 0 (by decide)) u93 93),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3357,(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),Z3357,Z3357⟩⟩,⟨⟨Z1021,(R (zp true [28,47] [16] 1 0 (by decide)) u93 93),Z1021,Z1021⟩,⟨bk109.1.1.2.1.1,(R (zp true [19,25,47] [] 0 0 (by decide)) u90 90),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2672,(zp true [37,41,55] [] 0 0 (by decide)),Z2672,Z2672⟩,⟨Z3618,(zp false [17,24,57] [] 0 0 (by decide)),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z166,(zb 62 2 (by decide)),(zp false [20,51,54] [] 0 0 (by decide)),Z166⟩,⟨Z1222,(zp true [7,11,59] [] 0 0 (by decide)),Z1222,Z1222⟩,⟨Z2089,(R (zp true [21,41,55] [] 0 0 (by decide)) u86 86),Z2089,Z2089⟩,⟨Z2878,(zp false [24,27] [40] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(zp true [11,47] [32] 0 1 (by decide)),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1424,(zp true [7,35,47] [] 0 0 (by decide)),Z1424,Z1424⟩,⟨bk107.2.1.1.2.2.1,(R (zp true [25,35,41] [] 0 0 (by decide)) u90 90),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R Z3100 u128 128),(R (zp false [3,24,63] [] 0 0 (by decide)) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z901,(R (zp true [22,59] [16] 1 0 (by decide)) u87 87),Z901,Z901⟩,⟨Z1774,(R (zp true [11,28,55] [] 0 0 (by decide)) u93 93),Z1774,Z1774⟩,⟨bk113.1.2.2.1.1,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3471,(R (zp false [5,39,54] [] 0 0 (by decide)) u70 70),Z3471,Z3471⟩⟩,⟨⟨Z1041,(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),Z1041,Z1041⟩,⟨Z1969,(zp true [19,47,55] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨bk113.2.2.1.1.1,(zp true [38,55,59] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,⟨Z3675,(zp false [17,51,53] [] 0 0 (by decide)),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(m.conC 4 (by decide)),(zp false [18,24,27] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1111,(zp true [37,47] [32] 0 1 (by decide)),Z1111,Z1111⟩,⟨Z2035,(R (R (zp true [21,25,38] [] 0 0 (by decide)) u86 86) u90 90),Z2035,Z2035⟩,⟨Z2795,(R (zp false [3,63] [40] 1 0 (by decide)) u128 128),Z2795,Z2795⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [7,28] [32] 0 0 (by decide)) u93 93),(zp false [23,39,51] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z1311,(R (zp true [7,21,59] [] 0 0 (by decide)) u86 86),Z1311,Z1311⟩,⟨(R Z2178 u10 10),(R (R (zp true [22,28,47] [] 0 0 (by decide)) u87 87) u93 93),(R Z2178 u10 10),(R Z2178 u10 10)⟩,⟨Z2962,(R (zp false [57,63] [40] 1 0 (by decide)) u128 128),Z2962,Z2962⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [21,22] [16] 1 0 (by decide)) u86 86) u87 87),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R (R Z1465 u90 90) u96 96),(zp true [7,55,62] [] 0 0 (by decide)),(R (R Z1465 u90 90) u96 96),(R (R Z1465 u90 90) u96 96)⟩,⟨bk45.2.1.2.2.1,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3234,(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),Z3234,Z3234⟩⟩,⟨⟨(R Z983 u87 87),(R (zp true [25,55] [16] 1 0 (by decide)) u90 90),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1850,(zp true [11,37,62] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.1.1.2.2,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3542,(zp false [17,18,51] [] 0 0 (by decide)),Z3542,Z3542⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 51 4 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1165,(zp true [41,55] [32] 0 1 (by decide)),Z1165,Z1165⟩,⟨Z2058,(R (R (zp true [21,28,47] [] 0 0 (by decide)) u86 86) u93 93),Z2058,Z2058⟩,⟨(R Z2835 u87 87),(zp false [17,39] [40] 1 0 (by decide)),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z324 u15 15),(zp true [7,47] [32] 0 0 (by decide)),(R (zp false [24,39,63] [] 0 0 (by decide)) u128 128),(R Z324 u15 15)⟩,⟨Z1387,(R (zp true [7,25,38] [] 0 0 (by decide)) u90 90),Z1387,Z1387⟩,⟨bk107.2.1.1.1.1,(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk43.2.2.1.2.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨(R u74 Z605 74),(R (zp true [21,38] [32] 0 1 (by decide)) u86 86),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1587,(R (zp true [11,21,41] [] 0 0 (by decide)) u86 86),Z1587,Z1587⟩,⟨(R u49 Z2505 49),(zp true [26,59,62] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3284,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),Z3284,Z3284⟩⟩,⟨⟨Z1001,(zp true [26,47] [32] 0 1 (by decide)),Z1001,Z1001⟩,⟨Z1882,(R (R (zp true [19,21,28] [] 0 0 (by decide)) u86 86) u93 93),Z1882,Z1882⟩,⟨Z2653,(zp true [35,41,59] [] 0 0 (by decide)),Z2653,Z2653⟩,⟨Z3585,(zp false [17,23,30] [] 0 0 (by decide)),Z3585,Z3585⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 59 1 (by decide)),(zp false [20,27,51] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1210,(zp true [59,62] [32] 0 1 (by decide)),Z1210,Z1210⟩,⟨Z2077,(R (zp true [21,35,59] [] 0 0 (by decide)) u86 86),Z2077,Z2077⟩,⟨Z2857,(zp false [20,33] [40] 1 0 (by decide)),Z2857,Z2857⟩⟩,⟨⟨(R u16 Z361 16),(zp true [11,26] [16] 1 0 (by decide)),(R (zp false [33,53,63] [] 0 0 (by decide)) u128 128),(R u16 Z361 16)⟩,⟨Z1412,(R (zp true [7,28,55] [] 0 0 (by decide)) u93 93),Z1412,Z1412⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp true [25,28,37] [] 0 0 (by decide)) u90 90) u93 93),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3069,(zp false [3,20,54] [] 0 0 (by decide)),Z3069,Z3069⟩⟩,⟨⟨(R u16 (R (R Z798 u14 14) u15 15) 16),(R (R (zp true [22,28] [16] 1 0 (by decide)) u87 87) u93 93),(R u16 (R (R Z798 u14 14) u15 15) 16),(R u16 (R (R Z798 u14 14) u15 15) 16)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [11,25,47] [] 0 0 (by decide)) u90 90),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u113 Z2521 113),(R (zp true [28,37,55] [] 0 0 (by decide)) u93 93),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3378,(R (zp false [5,24,39] [] 0 0 (by decide)) u70 70),Z3378,Z3378⟩⟩,⟨⟨Z1027,(R (zp true [28,55] [32] 0 1 (by decide)) u93 93),Z1027,Z1027⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2676,(zp true [37,47,59] [] 0 0 (by decide)),Z2676,Z2676⟩,⟨Z3633,(zp false [17,27,51] [] 0 0 (by decide)),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z175,(zb 63 2 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),Z175⟩,⟨(R (R (R Z1249 u86 86) u87 87) u96 96),(R (zp true [7,19,31] [] 0 0 (by decide)) u96 96),(R (R (R Z1249 u86 86) u87 87) u96 96),(R (R (R Z1249 u86 86) u87 87) u96 96)⟩,⟨Z2093,(R (zp true [21,47,59] [] 0 0 (by decide)) u86 86),Z2093,Z2093⟩,⟨(R Z2887 u128 128),(zp false [24,57] [40] 1 0 (by decide)),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z404 u80 80),(zp true [11,59] [32] 0 1 (by decide)),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1428,(zp true [7,37,41] [] 0 0 (by decide)),Z1428,Z1428⟩,⟨bk45.1.2.2.2.1,(R (zp true [25,37,47] [] 0 0 (by decide)) u90 90),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R Z3104 u128 128),(zp false [3,30,39] [] 0 0 (by decide)),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z907,(R (zp true [25,26] [16] 1 0 (by decide)) u90 90),Z907,Z907⟩,⟨Z1781,(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),Z1781,Z1781⟩,⟨bk113.1.2.2.2.2.1,(R (zp true [31,35,55] [] 0 0 (by decide)) u96 96),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3493,(R (R (zp false [5,51,63] [] 0 0 (by decide)) u70 70) u128 128),Z3493,Z3493⟩⟩,⟨⟨Z1057,(R (zp true [31,59] [32] 0 1 (by decide)) u96 96),Z1057,Z1057⟩,⟨(R (R Z1991 u70 70) u110 110),(zp true [19,55,62] [] 0 0 (by decide)),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨bk113.2.1.2.2.2.2,(zp true [41,55,59] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,⟨Z3684,(zp false [17,53,54] [] 0 0 (by decide)),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 41 0 (by decide)),(zp false [18,20,23] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨(R (R Z1091 u86 86) u87 87),(zp true [35,38] [32] 0 1 (by decide)),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2002,(R (R (zp true [21,22,35] [] 0 0 (by decide)) u86 86) u87 87),Z2002,Z2002⟩,⟨(R Z2756 u62 62),(zp true [47,59,62] [] 0 0 (by decide)),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z182,(R (zp true [7,21] [16] 1 0 (by decide)) u86 86),(zp false [23,24,39] [] 0 0 (by decide)),Z182⟩,⟨Z1257,(R (R (zp true [7,21,22] [] 0 0 (by decide)) u86 86) u87 87),Z1257,Z1257⟩,⟨Z2099,(R (R (zp true [22,25,26] [] 0 0 (by decide)) u87 87) u90 90),Z2099,Z2099⟩,⟨Z2893,(zp false [33,53] [40] 1 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [19,22] [16] 1 0 (by decide)) u87 87),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1433,(zp true [7,38,41] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk45.1.2.1.2.2.2,(R (zp true [25,41,59] [] 0 0 (by decide)) u90 90),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(zp false [3,39,54] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨(R Z933 u90 90),(R (zp true [25,35] [16] 1 0 (by decide)) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1807,(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),Z1807,Z1807⟩,⟨bk113.1.2.1.2.1,(R (zp true [31,37,47] [] 0 0 (by decide)) u96 96),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3501,(R (R (zp false [5,57,63] [] 0 0 (by decide)) u70 70) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 47 4 (by decide)),(zp false [18,27,39] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z1152,(zp true [37,62] [32] 0 1 (by decide)),Z1152,Z1152⟩,⟨(R Z2047 u111 111),(R (R (zp true [21,26,31] [] 0 0 (by decide)) u86 86) u96 96),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2807,(R (zp false [5,33] [40] 1 0 (by decide)) u70 70),Z2807,Z2807⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [7,31] [32] 0 1 (by decide)) u96 96),(R (zp false [23,53,63] [] 0 0 (by decide)) u128 128),bk65.2.2.2.1.1⟩,⟨(R (R Z1333 u10 10) u30 30),(R (R (zp true [7,22,31] [] 0 0 (by decide)) u87 87) u96 96),(R (R Z1333 u10 10) u30 30),(R (R Z1333 u10 10) u30 30)⟩,⟨(R Z2202 u110 110),(R (R (zp true [22,31,41] [] 0 0 (by decide)) u87 87) u96 96),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u126 Z2978 126),(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [21,28] [16] 1 0 (by decide)) u86 86) u93 93),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R Z1489 u30 30),(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u16 Z2455 16),(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R (R Z3258 u111 111) u128 128),(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z989,(R (zp true [25,62] [32] 0 1 (by decide)) u90 90),Z989,Z989⟩,⟨Z1862,(zp true [11,41,59] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2633,(R (zp true [31,55,59] [] 0 0 (by decide)) u96 96),Z2633,Z2633⟩,⟨Z3566,(zp false [17,20,24] [] 0 0 (by decide)),Z3566,Z3566⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 54 0 (by decide)),(R (zp false [20,23,63] [] 0 0 (by decide)) u128 128),bk1.2.1.2.1.2.2⟩,⟨Z1172,(zp true [47,55] [16] 1 0 (by decide)),Z1172,Z1172⟩,⟨Z2063,(R (R (zp true [21,31,37] [] 0 0 (by decide)) u86 86) u96 96),Z2063,Z2063⟩,⟨Z2840,(zp false [18,20] [40] 1 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨Z333,(zp true [7,59] [32] 0 0 (by decide)),(R (zp false [24,57,63] [] 0 0 (by decide)) u128 128),Z333⟩,⟨Z1392,(R (zp true [7,25,62] [] 0 0 (by decide)) u90 90),Z1392,Z1392⟩,⟨bk107.1.2.1.2.2.2,(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk107.2.2.2.1.1,(zp false [3,18,24] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(R (zp true [21,47] [32] 0 0 (by decide)) u86 86),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1630,(R (R (zp true [11,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z1630,Z1630⟩,⟨bk113.1.1.1.1.2.1,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u93 93) u96 96),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3327,(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),Z3327,Z3327⟩⟩,⟨⟨Z1006,(R (R (zp true [28,31] [16] 1 0 (by decide)) u93 93) u96 96),Z1006,Z1006⟩,⟨Z1888,(R (zp true [19,21,47] [] 0 0 (by decide)) u86 86),Z1888,Z1888⟩,⟨Z2663,(zp true [35,55,62] [] 0 0 (by decide)),Z2663,Z2663⟩,⟨Z3596,(zp false [17,23,57] [] 0 0 (by decide)),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z159,(zb 59 5 (by decide)),(R (zp false [20,30,63] [] 0 0 (by decide)) u128 128),Z159⟩,⟨Z1215,(R (zp true [7,11,28] [] 0 0 (by decide)) u93 93),Z1215,Z1215⟩,⟨Z2082,(R (zp true [21,37,62] [] 0 0 (by decide)) u86 86),Z2082,Z2082⟩,⟨Z2866,(zp false [20,57] [40] 1 0 (by decide)),Z2866,Z2866⟩⟩,⟨⟨(R u16 Z370 16),(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),(R (zp false [39,57,63] [] 0 0 (by decide)) u128 128),(R u16 Z370 16)⟩,⟨Z1417,(R (zp true [7,31,41] [] 0 0 (by decide)) u96 96),Z1417,Z1417⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp true [25,31,38] [] 0 0 (by decide)) u90 90) u96 96),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3077,(zp false [3,23,53] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [22,37] [32] 0 1 (by decide)) u87 87),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1745,(zp true [11,26,47] [] 0 0 (by decide)),Z1745,Z1745⟩,⟨bk49.1.2.1.2.1,(R (zp true [28,41,47] [] 0 0 (by decide)) u93 93),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3430,(R (zp false [5,27,39] [] 0 0 (by decide)) u70 70),Z3430,Z3430⟩⟩,⟨⟨Z1032,(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),Z1032,Z1032⟩,⟨Z1956,(zp true [19,35,47] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨bk49.2.2.1.1.2.2,(zp true [38,41,47] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3652,(zp false [17,33,39] [] 0 0 (by decide)),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 41 5 (by decide)),(zp false [18,20,57] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z1098,(zp true [35,55] [32] 0 1 (by decide)),Z1098,Z1098⟩,⟨Z2020,(R (R (zp true [21,22,47] [] 0 0 (by decide)) u86 86) u87 87),Z2020,Z2020⟩,⟨(R u126 Z2771 126),(zp false [3,20] [40] 1 0 (by decide)),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z187,(R (zp true [7,22] [32] 0 1 (by decide)) u87 87),(zp false [23,27,33] [] 0 0 (by decide)),Z187⟩,⟨Z1267,(R (R (zp true [7,21,31] [] 0 0 (by decide)) u86 86) u96 96),Z1267,Z1267⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp true [22,25,47] [] 0 0 (by decide)) u87 87) u90 90),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk113.2.2.2.2.2.1,(zp false [39,54] [40] 1 0 (by decide)),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨(R u78 (R u74 Z498 74) 78),(R (zp true [19,31] [16] 1 0 (by decide)) u96 96),(R u78 (R u74 Z498 74) 78),(R u78 (R u74 Z498 74) 78)⟩,⟨Z1449,(zp true [7,41,55] [] 0 0 (by decide)),Z1449,Z1449⟩,⟨(R u45 Z2312 45),(R (zp true [25,47,62] [] 0 0 (by decide)) u90 90),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u126 (R u94 Z3191 94) 126),(R (zp false [3,51,63] [] 0 0 (by decide)) u128 128),(R u126 (R u94 Z3191 94) 126),(R u126 (R u94 Z3191 94) 126)⟩⟩,⟨⟨Z953,(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),Z953,Z953⟩,⟨bk107.1.1.2.2.2.2,(zp true [11,35,41] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.2.1.1.1.2.2,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,⟨Z3519,(zp false [6,20,27] [] 0 0 (by decide)),Z3519,Z3519⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 48 1 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1157,(zp true [38,55] [32] 0 1 (by decide)),Z1157,Z1157⟩,⟨Z2051,(R (zp true [21,26,47] [] 0 0 (by decide)) u86 86),Z2051,Z2051⟩,⟨Z2816,(R (R (zp false [5,63] [40] 1 0 (by decide)) u70 70) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R Z268 u14 14),(zp true [7,37] [32] 0 1 (by decide)),(zp false [24,27,39] [] 0 0 (by decide)),(R Z268 u14 14)⟩,⟨Z1374,(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),Z1374,Z1374⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp true [22,31,62] [] 0 0 (by decide)) u87 87) u96 96),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u126 Z2989 126),(zp false [3,17,18] [] 0 0 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z565,(R (R (zp true [21,31] [32] 0 0 (by decide)) u86 86) u96 96),Z565,Z565⟩,⟨Z1574,(R (R (zp true [11,21,25] [] 0 0 (by decide)) u86 86) u90 90),Z1574,Z1574⟩,⟨(R (R (R (R Z2484 u80 80) u110 110) u111 111) u128 128),(zp true [26,38,47] [] 0 0 (by decide)),(R (R (R (R Z2484 u80 80) u110 110) u111 111) u128 128),(R (R (R (R Z2484 u80 80) u110 110) u111 111) u128 128)⟩,⟨Z3271,(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),Z3271,Z3271⟩⟩,⟨⟨Z993,(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),Z993,Z993⟩,⟨Z1869,(zp true [11,47,62] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨Z2646,(zp true [35,37,41] [] 0 0 (by decide)),Z2646,Z2646⟩,⟨Z3574,(zp false [17,20,51] [] 0 0 (by decide)),Z3574,Z3574⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 55 0 (by decide)),(zp false [20,24,51] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1203,(zp true [47,59] [32] 0 1 (by decide)),Z1203,Z1203⟩,⟨Z2067,(R (R (zp true [21,31,55] [] 0 0 (by decide)) u86 86) u96 96),Z2067,Z2067⟩,⟨Z2848,(R (zp false [18,63] [40] 1 0 (by decide)) u128 128),Z2848,Z2848⟩⟩,⟨⟨(R Z349 u87 87),(zp true [7,62] [32] 0 1 (by decide)),(zp false [27,51,53] [] 0 0 (by decide)),(R Z349 u87 87)⟩,⟨Z1399,(zp true [7,26,47] [] 0 0 (by decide)),Z1399,Z1399⟩,⟨Z2242,(R (zp true [22,59,62] [] 0 0 (by decide)) u87 87),Z2242,Z2242⟩,⟨bk107.2.2.1.2.2.1,(zp false [3,18,54] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (zp true [21,59] [16] 1 0 (by decide)) u86 86),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨Z1643,(R (zp true [11,25,26] [] 0 0 (by decide)) u90 90),Z1643,Z1643⟩,⟨bk113.1.1.2.1.1,(R (zp true [28,35,37] [] 0 0 (by decide)) u93 93),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3339,(R (zp false [5,23,27] [] 0 0 (by decide)) u70 70),Z3339,Z3339⟩⟩,⟨⟨Z1017,(R (zp true [28,38] [32] 0 1 (by decide)) u93 93),Z1017,Z1017⟩,⟨bk45.1.1.2.2.2.2,(R (R (zp true [19,22,25] [] 0 0 (by decide)) u87 87) u90 90),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨Z2669,(zp true [37,38,55] [] 0 0 (by decide)),Z2669,Z2669⟩,⟨Z3615,(zp false [17,24,39] [] 0 0 (by decide)),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z163,(zb 62 0 (by decide)),(zp false [20,39,54] [] 0 0 (by decide)),Z163⟩,⟨Z1219,(zp true [7,11,41] [] 0 0 (by decide)),Z1219,Z1219⟩,⟨Z2086,(R (zp true [21,38,59] [] 0 0 (by decide)) u86 86),Z2086,Z2086⟩,⟨Z2872,(zp false [23,39] [40] 1 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨Z386,(zp true [11,38] [32] 0 1 (by decide)),Z386,Z386⟩,⟨Z1421,(R (zp true [7,31,62] [] 0 0 (by decide)) u96 96),Z1421,Z1421⟩,⟨bk107.2.1.2.2.2.2,(R (R (zp true [25,31,59] [] 0 0 (by decide)) u90 90) u96 96),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3094,(zp false [3,24,39] [] 0 0 (by decide)),Z3094,Z3094⟩⟩,⟨⟨Z883,(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),Z883,Z883⟩,⟨Z1768,(R (zp true [11,28,35] [] 0 0 (by decide)) u93 93),Z1768,Z1768⟩,⟨bk49.1.2.2.2.2.2,(R (zp true [28,47,59] [] 0 0 (by decide)) u93 93),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3436,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u70 70) u128 128),Z3436,Z3436⟩⟩,⟨⟨Z1036,(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),Z1036,Z1036⟩,⟨Z1964,(zp true [19,38,47] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨bk113.2.2.1.2.1,(zp true [38,47,55] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,⟨Z3671,(zp false [17,39,53] [] 0 0 (by decide)),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 42 4 (by decide)),(zp false [18,23,39] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1105,(zp true [37,41] [16] 1 0 (by decide)),Z1105,Z1105⟩,⟨Z2026,(R (R (R (zp true [21,25,28] [] 0 0 (by decide)) u86 86) u90 90) u93 93),Z2026,Z2026⟩,⟨(R Z2783 u86 86),(zp false [3,39] [46] 0 0 (by decide)),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z191,(zp true [7,26] [16] 1 0 (by decide)),(zp false [23,27,54] [] 0 0 (by decide)),Z191⟩,⟨(R (R Z1305 u90 90) u93 93),(R (zp true [7,21,41] [] 0 0 (by decide)) u86 86),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2155,(R (R (zp true [22,26,31] [] 0 0 (by decide)) u87 87) u96 96),Z2155,Z2155⟩,⟨Z2946,(R (zp false [51,63] [40] 1 0 (by decide)) u128 128),Z2946,Z2946⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [19,59] [16] 1 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R (R Z1462 u90 90) u96 96),(zp true [7,47,59] [] 0 0 (by decide)),(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),(R (zp true [26,28,55] [] 0 0 (by decide)) u93 93),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111)⟩,⟨Z3211,(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),Z3211,Z3211⟩⟩,⟨⟨Z960,(R (zp true [25,47] [16] 1 0 (by decide)) u90 90),Z960,Z960⟩,⟨Z1841,(zp true [11,37,41] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk113.2.1.2.1.2.1,(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3538,(zp false [17,18,24] [] 0 0 (by decide)),Z3538,Z3538⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 51 0 (by decide)),(zp false [20,23,24] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1161,(zp true [41,47] [16] 1 0 (by decide)),Z1161,Z1161⟩,⟨Z2055,(R (R (R (zp true [21,28,31] [] 0 0 (by decide)) u86 86) u93 93) u96 96),Z2055,Z2055⟩,⟨Z2827,(zp false [17,24] [40] 1 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨Z310,(zp true [7,41] [32] 0 1 (by decide)),(R (zp false [24,27,63] [] 0 0 (by decide)) u128 128),Z310⟩,⟨Z1383,(R (R (zp true [7,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1383,Z1383⟩,⟨(R u43 Z2225 43),(R (zp true [22,37,62] [] 0 0 (by decide)) u87 87),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk43.2.2.2.1.2.1,(zp false [3,17,27] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u74 Z593 74),(R (zp true [21,37] [16] 1 0 (by decide)) u86 86),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1581,(R (zp true [11,21,35] [] 0 0 (by decide)) u86 86),Z1581,Z1581⟩,⟨bk49.1.1.1.2.1,(zp true [26,47,59] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3281,(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),Z3281,Z3281⟩⟩,⟨⟨Z998,(zp true [26,41] [32] 0 1 (by decide)),Z998,Z998⟩,⟨Z1878,(R (R (zp true [19,21,22] [] 0 0 (by decide)) u86 86) u87 87),Z1878,Z1878⟩,⟨Z2650,(zp true [35,38,47] [] 0 0 (by decide)),Z2650,Z2650⟩,⟨Z3579,(R (zp false [17,20,63] [] 0 0 (by decide)) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 57 3 (by decide)),(R (zp false [20,24,63] [] 0 0 (by decide)) u128 128),bk65.2.1.1.2.1.1⟩,⟨Z1207,(zp true [55,59] [32] 0 1 (by decide)),Z1207,Z1207⟩,⟨Z2073,(R (zp true [21,35,38] [] 0 0 (by decide)) u86 86),Z2073,Z2073⟩,⟨Z2853,(zp false [20,27] [40] 1 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨Z356,(R (zp true [11,22] [16] 1 0 (by decide)) u87 87),(R (zp false [27,57,63] [] 0 0 (by decide)) u128 128),Z356⟩,⟨Z1404,(R (zp true [7,28,37] [] 0 0 (by decide)) u93 93),Z1404,Z1404⟩,⟨bk43.2.1.2.1.1,(R (zp true [25,26,55] [] 0 0 (by decide)) u90 90),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3063,(zp false [3,20,33] [] 0 0 (by decide)),Z3063,Z3063⟩⟩,⟨⟨(R u16 Z795 16),(R (R (zp true [22,25] [16] 1 0 (by decide)) u87 87) u90 90),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [11,25,37] [] 0 0 (by decide)) u90 90),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.1.2.2,(R (zp true [28,35,59] [] 0 0 (by decide)) u93 93),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3359,(R (zp false [5,23,57] [] 0 0 (by decide)) u70 70),Z3359,Z3359⟩⟩,⟨⟨Z1022,(R (zp true [28,47] [32] 0 0 (by decide)) u93 93),Z1022,Z1022⟩,⟨bk109.1.1.2.2.1,(R (zp true [19,25,59] [] 0 0 (by decide)) u90 90),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2673,(zp true [37,41,59] [] 0 0 (by decide)),Z2673,Z2673⟩,⟨Z3619,(R (zp false [17,24,63] [] 0 0 (by decide)) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z167,(zb 62 3 (by decide)),(zp false [20,51,57] [] 0 0 (by decide)),Z167⟩,⟨Z1223,(zp true [7,11,62] [] 0 0 (by decide)),Z1223,Z1223⟩,⟨Z2090,(R (zp true [21,41,59] [] 0 0 (by decide)) u86 86),Z2090,Z2090⟩,⟨Z2879,(zp false [24,27] [40] 1 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(zp true [11,55] [16] 1 0 (by decide)),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1425,(zp true [7,35,55] [] 0 0 (by decide)),Z1425,Z1425⟩,⟨bk107.2.2.1.1.1,(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨(R Z3101 u128 128),(zp false [3,27,39] [] 0 0 (by decide)),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z904,(R (zp true [22,59] [32] 0 1 (by decide)) u87 87),Z904,Z904⟩,⟨Z1778,(R (zp true [11,28,59] [] 0 0 (by decide)) u93 93),Z1778,Z1778⟩,⟨bk113.1.2.2.1.2.1,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3488,(R (zp false [5,39,57] [] 0 0 (by decide)) u70 70),Z3488,Z3488⟩⟩,⟨⟨Z1044,(R (zp true [31,55] [16] 1 0 (by decide)) u96 96),Z1044,Z1044⟩,⟨Z1972,(zp true [19,47,59] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨bk113.2.2.2.1.1,(zp true [38,55,62] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,⟨Z3680,(zp false [17,51,54] [] 0 0 (by decide)),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 47 0 (by decide)),(zp false [18,24,39] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1114,(zp true [37,55] [16] 1 0 (by decide)),Z1114,Z1114⟩,⟨Z2038,(R (R (zp true [21,25,47] [] 0 0 (by decide)) u86 86) u90 90),Z2038,Z2038⟩,⟨Z2796,(R (zp false [3,63] [46] 0 0 (by decide)) u128 128),Z2796,Z2796⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [7,28] [32] 0 1 (by decide)) u93 93),(zp false [23,39,57] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z1316,(R (zp true [7,21,62] [] 0 0 (by decide)) u86 86),Z1316,Z1316⟩,⟨(R Z2179 u10 10),(R (R (zp true [22,28,59] [] 0 0 (by decide)) u87 87) u93 93),(R Z2179 u10 10),(R Z2179 u10 10)⟩,⟨Z2966,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),Z2966,Z2966⟩⟩,⟨⟨(R u107 (R u79 Z545 79) 107),(R (R (zp true [21,22] [32] 0 1 (by decide)) u86 86) u87 87),(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨Z1480,(zp true [7,59,62] [] 0 0 (by decide)),Z1480,Z1480⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3235,(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),Z3235,Z3235⟩⟩,⟨⟨(R Z984 u87 87),(R (zp true [25,55] [32] 0 1 (by decide)) u90 90),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1853,(zp true [11,38,55] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.1.1.2.2.2,(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3543,(zp false [17,18,53] [] 0 0 (by decide)),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u74 bk65.1.2.2.1.2.2 74),(zb 51 5 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),(R u74 bk65.1.2.2.1.2.2 74)⟩,⟨Z1166,(zp true [41,59] [32] 0 1 (by decide)),Z1166,Z1166⟩,⟨Z2059,(R (R (zp true [21,28,55] [] 0 0 (by decide)) u86 86) u93 93),Z2059,Z2059⟩,⟨(R Z2836 u87 87),(zp false [17,53] [40] 1 0 (by decide)),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z325 u15 15),(zp true [7,47] [32] 0 1 (by decide)),(zp false [24,51,57] [] 0 0 (by decide)),(R Z325 u15 15)⟩,⟨Z1388,(R (zp true [7,25,41] [] 0 0 (by decide)) u90 90),Z1388,Z1388⟩,⟨bk107.1.2.2.2.1.1,(R (zp true [22,41,47] [] 0 0 (by decide)) u87 87),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk107.2.2.2.2.1.1,(zp false [3,17,53] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R u74 Z606 74),(R (zp true [21,41] [16] 1 0 (by decide)) u86 86),(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1590,(R (zp true [11,21,47] [] 0 0 (by decide)) u86 86),Z1590,Z1590⟩,⟨bk113.1.1.1.2.1,(R (R (zp true [28,31,35] [] 0 0 (by decide)) u93 93) u96 96),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨(R Z3285 u62 62),(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),(R Z3285 u62 62),(R Z3285 u62 62)⟩⟩,⟨⟨Z1002,(zp true [26,55] [16] 1 0 (by decide)),Z1002,Z1002⟩,⟨Z1884,(R (R (zp true [19,21,31] [] 0 0 (by decide)) u86 86) u96 96),Z1884,Z1884⟩,⟨Z2654,(zp true [35,47,55] [] 0 0 (by decide)),Z2654,Z2654⟩,⟨Z3589,(zp false [17,23,33] [] 0 0 (by decide)),Z3589,Z3589⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 59 2 (by decide)),(zp false [20,27,53] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1211,(R (zp true [7,11,21] [] 0 0 (by decide)) u86 86),Z1211,Z1211⟩,⟨Z2078,(R (zp true [21,35,62] [] 0 0 (by decide)) u86 86),Z2078,Z2078⟩,⟨Z2858,(zp false [20,39] [40] 1 0 (by decide)),Z2858,Z2858⟩⟩,⟨⟨(R u16 Z364 16),(zp true [11,26] [32] 0 1 (by decide)),(R (zp false [33,54,63] [] 0 0 (by decide)) u128 128),(R u16 Z364 16)⟩,⟨Z1413,(R (zp true [7,28,59] [] 0 0 (by decide)) u93 93),Z1413,Z1413⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u90 90) u93 93),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3070,(R (zp false [3,20,63] [] 0 0 (by decide)) u128 128),Z3070,Z3070⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [22,28] [32] 0 1 (by decide)) u87 87) u93 93),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [11,25,55] [] 0 0 (by decide)) u90 90),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2522,(R (zp true [28,37,62] [] 0 0 (by decide)) u93 93),Z2522,Z2522⟩,⟨Z3380,(R (zp false [5,24,53] [] 0 0 (by decide)) u70 70),Z3380,Z3380⟩⟩,⟨⟨Z1028,(R (zp true [28,59] [16] 1 0 (by decide)) u93 93),Z1028,Z1028⟩,⟨bk109.1.2.1.1.1,(R (zp true [19,31,47] [] 0 0 (by decide)) u96 96),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨Z2677,(zp true [37,47,62] [] 0 0 (by decide)),Z2677,Z2677⟩,⟨Z3635,(zp false [17,27,53] [] 0 0 (by decide)),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z176,(zp true [7] [16,32] 1 0 (by decide)),(R (zp false [20,53,63] [] 0 0 (by decide)) u128 128),Z176⟩,⟨(R (R (R Z1251 u86 86) u87 87) u96 96),(zp true [7,19,41] [] 0 0 (by decide)),(R (R (R Z1251 u86 86) u87 87) u96 96),(R (R (R Z1251 u86 86) u87 87) u96 96)⟩,⟨Z2094,(R (zp true [21,47,62] [] 0 0 (by decide)) u86 86),Z2094,Z2094⟩,⟨(R Z2888 u128 128),(R (zp false [24,63] [40] 1 0 (by decide)) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(zp true [11,62] [16] 1 0 (by decide)),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1429,(zp true [7,37,47] [] 0 0 (by decide)),Z1429,Z1429⟩,⟨bk45.2.1.1.1.1,(R (zp true [25,37,59] [] 0 0 (by decide)) u90 90),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3105,(zp false [3,33,39] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z908,(R (R (zp true [25,28] [16] 1 0 (by decide)) u90 90) u93 93),Z908,Z908⟩,⟨Z1782,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Z1782,Z1782⟩,⟨bk113.1.2.2.2.1,(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3495,(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),Z3495,Z3495⟩⟩,⟨⟨Z1064,(R (zp true [31,62] [16] 1 0 (by decide)) u96 96),Z1064,Z1064⟩,⟨(R (R Z1993 u70 70) u110 110),(R (R (R (zp true [21,22,25] [] 0 0 (by decide)) u86 86) u87 87) u90 90),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨bk113.2.1.2.2.2.1,(zp true [41,55,62] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,⟨Z3686,(zp false [17,53,57] [] 0 0 (by decide)),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 41 1 (by decide)),(zp false [18,20,24] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨(R (R Z1093 u86 86) u93 93),(zp true [35,41] [32] 0 1 (by decide)),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2006,(R (R (zp true [21,22,37] [] 0 0 (by decide)) u86 86) u87 87),Z2006,Z2006⟩,⟨(R Z2759 u62 62),(zp true [55,59,62] [] 0 0 (by decide)),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z184,(R (zp true [7,21] [32] 0 1 (by decide)) u86 86),(zp false [23,24,53] [] 0 0 (by decide)),Z184⟩,⟨Z1258,(R (R (zp true [7,21,25] [] 0 0 (by decide)) u86 86) u90 90),Z1258,Z1258⟩,⟨Z2100,(R (R (R (zp true [22,25,31] [] 0 0 (by decide)) u87 87) u90 90) u96 96),Z2100,Z2100⟩,⟨bk49.2.2.2.1.1,(R (zp false [33,63] [40] 1 0 (by decide)) u128 128),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u78 (R u74 Z486 74) 78),(R (zp true [19,25] [16] 1 0 (by decide)) u90 90),(R u78 (R u74 Z486 74) 78),(R u78 (R u74 Z486 74) 78)⟩,⟨Z1435,(zp true [7,38,59] [] 0 0 (by decide)),Z1435,Z1435⟩,⟨bk45.1.2.1.2.2.1,(R (zp true [25,41,62] [] 0 0 (by decide)) u90 90),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R u126 bk109.2.2.2.1.1 126),(zp false [3,39,57] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R (zp true [25,35] [32] 0 1 (by decide)) u90 90),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2574,(R (zp true [31,37,55] [] 0 0 (by decide)) u96 96),Z2574,Z2574⟩,⟨Z3505,(zp false [6,17,24] [] 0 0 (by decide)),Z3505,Z3505⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(m.conC 10 (by decide)),(zp false [18,27,51] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z1154,(zp true [38,41] [32] 0 1 (by decide)),Z1154,Z1154⟩,⟨(R Z2048 u111 111),(R (zp true [21,26,35] [] 0 0 (by decide)) u86 86),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2809,(R (zp false [5,39] [40] 1 0 (by decide)) u70 70),Z2809,Z2809⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [7,35] [32] 0 0 (by decide)),(R (zp false [23,54,63] [] 0 0 (by decide)) u128 128),bk65.2.2.1.1.1⟩,⟨Z1360,(R (zp true [7,22,41] [] 0 0 (by decide)) u87 87),Z1360,Z1360⟩,⟨bk43.1.2.2.2.2.2,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u87 87) u96 96),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨(R u126 Z2983 126),(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R (R (zp true [21,28] [32] 0 1 (by decide)) u86 86) u93 93),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨(R Z1490 u30 30),(zp true [11,19,55] [] 0 0 (by decide)),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2456,(zp true [26,35,47] [] 0 0 (by decide)),Z2456,Z2456⟩,⟨(R (R Z3260 u111 111) u128 128),(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z990,(R (zp true [26,28] [16] 1 0 (by decide)) u93 93),Z990,Z990⟩,⟨Z1863,(zp true [11,41,62] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨Z2639,(R (zp true [31,55,62] [] 0 0 (by decide)) u96 96),Z2639,Z2639⟩,⟨Z3569,(zp false [17,20,27] [] 0 0 (by decide)),Z3569,Z3569⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 3 (by decide)),(zp false [20,24,27] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1173,(zp true [47,55] [32] 0 0 (by decide)),Z1173,Z1173⟩,⟨Z2064,(R (R (zp true [21,31,38] [] 0 0 (by decide)) u86 86) u96 96),Z2064,Z2064⟩,⟨Z2842,(zp false [18,23] [40] 1 0 (by decide)),Z2842,Z2842⟩⟩,⟨⟨(R u79 Z335 79),(zp true [7,59] [32] 0 1 (by decide)),(zp false [27,33,53] [] 0 0 (by decide)),(R u79 Z335 79)⟩,⟨Z1393,(R (zp true [7,26,28] [] 0 0 (by decide)) u93 93),Z1393,Z1393⟩,⟨bk107.1.2.1.2.2.1,(R (zp true [22,47,62] [] 0 0 (by decide)) u87 87),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk107.2.2.1.2.2.2,(zp false [3,18,27] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk45.1.1.2.1.2.1,(R (zp true [21,47] [32] 0 1 (by decide)) u86 86),bk45.1.1.2.1.2.1,bk45.1.1.2.1.2.1⟩,⟨Z1632,(R (R (zp true [11,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z1632,Z1632⟩,⟨bk113.1.1.2.1.2.2,(R (R (zp true [28,31,55] [] 0 0 (by decide)) u93 93) u96 96),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3328,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),Z3328,Z3328⟩⟩,⟨⟨Z1008,(R (R (zp true [28,31] [32] 0 1 (by decide)) u93 93) u96 96),Z1008,Z1008⟩,⟨Z1889,(R (zp true [19,21,55] [] 0 0 (by decide)) u86 86),Z1889,Z1889⟩,⟨Z2664,(zp true [35,59,62] [] 0 0 (by decide)),Z2664,Z2664⟩,⟨Z3606,(R (zp false [17,23,63] [] 0 0 (by decide)) u128 128),Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z160,(m.conC 0 (by decide)),(zp false [20,33,53] [] 0 0 (by decide)),Z160⟩,⟨Z1216,(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),Z1216,Z1216⟩,⟨Z2083,(R (zp true [21,38,41] [] 0 0 (by decide)) u86 86),Z2083,Z2083⟩,⟨Z2867,(R (zp false [20,63] [40] 1 0 (by decide)) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u16 Z371 16),(zp true [11,35] [32] 0 1 (by decide)),(R (zp false [51,53,63] [] 0 0 (by decide)) u128 128),(R u16 Z371 16)⟩,⟨Z1418,(R (zp true [7,31,47] [] 0 0 (by decide)) u96 96),Z1418,Z1418⟩,⟨bk107.2.1.2.2.1.1,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u90 90) u96 96),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3078,(zp false [3,23,54] [] 0 0 (by decide)),Z3078,Z3078⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [22,41] [16] 1 0 (by decide)) u87 87),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1746,(zp true [11,26,55] [] 0 0 (by decide)),Z1746,Z1746⟩,⟨bk49.1.2.2.2.1,(R (zp true [28,41,55] [] 0 0 (by decide)) u93 93),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3432,(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),Z3432,Z3432⟩⟩,⟨⟨Z1033,(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),Z1033,Z1033⟩,⟨Z1959,(zp true [19,35,59] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨bk49.2.1.2.2.2.2,(zp true [38,41,55] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3653,(zp false [17,33,53] [] 0 0 (by decide)),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 42 0 (by decide)),(R (zp false [18,20,63] [] 0 0 (by decide)) u128 128),bk65.1.1.1.2.1⟩,⟨Z1099,(zp true [35,59] [32] 0 1 (by decide)),Z1099,Z1099⟩,⟨Z2021,(R (R (zp true [21,22,55] [] 0 0 (by decide)) u86 86) u87 87),Z2021,Z2021⟩,⟨Z2772,(zp false [3,33] [40] 1 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨Z188,(R (zp true [7,25] [16] 1 0 (by decide)) u90 90),(zp false [23,27,39] [] 0 0 (by decide)),Z188⟩,⟨(R (R Z1301 u90 90) u93 93),(R (zp true [7,21,35] [] 0 0 (by decide)) u86 86),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp true [22,25,55] [] 0 0 (by decide)) u87 87) u90 90),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk113.2.2.2.2.1.2,(zp false [39,57] [40] 1 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u78 (R u74 Z503 74) 78),(R (zp true [19,31] [32] 0 1 (by decide)) u96 96),(R u78 (R u74 Z503 74) 78),(R u78 (R u74 Z503 74) 78)⟩,⟨Z1459,(zp true [7,41,59] [] 0 0 (by decide)),Z1459,Z1459⟩,⟨bk109.1.2.1.2.2.2,(R (zp true [25,55,62] [] 0 0 (by decide)) u90 90),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R u126 (R u94 Z3193 94) 126),(R (zp false [3,53,63] [] 0 0 (by decide)) u128 128),(R u126 (R u94 Z3193 94) 126),(R u126 (R u94 Z3193 94) 126)⟩⟩,⟨⟨Z957,(R (zp true [25,41] [16] 1 0 (by decide)) u90 90),Z957,Z957⟩,⟨Z1833,(zp true [11,35,55] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk49.2.1.1.1.2.1,(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3521,(R (zp false [6,24,63] [] 0 0 (by decide)) u128 128),Z3521,Z3521⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 48 2 (by decide)),(zp false [18,51,54] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1158,(zp true [38,59] [16] 1 0 (by decide)),Z1158,Z1158⟩,⟨Z2052,(R (zp true [21,26,55] [] 0 0 (by decide)) u86 86),Z2052,Z2052⟩,⟨Z2818,(zp false [17,18] [40] 1 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨(R Z269 u14 14),(zp true [7,38] [32] 0 0 (by decide)),(zp false [24,27,51] [] 0 0 (by decide)),(R Z269 u14 14)⟩,⟨Z1375,(R (zp true [7,22,62] [] 0 0 (by decide)) u87 87),Z1375,Z1375⟩,⟨bk43.1.2.1.2.2.2,(R (zp true [22,35,47] [] 0 0 (by decide)) u87 87),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R Z2996 u90 90),(zp false [3,17,20] [] 0 0 (by decide)),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u16 Z570 16),(R (R (zp true [21,31] [32] 0 1 (by decide)) u86 86) u96 96),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1576,(R (zp true [11,21,26] [] 0 0 (by decide)) u86 86),Z1576,Z1576⟩,⟨(R (R (R (R Z2485 u80 80) u110 110) u111 111) u128 128),(zp true [26,38,59] [] 0 0 (by decide)),(R (R (R (R Z2485 u80 80) u110 110) u111 111) u128 128),(R (R (R (R Z2485 u80 80) u110 110) u111 111) u128 128)⟩,⟨Z3272,(R (R (zp false [5,17,63] [] 0 0 (by decide)) u70 70) u128 128),Z3272,Z3272⟩⟩,⟨⟨Z995,(zp true [26,38] [16] 1 0 (by decide)),Z995,Z995⟩,⟨Z1875,(zp true [11,55,59] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2647,(zp true [35,37,47] [] 0 0 (by decide)),Z2647,Z2647⟩,⟨Z3575,(zp false [17,20,53] [] 0 0 (by decide)),Z3575,Z3575⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 55 3 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1204,(zp true [47,62] [16] 1 0 (by decide)),Z1204,Z1204⟩,⟨Z2068,(R (R (zp true [21,31,59] [] 0 0 (by decide)) u86 86) u96 96),Z2068,Z2068⟩,⟨Z2849,(zp false [20,23] [40] 1 0 (by decide)),Z2849,Z2849⟩⟩,⟨⟨Z353,(zp true [11,19] [32] 0 1 (by decide)),(R (zp false [27,51,63] [] 0 0 (by decide)) u128 128),Z353⟩,⟨Z1400,(zp true [7,26,55] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨bk43.2.1.2.1.2.2,(R (R (zp true [25,26,31] [] 0 0 (by decide)) u90 90) u96 96),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3047,(R (zp false [3,18,63] [] 0 0 (by decide)) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (zp true [21,59] [32] 0 1 (by decide)) u86 86),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u16 Z1644 16),(R (R (zp true [11,25,28] [] 0 0 (by decide)) u90 90) u93 93),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk113.1.2.1.1.1,(R (zp true [28,35,38] [] 0 0 (by decide)) u93 93),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3351,(R (zp false [5,23,30] [] 0 0 (by decide)) u70 70),Z3351,Z3351⟩⟩,⟨⟨Z1019,(R (zp true [28,41] [16] 1 0 (by decide)) u93 93),Z1019,Z1019⟩,⟨bk45.1.1.2.2.2.1,(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨Z2670,(zp true [37,38,62] [] 0 0 (by decide)),Z2670,Z2670⟩,⟨Z3616,(zp false [17,24,51] [] 0 0 (by decide)),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z164,(m.conC 6 (by decide)),(zp false [20,39,57] [] 0 0 (by decide)),Z164⟩,⟨Z1220,(zp true [7,11,47] [] 0 0 (by decide)),Z1220,Z1220⟩,⟨Z2087,(R (zp true [21,38,62] [] 0 0 (by decide)) u86 86),Z2087,Z2087⟩,⟨Z2873,(zp false [23,51] [40] 1 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨Z389,(zp true [11,41] [32] 0 1 (by decide)),Z389,Z389⟩,⟨Z1422,(zp true [7,35,37] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk107.2.1.2.2.1.2,(R (R (zp true [25,31,62] [] 0 0 (by decide)) u90 90) u96 96),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3098,(zp false [3,24,51] [] 0 0 (by decide)),Z3098,Z3098⟩⟩,⟨⟨Z894,(R (zp true [22,55] [16] 1 0 (by decide)) u87 87),Z894,Z894⟩,⟨Z1769,(R (zp true [11,28,38] [] 0 0 (by decide)) u93 93),Z1769,Z1769⟩,⟨bk49.1.2.2.2.2.1,(R (zp true [28,47,62] [] 0 0 (by decide)) u93 93),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3437,(R (R (zp false [5,33,63] [] 0 0 (by decide)) u70 70) u128 128),Z3437,Z3437⟩⟩,⟨⟨Z1038,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),Z1038,Z1038⟩,⟨Z1965,(zp true [19,38,59] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨bk113.2.2.1.1.2.2,(zp true [38,47,59] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,⟨Z3672,(zp false [17,39,57] [] 0 0 (by decide)),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 42 5 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z1107,(zp true [37,41] [32] 0 1 (by decide)),Z1107,Z1107⟩,⟨Z2028,(R (R (R (zp true [21,25,31] [] 0 0 (by decide)) u86 86) u90 90) u96 96),Z2028,Z2028⟩,⟨Z2787,(zp false [3,51] [40] 1 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z192,(zp true [7,26] [32] 0 0 (by decide)),(zp false [23,27,57] [] 0 0 (by decide)),Z192⟩,⟨(R Z1306 u93 93),(R (zp true [7,21,47] [] 0 0 (by decide)) u86 86),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2176,(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),Z2176,Z2176⟩,⟨Z2950,(R (zp false [53,63] [40] 1 0 (by decide)) u128 128),Z2950,Z2950⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zp true [19,59] [32] 0 1 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R Z1463 u90 90),(zp true [7,47,62] [] 0 0 (by decide)),(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨bk45.2.2.1.1.2.1,(R (zp true [26,28,59] [] 0 0 (by decide)) u93 93),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3220,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),Z3220,Z3220⟩⟩,⟨⟨Z962,(R (zp true [25,47] [32] 0 0 (by decide)) u90 90),Z962,Z962⟩,⟨Z1847,(zp true [11,37,55] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨bk113.2.1.2.1.1,(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3539,(zp false [17,18,27] [] 0 0 (by decide)),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u74 bk65.1.2.1.2.2.1 74),(zb 51 1 (by decide)),(zp false [20,23,27] [] 0 0 (by decide)),(R u74 bk65.1.2.1.2.2.1 74)⟩,⟨Z1162,(zp true [41,47] [32] 0 1 (by decide)),Z1162,Z1162⟩,⟨Z2056,(R (R (zp true [21,28,37] [] 0 0 (by decide)) u86 86) u93 93),Z2056,Z2056⟩,⟨Z2830,(zp false [17,27] [40] 1 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R Z321 u15 15),(zp true [7,47] [16] 0 0 (by decide)),(R (zp false [24,33,63] [] 0 0 (by decide)) u128 128),(R Z321 u15 15)⟩,⟨Z1385,(R (zp true [7,25,35] [] 0 0 (by decide)) u90 90),Z1385,Z1385⟩,⟨bk107.1.2.2.2.2.1,(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk43.2.2.1.2.2.2,(zp false [3,17,33] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨(R u74 Z594 74),(R (zp true [21,37] [32] 0 1 (by decide)) u86 86),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1583,(R (zp true [11,21,37] [] 0 0 (by decide)) u86 86),Z1583,Z1583⟩,⟨bk49.1.1.2.1.2.1,(zp true [26,55,59] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3282,(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),Z3282,Z3282⟩⟩,⟨⟨Z999,(zp true [26,47] [16] 1 0 (by decide)),Z999,Z999⟩,⟨Z1879,(R (R (zp true [19,21,25] [] 0 0 (by decide)) u86 86) u90 90),Z1879,Z1879⟩,⟨Z2651,(zp true [35,38,55] [] 0 0 (by decide)),Z2651,Z2651⟩,⟨Z3581,(zp false [17,23,24] [] 0 0 (by decide)),Z3581,Z3581⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(m.conC 2 (by decide)),(zp false [20,27,33] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1208,(zp true [55,62] [32] 0 1 (by decide)),Z1208,Z1208⟩,⟨Z2074,(R (zp true [21,35,47] [] 0 0 (by decide)) u86 86),Z2074,Z2074⟩,⟨Z2854,(zp false [20,27] [46] 0 0 (by decide)),Z2854,Z2854⟩⟩,⟨⟨Z359,(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),(R (zp false [33,39,63] [] 0 0 (by decide)) u128 128),Z359⟩,⟨Z1410,(R (zp true [7,28,41] [] 0 0 (by decide)) u93 93),Z1410,Z1410⟩,⟨bk43.2.1.2.2.2.1,(R (zp true [25,26,59] [] 0 0 (by decide)) u90 90),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3065,(zp false [3,20,39] [] 0 0 (by decide)),Z3065,Z3065⟩⟩,⟨⟨(R u16 Z796 16),(R (R (zp true [22,25] [32] 0 1 (by decide)) u87 87) u90 90),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [11,25,38] [] 0 0 (by decide)) u90 90),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.2.1.1.2.1,(R (zp true [28,37,38] [] 0 0 (by decide)) u93 93),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3373,(R (R (zp false [5,23,63] [] 0 0 (by decide)) u70 70) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z1025,(R (zp true [28,47] [32] 0 1 (by decide)) u93 93),Z1025,Z1025⟩,⟨bk109.1.1.2.1.2,(R (zp true [19,26,31] [] 0 0 (by decide)) u96 96),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2674,(zp true [37,41,62] [] 0 0 (by decide)),Z2674,Z2674⟩,⟨Z3620,(zp false [17,27,33] [] 0 0 (by decide)),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z172,(zb 62 4 (by decide)),(R (zp false [20,51,63] [] 0 0 (by decide)) u128 128),Z172⟩,⟨Z1246,(R (zp true [7,19,21] [] 0 0 (by decide)) u86 86),Z1246,Z1246⟩,⟨Z2091,(R (zp true [21,41,62] [] 0 0 (by decide)) u86 86),Z2091,Z2091⟩,⟨Z2882,(zp false [24,39] [40] 1 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨(R Z402 u70 70),(zp true [11,55] [32] 0 1 (by decide)),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1426,(zp true [7,35,59] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨Z2294,(R (zp true [25,35,59] [] 0 0 (by decide)) u90 90),Z2294,Z2294⟩,⟨Z3102,(zp false [3,27,53] [] 0 0 (by decide)),Z3102,Z3102⟩⟩,⟨⟨Z905,(R (zp true [22,62] [16] 1 0 (by decide)) u87 87),Z905,Z905⟩,⟨Z1779,(R (zp true [11,28,62] [] 0 0 (by decide)) u93 93),Z1779,Z1779⟩,⟨bk113.1.2.1.2.2.2,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3489,(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),Z3489,Z3489⟩⟩,⟨⟨Z1045,(R (zp true [31,55] [32] 0 1 (by decide)) u96 96),Z1045,Z1045⟩,⟨Z1975,(zp true [19,47,62] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨bk113.2.2.1.2.2.2,(zp true [38,59,62] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,⟨Z3682,(zp false [17,51,57] [] 0 0 (by decide)),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 47 1 (by decide)),(zp false [18,24,51] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z1149,(zp true [37,55] [32] 0 1 (by decide)),Z1149,Z1149⟩,⟨Z2041,(R (R (zp true [21,25,55] [] 0 0 (by decide)) u86 86) u90 90),Z2041,Z2041⟩,⟨Z2797,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),Z2797,Z2797⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [7,31] [16] 0 0 (by decide)) u96 96),(R (zp false [23,39,63] [] 0 0 (by decide)) u128 128),bk1.2.2.1.2.2.2⟩,⟨Z1322,(R (R (zp true [7,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z1322,Z1322⟩,⟨(R u74 Z2196 74),(R (R (zp true [22,31,35] [] 0 0 (by decide)) u87 87) u96 96),(R u74 Z2196 74),(R u74 Z2196 74)⟩,⟨(R Z2968 u62 62),(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [21,25] [16] 1 0 (by decide)) u86 86) u90 90),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1481,(R (zp true [11,19,21] [] 0 0 (by decide)) u86 86),Z1481,Z1481⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3236,(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),Z3236,Z3236⟩⟩,⟨⟨(R Z985 u87 87),(R (zp true [25,59] [16] 1 0 (by decide)) u90 90),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1856,(zp true [11,38,59] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.1.1.1.2.1,(R (zp true [31,47,55] [] 0 0 (by decide)) u96 96),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3546,(zp false [17,18,54] [] 0 0 (by decide)),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u74 bk65.1.2.2.2.1.1 74),(zb 52 5 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),(R u74 bk65.1.2.2.2.1.1 74)⟩,⟨Z1167,(zp true [41,62] [16] 1 0 (by decide)),Z1167,Z1167⟩,⟨Z2060,(R (R (zp true [21,28,59] [] 0 0 (by decide)) u86 86) u93 93),Z2060,Z2060⟩,⟨(R Z2837 u87 87),(zp false [17,54] [40] 1 0 (by decide)),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u79 Z328 79),(zp true [7,55] [32] 0 0 (by decide)),(R (zp false [24,51,63] [] 0 0 (by decide)) u128 128),(R u79 Z328 79)⟩,⟨Z1389,(R (zp true [7,25,47] [] 0 0 (by decide)) u90 90),Z1389,Z1389⟩,⟨bk107.1.2.2.1.2.1,(R (zp true [22,41,55] [] 0 0 (by decide)) u87 87),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk107.2.2.2.2.1.2,(zp false [3,17,54] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R u74 Z607 74),(R (zp true [21,41] [32] 0 1 (by decide)) u86 86),(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R Z1597 u15 15),(R (zp true [11,21,55] [] 0 0 (by decide)) u86 86),(R Z1597 u15 15),(R Z1597 u15 15)⟩,⟨bk113.1.1.1.2.2.1,(R (R (zp true [28,31,37] [] 0 0 (by decide)) u93 93) u96 96),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3317,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),Z3317,Z3317⟩⟩,⟨⟨Z1003,(zp true [26,55] [32] 0 1 (by decide)),Z1003,Z1003⟩,⟨Z1885,(R (zp true [19,21,35] [] 0 0 (by decide)) u86 86),Z1885,Z1885⟩,⟨Z2659,(zp true [35,47,59] [] 0 0 (by decide)),Z2659,Z2659⟩,⟨Z3591,(zp false [17,23,39] [] 0 0 (by decide)),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,(m.conC 8 (by decide)),(zp false [20,27,54] [] 0 0 (by decide)),Z141⟩,⟨Z1212,(R (zp true [7,11,22] [] 0 0 (by decide)) u87 87),Z1212,Z1212⟩,⟨Z2079,(R (zp true [21,37,47] [] 0 0 (by decide)) u86 86),Z2079,Z2079⟩,⟨Z2861,(zp false [20,51] [40] 1 0 (by decide)),Z2861,Z2861⟩⟩,⟨⟨Z366,(R (zp true [11,28] [16] 1 0 (by decide)) u93 93),(R (zp false [33,57,63] [] 0 0 (by decide)) u128 128),Z366⟩,⟨Z1414,(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),Z1414,Z1414⟩,⟨bk43.2.1.1.2.2.1,(R (R (zp true [25,28,55] [] 0 0 (by decide)) u90 90) u93 93),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3074,(zp false [3,23,27] [] 0 0 (by decide)),Z3074,Z3074⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [22,31] [16] 1 0 (by decide)) u87 87) u96 96),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [11,25,59] [] 0 0 (by decide)) u90 90),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.1.2.2.2,(R (zp true [28,38,47] [] 0 0 (by decide)) u93 93),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3385,(R (zp false [5,24,57] [] 0 0 (by decide)) u70 70),Z3385,Z3385⟩⟩,⟨⟨Z1029,(R (zp true [28,59] [32] 0 1 (by decide)) u93 93),Z1029,Z1029⟩,⟨Z1939,(R (zp true [19,31,55] [] 0 0 (by decide)) u96 96),Z1939,Z1939⟩,⟨Z2678,(zp true [37,55,59] [] 0 0 (by decide)),Z2678,Z2678⟩,⟨Z3639,(zp false [17,27,54] [] 0 0 (by decide)),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z177,(zp true [7,11] [16] 1 0 (by decide)),(R (zp false [20,54,63] [] 0 0 (by decide)) u128 128),Z177⟩,⟨(R (R Z1252 u87 87) u96 96),(zp true [7,19,47] [] 0 0 (by decide)),(R (R Z1252 u87 87) u96 96),(R (R Z1252 u87 87) u96 96)⟩,⟨Z2095,(R (zp true [21,55,59] [] 0 0 (by decide)) u86 86),Z2095,Z2095⟩,⟨Z2889,(zp false [27,57] [40] 1 0 (by decide)),Z2889,Z2889⟩⟩,⟨⟨(R Z429 u10 10),(zp true [11,62] [32] 0 1 (by decide)),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1430,(zp true [7,37,55] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk45.1.2.2.1.2.2,(R (zp true [25,38,47] [] 0 0 (by decide)) u90 90),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨bk45.2.2.2.2.1.2,(zp false [3,33,51] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R (R (zp true [25,28] [32] 0 1 (by decide)) u90 90) u93 93),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1784,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),Z1784,Z1784⟩,⟨bk113.1.2.2.1.2.2,(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3496,(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),Z3496,Z3496⟩⟩,⟨⟨Z1065,(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),Z1065,Z1065⟩,⟨(R (R Z1994 u70 70) u110 110),(R (R (zp true [21,22,26] [] 0 0 (by decide)) u86 86) u87 87),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2731,(zp true [41,59,62] [] 0 0 (by decide)),Z2731,Z2731⟩,⟨Z3688,(R (zp false [17,53,63] [] 0 0 (by decide)) u128 128),Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 41 3 (by decide)),(zp false [18,20,27] [] 0 0 (by decide)),bk1.1.1.2.2.1.2⟩,⟨(R (R Z1094 u87 87) u93 93),(zp true [35,47] [32] 0 1 (by decide)),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2017,(R (R (zp true [21,22,38] [] 0 0 (by decide)) u86 86) u87 87),Z2017,Z2017⟩,⟨(R u126 Z2762 126),(R (zp false [3,5] [40] 1 0 (by decide)) u70 70),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z185,(R (zp true [7,22] [16] 1 0 (by decide)) u87 87),(zp false [23,24,57] [] 0 0 (by decide)),Z185⟩,⟨Z1260,(R (zp true [7,21,26] [] 0 0 (by decide)) u86 86),Z1260,Z1260⟩,⟨Z2101,(R (R (zp true [22,25,38] [] 0 0 (by decide)) u87 87) u90 90),Z2101,Z2101⟩,⟨bk113.2.2.2.1.2.2,(zp false [39,51] [40] 1 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u78 (R u74 Z492 74) 78),(zp true [19,26] [16] 1 0 (by decide)),(R u78 (R u74 Z492 74) 78),(R u78 (R u74 Z492 74) 78)⟩,⟨Z1447,(zp true [7,38,62] [] 0 0 (by decide)),Z1447,Z1447⟩,⟨bk45.1.2.1.2.1,(R (zp true [25,47,55] [] 0 0 (by decide)) u90 90),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [3,39,63] [] 0 0 (by decide)) u128 128),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z936,(R (zp true [25,37] [16] 1 0 (by decide)) u90 90),Z936,Z936⟩,⟨bk107.1.1.2.2.1.2,(zp true [11,35,37] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.2.1.2.1.2.1,(R (zp true [31,37,59] [] 0 0 (by decide)) u96 96),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3506,(zp false [6,17,27] [] 0 0 (by decide)),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 47 5 (by decide)),(zp false [18,27,53] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z1155,(zp true [38,47] [16] 1 0 (by decide)),Z1155,Z1155⟩,⟨Z2049,(R (zp true [21,26,37] [] 0 0 (by decide)) u86 86),Z2049,Z2049⟩,⟨Z2810,(R (zp false [5,51] [40] 1 0 (by decide)) u70 70),Z2810,Z2810⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),(zp true [7,35] [32] 0 1 (by decide)),(R (zp false [23,57,63] [] 0 0 (by decide)) u128 128),(R (R Z244 u70 70) u77 77)⟩,⟨Z1362,(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),Z1362,Z1362⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp true [22,31,55] [] 0 0 (by decide)) u87 87) u96 96),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u126 Z2984 126),(R (R (zp false [3,5,63] [] 0 0 (by decide)) u70 70) u128 128),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),(R (R (zp true [21,31] [16] 0 0 (by decide)) u86 86) u96 96),(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨Z1572,(zp true [11,19,59] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨(R (R (R Z2482 u110 110) u111 111) u128 128),(zp true [26,35,59] [] 0 0 (by decide)),(R (R (R Z2482 u110 110) u111 111) u128 128),(R (R (R Z2482 u110 110) u111 111) u128 128)⟩,⟨Z3269,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),Z3269,Z3269⟩⟩,⟨⟨Z991,(R (zp true [26,28] [32] 0 1 (by decide)) u93 93),Z991,Z991⟩,⟨Z1866,(zp true [11,47,55] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨Z2640,(R (zp true [31,59,62] [] 0 0 (by decide)) u96 96),Z2640,Z2640⟩,⟨Z3570,(zp false [17,20,30] [] 0 0 (by decide)),Z3570,Z3570⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 54 4 (by decide)),(zp false [20,24,30] [] 0 0 (by decide)),bk1.2.1.2.1.2.1⟩,⟨Z1201,(zp true [47,55] [32] 0 1 (by decide)),Z1201,Z1201⟩,⟨Z2065,(R (R (zp true [21,31,41] [] 0 0 (by decide)) u86 86) u96 96),Z2065,Z2065⟩,⟨Z2844,(zp false [18,27] [40] 1 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨(R u79 Z341 79),(zp true [7,62] [16] 1 0 (by decide)),(zp false [27,39,51] [] 0 0 (by decide)),(R u79 Z341 79)⟩,⟨Z1397,(R (zp true [7,26,31] [] 0 0 (by decide)) u96 96),Z1397,Z1397⟩,⟨bk107.2.1.1.2.1.2,(R (zp true [22,55,59] [] 0 0 (by decide)) u87 87),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk107.2.2.2.2.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u79 Z767 79),(R (zp true [21,55] [16] 1 0 (by decide)) u86 86),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u16 Z1633 16),(R (zp true [11,22,55] [] 0 0 (by decide)) u87 87),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.1.2.2.1,(R (R (zp true [28,31,59] [] 0 0 (by decide)) u93 93) u96 96),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3335,(R (R (zp false [5,20,63] [] 0 0 (by decide)) u70 70) u128 128),Z3335,Z3335⟩⟩,⟨⟨Z1009,(R (zp true [28,35] [32] 0 1 (by decide)) u93 93),Z1009,Z1009⟩,⟨Z1890,(R (zp true [19,21,59] [] 0 0 (by decide)) u86 86),Z1890,Z1890⟩,⟨Z2665,(zp true [37,38,41] [] 0 0 (by decide)),Z2665,Z2665⟩,⟨Z3613,(zp false [17,24,27] [] 0 0 (by decide)),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z161,(m.conC 1 (by decide)),(R (zp false [20,33,63] [] 0 0 (by decide)) u128 128),Z161⟩,⟨Z1217,(zp true [7,11,35] [] 0 0 (by decide)),Z1217,Z1217⟩,⟨Z2084,(R (zp true [21,38,47] [] 0 0 (by decide)) u86 86),Z2084,Z2084⟩,⟨Z2869,(zp false [23,24] [40] 1 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R u16 Z373 16),(zp true [11,37] [32] 0 1 (by decide)),(R (zp false [51,54,63] [] 0 0 (by decide)) u128 128),(R u16 Z373 16)⟩,⟨Z1419,(R (zp true [7,31,55] [] 0 0 (by decide)) u96 96),Z1419,Z1419⟩,⟨bk107.2.1.2.1.1,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u90 90) u96 96),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3087,(R (zp false [3,23,63] [] 0 0 (by decide)) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [22,41] [32] 0 1 (by decide)) u87 87),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1754,(zp true [11,26,59] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk49.1.2.2.1.2.2,(R (zp true [28,41,59] [] 0 0 (by decide)) u93 93),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3433,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),Z3433,Z3433⟩⟩,⟨⟨Z1034,(R (zp true [31,38] [16] 1 0 (by decide)) u96 96),Z1034,Z1034⟩,⟨Z1960,(zp true [19,37,47] [] 0 0 (by decide)),Z1960,Z1960⟩,⟨bk49.2.2.1.2.1,(zp true [38,41,59] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3654,(R (zp false [17,33,63] [] 0 0 (by decide)) u128 128),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 42 2 (by decide)),(zp false [18,23,24] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1101,(zp true [35,62] [32] 0 1 (by decide)),Z1101,Z1101⟩,⟨Z2022,(R (R (zp true [21,22,59] [] 0 0 (by decide)) u86 86) u87 87),Z2022,Z2022⟩,⟨(R u126 Z2774 126),(zp false [3,39] [40] 0 0 (by decide)),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z189,(R (zp true [7,25] [32] 0 0 (by decide)) u90 90),(zp false [23,27,51] [] 0 0 (by decide)),Z189⟩,⟨(R (R Z1302 u90 90) u93 93),(R (zp true [7,21,37] [] 0 0 (by decide)) u86 86),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp true [22,25,59] [] 0 0 (by decide)) u87 87) u90 90),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [39,63] [40] 1 0 (by decide)) u128 128),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R (R u74 Z509 74) u90 90),(zp true [19,47] [16] 1 0 (by decide)),(R (R u74 Z509 74) u90 90),(R (R u74 Z509 74) u90 90)⟩,⟨(R (R Z1460 u90 90) u96 96),(zp true [7,41,62] [] 0 0 (by decide)),(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨bk109.1.2.2.1.1,(R (zp true [25,59,62] [] 0 0 (by decide)) u90 90),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R u126 (R u94 Z3202 94) 126),(R (zp false [3,54,63] [] 0 0 (by decide)) u128 128),(R u126 (R u94 Z3202 94) 126),(R u126 (R u94 Z3202 94) 126)⟩⟩,⟨⟨Z958,(R (zp true [25,41] [32] 0 1 (by decide)) u90 90),Z958,Z958⟩,⟨Z1837,(zp true [11,35,59] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk113.2.1.2.1.2.2,(R (zp true [31,38,55] [] 0 0 (by decide)) u96 96),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3525,(zp false [17,18,20] [] 0 0 (by decide)),Z3525,Z3525⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 48 4 (by decide)),(R (zp false [18,53,63] [] 0 0 (by decide)) u128 128),bk1.1.2.1.2.2.2⟩,⟨Z1159,(zp true [38,59] [32] 0 1 (by decide)),Z1159,Z1159⟩,⟨Z2053,(R (zp true [21,26,59] [] 0 0 (by decide)) u86 86),Z2053,Z2053⟩,⟨Z2819,(zp false [17,20] [40] 1 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨(R Z273 u14 14),(zp true [7,38] [32] 0 1 (by decide)),(zp false [24,27,53] [] 0 0 (by decide)),(R Z273 u14 14)⟩,⟨Z1381,(R (zp true [7,25,26] [] 0 0 (by decide)) u90 90),Z1381,Z1381⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [22,37,47] [] 0 0 (by decide)) u87 87),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z2999,(zp false [3,17,23] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z582 16),(R (zp true [21,35] [16] 1 0 (by decide)) u86 86),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1577,(R (R (zp true [11,21,28] [] 0 0 (by decide)) u86 86) u93 93),Z1577,Z1577⟩,⟨(R (R (R Z2486 u80 80) u111 111) u128 128),(zp true [26,41,47] [] 0 0 (by decide)),(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128)⟩,⟨Z3273,(R (zp false [5,18,27] [] 0 0 (by decide)) u70 70),Z3273,Z3273⟩⟩,⟨⟨Z996,(zp true [26,38] [32] 0 1 (by decide)),Z996,Z996⟩,⟨Z1876,(zp true [11,55,62] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2648,(zp true [35,37,55] [] 0 0 (by decide)),Z2648,Z2648⟩,⟨Z3577,(zp false [17,20,54] [] 0 0 (by decide)),Z3577,Z3577⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(m.conC 9 (by decide)),(zp false [20,24,54] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1205,(zp true [47,62] [32] 0 1 (by decide)),Z1205,Z1205⟩,⟨Z2069,(R (R (zp true [21,31,62] [] 0 0 (by decide)) u86 86) u96 96),Z2069,Z2069⟩,⟨Z2851,(zp false [20,24] [40] 1 0 (by decide)),Z2851,Z2851⟩⟩,⟨⟨Z354,(R (zp true [11,21] [16] 1 0 (by decide)) u86 86),(zp false [27,53,57] [] 0 0 (by decide)),Z354⟩,⟨Z1401,(zp true [7,26,59] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨bk43.2.1.2.1.2.1,(R (zp true [25,26,37] [] 0 0 (by decide)) u90 90),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3052,(zp false [3,20,23] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R (zp true [21,62] [16] 1 0 (by decide)) u86 86),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u16 Z1645 16),(R (R (zp true [11,25,31] [] 0 0 (by decide)) u90 90) u96 96),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk113.1.1.2.2.2.2,(R (zp true [28,35,47] [] 0 0 (by decide)) u93 93),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3352,(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),Z3352,Z3352⟩⟩,⟨⟨Z1020,(R (zp true [28,41] [32] 0 1 (by decide)) u93 93),Z1020,Z1020⟩,⟨bk45.1.2.1.1.2.1,(R (R (zp true [19,25,31] [] 0 0 (by decide)) u90 90) u96 96),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨Z2671,(zp true [37,41,47] [] 0 0 (by decide)),Z2671,Z2671⟩,⟨Z3617,(zp false [17,24,53] [] 0 0 (by decide)),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z165,(zb 62 1 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),Z165⟩,⟨Z1221,(zp true [7,11,55] [] 0 0 (by decide)),Z1221,Z1221⟩,⟨Z2088,(R (zp true [21,41,47] [] 0 0 (by decide)) u86 86),Z2088,Z2088⟩,⟨Z2876,(R (zp false [23,63] [40] 1 0 (by decide)) u128 128),Z2876,Z2876⟩⟩,⟨⟨Z398,(zp true [11,47] [16] 1 0 (by decide)),Z398,Z398⟩,⟨Z1423,(zp true [7,35,41] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk107.2.1.1.2.2.2,(R (zp true [25,35,38] [] 0 0 (by decide)) u90 90),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R Z3099 u128 128),(zp false [3,24,57] [] 0 0 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z900,(R (zp true [22,55] [32] 0 1 (by decide)) u87 87),Z900,Z900⟩,⟨Z1771,(R (zp true [11,28,41] [] 0 0 (by decide)) u93 93),Z1771,Z1771⟩,⟨bk49.1.2.1.1.2.2,(R (zp true [28,55,59] [] 0 0 (by decide)) u93 93),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3439,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),Z3439,Z3439⟩⟩,⟨⟨Z1039,(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),Z1039,Z1039⟩,⟨Z1966,(zp true [19,41,59] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨bk113.2.2.1.1.2.1,(zp true [38,47,62] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,⟨Z3674,(R (zp false [17,39,63] [] 0 0 (by decide)) u128 128),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 44 1 (by decide)),(R (zp false [18,23,63] [] 0 0 (by decide)) u128 128),bk65.1.1.2.1.2.2⟩,⟨Z1108,(zp true [37,47] [16] 1 0 (by decide)),Z1108,Z1108⟩,⟨Z2032,(R (R (zp true [21,25,37] [] 0 0 (by decide)) u86 86) u90 90),Z2032,Z2032⟩,⟨Z2791,(zp false [3,53] [40] 1 0 (by decide)),Z2791,Z2791⟩⟩,⟨⟨Z193,(R (zp true [7,28] [16] 1 0 (by decide)) u93 93),(R (zp false [23,27,63] [] 0 0 (by decide)) u128 128),Z193⟩,⟨Z1309,(R (zp true [7,21,55] [] 0 0 (by decide)) u86 86),Z1309,Z1309⟩,⟨(R Z2177 u10 10),(R (zp true [22,26,55] [] 0 0 (by decide)) u87 87),(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨Z2956,(R (zp false [54,63] [40] 1 0 (by decide)) u128 128),Z2956,Z2956⟩⟩,⟨⟨(R Z533 u15 15),(zp true [19,62] [16] 1 0 (by decide)),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R Z1464 u96 96),(zp true [7,55,59] [] 0 0 (by decide)),(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨bk45.2.2.1.1.1,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3232,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),Z3232,Z3232⟩⟩,⟨⟨Z971,(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),Z971,Z971⟩,⟨Z1849,(zp true [11,37,59] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk113.2.1.1.2.1,(R (zp true [31,41,55] [] 0 0 (by decide)) u96 96),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3540,(zp false [17,18,39] [] 0 0 (by decide)),Z3540,Z3540⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 51 3 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1164,(zp true [41,55] [16] 1 0 (by decide)),Z1164,Z1164⟩,⟨Z2057,(R (R (zp true [21,28,38] [] 0 0 (by decide)) u86 86) u93 93),Z2057,Z2057⟩,⟨Z2834,(zp false [17,33] [40] 1 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨Z323,(zp true [7,47] [16] 1 0 (by decide)),(zp false [24,39,51] [] 0 0 (by decide)),Z323⟩,⟨Z1386,(R (zp true [7,25,37] [] 0 0 (by decide)) u90 90),Z1386,Z1386⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [22,38,47] [] 0 0 (by decide)) u87 87),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk43.2.2.2.2.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z599,(R (zp true [21,38] [16] 1 0 (by decide)) u86 86),Z599,Z599⟩,⟨Z1585,(R (zp true [11,21,38] [] 0 0 (by decide)) u86 86),Z1585,Z1585⟩,⟨bk49.1.1.2.2.2.2,(zp true [26,55,62] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3283,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),Z3283,Z3283⟩⟩,⟨⟨Z1000,(zp true [26,47] [32] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1880,(R (zp true [19,21,26] [] 0 0 (by decide)) u86 86),Z1880,Z1880⟩,⟨Z2652,(zp true [35,41,47] [] 0 0 (by decide)),Z2652,Z2652⟩,⟨Z3582,(zp false [17,23,27] [] 0 0 (by decide)),Z3582,Z3582⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 59 0 (by decide)),(zp false [20,27,39] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1209,(zp true [59,62] [16] 1 0 (by decide)),Z1209,Z1209⟩,⟨Z2076,(R (zp true [21,35,55] [] 0 0 (by decide)) u86 86),Z2076,Z2076⟩,⟨Z2855,(zp false [20,30] [40] 1 0 (by decide)),Z2855,Z2855⟩⟩,⟨⟨Z360,(R (zp true [11,25] [16] 1 0 (by decide)) u90 90),(R (zp false [33,51,63] [] 0 0 (by decide)) u128 128),Z360⟩,⟨Z1411,(R (zp true [7,28,47] [] 0 0 (by decide)) u93 93),Z1411,Z1411⟩,⟨bk43.2.1.2.2.2.2,(R (R (R (zp true [25,28,31] [] 0 0 (by decide)) u90 90) u93 93) u96 96),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3067,(zp false [3,20,53] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨(R u16 Z797 16),(R (zp true [22,26] [16] 1 0 (by decide)) u87 87),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.1.1.1.1.1,(R (zp true [28,37,47] [] 0 0 (by decide)) u93 93),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3375,(R (zp false [5,24,27] [] 0 0 (by decide)) u70 70),Z3375,Z3375⟩⟩,⟨⟨Z1026,(R (zp true [28,55] [16] 1 0 (by decide)) u93 93),Z1026,Z1026⟩,⟨bk109.1.1.2.2.2.2,(zp true [19,26,59] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2675,(zp true [37,47,55] [] 0 0 (by decide)),Z2675,Z2675⟩,⟨Z3632,(zp false [17,27,39] [] 0 0 (by decide)),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z173,(zb 62 5 (by decide)),(zp false [20,53,54] [] 0 0 (by decide)),Z173⟩,⟨(R (R (R Z1248 u86 86) u87 87) u96 96),(R (zp true [7,19,25] [] 0 0 (by decide)) u90 90),(R (R (R Z1248 u86 86) u87 87) u96 96),(R (R (R Z1248 u86 86) u87 87) u96 96)⟩,⟨Z2092,(R (zp true [21,47,55] [] 0 0 (by decide)) u86 86),Z2092,Z2092⟩,⟨Z2885,(zp false [24,51] [40] 1 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(zp true [11,59] [16] 1 0 (by decide)),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1427,(zp true [7,35,62] [] 0 0 (by decide)),Z1427,Z1427⟩,⟨bk45.1.2.2.2.2.2,(R (zp true [25,37,41] [] 0 0 (by decide)) u90 90),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨(R Z3103 u128 128),(R (zp false [3,27,63] [] 0 0 (by decide)) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z906,(R (zp true [22,62] [32] 0 1 (by decide)) u87 87),Z906,Z906⟩,⟨Z1780,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),Z1780,Z1780⟩,⟨bk113.1.2.1.2.2.1,(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3491,(R (zp false [5,51,57] [] 0 0 (by decide)) u70 70),Z3491,Z3491⟩⟩,⟨⟨Z1046,(R (zp true [31,59] [16] 1 0 (by decide)) u96 96),Z1046,Z1046⟩,⟨(R Z1990 u110 110),(zp true [19,55,59] [] 0 0 (by decide)),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨bk113.2.2.1.2.2.1,(zp true [41,47,55] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,⟨Z3683,(R (zp false [17,51,63] [] 0 0 (by decide)) u128 128),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 47 2 (by decide)),(zp false [18,24,53] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z1150,(zp true [37,59] [32] 0 1 (by decide)),Z1150,Z1150⟩,⟨(R Z2043 u111 111),(R (R (zp true [21,25,59] [] 0 0 (by decide)) u86 86) u90 90),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2803,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),Z2803,Z2803⟩⟩,⟨⟨bk1.2.2.1.1.1,(R (zp true [7,31] [16] 1 0 (by decide)) u96 96),(R (zp false [23,51,63] [] 0 0 (by decide)) u128 128),bk1.2.2.1.1.1⟩,⟨(R (R Z1328 u10 10) u30 30),(R (zp true [7,22,26] [] 0 0 (by decide)) u87 87),(R (R Z1328 u10 10) u30 30),(R (R Z1328 u10 10) u30 30)⟩,⟨(R u74 Z2197 74),(R (R (zp true [22,31,37] [] 0 0 (by decide)) u87 87) u96 96),(R u74 Z2197 74),(R u74 Z2197 74)⟩,⟨(R u126 Z2973 126),(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [21,26] [16] 1 0 (by decide)) u86 86),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R Z1487 u30 30),(R (zp true [11,19,25] [] 0 0 (by decide)) u90 90),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp true [26,31,55] [] 0 0 (by decide)) u96 96),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3237,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),Z3237,Z3237⟩⟩,⟨⟨Z986,(R (zp true [25,59] [32] 0 1 (by decide)) u90 90),Z986,Z986⟩,⟨Z1858,(zp true [11,38,62] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨Z2626,(R (zp true [31,47,59] [] 0 0 (by decide)) u96 96),Z2626,Z2626⟩,⟨Z3563,(R (zp false [17,18,63] [] 0 0 (by decide)) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 53 0 (by decide)),(zp false [20,23,54] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1169,(zp true [41,62] [32] 0 1 (by decide)),Z1169,Z1169⟩,⟨Z2061,(R (R (zp true [21,28,62] [] 0 0 (by decide)) u86 86) u93 93),Z2061,Z2061⟩,⟨(R Z2838 u87 87),(zp false [17,57] [40] 1 0 (by decide)),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z330,(zp true [7,55] [32] 0 1 (by decide)),(zp false [24,53,57] [] 0 0 (by decide)),Z330⟩,⟨Z1390,(R (zp true [7,25,55] [] 0 0 (by decide)) u90 90),Z1390,Z1390⟩,⟨bk107.1.2.2.1.2.2,(R (zp true [22,41,62] [] 0 0 (by decide)) u87 87),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [3,17,63] [] 0 0 (by decide)) u128 128),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z611,(R (zp true [21,47] [16] 0 0 (by decide)) u86 86),Z611,Z611⟩,⟨(R u79 Z1617 79),(R (zp true [11,21,59] [] 0 0 (by decide)) u86 86),(R u79 Z1617 79),(R u79 Z1617 79)⟩,⟨bk113.1.1.1.2.2.2,(R (R (zp true [28,31,38] [] 0 0 (by decide)) u93 93) u96 96),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3322,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),Z3322,Z3322⟩⟩,⟨⟨Z1004,(zp true [26,59] [16] 1 0 (by decide)),Z1004,Z1004⟩,⟨Z1886,(R (zp true [19,21,37] [] 0 0 (by decide)) u86 86),Z1886,Z1886⟩,⟨Z2660,(zp true [35,47,62] [] 0 0 (by decide)),Z2660,Z2660⟩,⟨Z3593,(zp false [17,23,51] [] 0 0 (by decide)),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z156,(zb 59 3 (by decide)),(zp false [20,27,57] [] 0 0 (by decide)),Z156⟩,⟨Z1213,(R (zp true [7,11,25] [] 0 0 (by decide)) u90 90),Z1213,Z1213⟩,⟨Z2080,(R (zp true [21,37,55] [] 0 0 (by decide)) u86 86),Z2080,Z2080⟩,⟨Z2864,(zp false [20,53] [40] 1 0 (by decide)),Z2864,Z2864⟩⟩,⟨⟨(R u16 Z367 16),(R (zp true [11,28] [32] 0 1 (by decide)) u93 93),(zp false [39,51,57] [] 0 0 (by decide)),(R u16 Z367 16)⟩,⟨Z1415,(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),Z1415,Z1415⟩,⟨bk43.2.2.1.1.1,(R (R (zp true [25,31,35] [] 0 0 (by decide)) u90 90) u96 96),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3075,(zp false [3,23,39] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [22,31] [32] 0 1 (by decide)) u87 87) u96 96),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1731,(R (zp true [11,25,62] [] 0 0 (by decide)) u90 90),Z1731,Z1731⟩,⟨bk49.1.2.2.1.1,(R (zp true [28,38,55] [] 0 0 (by decide)) u93 93),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3388,(R (R (zp false [5,24,63] [] 0 0 (by decide)) u70 70) u128 128),Z3388,Z3388⟩⟩,⟨⟨Z1030,(R (zp true [28,62] [16] 1 0 (by decide)) u93 93),Z1030,Z1030⟩,⟨Z1943,(R (zp true [19,31,59] [] 0 0 (by decide)) u96 96),Z1943,Z1943⟩,⟨Z2679,(zp true [37,55,62] [] 0 0 (by decide)),Z2679,Z2679⟩,⟨Z3641,(zp false [17,27,57] [] 0 0 (by decide)),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z179,(zp true [7,11] [32] 0 0 (by decide)),(R (zp false [20,57,63] [] 0 0 (by decide)) u128 128),Z179⟩,⟨(R (R Z1253 u86 86) u96 96),(zp true [7,19,55] [] 0 0 (by decide)),(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,⟨Z2096,(R (zp true [21,55,62] [] 0 0 (by decide)) u86 86),Z2096,Z2096⟩,⟨(R Z2891 u128 128),(zp false [33,39] [40] 1 0 (by decide)),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u74 bk65.2.2.2.2.2.1 74),(R (zp true [19,21] [16] 1 0 (by decide)) u86 86),(R u74 bk65.2.2.2.2.2.1 74),(R u74 bk65.2.2.2.2.2.1 74)⟩,⟨Z1431,(zp true [7,37,59] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk45.1.2.2.1.1,(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨bk45.2.2.1.2.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R (R (zp true [25,31] [16] 1 0 (by decide)) u90 90) u96 96),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [11,31,47] [] 0 0 (by decide)) u96 96),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.1.1.1,(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3498,(R (R (zp false [5,53,63] [] 0 0 (by decide)) u70 70) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(zp true [35,37] [16] 1 0 (by decide)),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨(R (R Z1995 u70 70) u110 110),(R (R (R (zp true [21,22,28] [] 0 0 (by decide)) u86 86) u87 87) u93 93),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2734,(zp true [47,55,59] [] 0 0 (by decide)),Z2734,Z2734⟩,⟨Z3690,(R (zp false [17,54,63] [] 0 0 (by decide)) u128 128),Z3690,Z3690⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
