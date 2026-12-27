import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s41793 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408201) (lf 801731997163995174) (lf 57349)) (node (lf 59926403915789) (lf 7527028265980833103888) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893165191) (lf 7600923341861002149928) (lf 13893165191) (lf 13893165191)) (node (lf 130307900154029) (lf 7010564463514253410312) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 25840603766799) (lf 3187075) (lf 9002866885365735079978) (lf 25840603766799)) (node (lf 3288719377) (lf 9150593946049359642640) (lf 3288719377) (lf 3288719377)) (node (lf 114363102445710) (lf 9371954890327439704108) (lf 114363102445710) (lf 114363102445710)) (node (lf 2007283) (lf 1071947978161569804) (lf 2007283) (lf 2007283))) (node (node (lf 4362330129) (lf 107214597963806) (lf 1153022668267028536) (lf 4362330129)) (node (lf 9076653869361651925142) (lf 918839882200645656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288969) (lf 113255335444538) (lf 6510288969) (lf 6510288969)) (node (lf 141304358887615) (lf 6272631653468280750094) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 31339370061833) (lf 900825483422752832) (lf 9445804936808404729936) (lf 31339370061833)) (node (lf 96111964126363120197550110) (lf 112155286781982) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7315693605) (lf 738665108095467528) (lf 7315693605) (lf 7315693605)) (node (lf 3244321) (lf 8707628904894762926116) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1105927) (lf 3424597) (lf 7674701309857208188966) (lf 1105927)) (node (lf 61026184060971) (lf 6715398548333900709904) (lf 61026184060971) (lf 61026184060971)) (node (lf 128107132035271) (lf 9150512894450206359592) (lf 128107132035271) (lf 128107132035271)) (node (lf 140203773485263) (lf 7231979435594699227144) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 113261375783055) (lf 878297594512916496) (lf 7010591507102250238000) (lf 113261375783055)) (node (lf 106114751766673) (lf 774711497837576216) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436448841) (lf 9371846805035894243374) (lf 5436448841) (lf 5436448841)) (node (lf 17114783927) (lf 96761050169356) (lf 17114783927) (lf 17114783927))) (node (node (lf 1351717) (lf 819747502097350696) (lf 882809985133166652) (lf 1351717)) (node (lf 11511308769138242404392) (lf 1144026463994478616) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 12765696389844770111562) (lf 9371864829330008408128) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 70926620958785) (lf 8707628892800135020558) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 97318121808009) (lf 112161125466188) (lf 97318121808009) (lf 97318121808009)) (node (lf 70922862583869) (lf 1008916274136809502) (lf 70922862583869) (lf 70922862583869)) (node (lf 7047274567) (lf 7010402333927667777544) (lf 7047274567) (lf 7047274567)) (node (lf 3195179) (lf 7674674287159932289060) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122313) (lf 3473761) (lf 7231916403891613597738) (lf 1122313)) (node (lf 91277957943850287122169870) (lf 864770297587777552) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8560262142083443769480) (lf 9371729710346070769708) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8657952873) (lf 738668406630367244) (lf 8657952873) (lf 8657952873))) (node (node (lf 3288473613) (lf 10938990616) (lf 7231979457584931782704) (lf 3288473613)) (node (lf 1515699) (lf 900814488306286616) (lf 1515699) (lf 1515699)) (node (lf 123709085524113) (lf 1144014369366425654) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303956299961) (lf 1062950674377408524) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 88859811120682653817520134) (lf 900827139401121836) (lf 1153035862406725692) (lf 88859811120682653817520134)) (node (lf 33539064487979) (lf 900812289282998302) (lf 33539064487979) (lf 33539064487979)) (node (lf 17181712600) (lf 8265069196502723313736) (lf 17181712600) (lf 17181712600)) (node (lf 3285391) (lf 1062927584633257998) (lf 3285391) (lf 3285391))) (node (node (lf 32438747504683) (lf 756683904919994384) (lf 32438747504683) (lf 32438747504683)) (node (lf 141300197744817) (lf 1144037459110920222) (lf 141300197744817) (lf 141300197744817)) (node (lf 8121032805) (lf 8781388844198808289288) (lf 8121032805) (lf 8121032805)) (node (lf 3277107) (lf 8707718976887310499876) (lf 3277107) (lf 3277107)))) (node (node (node (lf 109960827576454) (lf 3441009) (lf 8707691958588081111082) (lf 109960827576454)) (node (lf 131404458746027) (lf 900799095949033488) (lf 131404458746027) (lf 131404458746027)) (node (lf 100344827939109294114897932) (lf 7527172396562072010796) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13577380159482921549872) (lf 882795691481792524) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 114361021636744) (lf 112163272884248) (lf 9445561725935851864114) (lf 114361021636744)) (node (lf 93696104703966975552176150) (lf 864791188308672536) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 974919) (lf 900825483422728250) (lf 974919) (lf 974919)) (node (lf 8523833403) (lf 1098982770468175884) (lf 8523833403) (lf 8523833403))) (node (node (lf 26940786663461) (lf 918841538581725238) (lf 8781587032269226901566) (lf 26940786663461)) (node (lf 35738356211759) (lf 1116987273641295902) (lf 35738356211759) (lf 35738356211759)) (node (lf 1990887) (lf 9150593979034708475980) (lf 1990887) (lf 1990887)) (node (lf 3162383) (lf 6789149506826970382372) (lf 3162383) (lf 3162383))) (node (node (lf 26941055131661) (lf 819734300642754576) (lf 26941055131661) (lf 26941055131661)) (node (lf 97926681079912863791333380) (lf 8264925063722461151272) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1117020815994978472) (lf 7010528434717234380808) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3162431) (lf 6789167522324991524902) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 155655) (lf 3375437) (lf 7674674288259443916838) (lf 155655)) (node (lf 130304007577771) (lf 9371702673355143708688) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259987013) (lf 9371810772940340330536) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906480301) (lf 7674674271766769500168) (lf 15906480301) (lf 15906480301))) (node (node (lf 81604190059559036492267526) (lf 3383707) (lf 9445615764733333897258) (lf 81604190059559036492267526)) (node (lf 4362477609) (lf 94560953024536) (lf 4362477609) (lf 4362477609)) (node (lf 1712209) (lf 8264961095818015064110) (lf 1712209) (lf 1712209)) (node (lf 2007269) (lf 828755793682972684) (lf 2007269) (lf 2007269))) (node (node (lf 6509764625) (lf 109962102112286) (lf 8781505964177399201848) (lf 6509764625)) (node (lf 1515577) (lf 1116998268757737496) (lf 1515577) (lf 1515577)) (node (lf 5973286937) (lf 1144037459110920250) (lf 5973286937) (lf 5973286937)) (node (lf 140754603065534) (lf 7674584203072756809742) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 89464347826477860678565896) (lf 927848738507571264) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 140200686117047) (lf 136347495383070) (lf 140200686117047) (lf 140200686117047)) (node (lf 15906709733) (lf 828737101985054728) (lf 15906709733) (lf 15906709733)) (node (lf 3227941) (lf 6789194542823244169252) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764852231) (lf 3359063) (lf 8560172046994641551398) (lf 4764852231)) (node (lf 34637904994319) (lf 7527055287578597376016) (lf 34637904994319) (lf 34637904994319)) (node (lf 128107132035269) (lf 1144006672785244200) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407143362735) (lf 7674728314962298044424) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1140973581) (lf 900827137522073616) (lf 8707691961886615994416) (lf 1140973581)) (node (lf 864788446912544912) (lf 864783491727163416) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510223433) (lf 9371864819434403758126) (lf 6510223433) (lf 6510223433)) (node (lf 70926621122665) (lf 1044931877552914444) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 88255274378863047984037892) (lf 864783498371137576) (lf 1071961172301299772) (lf 88255274378863047984037892)) (node (lf 12416639145) (lf 1144027563506122776) (lf 12416639145) (lf 12416639145)) (node (lf 794719) (lf 9371873836529263165504) (lf 794719) (lf 794719)) (node (lf 17249067233) (lf 7010555459613533536270) (lf 17249067233) (lf 17249067233))) (node (node (lf 128104447385737) (lf 1144026468625399884) (lf 128104447385737) (lf 128104447385737)) (node (lf 4362592305) (lf 112155823800350) (lf 4362592305) (lf 4362592305)) (node (lf 16040927463) (lf 9445372551661757775880) (lf 16040927463) (lf 16040927463)) (node (lf 3326251) (lf 9002839860469435924516) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40134926082057) (lf 3195235) (lf 9002803834970951778346) (lf 40134926082057)) (node (lf 97318524510351) (lf 1008885487811117072) (lf 97318524510351) (lf 97318524510351)) (node (lf 1679437) (lf 8264961094718503436332) (lf 1679437) (lf 1679437)) (node (lf 8657952817) (lf 855761998686830604) (lf 8657952817) (lf 8657952817))) (node (node (lf 5435957257) (lf 107213926793240) (lf 8781505959779352690736) (lf 5435957257)) (node (lf 2007219) (lf 1008900880973791256) (lf 2007219) (lf 2007219)) (node (lf 1008921229322158224) (lf 8265006136212335362102) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 136905641238713) (lf 107756703416332) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 127005338443943) (lf 1116999921515298860) (lf 1153049056546455612) (lf 127005338443943)) (node (lf 11585104751533025091626) (lf 1008898681950502942) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 876645) (lf 1117002666804412488) (lf 876645) (lf 876645)) (node (lf 3547567) (lf 7674701296663068655630) (lf 3547567) (lf 3547567))) (node (node (lf 90068884478223274941366282) (lf 79168729710608) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 140750441922744) (lf 7084324435803647606824) (lf 140750441922744) (lf 140750441922744)) (node (lf 66527500509225) (lf 6567788562548890320904) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178809) (lf 8560172045895129923620) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1006739467) (lf 3178869) (lf 855777391849996330) (lf 1006739467)) (node (lf 131403384938639) (lf 7600977371862391160848) (lf 131403384938639) (lf 131403384938639)) (node (lf 15839396045) (lf 7600977387255553949740) (lf 15839396045) (lf 15839396045)) (node (lf 13577380158383141290032) (lf 1071946878649925644) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 12282159239) (lf 123156241842200) (lf 1153019369732145202) (lf 12282159239)) (node (lf 135802102669491) (lf 1008906378532012056) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777863) (lf 1008911876090232890) (lf 1777863) (lf 1777863)) (node (lf 2097396) (lf 1044949469739221004) (lf 2097396) (lf 2097396))) (node (node (lf 31339370061863) (lf 1116992774085738550) (lf 9445777905315035807806) (lf 31339370061863)) (node (lf 69823350956079) (lf 864786790262095902) (lf 69823350956079) (lf 69823350956079)) (node (lf 1925315) (lf 1144027563506171982) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 8560036937906308562980) (lf 3457297) (lf 3457297))) (node (node (lf 59926403964965) (lf 918813493921300496) (lf 59926403964965) (lf 59926403964965)) (node (lf 1026932878649893058) (lf 7084369471799921393704) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7449960491) (lf 8707628889501600137224) (lf 7449960491) (lf 7449960491)) (node (lf 3440961) (lf 7674611237864660615206) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 855775192826740774) (lf 1597575)) (node (lf 1062946280693907620) (lf 7084324422609508073488) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535120437257) (lf 8265042157312772997160) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960495) (lf 855758700152324104) (lf 7449960495) (lf 7449960495))) (node (node (lf 81605370723245044590043142) (lf 3506559) (lf 9445777894319919530026) (lf 81605370723245044590043142)) (node (lf 97318524526761) (lf 105557411479576) (lf 97318524526761) (lf 97318524526761)) (node (lf 44535523155985) (lf 1116988373153038382) (lf 44535523155985) (lf 44535523155985)) (node (lf 8523800631) (lf 936842186350477324) (lf 8523800631) (lf 8523800631))) (node (node (lf 303139) (lf 13086916638) (lf 8707746009480191049784) (lf 303139)) (node (lf 31339772715033) (lf 109956800512024) (lf 31339772715033) (lf 31339772715033)) (node (lf 16711885001) (lf 900825484228100160) (lf 16711885001) (lf 16711885001)) (node (lf 8658083961) (lf 9445471634152094990350) (lf 8658083961) (lf 8658083961))) (node (node (lf 128104447402149) (lf 1008913531800387648) (lf 128104447402149) (lf 128104447402149)) (node (lf 139650863194294) (lf 927847081589604382) (lf 139650863194294) (lf 139650863194294)) (node (lf 16443613413) (lf 936823494652559368) (lf 16443613413) (lf 16443613413)) (node (lf 3162407) (lf 8707655926492527198244) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 9445669805729839185958) (lf 11208302727)) (node (lf 61026049810471) (lf 9371729694952907980816) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595131529) (lf 783720897055146028) (lf 128106595131529) (lf 128106595131529)) (node (lf 1076488969238724782) (lf 8707800026287440527368) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 26939175854089) (lf 89619862028304) (lf 855780690384879664) (lf 26939175854089)) (node (lf 63225878470707) (lf 92364614205464) (lf 63225878470707) (lf 63225878470707)) (node (lf 123709085573325) (lf 1116988373153251374) (lf 123709085573325) (lf 123709085573325)) (node (lf 113643749955258445950943320) (lf 1153018270220419084) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 15369314469) (lf 1116985077504344104) (lf 1044942872669356092) (lf 15369314469)) (node (lf 136901614297257) (lf 1117015860944044056) (lf 136901614297257) (lf 136901614297257)) (node (lf 1843297) (lf 9150593972437638709312) (lf 1843297) (lf 1843297)) (node (lf 17249018081) (lf 828740400788733966) (lf 17249018081) (lf 17249018081))) (node (node (lf 128105521160329) (lf 1117015863829921888) (lf 128105521160329) (lf 128105521160329)) (node (lf 70922862567481) (lf 113255335444510) (lf 70922862567481) (lf 70922862567481)) (node (lf 16577847527) (lf 6567779555349635563528) (lf 16577847527) (lf 16577847527)) (node (lf 3522863) (lf 936838887815741476) (lf 3522863) (lf 3522863)))) (node (node (node (lf 79791760605869319544422404) (lf 3211625) (lf 8560090984400371990570) (lf 79791760605869319544422404)) (node (lf 131403519221927) (lf 7527136352371890192400) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551710733) (lf 1116987273641410604) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315726385) (lf 1152999578522468364) (lf 7315726385) (lf 7315726385))) (node (node (lf 114908697059465) (lf 13086703640) (lf 8781587024572645507120) (lf 114908697059465)) (node (lf 2007205) (lf 864786790262095896) (lf 2007205) (lf 2007205)) (node (lf 12544200349672429731908) (lf 9150503894947532996662) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136904835801273) (lf 130849266171916) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 127005875364007) (lf 918841538044854318) (lf 1153052355081388092) (lf 127005875364007)) (node (lf 1423172670715281452) (lf 819749693805658142) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 942187) (lf 9372062992111659581512) (lf 942187) (lf 942187)) (node (lf 3260681) (lf 8560226076996030562318) (lf 3260681) (lf 3260681))) (node (node (lf 95669055742114) (lf 927820693310210064) (lf 95669055742114) (lf 95669055742114)) (node (lf 581699) (lf 8264916056523206393896) (lf 581699) (lf 581699)) (node (lf 128108608430249) (lf 7674593206973476683784) (lf 128108608430249) (lf 128108608430249)) (node (lf 3309881) (lf 9445669804630327558180) (lf 3309881) (lf 3309881)))) (node (node (node (lf 42334217707533) (lf 3252619) (lf 1062942977796046890) (lf 42334217707533)) (node (lf 8781442908838841073806) (lf 9371864802941729341456) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028331806735) (lf 9371864818334892130348) (lf 61028331806735) (lf 61028331806735)) (node (lf 16443662515) (lf 792724797103849484) (lf 16443662515) (lf 16443662515))) (node (node (lf 3825410057) (lf 136352529055768) (lf 8560172053591711318066) (lf 3825410057)) (node (lf 101717107859607) (lf 109955995090968) (lf 101717107859607) (lf 101717107859607)) (node (lf 1630359) (lf 109956800512058) (lf 1630359) (lf 1630359)) (node (lf 70927023726655) (lf 1062977062656868364) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 57728185999399) (lf 123151745237027) (lf 8560226106682844512324) (lf 57728185999399)) (node (lf 69823216705591) (lf 1144009971319816222) (lf 69823216705591) (lf 69823216705591)) (node (lf 8929278100447367282850) (lf 1144037459110920276) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490073) (lf 6494019616045590200356) (lf 3490073) (lf 3490073))) (node (node (lf 33538393350181) (lf 1116971880478392336) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302198343) (lf 9371765736944066543656) (lf 5302198343) (lf 5302198343)) (node (lf 16040943787) (lf 6789194527430081380360) (lf 16040943787) (lf 16040943787)) (node (lf 3178821) (lf 6567833615037838524454) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 4630585349) (lf 3490127) (lf 1062940778772791334) (lf 4630585349)) (node (lf 1433647) (lf 774698306382430224) (lf 1433647) (lf 1433647)) (node (lf 99135754527527676485877768) (lf 8265060171711282511912) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8523735087) (lf 1062924286098374664) (lf 8523735087) (lf 8523735087))) (node (node (lf 113811198697607) (lf 107212047581200) (lf 6789203556619568693296) (lf 113811198697607)) (node (lf 97318524493969) (lf 5637390360) (lf 97318524493969) (lf 97318524493969)) (node (lf 6510223439) (lf 8265006131814288850990) (lf 6510223439) (lf 6510223439)) (node (lf 16712130743) (lf 1098971775351734284) (lf 16712130743) (lf 16712130743))) (node (node (lf 1351843) (lf 136352529055774) (lf 8781587028970692018232) (lf 1351843)) (node (lf 66524816023593) (lf 927853678659469336) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007709) (lf 7600977398250670227520) (lf 1007709) (lf 1007709)) (node (lf 8658083905) (lf 9445480641351349747726) (lf 8658083905) (lf 8658083905))) (node (node (lf 101716168335497) (lf 918844288233209928) (lf 101716168335497) (lf 101716168335497)) (node (lf 1581121) (lf 1144019866924613662) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 1152996279987568648) (lf 16443547813) (lf 16443547813)) (node (lf 3309863) (lf 7010564478907416199204) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 6567833617236861780010) (lf 13355835527)) (node (lf 34637770711055) (lf 819734302656217104) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560262142083443769540) (lf 7600842279266732589100) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449976937) (lf 8707908112678497615880) (lf 7449976937) (lf 7449976937))) (node (node (lf 44533509398543) (lf 1008885487811190800) (lf 1062946276330930224) (lf 44533509398543)) (node (lf 11289920815357025861650) (lf 783720896249823256) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709085573265) (lf 9372062977818008420398) (lf 123709085573265) (lf 123709085573265)) (node (lf 113643749955258445145505848) (lf 855785088431357964) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 30239724216359) (lf 94562496757804) (lf 1153029265336860732) (lf 30239724216359)) (node (lf 136902151184553) (lf 783718697226534942) (lf 136902151184553) (lf 136902151184553)) (node (lf 106390194929471084095537232) (lf 918844280784126024) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1157564758855778496) (lf 855761998687207438) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 8560118005452542083208) (lf 1144037459110920259) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8657575993) (lf 123151745450014) (lf 8657575993) (lf 8657575993)) (node (lf 15503777959) (lf 7231862342004387381256) (lf 15503777959) (lf 15503777959)) (node (lf 3309873) (lf 1098968476816998436) (lf 3309873) (lf 3309873)))) (node (node (node (lf 110510650499207) (lf 3285391) (lf 7010591503803715354666) (lf 110510650499207)) (node (lf 105015105904807) (lf 9150449830861283524624) (lf 105015105904807) (lf 105015105904807)) (node (lf 51132458639373) (lf 864785692092792876) (lf 51132458639373) (lf 51132458639373)) (node (lf 8657903665) (lf 801730896981164044) (lf 8657903665) (lf 8657903665))) (node (node (lf 114358941237384) (lf 107215269134360) (lf 9445777897618454413360) (lf 114358941237384)) (node (lf 31339772796967) (lf 95663149137944) (lf 31339772796967) (lf 31339772796967)) (node (lf 729159) (lf 1144014369366638646) (lf 729159) (lf 729159)) (node (lf 9187586568371679461560) (lf 936853181466918924) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8486285992611741450374) (lf 1116999921649516590) (lf 8781532989073698357310) (lf 8486285992611741450374)) (node (lf 35738356244535) (lf 918828887084204062) (lf 35738356244535) (lf 35738356244535)) (node (lf 1990885) (lf 9371873843126332932172) (lf 1990885) (lf 1990885)) (node (lf 3195149) (lf 9445777878926756741134) (lf 3195149) (lf 3195149))) (node (node (lf 128654538793122) (lf 1143993478645219344) (lf 128654538793122) (lf 128654538793122)) (node (lf 1613893) (lf 783718698031890472) (lf 1613893) (lf 1613893)) (node (lf 1117020816129425608) (lf 6494019600652427411464) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3244349) (lf 9445777891021384646692) (lf 3244349) (lf 3244349)))) (node (node (node (lf 9887797121270329483274) (lf 3449251) (lf 7231979454286396899370) (lf 9887797121270329483274)) (node (lf 35737416622125) (lf 9371873810140984098832) (lf 35737416622125) (lf 35737416622125)) (node (lf 100949364644900102929432590) (lf 1008900880974118956) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528306159701) (lf 882796790993436684) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10551960982613777367054) (lf 94568939094046) (lf 1044936275599523896) (lf 10551960982613777367054)) (node (lf 100617327796375) (lf 123151745237016) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288981) (lf 927853678659469370) (lf 6510288981) (lf 6510288981)) (node (lf 115457138711701987074490430) (lf 1153051255569743884) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 57727649128485) (lf 136350381572154) (lf 9445804930211334963268) (lf 57727649128485)) (node (lf 34638307647519) (lf 1116992771199516702) (lf 34638307647519) (lf 34638307647519)) (node (lf 7047258181) (lf 140746078969916) (lf 7047258181) (lf 7047258181)) (node (lf 3440927) (lf 7010528450110397169700) (lf 3440927) (lf 3440927))) (node (node (lf 59927477755949) (lf 6715371526736136437776) (lf 59927477755949) (lf 59927477755949)) (node (lf 13893181639) (lf 1116985074618155048) (lf 13893181639) (lf 13893181639)) (node (lf 7315497005) (lf 8560081958509419560968) (lf 7315497005) (lf 7315497005)) (node (lf 3293509) (lf 7231916401692590342182) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90117) (lf 3424585) (lf 8560090982201348735014) (lf 90117)) (node (lf 59927477723149) (lf 7600815242275805528080) (lf 59927477723149) (lf 59927477723149)) (node (lf 15503777927) (lf 864783493069537320) (lf 15503777927) (lf 15503777927)) (node (lf 15906676941) (lf 7674647250169005228040) (lf 15906676941) (lf 15906676941))) (node (node (lf 43432789811215) (lf 3219847) (lf 9445588743135569625130) (lf 43432789811215)) (node (lf 3288703017) (lf 9371954874934276915216) (lf 3288703017) (lf 3288703017)) (node (lf 130855844044942) (lf 9372062976718496792620) (lf 130855844044942) (lf 130855844044942)) (node (lf 16712114405) (lf 1098969576328445964) (lf 16712114405) (lf 16712114405))) (node (node (lf 6509813777) (lf 13086703646) (lf 7674701319752812838968) (lf 6509813777)) (node (lf 9076626847213796245654) (lf 927847081589604376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120967257) (lf 1008919572671742010) (lf 8120967257) (lf 8120967257)) (node (lf 140204310388927) (lf 6789140487533087719438) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 57728186064937) (lf 900827140743299136) (lf 9445804950002544263272) (lf 57728186064937)) (node (lf 96114251527134608856891438) (lf 113254932627486) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 7852564549) (lf 747672307484426248) (lf 7852564549) (lf 7852564549)) (node (lf 3293473) (lf 8781415881189735350308) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1006706695) (lf 3473749) (lf 8560145025396877279270) (lf 1006706695)) (node (lf 34637904994343) (lf 783705503892357136) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912455614601) (lf 9371873823335123632168) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203773485231) (lf 7674701293364533772296) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 113261375774854) (lf 878301992559493136) (lf 7231952435987167510576) (lf 113261375774854)) (node (lf 106114751733905) (lf 783718697226534936) (lf 106114751733905) (lf 106114751733905)) (node (lf 44535388905489) (lf 918829987132964910) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577781943) (lf 855780690384781324) (lf 16577781943) (lf 16577781943))) (node (node (lf 55528088969221) (lf 878301994170105896) (lf 936853181466918972) (lf 55528088969221)) (node (lf 11511308765289750265880) (lf 113255335444504) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510321749) (lf 927847081992372288) (lf 6510321749) (lf 6510321749)) (node (lf 8657838145) (lf 9445498655749859262478) (lf 8657838145) (lf 8657838145))) (node (node (lf 128104984289445) (lf 112163272949836) (lf 128104984289445) (lf 128104984289445)) (node (lf 35738356228145) (lf 1117002666804314142) (lf 35738356228145) (lf 35738356228145)) (node (lf 7047274535) (lf 7674485120582419595272) (lf 7047274535) (lf 7047274535)) (node (lf 3244331) (lf 8560118002699601379364) (lf 3244331) (lf 3244331)))) (node (node (node (lf 22541666230281) (lf 3490145) (lf 8560081977201117233194) (lf 22541666230281)) (node (lf 91277957943850287122137102) (lf 900799095143612432) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8560262142083443753096) (lf 819749694074175532) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449944145) (lf 765690004797243404) (lf 7449944145) (lf 7449944145))) (node (node (lf 5435957261) (lf 13086474264) (lf 7674701315354766327856) (lf 5435957261)) (node (lf 16443187379) (lf 918828887084204056) (lf 16443187379) (lf 16443187379)) (node (lf 1008921229322191048) (lf 7379562420672666271798) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 136905775456441) (lf 1098979471933243404) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88859811120685952352403462) (lf 1008900885470511148) (lf 1062977062656868412) (lf 88859811120685952352403462)) (node (lf 67624059232307) (lf 918826688060915742) (lf 67624059232307) (lf 67624059232307)) (node (lf 17181712592) (lf 9150512912042392404040) (lf 17181712592) (lf 17181712592)) (node (lf 3350935) (lf 1071934784022216718) (lf 3350935) (lf 3350935))) (node (node (lf 58827831877675) (lf 774698303697911824) (lf 58827831877675) (lf 58827831877675)) (node (lf 141300197695665) (lf 1144050653250650142) (lf 141300197695665) (lf 141300197695665)) (node (lf 8121032777) (lf 9445471630853560107016) (lf 8121032777) (lf 8121032777)) (node (lf 3359031) (lf 8781505953182282924068) (lf 3359031) (lf 3359031)))) (node (node (node (lf 900812294115631238) (lf 3457393) (lf 8781478934883053535274) (lf 900812294115631238)) (node (lf 131403384971407) (lf 8265042144118633463824) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323589) (lf 8265042159511796252716) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577299093589848621104) (lf 936838887815544844) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 2080579607) (lf 113262784528408) (lf 882803388063383602) (lf 2080579607)) (node (lf 93696104730989123407757334) (lf 900819985864507416) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 581655) (lf 918839882200645690) (lf 581655) (lf 581655)) (node (lf 17248985325) (lf 936856480001851404) (lf 17248985325) (lf 17248985325))) (node (node (lf 31338833174565) (lf 107214598209590) (lf 9445669818923978719294) (lf 31338833174565)) (node (lf 35738356211743) (lf 1144008871808172062) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892547) (lf 9371954907919625748556) (lf 1892547) (lf 1892547)) (node (lf 3211535) (lf 747687702123823140) (lf 3211535) (lf 3211535))) (node (node (lf 59926672416811) (lf 79168729759760) (lf 59926672416811) (lf 59926672416811)) (node (lf 97926681115941660810297348) (lf 9150368779262130241576) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925227) (lf 7231889363602151653384) (lf 1925227) (lf 1925227)) (node (lf 3211583) (lf 765703200144965670) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 155659) (lf 3391821) (lf 8560118003799113007142) (lf 155659)) (node (lf 130303739125925) (lf 6420241635954756255760) (lf 130303739125925) (lf 130303739125925)) (node (lf 40136939708425) (lf 7527172394363048755240) (lf 40136939708425) (lf 40136939708425)) (node (lf 1067481769849749676) (lf 8560117987306438590472) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 81605370651179753903570950) (lf 3408255) (lf 8560226092389193351210) (lf 81605370651179753903570950)) (node (lf 3288670225) (lf 95660598870040) (lf 3288670225) (lf 3288670225)) (node (lf 44535523156041) (lf 9150404811357684154414) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023543) (lf 93462515236876) (lf 2023543) (lf 2023543))) (node (node (lf 6510092313) (lf 109964249595934) (lf 9445588750832151019576) (lf 6510092313)) (node (lf 35737953558569) (lf 1144019866924613656) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120901657) (lf 1144050653250650170) (lf 8120901657) (lf 8120901657)) (node (lf 1153061708850118846) (lf 8560027918612425900046) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 97318121824421) (lf 105564055699520) (lf 97318121824421) (lf 97318121824421)) (node (lf 140200686117039) (lf 139646432919582) (lf 140200686117039) (lf 140200686117039)) (node (lf 16443580645) (lf 74770817318920) (lf 16443580645) (lf 16443580645)) (node (lf 3260709) (lf 792723698397610020) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 8560226090190170095654) (lf 4765048839)) (node (lf 61026184060943) (lf 783705505637187600) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912455598217) (lf 9150593959243499175976) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773255855) (lf 8560172030501967134728) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 26939175854093) (lf 918823943845543952) (lf 8781478938181588418608) (lf 26939175854093)) (node (lf 864788446912512144) (lf 900812289282998296) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 5436416017) (lf 927837186387722286) (lf 5436416017) (lf 5436416017)) (node (lf 70926621122617) (lf 1062946276330831884) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10773348921001831055364) (lf 900827139132686376) (lf 1098982770468175932) (lf 10773348921001831055364)) (node (lf 16711622839) (lf 123151745450008) (lf 16711622839) (lf 16711622839)) (node (lf 778319) (lf 1008911876090396736) (lf 778319) (lf 778319)) (node (lf 17249067201) (lf 7674638246268285353998) (lf 17249067201) (lf 17249067201))) (node (node (lf 101716705222793) (lf 1008919579315667022) (lf 101716705222793) (lf 101716705222793)) (node (lf 8657575999) (lf 1008918473160097822) (lf 8657575999) (lf 8657575999)) (node (lf 16577798375) (lf 6125057697579801018376) (lf 16577798375) (lf 16577798375)) (node (lf 3391789) (lf 9445561718239270469668) (lf 3391789) (lf 3391789)))) (node (node (node (lf 79790579942186610048679940) (lf 3228003) (lf 9445525692740786323498) (lf 79790579942186610048679940)) (node (lf 131403519221931) (lf 1116971880478621712) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535388921925) (lf 9150404810258172526636) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449747505) (lf 936826793187459084) (lf 7449747505) (lf 7449747505))) (node (node (lf 44533509398537) (lf 95668450738200) (lf 7674728336952530599984) (lf 44533509398537)) (node (lf 1515685) (lf 1116987273641295896) (lf 1515685) (lf 1515685)) (node (lf 1008921229187940496) (lf 9150449851752004452406) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 141303956185305) (lf 114354578489356) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 100616656707719) (lf 95668450836526) (lf 1071986461069115452) (lf 100616656707719)) (node (lf 11585104751532957909034) (lf 1116985074618007582) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 942181) (lf 1144024264971288648) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 8781505941087655018510) (lf 3178761) (lf 3178761))) (node (node (lf 90068884532266470469812234) (lf 864770297587499024) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 140750441922736) (lf 7379472340983537303592) (lf 140750441922736) (lf 140750441922736)) (node (lf 108807751456828358694338600) (lf 6789149491433807593480) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211577) (lf 8560226089090658467876) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2885787659) (lf 3228021) (lf 882798990016872490) (lf 2885787659)) (node (lf 131404458745999) (lf 918813494458548240) (lf 131404458745999) (lf 131404458745999)) (node (lf 15839371460) (lf 918828887621337132) (lf 15839371460) (lf 15839371460)) (node (lf 1990771) (lf 1098968476816801804) (lf 1990771) (lf 1990771))) (node (node (lf 12215050374) (lf 123151745310744) (lf 7231979458684443410482) (lf 12215050374)) (node (lf 105015777091751) (lf 1116992771199516696) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023641) (lf 1116998268757737530) (lf 2023641) (lf 2023641)) (node (lf 2097388) (lf 1062963868517138444) (lf 2097388) (lf 2097388))) (node (node (lf 26940786663433) (lf 1116999922186387510) (lf 8781713133058793504830) (lf 26940786663433)) (node (lf 69823350956063) (lf 900815587817930782) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925283) (lf 9150593980134220103758) (lf 1925283) (lf 1925283)) (node (lf 3375385) (lf 8707610890496253411364) (lf 3375385) (lf 3375385))) (node (node (lf 33538124898317) (lf 927820693310259216) (lf 33538124898317) (lf 33538124898317)) (node (lf 125357748953282) (lf 819747496795750440) (lf 125357748953282) (lf 125357748953282)) (node (lf 8255266859) (lf 8781415865796572561416) (lf 8255266859) (lf 8255266859)) (node (lf 3473729) (lf 8560054953404329705510) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 13020446854) (lf 3408207) (lf 882796790993616934) (lf 13020446854)) (node (lf 129754184655018) (lf 7379472327789397770256) (lf 129754184655018) (lf 129754184655018)) (node (lf 57729259970569) (lf 9150485872852442087464) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523735143) (lf 882780298319200264) (lf 8523735143) (lf 8523735143))) (node (node (lf 96216999387271) (lf 3539327) (lf 9445795908718429044778) (lf 96216999387271)) (node (lf 106114751783085) (lf 109955994861592) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750412361) (lf 1144009971319914542) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130803) (lf 1044928579017981964) (lf 16712130803) (lf 16712130803))) (node (node (lf 319523) (lf 123156241842206) (lf 9445615772429915291704) (lf 319523)) (node (lf 66524279136297) (lf 1008916274136809496) (lf 66524279136297) (lf 66524279136297)) (node (lf 136354476007624) (lf 8265042170506912530496) (lf 136354476007624) (lf 136354476007624)) (node (lf 70927023808609) (lf 747675607495917582) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 101716705222823) (lf 1116999922857476160) (lf 101716705222823) (lf 101716705222823)) (node (lf 139650863194286) (lf 105558753935390) (lf 139650863194286) (lf 139650863194286)) (node (lf 15906676933) (lf 1044909887320064008) (lf 15906676933) (lf 15906676933)) (node (lf 3211559) (lf 9002803831672416895012) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 8707908129171172032550) (lf 13355786375)) (node (lf 34637770743823) (lf 819734300911386640) (lf 34637770743823) (lf 34637770743823)) (node (lf 128107668971721) (lf 7084333445201925619756) (lf 128107668971721) (lf 128107668971721)) (node (lf 1144045712696787118) (lf 8781587002582412951560) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 44531361898505) (lf 107212048072720) (lf 882802288551755824) (lf 44531361898505)) (node (lf 11289668611578869858322) (lf 1008898681950502936) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 114912858316945) (lf 1144009971320127534) (lf 114912858316945) (lf 114912858316945)) (node (lf 113643749955258445950943288) (lf 97860561813516) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 15369347237) (lf 1116999921246863400) (lf 1062957271447273532) (lf 15369347237)) (node (lf 12953526441) (lf 1144037459110920216) (lf 12953526441) (lf 12953526441)) (node (lf 6510321745) (lf 9371954901322555981888) (lf 6510321745) (lf 6510321745)) (node (lf 17249018049) (lf 8560117990604973473806) (lf 17249018049) (lf 17249018049))) (node (node (lf 6789194545579406164104) (lf 1117015865977405536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 4362575921) (lf 1008919572671741982) (lf 4362575921) (lf 4362575921)) (node (lf 16040911047) (lf 6789140484234552836104) (lf 16040911047) (lf 16040911047)) (node (lf 3178801) (lf 1044925280483246116) (lf 3178801) (lf 3178801)))) (node (node (node (lf 79791760605869320014209030) (lf 3309929) (lf 9002812842170206535722) (lf 79791760605869320014209030)) (node (lf 105015240155279) (lf 7600923328666862616592) (lf 105015240155279) (lf 105015240155279)) (node (lf 59928820162629) (lf 7379562415175108132908) (lf 59928820162629) (lf 59928820162629)) (node (lf 8657936433) (lf 747687700647411724) (lf 8657936433) (lf 8657936433))) (node (node (lf 114910844559503) (lf 105557411520536) (lf 9445669811227397324848) (lf 114910844559503)) (node (lf 134152768077988) (lf 900815587817930776) (lf 134152768077988) (lf 134152768077988)) (node (lf 12544308438262711230546) (lf 9371864823832450269238) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9445854497302812360920) (lf 134148203708428) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 127005875298439) (lf 107214061338670) (lf 1153055653616320572) (lf 127005875298439)) (node (lf 173727132655674) (lf 94561892663326) (lf 173727132655674) (lf 173727132655674)) (node (lf 106994141370981130044981282) (lf 927853679062138956) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 8707800029585975410702) (lf 3293449) (lf 3293449))) (node (node (lf 1053937981860438178) (lf 79170474541072) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 614467) (lf 9150359772062875484200) (lf 614467) (lf 614467)) (node (lf 136904835899561) (lf 8560036922513145774088) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391803) (lf 8707908128071660404772) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9887652990688889487364) (lf 3375481) (lf 1071950177185005610) (lf 9887652990688889487364)) (node (lf 8781505959783715618958) (lf 927820693713305616) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644900102929465414) (lf 8265069181109560524844) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577880243) (lf 828753594659684364) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573028832560988168) (lf 139651063988248) (lf 855785088431390776) (lf 10330573028832560988168)) (node (lf 135802102669479) (lf 112155286781976) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023575) (lf 1008916274136809530) (lf 2023575) (lf 2023575)) (node (lf 115457138711704186634747998) (lf 1099005860212703244) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 57727112241161) (lf 123156241842234) (lf 9445669822222513602628) (lf 57727112241161)) (node (lf 34638576082975) (lf 100059450884126) (lf 34638576082975) (lf 34638576082975)) (node (lf 1876069) (lf 1144050653250650196) (lf 1876069) (lf 1876069)) (node (lf 3522841) (lf 6567806592340562624548) (lf 3522841) (lf 3522841))) (node (node (lf 26941055082509) (lf 1143993478645268496) (lf 26941055082509) (lf 26941055082509)) (node (lf 6912860231) (lf 864783491727310888) (lf 6912860231) (lf 6912860231)) (node (lf 1941613) (lf 792708305234821128) (lf 1941613) (lf 1941613)) (node (lf 3195205) (lf 6789194543922755797030) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 2483134469) (lf 3539279) (lf 1071947978161750054) (lf 2483134469)) (node (lf 26941189349415) (lf 8264916043329066860560) (lf 26941189349415) (lf 26941189349415)) (node (lf 99135754527527676485861384) (lf 9150503887250951602216) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449731119) (lf 1071931485487333384) (lf 7449731119) (lf 7449731119))) (node (node (lf 95667176464518) (lf 89619861585936) (lf 801737494722134064) (lf 95667176464518)) (node (lf 106114751783057) (lf 123151745007640) (lf 106114751783057) (lf 106114751783057)) (node (lf 53331750412305) (lf 9150449847353957941294) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114783987) (lf 1153014971685486604) (lf 17114783987) (lf 17114783987))) (node (node (lf 1368227) (lf 139651063988254) (lf 8707908139066776682552) (lf 1368227)) (node (lf 66524816023577) (lf 112155823800344) (lf 66524816023577) (lf 66524816023577)) (node (lf 680011) (lf 918839882737614912) (lf 680011) (lf 680011)) (node (lf 70927023611969) (lf 6789167509130851991566) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 128105521160359) (lf 109964249694280) (lf 128105521160359) (lf 128105521160359)) (node (lf 35738356260921) (lf 918844280247222302) (lf 35738356260921) (lf 35738356260921)) (node (lf 15369543845) (lf 6272532570977943535624) (lf 15369543845) (lf 15369543845)) (node (lf 3326247) (lf 8560090981101837107236) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 6789194546121779052586) (lf 11208417415)) (node (lf 61027123585063) (lf 8264961079325340647440) (lf 61027123585063) (lf 61027123585063)) (node (lf 7969930299079227113608) (lf 783720898799976492) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8657952877) (lf 8781695088973470040072) (lf 8657952877) (lf 8657952877))) (node (node (lf 1140957193) (lf 1008913528579162128) (lf 1071953475719888944) (lf 1140957193)) (node (lf 16308953267) (lf 819749693805658136) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556937) (lf 864791188308705334) (lf 123709085556937) (lf 123709085556937)) (node (lf 113643749955257345633878072) (lf 882806686598234124) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 88858040197222780681601030) (lf 107213926907948) (lf 1044949469739221052) (lf 88858040197222780681601030)) (node (lf 1116998273120780456) (lf 819747494782369822) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 141302345441489) (lf 8265060189303468556360) (lf 141302345441489) (lf 141302345441489)) (node (lf 3187075) (lf 882783596854083598) (lf 3187075) (lf 3187075))) (node (node (lf 8560118009301034123400) (lf 1144037463741677664) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 96718788228421268288241712) (lf 136347495596062) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9076870068535266164902) (lf 7674584199774221926408) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162419) (lf 1153011673150750756) (lf 3162419) (lf 3162419)))) (node (node (node (lf 110512261111943) (lf 3342703) (lf 7231952432688632627242) (lf 110512261111943)) (node (lf 96218744414351) (lf 9371810759746200797200) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551661581) (lf 8265006130714777223212) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047094321) (lf 828752495148040204) (lf 7047094321) (lf 7047094321))) (node (node (lf 936845489248256136) (lf 109962102112280) (lf 8781713125362212110384) (lf 936845489248256136)) (node (lf 34638441930791) (lf 1008901980485435416) (lf 34638441930791) (lf 34638441930791)) (node (lf 974937) (lf 9150593966940080570422) (lf 974937) (lf 974937)) (node (lf 9445854497302006923448) (lf 1044939574134423564) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8486322021408760414342) (lf 1144009973803499566) (lf 9445615775728450175038) (lf 8486322021408760414342)) (node (lf 35738356244527) (lf 927836086473162782) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876163) (lf 1008918473160163404) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 6272640672762163413028) (lf 3244301) (lf 3244301))) (node (node (lf 1417261) (lf 756683904920043536) (lf 1417261) (lf 1417261)) (node (lf 46734412161093) (lf 7084333443002902364200) (lf 46734412161093) (lf 46734412161093)) (node (lf 1117020816129425576) (lf 6567806576947399835656) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3277117) (lf 8781713118765142343716) (lf 3277117) (lf 3277117)))) (node (node (node (lf 9887797121270128132100) (lf 3473785) (lf 8560145027595900534826) (lf 9887797121270128132100)) (node (lf 3288719405) (lf 1008885487811330064) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644899552838074382) (lf 1116987273641623596) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 66528306045013) (lf 936839987327189004) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 2080579601) (lf 107213926793246) (lf 1062950674377441336) (lf 2080579601)) (node (lf 105015642742935) (lf 136347495383064) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385289) (lf 1008918473160097850) (lf 5973385289) (lf 5973385289)) (node (lf 115457101795695841518534718) (lf 1153052355081388044) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 31338833158153) (lf 136352529055802) (lf 8781695128555888640080) (lf 31338833158153)) (node (lf 69823216672815) (lf 1144014369366392862) (lf 69823216672815) (lf 69823216672815)) (node (lf 7047258149) (lf 140746079068220) (lf 7047258149) (lf 7047258149)) (node (lf 3473695) (lf 7231889378995314442276) (lf 3473695) (lf 3473695))) (node (node (lf 59926672416781) (lf 756683906128085008) (lf 59926672416781) (lf 59926672416781)) (node (lf 15503794375) (lf 1144006672785031208) (lf 15503794375) (lf 15503794375)) (node (lf 13429720636300764741676) (lf 9002803816279254106120) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3342661) (lf 7674638259462424887334) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3457353) (lf 828753594928267302) (lf 155653)) (node (lf 90673421238059478307602444) (lf 8264898028930557345808) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8486430125394151096454) (lf 8265006128515753967656) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676909) (lf 8560090965708674318344) (lf 15906676909) (lf 15906676909))) (node (node (lf 43433863553039) (lf 3416479) (lf 7674728333653995716650) (lf 43433863553039)) (node (lf 4362477613) (lf 9372062961325334003728) (lf 4362477613) (lf 4362477613)) (node (lf 1071971074416623758) (lf 819750793585803310) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2040053) (lf 792726996127137804) (lf 2040053) (lf 2040053))) (node (node (lf 6510092319) (lf 105564055535646) (lf 8560145035292481929272) (lf 6510092319)) (node (lf 9076653869361651826838) (lf 105558753935384) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288921) (lf 123151745450042) (lf 6510288921) (lf 6510288921)) (node (lf 140754603131118) (lf 738668408241160206) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 57727649128457) (lf 918839888039215168) (lf 57727649128457) (lf 57727649128457)) (node (lf 96114251527134608588390430) (lf 5637619742) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 7852564517) (lf 765686706262343688) (lf 7852564517) (lf 7852564517)) (node (lf 3178789) (lf 9445498667844487168036) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617319431) (lf 3490133) (lf 8707718977986822127654) (lf 2617319431)) (node (lf 26941189316623) (lf 7084333429808762830864) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595147913) (lf 1008898681950863400) (lf 128106595147913) (lf 128106595147913)) (node (lf 140203773452495) (lf 8560145008904202862600) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1187857) (lf 864780748316999696) (lf 7674674293757002055728) (lf 1187857)) (node (lf 864788446912544936) (lf 819747494782369816) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6510223437) (lf 8265060175009817395246) (lf 6510223437) (lf 6510223437)) (node (lf 9372063017957968363702) (lf 882802288551657484) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10773096719422698307588) (lf 92369915953192) (lf 1044939574134423612) (lf 10773096719422698307588)) (node (lf 11511308769138242289688) (lf 1008919572671741976) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 6510321741) (lf 8265069192104676802624) (lf 6510321741) (lf 6510321741)) (node (lf 14167680482238152835136) (lf 6789194530728616263694) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 101716168319113) (lf 1008918479804039244) (lf 101716168319113) (lf 101716168319113)) (node (lf 4362592313) (lf 1144024264971190302) (lf 4362592313) (lf 4362592313)) (node (lf 7449927751) (lf 8559928836122088685576) (lf 7449927751) (lf 7449927751)) (node (lf 3260715) (lf 8707691955289546227748) (lf 3260715) (lf 3260715)))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 8707655929791062081578) (lf 40133852274697)) (node (lf 97318524510375) (lf 918813493921529872) (lf 97318524510375) (lf 97318524510375)) (node (lf 5302231115) (lf 7084369473998944649260) (lf 5302231115) (lf 5302231115)) (node (lf 7449944113) (lf 792711602964119564) (lf 7449944113) (lf 7449944113))) (node (node (lf 44533509398541) (lf 107213658325016) (lf 8560145030894435418160) (lf 44533509398541)) (node (lf 1466533) (lf 927836086473162776) (lf 1466533) (lf 1466533)) (node (lf 941365585509941392) (lf 7527136373262611120182) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141303956283625) (lf 1153022668266995724) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 100617059377319) (lf 1008913530458210348) (lf 1071984262045827132) (lf 100617059377319)) (node (lf 34638576115755) (lf 927833887449874462) (lf 34638576115755) (lf 34638576115755)) (node (lf 140752589619408) (lf 9371873840927309676616) (lf 140752589619408) (lf 140752589619408)) (node (lf 3482023) (lf 1098956382189092878) (lf 3482023) (lf 3482023))) (node (node (lf 90067113590792198824411146) (lf 783705503086870544) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 106115624272048) (lf 6420241649148895789096) (lf 106115624272048) (lf 106115624272048)) (node (lf 8121032745) (lf 6272640657369000624136) (lf 8121032745) (lf 8121032745)) (node (lf 3424567) (lf 9002866882067200196644) (lf 3424567) (lf 3424567)))) (node (node (node (lf 109962438189190) (lf 3482023) (lf 9002839863767970807850) (lf 109962438189190)) (node (lf 105015105872015) (lf 9150485859658302554128) (lf 105015105872015) (lf 105015105872015)) (node (lf 13960323268) (lf 9150485875051465343020) (lf 13960323268) (lf 13960323268)) (node (lf 13577380159482921353264) (lf 1044925280483049484) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 3691192343) (lf 13086916632) (lf 1044932977064640562) (lf 3691192343)) (node (lf 101717107957927) (lf 918834384642424856) (lf 101717107957927) (lf 101717107957927)) (node (lf 974871) (lf 927847081589604410) (lf 974871) (lf 974871)) (node (lf 17181868268) (lf 1044942872669356044) (lf 17181868268) (lf 17181868268))) (node (node (lf 22542605918217) (lf 1008906383028650038) (lf 8707908142365311565886) (lf 22542605918217)) (node (lf 69823350956087) (lf 819750793317302302) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892515) (lf 9372062994310682837068) (lf 1892515) (lf 1892515)) (node (lf 3244303) (lf 7010510435711887654948) (lf 3244303) (lf 3244303))) (node (node (lf 33538124898341) (lf 864770297587548176) (lf 33538124898341) (lf 33538124898341)) (node (lf 97926681115943859833552900) (lf 9371729708147047514152) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449976939) (lf 7674611221371986198536) (lf 7449976939) (lf 7449976939)) (node (lf 3350935) (lf 7010528451209908797478) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3457357) (lf 8707691956389057855526) (lf 548883)) (node (lf 130304007577765) (lf 6715389541134645952528) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259986953) (lf 7600959370658021179432) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 8707691939896383438856) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723237347941498886) (lf 3441023) (lf 9445669807928862441514) (lf 81605370723237347941498886)) (node (lf 4362477585) (lf 100059182252056) (lf 4362477585) (lf 4362477585)) (node (lf 53331750412365) (lf 864786790262194222) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523817079) (lf 855777391849848844) (lf 8523817079) (lf 8523817079))) (node (node (lf 6510092305) (lf 112163272884254) (lf 7674728341350577111096) (lf 6510092305)) (node (lf 35737953558553) (lf 918844280247222296) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101272265) (lf 7527172407557188288576) (lf 15101272265) (lf 15101272265)) (node (lf 140204243271870) (lf 8707601871202370748430) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 101716168335525) (lf 107215269298240) (lf 101716168335525) (lf 101716168335525)) (node (lf 140200551833775) (lf 900825483422728222) (lf 140200551833775) (lf 140200551833775)) (node (lf 15638241477) (lf 855758700151930888) (lf 15638241477) (lf 15638241477)) (node (lf 3309861) (lf 7010555471708161441828) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9597689991) (lf 3473751) (lf 8707800042780114944038) (lf 9597689991)) (node (lf 34637770743847) (lf 8264925050528321617936) (lf 34637770743847) (lf 34637770743847)) (node (lf 128107668906181) (lf 9371954888128416448552) (lf 128107668906181) (lf 128107668906181)) (node (lf 1144045712696983758) (lf 9445615746041636225032) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 44531361898509) (lf 918841536031588368) (lf 9002839867066505691184) (lf 44531361898509)) (node (lf 864788446778294416) (lf 918826688060915736) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 6510223377) (lf 9150512897748741242926) (lf 6510223377) (lf 6510223377)) (node (lf 66528306077753) (lf 1071953475719790604) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10773348923200854310916) (lf 1008898686447255592) (lf 1153025966801928252) (lf 10773348923200854310916)) (node (lf 106115288719529) (lf 136347495596056) (lf 106115288719529) (lf 106115288719529)) (node (lf 1040479) (lf 1116998268757901376) (lf 1040479) (lf 1040479)) (node (lf 141304358969569) (lf 9445525677347623534606) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 128105521225897) (lf 123158389325908) (lf 128105521225897) (lf 128105521225897)) (node (lf 35738222010417) (lf 1117004865827602462) (lf 35738222010417) (lf 35738222010417)) (node (lf 15638257863) (lf 6272631650169745866760) (lf 15638257863) (lf 15638257863)) (node (lf 3506477) (lf 855774093315112996) (lf 3506477) (lf 3506477)))) (node (node (node (lf 79791760533807327459983364) (lf 3309923) (lf 801734196187250730) (lf 79791760533807327459983364)) (node (lf 105015240155303) (lf 1143993478645497872) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928551710789) (lf 9371765739143089799212) (lf 59928551710789) (lf 59928551710789)) (node (lf 8657936489) (lf 1044913185854963724) (lf 8657936489) (lf 8657936489))) (node (node (lf 82209907429028706310520840) (lf 107214061027352) (lf 8560172052492199690288) (lf 82209907429028706310520840)) (node (lf 16443187365) (lf 1144008871808172056) (lf 16443187365) (lf 16443187365)) (node (lf 696403) (lf 9371810780636921724982) (lf 696403) (lf 696403)) (node (lf 141303956185273) (lf 127550328635404) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 127005875314855) (lf 878307492130979886) (lf 1099008059235991612) (lf 127005875314855)) (node (lf 35738222026797) (lf 1144006672784883742) (lf 35738222026797) (lf 35738222026797)) (node (lf 876647) (lf 9150593976835685220424) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 9445588727742406836238) (lf 3211529) (lf 3211529))) (node (node (lf 90068884532267569981440010) (lf 900799095143333904) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 140750441873584) (lf 7527046293573482151976) (lf 140750441873584) (lf 140750441873584)) (node (lf 136904835915977) (lf 747672308961034248) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227961) (lf 8707800041680603316260) (lf 3227961) (lf 3227961)))) (node (node (node (lf 2885804043) (lf 3277173) (lf 936842186350624810) (lf 2885804043)) (node (lf 7010555477762724118670) (lf 8265060158517142978576) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 129756332400836) (lf 8265060173910305767468) (lf 129756332400836) (lf 129756332400836)) (node (lf 7852679219) (lf 1153011673150554124) (lf 7852679219) (lf 7852679219))) (node (node (lf 1677910025) (lf 123158389325848) (lf 8560145031993947045938) (lf 1677910025)) (node (lf 105015777091735) (lf 1144014369366392856) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777815) (lf 1144019866924613690) (lf 1777815) (lf 1777815)) (node (lf 1999084) (lf 1071971067906097164) (lf 1999084) (lf 1999084))) (node (node (lf 57727649128487) (lf 105564055535674) (lf 9445795919713545322558) (lf 57727649128487)) (node (lf 34638576148527) (lf 1008901980485435422) (lf 34638576148527) (lf 34638576148527)) (node (lf 1990851) (lf 9372062995410194464846) (lf 1990851) (lf 1990851)) (node (lf 3424537) (lf 8781397866791225835556) (lf 3424537) (lf 3424537))) (node (node (lf 59927477723179) (lf 79170474590224) (lf 59927477723179) (lf 59927477723179)) (node (lf 125358017388738) (lf 8264961092519480180776) (lf 125358017388738) (lf 125358017388738)) (node (lf 16040960235) (lf 9002776794681489833992) (lf 16040960235) (lf 16040960235)) (node (lf 3522881) (lf 8707628905994274553894) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 872488965) (lf 3440975) (lf 936839987327369254) (lf 872488965)) (node (lf 129753983303844) (lf 7527046280379342618640) (lf 129753983303844) (lf 129753983303844)) (node (lf 57729796874249) (lf 9371846801737359360040) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927727) (lf 936823494652952584) (lf 7449927727) (lf 7449927727))) (node (node (lf 113809185431687) (lf 3211649) (lf 9445804915917683802154) (lf 113809185431687)) (node (lf 97318524526737) (lf 112155286552600) (lf 97318524526737) (lf 97318524526737)) (node (lf 5436465225) (lf 7527136368864564609070) (lf 5436465225) (lf 5436465225)) (node (lf 17114800375) (lf 1062942977795899404) (lf 17114800375) (lf 17114800375))) (node (node (lf 352291) (lf 123158389325854) (lf 8560226100085774745656) (lf 352291)) (node (lf 66524279136281) (lf 1117002666804314136) (lf 66524279136281) (lf 66524279136281)) (node (lf 778333) (lf 9150485886046581620800) (lf 778333) (lf 778333)) (node (lf 70927023808577) (lf 7674593210272011567118) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 97318121824393) (lf 1144019869408149568) (lf 97318121824393) (lf 97318121824393)) (node (lf 1144019871287656622) (lf 1008911876090232862) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15906676901) (lf 1062924286097981448) (lf 15906676901) (lf 15906676901)) (node (lf 3227943) (lf 9445525689442251440164) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10134610055) (lf 3440987) (lf 8781695105466144456742) (lf 10134610055)) (node (lf 61027123585067) (lf 7084369458605781860368) (lf 61027123585067) (lf 61027123585067)) (node (lf 119311039013001) (lf 7379481350381815316524) (lf 119311039013001) (lf 119311039013001)) (node (lf 1144045712428351662) (lf 9002947931467330224136) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 3288473615) (lf 1008885487810928656) (lf 936845484885508144) (lf 3288473615)) (node (lf 11289920815357227327522) (lf 1116985074618007576) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 123709085573321) (lf 9150593962542034059310) (lf 123709085573321) (lf 123709085573321)) (node (lf 113643749955258445950812216) (lf 855781789896425484) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1026915284316102818) (lf 94561892663331) (lf 1071964470836232252) (lf 1026915284316102818)) (node (lf 16711688377) (lf 1144050653250650136) (lf 16711688377) (lf 16711688377)) (node (lf 8657838173) (lf 9372062987713613070400) (lf 8657838173) (lf 8657838173)) (node (lf 17248821441) (lf 8707691943194918322190) (lf 17248821441) (lf 17248821441))) (node (node (lf 8560118009301034123428) (lf 1144037459110920227) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8657575997) (lf 1117005965339246622) (lf 8657575997) (lf 8657575997)) (node (lf 16040911015) (lf 738665109706276872) (lf 16040911015) (lf 16040911015)) (node (lf 3211569) (lf 1062939679261163556) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79791760605869320014209028) (lf 3342697) (lf 9445534699940041080874) (lf 79791760605869320014209028)) (node (lf 131404458762415) (lf 864770298930003984) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535388872717) (lf 7527136367765052981292) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315529777) (lf 765702099425329164) (lf 7315529777) (lf 7315529777))) (node (node (lf 114910844559497) (lf 105564055535640) (lf 8707908134668730171440) (lf 114910844559497)) (node (lf 1499191) (lf 918829986595848216) (lf 1499191) (lf 1499191)) (node (lf 12544308436063486623812) (lf 8265069186607118663734) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 9445854497302812360888) (lf 140746078781452) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6715398561535624495238) (lf 1008901984982138926) (lf 7674728344649111994430) (lf 6715398561535624495238)) (node (lf 173727132655660) (lf 864785690750451742) (lf 173727132655660) (lf 173727132655660)) (node (lf 1892581) (lf 8265069198701746569292) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 8781587005880947834894) (lf 3326217) (lf 3326217))) (node (node (lf 1053937981860438178) (lf 1008885487810838544) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1614019) (lf 9371720700947792756776) (lf 1614019) (lf 1614019)) (node (lf 128108474212521) (lf 8707610875103090622472) (lf 128108474212521) (lf 128108474212521)) (node (lf 3178813) (lf 8781695104366632828964) (lf 3178813) (lf 3178813)))) (node (node (node (lf 9887797105876965343236) (lf 3408249) (lf 1098971775351881770) (lf 9887797105876965343236)) (node (lf 8781505959233624260750) (lf 8265069165716397735952) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100948774286038799349235726) (lf 9150512896649229615148) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 135256306770098) (lf 91263491948556) (lf 135256306770098) (lf 135256306770098))) (node (node (lf 2080563215) (lf 92369915805726) (lf 882806686598266936) (lf 2080563215)) (node (lf 105015642841255) (lf 113254932627480) (lf 105015642841255) (lf 105015642841255)) (node (lf 135254427353238) (lf 1117002666804314170) (lf 135254427353238) (lf 135254427353238)) (node (lf 115457138711704186634616894) (lf 1153049056546455564) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 31339370061861) (lf 123151745310778) (lf 9445777908613570691140) (lf 31339370061861)) (node (lf 69823216705583) (lf 864791188308672542) (lf 69823216705583) (lf 69823216705583)) (node (lf 7315726437) (lf 9372063005305799114848) (lf 7315726437) (lf 7315726437)) (node (lf 3359007) (lf 6789167521225479897124) (lf 3359007) (lf 3359007))) (node (node (lf 59926672416805) (lf 6346436645261274316816) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302181895) (lf 900812289283145768) (lf 5302181895) (lf 5302181895)) (node (lf 7315742797) (lf 7010555456314998652936) (lf 7315742797) (lf 7315742797)) (node (lf 3227973) (lf 792724797909237798) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 4630618117) (lf 3375445) (lf 1098969576328626214) (lf 4630618117)) (node (lf 34637904994347) (lf 9150359758868735950864) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912455614661) (lf 9371864816135868874792) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826438094895) (lf 1098953083654209544) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 113259362508934) (lf 107212047630352) (lf 8560090987698906873904) (lf 113259362508934)) (node (lf 106114751766697) (lf 136347495153688) (lf 106114751766697) (lf 106114751766697)) (node (lf 5436465169) (lf 9371810776238875213870) (lf 5436465169) (lf 5436465169)) (node (lf 16577880247) (lf 801737494051029004) (lf 16577880247) (lf 16577880247))) (node (node (lf 1400995) (lf 878296496611885096) (lf 9445777902016500924472) (lf 1400995)) (node (lf 66524279021593) (lf 1008918473160097816) (lf 66524279021593) (lf 66524279021593)) (node (lf 1007699) (lf 8265060184905422045248) (lf 1007699) (lf 1007699)) (node (lf 8658034785) (lf 765690006005432334) (lf 8658034785) (lf 8658034785))) (node (node (lf 128104447402121) (lf 1008916280780783688) (lf 128104447402121) (lf 128104447402121)) (node (lf 35738356260913) (lf 927851479636181022) (lf 35738356260913) (lf 35738356260913)) (node (lf 1892455) (lf 6493893499862860808200) (lf 1892455) (lf 1892455)) (node (lf 3457321) (lf 828752495416639524) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 792726996932493354) (lf 13356032135)) (node (lf 61026049777679) (lf 9150404794865009737744) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560226109437932765320) (lf 8264925065921484406828) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976913) (lf 9445777875628221857800) (lf 7449976913) (lf 7449976913))) (node (node (lf 26939175837705) (lf 1116999919636250640) (lf 1098975073886765104) (lf 26939175837705)) (node (lf 133053122240674) (lf 94561892663320) (lf 133053122240674) (lf 133053122240674)) (node (lf 114912724066449) (lf 1008906378532044854) (lf 114912724066449) (lf 114912724066449)) (node (lf 136905775554793) (lf 936849882931986444) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 88859811120685952419553314) (lf 864785697394393132) (lf 1062963868517138492) (lf 88859811120685952419553314)) (node (lf 34638710399027) (lf 92362869375006) (lf 34638710399027) (lf 34638710399027)) (node (lf 140752589619408) (lf 9150503904843137646664) (lf 140752589619408) (lf 140752589619408)) (node (lf 3219847) (lf 936826793187835918) (lf 3219847) (lf 3219847))) (node (node (lf 8560118009301034107016) (lf 1144050657881211000) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115691389105) (lf 139646433132574) (lf 106115691389105) (lf 106115691389105)) (node (lf 1908841) (lf 8560027915313891016712) (lf 1908841) (lf 1908841)) (node (lf 3195187) (lf 7674701308757696561188) (lf 3195187) (lf 3195187)))) (node (node (node (lf 110512261177481) (lf 3375473) (lf 7674674290458467172394) (lf 110512261177481)) (node (lf 131403384971431) (lf 7527172381168909221904) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947140) (lf 9150449846254446313516) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8657707057) (lf 90163980304396) (lf 8657707057) (lf 8657707057))) (node (node (lf 114361021636750) (lf 109964249595928) (lf 9445795912016963928112) (lf 114361021636750)) (node (lf 34638307680295) (lf 1116988373152940056) (lf 34638307680295) (lf 34638307680295)) (node (lf 729111) (lf 9371954895824997842998) (lf 729111) (lf 729111)) (node (lf 9445854496202495295672) (lf 1062953972912341004) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 8486322024707295297670) (lf 100066497347638) (lf 8560226103384309628990) (lf 8486322024707295297670)) (node (lf 35738356244511) (lf 94563637493790) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876131) (lf 1117004865827668044) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 6494001601647080685604) (lf 3293453) (lf 3293453))) (node (node (lf 26941055131685) (lf 774698303697960976) (lf 26941055131685) (lf 26941055131685)) (node (lf 55531042086981) (lf 7379481348182792060968) (lf 55531042086981) (lf 55531042086981)) (node (lf 1049465172316979368) (lf 6789167505832317108232) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3309885) (lf 9445795905419894161444) (lf 3309885) (lf 3309885)))) (node (node (node (lf 9887797121270329483268) (lf 3506553) (lf 8707718980185845383210) (lf 9887797121270329483268)) (node (lf 3288719401) (lf 1116971880478834704) (lf 3288719401) (lf 3288719401)) (node (lf 131405666967695) (lf 1144008871808499756) (lf 131405666967695) (lf 131405666967695)) (node (lf 1675405039932162148) (lf 1044926379994693644) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 4362330137) (lf 107214061027358) (lf 1071957873766400056) (lf 4362330137)) (node (lf 7010591510958326464662) (lf 139646432919576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901717) (lf 1117004865827602490) (lf 8120901717) (lf 8120901717)) (node (lf 141304358953199) (lf 1153055653616320524) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 57728185999397) (lf 900825483422728227) (lf 9445777915210640457808) (lf 57728185999397)) (node (lf 69823216672799) (lf 105557411708958) (lf 69823216672799) (lf 69823216672799)) (node (lf 7852630117) (lf 1153049056546455635) (lf 7852630117) (lf 7852630117)) (node (lf 3490079) (lf 7674611236765148987428) (lf 3490079) (lf 3490079))) (node (node (lf 33538124849165) (lf 7084306408210998558736) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490512007) (lf 7379562412976084877352) (lf 13490512007) (lf 13490512007)) (node (lf 15906726093) (lf 9445525674049088651272) (lf 15906726093) (lf 15906726093)) (node (lf 3293511) (lf 8560081975002093977638) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90119) (lf 3490121) (lf 7010591501604692099110) (lf 90119)) (node (lf 97318390292645) (lf 9150341744470226436112) (lf 97318390292645) (lf 97318390292645)) (node (lf 1646665) (lf 9150449844055423057960) (lf 1646665) (lf 1646665)) (node (lf 130307497500845) (lf 828737102253850632) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 43433863667727) (lf 3359103) (lf 8560172049193664806954) (lf 43433863667727)) (node (lf 3288702993) (lf 92361661333528) (lf 3288702993) (lf 3288702993)) (node (lf 130855776862350) (lf 7084369475098456277038) (lf 130855776862350) (lf 130855776862350)) (node (lf 16712114405) (lf 801734195516096524) (lf 16712114405) (lf 16712114405))) (node (node (lf 4362280977) (lf 107215269134366) (lf 8707718987882426777656) (lf 4362280977)) (node (lf 9076653868811560468630) (lf 1008911876090232856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901705) (lf 1117015860944044090) (lf 8120901705) (lf 8120901705)) (node (lf 140754603131070) (lf 7010501416418004992014) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 57728185999369) (lf 918841539252813888) (lf 57728185999369) (lf 57728185999369)) (node (lf 106115691372719) (lf 123151745237022) (lf 106115691372719) (lf 106115691372719)) (node (lf 6778560549) (lf 792708304429219848) (lf 6778560549) (lf 6778560549)) (node (lf 3195173) (lf 6567833613938326896676) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617368583) (lf 3539285) (lf 8781505954281794551846) (lf 2617368583)) (node (lf 61026184060967) (lf 7379481334988652527632) (lf 61026184060967) (lf 61026184060967)) (node (lf 119311039013061) (lf 1116985074618368040) (lf 119311039013061) (lf 119311039013061)) (node (lf 140203773452463) (lf 8781505937789120135176) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9346855575561) (lf 878307490117713936) (lf 8560118009296671146032) (lf 9346855575561)) (node (lf 797232803100295312) (lf 92362869375000) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5436448785) (lf 9150503890549486485550) (lf 5436448785) (lf 5436448785)) (node (lf 2039929) (lf 936845484885409804) (lf 2039929) (lf 2039929))) (node (node (lf 10773348923201055662114) (lf 107213658472488) (lf 1062953972912341052) (lf 10773348923201055662114)) (node (lf 12953526455) (lf 1117005965339246616) (lf 12953526455) (lf 12953526455)) (node (lf 6241820749) (lf 9150512907644345892928) (lf 6241820749) (lf 6241820749)) (node (lf 17249067257) (lf 792711603769704462) (lf 17249067257) (lf 17249067257))) (node (node (lf 128105521160357) (lf 1117004870861127756) (lf 128105521160357) (lf 128105521160357)) (node (lf 70922862583865) (lf 927853678659469342) (lf 70922862583865) (lf 70922862583865)) (node (lf 7449927719) (lf 8781289765007005958152) (lf 7449927719) (lf 7449927719)) (node (lf 3309867) (lf 8781478931584518651940) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40134926016521) (lf 3162467) (lf 8781442906086034505770) (lf 40134926016521)) (node (lf 105015240155307) (lf 79170474819600) (lf 105015240155307) (lf 105015240155307)) (node (lf 7181279307) (lf 7527091331768779194412) (lf 7181279307) (lf 7181279307)) (node (lf 8657952849) (lf 78069352218636) (lf 8657952849) (lf 8657952849))) (node (node (lf 3288473609) (lf 94568939094040) (lf 8707718983484380266544) (lf 3288473609)) (node (lf 16443138213) (lf 94563637493784) (lf 16443138213) (lf 16443138213)) (node (lf 1008921229322190992) (lf 864791189650931766) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303956283577) (lf 104457765879820) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 96218610196615) (lf 1116987276527599660) (lf 1099005860212703292) (lf 96218610196615)) (node (lf 11585104751533025091634) (lf 92364614205470) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 843877) (lf 1008916274136907848) (lf 843877) (lf 843877)) (node (lf 3514795) (lf 1152999578522845198) (lf 3514795) (lf 3514795))) (node (node (lf 90068884532267570048622626) (lf 819734300642705424) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1153027620231119024) (lf 774711498777133096) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047028777) (lf 6494001586253917896712) (lf 7047028777) (lf 7047028777)) (node (lf 3506487) (lf 9445588739837034741796) (lf 3506487) (lf 3506487)))) (node (node (node (lf 109962438246537) (lf 3506545) (lf 9445561721537805353002) (lf 109962438246537)) (node (lf 131404458746023) (lf 9371846788543219826704) (lf 131404458746023) (lf 131404458746023)) (node (lf 129756332400836) (lf 9371846803936382615596) (lf 129756332400836) (lf 129756332400836)) (node (lf 13577380159482652917808) (lf 1062939679260966924) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 3691241495) (lf 123151745048600) (lf 1062947375842558002) (lf 3691241495)) (node (lf 101717107957911) (lf 100061195714584) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038938879508502) (lf 105558753935418) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17181868268) (lf 1153029265336860684) (lf 17181868268) (lf 17181868268))) (node (node (lf 57727112241189) (lf 1008913531129298998) (lf 8781695118660283990078) (lf 57727112241189)) (node (lf 35738356146207) (lf 95661404307486) (lf 35738356146207) (lf 35738356146207)) (node (lf 1990891) (lf 1117005965339295822) (lf 1990891) (lf 1990891)) (node (lf 3293455) (lf 7674593222366639472676) (lf 3293455) (lf 3293455))) (node (node (lf 24741897609229) (lf 900799095143383056) (lf 24741897609229) (lf 24741897609229)) (node (lf 112163609419970) (lf 819747495050919976) (lf 112163609419970) (lf 112163609419970)) (node (lf 7315742763) (lf 8560054936911655288840) (lf 7315742763) (lf 7315742763)) (node (lf 3375425) (lf 7231889380094826070054) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3490125) (lf 9445561719338782097446) (lf 1335431)) (node (lf 96768634470564) (lf 774698304637599760) (lf 96768634470564) (lf 96768634470564)) (node (lf 57729796874309) (lf 900812290088566824) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960527) (lf 9445561702846107680776) (lf 7449960527) (lf 7449960527))) (node (node (lf 81605370723245044590043146) (lf 3473791) (lf 8707908131370195288106) (lf 81605370723245044590043146)) (node (lf 91880723694654925561987088) (lf 3892559896) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5436465229) (lf 1008901980485533742) (lf 5436465229) (lf 5436465229)) (node (lf 8121147447) (lf 882798990016725004) (lf 8121147447) (lf 8121147447))) (node (node (lf 1297089473536000016) (lf 113262784528414) (lf 8560172056890246201400) (lf 1297089473536000016)) (node (lf 66524816023607) (lf 927851479636181016) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711950553) (lf 7600959383852160712768) (lf 16711950553) (lf 16711950553)) (node (lf 2105473) (lf 8781388847497343172622) (lf 2105473) (lf 2105473))) (node (node (lf 92919941079177) (lf 1008911880586788928) (lf 92919941079177) (lf 92919941079177)) (node (lf 105565935550638) (lf 918839882200645662) (lf 105565935550638) (lf 105565935550638)) (node (lf 15638241445) (lf 882780298318807048) (lf 15638241445) (lf 15638241445)) (node (lf 3326245) (lf 8560081973902582349860) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134560903) (lf 3490135) (lf 8781587019075087368230) (lf 10134560903)) (node (lf 25841409253391) (lf 9150368766067990708240) (lf 25841409253391) (lf 25841409253391)) (node (lf 119310502109321) (lf 9372062974519473537064) (lf 119310502109321) (lf 119310502109321)) (node (lf 1144045712696983726) (lf 8560226073697495678984) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1140973577) (lf 927848735286345744) (lf 9445561724836340236336) (lf 1140973577)) (node (lf 1466419) (lf 927833887449874456) (lf 1466419) (lf 1466419)) (node (lf 114912858317001) (lf 1008901980485746734) (lf 114912858317001) (lf 114912858317001)) (node (lf 70926621024313) (lf 1098975073886666764) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 11611218085) (lf 1008913530189774888) (lf 936856480001851452) (lf 11611218085)) (node (lf 136902151184567) (lf 139646433132568) (lf 136902151184567) (lf 136902151184567)) (node (lf 778271) (lf 1144019866924777536) (lf 778271) (lf 778271)) (node (lf 141304358772929) (lf 6789203537927871021070) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 128104984289417) (lf 139651063988308) (lf 128104984289417) (lf 128104984289417)) (node (lf 4362575929) (lf 1144026463994478622) (lf 4362575929) (lf 4362575929)) (node (lf 15638257831) (lf 6493992579054663139336) (lf 15638257831) (lf 15638257831)) (node (lf 3457327) (lf 882795691481989156) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79791760605864921497911300) (lf 3342691) (lf 7010564482205951082538) (lf 79791760605864921497911300)) (node (lf 97318524477583) (lf 7379562399781945344016) (lf 97318524477583) (lf 97318524477583)) (node (lf 42336231399437) (lf 1008900880973905964) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315726417) (lf 1062927584632881164) (lf 7315726417) (lf 7315726417))) (node (node (lf 97316511015049) (lf 100066497314840) (lf 8560226095687728234544) (lf 97316511015049)) (node (lf 2007225) (lf 95661404307480) (lf 2007225) (lf 2007225)) (node (lf 102762974726248130400632900) (lf 8265060179407863906358) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303956054201) (lf 129749620326412) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 100617059360903) (lf 900827139535339566) (lf 1153051255569743932) (lf 100617059360903)) (node (lf 1423172670715281452) (lf 783720896249823262) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 942183) (lf 9371954905720602493000) (lf 942183) (lf 942183)) (node (lf 3227913) (lf 8560172033800502018062) (lf 3227913) (lf 3227913))) (node (node (lf 129204361732267) (lf 918813493921251344) (lf 129204361732267) (lf 129204361732267)) (node (lf 565315) (lf 774711500521963560) (lf 565315) (lf 565315)) (node (lf 136904835915945) (lf 7010510420318724866056) (lf 136904835915945) (lf 136904835915945)) (node (lf 3277113) (lf 8781587017975575740452) (lf 3277113) (lf 3277113)))) (node (node (node (lf 24740152582155) (lf 3342709) (lf 1044928579018129450) (lf 24740152582155)) (node (lf 8781505959783715651750) (lf 9150503874056812068880) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1695823) (lf 9150503889449974857772) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 765703198936973324) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759301641) (lf 136350381572120) (lf 9445588747533616136242) (lf 31337759301641)) (node (lf 135802505339063) (lf 105557411708952) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023623) (lf 918844280247222330) (lf 2023623) (lf 2023623)) (node (lf 2089087) (lf 1153035862406725644) (lf 2089087) (lf 2089087))) (node (node (lf 31338833174537) (lf 107215269134394) (lf 9445804926912800079934) (lf 31338833174537)) (node (lf 34638576148511) (lf 1116988373152940062) (lf 34638576148511) (lf 34638576148511)) (node (lf 1597603) (lf 1117015860944044116) (lf 1597603) (lf 1597603)) (node (lf 3473689) (lf 9445480653445977653284) (lf 3473689) (lf 3473689))) (node (node (lf 59926403964941) (lf 1008885487810887696) (lf 59926403964941) (lf 59926403964941)) (node (lf 1630279) (lf 9150404808059149271080) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 9445498652451324379144) (lf 15906726059) (lf 15906726059)) (node (lf 3547567) (lf 9002776811174164250662) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 2483101701) (lf 3457359) (lf 1044926379994873894) (lf 2483101701)) (node (lf 129754184655012) (lf 7600833256674315042832) (lf 129754184655012) (lf 129754184655012)) (node (lf 99135754527527676485877828) (lf 7600977385056530694184) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8523735119) (lf 1044909887320457224) (lf 8523735119) (lf 8523735119))) (node (node (lf 113811198713999) (lf 89619861536784) (lf 9445831937515448074282) (lf 113811198713999)) (node (lf 106114751783081) (lf 113254932398104) (lf 106114751783081) (lf 106114751783081)) (node (lf 44535523123217) (lf 7600923345159537033262) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712130791) (lf 1071950177184858124) (lf 16712130791) (lf 16712130791))) (node (node (lf 417827) (lf 136350381572126) (lf 8707800052675719594040) (lf 417827)) (node (lf 35737953443865) (lf 1144024264971190296) (lf 35737953443865) (lf 35737953443865)) (node (lf 761931) (lf 9371846814931498893376) (lf 761931) (lf 761931)) (node (lf 8658083937) (lf 8707610878401625505806) (lf 8658083937) (lf 8658083937))) (node (node (lf 128104984289447) (lf 1144021520621748288) (lf 128104984289447) (lf 128104984289447)) (node (lf 139650796011694) (lf 1116998268757737502) (lf 139650796011694) (lf 139650796011694)) (node (lf 16443547845) (lf 1098953083653816328) (lf 16443547845) (lf 16443547845)) (node (lf 3260711) (lf 801730897652367396) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 9445777892120896274470) (lf 11208351879)) (node (lf 61026049810447) (lf 7527091316375616405520) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107132035209) (lf 7527055302971760164908) (lf 128107132035209) (lf 128107132035209)) (node (lf 9372022478413690945710) (lf 9445669789237164769288) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5435957263) (lf 1008895936393117712) (lf 1044931877553012784) (lf 5435957263)) (node (lf 11289920813158002606098) (lf 1144006672784883736) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 114912858284177) (lf 9371954891426951331886) (lf 114912858284177) (lf 114912858284177)) (node (lf 113643491687329514818043960) (lf 101159096745996) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1368103) (lf 94568939208748) (lf 1098986069003108412) (lf 1368103)) (node (lf 16711622825) (lf 774711497837576222) (lf 16711622825) (lf 16711622825)) (node (lf 8657838161) (lf 7600977402648716738632) (lf 8657838161) (lf 8657838161)) (node (lf 141303956119745) (lf 9445561706144642564110) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 8560081976655523119240) (lf 1144037461594194016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 4362543153) (lf 1144027563506122782) (lf 4362543153) (lf 4362543153)) (node (lf 16577781927) (lf 7010501413119470108680) (lf 16577781927) (lf 16577781927)) (node (lf 3244337) (lf 1071946878650122276) (lf 3244337) (lf 3244337)))) (node (node (node (lf 92918464454791) (lf 3260781) (lf 828755793951522858) (lf 92918464454791)) (node (lf 131403519221903) (lf 8265006115321614434320) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928820162573) (lf 7600923344060025405484) (lf 59928820162573) (lf 59928820162573)) (node (lf 8657903697) (lf 792723697592205324) (lf 8657903697) (lf 8657903697))) (node (node (lf 96766755192968) (lf 105557613084696) (lf 9003056039848619868208) (lf 96766755192968)) (node (lf 34638441930803) (lf 927837185984806936) (lf 34638441930803) (lf 34638441930803)) (node (lf 778329) (lf 1008906378532257846) (lf 778329) (lf 778329)) (node (lf 9445854497302812229816) (lf 882809985133166604) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8486322024707362447522) (lf 1008913530592428078) (lf 8560172060188781084734) (lf 8486322024707362447522)) (node (lf 1564735) (lf 900814488306286622) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 9150512914241415659596) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 8781695092272004923406) (lf 3178765) (lf 3178765))) (node (node (lf 128654404575394) (lf 1116971880478343184) (lf 128654404575394) (lf 128654404575394)) (node (lf 1630403) (lf 6715398561528040243240) (lf 1630403) (lf 1630403)) (node (lf 136904835670185) (lf 8781397851398063046664) (lf 136904835670185) (lf 136904835670185)) (node (lf 3195197) (lf 9003056033251550101540) (lf 3195197) (lf 3195197)))) (node (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 1153014971685634090) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 9150512881256066826256) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465358) (lf 9371873825534146887724) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007157) (lf 855775192826560524) (lf 2007157) (lf 2007157))) (node (node (lf 4228112399) (lf 107213658325022) (lf 936849882932019256) (lf 4228112399)) (node (lf 105015642841239) (lf 5637619736) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 1144024264971190330) (lf 1777753) (lf 1777753)) (node (lf 115457138711704186097745982) (lf 1071986461069115404) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 26940786647049) (lf 123158389325882) (lf 9445795923012080205892) (lf 26940786647049)) (node (lf 69823216705567) (lf 1008906378532012062) (lf 69823216705567) (lf 69823216705567)) (node (lf 7852597349) (lf 765702102176841764) (lf 7852597349) (lf 7852597349)) (node (lf 3408159) (lf 765702100633337892) (lf 3408159) (lf 3408159))) (node (node (lf 33538393350157) (lf 6420223621556246741008) (lf 33538393350157) (lf 33538393350157)) (node (lf 98531217785703672605851654) (lf 1008898681950650408) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693613) (lf 7674638242969750470664) (lf 7315693613) (lf 7315693613)) (node (lf 3260741) (lf 7010555472807673069606) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 4630814725) (lf 3391829) (lf 1153012772662378534) (lf 4630814725)) (node (lf 26941189349391) (lf 9371720687753653223440) (lf 26941189349391) (lf 26941189349391)) (node (lf 128106595147973) (lf 8265069178910537269288) (lf 128106595147973) (lf 128106595147973)) (node (lf 110621361574202983892762670) (lf 1152996279987961864) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 927837190414786694) (lf 878294295977984016) (lf 828759092486406192) (lf 927837190414786694)) (node (lf 97318390276241) (lf 139646432690200) (lf 97318390276241) (lf 97318390276241)) (node (lf 53331750395977) (lf 9150485876150976970798) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783975) (lf 828759092217905164) (lf 17114783975) (lf 17114783975))) (node (node (lf 1466531) (lf 783718705078321192) (lf 9445795916415010439224) (lf 1466531)) (node (lf 11511056563710617518104) (lf 1117004865827602456) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1007691) (lf 9150503900445091135552) (lf 1007691) (lf 1007691)) (node (lf 8658034753) (lf 7674611224670521081870) (lf 8658034753) (lf 8658034753))) (node (node (lf 101716705222821) (lf 1144024269602144328) (lf 101716705222821) (lf 101716705222821)) (node (lf 4362592317) (lf 109956800512030) (lf 4362592317) (lf 4362592317)) (node (lf 7449944167) (lf 639585917903945736) (lf 7449944167) (lf 7449944167)) (node (lf 3162411) (lf 7010591500505180471332) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7305658333200028598407) (lf 3440993) (lf 7010555475006696325162) (lf 7305658333200028598407)) (node (lf 61027123585039) (lf 9371765723749927010320) (lf 61027123585039) (lf 61027123585039)) (node (lf 8560262138234951729288) (lf 9150368781461153497132) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449976881) (lf 9445804897225986129928) (lf 7449976881) (lf 7449976881))) (node (node (lf 44531361882121) (lf 1144021517400522768) (lf 1153018270220517424) (lf 44531361882121)) (node (lf 12416606373) (lf 864785690750451736) (lf 12416606373) (lf 12416606373)) (node (lf 123709085556881) (lf 1116992771199549494) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303956300009) (lf 1044936275599491084) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 88859811084653856798556166) (lf 878307491996762156) (lf 1071971067906097212) (lf 88859811084653856798556166)) (node (lf 34638710399019) (lf 864783491727163422) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101264080) (lf 9371864833728054919240) (lf 15101264080) (lf 15101264080)) (node (lf 3252619) (lf 1044913185855340558) (lf 3252619) (lf 3252619))) (node (node (lf 1400875) (lf 79166850662416) (lf 1400875) (lf 1400875)) (node (lf 141300197744825) (lf 1117015860944044062) (lf 141300197744825) (lf 141300197744825)) (node (lf 8121032807) (lf 8707601867903835865096) (lf 8121032807) (lf 8121032807)) (node (lf 3227955) (lf 8560145024297365651492) (lf 3227955) (lf 3227955)))) (node (node (node (lf 92368641532038) (lf 3408241) (lf 8560118005998136262698) (lf 92368641532038)) (node (lf 105015105904783) (lf 7600959357463881646096) (lf 105015105904783) (lf 105015105904783)) (node (lf 100344827939109294114947084) (lf 9371810775139363586092) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577380159482921549904) (lf 855774093314916364) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 936845489248256136) (lf 112161125400600) (lf 828760191998033970) (lf 936845489248256136)) (node (lf 93696104730989123407855638) (lf 1144009971319816216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 680007) (lf 9372062982216054931510) (lf 680007) (lf 680007)) (node (lf 8523833451) (lf 1071961172301299724) (lf 8523833451) (lf 8523833451))) (node (node (lf 1384489) (lf 107214597996598) (lf 8707800055974254477374) (lf 1384489)) (node (lf 69823350956091) (lf 1008900880973791262) (lf 69823350956091) (lf 69823350956091)) (node (lf 1925351) (lf 1144026463994544204) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 6567788577942053109796) (lf 3326221) (lf 3326221))) (node (node (lf 33538393350187) (lf 783705503086919696) (lf 33538393350187) (lf 33538393350187)) (node (lf 46734412128261) (lf 7600842277067709333544) (lf 46734412128261) (lf 46734412128261)) (node (lf 1117020816129196200) (lf 765686707470549000) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3326269) (lf 6494019617145101828134) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1171471) (lf 3539321) (lf 8781505956480817807402) (lf 1171471)) (node (lf 4362477615) (lf 1143993478645710864) (lf 4362477615) (lf 4362477615)) (node (lf 130855844044998) (lf 9150593961442522431532) (lf 130855844044998) (lf 130855844044998)) (node (lf 16712114419) (lf 1062940778772611084) (lf 16712114419) (lf 16712114419))) (node (node (lf 6509813785) (lf 100066497314846) (lf 1098979471933276216) (lf 6509813785)) (node (lf 9076653869361651925158) (lf 900825483422728216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385241) (lf 1144026463994478650) (lf 5973385241) (lf 5973385241)) (node (lf 141304358953151) (lf 6125057700878335901710) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 57727112224777) (lf 900825489529700416) (lf 9445795929609149972560) (lf 57727112224777)) (node (lf 69823216607263) (lf 109955995090974) (lf 69823216607263) (lf 69823216607263)) (node (lf 7315693637) (lf 639585914816921608) (lf 7315693637) (lf 7315693637)) (node (lf 3211553) (lf 8560054952304818077732) (lf 3211553) (lf 3211553))) (node (node (lf 59927477723173) (lf 7379454313390888255504) (lf 59927477723173) (lf 59927477723173)) (node (lf 15503843527) (lf 7527136365566029725736) (lf 15503843527) (lf 15503843527)) (node (lf 15906726061) (lf 801715504489578504) (lf 15906726061) (lf 15906726061)) (node (lf 3375433) (lf 8781442903887011250214) (lf 3375433) (lf 3375433)))))))
set_option maxRecDepth 524288 in
private def p41793 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x382491991bd1bca045490c815f1bee0eb400481c7039247e4003806d1c4604ec6d1826b0f221cec3d987c9169e0a3c923c0fb063d002615b92450afa374491991bd1bca04540af87a10e7a1e4c09d800700120b147015245a4660adc8de8e090afa06ec2a68dd10b4e38cc08c82d91c0638546fb83ad05b6388c16a8de5022a486415e8567248a1cec3cf81c900da368c13585fb079a30ca922ce091c2a1f5415b8df7075a48641aa52439c6609ac6d14009a4660adc8de8dd11bca045490c857d02be15342a785a3039238bc3d087a3034e1cf439f8e090f261efc16c8009027549064448872a47f1e8c90791cea47b17a4719523b871218ba91cc5670c5d1d1e9198de5056e37dc15f8e150e8e380a91bc73d0eb201ca91ac0ab051d48ce15b9233246a17c48c45235a46204640eb5233a46204642f781d6a46304bc2be45fb8b5217ea917c11305b20ad2901c21910d6009c7119203027d48b63c888810f660a3a915c6451c6548a643887d8a44f044c10c813d027e0b740138e2304be368a90cc2b7242f37dc70a81f71b21480e2d382611c6521ae10c811305b604f409d85a7004e38cc1318da290af02d46d1457d823215f40ed81350afa0adc6fb85951c6207ec6c847bb91021eea3b9c33f069d1d263a487728afb15f41658e088afb38542be82b71bee0eb490c820b1bca485c08a82c52406380a3fbc73b0faa0d3a3a0c03909e90fb61ea83ec8ca700f427a457d8fee0f5490c81330afa11241f645fb8e0218ba2bec2b71bee38541d686531c6a38c490c81330afa0d543ec87db0e7e1d0443588570bf6154491347f7856e37dc3298e351c624864099857d1b2238a41e7801d08b60b14701866d0fee0f842038651231238bc436c5a90bb91fde3298e351c6215f415b8df70fee1d0443692278cfa19448c486a71c5e48962d485daa43b216443652038682480c8f9d1f306a1486615b8df7023204d42c785951c5e19447184653a432166415b921d0416194a911c03702b1488644187b4a43f16bc717521d8b32486e08c8134a4330adc6fb8de5022a485c16682c71c12380c70a8d91075a0d048fa52179bca0adc6fb91bd043e485c01b8da2a42f379415b8df7023208648de822102b216d471951d7a3ae072290ac5530f26220c424521391021e42329ce311bee194432991891c5e38dc908c5a90d8a176a03bc0c100ed483e39f8794909f154c3a1884ea41b179c0e3520b8cb218bc3808e36a4070adc9018df6a4131e4444087b2a40f15c400981530ae2004c351920581d20c12901cd9100d607840e252018bda38c28ffc79323fb220c3d051fb8316046412281350aae07528fcc33f1c2947de1168de5043208ec8e951f580d607ac1a781c523e7110c3ea51f186421eec44087c8a3df110c3ab51ed87aa166c1f451e587aa166c1f5444391021e7a15bd1e50232110c7188595026a068c16282d11c5e380c71a8577056d47ae3c991e391061ef2221c4431b210ade336811705960adc7044443a3c637948f282cb1c120b141688e151c0638d410181170cda15f48f591dd056f057c0c581a31ba238bc16c86ad0cfa21a439d87910f76110c004c009056d47ae71a8e030be647941658e09023238a4236845b23d604d40c581a31ba238bc16c86ad188e31bc34c830309da1b628f5d1e50596382408c85570b1e04c47178bcd02e237448f4c24503a9478e03581ef23c638528f3c4ed060947961068e311c2a36441038de500d6076c8f1475d90721d728f1c5e7022a0b2c16282d11c12380c71a83410afa19b40e5879f0f461cec39f87d510d21efc1a8867d061e0ad28ebd1d70f3d47863ad87f590e21fd28ebc73b23ad477e03581ef00f5477608c859b0269476e0358d90a3b321c43c451d78eae01ea8eac73f1096154a8e9ce3323a317c40ea51cf822a009c117813e8eeb22243ba51c98b52176252fca5f095612848e44a5fa39e47242478a5ea39f129c24e8d36a39b0c64187831b1549472e189831d15c10ec670a8e37076238228e4ca69092a29728e3c0250b4604fa8e2c9cd149e03f44f351c397a6171c6324deb86660f326cdc5ef03b130c66188d9b1b4e08cc6f54d9b847e08d46cd4c319bc2368411b8e26900b21dc43c87e88e8f077c1a08c308bc317845a085c517451d1643d887d0e8a1d1c40287710832138c07951c190f646fe4328804a37b37446fb821b1bc946ee28684c10a7d17862e385c31695177e2f085550bbd46e60b681611b7946de2588480a36b044c08881151eb510b612e91b2883f10b420f84f4a36717c431851b1857a159c0ec51afa35e08bc1129040a35f3fe410f8fe68887168c0a0443d888613a421e51ad87aa165c1f651ab8dfe1ce28d4c21901022a2c0428a96a34f20f48d2c885103d20663a38818a3470fe42578480a3430fe4242519f897614f28cecdc71be205c46fc46358be20762319c6350abe18ca8cdc6a107254666134815ca32f162c2ec51958bfa464e3018570a32317fc3028570a31f142c18a86b4a31b190c31e9142a317462c8c68bbf02022a028c6c105021a27c28c5cb971a62040c52c45158a2a2e5c69880ff161114568c58bbf01fa2cc226bc4cd09ae1454269518b8216041454e51899c6638c431f8df6a30f045411a833f038d461608881289cc3398400d80171b1d398673080151b71) (q (ReplayFast.packedGroup 6 0x49ac6e88e2f1bca487c6d1823300da38541cd924f067e2af40e283110f42220c3f19260978f388c17c92871bca3854927833f178d4a1e943924f1c294a1e17c82c11c12047c0e892690f2222043c287daa4d70be41608e09023e00246dd816324d63742942c03702b94a062c485af032e176a3efc7df025949ae12281d0a48b047c17a85af032e09340ab51f38bd249128edd1db0391461e7198da3075b17a411b806d03910be608f82f91ba20eb401b824f230e49ac6f281db0582382470a87db0f1221c43ec91f302ba0bd4711839b0ee547ce01b91f30ac2053415ec11f057947ce8c387db0f0a22043cf811f02b205542da82f523e5487e12785af032e488a8c3c2c11c12047c0048dbb02be05f490f8158875b0be46e8918724d6379408f8da3075a086411982371c4638cc17a927b8b6a057401e84810c610eb69358de500da0be46e881db001236ec0888e1524f60eb412682f50fb61e14440879f039217a471985b524de0a741c747db801236ec08887da875b076c0048dbb02220eb293dc2c11c1200246dd8e1505f237449358de503b604440af817d1c5e16bc93783ad9c460cfc0e2879f11020eb46c842f9a4d637940ed82c11c1200246dd816324f60be46d1927f804e08bc088927f027e151c2a6812724be49c293fc1110f221e4c44088830f0a1e84093854924e149ee0048dbb02c6076c0888e2305b6385492488810f0a1f6e437812485f30b0470480091b76058c93d87db24d6379493f8e33250238dc0ed82c11c1200246dd83b124e638bc2d480091b760b0470481db24e638bc129918724d6047c6c882150036162417c878711061f2c19086a70d56176c71a829f0ce215c4941c01101354a061298701072549fe1608e09001236ec0b181db022217a411885a7248a04f444087930f0a220c3d081c900060be290ec03509e91f6e129927b05aa0e3a3dec8590fb519ae08f80091b760af433586711c6a16143de878b243a19f293dc3c124f549f634286e8a4f70b2437452798b5218ba93bc2c11c120c8493ac6ab059238d2939c1110af61abc09383210f0e220c3e55187a30e3642938c06d045e07221a7c2c11c120ebc1a752458462169c922526f823e093417a8156a30f178c9358de503b600246dd8111003601ac9378e310bda385471982f90f0a22043cf81c9230e08c47118dd105ea47e217cc1db058238240048dbb022204b4092857b02c638bc17c8dd0a4df002493585f3042949b628885d70db149ae1608e09001236ec08881db041238c42c08d9100363854096878511021e44934811f24d6388c9368dd102c646c416a81d90c6a15a471980130b4e00840a051b1823e46c2936c11f05ea46c2935c0091b7604442c0801b05823824096878910e21f641cd8354a4d300246dd8245048e3744711816310d5499e2c886e8a4931e443cf9248a4cb00246dd81e50222461c0e28e3300da095c6d152638a9a050a930c0f70701497e22187848ff320e43fc525d8492075292dc0a500e549669098784a4af0444096525587f61102929c1671ba149460c9815aa49f00246dd924d83fa3642925c02702854926116833f038e07142a68007028548ce1de8253055548c61de82aaa45718e4719521987fa004a905c06b00f5480603686dca3f3047c2b382bca3e738cc71191878bd2461a35ec219023e47cc0ae8037057a368c2b3821f0d7947ce10c855f0b6a076471982211bc921be0048dbb0fbf006c6c847bd82221614093474780d202ac039474383e6364239fc7890e7b21c43ec834e8dbb04440ee81c48d7b07646f243ad80d600246dd801b02221e141d681c90a9204b21d6c785001236ec00d8e2302221e8c39f87bf075a374409681250a9616140b18e351c12385419f82c31c060b7415a43ad8f0a00246dd801b1c460eb471786dd1c060be62d7811b001236ec088812d024a15cc2c2858702be38d471485db0bba1af420f82f90076056a36ec3ad1c5e16bc3c280091b76006c0888345025a04942a585730b0a057c15a8e3505ae15f670486c90bb50eb63c280091b76006c088857b02590ade01e815a801338549198de50e7a179c71885510a9215f400481911c5e06347049219056e37dc1d686dd1c460cfc32c8e370dc60d4471a87df0d5a19f43a1886e8dbb00249198de50e7a17a471985b50bc615f40c88e2f056e37dc133920a8dab1b5427586dc8e7b38542be8009032238bc15b8df70e7a1d1c711922b00120bd42be81911c5e0adc6fb811904ce16d415e856724151d1e9198de5056e37dc10e91f90e8d1cf615b8df72466379470183410e8e087439e8e228e8f15f415b8df70012063470483ad2466379408a921923e6071a39ec0092466379415b8df7044238cc2da82190afa064471786512402482a004c009057e380c918800924660adc8de87471ba215f40af92331bca045415b91bd0012069c71785a30f7a1e8439e8793027a0b7471191cf1b4637dc135922a8f7b37442be8009034e38bc2d19233056e46f46f2921902be1ef41a08e148f7b04540e381c50aa2001c005813f23d60ae2004d233056e46f46e88de5022a48642be815f1c1200241628e0305b204f43c9873d0f421ef470a8341245e15440e35245822a1e443cf813f0eb3001c0e4473b91061d62004c57d025e3854922857d056e37442d38e330a9a) (ReplayFast.packedGroup 6 0xec46f2834f1ba2046c128824f0a9e38cc6d1806d039a1e8c43887890f7e212c15a82b905aa0b5c002800d1c1204b42a981e90b3a167c71892511c5e4a0401e803b0d861b4427a434f8762379417c8e03070638d433680091b76048c711821902220b7415a87c110b21e5c3d285e51b46095c71985e90b4e0d3a2f2c06d004e498c0e643b185f2380c1c18e350cda00246dd81231c4608640888249048a092c6d18dd11c660b7401385a7056a47ac0a143838246388c10c82f91c0600246dd81110bca0ec42a385811c620e0c12482451b46374416e80270dc6050c6c88e151c6e1e440fe833d07421fda1c1c5e50762048c71182f91c0600246dd8de5068a0e0c6d1824f1ba21af416e87a310e2152a35ec1231c460be47018345001236ec2f28219022249240e3454b8a9604443ef43838246388c17c8e031bca0d1435e8e33001236ec2f283b10af638bc2c08e310432044403f806d04ea073494087a30f421b2436288711106382471b87950fc61bc41c146bd8bca0ec42a381231c46086417c8e03001236ec088824b04a2095c6f28dd11b460d1416e802700da050c8ff81cc8bcb048c711821905f2380c0048dbb022215342a78dd105ba1794719824b04ae37946d18345004e050c3c988830f42499470a45e58bc617a42f28de51c62047410481d68afb02a403a454f848a094491e8de48763048c71182f91c060ec42a782d70d79153e2ce81231c46086417c8e03001236ec088854f1c66092c12882571bca37446d183450b46009c0368e2f039a162c3d188710f2a04ec0af81630af9153e2a781231c46086417c8e03001236ec08885a71ba209141278de51b460d1403681cd0f4621c43efc7bf05691e7e19e8e148eb304441a281e924190e0e0918e2304320be470182d724d20e9c6f2834507051af61678e088257044409543b190de00246dd8e15249a0be470180091b76048c711833d04320444096878511021e443cf81c7178e37946e8824905ba492c6d1434f8286001c0e64123801236ec1a78de52492048a1a7c34f001236ec12382591bee05846e84123869e00246dd8111024621c43d191e91bee05846e8826704ca461a091c1230f1200246dd81110fbd048e0048dbb0b0a38d42c38e29069e048c2a48219022246b42248d9100d6475a1a7c0091b7604441a78dd1049a096413382651bee37947198da303ba0eb43d188710f121f6a1c2c1110f121e54094800102750d3e1c2834f1bca00246dd87db24fe1e146d1888104d647cc7194385869e379400492491b750d3e17c8e03001236ec12382611bee38cc2d392270f2222043c287430fb50be60048dbb02220b0470482f91bee05d442b834f0f0a22043c883851ba20ec435e8e230eb2379412f92031b451d6635e8e2307620e146e88857069e1e1444082c11c1200246dd82f91bee05d48f9927f24851af61d88219070a374442b834f0f0a22043cf8791058238240048dbb05f237dc0ba811105b621ac09e813b1bca15343ac43b1858238240048dbb05f237dc0ba83850366215c8e991bd041e2f121c2c857069e1e14440879f05f20b0408f80091b7604441c28e2305ea1af48fc83b103b2368c6f283ad24f638ca35ec3851c46215c1a7878511021e7c0048dbb022209641338265230e37921c2c857069e1e1c44187b50f0a22043cf82c11c1200246dd82f91bee05d408f811107460e1416a86bd051e36440558da3076209a412d8e331bca17a403581c8876300dc1d881bd02a9215e17c9216870b0b0470482f91bee0e8c1c2821910ae379412d8da31b220b0470480091b760be46fb81752441215e1c282190582382417c8df7074600246dd817503ba0d3c3c287871102220c3cf87b5051e476c1348856a3b737dc0048dbb03ba04448ed438585f237dc0048dbb0222474c6f281dd043a0d3c3c288810f3e0e148edce330bd2476a1c2c2c11c1200246dd82f91bee05d48e98de5043a0e8c0ee834f0f0e220c3da828f014a1e14440879f02220e1471885e7039201b46d19245806e026a1c2c5b505f237dc8e98de5043a0b0470483a3001236ec0ee8175069e1e1c44187b50f960a3c18f878511021f842f6862f0dde03ec1c2522183e602ac1a7866b051d474e17c811f1b3618d48c4466ba4421e1a1d8c5af25090d3e1608e09001236ec17c8df702ea1f6a17cd1d30582385492787db0f0e220c3e582f91bca491471b83b1069e0b5493b434f85f237949228e370582382493a8e15249e474c33542f9869e0be408f824703a149161a791d31c2a493c3ed878511021e7c8f48d9100d60d3c1e091d31c2a493c3ed878910e21d6c0048dbb00360be492d82a8a45716d43175229848e074e2f781d2a3d3095491e80091b76044410c8253039201b46d151d3869e0b0470480091b76058c0be8dd1248a38ba5e3c219048a49946f24773a4521e221cdc51109e90d3e7118bc71c2a057c08f924f0fb61e2443887d9058238241cd800923a606e417c834f1c6247dc3b98de4869f057c92787db0f1221c43ec91e91bca0cfc1a751e9858200248e981b91c5e0be408f91e90be248aa924c1e71b2147de2f791e8a3a7057c0cb8dd11c2a047c17c91f70582382416d80091b76044492787db0f0a22043c89249027a37942d3886b23a52f1e71182f90582382408f80091b7604445e3816302fa))) (q (ReplayFast.packedGroup 6 0x1c1462c8c5718aa18341ed852b07e211142399261083547ce3878da29baf4a9c62e8abf0f42171491091f314220ab4021828b1bae37f486c850d086e14f28f9cc5d0f42171449f91bb0a86314c2ef84bf18b247cc62a5221a54e31743d085c5157e0c749108a11055a010c145924924b7019c2ef8df8a493142c286925b10ee21e4430853f0912199c94b9248a4b71ae434692498e52317a910d2a718ba1e842e28abf063a46ec62985df00924a64274853b24b6488419d90a7222a382c2508495019e492292dd1bb18a61e8413b827d1866496c250849518aa315c04b91b6a4b72afc3d08c53009238bc06e802d00c948868dd8c53127e4884250849518aa315c42584690b260faa910ce2f219e0a940678f5116aa03dc8ae838d24b6317c242922122f54a6655f87a1253238a462f52a78a1e2afc3d085410e5a317c94c8a11254b03ec5aa52998a5a14fc2448bc5237612e462a8c5318ae142402485c725314a8e387927ca543461c35a529d8ac2176a36ec69f0db9316e94e8c5aa53f177c705529d957e03fc5aa529b87f213d294cc3f1088a185c20c926108e54a5e306861718ae0fe425a847ea52b0a2c33352418cce200e9208802901f211440752938c1a197a948c58f0bb94a3e3b88416a51b12ec29f528b86261a3c35a4805900a0eea944c4a90ccd4a1e34286d6870b0e141dd528590f2200a93dc5710cd61a4c3695277a4c2105a93ac6b910e6221e444852d110e1bd23dfc8710f7d49ae34c868506561b5a934c6e10a5a0dc434886f4a4cb0c4c931c68f0d71498640887fe89a31334268525b84aa0a92927c5ed1c6549361ed9174a4970fc420c524998ae46dc62a520da41a0b4a923c669248721dc920c87910c148f639386950dad489e1ed8416a443185c62b4135826a0b4a90bc6770d7548362ca81348edf46fc3b74ff78d72185c7fb887a904b21144124dd78f42019c9048dfc9b8338ec6e081671bad20464448810a413010c0238ac0a40314b4346920083a704740e9520386f62f2a900c6190cce1be48fcc79510b9467626e84db05c53fde333886390ca218a7c6c5c50d712f5634486ec97a71c9c34a870697a337d47fb81651f192f3e7fe818723392f3634286d28fdf185c33347b18fde1ec25e5c13905c52f2644787af90ca1eba5e3d1e90d690bfe2e1841885fb0bf427982fe966f2f1c3584aa18d4227d63958706923b11f405047a1966e2a8407f8bd1179e2f5407d89f523762f2c07e8bc90f422f4c48e87350a8612fc2ef8bcd0b8647ce1ed83e722e947ae1c48706a3d3469443a47d3910a1f4a8edc4cd07b6133a8ebd1d705bd1f0e44487c28c47188c71951d7a4821f0a8c3c79510e520a6444882909cd38ce34d869f0ae12f568c38bd10e1e150455084eb0a862cdc07d89f51c6612fc5ea91d38e0a46f637486eb231317b42c8860aa30f1e8438e8bd28fdb1fbc3f64e35911e205e43288169c671e843888bd29c631cd42a04e298e521502704c50710d7170c35c47a18f422f443c4886a9c07140425485389ba316bc2ee4da38a1e15025e3c4e10831119e26684f90a72134424483d908cd2f1625f853e8f8b21e43e2476d90f21db2437c6970d2615c2435cbc9166e03f45504385870a221a42bc2372175212e25984649087211442148218bda0d3a40fc3fd09e91fde2d487e38b1217723f0c60d0ccd1f7e31186270ae11f6e13f90be8f83143c39685408f432cdc07f8aa08e7b1cf440f47898a1e1e223cfc83b0f2b222444347918a5a1a441be86f48f131cdc2a0477d88361dc640f888510011d0e43c88208e7b2214445454f8a1e153a36ec5a90e0919ae33f86830ae11796422877c8a9f1cc42a0439d9086211443e438591121f9a094c01f02510e0e02783818f2222043a542b78b7216dc27a412d8be218ba091c11b0b720ada006c0091b7600346fb8743070a0e04704838302460be470180091b7604442a782b9000a04b42c2839c8a9f0be4701866d073b0b3c71a4123801a37dc0918e231c2a0e741c1873d0f7d0e160918e23001a37dc70a839d07061cfa1c0c1231c4600346fb8e15073a0e141c1821905f2380c0048dbb05ae05d41c0454b908a1dc21c0c7db0f0a1e1c44088830fc21f2c9238380870b00346fb81231c460ea41c1800d1bee048c711821905f2380c0048dbb022219ac704854f1b460e146e8826904b638cc6f285e9038e1e8444187b5051e057c0bc8649231238bc36e8e36870b0b740b0828f0f6e21c42a583848a9f00346fb81231c46086417c8e03001236ec088854f1ba20b740b08027051e482409d454f8cd638242a78e370f1221c42f247898cd638242a78e37070600346fb8219001236ec3d187b724020a3c6f2815f02f2097471791890dbb16bc36686bd8b12176a2f2c383001a37dc17c8e03001236ec08887890f7e1f6c0bc8e2f0b5e179436687db02be0ec2335c00d1bee08640048dbb02ea0a3c33587da8a9f0e0c0068df704320be470180091b7604443248e3304ba379403686dd0f461e8443888830f121efc3da854f0bcb38d42c2866d025a001415c454f801a37dc10c80091b760a3c0af816102f219246e88e2f1c6616d436483b18b16176a1c1c1231c460be43cf8e02869f1624305400d8246388c17c8e030f3e0be470183831c6a19b40048dbb0b0a048c71182190222) (q (ReplayFast.packedGroup 6 0x140c285850716254cce27c84ff09f62c4a998cb2d0a0a35ba997c261090d1e463708790a65b2d84995c0ff15954c1e2c593068ee7049c3b98354910f221c29c532995d22ddc07d8a3aa64f2e1c57c80fb14914c96346868f147d4c6e2918bc6a6334c6c98c532387b6134266cc68d0d1e3362990c6b5263f0e7429c531d8d1a1a3c66e531ba6362a740818b30a637042407d8bbea633275c4f880ff15014c5e0718b78a62b461c93447b5a3fa1ed2950d2a124d14c4e17e82c50365221e443883aa4a301fc92853118d5a1982987c387078d4c3627d928ea617186437c53098d0a1b52983c5890dcd4c162de82770cd14c0e95a8478a6031b841ba86f48813102435b52ff87b2119297ec251078d4ace1ba92b2a5f71c4464052f9828a06d22eac5d10baa15c297bc1470365493e97a872b0dd616444fa924f0e114bd639586e8a5e70e2c38352f1852e0f1a977c2690c614bb61288630a5d747841f052e9863a171435d52e78bae1b6a3c7c7fb0f1d4b9631286210ae14b8e2c983e8880b101427a52e18c3619928fac4cf23ea118296fc7fd10f94b762d8862ea5b70fe423f52d9a32a1b9222fc51f08bd4b5e13191b2a5ab19dc37452d387e247da6ebc52309f2127c1ed8dd6a5a3025400952cf90964b361f5859308d1211601b8844a5971c9c964c6950e094b1e23c80b10ccd174e2e985708fc301fc05887e1090d4b162cd83eca587205c42052c1891a47da952c43f0b7a1ac255fc3f9098d284640b888f0df11df61ed85270efa1342076c0ed14224a9455f4bc7978e134a95fc67709a54af62398e350de54aee286853ea573053435185baa56f00b403052638d1a498a95ac8170ef5207e01a881ea567186437b52b198be10fa931c6170de5317e27786da98bb1a7415d867489cf139c8df84188f231e448c3918e8ee31dc42674c5b8be6199262bc6e10d1a1c4c37a4c55862a498a629c3f909012d561f8847481db316c0768b5518aa12848dd8c52986703a40094b5598b603b455f8bc50a1e317424485430e1e13a492d8c53092a315c8db847f00fe025c3068b551866038c3948c5f0d1a0dfc37c92af91224aae2f280f8a34f01740704c59a34e133a076cabf01da316c25f84c1097231546298c570a120fc49558c5d0b8624fc62c52ab8a9e316a947c3db09a211748fac80d1045375e26891a5188b20f429c493f8a4e0f6c94784d0906320c4448493d88e6197c40cc81910cd0be68fa843e81db375c55f80ed0612316c078929718ba0c54622893d127e14fc27584ed25560be4956c05700254aae16483032553052c00952a780fe0362076cabf18b6316427f929718ba03b48dd854318a61c3c3948c5f0b861a343a286b8a3d347a426740ed98b62afc62c84ff252e317426680ed237614fc2a18c5309d21c3c3948c5f0b8614b434686b910e621d43ca8829234a102c1f884d118ae146437992998c1a11fa94bc50f0a7d4a362bd918490d71c7443552738dc21bd217cc2f900120b4a41ac09709090fde1fb8834a4e31ca490152518c1a0514139520582964812900d2010d6148a62e1841aa4071a84383520189c2105a8fbc44508e547d627786d8a3a3204423951cb8c320dec37c51c7828a0bf28dcc61708e546662c683e891131e343ae807c901300cc27a452988ba11cc408880888cf14a423348858bda182a441c711240122060be92728e8b14243a24879822a47d243bc691240504a62c3812890e3046c8fb4865823a48a242dc11324e1216608d925090ab04748e8484d8632472a424c16b2371211e0b991c68277044c09d48458236466215ac11705690ae608b82b88567045c159413f822604fa0a1c113028504f6089813c839304540e441c5822a07120e5c1150395071e08a81c6839b04540e643e1879e0f821f1c3cf07c50f961e783e489ab133426a41278222049a23ac52b08e9134e26684d2899f133426745398a5214e237ac52d0de903e629780f88def14b437b46f38a5a1bca37dc52d0df511ee295847a88f314ac23c44738a5611ca23bc52b08ed049608881249063211441847fd908a1ff2403c845100d1d3e438874e8f9b21c43e64833910620ca3f9c8830fe51f5e44187d68f0f220c3c3480d90ca20323b4c8650ed11e76432879c905721e4415483990f221da416c8851059202e442880a8f5722143d5482f911220ba3f2c7e510b520de3f288548ff71f943fd43f790720fda3c1c8390f051d9e41c87668ea720e43a947cf90b21f3a2a9c8810aa51d8644087608aa7211c2a94835909a154a419c8490aa5148641a8520906320dc290482f90621482416c8330a41139e41684e6905720ac27347fd905e139a1fbc7fd07ed49862d1814182260502701c5291c051be629686f8a31f1a3c8c743ad822a0eb292ec11d24b9488e08d92229b3704746cd442d8b6a10b231ac11d0c690fae1ea83ea82b7046c0ad415d823605720e8c11d03a1056608d815882af046c0ab4155823605521f3c3d507cd0fa61ea83e8880b0f5c20241d9823a07620ebc11d03ad075608e81d49b7700246dd525b8a1a4a32550c3891541488634d8674a43f046c90f51fb840e47ea8cfc50d233d375e62d8abf254e31742858dd70e1e1e842e2871118be488450882ad00860a2c92d870f249314342a05221a37615042a18c5309d6122425c84bf0092) (ReplayFast.packedGroup 6 0x2c1cc83cb273e3bfc98385950b26072c83d4eff93ea1cac38485ed00161a7c34d8bd30c163bfc9d98fbd85721af277fc9371276464a491d3ab2436220683d8fbf03ca44923eac5f103ad1efe39586ea843b1cac10e86ea86a30d443df907d03d63b723dfc1ed04063a321a8d12720d207bc763421da75e002c4fa84eb0e561c249cf821d06a20a8c0e387a102e6059c6db8fad1f8e3de406a83411c623ef429b8c4e86a31cac00593af06a20874395870900164ebc9cf89f509d60a5c0e387a102ce3eb47bc83411c624aaa10ec72b0e12002c9d7939f043a1efc14b87d48f7f1cac384800b275e4e7c10e87bf05461f560e38fad1ef207ac72f47bf8e564ebc00583508f7704c434482d28e7f26cc2e1899c8aa3003c0088e3286a30a9c15cc3330791087610e82b3a0d2079c763421d83fa079474641c78b2a486a005c72b0dd6002c10483ca80172a844fa869b0d3e1cac375935920422f4c35e86e92782181430483ed03b60e6400581c71fd63f947f18f5b11023f9a0e3c6eb03b6071c10e8f791ff641a210ec2dd277e0cf47bb81671242248c8c841c7a0f64ecc9e1400b954227d434d869f0e561bac9ac902117a61af437493c10c0a182438483ed03b60e64005821d038e4f1415981cb83963efa159c1db05660d0400293bf0cae4e72159d3c50cae44b20e3c2b3038d0ad61a0834520210ace15980050cae3dba002c57b00090ace32b901e838f40a480b81c71ed1002e81085ed03b60acc00593b3277e072c16e9029038e405a0e5d12522ae071e2c38004801715ec00281cb0f0a110c3dd800b068a4044896816724fe3ce423e863104ae1964858400b838e154415a82b90016071410c863108fa0d4416e816724fe3ce21a8d01104663c4a0e5c57b24ae049c00f81672025071e0e581c700da0864318847d1e7208b4789400586820d4400287d90faa476422192570006072a159d0210bda076c9e3834106a23bfc3ec87d50f7e110c0e581c7001601b410c82b30c6211f439f8f06a78f3eb47b193c5868a4f0e16e93bf92ba257c8c850218236056c00891909dff15442a6834106a21f643ea87bf241e110c15c82b50016071410c863102ae11f439f8f651e0e04e48e7473f85ba08cc77f421da6b24f040ed83990e7e08742a890211f623ef41a083510fb21efc15a82d7059e3e82810c5510a92076c1cc8005225e448c8a0801f068a495c9e1878505261eec0ab82b505ba4052002c5510a920d041a887d923b21efc92b800505711cfe8b8913b1f96007c2c3925727661cfa10ed3c103b60e6410e914122c63f448b98881867a0d442bd801f0f4b1f648ec9256843b4f040ed8399043a0a741498157059e1e947de910320420b6444047a5822e0d149df87a30f4a47643de8351225e43dc7d8817d02513fee2bd81670ee508761cc83c70666087432c90c2843b0d149e183510faa110c0e38219043a08b40ab8ffaa787196485a53c1841a0b341e353bf8396071c035822d1cf54ef616683c8a7774ee425484a513314ee64ce849513554ede19983c6a76b3adc3578ed4a7674ecc1a2833d20dd4ece892834120f54ec615083caa75f1cac1e553279daa079c83b52aba64e4aac08480ff13c54eb68a49017224a0b749d253aba60e176a9d4c1c120d14e9e1008f76a74b1c7465e53a38e3a259a9d0c71d12c94e7e1258854a63f4c7c35c539d9f8e0b747b7539b82e63d72422c5b510894e6625684a5139d4e5e21c81b1087549ce3469272a72b149429c53938a4a129429c53918a3620aa9c7c5630ad218c29c6c5570c614e2e0ae869f0b6a1c32170c113022e0b829c4c8630cc94e1e3bd88170ef214bc04183f11056146c23a538587e220aa28fc51f08e51dae3b593838f2a1bca9c0d1910dd54dfe0a485baa6fb1ad48c386f2a6f7157c2ec537990721ae29bbc5c323054dd62c481b6a6e738cc38553718126004a9b7d2ad01ad4db625e80e08c471c1c3118708a6d7126444353698dc2221a9b3c4ed09e210fa9b2c401012a1202955ca8f020627223c7c78f07c11f1e95587c6a32717b48c953638c121baa9b0c2a307954d7e23e84c688ef111423b535d8e222cca9adc71115054c5e0729316a373128422283f123714d6614e83caa6af12e42a1535589fa141c588487f8d1e21fa9a9cd690c3632ca96fd2df0d714d4610b8d9b041d4d3e3068704a69b1434260854489cf14ac1f884e6a52717cc949534b897e150a680c3f11a01159e2b3860aa693021c981d30301f147d629383db23e94d1e0e09082a68b47643ad533fa67e4d1c9a2903d03fa3a129a3c1dd03e607c4745534583ca079c750533fa67e3e2c72b81eb1ee14cfe99f8e5503ee3dda9a1c1e503d242e299fc1e103be39728b7d0bd1d5e07ac8244cdf8e2218648b74c918b86220a645cc91197e337c1ba8c8a99234cfc648836f16dd4cfe1bc836d06f62e2a413cb33178203ec541474995f603fc5c4440d8a064cfa204c4cd0812207441391a510521d2443a80f3081a1ada950c09701bd4a3e2938445127e1934947487f8e224a8226bc6f90817461c35c4409899a135c26a840b01e61dac3a4882910fe1022205c40b082620a443986b6a6831be43cf8538a67f13f42858b2aa67b149c26944218866108427a533b8b5a16ac27a53398a46134a99bc4a10ef94cce9999331266b)))) (q (q (ReplayFast.packedGroup 6 0x503e5c983db171950364f9835d14994f369e68b98a8170ddc65d525fa4be495aa04c5af0062056aa03c5e7039150162da8156a80732e438e8cb6a80300dc0aa53ff864e4fda9fec37f19d94fee64b808314494fe60188158a7ef00c40aa53f58b5e05625efc6190c2e2f7a9f9c0a70046012a5f8d3f3169a0de45f853f386fe0dec59d53f196722f8407f8aa2a7df02140408b44a0430cd481053eda3b24d629f5c40709854fa692c93bea7cf047c0a28147057a4f962b68012a7c7140468853e186d60d941af8b72a7bf4d1403953dd82b200442b853db8eba01ca9ecc15306054f5e1bb8c08a7ab0d7c5a653d386fa0dc45be53d181ee02229e7c02527594f361b78ceca79716d40ac53c9849a0c0a9e3c2db02794f16119806d03914f0e0128140a78317a40e453bf804e08f49d653bd86e20ddc59d4bd997b22f941bb8b38a7630dac5fd53af81e2012a9d6c5a7027d4be619492f8a74f009c2d1813ea74b0d045fb539da7362d24543810913b54e6e9cd80ff020627029cdcab301f628123dac06d043e1ed4147538b967a03fc55353618b6a488a9acc01b0249497e92f81c8a5fb4bf40be817b1c494bf67df81871b6d4bce0bc817f1be14bbe2888064a567096c0ea5287803a0f848f08074a4ff005c8c2524f807a00dc240522f8bde082492e51f58bda16d423e92eea387006c8c25193885647b23dac7b5039143be13181d4a13b013c82ac7fb0ea940a6035821b039140863999286934703fc0828b049343268c4d08012a0071a3438886f29ff70a6c1e24fe589e61c1438385b504ce0bec0ae4fc78ad24e3c979862c9a6f129469b4fbd891e125469d4d37893212a469b4f9b81a2132a7ccc02f00c93e56218858d07d50be628882f89f0f13ec8fa4f738b1216443694f5f8dc24aca608c4990c2e304437984db09c214e496184729823223c4488817108611cc26c85389423185c8dc8691142127d628084a9110d252e7508f8b040242e24a4c66d245d24de2c6843107d121e62f785950416182a42cc5c50b863042005c72b00161baa3eac9b312ce24bc4ab82c38b8a0c4c15cc1392015072e13e81391ff9002e15c924f0ad2156c008800b13ea1a7c275872b17a62a841cc86e90faa38c41e483cb10b20b0c305829d0412083415086bd126e017c4af8f731f2e3e647af8e59045a072c43c493392661c744974947923e3e8c7b4816f1b79247e48f816302f6374a48fce0b02ca402a3eac72b0e1218243ea872b0dd24ef4304891e926f227c49781091189247e39586e90016247c49b895c9277218c420491f8e561ba448f893785860f2248fc2b9249e2f4c4a4800b13ea13ac395893b1c62251438e905521d20cfc87742b98e560ae49d8872b123e4d845e98947001627d434f872b27561e842e28f94923f047408f81190016257215cc9f50d3e1cac5e9891f05724eaa490c4070bb1247e15c811d0232047c005895d00163e5408e8119123e09dc4908925841e1e82490c1190236047c0bc816d1ebd247e005811d023e046408d891f1f363e1c7b98f971f323d7c11681cb12960a4c49b491f823e002c5508921124a1e847e3836d1f7a247c149909a9f8f2f4c498811f001627d4275872b21de1c74718892c9f7b047408f836d067e247c14990389f37046c08f800f00be257a7cac11d023e046408d8f9b20064394876905103ca0cfc1168937124a252c0b0829321393abe2c985970dcd371e6e3817902da06146d54dc79d5e05fc0b38dc69d5f4e6c6d74e059f2a07f47584dc99f2607f47574cbf997e41bc7d981dd216d32fe65f81df03e23dfa65fcf8f03ca410a5f3cbe71f663b340f990b697cf2f9c75481f11cc92f9e0fe81f71f1d25ee0b18fd892f3180c375496b8f4217148e1495f92be05fc0b38dc892bf400c0b28e0492bb25744af904d03fa3a1a4afc1e503ce3aca4aecf731f2e07ac72c4927924e3ec40f38eca924f07ac0f28e62924741b474881fd1ef90f1e07b85e0856b0ad41e38e8b03d239721e3c1ef274d0ad67678fb503ce41c210ec21d03d607f47c0421d9d2a079473341cb9f320cfc7b9400b93ea1a7c55082b90016046c0ad8011249d002e0e5872b0e12002c9cf83ca83972f4c395870913ea1a7c3df82b90d7a002c2f681c7043a0ad40e583c7124617144bc897b1c661a243744923857208744938925249d0f1e80b8f6903ca3faa15cc72b0571087639587090f7e17b40e5800b13ea1a7c55083c70aa21f5410e815b27160ccc97e43c78ab6157492742b58e561c243df85ed0396002c15789f50d3e2a841e5939f056a0874128815727160ccc3dd8550856b002c49b893b249d087615a8fe5067a3f8a0e5c72b0dd627d434f872b17a63ef439587090bda072c16e800b055e27d434f869b17a62a8410e8333078e1eec9cf860b12460d1419e93b320ae41dc357896912d6464a491c95d12be464a10ec9f500161cac38481c703960b7409b84eb17a62a849d7939f1c6208749d98c43197e4e949d6909103ca3f6210ec2dd043a0d1419e90771eee059c5f7871d17d9087610e8be69103059c0b68f8a843b171465f41cb801627d434f872b17a608743df81cb11020f1c19981c70d7a449486281f11f7d220610e87bf03961cac384800b13ea1a7c5e9939f11020ae44914effa74a32fa440d3070b2a22020e5c72b0e12) (q (ReplayFast.packedGroup 6 0x14b43ca88290a3a5192a45c527264552269ee8012a90f17142e18aaa96f70d641af8b7aa84f509c080810513a9509e54d810d137d4f7614c809300ae035a99bc11b27b94ba627d933690d7142c97445018a0221aa3bec4fb0ef924fe27d893ea35f17bc8d753d381aa509a908c36527a540a60f090289f7b12647de458b8b164842979c17d25e5472e34891caa68707749a15331881a4cc262ac50b18a951f638a947ca8bf148ca2f54858b2e0faaa41c5a90d793f9601d8fe4a6ab00bc07541298a164d52088c11102515206104887090cb0824432547f84ba2152a3ec6e106be5192a3dc6170a3e1bdaa32c68d0de94e0e70184a91082218c334537789260fc42394529888a14a2608c6e118214cce15082129b8f15a42b1855b002251ec999870f0e661cac9c19377078a0a6c15082a30c16056437682c905fa10244818dc711fa0db44805383a6661cac399870f28f60f54425846509121024488891b122a240c48c890f0a46517c370868d0c2e4e0c41d5333a8f60f542b4856d0ade158c2ad946b079a1ba4375946504ee0a8c34285f30c16119425e93330faa1024461890f121623dc2f08049100551ee2b4855b0e6a51ac9a594798c161baaa3bc0d728eb017426154738e6651c634286e6a6ef0d5c2048dc7921a246448d89151206230c29284a50a163f526e0c2a1042d26ae2b483d70ac612e46e38480925f0f541eb85630ab614342608439087601742ed4927924e37040b9817f1ed910261ea946d08121c3c39a872b1c764ddc2f9892f11e223cc46888a30d1a0ddc370884b08ca1bd44718489097a223c30b89af12ef218c32f492f88121cd471d93770be61cac387946d0ad2156c07180ff136626ec4bb850b0d1a0ddc37086f5111a223c448876d10c6179407c807f1356182c15080d7008203cc1848315063a0f144b3892f070e04bca37c1d9041d26ae1ea884b08ca26ac24484bd0c2e1cfc32f537788121cd481a872b0e1e51b445180ff136626ec4bb850b0d1a0ddc37086f51116469481a89a50dda19dc99e89ac914723cc46886e1114540d61ea846a9fab1a349b44dc7812e18bc23f491f897a119245fc62f090d22be0d0921a914723c447688d111c223cc38e85030a4a12943468377110d1026204946d07aa15a42b6856f0ac6156c00886e911464d2c23284bd0bb20b3c16883cd05460a6c06a81590faa22fc07f89af115e231245fc55b0ac6176439f892f115f247c7ec48a388121bac37485690ab6182c167946a881338eca36855b0ac649242ec8543091238c427b84eb07aa00447ea82770dd61ba433b82cf079210244788899135e239446e88a3115e0e2c6e3809b119a12c404088e107b63d3a457ce3b0ad2156c457839709620a4c30548a386ae2a841c388f311062332204c35728da14bc07180fb116622f445485c30812228c5508387117e220c45044098d1e0c542044fd5a8da156c2b18e3b249217640088061079a37ac19382cb02b6212444f80fb118938ee71d88bb01f623b2457c55b0ac617642b4862d1faa03ec45f88bd115222bc30b871126ed3f562b185690c5a004404e855b0bb223cc44c89af11c63f1e30b80831ead38ee07f81031131371e2b18fc70e0926be47885c311b9249e71d903502ca3f52424cdc7135e21247b481771ba5248e4938922a8db1ccc93e546b85420f32a34c121056a07fc10e4f8789463e1aa31c387079526f619c83cc935f371c6fc8f8f02ca3ff23eac70f0ae21f544d787230e2e26f493e8992937b15c4a31927d1379519e0d18134a8cb212c1e682a10c15518ea31868525e9518e48c80ff11e14e8e08188a6a35f082430549af8ae21f5495189b293530834373493384f641123eac70f07ae004438f871d0e2226ec4c8800b071624540ec89570faa26a449989af0c3626ac243847f0136034c1e647d58e3a1c444dd871f1322002c1c5895700222a840ae89150d4e0f5c306938f135e01fc0408481117612cc25b89a50bb226748d783bd05461f528d7c00b0716255c1ea91af07b626b24d7c71d0e3e264438889bb001625dc48a8aa12746039c1c5895706ae1c3c07c877b0f5e26bc1e689338e3a1c444dd871f1322002c48a8aa12746039c1ab80f90ef21f14347838b12ae1a9c184833305c604e449949af84ee090412181c10272251414e892e93530f5c03f8087090e26aa4cfc9a9133e0f6c4d75461825e0b4a401c4952496200c334545f89f214e22e9c5cf0ba55176a2e8c390102285aa2ec0870106282a877c5f121dd516e56480fb1435516607f81031385515e08489dca62b142c98a8c54a8ab040c4e55453872605141815417a82e241aa28c0ff1605513ea2489f2a89b040c07f89d8a89729341b78a3ea893042454f4a0f8206283aa01d4030e2e1c4465a54478316163c90d5445967e301407f8aa8908f044c4234147828e00faa21d25902555106018805ea87f042c543543d823a075c2b4801297072bd407e8b82a87750ac095543986d60d7457e543781fa0414564543585d650ce2d78156a8630b3c374542f80365062a16c58f0352486aa04c19d281150ae3a9878ca853157c3055427835e0ab2a12c5af0d79508e01885b502b5508621b8062a83f47bc1d6541d86ae0f12a0dc387078950669ef9256a82f03fc46c54158b5e056aa09c031005a09c2a08c7390dd1) (ReplayFast.packedGroup 6 0x159c2b582bd29aa0b4c2ca860b026a178c2f6815f136a34144ba89712a1e32f46848c4f293233cc02e89b91a06123c30b8d4707e526e625b92a0936b4c74071840d0a5e335c266867b0cf226d437094651116223444887d3120220e441585e526fa0f4c22283ef01f201fc01484872a920c5466a49b5a63a26d44dc8cdd19020c5462a8dfb213e0d0484c4c55862a038c2978d470c8a315496f88730b4a1dd43e1884f01f20b8c3cd8029027d351e83181df21f9335e98e8d7119ae1b84a328315111a20e43e28c551c120b8c2de85c51a8e04dc61290db80ba06ea657c6770dda103422485f3195e436c6848c4f191e1a3413d86190df2223c43186612976170c2e2848919e6469c5fb50db8cf219ec29384cd0be6038c29790db0d1a1b84a32888b111a223c44887d3234a240441c882b10c617941e98445088e03e4014937d2a921ab499184d10896197c30983f6aa93526435c85bf07ed4df608a81170695436e0e98c81196e070413d8dfb063a30b407888ff1bb201746a74dfbaa7640ea657c6771ae231e46828caf0dc218640e0827b1ebe222c44787d310c60d2c33082af0d5a535481d473d879a1cac1e28357081a37ec98e87910a4e1cf4a878bc68e7b149c39e931d19ba0c545e3473d8dc21cf4a3247919ae234143c88cd69bf70f3439583c506ae1034a708dfb21b64df46848c8f0d1a186439e86f8a6fb4cf440e879503a2552c4998c811ebe1cf639e933ca1b735c463c8d05195e18642fc81c104f6436a6fdc357081a1b8caa4933d103a1e546fd8d09191e1a349854dfba67a469443a886b103a1e549be80f111fe37ecaa5d273196d37ee7af8c81185a353c13d805d1bf54df685686b526fa09ec3468cb6aa931b8c63c8d05195e070413d953b2091551e12f8d9aa1b7436c42a9044926707042fc8932aa8b0af4169469d8d461a748c855438d1a550ca32456b8aba15ac30555438b8a102aa97c5c32a5d55060aa815700760adaa9fc34120cd117e22f94baaa7b142c07180f28acf15642b3553b8bde075a9becc81159230f434686e10a1618649be553980ae052c0d95537823204741075535aa6a0ddc1b78cdcaa6b34241be8cbcaa6729241bb8a82aa6304bc1074beb89d613b41814ae795ce0c7418a8beaaa5f0a04441552d8b8a19a2a95d1871c1154a63478bcaaa4f10a48cc5525829e0c1a3d2c5870f49548e14b83c4aa43484c09d551f96560c74612551d853a0f3259bc5070b86128459b551b8526506a573cab106262b9a954c4ed09d60c0ca5392a8aa332cbc55b94a9162d512e1fe805b087d28cea25837706fa28caa8bc02d00bd545659783db162d544e4ea828115b55446350870aaa1f2be418a8cbcaa1b542c57483131565542e18a831d17d954261fe8440aa0f0ef4880511fa23e074c8335505891a4e52a81c3150a161a3c07d8a7b25ea149c33b8bc681bf025406f55018eda03caa7fd4ff06ee0dfc64754ff9a120dcc65b54fd8802121aa7dc099002553e60e09076a9ef0dd444351e789d6479aa76c10329d953d6545810913bd53ce1bb9272a5f304bc97c54f1957603fc5a854ef93c253b607f89c6a9d7040c0848a8c957f10fc55f843ca9d3164c1f654e7832a5396018806298b3127c1ed8c590a71538e241848707f2132aa70c3871ff5537e24480e0a9bb0e2c00554db86ee4da2a6cc08729a5535e5788aab069a0a7c56053e18b8617144ff4cc186c60d746604b7ba7c22dec5c554d58dda21e416954d38c36534440c8664a9a3186c23b5247a48e1ae2a67c289050a1e82405c7290dd61ba42ff86050a331a0471987df0e09117e42e885f0f2a202c37a851908bd49c6285831b0d71203e1c6927088c3129c03885f908c219a44078866a99b1ca438354cb888a0fc4a4d54c9949e2bfc07d8b8ca98f06cc98281b8a6873e449a190449e433d0478681e51e415316194812f0365530e45394c181f6241aa5fca53160603ec5c854bd87ae13d2a5dc5f90cc952e65778b7d01f62902a5bcb99161652d607d8a5aa967149470143d189fa0f42a58c6bd0b1250a2a57c093029e47a2a56c9ad020a2442a55c093028f0ff40a354a987b617248ba54a7823e046c18154a5a94a0ebc1db90bea94b42bc1d99100a1434284a51c3af074a0edc85850a1a94642841d990f2a9470ea41cf909ea3d30ff401f4b7b86ba2dea21dc441087616341f651d1a3a204040868bb8a3a327b40828a7a9fef129c252848f14e9240626685271059136630b86bb0cce13648e8885c8ee311dc40c86668d771a347fb40f58ee2105a02ac68d102203d4a46405380a6000402a46b38d66136c35d48ff8942170c3be47fd8d1a168630b86f91c6a11da2bbc52709fa170c1ed83d1a3d21aea170c8ff1202004a015c68d09fa1ad433c82e105c61a3429684cd09fa149c3fe86b90d6a0f442d0802b0aee1b8429685c5027e1e4c4198447105952862228b25293f025ca4ec4b718a5526e34686e10c2e4af223ac52f088a0fc420b87ff102220a407ac0f508e9526629383db292f142c7048875292b46942685493869a0a141dd54918a1a12d429f548f89d214fa90ac0970c5612122fac617091e19921fac9c302022a221f9c4450c2e1be4446888f10721f1440b886308e6199c33284e309b20fcc1fa85c50b8217d416f82e30d6a19b490a813ea91b))) (q (ReplayFast.packedGroup 6 0x38c2e190d91afa32bc071850b0a5e1a342df8d0125bd32be2e1850b185235a4024827d09ce32cc1c38cd8984b170c92649b981e223fa4dbc3db0382422245ac4cd0a4e22d24dac3db15ed25d62978ab1154e2abc55b8933899a149c473c6e1116b1114418946490d703ec504473d8b92012471e46619d5e0fa226bc6e106ee5194a4a888a87a71cd41e6402b881a0f4c184833300562acc2e28af909ae16fe34686e106ee49d226bc9731665102e346840b1ebd0fce36e93aa80570fcc1e9802b04ee0ccc18484d7052619844db44d787e60f4c184873d10d50fce1e9802b077a0f0c07183330612103422482a10536002c26b83f3190234246168cb70bf207042e2916d210645a42c491ae805716fc1e98309081a22d439e821900564aaa45ac5bf11cd21ae1e9833306120fcc9cd882715424bd433b886b10e61f0c07180fb265254a451645bf81c60f4c1998309081a14bc2df86ef0d1a135c10c802b1a0a2fdc26685c525be1ae419383ef10e654d43ba87950df25264306861719e603e4681807f096e1212015c68d01c60ccc18486e106ee5194445888d112220e43e286b90b8a3094015832717d9135e34686ef29fe22d46478bf70c32171426b48b58d1a1b84a32888d112220e42f286b901f2171442c807f17c2021ca4e8c1e8b7f0f4c2df88b5077e50c245ac00b1ae226ec19389b48b7f0f4c19986a70b7e34246478bf70e564bd43df85c504fa164486c86dd0bb516fe1f983d3066616fc1df8933116a07642ff86ea92670f4c19983f30b7e0efc4998973859e4bd2499c4490d4e30b465b8c810b8a09f42fc90d9296243722dfc6a7001630b465b85c504fa43142df88b503b223ae2ab855f0bb522d6165820e8b7f32dc2248c812962074449943f386ae002ca7f43d3916a2be41f988b511d62ccc59583d304ee103429786e106ee5194445888f234a2404431897315b60a5c14d82931566275456485c5094e17e433443f3916a23ac5998b2b07a610341f989d5094e2be413b86e106ee16fca328adb111e186444188630b8a52ec559829d159123ae45a83d3081a1cac550800b15f24b543758ae906ae0e2c43280e715b623aca8682a3053a2754564807103823a6a475c68f2202419c35a88b98682475a45ac3d3116a26e418e88b9052e4e6a45cc9b911d622d41e9831d0dde1034a7f897511720a745fb49b991d622d41e9827713720a5c14986618d1a1034a2d85f9197a19846578a48997b1a34377953306ee32be2538bf70b8a491a4dcc8eb116a1cf6377840d29fe1cf24dbd4dd104d23ae45a88e781f6209c5509503147522d61e9840d0a5e0a8c14d88e70d1a0fcc18e951f17c218641bf8bf70df21b84445888f234a2404431896487e70f4c14d82a305421a3437783d304ee1034a7f88b50782074483388eb191e313c5fb86190bf217141f948b58d4e22d44758c8f189e2fdc30c85f90b8a44248839483220923ae34686e128ca223441c86b90b8a1e840e08be091cf0f4c15188e7063a54345508c2c91cf0f4c14d82a30542112435388e70e562a8488087bf03a6159ca589067223a0af42e293a521c1239e14d82a1190232dc68494ff0bf2070445a83c1223d22d60e8905887a710341e98b2b116a275447388eb166626dc57c868d094e149c266852f0dc20ddca32888b111a223c44891a51202218c2f28445164a506c57480e701f220ac03f80b507de121c30686670cca1ab422684ce936f1a344ea84a70a4e2b6ca8980810c320dfc44186f90b7a1714356888b111e2acc8d287690f5e218c26782430cca04dc22d81bb00820332475c72b0799239e1e988b513aa129c595840d089226dc59989b915f216fe10c868d11d6239c29786e106ee5194445888d120220e422386b90d6a17142df85c10cf22acc427879b18aa2ba409e8387028a401a62ac3770dc2519444687c51072224444580e7005526e64ea8adb2a26020430c90a521564d7c79249b78e56002c1c59513215d22d61e983cd0e562ccc34683c506ae2cac293840d0a5e2be437094651116223444791a5120220e44318445164a22d44db94a126462c4a4dbc72b16662cac206897315b525962938964916b382435c8b130b8a12dc8d38ab28f2310dc2ef43d387a60f343958791062a4ca41e983cd0e561e441e28357081a0e1c45a92ab12eb14bc370946501f6222c4478a7b145a4694480886312e7149c30c8965a67a1344356844d0896197a45cc40d28b64aac2fc86e128ca03ec445888f14f628b48d288630c3209ec988933c916b0f4c1e6872b104d1e461e28357081a209c39ed2ab0cc31a34071852f0dc2519407d888b111a224453d88b51172469448088390bca13342228447267a03e4415867b005319e4014954887e71be48fc866087a70f3439583c506ae371c20683f312ea1cf498e83970f2225941e98d0512e6004c049949901ae016467943d3a63a038c2978cd7099a19ec33c89b50dc25194445888d11221f4c48088390eda20ac2f2937d07a61114223953d01f2008caa449b5a63a26dc66e8013062a024ca4c80d700b2353a4bacdc112e30b443764791a63a0e5c3c88527178e259618a950b12ca522239ec5ff079a1b8c6e394e118ba07641078119058a1a740098c3327b246421f9c3cd0e560f141ab873d0cee32bca7086ed263a32bc10c86770892) (q (ReplayFast.packedGroup 6 0x42841608c332a4a004a3b8d0990d421f9c5738adb00562b9c583827f11d223b435394271866004c3f48ab30b8a42bc592848f010e186c3b847e9865204bc14f95388fcf2b9c57c802b195e2c1c56487eb15d21a3c18780e729261f9c3f494270eea20e407c8e0900fe2c4c20686b90b8a2acc02e8d7d0532035a6becb0715f22b241a68adb071e07449d447eb95ce2b240158b0715f232bc84c834d0fd60c64559911f1afa509a88fcb07195e04044ea8ac915f22b6c0e08b0711da23a4142834d03a241dc834870120e6186c88f47eba1321a840158ae7160e2b2457c8caf050a524c3f5886322da0e34386860d0c5652ec2478b24a2db2b9c0158b0715f232bc56488ed11d2524c3f38811050a0d3456d81c10202353c4ea911f964a074481e8cd905494266573802b223e2b245838af911d223b48b6909906322acca449426a1334264583516d960e0e4c8b683191566509c14f94a2a2db2c1c57c9099966651f4446883916661a34353840d2131447e5738af900562c1c599947d11161f4c3708caf069a0d240e08adb0d4e509c855830906322acc14c8739294943762228900a157224c3f69492a1130dac1b18cdc9a8f211c0128382997b09dc65e812f26a134063768c5d232132f613f828917c12b9e07e8ae698ab0dac1b38cb695cf00ac62a8309063a0c546028cc91a022b9c0158ce9028a0a646958cbd071a4c4c020805d11fe344a65ec02b1322263c2978cbd1a661a3437086f51116240466c84451a4934060158c9918aa0c54664831d180a038c6068d051a4a26444c780fb14ae33666a3801298ab42ac285802b1322263c22486a701f6295c62a8cd919921a3c69580130a4e52640498bc71a2619dc02c86ed27ba0cec680829501ad34062b382bd241933661c686a119b21c34306862b1a4a11142478d030be625c46804c5580560864285908919d2038c69986e128ca222c4468891234a1db42f280f900fe43746648c551a5543764c8898f0a1654f46958c33002601042939323029e47a468950ab805642ac664868f1932142c8448991131e038c07d8a57002634146958d2529320254a4e8d12a15700ac64c850b211226444c780e30d4e03ec52b90ab0d4234146928c33002642be04a840109ea527428950ab99d2142c3538d330d1a1b84a32888d1072426635a8677282142260158ce91322263c1ab8c0d19ae0dbc66486a10e1a18343158d25088a123c66c8d030be61bb4841c6890d021f7a66cc6a10e1a18ac692860d1322263c22485bd0b8a170c6028d13028a0ca418282fd09da13c415d87df0d1204c43768cd90b26131c21c4f25896e46826fdc5c30942199a418c6e1106251f26bec6a1071a1c343158b25091e029410c82d50892057c0a291232022130c203805d1c22014c0128d71aa421d2a6a7c48f010e53426a3cc330296015c04a8401007d3416247808701f24ad4a684cd98532123c2228d0119b2340e32f893d10c213849bc4d018be617e40768295042d33ce40b882299e31acc921865e99b316f42e181b700ba344a66bccbd19d20dac6844cbd86ba0ddc6994cb381fa2be2657cb0706ba2be2607c0e108fa035a606cc0d06ce0d746474c0d99d20dcc64c4ae781f6295a571c2b702b52b667e9911b02c640ca4dbc5630ada1a94a5e48bf8ab6158c2ec486ba6761762230c56307ae15a445f445f812e130a1eec02d013500ae22486a700560f74718873509d613dc28685430cc2122422f8aa125ea19dc37587050be616442f6860d0c161f84a4385df0cbe218441c86b30d622b9c3478c2515c5117e22487351c62143433085430d4e21ac262845f290e177c03395191c7a11844e680af1eb2031c23e90d923061864569825322d20ddc5784461984a2ac402389d288bf1cd42a184891c62143419987e107a60f2413b829706ae11844e68ad3162e2b0430c868d0bf201c422f44618b8626dc521852707b6118455c88831599290e56c8883165d26de4ec8883138921ae22487351c62143433084f70d4e1ff4a4385df2a3221ac18485bf15ee3094578486b88921cd4718850d0cc21ff435385df2a32521c2a184b909120f4c1e4827705360d5c441897515b252a456947fd86660a8c1e947e18666547239ec0471c550f7e1ed84a10b8613f43709465111a223c448928510c6179420b841b07de138c3f080f887bb11241ee8e310e6a143433083df06120ccc033897301f61a9c2ef850b27c245d439e89b70b7e0f6c521473d90d61cf453343df9c62143422487350a86131424484eb0d4e0f4c3fe80670bbe0f7c07d93e08ffb0f241ab82770892198414e829703a21ff497a86eb0e0a1644310860a8ffb03ec28587fd181a303c4dc8a13144e290c30c8f5f23f252ea607ca61192228aa606d11320ce26dc1ed8a13144e070452149b794c2291c473c5c30b7d1ff65338a1f146229fc4db8a4c87bb112435391bb07ba0a8c150829b0bbe38c439a84eb0a864d5c24480d50dd21bac2c8860b059e17b41e4870506ae0f7c2e185c5181a30545ee80870ff90f7e88e80f11c790f768dd839908921a9c39a83d307ce150c1e5935706120ccc24483570bbe25cc60784cd0a4e309447385c521b245248ba828307be0f741aa87d923b2495c1658fd891cf14bc5fa8c0d11ce3052607c6a70bbe142c6578d4b19e2303c2e285be995f) (ReplayFast.packedGroup 6 0x492a90ec3731a09471624a83f1010e471290cc50b062a1a3c96f521789661202906c3731939480607f8b00a3af223441c86b0899f210c4128539099e122497f51c586e6186c98151a780b2035a8ccc03924391fae25087eaa22711a4232860707d542ae00b812a9f574b342324f2d89d246da688c55310d1343e15783469a07514c1804cf386ce3212670c4b308d1330e2c392568f9b0f6c3e68c2589164b4a5fac1450d420e341824bc9820a03f458e4b238d1e2c8a359c8050d652f1e2e285c318152c8e07392de962312c4a47847e961f12c429f4ad78a064c8249ec68f01ce24f2521c667103211e24c5c1ad0bbd1dfe250877e92eb0df4a0547cd99e61f3249ec3f125bd1dfe29383db0efd20c62e28bf48f9b13f429384ce8f033ac46fe80a71e591dfe2e1850713151dc61c78706877717149324055a15651f2015c02b0ee20eec02a43df81020f7a26fc6890d0215c226bcbc904810eee08083ba87bf020c56b43bb80520eec585872907be492457f43df80520eec5858729160a101c22486a70dd21bac3308591184a1b742ec43bb80521a341dd8b03010612442d0837715dd0eee01483bb00522c14577837707bd0eeea488afe80ab00ac3b880290efe0eec02a89d109ae1ca424789d309be49244e644df8892101c2e183db098a45f48cc917289af00a41dd805513a211144ec868d06d6123c30b86f9111e205c8fb84df13a6149c26b89c88aef483c3ad44d78a5e20c202ac029237601543948e290a8613ac27b84890e0a183426b8b0f11b6237437486eb0b221a042f987df15a609fca6c44d78b86135c2bb844507e222d449e457788922c8c1ed83e7075e44e226bc5c309ae11141f88d0308e617cc40a86e51072485a26bcb2325aa15da02ac029237614bc02a8b17161e1a341b58445091e185c37c888f102e47dc26f8b110a4e20c4578444b850a52ea02ac029237612842e185070892112c18c83b7075e0e944ba84d711060f9c3c0844507e2185c02a885d1bf51e065918ad707b60a6485944d7889254541f39121112642ca225c5c30a0e112c25085070f99112e34685bf1c12135c57a43bb80520eec4e4844b13b21ca4a488e29139a13ac27b89d30e0a149c306862b138a09fc6fd878110bd112ea3e888b234a112a3f6c4a1244d112ea4889cd0a0e522c4e943bb80524d5c39484b92376112435383bb15e22bdc57e85c309420f6c1b583e722aa44bc8b8839107260ebc1d985df06520a6485243bb805212e429f84e926ae1ca48dd835d07760c641db83af08961fb45559123216a224e14c83928fdb12e429f84e926ae1ca48dd87ed012e12023f6c5c308920e4c521915d07b646648aa444b86ba14bc22484a116222c5c1f384cd0a4e20c422584812242025c1c943bb86ba00a425c853f09d24d5c39491bb02520eec5e38b1728fa16fc44994870fda1204a49809715822b4c1c9829f04fe430a5e3d3570e5246ec09485c30b7e1f363f58b2e87770d74094852f089212845888b17099a149ca3e85bf1062224c2e2865b08961fb41dd848129ae025c1f3839321811e068d293228eff00ac3b8802913961e04581877f021d1e068dd8aff0942170c22283f10f022c2c3948e29116a13ac9a7893c8f0346ec57f84a129962bba3bfc77f0fae1e043e6802923762bfc25085c30a0e1124353935709722c1439483db16160f9c897917106a6177c2df837702be455418f82d507212cde28684b50a79262e2678823234a46fc43a920093031714359497da50a105a173c2e709e925962aa863092670f5c90c47eb8a4e170c991893f234a138443a8e088f4b0ca4902402981fa00a43d294b919ce46ec5e347a5805252e46738527089246ec3d28ce119da0f6c346949689af21cc40891b8805300a426b87290fd6492407d80f1238a23fc52a47eb8e521ba434486eb062a0c7418484492376150427587050bda182c164898b1372260c66192a917f9135e01484d72376259429787eb1a2e3444687837712651fae25089b90fd634ba4b2d1bb0a1614bc25c853f09d225f468b8d110dc20ddca3284cd0a4e222c447882d234a218c94c896492fb03c407185c3094226e469786e106ee5194446888f112220e494288630bca2cdc07c867700fe1bb494984848053112401487290dd219dc3d280fb249229542bb8a4e8f4b1ca437486890dd646ec2a0866109d61c142f6860b03b60b441678ec51f564404889801d0f4a0d5245ac5f30dd500a601484d789ae14bc07d94b7292229543708377116a52fa26bc0fb296e532426b8a54805346ec071850b0a5e469c34686e106ee16fca3285c30b82222c44688911a2226044be91a5120220e42f284cd088a111c99e80f9005220aa8d3cd2f1a2e52642e184a109c224fa84cc73b0e99348e350838d0e19135e1ed85270a16135a663c29125f132f63508704995f20b43bb4bc7937233824c5c98d1316300c66387e900252b9e25c93648fd7532c69147e78d1e0c3c35a477180562b9c58394270fce2b9c47488ed00262cac3b882950126035c020805911fe2c4a3b8cae70fce10340158b070ee22ba41878b2b0a4e1a3c5e386770dda17cc47688e90026039c6578adb197a34145928401012a1204a4e84891626170c92347718fce42640158ae7160e1a843b8838d284e23a447687eaa2db16242ec47eb852a))))) (q (q (q (ReplayFast.packedGroup 6 0x9f444148d7a676176a469c29501d913461ec84d08c230ca45fa43f79372526209ac13507ee184444387ef0c22234c5858aef06ee1b84a32889110861a9c5838739160a148ca2f8e0309122bfc6be92ff01da0e4c56881d1268d234e44380e30fde1a9c39c80ff19ae33a469986e128ca223c44888630bca03e403f898f1322004c02b93dd01ae036464c86eb04ee122430c8c5a8c231fbc3088b0b16021a340158525094a140ca6d8aee8c231fbc30891bb0052343469087ef0b86338c34687ef130a261c28580e30a5e16fc1bb86e1062a5194662888d1a36336426693851a3118463f78ae48b4b12a42528d0c8a971f4c1a443f7826a1fbc1fb88e7110e03b420685a511b223545838b05255a004c29193dd15a209ec2a584bd08ca036423483d9012a17cc2688b031046126430d93888a974b3c7d58aff160612242a545a587ee1fbc47380ed110e038c07f8991131e33a4956801327ba303464c827b0382169425e80d900fe025407c8d250ef6186c3d782408b4b344c9678fab0b86349424492268a97170c91343f78fde0fdc29891bb0e5238a488f802b0a864d5c37484eb06ae2c044c389851a1a122468c86890d021c1407183f10c1a1f7c981808719290fde3f78a43240233cc20387ef148610345ea852f094a4e5441d883f1082204441c886301fe236446a88d711a62c1400984cd00422be42de854b15c2039c34786b1105219dc33c867b0dda17cc32f85a527ba2b446a7861107ed152e46a88d900ba4ad466c854a99e71fbc521840d24021fbc2529395107a469407f8aff29162c125eac3ed29d22f5257cc05d26ce10f4a5584b70a972b446a78b02893f03fc57f41358fde04d429891bb110e00ac0948bc717fe2c0418e90af1a4216fc67141358fde103409a849f160e3014699831d0b8a16fc674449f8d4e04d439c840d0fde03fc4d188d911aa2c2c2918013093e2bbc1bb86e10dd2519433b84cf1121127e3f78b01093e2bba09ac40d0fde1a9c09a8b071322263c6028a4301c60c742e2931319d233241b7926510e621f43ba854b01f254f403f80410092036425e8d12826b10343f786a701fe268c46c88d51552148c00985c519e62c044738aef26260cec57c8ae101ce1a3c1b79265263621cc33b87c30dda0b7c30182af02694c4e47380132626144c02c936d256a0a92679c5c50fde235446c840d0d4e129429c883b107e204441c926515c21a846198cf2a15f46ec394929326962f1a679cb05215e375c5818aff1a9e016495a8ad0910f46ec98e449f8d1a0ddc3708887093e2bfc2468b03012a527257cc84d15520c545f44ae581fe290e0158d1c91cf2be425e8d7c91b70f6c4d24835897220d2372c6dd22da465c3724893891203723f7c8db11ce0c2418783af074a0edc08280fd11b633cc082802b01fa290c46d84070d4e224c39c931d0b86237c4708b2115ca2bcca3e888f19b2218c58c84950fdd224e896889329494c7625f8faa99e700ac2e184070d4e4c743948cf315d14c7637491490dba465a473c10501fa239a57cc6090dda5214235493d829600fa473c02b0a0e101c49e931d1f5612fc57c88e7166524f60158507080e1a9c29785c325262c745958cf3259e1334574893d16494a4e3948e290a861ba437584eb091219dc2f992930e094c762838b2111ce2bca679c51311da23a498e8b1c86c70d8c679531da626004a954c4e909014a261ae93b0a4eb170c9444bc98056306223ac3db08e92c8e346927495eb18246704a4391b6141c20386a714862c8c29885df01fa2bd455b948706d600ac5568bc5097e13ac2768d7d154e1e84a6786e128fa16fc1a6888b061247343e98347216e449415793c905492bd607e88db080e1a9c59185df14860c642e485310a0e50e40158bc90d1a16fc35c8af310e62f1425f879509d21be4306861708fe2bd25e4c5c9080e2bf459084bf1afa2b341a6913b259e12545944b239486236c28380fd020a2ccc55985c9063216fc57c4a4391b62c8c394934b0a8612e43948e2909d61c1430685430912101c35385df0b86290c88e83af2291290e2e184070d4e177c39485310676203c07e802b22922b5458c83b307e2021c5214b23a552236c28384070a5e03f4082802b156623b44748bc90b920c640098b2b259e133459283f126262c8c57453138d4230cc27a803d08064be416482cf06054be662e91950dd94b3e25992ce936b26d457952a98d4e236c2038512a2271a2c27a4d7d8c1211a2660c36b198124ee49d866691b7236c6be91bb01fa2b4c1b3853115e24aa4394839300562c3425f91bb15a62c5c30c9113259e2b04319834d22514aa68dd853126964a8246dc0fd11b635f2950c02b1619236e8dd8af12376236c46e85310056004c586812926964f7439492a1290e16fc58b511f9c5213aca664d7da5f2041495480fd00562c7425e8adb15f23034234860903a62b246be834d0382447c1c99068a62305ac9e752f9820a4be495446b38512171435952ff80ba0a649b652f981fa23a4476802b00262c7402c8093097a03628f4c14b23d14b4e2e282890ccd48561fc9214a59b016495ac0e9295d3abe75783eca5530414589c0fd16254a8618c831b15554a66129870ca383470470452938c1a33c2926c03702b52f2e07383791795489e1f880870c36290a3b7c0f30ede) (q (ReplayFast.packedGroup 6 0x28b41518be10d1e2db4071850b2a321a9c53d867707820d5c3df886507e6171487c86b71172417a35ac7110d1a2b6c285951914f619dc1ab86b510e61e54a3286e1191d5466a8e8a2d05465462a92c0a5054d54860f581e51cc9475e34691d729e5547e07d8adaaa3b298456d551997c20c7456d5147aa321abc3559146aa33454c3569148a69305ec0b78f62a60716a492cc5ed0fa9474680a81631f6129fe55082bc94fb17340334a7b87821ba2539cdb51bbe079c6c54a6b83461772530c0fb16d9125e1f8849701064c0a52ac017278649648c24a2b8356033ca8b49ed8b0208048e149d390221e548fb88b389c21bca1cec7170d1a0e7213cd51914aa474453d951d14c209e453f48b1862a3822171c21b05c50e2e1f8934884f3474453d951914aa27b43978279116622c4005945b13a60d5c1c587bf0d021a240718a2b0c1217fc5358e331a0a1c149728a7284f3474453d951914aa38c413c8a7d14d529fe3888a7e94fb474453d84eb2a3229543c48a7d14c21c3c224871114fe4626a2d870523121efa530d1d114c229eaa8ec78914f954562e18b22aa1f16a431785570bb547464e980ff13d929864f685310a9e29f413c802b14d5291e19b812f0ba606d250cc27f192109e64e9827914fe286453e868d23a2295438c831b021629ec92d8a611c1221cc3ca947d148d28662a78a1923a3291c4e991d104f229fc37089ed01fe29ec3c4925b0e6a29f453081290a861c44a3285c3091212c444685bf14e64a14078924aa3a309e453f8a4706ee27b251cd14f1f7607a483b4a19a3a2295213cca3914aa09e430495150dd509e651c950f2a3a29541548a2b143209e4523885503820d3481e4a39aa3a28aca87860d116622c439592f51542002c3df897913da291c51c83570c1228640e0827b0d024b94539808715f32be4a51551daa32537452a551993da03f44e9550f916622c4a878a552a2a22c4459950f14aa1c142758e2923a1543e395950f0bfa1baaa8ac72923a1544e38287090d420e3aa87c72b12f238cc38246878d0e162436a523fa47e216aa86c70104d618caa85c25b0b5e488a9e2c5e72789540e229841107c153660ed860aa9af10842ef54d589da0bc409154d18abe17729a7d34f0e3e1c743888d328247048c0ad803b09e94fa69f4812a88eb133423a42b5841650b210ec2b5043a080c0f68e54a9731b4421985dea8ab0064a5c804ea2b701b41d6808d0ece1e9a617c57b0255304e09f800703912fe6286853c9423038402c8012940f2ad45038ab51422301c07e8b4a942353546158ab5110e306c5fc8a1117de0c9c5a580e329a12fe655a94d5185646ec60985090e1e4d5c6108c2707e24a3a508cab501ca53546158887183646ec6098b4b0e6a1984a2a8c2717f230841ed836f1a0a28448ad8be3071630baa6acab501fe2d2aa68cb4b01fe30ac39a83d3110e51541e4829b183630841ab8d0517c551569ab8ab5140f281c07d8b4a8b43123c2d043f587ea041c07e89dc957f52fc55f84caa84f509c5489455160d533e70f8413227153261fd843ea97f144428784caa69f4d3c38c87231ae94d3e9a78d309823111460854bb8a4a4c7aa5cd42b02214c7e281931e81bf12dc06f41bd837a06d4018815ca95f15e42098053295741541f0439d8a06170c701839d0d614366a5590d90c86434aa55c64b0c8a45f2a51c0e706de03e2a50c023002a029c0274f918af2211c4a5c3e10fe61e4a26ec94b1f21106626e84e30831526607680fd169d4f1e0b493c6a92f30f4a05d40b169d5256285831b0d69524e19383c8a91f143c2a2548b82f2470aa44c027044a04faa3dc031031e01929bccf891f4605b47b0494ba6f2252c0f881f31d9d252e9bc8eab03fa252a9bcc1ff040207d47504f919f224de472b820312954de60fc93789f233e4473381f71f69101615b8404a8b71ca437454538d220b8aa1cd5151641506e1b4930aa4ef0e6438a813497971a3c1898bcaa44f1a843864c4188260f820e2c06d038930ee05292270956344a61ad27718821c443468c37237630d455c83f7187549de61b87291c524d3409484eb0a8630ec61a8705091212e42e183db0c1a30e461283f124ed502e07f8ab8a7b31cbc1e4430181d20c029e4c6090dd933b630b8ceca763003c04d414780b6051a9d4c05d2955330624794d096f733045bd533989f24ce29d2c4fb29154b1e24e92c688cf148c233528f892a4a3a4fac71713e94e1e24b9386a3d71a848f54c118e2e304262fc4e918bd4c3e197930ea7371c8c52c51618e461c5c52d4cad81060204656515fa2c2457c31c915ca713065c15553858c52121a9bec5c727054de60fd8e5c9e57392c05e8f2a9a23344433e536d8df21384a3d534f8e2e34d29a3c3ff09014c8e38b8b34a643468c12b8c0ca63b12cc06d531b80220f5c04d84809a03348c84186271a01485625b9214a6270c6c18c8aaca5ff1654097860aa4530f6c91452f186e632ea95ac6090429499697c86810ae21a2497c504b83d6412a4c0c3191301489e25484ad149d42be2e1865e9c5f0a04040837f0c3209026bec4ef007d33ce619830498b7183462d4cd7850e19a2606c4af25b52fd61c3832d25e12be612087af0ef52b9635083890e15290e7178fcb02ca40aa4dcc29926e2035a473c5c32705152e2a5888a9107) (ReplayFast.packedGroup 6 0x13ac3824caf995e528a639d57d143925962f68965110929fe161870f0a850016161853114fe03b4a6e8a0b0016194c0e5870f0a824bd41e984eb0a1a150c37588650e0a17b42c88885097e12c405082a70c62057c36e85b505920b440028c7323060d543ec91d91ffe39349ac8f0a98e71abc6319581159500160508c4118c6517478d8f2f1e6200147814c6396c2170c5ab4c41a0163ccc117905e94ff0b0c38783f50a8213ac9a591d28ca747cc16144058ca6101207ac4fb07b6122c1f880f492fb09240e847bb886e132a3bdd46705a51de6034953485871c3c93e82c325f5188607f8ac688f75164a2b8a8885870b0c38e847b25462d8223dc2c30e3a03fcaa88aca86df2054354897c85bf006462042c3aaa21c3c1b7870706ae1c1463f8b5f03961c7c0768aa129ba525c62487bb05be31b431087a1280a0fcc16142b98b8a0ae216fc70f0e3e03b463c84fd1542312434780e70c1a313c4a28943039625e437586e90be617b434084df25ca4c0c2da8c73010e03e43bc877b08f61f143d7886318c62f2c3d08a7f14360a0424e866304821abc16f83411e6129fe15190da8f7731fc387871f01da31e427e8aa118921a3c5af80e729ba525c1b7870706ae1c1430689451286072c03f884501f21de43e28bcb0f42188463689790dd61ba434092e5260631cc050847b0546436c631462195423124073870f0e0e0d5c38289451286072c2248d0518e6189431084df0dce22142b38a7f0f750dbe63f8c4f16be25144a1870f09de1a8434f869b18920dbc38f80ed29ba002ca4b870318f21bac8ca92f516be039c6368d0518e6149c27e8677090e01fc07c8777234a134aac4c2a30f4152f600880eb2979561e07d8b5eaaf3402c0bc8ff2aaef4d246e6557587ea03b27ffd45d13ba02145ad4ff19fea3c9c117903c8e37099ca0241cb8396554438d4c67918e03fc47c477d85d6501238dc70f0e36368c0e5471b8efa03b46338ff10e362b327f8cac918cf1df40768c670e323202633c77d021603b2628c0ff15751df619a81cb98a21df4aba87a10396171463f4c518efa4bec38e95771896319c0e595750f421c3c32c864129ba002c8c48c3f077a314409c8fff1fea21547ef834125ea0b247f84c678efa55e20e5c77d2af255dc3be958725f6319caba87a10e1e002c1de949707e646240e5558798961c74624518982ae501434f870498cf1df4a6e92fa989b2aec0738a888efb55dcaba877d07320cea3bed5752aee1c3c2a0854324921df46258c7b099a31943d08acb0092039427b8531297225ac62683e7021e31ba626c4890962482463a8c830d22139a3bed5770efa1c449048c4c8efb1c3c2a184890a8213dc92495750f4252e42e28c67269612c4904877d099a1e0c34787112311561602484e6a4130b3ca2d5189943e2b3463b804301ca139a633c70f24921e842e280ed0a8213ac2a1853107ce46243be8783021e1f763888c708f071c44633477d8e2231f2087c7a107b644c41aa87dd0f061df49048049021d1df6244877cab070f6c7155577864e55dc56583272ae603b2ac0c0fb143955fe07d8a1eaafb03ec5b052fba5f6320c38b8c7ea5f71c7497d557baae62b2aabcc0ed0e461c7c63f5575866e55d2a05d40b141555d6199957516c255de38f80ecaaeb0ccc076871f066603b407e8acaaae703f45b05571845e009c8e7956f81121d9c3cc5513aa260e4a9e5c251279555b620980190bf23e42ab5c0250b4605cc0a05569832e3742ab3c01508aa3102ab2c455017e2972ab1cbaf07320404aae8a70aac3093c92252b18a224ac2aafc5110d320cc4973555d8e3e04d2aabd5572749556e38f802aaab31ec440d519d8f8a4672aabc81d10223092aaace3523ed554e2588464aa97175caa547378e6a150a2a2c50f0e6e1512aa8c6850e4e1ba2aa7c5110db5553681e83c120ed552e2888440aa9311f43194bfb97f60dcc1ba8b4c97f72cf41bf8bfa91af163c46b553d94121c4438b8a070a9e2812a9cc11f02360bf2620c579188154d605d80729827169c2f48231182554ce9098443239e153442d442589d213c499d81af084a1772a94c1ad0bb9460e8379017045e3cfa8bcd1791ece05cc5215179824205fc5214e3f9c7e460c2099178a10b1c5434686f89bcb42142098de49cc300647305391a2a241dc118901e88f71dec40b87790a5e0fc4043939108f54c1699f820f01d94a562e292948d77127435d50c98e6651cc36a83cd0be64c12863c35716be431c5a88b53219203b4193951d8e6a0f22864cb5f06b60d7c505880f16c5431e1ab911f16c60dc45a94b73a3de07225b2c9e5005629421b1c363218e2dcc1ad8b64a18f0d641b08b66a18b43148648639218d47868f0807aaa3302bc0548d86a933104c9435465920e241400954198b8e2992855cd2d07b634527b8cbc7140e171c69e436386ba0d8a647c45b250d321e1008581283132160f78f70987b16148554c359b3a02ec7224ab9991a2da41b78c8685bb0d1411682dd1909282e61e8ab9186a323c9a58a0a991f2ae439a9498986b2ae42a78c3f186a282e50580fb169d32262d58a7b883e0faa1cdc5dd0bb61a641cd4a6194c2463489d86392279298689f91450c9e452a35ac6b5196a1a1453d48b9a2023eec0b1901e8d6b0ef456d86b5196e323c1c48c8914c2))) (q (ReplayFast.packedGroup 6 0x238c5e992cb06ae183424d899111da2a844b38915297a039428884971339126e05181090206230a248c54f0ad215b42b785630ab61f5476183351376238c05184910936320c47094730d0a1ccc30488e50be61b544648c690b7a21044318cd69907320c2484ec381461244487810911b126ee24888e30a9e028c4dd8c118a4a304262cc4f918b11246471890f0a9e028c4dd80a5132251cc3998ec3134a124447185690ada15bc2b1855b0faa185c31684c723013b0e47185690ada15bc2b1855b0c12075c4a2862d0faa185c8a8909503d63bea641c109014526ee47981091375028e64180a3066a371a051c0a3121e55444cb4c7587aa247a051c90f0146241c48780a311b2153c07f899081470044051840918ea227447e82e1065e538263ac4090c6e31d41b886910a0a1b842a788e30ad215b42b785630ab63b0c29189109d871f549b54c75881231d231bc4091185028e64186ef0ac615a410c863711c618741ba801101463b0c2b4821903b2158c008815d072e3d2c813822f20fd3b0e1978dc6990722742a78e3a843b51a410e4c7b872e0f12637c0fb11b1243e2a78c6f121e23b263bc101117531d62a7891498e71e7ca2f4c7186be2622637c90f18d704144614c698932517a487c0fd0a9e243a4c4c6e10c2e1bda487c10b1229238e4718c69131203f44874c698812243a631c5ef2565313615481450559312e694861b1939311e11a8c9297bb1c746164b619d861abc7794ad395a61aa435590a71f4607cc75f4ad395a62d843578fa903e63b0a5b0cfd703e63bca569d0d70d5e42b2565c24f24452b1e34c86a10e71014e064841500a52aee10388ae943f179c8144a1d866a1a1486443f58e660fd24e9d2c7249525ae16686d2906b37cc40cc0b51b3d1f763ee8aa3008a2f723eec043008e2b4a35dc6e12a85194e08985a7109d11d66da816b1ec50fd619a83cc86cb185c4e941cb89322b12087c3f50a9e1aec2988005021e2d4462581350e6a4d2c0158c46821f0fd42a7836508ea2b2c0e584070a9e14c407e80ed0e6a150c9a583e718f61ff463785df12d6043a23ac1cb0a62001409a873526ae150c9a584890d1e141c2e18653158a2b1c23a8ac28ca7170c073852f000a194c6348c6b07e231d2329c00500550d962a781cb000a2d84347836501da1cd49a5865315110d962a78b610d1e072c0028a8906ca2d8c394934b0ca72d741fb8b5886cb0394002868f061e382443987951022141c1b28c770a3e506ca46860d16b62d3c1f7883487eb1aec2a781cb0a6200141fa80ed0e6a15042a184f70ca628744ee89c30fba283413c868f062a14bc07184b10b86133496f83f1142d194e39a854109ee150c2a781cb10322b2c5448abb189a1a3c32984b1158a2af40418f029033150c2a084f70396011407d8b6116ba2d4434780e5099a2d842448407000a318c1fb84e716b212c45ad46bb8d76287c3948aa101da31cc2988c8314160014638934b26ae072c3f78b5910322d6a638c6bb143e2a84aba4a1f98e614c40028a1f01da1cd45668b63005631c49a5957e943f31cc5b180050732287a639cc73154203b42a7957a9907203c6398c8301da203c0028b63143f1fbc0808a1e9e1724cc2204c83901e001439a8789070e2b340e5878317ea0f2c4b587a10bbe0a6c02480671c7931ce2a78c828d771aec639451f87e2125430b851f20051aee0028f0b1e5e3ccc07687350f1215041c386530a86072c56583cb09ee0f249a584b10b8609dc18489c30d762b12799cf2f1e160fd42a7927715953cbe78580fd01da1cd478dc38729253c2e5a986e10a9e2d8454481cb0a12101c298800518c6431c5918309063603b439a8387079138fe0b190a699231a0462e4c7398e632442a78aca992314c45058c9101da1cd454481cb0a860dfc3298489097e54bc4e14c918a62282c64889c318fa072a648c399000a04d45444c7d89562862639cc730a9e55cc0e5853114160da4002861918ed31ce2988a0b01da1cd419383cd07921e0c0e5854f0a8609dc1ab848918fa32446394c7d8e6a150c2a781cb0a62282c377800509724d2c15180d50c3218cc33085df1c7d31de346831b2a56421250cc369143131d6266921898cb4bf4882481987e2122c13f861b1bf620648fb4c618f2a204430b849d26d92f1612b82a88fbb001450a802b1439072e3ee8ac1039603b463b87dd18ea31840e580ed178a143c632955d16ad31de0838a1298eb1f742a78c650a6200140158b568fbb1f7492d8ac30a6200142a78acb00562a223eed25b039603b429891bb0a9e041c0028a15143a00ac4ee41cb83961e0e2868e308ca714c40028ac30f1200ac56541cb958214c4002878918ca072c5098b5700563184161c7352695072e07d8b56800b0b0c32981cb000a1c3c92487828ca70b0c3878c75039600142a187dd1e1631f463b84b90962287c329804511fd3c2e38881ca8fbb072c00287dc98eb072c00287dd03961c44161870f18ea0fc40e58507000a287c63e934b251e194a63ac0fb039600143888b628fbb1c445664653839600143ee41cb8ca6072a53fc70f0a81072e5b082c3159629fc0e58c6f097e56020e5c00519061c3c38c80ed1596072c1e483572b020014641871901da072c16183d31596038c298870f26ae0a6c63a8d0514153c0e9c394a29c9b) (q (ReplayFast.packedGroup 6 0x1b1437648ada5ca4b2a450c0a311fa3e444a789510962150c39788ad129a233408388a0929f3e4447e80a307aa00442a7872912b252443728543119a253c4a984b90b860f6c45080611f5301147154f9191fa26ac4abc0110136118247ec95711fa03fc4664f699ed2253414088a69ed309fc14688a09ec3104c1f14f5d89e653527acc23722b52ae61b18ab8990f006c6434f3380323e42797c019295d31a62508c688d671c7c35949d38e22274a3c7c01f0f1d3c0e00a93f2928303244a0449782be125a77dc71124c503d629380f49d870e64aae4e618afe540a06fc05901bd38fe0f9948a9ba71c64a0d4c598a4a31626d7c17b18791df6133877c99af01047304c83833650d2638c2610c69268607489a088c3118405149ab9356028a267c4f9099d31aea9c92068edf14243b744d98e221362634c4fd24511ace18c86b28fd713f43f54bdd891e534a5e7c7112935274e24794ca91cf1c7447349af8e3e4b4a4d6c5272619260638f8980934b4c6c05149a180b647a24bac36b12e91e3e2c3878f0221267e01893ca933b09a49b0499b8b0246124cccfa302e63d824cbc541099125be4b78997179e060c0c08dd2932f25bc6e58ff3030a402a4b7c96f132e05ac0b68e0a932f25bc6f88173214d25be0b4817102de37e24b3c96f12ce4de40b481711f1d25be4b7957902ea05f47fe496f9ec23d740c18f6892cf05840b38e3e92c74e644ea84a7163925862c0927e9283031c05d8ea68a8f46142a39488925f02243b087569257098c31a491b8ab24a72488c02b134923969d1899091a3078482b40a38146244447288d112dd244620488e4921b2054446851e9207170c98f48298d1e039441448f787aa0f5c21c80d1087d231630e83690df122a60858906892f125c02488a8913f231444f48d181fa2342476c5630fa9136e246852509b6138429c92c323ed2396051890291c7060c0be8dae91b7144421f48bf8b8e492a456c3d5097e11921d1c10513250b8630e837b1e95028e05182e1074624623f7c68d0a061b8438994f685c30b841d1c40907451c86084891485c3028c1d182e111c6004439a88c32492242c45f85c30e420ccc3fe83d3113a02740308297008a369404288fc8e431cd4924890b0b86230c00888f700ca0c740248e3d1c161c44904891a85c30e8c47189150e3a126439088f711860b84a2f891085c30c742e2871d0a06004441f883907761ae4170868d1542246a390c8c311c6245424c871d0a061c8448d86e10c2e400c4478891102e210ca8285390212243428b889d18ea4ddc485472187462a8448a871d074615b400882bd05c20c5419985690e56537488090e103b254fa225c71117b90e8e1d188e5115a041c051844b0e421fbc46148ad814623941d1844b0e421fbc45689148fdf04043f748ad925e22723f7d55b0fde24bc92d88ac8fdf22ec63a89a48e7f042c461472191ca042c635444b8146239447680a3089623c224dc71918e1112e47280a3074646ec4cb43a3893623944d7871f09361c849dd84c311ca26bc99a80a3117e238c3f783a30c1a186c22589671339112e1ea85c322e2112c46d939307b620fc4a988391a461cfc4b148db802226844a8945f1a4620fc4b088390e7f1a3c18785008747028c39f93bb09864cd445f88e307aa0e8c2e1917122f61c048ae835d089624349c992c31849112e46d89ac8747028c39f93bb098622fc471899d13362664a2f8523107621044088863258211dc969844b09c201fc495894113a60a444cf90cf22f64c7c38083a322b9274e471894f1a9e242a4cfc99d1336517c420886308962504969892b0522267c32890d10e02430c1ae890a933f274c332473fa776130c45f88e322fa1cfc2e185c513362664495945f107621044088863133e112c23b9181128201fc9c7829121a6274e14680dd1151267e8be85690ab6186c31c90d9129e45fc148860a8fdf4eec26188e307aa15a42b1862d0e7246048b98617133d1c86472849b295a239424d89af0fde2674390896792ce242a3f7c49b11ca26bc3f7852311ca126c4d787ef0e4204142e190350be618249c1828511f51fbe24d80a3117e23942b4856d0ade158c2ad873f0faa24543f793b911c6004445d809d0992020c7a849af814623b647689b291bb041c478449b91ca028c24d891901fa23c224dc5690ac626bc31680a3117e2394471871f11ba242c48d84950b8651f430b94cb111a223c8bd890d250a205c43184bf0936227246ec8e50ad2158c4d7862d014622fc46e955d01fa170c4718011013a23cc7e3889891bb03f446e49af91ca26bc46e80fd121526be88f88e5135e156c4e987290a82150c9a584eb01aa1c149c782610dd6221437482d1041d274e47289af13a61ca42a084eb0e0a095413580d693a715a42b186310e52544a4d7c0110146238c04e801100c222fc39489d3113223c446180830e3e26bc7ac49d381fa246444e80450e3e170c71e49bb913204044614997820e22f238ac7150055259e08187ef1151231624b88c4921f0414086889c91db041448c48e591ca229c051899311c615a42b6856f0ac6156c48381350e1e1f54388892f132e260c2a084eb2696263438289870c1a555a472d4c111b1126e24e85070b860fc44e94497808a010c49544918a220ce497340a389221a54051854f121e) (ReplayFast.packedGroup 6 0x42f658d80fd17513e8e24a831d238222fa555cfa31555399685e916f1f66080c732516f83fe080476650bd9de23f4c0fe91429b97059c6e5451b8a364af24c4c377131122fe2848049117d3e4e2888060924b4cfc4924e6b82ce40126e4ce1f1f7605fc8a446a5a0ae08bc79841f388ae25620f8c6a51b9207c40f98ed29b93372485e46a59f723e4c0fb8e6a8cdf1c0c33786a4a21f50049fb80d6a16713a427585ba9fe741cc1158f1c9d4b42cc75281eb20813b9e35790569d33064474c4eab9d5641dc0fb8e9a9d5707840ef8ed49d3316bc9264e9587ae11fc0514439a9d210e2733c33526112bc62938ee6936b26d45784e5783a61baa702ce571c0a07c40fb8e6c9caf3b547dd81f3217d337e66f94ff16da0dd45e04e4d8a5643720fcd16f03f23b4c0f0907483f307dc0ef8e9883c7399c0f181f903c23aaa0fcc1e320e207dc74a41e383f207ec0f18e8a9b4b08947f14cdfa9fe2e1a36bc86f0dad2fc638b939283bb07745f8454b8dc207041ba854b26013216281853898e717b493c4bf1a39a2fc41008c8497e3395c0f48e84935b11144d64b4384ee032c0588f2a96831ddc1e24ab18eee1e82557c58f0bb52a8e34a954e93ff39342a049fb808a2d02458c4ad0cd11e0e6398f5e8eef337c3bb92390f060e249ec4783853a48e43c48a0705424abc346873526c627ec458878293f754f49c748b18f12281c8f480fb26f22ab23bbc2a1053a1ddc9ce4783950e2d1c5a191e907ee1e0c5a047778eee0a4c66f83972a391dde4588cdf05260a8414e92390e5e49244fd872f15621e2450385df17e2019c2a184b107ce27fc3bb8b41150e178402283151c151dde3c485df140e03ec0408aa7155a521c5558fa32946149c9bc910f0eee1aac7f949fb853a0a8414988b124721cbc92480a100ce1e245f889fb13ff2ce407d8aa293f74fbc4fd80fb01ce2a9c55591c5155d27ee2ef8b41150e01142f08da49163337c14982a1053a27dc4fc88b1273a276c073872f13f64e6450082790e5e49243c485df13fe281c4e085c307b60f9c18a910ea733496c2a189ff0962471450148b1853a0a8414989f72a7a28248e58691111a20e491c938f24b61e244ff8a07116227029c7c9db14024de6298878926e700ac503523985420a749ce444b8896281a558cb4701f62ac28f4c711255d45a62b092389e9b2174332430182ae0564350830097f710fc2624bd997f62f6266fc3bd07860a4c150829d066a0c9c9b9937917ae281c7a68cdf154603ec4fb4f4da73a49242ef85e122d1337e9ce853119be00ac9b18a0099bf4e7407d8081156e3d3466f891d0a852fc64fc8aa501f62cea5ebcbf123d22f5a9bcc29d05424e741e183bd0a8213ac3835373853a0a8419a83bd140e1c4400592af956e282407d8b4ca14f15542af93729f472ab41ed8ab09f1f3e8c0bd81811f1d3e8e85381771f451bee23f84810c1a01fc95786fa8e4f1c9c375534381e22b3a978c4b10a8547360ee9342a0cf509c9bc9067021203ec5ca5067a84e041c9bc4ab9a9ba07521b1c3631572419c1b6837916f9419e9788b7495d74dac8e68aeaa0cb419483386a920bd2bae18b830b15d54e1e26f86e8a7070ce42e986d4a6f3509c9ba810b01fa27ba9baca5701fe279204fc263005a11f4068809ea6db15fc00e83e0a6d74dac55491cd15694dae9b58be9062a301a9b5c30d239a2fba99ac595041a22bc23193348703012c1c093cea6c3400c3a65335841a47948ee81a308814cc62bd817f23094c6e2f4823103914c462aa9428a61b05cc1188d46a60b01ac0b281e7129d4c0e33f8674a5f71824a744d47802a351a64dcc9b19321c7c65a52df90c6198a53dc5a90bda18bc38192df0b1a29ea973c10915150bb617684f494d7163c53552df806a026a969c58f0346176a64dc71d0e46326a71bceef017638da963c0a30c62188c31652c183222672959d331081a13e427f8b30a53b096c06b528f9c22377c1a28dfea3e747cc6e648d3837e079c4699304a4ef061470f5263814e3732914c20f24334cfc00251f3a3e6405a904c22f046e406a903c59526e947fe6f98173216d47ce0bf8f62a3d32f941be8b38a3b70b5419d51d38eba030403e51ab84ba4fe2864c16d2191466e0c6877ca30305b42bb90c8a2ff1f3c3cb517784464f1a8adc47d2a19438617582652801436e2da826702b943660c793f8a1af1d74a9a50d3a7b61e9a868c221278101de11085e903921e9c3ae8076a19f1fec3af807ca193168ca4450c7880e019a856c04f000e01ca84ac2272621421605d804e985f1e1c617507f82ca4fa2799c4131e6504963c38124a08b17b4318503581e23c0a813c0230162013a805c027047204ea801c73b00e93ffe2388ffda77e3e063cc876701193aae0ef8ece9ccf399c7558e8503da3a82755c20303de40f2733ceab208a07ac85c41dd83ba07cc0fd81e11f0107767fe8e6703ba3a527fec1e303ea39527f9d1a51dcd3f5e4cf8d2092a325448d54fc78aaa155c3174ee789f6476a69dcd3b094e12945314d3b94ba12b469d445388a63b9c8b9845722ed3e46208956488a7114c8bf84551df1114e229845b1ddd267eab18d6492b33af476084531d75254e8cd838e929f17a4118894e92a31a6434a8394929f4f3c8ff81c8929b005405f804e91fb06544cf48cd8e72)))) (q (q (ReplayFast.packedGroup 6 0x328e2ef80672292533c7b8802b14c926d692483e7227226d49998ca30fc2177c8a48f7100562cb41ed8b149947328c087533395aa00ac56e4349a4920f9c89c8737069244041e483d3070e55740788e1f01aa019c3f081a103a2043c93bd3271f75463e0f38ed48a972ebc5de83db17491026924854107ce44e439b84090a9631b460c8c8b01f6463c924910107a603c414b945ca31f0ccca5c80672292533c652d3e114c9322e924854107ce44e439b84ed09d626d41bb912d191644041e9824d052e535c80f8aab02e24522645c3bd066652e485f8067155649dc8a44c19a87203ec60c4c6d85360f4ca3d90be98332a143e1c02b14e1152e2a084ed09d649241cb912d0792322c199802b29ed102639b854109da13ac924834907920f4c1cb829729ae540a1a4c54124920ccca5c950284e30b8c93e8270865b23f480f4271865a152c2048873053642fc1e583cd06ae0e1c18487c3166235d468389b119b6038c37092691116223419987d30f8a004c615834928a6024c141816d037e04dc1388c7f2292520c99947c38056358c67d8b1d199e4c5419985c51831152e54d8b8717822efc2a58f1b16ed152e98a83150b8a44041998b48865b337c89683970f8621cc2a59473196a51ac150832d217e09f4615454b8056358c67d8b1d194a1b84346927301c6222c448854b0fa61794636834901f20a8410f90be8f87337c8968397170e2eac5e08b6d177e49cc44788630f86395ca7c8b5e8f872f045b68619177e1f0c4f7946b05420cb49f747c3894e0a0494a8777217d0b8e171945b0f7e164455094dd001649243c486e513fe452444287e126a63dc42f0802b140e05b40b89507217d0b8e3e1955125ea19dc3df800b06ae2a84a6e918f163a35846528ccf05c655ce6cd9076a31f00ac4d9957b28e521ceab9802b26311f0e97a87bf0b2219dc55094dd00162a6c48a891316ee2db4abc903d0c6a41dc1719551177d0b8e0728357062a463c347910110e60ef43e182e3217d55f61b1838f22591f9e5ca8bbf16be2ddc14287e709fa2ee2a39ce5720ee341ca398cb4aaf71bac2ff8591005626c466d8cb5207a039c6828d6b0c4a137aabccb6d170e2d7c0e994f8859b0b3410755759aba0f32ab9ca6d01f62c72ab8c5c7140d55962659140aac744e4aaeca9515320f6c549555593d2041c54a554fa0ce553ca86d24907ce5432aa7d53f215749241f387c1227200ac855553f960203ec5285535a69a15041f3850f22722c5458f83db165954c68a7952fa5c644e2a95d34d0a820f9c28791391a2a347c1ed8d2caa1f0d7c4f1550da81e44e2a82c197203d540e2f09148a9ff53fc690835d19fd53fe1b5837719c553dea6b8f71229151ee199934d0a821e242a194b9229217847b8802b140e06140bc816d1c3e3eeca3d901ea9ab44047dd88b902f623f470f540fa81e2e3a459c4450c2e123c4594e4d8dc239344458988916714b44168813111622cc23954d39d6e532e7ce81e720ad530675b94af9f3a080487d54ad9f6e3b440f390729abf185c6af53ef977e2d242e28bc116da09f430c90bb2a1e42da64bc6190c2e325a676cced19c921de44687c510ed49461df83c1213d315662a93ef1781461e346930b230e0eea3edc01700a250ac99847cd853e1f6a1b7c7cd06de30926e9c6ad20b123161b4835f16cd147e24a85c30a3d2016329879a8fcf0c3c40287e689b3171414484d8870b09fc6e983690709147e30b866710ba20443ca851e8c3b231430e955496ab12541f88b5524a211ca52ac16514a919be2d8866e95d70e645754f618af23d82a4dc0d326bd27fe39489fea663005c998536d88b64db2981c6932605398600c8e609c7f15ec71f549784ae034c48e4c898aaa3222267c523099d20a62858828a92701b4ab85179808245e2a46c30f06362a326d4c0ab1b5132b66568b6f010a2ed2a45c71915092c6e1eb8b1aa8e7070463f5471a1fa415c11b8f30a8df03a40a58302a8d30e445bd912ca8cf4b44a4e545d80ce387aa2bc481014550d63049470a8531804a37542781464dc2a0dc67718b14fce03f8482a7df0da41b58b6ca7b304e480353c7a2763ec40b390149e9b2dfc1ed8b8098c3127430b8c611e994f06258847ea7770a44a9853b9975e2d349c78ba4a74705340da53998b1255a29c7c5c725d14de62e3841aa6ef0f6c5d1451992f21bac37485fd0a314d4e8c4901ea6030fc4245893ea57b154c3a55279a34a4e9291cceab217d40f638285ff1c65215e79388572079101621084048fbf18ac05187dea3d34b9405051cd81aa11b28e0c5110da545be2e38666917f125445f50bd8c364dda707c7290a85357e24784769abb0f241498396910717144414d5b90862fc2655c31d2a8510669a986170c3232aa077c41901de3822251c4a30019354ea7184c69a7301fc66046fb8dc20ddc37d4d1b895654ba651c1c11cae41da5d4c6090f7d2c6e24380a28a3b019c707451b8666548a1c5cba90716356c07f8b1a87172ea48e08d1b0e6a2c6c071838b1abe14b4651827926ae1e249a68d530a82357469c8617092a0fc427b868d0e222434415851d0a35328e8b78ba887170e2c85e8d1a87171ca42a18489249234e458d89ff0c1a447c1ab94dd1752328c07d80e304f20e2c9ab8d52a383153c6ae81011d8609e28b7c0fb1635) (q (ReplayFast.packedGroup 6 0x9c42de887920ee01ac039875b0eae1fd422193db21a215241f1945f12ee2102a2ac4071c3e02f4867914f003a0f648a0843d08aa01f43ad87570fea110c1f0854927b621e483b53db80d640a40e4901f0432087c2d7819124463d1a867c01d03f6116c867936ca60b3b5485f80bd003a3eec7028177022251543c6800727b51e3ea52878ea523163c86bc1a3243542ae05d807c8f1f387c76a801d0452101c7dd85870f1e453c84490ab2282435c0ed81e720ee48bc8d7948103a63d1c2c4901f0432029c8a48dc91a8d435e844929122924cc486b878ca523422413885310b1246bc83b929100e61d6c8ec927f02be05940bd901f22024a042d78f5d0d861082948c0a5014e131c7a3847d243e4c12855c0bf08aa4a1a3c7cfbb1c3e007422d936d04021e3c3fd8dc902ca1d7c80f8779243e3d1a114c22929293e0603490c9004e3e027cdd07700d64342513cfbb0b0e007492b4229a52208a451394a51daa007485f82710a623eec702945d0f1a1d743a38f4721563e6c8a050ab818a42ac03e545d822238fc0af81612292407c2c48dd0a5234a448a08ed5229e116c2bf8a27217e07ec00e822904e214c426580a500fa1d6c8ec863f22a2517464194998ca24522641c5a91905517676a90bf229e07ec92b8fbaa523453c5138655217d320e0d492908453525476a8a27217e387ca4c8229229e4504a2e8015017a09c429884c308de320c43c90771d5601ac039875708861d84868915108fa3d1c011821f0119320e76a8e1f002a42fc05e8fbb1c0a05dc2c391850f1a1d743a380731e8e01ac04b95728453450400a80bd04e214c40fd845b00fa1d6c3ab87f50e9e1d8416f863f22924544261846f08fa3d1c01180690116023410c82250452407c8968c832202060407f8f02a933517451394dea8e7001c4a6545d944e387c13885312aca42fc76a80bd14bb129452e52e3881e5172513ca271daa09c4298947b228234dc8559473095a453c52e9089019e52947dd92e32272161c943840f229206bc2c487f7084a1212a3dc0d5099551ce5138ed528d209c422b84ad14ba033c7a38069126e44e42bf84a9250d517622a8579250d15d62ba845b2931289e70f8ed504e214c4513945d229251cc8a084cb01a602947a380232a5e529470f841328f5529616886e8a8f7387c76a8fbb26a651540ed81e72a7641daa39ced5144e4224a2e91491c3e42ac05f801500ea190c3ad915123b21fd4ab3913923da164c7dd888503b64cc2844c06b00d2422483b545d9c3e005413885310b1246bcab49077203e01ac012945d2282132c26180d3014a11bc7a3822f011a1d8c39d877903b6079c9888a6b1f75517613884a51c3e02fc2c49569203e00948d7907700d6005403a875b0fea1d3ca978e1f08220f84027858326a60b448a94a279c3e3b541388531229e51740528a272282130c069846f1e8e51cca3d845b292b0f9c89c547ba29201a470f8023002a09c403a875b0eae1fd43a7876105be022c89c80ff23da3724781547384e2387ca2e80d31e8e14c4261846f28e6116ca939138a8e701a470f8023014a005413880750eb61d5c3a787610116041407b80ff225a3c0c58082a1077a44040bd816f1f76511c80f4a27a29e289ca34c64f2291289e1388d370912453c51381db040207bc7dd907714d625f49a34a2788ae09c4a2e80a5002a01f43ad91d90fea398489c91ed0b1a3eecab48581144e470aa2ec5310996450405f845714bb12a452e53fb81523d1a9f7c45708b645049bbc42b22714c168a89305203d4d4e70f8fbb1b9205942c49569203d4cce3618122a5af454404f8f46a0170b6c80552d585b64982950c5af252127ee4fd8a92a157115c22a9530a11348bc7a34fbd88fa4b5a7b8cd1d1a560f6c6894f4da11234cc1be8cc89a833d1c0548ed49947185caab4c8b83b60ab2636cfbd1a8212846aa4c19894229b25e4cd1d094e295a513c165203d27ee9508b14883310645498047150d26d6513804913ed1f364e2808713a1106602189fa810b02149fd8081010e294a042c9e5172202145b443499ac600ac6ba42e39792281a166c02b14d909c613882e30a9e09c417182cd0692106407e87cc88331f9c07d84192a56296220cc02b026a29421a4d50d28d21504924834909ee198489c854b136a2fd418d841922012fd65d69377177526d67a68b8488330d7c3708b2306521782166c27105c60b3420c80fd04e20b8c16690ab2a9e04d468f441985c6106416647e7960200ac584441988321f3608086b3026a54d2359c9d70056273a20cd0ab16010b361a486eb28b616444ff911f2492221433086e522724524a0785e1020e10249ab829f014654dc95694a501ae09ac6cd82cc8813279c2e189f086934924330956285c749f483382e306922a6c5ca8b8717822efca3e868d111a20e496a949485c7419c1718349826a1452171c6eb0dd2164433b9067172a2efc17186a1197a1c1c4428357071a1acc5b687cd16910b8e5ca8b871226245437586e90b2219dcabe8b7721060d6481e87e684e309c42a7827105c649241f3913908120d2420c8c6d17ea306464580fb1945106692483e7227226d49ab87fd0c66177c8a8914908323dc401583db193e18646a849b5936a03ec92483e719460ccc3f0910107a6043c72b80f120ee387c0d0918f1f75) (ReplayFast.packedGroup 6 0x1a40538c8680c742fc031914118c60ad404f8063228207d413890bf285a06a40ed87f71daa101c2188acb22710ad67028fbb217e0ad48a480632282055422482ea856b3eec70290bf02aa09c40fa809f0a8e407c0b080632282112415a90771daa006c062807d0eb61d5c8ec8443230a152481445478b5216242f6811b033a1fdc9fc899d2346124a15ac09f00c6450413890bf02aa112476a801b018a01f43ad91d9241e24ac7a382b5203e05842a342b58b5206748d5409f80c6450485f864b22a101de9df857700e9018e0fa806303b61ee485f406383ea22242ca827102aa3b542319139003a42fc224807722a217b432a91490af2027c83b806b00f647843ad8407241e018c80f90c91e8e034495b4063823200c40c785b527f2018c13384b3258d027e138888900ee454432a914903ea16540aa8ed508c644e400e90bf0416027c90d8f47031e1d1c8c0901e80ef07d4444827102aa3b542319139003a42fc224807720ee0ad4322914880ef01ac03b488983ea05547028ed508c644e400e90bf0892289c8e9878c83eb42fc8a7949903ea09c40aa88890caa3e542364889a2a2453c31f90be8eb310dc6e84655886e320a175ced5018a006c4448e3e83eb453c85f8655229e42fc7dd8ed5042e07d480f82eb293107d600d90bf03ea09c40b0899b0f0a1e34221875d143e3502175c2711f76006c85f81f50b0200c42d79409033a05643d0821902ea440417582e5225a43a492b87850f1a110c3ae87591a831d1c31f92d720ed323e00a806926c25282138d0bf1af609c40ed87b9aa763aaa138cd7b191e387c85f87b9228209c4631c65b229109c60aa8c8f1af642fc70f87b91daa00542249141019601f43ad920f0eae110c631827120ee4f6c2a68d41203e00940b5821b027d35062d485ed0b2a046496081910fee468c318849384ce4b1a138cd7b02aa323c85f8e1f0f723b5400a84492282032c03e875b241e1d5c2218c630ec2082c8778f4701b635040118069203e043c0b58225143609c4249808c98c73b5470f90bf22a2425480f8f9b22a242fc70f91410196082c6318f4701b6120c2388a168f730554224846322723b5400c80bd00fa1d6c3ab875d241e1fd43a784430f720b7c8a49027203e00940b5909522a235e483b93db0436153409f50279daa118c89c8119089216bc0c887e30d7a101c25783e1014615242c193db22a641dc2f7866a9af7323c70f90bf02aa11248a78ed5002a07ec05e807d0eb61d5c3ae874f08861ee481390771af6195632a9140a04f07ec2f393db293135ee0fd863f22a252646bcc761017a00542d48fbd1e8e008c0348d41203e05ac112804b051e03f40444d418b52163c216819123461772647ce1f217e05542248fbb002e05dc76a8e05017a01f49f6875a94bb005c9ef933092ef018c01693fa905f15fc647478fa876013a361c2eb22590bce17984f48bd710dca3d4229895a29720aac155227253a41144457802a1d743a9947300e509c600a87792132409a114c155227208a48a78271085624dca34914084e33b5411481552272453c962827087c7081c4be42719c3e00542038fbb040209c485f80bd02ee25843c6875d0ea642b2138cfbb0402387c00a82710a620f8c8a0842922924cc43c6875d0ef23d1ca4d897687c73eec10085811c3e005405f84570c7a01f48a8875b23b246140af8dc902ca53542c692250b52407c7ae86c3083d05561148ed50f1e055497190bf219e453c86882290f1e101c0aa92e31daa42fc867914f260a10dc8a4848904e214c443c90771a8215e403591e1089e149400e8d791af61d1c10f875b0eae1fd422183e30392517c2f5882f10754c1685f8ed522824344565c455018a0074565807d0a9215e43ab914908860ad49ed9076a19f101c9f7857f03f6433c56591e1015645040358f47260a41da971c1550f1e4b8c8a792eb8b2a083445752e382aa1e3c0d08229080e3b549f792e3228210dc8a492eb03b607bc45790770b3247ec80f82cb22021b540b8914718354bae2bf82710a62478431c806922a2526c7a352e3a5c6076c0f788af285a41dc2ab914924ba3d1c15bc069056d4b8e2bf91e10c7a01ac034915120ee3d1c869c20721dd05563c78ed5003a08a420382710a623eec2c38155217e38145659141086e452471f878d0eba1d1c6a0c6451e8e4544068935e95970074062845525d601f20aaced504521e3ca2a914f1f7605540f3945d20ed0ade05692e282ab3b54114878f28aa453c8448fbb0b0e007420382710a62478422a9141086e10d48a4945d20ee52548a881551e8e350486983ac82ab00b4a6f815f02fa059c880901f1596093c0aa82f1056d537e2f481110f0a484c2218c130392407c10c8235032a2b2ca00912d05f60adaa4ad49b11fa3d1c80f81672a661e14088545d841254ea8f0c01d23c20f82a2acfbb003a101c9f7936d04021fec3af807d00f601ac03490771e8e4c140619140a60b10dc04f914912ef18e48a8478f8452101c76a8e1f0f1e42fc05e9305219e453c4bb90d190f248e24bbced50452101c3c790bf1c3e02f4867914f260a0074a2a8977229243443ad874700e63d1c0359077041643bc3229150a1a306143a78645009e409c8a880251e8e47d480f49779daa08a43c790bf080e387c9829455091202f4867914f003a))) (q (ReplayFast.packedGroup 6 0x1ec15a820d25d6387c2ca90d722923b548449139299e15e405d9286856b01dc031807b02aa11247dd82eb02be0cb470f88fd203e059c8a487f7080e10c489c85e7003e161c1f090770ff61d7c76a81e705690cb67dd85ed008205946e49353203e16a490f91a325d90bae7dd807b00ee018c0aa844905d6387c2f390771daa006c0f382b50eb647648c281110af644e48a481af08621fda175cfbb00ee018c03d81550892005c196901f004a1d1c8a085e720ee3b540f382b505d61d6c8a4874f0b1216a44a684070aee54a488047479f7601ec0aa844908c644e476a85870bce41dc0f382b5268a49fa2f3c07b00ee018c2bac2090496074a196cfbb008201dc03d806304a216d4822832d249e05640cb9149290241dc8c782ea865b018c03d80770b6a0944822815523ea12bc76a8f4727321ee203dd14f00f645243a3807700c6179c70f88fd203e0cb42ba815f02aa453c76a844901aa525c4388f4720ee01a411781ef280e1e9c3ae91df00f200749bb89768bcf15d40af832d02aa018c03b914f00f6452476a8449002a05cc0c3901f220226748fd919b1e8e41dc89681ef23be47bc9e24575865a018c03b914f00f6452476a85751c3e23f480f85a30e8e23f480f81a101aa525c7a3887120ee179c0f7923e90e3081c12582a68aeb453c03d91490aea1d1e32791408aeb01ec8a48575203e168c0aa806300ee3b5400a832d08921d1c7a38069014e01d43ad920f108e473c10c90770feb081c42a474780c6525c03b457582aa018c03b914f00f6452476a832d0892062c4ce91fb1e8e41dc03680a70aea323c89c86c3880e4792196c07b229201dc0318fbb0d8637240b3832c8d8705540318077229e3b54100844913da1e343ae82b520ee16061258634813f010412885b5031605648ee80212272533c16f80190ff61d54a92804e80f7453c03b806302aa16a404f901f1daa1b0c03d8a6b10e2018c03b87f520ee07bc03585a925a60554224801502de477c88087570886501c10c822d225a0cd4195838e80f71b0c0af815500c6027c80f8ed5229e11247dd820102ca387c03d9077042a179c03582b50eae110c42d94071e8e086406782a680f7027c80f86c31f76059470f815500c601dc76a801b229e08040af85a90892092c8d987471e8e468c03485dd00f616343ad858122711d1e12580cf07b91b0e0aa806300ee027c80f8ed50b52453c3618fbb14d61fd483b874710e3387c32a843108d91d1e0aa8449004a00543a3875b23bd1fd6103939e8e8f101c3fa874f26da253489c842922811b0e0aa806300ee3b542d4914f0892080400d89ed0f1a1d7415a807d00f641dc034824b23663d1c23e914108da02fc7ca8e1e8b03007c2c0457d835a2ac41554577804a151e06493ae813f01dc2d4806302aa09440cb940502b200f401d839b0aae163c318924f0c6a12cc10a82a680ef018c0aa844922a2027c2a392eb1c3e15dc8a4857d203e05cc76a9089002a01dc7a3922f27223ccc9e791390f26118c39d9141017e01d203bc015014e01da2bec5772292018c04f854725d6387c10681550892062c8ee8ed52272533c8448579250e02940538f47049e0a9a2bbc063013e151c2ca820d21ad151e04f80631f7615dc2a38f47245e4c9a2a3cfbb0d8645242a3901f02ce027c8a8806302aa11249df87930e763b54844801b0af9151e7dd8577264e3eec2a38747013d1ee68a481550892387c6e480a7191e1054a67846322811b0e2bb8fbb0d864c9a3acc587003e0594012841112964eb2361c15500c6027c7dd85770d86407c8a88449245e3d1c013823d1daa422400d80a900ea1d6c3ab920f0ec24efc046815f1172059423784711c3e450406a84372972265a361d481264d15de7dd8155089215dc8a4857b0eb241dc361901f02ce3b5415a934523851b0e04f82eb1c3e45442f4854700c6055422481950f4205f48808ed521120ad43ab8443075a07247a38219046a1b0ca0042eb82aa112499882eb0f191d667dd8577229215ec2a3809f22a2018c9178f470e8e407c0b393bf0f261e1c8e18ed48e8f21c403145779f76027c8a8806302aa11242bb90770bd21d1c9c88ed521122dcc15a474780c645440aa8449243e3d1c1d687a705d71d74175457780c6027c7dd915102aa11249178f470aee07d480f8027047a3b54844801b00f61d6c3ab87610b0244e4231914108e202b40464581a3b2330a2bbc09f1f76151c031922f1e8e454470f80171daa1de43ad920f0aee0594a40901e8aef1e849df95048a8f027c8a8806302aa11240ed82091daa41dc84485e9056a1d6c3ab91d9088607241d69391046a3d1c896921f229215ec99891c31c3e057c0be80cf2466440204fc09f03b645442bb914f0a8e4a440314577813e453c7dd854984023b5204fd151229e027c2a3c63922910bae76a82b58036482a04fd14f22a2018c0aa8449013e163c0d18ed5056a387c55d907700d60bac80f931b0f4e1d7403d801d1f2a44e2175d1510eb218f48a042b580c63b548a881550892005415a81a30b1e081c90d42b5a0ee01ac03d875708860eb4a038f47243e4e4204fc06322a2453c04f8e1f035e18f48a080d504e310dc03341f5835e16bc12293f8813f3eec2c08ed503ea027c80f41f5802e0554224816524fe1e343ae90aa813f3eec031921f1e8e) (q (ReplayFast.packedGroup 6 0xa5406991539fe600125e4c64712451ea61298709269e30b437582ad0c121ea45e48fb1a92a4c6a5e4cfb1145647423d4c4891d2a1ea42568bc89e8b3b545158e3e8c3f350430f8cb799364b2c64ecc9d0e461c6465b4f31a2a63c4a30fcd41185a187c7898f1d1e863c142f4816302ce3cc479f8f45269e266c19d4f458d923d142c28e4703ce01ac00d925e985b234c9608c09a5a61c7c3918c2a91a7302439187191859187e30f93051daa234ca2a53058c3e0a5400294cf24c703547f9c9230c8e52b230fc61f16361bac1568ff322a202a43f2c6050fc93fce37582ad0c3e2c6c2c487e51fe610949e980ad0c8e3b42212c589084a4c127f9c6eb16360ab42c490ad0fcb1c8c38c88b7207a2a0a30fc61f1daa51543f288d381aa191c9e347e596361bac8a880a90f530ab430294728c3f234c30f80a91da1187e37588d3014a0ab42c486470c3e109498293d28c3f498c30f8165014e397230fc6eb24c6169c013909903b609d46a08ddf1fe617a43d187a9241e1f940a182d529aa11bc30f86ef072153560528609098d4c1621b9304a7a702a47655263a4c639d2469c6eb0b122c6ca3993d31f6e41cc4698ed0a7a71bac58d858928e60a54002864712464f4ca67d1c32933526496083f2a9334d3ca4ac6c90dd151ce15688a514ae40f48b054699e3a3c140f38e46a8ab406c8a281671f6d50262c793aba52250ca7c5c2590c69215e2d793aa8bcf179c42b4183830642dc84f81871be511d623a8f8b1be605fc85b540783360f329fdc191086e53929a9d3b51d9942669a99098a52316bc9fa803d25214fbe0c588af0aaa4fe21cdc58f07354fb6977896a9afb1a848c4483589e635f20d8c1b107991d1e3a38834a7bf47fc6f947478e8e02bc79353dba7b608b474580bf20d94f6e89180bf1d8d4f161178e8aa75f54cc3c25391a77e1e6481ac75320694dde2d4847d23654d4e99993459d96029c79e5333817e02cc7234ff19e7a08bc8364809805e202210dc21b1fe147fe05d8ea082db47fc0b6816b1c2d4c9e993816b02d2381a993cdf302de427a647c32d191e3e2a50fc025143d42b68568e47015e362a98dd1c30bd638fa982c487099145468a88e74a5db03246c552e38a22479264ecc9d0e2e326296bce751b9a02fc80a495b8e2e256a969cc050e3a301a960d2cb04aa2f4a604cc050e2e3022948c03b073549fea7e84c8a4af377c70c81ef1b15265ea5f8997157d493e1939128a48b1904326914aa3a3474487b42dd9bbe373470882dd1bfd48ce82b90fb03d23e72905c33523853ec67d88e14a41328bc38e8a2ca3c30ef48f051f38b6612028f7c3bd1c7e1dda8f0d1c30eed477e80a906d046244fa8ecd2b70371474e2558d3aa387470cabb9004a387470c0b293491f39470e6da81631c0d46ae80d8fb702ca386a8cdc6572285461619a8e3ea17f317caa54f479bbe3d1c70d4e3f9c7e42fc87c81631f653ec67d881652029426670a8d8b015a367a4dad099228a3cfc11f91248fbb1f744da89c49fe73fcc70d51818d5e4c6279cd18122621054709423384663ce28c0c40f0822385a352c6a52009454e79f81671e09454672e81671d9940a68149142a27344ec7d8817f1c2908ce1198f13045a3c72119c23904663f8a79ccf39202208bc834512d9eee3d8c1178f04a17f42fc71f5129a2523ecc6da81871f3944a6894817b02fa385a894d0f902fe381a874d14520de08dc79f50d1815e02dc00650cfa0d23eb40f49126a17f05c40b38f9ca15b02a405d8d9ea157055c2aa921aa14f3b4473a82311d15426684c817f1c36367c11f8e10a1333edc782823f1f593b5676a91f2a12b3d0472382011e0942261008ec682b7266c12690a702b540a67d981e920dd3b5676a816702e636d2813c86f0db5407e78281e91e393fce6ef83ad1b3d3e6e6ef8e1b046e367a7a3c2311b993b567d98e1702ca405a6e8ced51ba2406c11690729dab41a4894823120211c2ea88870b09d6550271fd0171ec605f48024dd1847608d47f14dc9a27a3ec41008eca9b4b39d40568f129af714dc35a4d419a82406c7f182371e2535066a092091af308c47a14d41a0e608f478e4cc3a3ca11aa647c1651be5321e75080a91e4d22e62d4812c82f32b2c45c416182f205840b68fb282f33d8c0bc90169907076c0ea496b92d61b6a631c6592285304e6028103167d087e05a8f3f02da3c4a10dc21f1e3a086c7894b7384d60f2a10fc21f1b492b2e06580bd1d9506f60da85b503792ac692485de944f30cc181407d834e0f3203cc079000601f23a0c09d0ebe1d0250fc015009d27b60c683cc93370e34a884997a35a1b4a4bbc2cb0799252e1f9934e9173362c0628008911313a42434871a492019a40cc66b10de1b6c27485ba8f7306140b590168ebf00d404e475b8886304a0a7c14f0025060e0c18e17030243e20c1c1850306381a3a3c0c710311b462d786d12665179e7f98221043e3d0a2bbc259079511d623a8db5030a3eca23ac17902ee385a196c47502ee05846e642eb880e131215ac199079905562db815c813f101c1f4407b84b6491203bc6492295018e031807b056a08342ca807702be486a03bc06300ee01ec15a820d0b2a435c8a492eb1c3e05542248ed52112005404f901f004a0bac2319141017e105403a9099009d0bae0aa844900c6) (ReplayFast.packedGroup 6 0xcb63dd8480843f1f9411986eb00fa17b4469834f065a05840b681190b2a087c90d94350d0a52fc369805f002221ba196c34f0fca01f419687470caa0eaa196c6eb00fa17b42d4862d0fee468c1a788d30fca0cb43dd83aa8fcb08cc375807d11da1f9412b90a7019e399c86b513f800a448e49186571455435e46982a5041a3b52853c07d0fca095c47682331cce0aaa7d9d21726211f9611988ed1cce1f926e8c5112642374436d4f3d9bbe079c6da4f319cea3b346c58f331d91374634b862c8fcb23b403e86eb11021f9446985ed1daa03548a893c71ba20a5431993470c5d374600282a50496195c53ed06f03ce3eca3f2c8d3055a0d3c10687e491db1bac03e85ed0b1231cc2d487f704ae18b499083f9110a0a4c14a834f215a17ac24042338dd601f4a41844b046637440b0423388964d3ca4185ed04660a8414d86330c5e0ffc98884b30902033c42591dd1da908ce225934f2906187c4768209041a47bc1499151280608cca4b80c3278d23b615382570b9a1f9679880a922a104467d9811122610eae1d587e514f9087e1d5821f14f916b61eb9456875723b4723407d80fa1bac1d587092a8e16b2793c6050fa916b603e85ad0dd60eac58d85ef023a1c1471993071e8d30b6aa3870894fb3c9c05690b480fb01f42d68f4692d71bac2f7811d0c0a21bc03092fb0a224e5c36983fb0cd523b675080b91d95173697590ac8b5b0eaca2e86ea869f458452b8719150506ce16581ba83634f7c8538c2c80fb0eac37581b1036616241a7807d0416486a1a7c20b0b124d3c89185cf243506ce1d586eb0362082c2c490d6836306cc2e6834f036216b2212c4310bba3e64644434f8b9a1bac1d58209227e0eac0d986eb245e2c6c2c485ef035e04741a78d7b14fa15c21a7c3ab0dd608240d981af245e17bc1a784250bbe10c423247e5818a02ac79e45cd83661bac1d585ef023a4d3c47685ad0b9e1734068896a8b9b173c74a8f448b5b23b40d986eb0b9a18241d582090b121f9421b84c301a217742d6848691db06cc37585cd0c120eac10487bb0fc91736375953b075506ce0d985cd11da52541e651538ada1f520d9c5cd11da0cb446994950365448e2f78d41823a174e6bd87d48b9b23b43758589075617bc08e8209245e2c6c6bd85710ba617342d68d412246121c89f84c8a2471bac1d58209224644fe14d8e56a24748bc9059099103d35061d5811d0dd617bc4768d7b245e2c6c2e988d3292a470a476d34f11da0cb43d4844a91db4d3c37583ab0bde0824917834f11da0a5c72b48ed9a82177c25e88ec9a83426406c861e9597350489190b515963852891c0bf018a37ca853c0c127bd35067508acb1b1525ae58d8f4491ef0cd46a047b98b2a046490d92ef0bfe25aca8b806511ee21ba0b6c16d0f723fd281ec7050d3e1a6c2ca81190bfe1f527a3cf472176190485b4f478c9219648a247b982da1ee26e8c977269d1ee63dc8dcc9a834c9c6e6900503023fd20bcc1791be63a8405f90b4985b031c6c54bc9a6ba2cc24adc2a3038d0eaea5283aa92ab190489f48eda15a187a440c20d038d0eae1d59228903300cc243461f9102187a3f2c7e50c8e197485d47e5a16a192489f47a9866606ca1d5c3ab0f520a8c14c8cb72a2637423d4c3ab0fca0a7400287a915ca30b438492cb0e0a0ef434d82bd12ba206498c92ab0e3a07049948fe305b2415a40cc6b50e3a4c623f2cc2d055232dc6a087a90dd61c142ff86050d361a7c9d887d48f5330b41d586eb0f520a7400294ad0fca25544ad93b106721a1c6bd85fd11da0ce49c185d31031256e1d58c2d0f520a7400294ad12aa190432389230996175c5154955a806429c320861912aa02ec7a381af202e08c4837495591022a0a3f2c005295a1f946a09403000a52b41d586eb1af617f46478d4128062c6c2e9895b12a91f960028d5317911ea637582a9196e4d3c3048dd1214e1ea4265955f07291ea63758e9523be1ea406187e49f63195c32391449af719fc3744c2d87560a5c8334a09816e30b2502c331071d0eae1d59228903f282450243ab903e0eac6bd829b054200147d88d4101a63fca7d8cbe10e3a1c5c5f192cb17c935ee40f939c991f1904515cfb31d9a079c83742b385663eb2504c7171411207e91483ab103e0a8400292631daa207c1d5829b145635eca4a8c8e9af70a84002829b238603544918d7b0791323e1f99402945735046e880cf077a470a40fc3ab103e461440f83ab066a28ac8e182710c8e4742515d01b1f6e058c87e481f8756207c76a8e3f077a374438483bd280628ac13a481f87561bac1f9881f0f22323ca0191df0a6e187c32380c31da1323e37583ab07e6207c3c8829322a530b60618e46903f470c1de8dd1280646ac8e183bd0c8e1af42d585df052609d400294b1181a248ca5c881f013924b638e932291031c5c38e8a848c3f4d6c540416182c23fd444090b687570eac107861e865b323c1968ff48c3f48641d5c6eb0c3e0eac15582a5196e034c06791df1d2a14dc61688d3125a358e302903c985b191c8d547a98a6e030c52b43ab8f5230b430f83ab019e470ca4c8ed48757094c384934f185a1bac15686091ac60eac98d8fb114563b521d5c3ab2245358e375860909123a543f287230e32129c6b14f458cd61ba23d4c61f24be30b43d48f44a4bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18d42f58c9b0142086a2f5caa30a220694a64442382f201f437583dd0bda11f40ea821b193622846bd88ac85bb04640d9828107ba05e4375807d0bda182410584c726be132c312821b193622842eb866b05b906ce14086eb00fa17b40d984230c5217aa211c07d084648a40d990ef01b918a603e81790c4a108c914811d0dd617b4793869b18e21c1a211c1b305021bac03e85ed0bd61bac08c817900fa17b4312842310961ba41ea84de884701f4375817905020f7493e8c9b0c4a108c04a8595023217b444293e51e4d108e10d820b10a906ce14086eb00fa17b431486310b5206cc2119475036d06ce03e86eb0bda0a0431486310b520f7493e8c9b0c6a086c06881b28e0748dc3a64629850249f403e847d00fa0f744768c9a8bd718c429ac5a90cb9108e3dd922885030f740bc807d0dd618ac31384230a6a15d42f584c705020eac135821e8bd7189c31585ed0c0617ac10f92c7023a48a22f5c62b0146098491481190a3115d62ba871d273515d652b871f150114d603e81790c56189c37585ed0a6a15d410f9229023a4b1c983865c8aeb09ac06e453580fa05e4313862b0dd617b429a9229023a0984963860328ea481a29ac07d02f218ac05186270dd604642ca821f04d614d428c88848a6b1824a3b442380fa05e431580a30c4e1bac2f68bd304c248a408c8f4487bb1ea4314857502f21bac03e85ed00160ef41ee82a7041a47bc304877723c216a435e85eb23a2269429b8f45116e4ec450443dda94a18a414e86eb02f2002c1de87a90aea01f4a36892503720f74375807d0aea18a43d4817900160a74a52800510ca51b449284231246173490486572305108e314817900160ef4a5286eb00fa15d43d4829d10ca51b449281b90e062a8429a843500b6108c07584f48a6b0ef414e8005124a534c2f985352302460a29ac27724121ad4081853516de239c5b549258b522084822916d095e468c53d84648fc73fc480a47a98c5205e400583bd06ae1bac03e85ed05422ae455087e30aea1ea400282a304ee1834a6989230a6e1ad449280cf28da520c71f91830d5e281a492d1c301b22fdc5f68b4900fe070457c47e38c52035406986eb00fa05e42ba87a90542001415185ed00162ae41de94d3238651b4a418a070fc61abc8c147a98542256a314c6290dd601f43d48deb290619723d4c62902f201f437589bd0cba1a543fb86d78a224082314c6eb00fa15d431487a91bd61b5a476c63504351f8e5f1871d17c11ea62f685a90d7a45b4318843708fa468c97f87a88f7718240ea46d792ee058431a89248c53399c0bc86950dd601f42d489bd0fc610cc8104575a9ba05e216ec69523810a0691482630755087e2f681190b2a4b1a0bcc21f0aea0cdc4ca86eb00fa17b42d4821f0aea162416e81790352350491441798dd601f40bc85ed0b5218b416e8c0e82f30b742ba821f0dd601f42f6817918e618bc2d882810dae0ce431481ba8daf0b74375807d02f231cc14095490bda18bc2d885630aea087c1a78acb005a18a40d2922912d643ba314c6db0a224ada140c6eb00fa05e463985751cce0b741a78179193a0a04643417985ba15d410f89bd05ba15d410f86eb00fa17b41a7862904c648a408c859502f200b40d281a90daa19fc3ea85b11f261b6a0bcc5ed02f211f49af862d0992118c2d48511299118a61a782dd0aea1bac03e85ed0e8e0eac36b86050c1254dc3dd94bf098e18a48a9927a8daf0b741a78005050e321a088d0171e7e41bc9d78110872b19ac36b42dd8aea087c375807d0bda23b4917825718e618cc31795490b620b7414f82a3019e0014988884b16e6067c1988923072a14dc1598c551e9a2e525b9c6db25c606e216ec07d0dd617b447682570c5e15942b191690aea087c5b9807d11da095caa486eb245e15d410f8c3b03560cc41c9834f25ae0b0416e93db193930ee375807d11da095c6398995a61215d2476c21f132a15d4375807d11da17b4317856508c245a45b9c6852705265603e86eb0bda23b431785b10b6618cc6398575043e2654106829f0c120d3c5b986db0a2206e4a3d8480932b3ecc15448ed8aea087c03e829705320a441a788ed132a2dce0d590ac932b35ec002834f04aa092c37585ed0d0e22146e8899502324bac3ea90990c5213224cac6eb0d0e0d3c2f682b329a60e9c61d8923099218a43ea89950e2e263a476c21f052e0a641a786d3835e42b22bac21f269e37ac9a7821f0dd601f414e82970546001463994030c3e15d4aa486d325d617343f2cecb01763852369c07d043e4d3c14b86eb053a001463994030546187c2ba9549245e248c2e6c0c30cae3b322bac5cd04660a742f681d7225a079c0548f1c846739d472385752789087e375807d04661f9410f86d311da399a47bd13b1c2a104c89748ed96e631ca369c21f0fca08cc03e86eb11a61b4c476816d005a1ee2476c6eb0bda31cc2d4862d012e026423e834f00be2b2a369c8d302c231cc1319228843f08cc10f88ed1cce234a32ec6d30cba195c85b48ed843e1f9411981610d0a0b2c36a481f8cea4642369d0b50cb244ea196cd3718d9087e10f86eb00fa17b42d487f7293a18b210fc32d043e399c119432d843e1f9411986eb00fa17b42d487f70c5a0fe48d1832d11ee1bac03e85ed0fca16a431687f707f2468c1968747103d) (q (ReplayFast.packedGroup 6 0xa045e98707260e3024350942308e9087e1ee848082f3087c0bc807d057e0b94384824d0f750b9615f821f163605e403e86eb0aee1f949a788d310420a9465b8209041a18242ff82e521d21f8c0bf8f9b06564fda172d43305ca189a410c577057e087c03e8245052a001441082cb096520863f2934f292a15da3f2c577057e087c0bc807d0dd60a8414d83bd066a4a0422594030fca4ffc4da47e5864e42aa2bbc2bf043e2c6c0bc807d0dd615dc9a788d30d0e1f941528cb7041208342ff9471072a43a40be87e38fc63eda1cac11b0b5e177428883948fcb4c2414a8005048a093434385af0bba144490d94d3295a0acc1d386f124d633341888b0a8aef0afc10f817900fa1bac150829b000a15dc940844b280652048749471030e05f47cd93ef295a1f8e78282371eed15de15f829b05421bac0e9807d02f20afc150829b0fc6087c3758687000a15dca569291191d1f8ea238e668aef0afc15080050536087c0bc807d286642ac25942bf843e05e403e82bf0aee1eee6be8704857f1bac03e821f0aee1c2412c92290b2a2c6c0bc811b1ac60afa2bbc577043e4d3c3dd94951e8d1eee2bb8179269e087c03e86eb26121b4e3438b1b023616bc2ee8511072a17fc2f782be8aef15dc1e6821f02f201f436988571e8d1b4e197910e8aef01f42bb89772451189e08d85af0b121af4313860a857f486c914421f80fa16d437585ed02f2087c128862f057e1b4c12894050d421df438346d38dd601f412882a5041a16d40ac80110bda18bca0286a111fa046c302870724de4a44313912918110afe2da85ed04a218bc5509404843f01f40bc871b0b6a1bac2f6811b24521654369821f057e174e14085d3269d0afe2da863127f24c7210fc71b245216542da85ed023622143dd8281043e4d3c8a982bf0c4d1eee2da940519224cda10fc5950b6a17b408d82670502087c9a7949d0fee1ea636a867f0fa91c6e12e86348da701f40bc86eb0bda0f2c2da871b04ce48ea249cfb112a905e60bc8493053e001403e819703161baca4084b3991e52b2249c179053e001414c807d032e062c37585ed0b6a18c4a3f8a2b092612cc32b8922892705e414f91bc843700647b04179843605e458d807d02361bac9658d630da6124c391cc9b03a6179a249c07d043605e43848259245201f40c88f46850316d408d862b092506ce00890da82f3086c0d9863502f108ce2ad915282f301f40bc9228836701f42da86eb0c56097413381b2843701f414086eb00fa086c23085eb0da632742f385ef269e08cc2d78f468467046c119816c8da701f414083cc8c4f21bc335881e8bd7046c2f685b51f8e45a42b845cd93da01f229acd7b0cd64e0a1eec4e909de3dca10dc07d0292046c375821b245217bc12e825916364edc9a7823302da0a060cc80d68467067406b421b80fa05e60c780d682db19ac36a4111875610dc3a3407d8dd60f74088807d11020a044a58c09286238fa0b0c5ad0c624aa493d407d82f204441ee86eb00fa08cc140894b181205840b685952436182410595170aea0eac10d84c70c56326a16bd4bf179908ce08883dd05ae08cc4a5865c84670b5c375807d02f20f740888535046619745e987f70a2249ac1c7453581ba0b5e08883dd02f21bac03e85ed0502252c604816102da04642ca80d12436082c10d8c9b0c56189c0519386850355440bc42338c56189c13582630367087c914411183660f740bc807d0dd60a0416b811104660aa41068609293614d40d586d30aea173489d85eb21ed1b4e55191d88a6b14d4352c5750c531f9406192ec8a6b14d40dc4233a86206cc08880cf05ae52940dc411185ae0a040d983dd0dd608cc1548209022218a40d593091936460c32b87e28c530444375828103660f7411982a9041a0b5c0bc81b9213215d429aca0517a50446375828103660f7411982a90c12083410481db05ae05e40af84cb0a6a06ac2158aa30222326c35285eb8d5e462a29ac6eb050206cc1ee8233055205e416b82dd0773182434a899684670b5c14081b307ba1bac03e85ed053e0014119853525d606ac0eb892329a614dc1dc86572306326229ac0d9046706cc14f82d705020f74375807d0bda035429a89650892118c37485eb193608cc0eb829f000a02940af91830c52067c8968f3d0036079c7f1906b004a104c84e82de8c530b440dc45eb82f201f437585ed050214d431885b10e0e06cc06a82d707ba529450281b88a6b06cc14f807d0dd612cc933888485af0f7483381b30dd601f414085a9208a0b5c23e922f035a068c1ee829f000a2084a698923109614dc1dc83d5131e4b4216bc1b30dd601f414085a9208a06bc1ee82d70552182429a83dd0dd601f42f690990b5a15d47a288b70e46229229ac4cb0bae0b76856857485af0a7c41091a3259d0a060d9817907ba01f4375862b0c4e4b0414c82570496095414885750e0e087c00284eb09de1a8434d82b30da60a0449190991b4a06aca6983a705b612b466442818146131c2648463232a10fc08f81ab12ba534c16b93a112d106ce03e82dd0a6a5294914807d12561bac03e85ed050218c4a529229023a05e416e81b307ba16b41d585750cd61204274833724790b7614086eb05ba108e6cd922885bb06cc140817907ba1bac03e85ed0232165416e888508c6108c31884c90b52) (ReplayFast.packedGroup 6 0x54605980a71dd905360a68e910166390a0a6c0a7017e3c7a031c03d00c504468bf831e80fb48b409f403d80fa00f4088814d019e065401b805e829b05540a8807d007a0444127921f029a267415587bb01a6234c7d89138829b05540a8803d0dd60444917807d243e05740a6934f197a47d489f829f0d49053603e815d029a04440c9815502a200f4375922f049e487c08d86d50d0e19fc0b087d50bfe05e20b0c11b24b1057603e8111032605540a8803d0dd648bc127921f006e21140ae85b70e0a4d3c36d816102f3001415480d3092628aa0b0d34f053e18241a794bf0c5105560a8803d022201f4127921f02aa2674a0087bb02c2493c225416180fa044401e921f1ccd05560a8803d0dd60444917807d049e487c14e800502aa2a840ad84b282ab044414e800500fa054401e86eb245e487c42284b282a301f408886eb0b2a08340c5921a822301f4088803d02c21bac0a881550846488c2db803727ea26749f687bb269d058603e803d04b648a408886eb02a201f401e8155006e0a043dc92ef24d63a620a8c07d022200f44ce81510f7600dc9fa816102f211d4469415180fa00f412d8111133a48a40c6815113361bac0b08111269e234c195859503061774288926a831b01f401e8111006e5054375825b2452165408d8265249a158c311817985960584088818311a5058603e803d022205561e690e1079504460aa811102f105560b0811100fa00f401b85cd269e06343828cbd02a9063603e86eb0b2a00f408d85ed0b6a21141198c910ae105b679c88f682c301f40b6819d031a04440b08f46831b01f40b6819d007a034432e416d80fa04440b6818d02f105b6088817900fa06440b683cd007a01f437581b1069e4b2c8fa865c82db04440b6817988461baa0b6c07d03221bac03e803d1e8e47d4070415b8bda48aa088c07d007a096c914807d032200f41348f46807b01f401e8111032a00c40bc805e822301f401e80310222056c9fc93f50b6a3d1a0adc15b022201f408d86eb02da2c6c0cc934f1ac61c8a0ccc03d056a01f20b6c03d00fa04440bc86eb033a063c0cc81bd0bda16d43178aa120cd056e03e803d006205e402f807d007a06743758179022205849658b1b03321a1c08d81b302da32dc2f385ef10de0eac36d851102b505b601e807d033204440ce86eb02f2058496581b316361a1c0c7811b24520eac2f7816d10de12420d9c179079a0d3a0b0c031033a06640c781bd2abe018201ec03d022205e403e8161215a15d430f8aa12311058601e817905ba01f40b081930316065c14e90ad036600f4088817924120744a38918121d106ce002803d022205e403e86eb0bda16d43178ab929a646045154161807a04440bc807d02361bac3a392090c3e058458d85e71ac6074a0b0c07d007a05e43a385750c3e002c7c589ed245100f6088817900fa1bac01e8161055615dc08d8bd30f7646242f685b50c621df417a81590d0e4c0c00888ac82c300f4088817900fa046c37581b3038e42641a792cb0bda16d4318821f02c1071e01e81b3022205e403e811b0dd6071c15481930c1218142ff8abf297e0f5481341c7807a05e403e811b0dd61d1c1a792cb0bda16d41dc8d7b28fe48a42ca87d4836704440bc807d02361bac2d793890322175c2e992290bda056c2d68f44807b04440bc807d0dd606cc73385af0b124fd4a1985dd002200f48f5832f0a220e5463985fd1aa610ea0d9c11102f201f43758339038e26f414e818b000a06cc0e99122836705b455192b108c2118c2f58d5282db317c08d84cb099217f424385b50c5e05b45e983890365071e08d85af032e06442eb92290bde056c2d6853482b7132c30481d2822301f415f825102360b940ca8b1b0062056c0e3934f057e01f41728195038e094458d811102f2046c37582ad0c1218142ff82d705e6144493d85b908710bce03e8179057e539c17242d78236094458d886f05ad0b960e3807d057e094412681790e1242b41a741c7857e0a4c002829700fa094412281110dd6071c25942bf85ca189c1ee828180fa1bac9a782bf0b2a486c2ff828120790bc617882f28c4f01f41ee82e529ba05e430f94410e8d0f7603e83dd031e0b94313934f2452097412c87088c4f01f415a83dd85ca05e431382e502f253743a3861e85cb01f40bc82e528820f740888f4687bb01f412e86eb0bda04440bc8747245216541408e67069d0b96088807d05ca0664375818f0292046c1ee8b1b02da17bc91443dd8d0e046c2f687a885cb26f40bc82e5259615da172c07d04ce26f40bc8bd30aed048e224807482230b94375807d0b5e05e408d86bd0222094458d8123055a17fc7a2412380fa044412885af05ca1bac2c4829302f2046c58d86bd1af646546a9921b000a09147f941118dd60b9403e85af0d7a16242ee817902460f749648111069d0f762d786bd0b121774288811b0bda099c963915310de4a6c7ae8394824701f437582e50b5e1af498781230b5e1af419a86d28247505400885af0d7a16242ee8511023617b4437812285cb0b9403e819d032e05e41ee85d30c4f1d1c2ba45d380fa06740cb8179259215de3a3834e87bb0b9403e86eb0b1216bc08d85ed0ba50b9603e8197280d0afe03e94dd1fca0afc4cd92cb0e0a30244a584eb08ea00c457142bfa9ba01f437585ed04ce))) (q (ReplayFast.packedGroup 6 0x4dc0b58bd086930d245e040eb83120a84a9b86ed0596083c6cd85f311760c9c3958735077e1c3c184843501d6144ca4f80a300264dc48d340eb8b92004407589b68b934acc009937101ae0374020935500b200c4019848904e613d4306868b0d7217249c586f3277a1b8407f85e116451bce07f8b4c8d731d2498b899b0dc21dac07945c9a566228c2e486e10de6223441c86b901fe17822e4c5c901fe4c7c2928b80914703fc3ced3b9177910d63f793710f3a035c06e84350a251fbe45188c28f3b4acc009937101ae03749aa8059006200cc244827309ea183434587ef0f3a521c55b8aa714e22a1a3f7ca9d0e922cd458f852529b51e762e289b50cbd152e4b189d9139e27243f789d688171494291838a83130cd41998188857f27644b18af9139d06264b988bb057e062471887370e6a1434a5c88710cc2178420584191c7a38ac2a5871117e9102e4f989db13e227a413c8a0f13cd062615f88bb12e60c244a58a05170e2f045df8a9b17562d24418868d051617142858043094e1ae4923840b10f617cc5b6879d052606240908216940b0c244b988bb057e252c9ce895b06124c6425685c502122a5454f85250d1a4c7a4a5c9ef13e6276c4f889e912961a342e284a529750afe45d897306120afc52285311c621cdc39a84f70a1a52e44388a671546281c07d8ab7290e28142df4aa38cc20c245518bf382c203ec5f1cb1f165a2c542e395829547171453880fb0e7929c638885be8e7b50e439e8b1694cf299c5518afa94cf29c43888a6694e303ec57e4a67805603ec5794a4592e60afc45d810315c6280607d892c857f25cc18482bf0a6238c439b8735117609e427b850d297221c43308a4514022fcc4f6ca01118a2f8c4f6871114e2299c024958294032804a9e937297e705845374be38b7e1f0a522ca4d14962dec52242bf92e60c2445d8bcd064e187c9ce944d01fe0afa5e6cb73150122ee304936307862d923e3d39d01f61f1a45bc60513de22ec45b8a6d145a039c6b18d0525ca29d25e5c4a515f12f265bb8cdd19b6333c5bdc71100552dce30f82cd859a27ba5b5ca7b15952d9637682d1042d2be6292936886ab1f5c1aa47c795d22b6c0738bcb01021f1a57ac2cb042d2b8e07d899c9597341c5c3802b19f51fbe29287ee957f12f45084a6f84f229bc53288c52b052a8e07d8a4a92eb246429c8489142225d2449c8f10932224c9688b2694f7341c3888d0894af33446b28d3d1aae039434885c72b09283e38894a894131224a2f42bf9392271c4eb89d50dc2140c15f45c982be1722496c92d1791281655a8711156d27b638889d8936b490c35c49a98aee2cd227fcba500924ee2269c4ff09a526765988a9b00562c72171c2e31691266e6a88d731bae35924cbca2106fe27824caca9f020627624bac4a9174525ae4f0802b146d1f0e3e189f290632efc3888bc08b931724418496982be0c4c09c9189201d256e38b871d1785255638e8a9c92971c5c4f9493d8e3a27c249dc5c50626447249cd32113d124d64fa8499094a2e7457a8b9a924b011c9bc49038c324d0247bc11f02320b4a476ce030952171c49d48d386da4f62462d3e128310b5e5118a2105ae28ba456c2d1135122066cc8ec5030e3bd2432c7170e3a342a42bc4a91205215676286ad1df90dbe8a3910086cb123c1b2426989160dba02ac71100a9071e13481c68da30644a04419b83361b42426c0ab1f011fb627d87ec908b1c7493a43858e320e12294c48b0a5114d618b8534904302948e947e784c64dda3bcc0150ef11f96074893c8a3f1c4428f47bb831e51023dcc1731a8d1ea699a92c48efb4cfca9d84dc85af0c4c16b474786f6461a23cc5d7217d00f6387803c84830904aac84788e8b0dc41bb8b768e4703f45d546db927224d48ea46a5820a1a9236ac7cf0ea11b4e08580ff173110ee1af843a8d670c747c646a582162a3a343ca0f16a519fe27c93e28cbb03ec5274631820e279a1b7c3db09f60fc41b7452987b6149c294462787b62bfa311cda91b3117ae0808a948bcf179c584452987e214a22f3c71f0e322cd22e9c101152511ce3ff88011022469423945179a2e1c4468a44738a2e11ca156cb7b0559173694288be8a2f145c26945b9806201922dbc253055116b61b588c485ff141c17f4577953e00ac5904535909a0c4466544b384a24112249cc07026a2cfa248c5c7248222fa23ac0fb172d118623095191869118606380b5018235fa21dc37706ea2da20cec19d1a6910e62ab937a8847325c62543ab875603040638d8c87bb2cfc9eb8bf287730ee46c680a91b410ee605d80af1c910eae75180bb1be90b9617280c1018e36221cacb6514b10ce659f80fb15510cbea9f8b8e855b0ab49e68ccc85e7296c0e3c1c713c90ab64ba82ac85db2bbc1bb8a9085cb37c405d8e9e85bb12ac2e180450e8a382216bc6e1057f0dc4aa142b58a0e5452156d21116e90a0607e8b8884d30daca8741bd81fa06f2132c2ef05d908ce07e8b8080ab0d7c02a421fa5522c3a0e3c377148106f608389f2818b02e40628d7e836702fc72241b1909a4daa0cecb99005634820ccc7e71521063607e8bc28307041c0808a8682f305e40838101153905e64eb80fd13e105860b08043008e2c520b0ca650092275a0aec6b3137d055678480a71cc505460a880c91ea9) (q (ReplayFast.packedGroup 6 0x537455080eb05710c4e39b924909890ae605e87e106260fcc8c482b886fb177c537437980ce177c1df8745290e1c4439e4335925a187c07d8136836b0c742e281b485af24f44f742cd92aa2a6a15fc1030f8d099e38e89d4836b310419a41898e2227ca09bc95b106103ce52687111495033609b8378816b22dc51d408181d6020405a854f0e660f341e4829301e61ad40668aa1170e2f044f78f5f111e218c9b18bab094e2872079c0eb016a1ccc1e68293010253d405a87330102033455093630a9e4aaca278f5f1122210c07984ad02121f12079c2cd13d1033607580b50e660f3414983c92aa20e5a05ac08101d6033405a8bbf07a638c439b873524920a743bb84eb09da535c03381610bc238f205ac0b5010203ac07983d31c621cdc39a9249053a1ddc27584ed29ae019c2e284191c7903ce04080b5019a03ac54d8915122603cc550951b17822db466f868d1a364c2c5d0888d107204e45a487770026052c02d94c48273142c35940f39536142c0758b77062a03cc5a486230eee02f43958bc1072e1d1c565931510fe16f433b812f28c24f9c0da40f396ee03ac2e280f317824c545c340f382be1cac1f9893a819b02d4040813901d6020405a80cd29ba0a4c1e28747289212b41ab840b0d1a140c29893692555033605a808101e6033409cc1091539033697380cd02122a62079c08101d603cc5b78bc3122e2464550872b25ea1efc5bc83cd017a16441068d6302720a74a0292251ede40dc0be900e81e702d404080f315425122079c0b5010203ac07983970e561efc1e680bd041a0a742e2918907e640dc4bd911c81e7002ca2440cd8c321a3428184ad0a46517c379884106ae218c94a8622816b020407580b5019a0a4c1e989ee819b020405a80cd01e502d605a808101d60624149951b078a1d1c4f089f113e6278c1ab89e90d1e140c5e5418981e602044f889df0a06278c7af889110862fc416b89e881e702d404089f2819b03ac4f889ef13be1cd40c48357079102d604080eb15421cac4f880bd29ba27844b489de810303ac07980b50a9e1ccc1e680bd079209dc149835704ce4d8c15f81030d6a1864040852f01f64aac58e8b2b12c61b847af8527099a222c447882d0ed21ebc43182430cca199c228817301990afe081882684cf02d4075873307920f3414983570a9e09e49b18267057e1ad45368a4913aa3d7c72680e3111e224453a88630bca03e403f878114390afe27c80ff138a03fc95589cf0ed63d7a133c0b501e6153ca268a82816b03ac13380b5057e4c641e987370e6a492414e8777098a19842e485df17e50afe9b18735263102d613380b501d6546c0798a2f150a292c30c8f5f111e218c4408a8107a61cdc39a924904ee0a743bb8489118a199a133c0b501d6546c133837d00560afca8f873526c603ec56a42bf84ce0df415f868d06fe4c2c0c4888f0f5e38bc0df88730c1225c410a42bf86fa099c07980fb104e0afc2bb437d84ce00ac07580b52a360df451682bf14510df6079826706fa1a341bf818926162f344ea888b0c1211ac28591a50dda09e41ec867709a90df60798a830f860afe39a936284cf040c05a80eb2a3603cc27e868d01fe14c44e2854b06fe4c2c304888b112209e48d2884308cd062639b87350912220c05e40b581e603ac05a83d30e6a357205ac51d03120afc079852f01d6336c6ba80e706fa341c93486e11116223c44888630bca03e405a8081010602dc65a8d6b05260f143a38d6100fe076c6b78901088e538c306826104ce199c33285f3089a084496290a31ff241042d18171247d062607581890a620f4c39a924900560a743bb93630bbe019c5e388ad0869147608182be83130afc081818905261d1c5714189857e040c0798827072e188c07d8188857f0afc298873524924d8c28e42bf857e2a04440c0ff13ad0b3613c84f917e10afe0799325059a0a4c3a38bcd0a0603fc51982bf25551d1e3048b6489fb03fc0798994859b03cc16693251476288451f85030c32265c37c889110862fc451b82d78c1211a45048278859b03cc1668a8316e628b430491cb0dda11ac13c888b0cee0f6427e91a509a90b360798503289a0b34311874705ad0b361cb80f381d62a8439594dd17520f3405e829d23120b3429887370a9e27fc92487bf07e6525c033820d01e62204054851d82ba14744b58a3c859b03ac5d4872b079a02f414e95510e560fcc166810315c50b36a6e872b15420b34510893b145d0b36a6e872b15424c64166896929d91f769d8928323d10efe1df89d88edb54e43b647c5a8be2a623c0c4890942314c69d476d829e33ca3b5cd5b1121010e0218e0b01f617823a2c16117c5147605e83110fc2177c075851d194a4472379c4ad1205188e0758b408a3b03ac05e87e10622012428e40bd81d61ddc1e640b18f02188c05880bd1ca10dee02d9508826f04dc4ef837b132d0de651f89f306f228c235cc31111a5172659b806683132b6c0c48ae8886b3f6488e817b1c790efe4e489c513ae0dd444141898626062219ac0670fba4a7a0c4c13923960dec3a3919d111904de1be899681e73cdc78c81631e2103ae19a83332862062407586e305a23702075c72b0e6a0efc387818911760a8416580eb16d60c9c1a4899d05c60c245e480e525661d14934888d0eda1f1407994530082) (ReplayFast.packedGroup 6 0x43c0e580ed02162a240e580ed020a043a0e5c28b051e072c08780ff1581072e147810f09f2148c0028371077e1a341bf88c9118e2af408194db13861224009936503950dfe1bf828e877f1064147437186e21a6436b428f851e27741df810e851f11344458891234a210c002810f28be13e4291939309322d641478b5a889b0dc41458b5711f223ec0028b531ebe2d3c9668012877f0424544439d8d22039c37d437186e20efc5a8437186e2043c5a980ff15790dc6348828b021e13e4291800524d20dc44459369234a12b42528499073a11345ad80ff1589113608784f90a460a3c1facb5901fe2b0a1cec00524d222442f28a15142e284c8d1807f29462772147c4d110950a2e145828f021e0e74506810316a10e760878523000a380c41d879524d21a1a145c28f021e148c0028e0310760e741fa8b4f070e0a2c28d87a0851727740878523000a380c4208863107e4a1425484f90516171c49288b107b20f6c2f9846b16b10fd6087828f28b10e763ca810f000a3d7c343428f851e043c1ce83f526590e760878523000a09dc151829b0f4223b49be86190c2e17cc61f8c390e663384373941b186d0a3e0878523000a380c42088630d1a215c184828f1ff60f1413b88450c32502a147c10f0a460014701883f10721a341ce86790cf619dc052883b0f2a12a41cc84f906ae27d4985936926821b7ca0586130dda0e1c36d85f318861edc47383bb051d10d623d810e88334cac08743bf98a2043a1bfc0ff021f043c1df868516be50dc1bf80ec877f2b2420c8a1b128625140028c7f16be50dc07180ed189e0efc640868d06ee49cc44688911072179407c807f02721e84151936e8833561c56443bf800a537455092f50e56282c62482cf079a25a4ac4437f8e661ba21bec37d021e31e21bec62116b90de6347850086ab28e41aa8fdd03da3e121aac1e503fe424a1a4c6430c7a3f4c81981651c710c468bc8a4324a636ea16bc1731ca50b360f68f00857f0afc72082031e190afe0ff81fd1c9d0a861c39522853b09ec30c81c11ebe0dd426b422984920a9a0c4c1eb207d058605e892281d7163c8e440df8496092458d404380860a841fa816101be010c15080eb1b8e0f34387872b078a54dc00992b306ae1d1c1a48acb133a1b8411494e10fd20b8c6558bbf196a35846b781891ebe4b44a4e888b24f23532114c04302c2037c07582a1079a1c3c3a3899d15961cac1a495371b8e0b345e4937127ba49a407280d705c6223402083112a01058602180eb0e6a51aa06fc04301d60b5c02182a101d60a7406f822906aa0afc54e8b89122e53840b0850516de102c7af879f12e90d5602182a107e90afe114829d01be010c15080eb29c254dc07f8b2d15f6224c3c18adc853b037c2988043054203ac11486ef1b8e0f341668733078a54dc3a4801325664dc41ab874701ba035c205848926aa016401993690a26444a114c0df00860a84075829d04520f343998bc2853b037c11480ff00860a840758b350e660f3206fc04301d60b5c02182a101d60afc28180df0d1a0d546e394e102c254dc009840b0fd20de407f829d0dc24da42448a1112690a765c08b3d053a2d9a1bcc68d0a060de4370936913ea12242528a1116190de65538acf15e60a76252888281bf010c15080eb057e2a842818dc729c20584a9b80130fd20a745b88bbd153e2ebc5a684ff272620ec40880de853b03fc14e435580860a84075941c857f010c07582d70452140c353853100860a840758dc7059a3fec3a382bf2a6e0d5c205860d04d6098400980dd01ae4eec019848900824d5402c85390a2620ec41f84f50f2a20e434586f90f3a03fc57683bb156d0b3602182a101d631ea114c04301d60b3206fc05901be035c69c8bb682c354dc0b0860908d6479411442d78e1e51aa166c72b28d50afe02182a12a6e06d406e80d716360afc009881909850afe25b80590146004a15cc27d22dd0a7656f8b2f164223cc27c8dd727262c5c41d88111a9e519c5944293891e0d9430b885d0cbd08a6a148216836b025ca134189996a2cc46b08d6b01c634120b0cc75157d02061ea884b0145010e02192a3010102f641082291832298a021c0810e1e06d407583d30dd21a0414e92490bbe019c2a084ed09d613a41498543008606244ab94a700264e040a9803f123a16ea021c1b5008602043879249017a058407583d3053a4d8c03383e706fa150c29881db07321bbc4ff8725292e22541aa90ac836b010c98c418981021c3c0759574816b054c01f404381021c3c07580b5036a0ae42a1924907a602f49b187e109120f9c033829306f20c742ef804303110ae604081b5016a04da0dac0b501021c3c07581b50a62150c2a0924907a602f49b187e1091213dc1f385df00ce0a4c1bc831d008603cc4f6827884cf427c35790b6836b02d40408a010c3d02d6040870f01d62a84a6e8ba90dd21bac3408689016a49241e980bd13fe1f8418985df04121f748c481b504ce18dc972426781d65374040870f0dd202d41e986eb0fc249242ef80bd1542462410486810d1227fc3ee81b511960ae446740b5810202d416b870f29ba002c55080eb079a0b3408486b505724ca205ac0b501021c3c005835729ba2a843f082be816b020438786e90d021bac005835717525374550826701fe02d215cc0810e1e)))) (q (q (ReplayFast.packedGroup 6 0x142fc852124f220041ed8789083615dc2b784a1008600142fc89ac8aef1c3c9ab8d6d0a520fc432087ec883749e4409880107b613ec2508789237215dc3879357164e1ff461085c70092106a2bbc3db0adf46ec44383e70f121cdc39a87fd0972177c61085c722e914861498043000a17e43c485211ae615bc3c48b2d0a12010c00287370ffa12e46138d670b8e012414188028adf1e24596870f26ae359c3fe91b9184e173440a45218526128429885c30a422cbc5de80e300561c3c9ab87fd1ad230a4024831d0edd1486298868d0e2200ac54c87370ffa12e45a38fa317610a4e8dd8789110e14c41498d490716352c5bd8b9e852746ec3c488871c621cdc39a84f709720a4c6a18d3d1aa233d437085208527221c71884f70ffa46ec1498b0d1a7e302c6778b9b178e14ae388831d0b7d0a4e39b84b9237614c41498d4516f62e72149c043000a17e439a91bb0f121ff42ef8531052633dc60a8ba5162e171407186e90dd61644a9d921b197e0a6c90e8ca08a4311142958527099a14843a192bf0dd10a4e388802b16fe178437082928adb521c58a85c7156906ee01b81ba8ad3080c7d28f6b02de36fa2b1c1ff0ac638340b18dd48ac705ec0b2900c8ab7156c0ff8d9502f63b022adcd811ca605bc72d454b90ca29ea2a4c5491fa60794847454983fe07b47bf453982e2394a28ec17d02ce39ca282c50502fa39aa282cf6302e23e72280c5c70b8a3532226cdc9089a07fc1018e6289ff2ee40158d6e89f313e400244fd83fe080c72d44f983964e7c26e44d7880e177226ac43b241a2e62259c5b50965133e73781fd1eb5119e1e0804308ce001224bcf8303fa3a5a233c46708f711ec0f2918e88f73eec0f58e6c88a311447dd8e6d04063f72228c4510a92453a228c1ff08a1119e1e082770086001474d8f8503fa5532228c1fd1df111367e681fd1dd5106620987b887eb012c36a831e843b168c10e43d7832e4eaa1eacff707aa126424e8a6c87ab3fdc53484ad1aa90f362a0888906250e8e27584ef087e118c220437fa0863a4c0fb906e86e3041408588c084274d8c0024211823a0464a9b933f0009077610881dd0009037e01e954c816315549c640a380220474009408183fa3dfa008c0a3002202040588c6f114d02c60518081020203f444c40a380220204483889d020e230a008c08101460044021943d01620f3420c40b1808615a42ad860b0086156c0f180df07ea486a040c5690ab6020405880431b8e182c199847a816302040518451042626ac3f780b106fe22a2051c0a308ce11441b8808101620dfc39f890686ff084c09a83a286e3028c233801106fe2394a3241d583aa48e2058c2131366244448a40a388ce114405180b106d318ac4ff40b18a62028c394935707ae125c37585690ab6182c0ed8b37002201842b182130bb20f540ec8369250602c410682ab02be11341b88e1f1c5a38f46e18579020e1dca24bc21311b22384478955b11850dc6226804506e11136109844d072902c62b4855b0c16004403082130162083c6fe815d25fe125c44f43d7814615b42b783d70ab64f048db87df0fb9119e395846700162a84a6e872b0086084c05183d50ad20f5c2ad92f50dd6182c42589a5250612bc243866f0a2652f2228c4510ac615bc2b6855b0ad21f54051870f08ce4bc410989a70e3e261a233c0a30ad2156c0218543096251e2228c70f0426028c2b4856d0ade158c2ad84490faa2cdc2ec935708ce1144021947888cf158c2b7856d0ab615a43ea80a30e1e4d5c109871f11ba22f2228c01100c2084c1ea8993131a260c46c88a70b860f6c7d4421388ce114410980810ad2158c2ad95510c5e0a6414a860b08f5119e10984511d2a034c58d42138ade114426a81b50146527c233801101ae084c26790a1066e0192109c451042615bc26a81b501ae028ca4f80810ad2156c30580112776019226ac21308ce114404085690ab6182ca3681d9041e55441c982cb2141119ea36846709ad133e051856f07ae06d4997421389aa1144267821309f242842b4856f18e207640da8b1a89f351b4228808108ce028c2b4856d0ade158c2ad8991130e1f544c681d91bae527c4c144d7a82e264226acaf5099d12a625483b3076e43ea267c011287a078a254d0b9075e42a223dd21b01bd119e22880a3097226ac396948e88a31144a3689bb11b11146a3694c3020e113607e889c886b103c71244199c76227439088c287eb0a5c4ab41d59d56412c75840df800a15a40e584dd01be07520f1c1e3042600121e6c0a307aa554a1dfd0f31f3e079482c437f86fe2274086891486ff243c63b437d876a00f21b8c9830202242a1b4c8a11ed2010c13d8004843b03dca494215897611920e5c215043a0012087c10f16ce324c1b58c8c821f043c1b393fc821f2e2c1b48b7c81db0d741ad8b70800b10d4087800501da042c0828a88800b072c1df810f0a62001497a872b15421efc33b868907ea0df49598371099e0b3c43e83cd05461e8494594f086e30df41b892f50cee1cac087800506fe221430594e918b21c142b49393083213ac277868b002620fc02c8839254910660878ac101fe2d5a1fad32d021d0dfe1fa810e8397072c1bf810e877f043c0e5955106ff2b3407f8b6286e3319c087428f836a035a0e5c1cb06f90a2e2818fd48397) (q (ReplayFast.packedGroup 6 0x1cd420d8e050b12164456948cf83a2072a465cef7229607f47ed48bd898a297c22643558e6a0c24353804306aa4d3407782a30792177c45e88c5918a27fa45ec3091179231e7218e4103ca391a1aac30906aa0bd6021882d0ad61a9c2a0924907920c4c27484eb22da231424389ff04a60a9c1cb92b703720bd4a378012918b202c12a859128b63f1a1aac3090d4e010c42a829724920f242ef82470a921abc1aa485583961aae0e880428a93152481446a98d523bcc75f86ab1de91aa642a86a916c122f646388c483e307c43548be68e8f3a2474f81df1d6d099e0ea8267117a07dc0f587470d5e40ea133c1d504ce4d4c0f08ee720dd22f645e8e9f03be3a2245ec8bd0d5e23260ef8ea8918f114473286af09fb13f476081fd1f4923162288e65276a1abca5748c383da3b0245ece930d5e3a6a45dce8903ca396a45bc47b1d350dbe1b7914721f21aa487f45698a9e15a42ef455b8ab6470a2b4d1bb0a1a38c4645408181023a4a15fc2bf212908de7bc8fc3046e08c478394011ec9158e2b181ed03ca3f022b1cf7903fe41f22adc55b0ac615a2402c6ad22491c4e402814285171c4c14547cd82be23122e7c70f0e110ad638882b487bf0f7c3e643318b9e0cc2458c17125a9122e24589ac909b089442648219042010a457d33f041d19ee108867a915b14bc6574491892a124222bc0bf08ad22a6021941089b30c6426c477b91ee1dea0a7c11b029d13765a28c210056305a10bc4dd042d229e6568a7713e2021c5174535993e28bc65880711f0d06c60d88aeb0a6a4daa451c1671b9d22862f784688a6b14d45844899a3520f7c54544a3881e10546f181e51b71032e70681ed1bb902e691980b91eea07fc83040b983ca07b47d240098196002444c80b8836706cc65c40b9817236720d9cb710056267a023c04709450316065800d017203146ce40cb8366032a44fc819041522760d780cf055522660628b43001103165a180c4912b1d34449c73b0ef110962c68424911318d465e433186624e8a442c40700c91f9613c8a4f07b629420bac1751bf102e605c80ad1b0d06ce05987e481973cac06581b29107135408748818942344a439cf8f10e605fc7c4487f8e421e1243ec6a1060d117e22f84ca90e706147c7486fa4023472415ca9902162ee227fc6a5170d0e2e27f838a873b1a44073839d11191f965a18f2b014e3a9a31bc63708061f9234bd0b11d8e078483446938232004a305c6930d2e139c376439d90560fbc1ce427384e6517413a41db83b6182a3a4c1db0e911d160ed874489f3076c27c422983b608a23bec1db0ef900169a880048087010c00245b783b616da36dc6db000921969dd800490af518400246d58daa0012418c1db1cad20b60ed93109043076c55c481f83b625f240cc1db2a7520560ed8c4c9027076c4b2480b83b62212401c1db115d1dee0ed877a9003076c5e246878d0e00123fed3c9000919a633480048fd31fa400247ef998e00120e9c1db03a5159e0ed85668ad7076c2b545d58baa00123f0d4c500091f560ed94b08b9b173400247c783b650b23e2c1db28791f0e0ed939e8f7f076c87747b783b649723d7c1db23b9139e27380048c03180400245ff8bfe0012106c20d0009082e1058004840f081c0024209841200120e7c1cf000904be09780048f43076c90d42a583b60a92153c1db054d07460ed81d08553076c1544295852a00120ebc1db03ad085e10b80048c0f181c00246058c0a0012099c1330009083e1078004853f0a7c002429185220012304c60900091e7e34484828f3b0a5c3924783807a41da3c0c38d24051dde95a80048ee71ccca12476f8086075a3b6c5af155d1dae3b48e9d03be3a1a3b4c1f703d640e23a1c74303ee077c6c2475b9c3e37bc0f58d988e9354ec37547479d5207ac82147438e86361a3a2c5df233e52c23a1c1eb1bb11cfe87d86ad2285182e8cf860a8e7b412481d86ad20851cb68b2907b03da4492392c04305a2486c2ca86ec8e43484c3ad46f382de4f3a373c03d229d0046008876c8dbf0044a7d46db8022207a0a7c011029d1b5e0088a268a33004428c46d58022358a35ac011270d1ace008886e8d3b004496c468980224b4226fc01109bd1a1e0088a468cf70044508466f80224992335c011210519a60088d008c6f004497c4623802226e2310c011255917660088cd88bab004434e45cd8022202a2e4c011186515c600885d48adf0044972452b802219aa290c0111c6513ee0088c6a89cf00448c8441b802215c2009c01100250c9e0218005267e0f0c149c47b20ee3a6c0fe8f8481df0a4c20d8789110e03bc6b285c3175e2c84071838b09f6133439b87fd091212e460e8d59009233fc27391c50d1e32a4669832729c103be149888708360e2c27d84cd23761e2402180050e6e1cd43fe8489097203bc58f8d57175a306c67e80e314ae4714653829b28c503be2e180ef182e2c645d3852b19f103be388868d0b8614b41f8851f121a0a0c41c9285105603bc556441b8526010c00285f90942148493c88751002217c20d85c30fda13842b787111c1219a42bbc30904ee0f4a2b7c2930a4249e4400841b0b861fb41f8856f165212e439b456f8526148493c88010836170c3f683f118d201242b7870f26ae1ff4611456fa4f220042e187ed09c20fda20dc2930086) (ReplayFast.packedGroup 6 0x57c0788141022304441a841418086014c0f4872503163fb41018e6e8193062c0d081a302be010c39680c902820bd483741418732050487c8325202d0506021839903da446c1929032819338e470b81ed1bcd014e39281a1034607a402180530192193470b40c98192014c39281a302be07a41e083c3008600940a080bb002a0db40f590f9224a03c416d822d1ae2012a1b6c015017600941cc907b20be03c416d83f48283014c39281a303d205047494325845a0c820a0c0530e4a068c1e08edb0e4a032402981a301720f0c11681408643009407882db063e45fc09d41419d7e3b3419f93428193014c392818b034607a402190171fd607ac73e40538e4a062c0d081e90086014c0648dcd1b8a07ac6c140c98192014c39281a102be07a41e081411bc20b6c6ef839905a20b146f68ddb0d5a0cf48f889488283168c06480530e4a06840af83c1008605040f582719c220b6c116813d0f2e1f3c1cc83210d5a0b4470e41418192014c39281a102be0f042d183991b1a0b6c116813d0f2e1f3c19086ad028108d62078d8e82830b446cb40c980a61c940d081e90786010c2288e0680a709c4224872502be07a41e083c30086014c11a80c901760c9482b814120b6104c16f9055143d050682c80250b460e64231905d082a25343dc874b0e9a484c3eb814106da0d4a192c44903d643cc1168f330f7243d420a846321ed032611a805304e21c9415180b907820f0c19280c91d6d0c9602981e907863a22064c4491d720cfc1168f331d76118c75e80c9144508d60298725031607a41e18043200a3f840f58e7280a709c422487250316057c0f480f1046a02ec00a8f2f0a720c948098fe308c601ac80a936100a50c9622480f101763cbc021839903d63f9c2318fe900a61d443e783250d5a1b8c7f745398e4a057c0788235017600540d181e907820f0c02183990b460094025874b0ea2484c3e788b102820b6419286ad0a7207ac37182cc8a734204163904e846b03c413884490e4a062c0af81e901720f041cc82350bda1b8c395862f0b3a14e474186ad064a1f2c3e887f30ea60b7c0298e7908c639ea29cc0f1073204447708e8d0d5a0c943e487d124261d4c8e780531c92552476c4111804a0e64088423581e209c422487250316057c0f483c1046a3a3474b8e6f0476211c79987970f323a3c3e7875308c6014c2b1423581e21c940c5815f07821cbc07882710e4a062c0af80b907821ccc37185391cee3a0c11a86ad15b91cbe1cc8e811dbe1aae012811191620b6c088453981e211241cc8231108e3ccc3cb87990f9e1d4c029856308c614e476b456387323b6429cc2db063d09c64b887350e661b8c39281e901720f041e18271031606840d182a3008653a49559319059a152429c9057068a0b1486f4549a7660b1487245398d5a41d480e8e1d226e07040788f33138a01c476942cda2562014879427192e2010c39a87330dc61c940d182a303d20f041e1827125564c6416681eb0a3b42046e9907a859b3a341a082c51d6909c64b887350e661b8c392818b0342068c15181e901720f0c13882cd03460a8c9559319067a0b1482886ad20a50b3639a872505460b32138c04304e211466ee81eb1b1109c60218595101609c4166c33f255509c67f0905f20c608ec74480bb0f72170c51742298e5e03ba0f4c6ab01731cd414b829b273a1e741388451052e0a6c1e083c300861474399872b045214e405c8ad90bbe158c2a481e9016e03dc16684a513dd08a611481ca83d312248d08549016e03dc0f44563a04a3f040b191068a933cd478681631e2d07a64f5849913dd02e629c863d0bf202e40f482cd1f6e080c73442cd8496095c2b18549059a16a42ef88eb016e03dc49c862c83d307a40ff81632036092c7f140b98172239412581ff21f9239605c824b1f4d14e632788f90496239405c451d852e010c28e85390a3a162414b83c107861ccc37185fd123623ce27d95448a3b0a6c021873311e64c62138c2970536010c138851d0ee61ccc39a9319273a23ce2e28819010114761388297008616243d0851c8a731ccc3ea451d8a7209c428e829708a20a6c1e08043124610cc39986bd29061f542d58275181a1d0229cc8dd04e1147614b87330bbd1416282851d03fa07ac47081711eb5147645d851d0a7123b687d8171203109c63ce81cb0496114414b829b0786010c479844d09fa156c47682711cc923e64768fa502ce4032479c735052e0a6c9ce48f189d213b401f48ed82e205f47b586391ed923960b8817d1ed5158e2b190ce859b3c8480f81ff059911463ce845111a709140e542cd859a3c82462d1431c32061c87d47738b2a1e82228c73508a119366f381eb1b25114614d8297273a091402187330e4a1dcc98c85c501010d561e0800a85eb0bd47498203211d0bd60f681eb1de107c639a81f106aa010c17a8451039613f446283331cca234c07782a70c9a190412588ca91a70ef402187c30e11231635381ad156113f627e94c085eb07c43538043105a0c9c07782f5249245b2193c043118a002a17ac04311ba020417a83270666234a040ca2b2a420202470cf751d1207f482b42f585ea07c246ec819008507c60218217115e17bc39a94d91c0a16242c881f091b3164440548d38e221714957435586aa0c240218211042e22bc41685670bde))) (q (ReplayFast.packedGroup 6 0x1dcc96281df04423b241e7858300260084095845081bf010c0058211115e1654a6c85e30596202c1628773258a07e4009802101be148c3a384971d0a3a3c33683cf0b0609ec206812b832204ac26840df801622bc10880430b2a53640098021105a1ba439985e305960f4c40582c50ee64b140fc81e901de0f3c00e8583022e19b406f81f720e6415c13d864520de06447f1812b85b2169c38940df878a010c0fc88af2076037c823812b20861cf42cf8d1082571f1c8b681910e86101c7ef80f101760134329875481df1da484d81e12099007e1bf81eb03c242da005c053294a014c021856b0dd21644164880b001615044ff80ef06260f34ab082cf17d6547436f83968017010c02986e90b22202c1b6882d077e002c1518641010249f42ed400b8086014c1df86e90b22202c1b6800b0c820202005c04300a61ba42c8880b06da002c17083bf235a0b244ae94d90bc604ac29b89231aa6558426785a7099620b41cc8437003e07f40f88dad05620f240d682368563010c00583bd04a6238415380f10bae1c744eb412b8086014c1df836d0732190432380811246132c6a9843700fe487c26785a7003e07f40f88d771ef629b452489ef089e116419e8343115a3de451d927d0712187a00fc1171caa3a3c6c283cf003e161c0b2812b0f0a1e2c90985530f7a4f0c158835283e307f405d8dac81e707f4780400b8ac6002c1de8053008611ec2f986e90b220b24405895d0a6a03cc9658ae5064e3bfc17092ab03ca07ac151832123120b6472940f38be6158c02180530dd2164440582c912ba14d423d80f324fa152a079c78901de07c40798b8901f62bea29ac0530dd219dc021834103820b843c4924913fe03bc0f88535194d158e005805300860a6c1c3825504a6159c15e83cd12ba0b841a092aa8017014c021847b07920bd40058297105a1ba42c882371016020429cc64106d90bd615981eb0785002e02983c9008611ec00582c105ea25741b686f1068a311a0f4cea503c207dc835418983d20622299c1f703d640ea291c76b1d6513462688e6e8a0b3a940ef8e8e892f125c74b45019d26232476644d19ce2077c73a44979d5a077c7684451881a077c76686451da1103674b86451d250fd634b81e91d45058628293f702c10f0e1598e8d03ca397a096c24b02590db61b694ac878325dc457436d892e07ac1b643bf88f622dc7c281fd0f050db60f28e6886ab0ccc39242e180a6018a145cdbd03ca379a11bc6c90d7908a61e28053079107a60fb81df1d19033602988ae8173061c47140538e660d5406683c30782010c05c8053054608a40f488cf0dc608dc47b8012846f08dc088c5df010204442f04237804202942038059046e0364a4e82e10c6612f42ab88eb07da02041388bd9140e0efc9f885c1051508de02c88f701a61a2401b80350c6608dc3ea86bd1912247a11bc8f701023c2c13891e717ae281c1df82b327e208dc35681e521010b8620380a501b2527431984bd0faa5364a7480810ae609c45ec8a07077e4fc4145c6ad18623f1466b878e84e30204894816182c205f40f288e082c305840f58321030e36020b0c8e1030e36b2088c56d01fe21642808c2a819b1cd40668053008602e40b081d1078209c408883c30e1e1ccc39586e30bfa180c66f83bf2556209c98c82d3064a49cc15e9329112245a418a85e5181a275454d8899294503360298043017205840e883c104e204441e187330e561b8c2fe860325564c64959836d124612bc31980a1064a033408194eb02122a2c54f8a9711320b82066c279019a148c145944d13e50db624484ad093214cc232827909a220741698795064a0af4066916918ae4b6c53c4325992213ea138c3c302221b8c0b086030bfa1cac399805303d209c405c851311ee010c49182a700260c94016880925ba49fa192c8f7064a49fc31b91692a890c96ab0803510d606e2138c48902c20444232859307d502de05b80c3118d058608880530172010c13881d302c10c8645d8eb684e3010c1e183c10172014c088872b05ea206419084890dc61ccc387827086434b6c1ea892285eb3f1c4054271880e010c0e985670ad617cc153815f04ee0e6449184c707f24aac98c80132a8a53a4206802100b6052c4d091e7240a10fca63935f0d1616f4430924710721ac419282f504e207040f58a7305660c847b142719f063de46d682711eb50bd672a8e5f067e0bd2192c0430732161419282f503ca3a3474b8d8504e239ba17ac2f51da10c960fe801b14e602ec3c741618996058217acd8b1cea3b1c138c23b064105067e08edd03fa449a088c05301722152065c64f0c86232a064c41508223b92029c3c3008607a439281a100a6044406480cb1c0d032602181e90e4a06841e183c100a604440648de91bbe080c6c240c98192010c0d0818b0282168c0af8271008607b40f58d94828337546e681ed1b8904461e183c103d21c94029818b02be010c0a0811103da07ac17a8e7f00860d441cc832485eb07ac461411182820f0c0298043022208b687d81ef1d6d0446029804303d205041e183c10e4a03240c5815f022240640f78e74822303c4088804282830f0c1e081e90e4a014c064818b02be0e640a090571fc641a407886aa8283010c02981e90786050483082031d110506021805303d20f0c1e087250192) (q (ReplayFast.packedGroup 6 0x1754183815309cd0d2e16786ec860b0c141a3c20d12e10cd62a084eb17d61dc2182c3050aae076430281ca860b221c8dd83e700262b9c14f83050a82368c2a184e909da177c06a80d3007e0cd4a89870b0dd617fc1928343855a06c41a3910b0c82441219ac71b0966072a182c8872376004c573829f0a621c3c19a83430b723e6406a853f09d6143c39483930c6606cc18281b1221244143219102868746ec14f83350e1e221c1f3801315ce14c42a78729072618cc0d9834708460d0c63285e101fa15b21a3d10922b2389c97e80f1155506ce08784d506b610ec0d9434389ba2f7c30d8be4866b177c36285dd0f82157c2b0839311e50c9e14a828e85670e4415680ef81de0aca190d0791bc2104c83d424190fe25820f8c24103e10c662c380250f1d0bfe2f6852085c31b7ca7e8012855f0c644f2854f14b214c435382e124b6293c52d868d055e0c8441c8e0914b61a3415780e7027203c44fe82ff14810c861578a5b111a53cc5204319a6ea039a189cc9109cd0bfe4f282ff0626294a17fd25b149e039c17f87c114b2170c28480e30a5e12541f891c5249628943ff8e290f8229642768279099a20a43088a348627496c2588faa85ff038c52d82ff14a62c3c25884e90a1e1bec3468a5885ff296c157925b149e262424a83f1111a4a1417f854f14b10c3e0eb829503b10bd639486ea83d307a428242f38aae075a0e3c1c7281a0bca170c2af07290b0e19d81b102550ac66ca81ff1b010abe09b8a5a854705cc7ad429d8d5207ac832429b85363fac0b28de6853705fc0b38dc48483090481181651c4909060bf88a2846f05fc0b38dd4845b37540b38e3883e307c47df42218492072a0fbc101021a2d220f8cf6502e636da0a0c14103e2080c0ff8e5e83e342247d6412b8256534a0f6c171030e36aa0edcf6b1fa605cc6df41bf83b606fa0efc0530551076e0ed81ef0406415a0edce8903da08b20dfd0611d8207ac87d415d8826214442987f30ea60b7c0388a1e825303f4073c0e7025227640ae872920cd057607389cb02ba275408289be82bb06fc4eb80e7139604a44ec81f128b61c7c0ae82a905a238120aec0e7139606fc4eb812913b2225c38f85310a3205720dfc1292aa22762073c12913b2039caa889d681cf07c409489d9139253744e289bf1542271c073872b112e06fc4ea945b0dd61644340800b0bfa14840ed8705139a15bc8e289d0837f04a44ec81f1137e2724a6e89c503821cac44b92f50dd620c42c88681001617f4290871d0e0a1f742b783df1e4504a64e4812903be272c4df81f106ee088411b89d70a06315c445888d0fa620e40df81f70a0604dc1bb8c571122210c9c989cf111e218c4e2829d0c3201fc1ef8845234627320dfc9bf06ee1b8409b81f10e4a27041dd85c5138e475c2df867706120b4c157834b037e07040668f1b138908de0ef946d139508860ef89cb03e209dc14189c10442275c39989bc844307c414189c104f627144df812903be272c0fbc37718ae22444218503026e14b413c851b099a517c1c384890932271c1ce89d08253077c4e589bf026e275439a87890e6e49244eb815d139a04a425889d11392170c28f85770b7d077e4df810503bd07c60f889d90086272c0ef853120cd07c602190670086272c2988729137e084c4e7955b0a9e275a0efc9bf06d61bbc09b89d50732153c4eb815d24b627342e18507139253cc37085bf11160c2418783190fa6271c4e081df13a22c3c27584ed1a060abc1d7834683bf0edc28f41619012004a09bc6ef026e0d3c2a781370e321c4452c4137a546010c38786ef0c3e492439b84890e22275c5258a65026e12c453b861707e2058451781c106ea09ec453824082c31c3c30f924914ca1cdc09b84b114ee0fc40218541091209e427b86eb0bfa075c37483c10cee11cc14b88bf2a7904de00586ea8223163c3bd40df801617f402180df0dc6044416187890ede0f4c2a092490e6e547425882c9026e15a494086e5052e2fac1cb413788ce010c040813704aa14e209bc081014204dca3488a726a61abca654137814204ac35788a7118e03ce0f580f28223037c371800b0bfa010c0888821154222bc1df82e102560b244ae86810d0a04dc357808125020fcc37282a30ae24aac9d0834105b2133a09bc043115e2a84a6e931905460fcc50381610101044606f8681022104ae19081eb11c10446021877d01be1a14371800b0bfa010c088829b03ae010c19a83be81df0bd4077411181be1a14371800b0bfa180c02181d3077e0b8409b892d0a96500c1b981c111c203bc1cb80fb01fe187c151844b02220c7425e891f1362248c20d85c90cae1a8c20f808081df3de40fe83c281bf002c2fe804301be075c45740df80a61ba2005c0431032002c45782d1001622bc2ca8043042207e49628773058a0b2c0af882d29b2202c2f186e90e66037c08a812b03d203bc0f581e1079e00742c1866d2176427c009802103be213c2a9875510d219f435690b70f8e45b46f984072109077e2cf85a7216e06447fa412b81be0454021800b042222bc2ca94d90bc64bd416583d310160b143b992c503f20e6429184970cda04ac7528ea1079e160c1a0801306a61f6495591d527ba184c30a8c928257010c00581f9115e0b14291866d0b2a202c24b82cb0e8e037c10894d90bc6) (ReplayFast.packedGroup 6 0xb2c462407d80fa085a0c2d3e9203105ae078943b00950496617874c81a3101c3c7407da172049480c807d02d2147a03ec0771e8242e4068914b04564efc90987b30c9619240fc913d229e05ac767807d0f8e1e4491a86cd095105ae0d4807c824b049476780771e8242e4068914b0c9607e489e81910b1e4a8420384371c321e8444a94a0824b03448a590b902be192c32481f9227a453c1c392a10d9a10dc87d81811c31034610b80d12032078c2da825d085a436460740d181a2085a075c9372265034603b80d701a201dc32a80dc81a3078c8a190b900ee3d0486487990ece089401380a51d9e01a4426808908de03dc89382610c661c0432c914e80fb035c03bc0a5024a42e407580d11c32078c03b816b1f7a1f9c8ad87bf08fa10b42ce9143224e40640c283a9004a088c03e416b81d6034470c8ecf002a04940f18217217202948a581f907024064291816a8703096c368416b82d60094113838080ef03ac09281e32172453c03b914f0fce318a075c0eb024a1bb433d948481d7049433d80eb227a049423391432172192c8a5913308ae033423585170d9a12a42d28f708a2f16a48cb86ec81d744f40928467228642e4325914b23764a5c075821688af150c373412581a644f429981250dce453c9a6948f0bbe466a092c5330a5e3ed428b82491d9e034c89e80cf1c3204940299143054a10540bf933108ae1e32092c5330a5e3ed428b80cf1c323b3c00a80d3227a0294a859019004a059429a8537080e287c092874c8a6f177c1bf86c521f645342a3942b1b5d14d612487b7054a23ac02985450dcd14ce28b881f053d14be28b8ecf01a644f40678e1923f6081c86990190f6e00942ab852f22661ebc0d18a608a5f148c00a80a5082201343a687f32ace450c295c1a30f41145e76780cf1c3202940e5851704320a5414c824f0f5e406489984190836450a28bc1cb01a644f40678e190a2e101c20891e52265145e767907100d6072c0678e19002a034c89e80a50a2e14ac899843d08aa1b4480c8523004a4d84026452b81a6072c23492c48a4703c428fc2cb21f5145e0e580a50a2e44cc23491ec8a2f3b3c838806b039644f422a92870b060b448a6450582d6061480c950b228514069a586e911b20bd20e0c515026a0f0c1a681c116d102f6196879f0179127e24f8b8c89bb503c7b880ff0c4e268a0f6c1ed09b9112e439844a89ff3e7c8038167220913764a384dd1b9636ca26ec17f13311346a9987570ef1123624684db15ad125e61292c329650aee195852b05760b4a249c29f052a010c5ed815317c2041459c4435a2c60e7c8a043c59c9203047944091811e388c8aa841322b9023e0478e21082a455a047c4110869001e0478007012103360668053078a085a23dc7a10085106e2c787a0878b03344b842a18e0218ca0fcd0b9228619148a540cd80a60844066804310321df43b982d10596004c0fc83c50e6a1ccc20d93dd05424c6495584930d5a007c3e38497050e11ec05d8e9d1d42133e1a08e84892f039c18a94ef2651124e02980430e8e14cc46892508837002c2fe872b00a6010c3be82cb078a084400982d10ee61654066841a88f71d0c6f9401f803e1402239c6cb09e9106e2398397083611d6351946e88e7014c1e28c5d072d0fd6962925b23c9062634b818907e9033616280cc88cf193c32d90b8819b0334021881900a6085a1e4d0c50792194431f916687930f248b24459a8a22e42228d41f0ef107ce4ac845503e644420aec57902b907b64a3817d03d9113e7758ee90c723bb2225ce0b25e636ca21dc4a51101107e122929c881b08bc20c43f18a2a17141ba43df9462070452643d38356322a1e6c025070655aa1e4c64522d50f0e27f8b7c878320ac5c943b7a7aa2cf21d9c3b30c9e190c7ed43b39f9a18e47e7439d835a322a1c4c5210e190c0e5638302870f06443b6437f8d9a262a1bac515026a2d24a1f849282bb104c2d1815d0b950dce2e4887c86b7097c131870c86a7257c6d880bb1cb10c1e2e48306869f21bc5c743438f321d9c9e8418d8686179c9a78343031a0d3c69a8d1f110e11d409b434f831a4d3c1a18719133e221c1a9418d868606341a74353820e522a0c6c71903190d3e9a783430e1e34d49248d2d0a2e11d415793571946349a1a1c70f0d4e1c4438f934f0686170c9248d1686870d0c38782130d4e1c7c388870f1fae0d3c15788b506a50d3e38886a71fae1c7c1a78d2e86871a9c38f871106863f5c2fc8b0b173252d41a9c6a7269e1c7c388870f23764d5c28b8d29091634ba1a1c6a70e3e4d3c3888342869f1c4438f86a7269e1c3c58592490a2e01149744343910e52da182c153000a04bc0a9821100262b9c2a78005060a078c2ca888705a20b2c2ff85310dd2516c38783930c6606cc19290a10362108c8844305a376221c0a9821100262b9c002820b03b218d4182433586ae489c1b143058a621bac2a782f50e1e10e41c981b3218a0c141d9842322d619448b34305a24e19448924153910e46ec298829f02a6003c2ae85650236046408e806507d217740e5854f060a0b3c374945b0e1e0e4c0d981f1125223d47618930860b1574443854f237615942ee81190236047c47b86e326ae150419a863317d60e4c1a14153860a0b3ca2d83050582004c14f83930696153c19d85c91922))))) (q (q (q (ReplayFast.packedGroup 6 0x1c09387850136093c12490190e4241c20a9c00704920aaa096d0b90247450c90f9018811708c49e787990ea6009402884ab009501de0298125229e06bc922914280373d047da8ecf042e072c03b801b0116386409180530dd5048e003812305520aac9c4815f20324efc44987928247008c05380690432091c122912702a64062045c2170036001c21b81af00cd006e0e582171f6a001c8a1801b02be05fc0b38e19025a406200dc08b2266450c7da857b1d9e006c0918e19014e008c209878e8247072c10b800702460654096c24505560496003805310e21b9a091cfb5228615ec767801b0309022e8a18217000e022c0918e19085606ac03341239f6a3b3c00d817f024a3ed40bf8ecf014e008c00d804f080e001c034812d20324efc058879308de1e1c39d9331024622f2096cfb502fe3b3c05381cb042e001c0c9824513ee08fc918912681173ed48a1857b1d9e006c10b90fb02fa022c70c80a7004605740278407025a52148a6415d9f6a43ec0be8ecf00360492096d14321f605f46d790350f1903ae203948481173ed4003842b29ce061203bc60d00ee298203ec483140501de03b8e191e823b3c89e80ad08e2006c03481f52032009c11e80eb011901de7a0913d08e23b3c05680690c1a190c8a180771e823b3c89e80ad000e44cc2368f9108aa46845344077a27a163403e815f02ca01dc80c407d9e820e0480c819700ef09149d5400780fa386403b8f41000e450c767808b1f6a01a40528a5d00fa38640ae808b119d045e011823901ee55bc423407d822e022c0e580771e823b3c034807d014a035489e812d032a0a7c80c83810f86452a096c07d01aa44f408b808b039601dc7a08ecf00d2029411190190702452c12582b7236604b411293570dcd0ade03e808b0396029403b8f411d9e01a408b80d5227a088c80c83812296092c8f9863308ae089603e808b0396092c08b80771e82014c38082a5224e08e4249422380fa035400382b6822f001c8a1808b1f6a01f40bf81671c32406406a82b6800f022c0e5807d000e045c2ab830e843b104422a94ab2941001e767808b1f6a006c0e580771e8201a403e80a50432092c123914b224e057470c80d5227a03dc238800701d71d8c39d807508921154075415d80ee3d0404581cb00fa091480c8027048e449c125914b04323ed47678069014a054e0b28343279d045e045807d07ae406408b815f053e06bc0d68e1921f6054c27c914a82a701dc7a093911d9d045e03b8f4100fa0f5c80c80270116072c7da8ecf00d2029408b8e1901aa44f40a9816321f618d48a585a7047a11c404686470eca453c90780530d9a476c0a1415380fa045c70c80d5227a0f5c80c808b039601dc7a08ecf00d202941c0914b0b5221b4a4e91b2822f01dc7a0807d07ae4064013808b1f6a3b3c03480a502ca045c8a5823d277e1e643a987671e06022407b80f101fa449c87d83bd17b5045e0458fb500fa0f5c80c816503963b3c03b8f41117221b491287c1080e1b9ca50858b0e9a45343c38c3c8163009c11e8ffc81170894045858f0da2057480c408b9d9e054c70c801500ee3d04011822300fa02948a1808b02ba40640c587a1016244cc08b86c3009d045e03487028163005403484130e065282045c225043a02c408b80771e82054c70c802304463b3c03480a50b363f1c899841329421d2c3a687610fe6022cab3913d09721b9c07b8701224d089608b8ecf02a6386400a80771e82008c111806900fa029410c8295053202343d087af0eca163c899874f2286104c027411782a638641118ecf00fa01dc7a0846f0162452c10e829505321e8416882cb0f5e15cc2c782c5229a43ec899914321ce03c41e7859f022e19b4781860f257908768a581531c323b3c03b8f41014a087480c815d047a166c2c791330832450a10ed14b02a63864767807d00ee3d040c591fb044a41c48a19245229e014c1528450816301f410e80b10c66057480c818b0b6a1e841658043058a0c0438083050dcd05760a98e1904463b3c03e80771e82057410384d120e1057676781531c320054111807d014a1e84168819f0346453416290fb0e7e450c873815d05b244cc36183cc843b054c70c8ecf00fa01dc7a080a5052a0a6412582510f5e1e8483890192266163c206914282a7088c03b8f411d9e01a403e80a501aa44f418b90190702452c233842d08de145c8388153052a09543e39127043a450a0a9c467085a11bc05280771e823b3c034822300fa035489e831720320e048a581a1016212643d08be10086054a28bcabb049615548d94467814a01dc7a08ecf00d2088c03e80d5227a0c5c80c83812296086411787f520e110b603b8f41062e406401382231d9e01a403e80a5011a1d943b1920f23fa04fc2a685a32286163c3e38abb039241c21c0c027047a3ffa18bc07d01aa068411282b791fa2982111c07d056e0a54021838120e2088c70c80d5227a057c76780771e8210b411284250596406489991cd21f608bc22a8c95062e2b52216c07d0446386406a913d2286190c8a588fd059623b215bc07d0446386406a913d02be3b3c03b82b71e810e0603e82231c32035489e815f1d9e01dc7a08207056f1f1c3d79143056e44ca111c2232286057c112822ba03205bc28f42258b1e01f49d587a10529088e02085bd0323) (q (ReplayFast.packedGroup 6 0x425a029c09b0e4a0a5c0298355045202741cb8c9102320b44162801308ea1a7204ec09b05a24bd204dc073115e072c029943101bd01ce01f8685013601cc374409b807e55443bb832b056501ce3bb81cb007e1cc445795510d0a17f447b801300e60acc833866f0b9203540698403016901ce3bb803f0d0a072c2fe860311ee1acc16988af2aa2004c03982a505661a1447b80110cde0bdc0a78255080611cc2dd4073a4da3eaa030c8c701e651a201fc03f039617f43bb888700c2018c37483bf269e0ed428a82cf0e3a04ac4c786af09be1b740404061807e22bc44381cb0eee1c3c39c8061054a0fc416180812906348a030c777007e072c37188af0532018444385fd002601cc31080e902963244194866f03724cec2b8851280c323dc1948040807f419c3bb803f052606343bb803f115e0aa4645919f28b61b9428c800f0236018416781b8807f1ddc01f82a9115d00fe394877705661ddc4578c8b0156026c0e586e30bfa205419488f705a619bc35188af1916027412982f70026100c01f81af2571027613a87a5013902ae3bb809b0e5218cc45782551002072c0558463124603bc05b81c68157072c3bb809b0e5222bc2fe862d0b6616a42d885b508ca085429d84f50566322c19480e900c206e204dcb1109621ddc4578801043d01f63ef838880f30f7494483b680e71ddc020c38f06c603ba01dc7290a0227fa010c92706920c4200ec40309ea00ec2dd401b84aa0a82003cbfd17fe300c2948c00800742440f58ef4800300048a5801b00820074001800700420bd415780430e6a07448a79071026e0f7a010c073000e05e4003800301ce0c6c01080fd00ef27cc4ef868d0709008600d800122961c0438f914e8037007417a91270006001c03b801b0042000c00380cd0a3654f48a7401b8006449c003801b055e010c06683cb04520ccc153401b8732006a039c007003a1f04001878900e6449c03bc01b055d01ce00e87890f8200048a583930083095413081e2804301040038003003a008402182f5055d010614490b90002452c00380210086057c15582550036449a010c15f003a000c00382832172322c02992490f12177c3e69142803b1b9c066801c8037001c1d483a5217243ec00d82a90556057c0d681ab0326067c8a18e1920323ed42d18025002e4a342bd878514aa484c1b0813e80370ea485c80030002452c10c825704a2092c7a0901920e203dc013806d003602243b28763241e47f442d81c50a9a0d640a1401d800e419a00dc0012296001c4008f410552092c838806d04a2406401382191916057c00194930112168c3b29143241e0e7400d40038006008485c401ba01643ea001c0031e8200048a594971d9e030c89e400381523b3a000c003227a01040008007003604b4645401b800644f400d81a32319000600d801d1c32000400380730342545a039c003008244f200ec003227a007480c80410036081c0939070803b000400e90b9243e000c8c6913c803b000c325913c80033b3c001913d0002006c30680071e8201a423880ad0162406400e8e1900463d6483882070083192c85c401d831e01f2001c01d1c32000c85c80c7000e048c87d80f101cd0076001801b0c1a00740208042803b000c0f180032172000400d80731d9e01e480c85a700ee026c7a09489015601a43c9873b0039026e0d280072a2d01e600d80030c1a001c9fd81f880ef01cc7678003217201dc3c9873b00f23d040558069003901e6001801b0c1a001c01681f90352508203bd0b9044e169c87d8001000e45dc9df91271e82097c25480c1144901ce00d80030c1a01063e381f88043030476740038036001c0108207000638640d081251915000e00d802123f60464020800300a61b9c2a084e909da0f8c01f80128007006c01091fb203200941038001000e322c0cf81a321f6450c07880730432092412386f31e82449c3cc80af022e1d4c001804a80e7026c1034021804241c200ec01d003500860108e1900ee01e40108e190bd2001c0968c8b1d9e005403580730eae110c0e48219055504b6392801a824f00044a7806b1d9d01e600d80211c32001c0cf90fb01e2039c03bc0bb1d9d008600d81a11d9e001c0928c8b0042545c7a0402180d6006c1d680a90f4e1d7400e40018036001c0af80211e8201dc093812519163b3c103806920e20eb43d3875d000244f4054801d80e601e400e8449232644ca000c3ad0f4e1d740348471015a01cc0008f58824f01dc00d8127025a081c838412d803600847a081271c321144767412782be0b2c3d0858f118901de85c801b000e01dc70c812321f605a43dd901882470b2c00d4077a172006c0c0851e8043057c0108e1900ee42e428281e280ef006c0108e1900ee487c11540778042064400d4021800e057ca8b401b9f6a006c010815f00ee386410b81cb024a054a03bc17f02ee05940964021842e006c09381cb00ee0744010409b800e0aa203bc5a70b3e048a010cecf024e006c7da80070042450c90f857d203201dc3c9878726b101de87d81cb024e01dc70c93c305aa0b648d890e68043010c00d812700ee38647da93310f0a484c003809b2ac2008480c93ad24c208ec16a838f224d049e110801a80ef183403b801b024e450c110889c824f006c3068077000e049c11082a8824f3ed42bd801b005a) (ReplayFast.packedGroup 6 0xaba142c05b023509ee1fc811a84570abc38f89db13e61aec4f141298a1a046a060c18501ce04a41b080e30182516c17a85910e520d5c2988403045609ec0c083950cb20df42338339166e15bc37286711b3619842289131210e0d04878412981821ca417a945b02520a1413f86d50cd6277a060c0c1030b516c33589fe8183516c17a85f30cee1ca41ab80e705fe100c306838106c208ac071837d08ce0ce459b818502360dbc2e18279094203045784467a38a341408d919f06dd0e0607382ff06360bd42f9945b0cee1ca438f80fd13fe49242a184090c1a122467842ff93e2039c07e838084c7098c12b88ae85df0bd4a2d85910e52533417f870883e70bbc36081f882c744540b1902a818707cc06141c185ae03ec113400b8016070222fc00b09b90f4e00583d2800f002c003432f80160cba01fc00b007d010600580408787002c1e1445980161162181c00b06050dd6005837488bb002ca2243c180160f0219ac00b0669115e0058c128567002c159434f80160d3a0e3c00b038d0abe00582ae88a3002c3f241b1801606c2223c00b09a9043e005810e8877002c33f4437801616da156c00b05590bb600582ec80f3002c03c44238016108a0cec00b03390e5600583948333002c0cc408580160212216c00b29fd105e0058cec86c7002c1b144038016544a1f8c00b12a50f8e005895087bf002c46643dd8016200209ac00b026900a6005802887af002c4d143cd801630121e5c00b11490ef60058904876f002c4c743b58016322a152c00b05490aae00582aa8553002c15443a9801623521d0c00b1a410e760058bfe8733002c68c439780162e3a1c9c00b1a3d0e460058cc4871f002c68e4385801626121c0c00b14b10df60058a4086df002c5284361801627921aac00b1a4d0d260058b028687002c672433b80162e4219cc00b14a50cce0058d24864f002c673431780162c12187c00b1a550c160058d2c8603002c59f42f78016300a16cc00b16010b5e0058b088587002c58342b780162b82153c00b16150a860058aa8853b002c6754297801632ea149c00b19c50a1e0058aee8507002c6744267801625b212ec00b0e7108fe00583928477002c64a423780163262115c00b144908a60058ad0844f002c5cb422580162e52111c00b16e908860058b92843f002c5be420780162da2101c00b173107fe0058a9083f3002c19d41f580160e3a0e4c00b072107160058d348367002c69841af801634ca0d5c00b19910246005816d072602440d983a1110506a63a1841303d106960058304813b1aa41b781eb053a02740014195a16649520c8ce651daa06440ff823683233b5473281db04060b5c6c0418f8916555c31c9300831b10f408d4177a5b6046a096c7df0262551208dc18f02ee002c096818d1212046ca2d89ff223e19ac1c7412d825a0414096818d02ee1f040c8871f01fa2c520c8c18d02ee1f04096819101fa05dc0d289cc83230404096418d825a06545d280fd162d046e0c881950236063458b4191832a2e9408dc11b02ee04b408581a88237002c407811b032106a60968177020a2a4a0cac00b025a06440c781770e32153c0ca8cf5026a2dfa0cac00b031e05dc0c88887025a1c642a781950d1a04d4a3e888d107227ec484831b24e201542f0830527ba004a0cac18f02ee153c5d1818f02ee153c0ca4191832204b42e980e6831f04b4085818f1525069644389fa832b063458a4191825a0634318418f820a04b20c6c0fd025b04b42a7800b15fe2e344bf80fb149e06344ff945b007619ac182418d8016063c6868b8d15fe34540c68028831f002c5c68aff110e19720c2c4b11c1d0606394821282ef002c6898b13174105a6394853c82bb09fc970415380160ce209bc25d03b904b6005849f1a25049e00583270609049636694948247002c161411b80760c12066c00b031902ae06680ab17d9033659d800b17d203344fc854f1d862fba066c00b02022fa2055c00b17d2042c552407380161c3c06686e901560b4403940ab80161c3c951934f019a25e437585fd01e6148438287070156084a079c00b0232047401f40cd86fa0334079871d022f002c28a40f3aaa2033438b80df80161b4c58540cd801603340058d1d01e6349406f800b0e1e2e540058b0701c61ba43758591131e17b4290870706ae34143358c9881bf002caa8870f131e037c2e787052a2613ac27984ef016e004c757805927520fcc21f40f38016554438786eb1a3a263c06f803d07f203cc2e78705197a1b54a89869b19d2206490a8487057a15d42db876b00e20a1c26740f380161bac4c785ed0c4a1ad206fc00b2546145438e800b06fa4a8c69880df0e1e1b94695800b0dd61ba42c886770be6344c2e185071a3a10ec4c7852707b603d4578866122e2349441191a5099646fc406886310ea029420b845d07de138422386b70612045c36a80f301d2099a08bc00b22e217cc306880b08fa18ac31a86631e9e3264843827d0f6903ce069848681d3130c6cd845f090d037e00580cda5464d3a061d10d222e116c4ac40c1a5be208a05bc00b20cd02d62ab94d080a71ebc3b9846a808716c4316400b801602d405b80430b2a11ea021c00b115e237405b400b816e010c40c80b700a6002a05bc0cd0dd502d60668dea816342340f58eee815709840e9409d8d5a))) (q (ReplayFast.packedGroup 6 0x4f4183858f059606fc07883a503de061c15041efa0de07bc766430780ce062c3d041c38386019a179c06900d63c7209ec06705e6495c539813d1b9a070e0c58772827b04f41798ddf022a495c5398595002e384c1e78067060e37fc1928e1d0b0619b43b982cb0ef6057c703816d1c2e034c2d18d9f239e1e4c8f1883303862522192c2f305a229ca183c2f3058a29ca09ecd8b05e6377c0358a7300ce0ed40af81a30316067c70b8dcd1c0e168c1548219060e367c1ee84371c3638442f482db027a1e4c8fe81cd058a4a3a183c055060701fc85642f390320bca17ec29903a10bce6c58001040225c46da407581ee24bc03a42798346106a01fc055055209248564017807e005c0e582d105e5005e0338279076a057c02a803f00020aa4122824b04920bf418180a71da239d42fb86391d9a068c72e801727d10c0e0338279076a00fc00082bf1e86068c31c8f3e85fb019c13c83b5007e00046c58e1b040236d40d186391c2d0bde9a28e1485e700fc37642e58532320a166ced104023eda13cc03f04f20b341f685970dd90b3625e846884f347941f583e705e6026a137c5c3010109b649184150101098636381b8807f164c01f83ea84b70dfc03142579fc6079c73a403f807e07ee23194e8817702ec02a40f3802623c478540a39c0e3adc82b900521fa4c3487c403fa9d2019c40c803f234630341ee936504b500fea74881903f6164c03380a30966006c2f686e3007e026c08c87a1033e004c499954b03460c943d488f104ae0d8c1668116814753a40fd806701e6082c051825b8d26026a105c5fd041608de0eb809a84170ff400785fd0b261e840c587a92a96068c0ca84eb11e20974337870d04a607d2079c067007f221c1da850d252e03cc009837b1032068c01f41fb97f2018a0f0c43f023506ee2fc80338066069e1b08278834b41ac208906c80cf019c099c971042d019e0088819115e019c108800700260b2c0dd40678266206445780670422069406b855f03c22abc1c381a7058a188c01682fd01d107860d285d7000d0696108801103c2153c03186bf0d9606920f0c13300ce004440c88af0b2a084421c916d29b216ac25f8513034b4664009413381c2019a093c82d0bb903a61b181f50311035e2c484bd29b1019e02a8067018e47fc02a40679be6362c03381e1000220646ef4099966e046a042d06f082641aa033cdf303f6362a01acf3f08263cea019c36f163900be11b822901fe081a016c1f507e21b5a003c00704220dd4039806705a20b1400986e90ffa1bb42ca85ff059653a40168011008600dc01a830303ea0d8c1d5805501c21a24261802f084210cc35988d6805f25bc19c402d800e02dc0038067058a0844009803105a21ba41ba86ed059600bc1818033005a1ff4a74820b00e6037402c84890236130c24387f7010a07d41b190a1069e117c8ab85c705ed0216136862b0391019e00383750422085c457800500ee17bc0098043006200b401980b701ba016407484c30fee09849c2862b09ce1ad412e9303058242844b3845c8087084414780b6807314841ad401181ae010a003c0110422004c016806706ea00e400282170c121734003406781ba14fc2868066800f153c1ba8039002208440098033005a00c445782170bde17cc0028791010a1b8c26f82cf059249242a0938512ce2fac85981c90c1a428400340858dd214ec40485d503f20b4c339954480230844008801280f7107c12d804388c20152008c3750072001445782170422049c02a846100f624ac12f83ab002215642c88589109201e43e0922703f25512008c21106ea049c02a8039115e0014230825f075624ac03d82170086150461684eb055a0044160830680870154457800508c2097c1d580991256085c2f7821100861d04386850d0a76182403c811b0c52011c1cf832e808715442ea82ac80730dd41688043026600e2021c2d10422004c01680430a1a019c06e853b0dd1010e1ba82d10422004c2a08809010a015457380430349021629f8211002620242a0802d00620dd416882cb058a029403384b5010a010e099941303c617b437e80428267082c3764085814a0fc485082fd010a0d8c1e2403983c60dd409983f50596084400982c5024e01541728461007200d401b8395070214fc27a837d04de1acc04c860911ae2fea137c4f50abe18042f682e104de131437f843f073607221c0c50f07010e566d1854107032fac0d8437d87e20abc1d543758efa1dcc3d082f303c50dbe391838e86c314c4085834e85ef046c1ce83cd05ee49e421d840b18890ce68dd893311b60dd20fbc1f708ad060e0c1815285ff37348098413202d0abe16282cb05fa0d8a0b6c43d02da046a13cca95020a0b62115cb11161e0f7479641c781f6087a0dec4130235039e16386ec818304bc0fc4055816e039c17f80550a6203041e5889b01e6556c45540c181820bba073d55100ab02dc15780e701fa015203bc609042d015607382af037a09e44f0833901ce0abc2a782ff0636142c06681c713c608ac03b86e100aa2c8c2de87ee8673039c157854f05fe0c6c28580cd073e0ce444d89e304561b8402a82b51646046c2de94910fde004c05089a08673278413cc0e7055e153c17f80cd067214b44f1947d0dc24c5444584092922496c13c89eb21ba555219cc0e7037a) (q (ReplayFast.packedGroup 6 0x52840c984bd098212dc3a5812b10261d8407887e301122b6c082822880a32064000403d8002206401e403f897a12fc12d403d8032079c01a8001002a04f40339469014e015401e815f02fe05ec0b282a514fa415c12b8251273216bc9408f251eba066c28886cd0d32018c202853c807b006409e8035002a51a40f3801720d6161c66b803d025603c4a1d8f02807b000401e8449105a005400c8067027a00d4a3480a703ce005c835858719ae008c3c78407010a1624a94403d80ce006409e8035002a51a4053805503ce005c835858719ae0874491802305e6000401e905720061d340278407010a0dfc2c481ad00c612fc093403d814e03c49b08f02806b0064000813d002e005466b8067245e00d410c824f04c6094c1b680ef007a034c02a83b502be00fc0f3825720d64f3c2c39442807f057c038806f236a335c7d78f771ec60f3c2f485a71e664f3c53e87930f2e06b48fe87f30f9e04ac0e682db068a3e5c0288045007e20cc1f2831f06460e9c33c92770dc63ee2028c3e1007f160c1648fb8807b00540008067245e00d4131836d049e086400c813d002e335c0b68923017e015414c832f24ee00f47d78f63082200fc8e186cd01361f5201fc02500a100f60f3825720d611543ac40358002019c9178019027a005c00a8cd7054a0aa40af80a501a605b44918197006a06b41b6812b01e200f40f3825720d6069418c403d9eee022c7b14019802e019c00c8e47007a487c127816d01a60aa201ec0670032391c00b8ec9002a39742c3813d19ae39d40b2803d02da034c15483dd04323b44a2193ce807b04f400a8e5d1cea0594012800100ce0064723922f1d16005c764858719ae00d476885a70462510c09f40358b12202c13183dd0b52212c8224019860604f401180171d92005472e858719ae019c00c803502be03440af80230b0e046c2098ecd035a05ac75b4035802a005c7648001027a00d420384131d9a162405a8237024d00d602a80171d92005472e8587000204f466b811b097a1304031878f02fe05ec7668eb70d9a1f5200cd2a700a9000609e8017002a335c03380010396006401e816d089a398420887fb0eaa00fc03a9333057e008c0518035009d01d6124921f054a0aa473a815f014a0094027403f800239843fd87550822072c10080bf007e0afc124921f054a3d8c0af8a1e807f15fc31e821d059a057c12582a4807b005c00a80010032072c09e8cd700ce00f401f845b0176029406982bf004601a403a82a502be06b418384fc80eb01a4100845b0432091c03a8fac8177072c02a82a9014e092415f40a39cba072c0008219048a092c73a82cd02ca01461c193ce80971b142ef843905c900fe0008017002a00642bf81cb027a335c033803f01a60afc0e88e5d03960004122824b1cea41fc166403f802a072c01f8066807b005c00a80010032072c09e80671cca104c08d82a1002e0054732813d00020064209811b0396019c0318239048a0aa425e81ba806b057c15240199d9208047d7401592e2005c0338015006a0ce40b6401580ce09dc09089710be6005410287ad104a04f40c38e75004a044c00b8ec900320f3c2ca83b50552057c0d182191d9a3cc442384130b4615e422487930f321e6ca6c87f30ea620dc2f1821b00a2172c41985270cf2134a01ac48900ce09dc09089710be6005410287ab10be04f40c38e75004a005c7648019014a034c723834f1d9a104c0b9811b009e13043a5803d24264efc332401592e2019c09e8187002a0ce400b806702da012c05d80d30069012e2ca811b00960ed40cf82a904320ed40af805500e201bc05190131e26405c802857907ba48bc21b82df20363f8c80887f10ff2167c2f4844310a607342e583450d5a4004163901c81470aa410c83b502be015403780a303863cfc83783dd086e45142f493cf0f2647f42a481cc81470aa410c805500e201bc4238f330f2607bc79d91fd20d60f7421b9135224217a416281cd068a438a025c0a501a612f479d8f3f1e2646bc40584191af23c7200ac13d002a25c42ca8187002e019c053806900aa0c940df816d06b604ec08d84c1097a018c40586e30596028c17f804b047a08bc83942ffa02e40743568116809701a405380150f72012a09dc06700aa005c192813d12e2061c04282ff045e0d84025c04b06a243e2025c02301e205bc025874b24261d849df813f027602348a2859d05b611bc822825522490d6e033813d014e015400b81bf00d20c94011801512e2061c1ad811b010a0bfc117836106a243e4078816f00961d2c9098761277e04fc04691450b3a11bc2f6862d258241121b0c023082605cc9d387990ea6012c07882cb21e90d6e033813d014e015400b81bf02da25c426080630dc60be41a8c19f0ee50d3e03383398b2a14aa197c70f007a523c3a2432592e2019c0e982990ee50c1e0789361009508e61838ec9202644c40f7811b014a034c25b87b90c723cec11c913500364482183c11b060e029406984b7064a4db43fd8755065e3cfc7898173143d0cbe034882e864b391c7668e752ada18e411c8ed100363b1a183c2a904960c1c76886391d990c1e1548249043201540e180a72ada3c4a150c4c1007d07be02a82a9014e092479d41c380aa0aa405382491e7d06fe13c8066830f070c03391fb03160a9412683510002) (ReplayFast.packedGroup 6 0x2c04d8003039615ac491804f0036034c03080730082004c09a80f7022e03bc960825503920b8496684c28083248c06981cb0ad60a9402080130bb22684261404f816e006e01f800b0136006c2a78055039620b42f982770076013c08d916d04dd013e298850d24925244714870f007b00f4015810101f60b6201ec03d020e26a454b8a8f06be318201ec20306760e5c10f86e11df647e42fa403b80aa05e40e0401b803600fc005854f23760a642b4811b009e020200dc03f00160aa401d823f004603ba005c01b0552002c00d803f2376221c152803b023647b40d181a1047e008c19080650001002e00d82a900360a940c5819f0342068c0058119007e000c962803d01a60b44162801302621bb4374802d013a20d4405870d04b9006e1688119007e1bb437482c505964bac3b98595022200040af82990316004c04781fb0122028c08d80b10e5208ac03a801b016a094c190807103d60d0475c8edf075e105a05ac273106a1b5c0e4401b80aa006c1ee83b88163132417086df0c56027412e40a3842a0e8c17c93670cea1b5c12e8147025a4a62048c80b05c2131c262853b2895023e9758119007e000c01e94e9016a479201ec43d007a046a01fc8190122023c01f80030dd61bb44b8844d055202c41258245048e0924235811d014610ac17084c88147028c12e870d106a004a051c6c504c1024617e808f90321bb41da82a50492091c12281d712e202440a082bf01ee0354000839f0602156c0c886c911d500fe01f83b50a9e46ec1528569048e092440c897102820afc1e38e64807f0bf401f8249055100fe01f8247055100fe02a808f10321bb416882bf015202bc01f408f82be06841e9808e8123000c40c844c811f047417788190dda0b2403a814080cb07ac76d8ed708263632025c04b1ece3f440b786cd1f41012e0bd816520621b34804403f8562000201ec001007a028c0f58de4807b44ec77481eb2115000e01e811b000612ac02a4003809620640478003009615ac01e811b091202442c485930172020401f8065094212542e39365182d02e600080b9017610447e481e5210d02ee14580008173128c000403f891202041368621081e000401f81fd1b710246001804b0ad600f424480b9054a02449b28012812315ac416811b09120cb469b929722da00ec31083e9012102e6001804b1016023c1b6803d0532049c3218080811f023c14c80b8811f012c00185950ad620b4405803d14d64bac8f6811b091201bc047823f08061ca405e40b98ee6012e025805992e2072a025c04b09121bb42cc880303a2092406c404b89f21bb401e80b900961baa01ec0bb007a122402c8119016b24cc05a859b076a062c0d181a10232552c220850d05a21bb42fe80f307ba10dc0ca838904ba1ad202cc03d0912016205dc03d000712240018059813622840eb403d81760154244803d00b24b1413c843c807b02ec02a8059237601cc24480d9103e072c1df856b0dc624cc0da82a50082552c08b8033026a129401e822480b3016400987c5023215ac0e540bb814a122405d92bb07a902ee24480a518a60f7496d40b98196399205ac3b50342068c21e40b183be131c124824b29c5028e7718d911dd210f40de409d91e220d436c408d8eea1e5437b86f50c1a13949f980f881130514148812f01121a1c19882ba811712d408d4089839e22ba042cea921aa116c866407586ae008c15691c700f101c68758e01082643b2037c335004501a60e9823f00460622033c22701fe0b5a031c22d03b5014e0af800680a3112c05c8f8f02ea36f2027c5c32ae1013607f83488047008c223810e807f032411a403d865223dc05b80130c421fa4000834d006b0f0c3528cb2804716b4076810e802b104c00f400b910e000c03984bd0236005408c80d300460a7c14c819f0346062c009800105a207444788835058a4794a3786d9005a0d8c00583208047000c25e8053041a330a00cc12f000d000e2328469002a000c10680e08007008c00c80150232221c039800301b607540da81d28007221c039801500020a640cf81a303a602c43ad8003082a046c23c888705a2027408b40238032005408c88870e1e008c000881900264d9401a8299033e068c0c591e506f64b8c371820b00360abc005851d022d00d600a80e0804704bc00cc7af002f083400340158232188400a92eb000d005608c862108d203540034001827a005400c8035007a3c14053805501b200f400a80511eee045400c813d006a3c14053805500d2008c00b8faf079e000466b806700de086401f8081081a15e42098f630236094412684c106da03bc03185e90b3e03dc37180891f721d943a791d5009e19b413882c11f2d00fe0338019027a00d400a803d1e0a029c02a806f0532014403480230002005c66b807106da00fc09580f100ea1d2c781804d2692101c9cc40758432008c90987610de602247b180f7049a03ba01fc00100ce006409e8035002a00f478280a700aa01bc14c803f024a1f52038c5890bda035c436406f802a014400c8067027a00d401e8f05014e3ddc034802300020a940af806f035a065c0958f6301e208bc781874b24261d848e793bf011a16747db846f208901be03382a502be00540288019027a00d401e8f05014e01547bb80690046005c7d78001010210342098f630236)))) (q (q (ReplayFast.packedGroup 6 0x6403781dd00a2096417883c9014307e43e082ac80df00dc011801911a500963ef805a8047014c04f8041011602c4012803705ea18cc211806f0142008c0a3406f80a60bd411f4037813e014c01b94e8804b027c029803729d2006410b809f00a601040458037016602c400c806f015a0094083889880470bd4011402581420a340838101152e2a2c660861b10363d5c6d38f0f1e861ec4079839f004a090a056c581039501be08385ea80a707ec3768145003207ec0e5811b00a617c403780ad013e02c48d680b501420ee20a2c01903f6072c02981d88237046c02980ad003207ec10b80e1028a0f8c04f80b3013a02c404081f504ca13d417d81b8828b00640fd81cb00a6051208dc23f00a7006402981fb042d014e029829103ee02b2055cd23015503ae14d8dad05463dfa029c15f015a027c059809d0162020400c816b00a60384075805080a705ac056809f013a014c1278251048a05b4243811a82db006423181ca82d7027c0598019016207b40fd834a81d70bc4aa040ad813e02b48d686ed013e02b4a74409f81d6164c04f40eb81d61bb20a3ce271dbe029c7a541458c6a22240fa8708827f006410b405580ae015200cc3470031048e39487c1024500c6018805e827b0cfc0a64135893a12b466a40bd817a04a2098cf551ea218e47a941238dba2482065c1290a81007e06380cb0dda1a1412e401b803e006a04fc463013d044e2d484d681eb017402a403f825214fa01ac03501ea04d401f40f58226041c0e38112806b04c401a813c807f03d40898281022603d407e813f0246516c33b80f50e3e044c01f8b81020e013c3bf8b84824700d407a403f827e048c01f813082471a9407ac13f053a03d4091821f027a04c4015803f0525048e193870f00e6087c3508113007e1c14149860d0a82150c0948269068603ec08840f5800204f414e813f026203d40948a7f0262044c14e81c7024503d60898297062a1a3c07a82dd024503d62e182670e1e0bbca2d803f00b607d433b82930c560d0c07a8326827f04fc0988145027b04f4089413f828a0a74066821f000204fc091c531043e00ac0918292828b033408986a50262041c08980010502048c0278113063603f45c087eb170904fe07d8113822604fa0a0c05d0021044e143814115e62a3c080811301a505060a0854f15f505060a08afd050e14c438a8a8e828314c414387c1007e2bec547955b15e504fe01a8286826b04d4287813b0a7e04fc57b80fd170904fe02081131706063c1198af2827b03fc10f40938022024c0094135843e0a1c2a781348277143c088853e826b03fc098413384ee001a098c035050504b602b8012825709ec242412789ee1424020853e824b015c97b4123822614fc23484650252181c05e412184f61202052c0a505d5017e052805e823702942634119814a431a070c0a50555028605280a080ab038402a40dd81ba0152056c0ad00a9028e051805480bb017402a4115852a0152089c4bf00a9044625c805481ab035402a4097812e0152087c29f00a9015e02b80548127024c02a4095812a0152067c0cf00a9012e025917881f3149424640f780e60e2a079c17f0fb503c603982e281df000436d40ed800219a2074c001062501ee122807a81b7000445440d98002215a06bc0010da901de000807681a7031c23440d18002139a065c0010425032600085fe818f000430440bf8002181205ec40707d502ee20383e68173101c2ef40b78882046a05ac4af023502ce214811a816310ac08d40ad897a046a051c4b70235027620e811a80bb017408d40918ba2046a047c43102350206213811a80eb10bc08d407187f6046a034c51102350196039899c80c30004305405b80021b54375404f823646ec02a40418236130402a403f8002060201ec67728b500ee0978216806f12ec08d401f803e36340568da0803f02cc05f8e4880373d2476c80a71c45005608080fb0331002e06d805480130ecc0b3902d0c7240ba001c2e905cd00060278819000622bc2ca87a10012007c108801b002602dc2a780010036016c08d85c30075002600180010f8e002a000c0030efa00dc000800908d211ac25791e48013000401e8119003601540018069002a1b7c0044015800200dc00d84b1016d000600d8055000611844b8801b0ebe018401b803f0002000c2ca85fd008220643a181e9016e000c39884bb0a7621ac00a811a80c300dc000801b00aa000c234881912821d0a01ec01b007e1ca405b4037807e00dc394801b016d00de4b8800310f200043a185f3007e1c3c00d805500c201942988731006e12d4063803d007501964b880030b2a01a4030880b0232006c17084c680c325c4001887900021d0c00d894100a900fe3a4800303aa01cc0f1854f00c2492401bc037007d018600181d500e600043a181e30bfa467c08d8061008207a4209801f0dca0332030c54300e5013e00181328083164c23194d8806f000408d91ed10f206a2016c3c107ae2cac07e830e8037000c108801b000e188400982d1051e004401b86ed058a0b2c0e880e900d200b41b9403f8b2a21e4a6c8439003d006e001877c80172064457400384ee000c01f800b0136072c49185f30ad6006c039804f01aa000401980410532004c03083c307820d342938301044a4df408d92cd05664b040914061807e) (q (ReplayFast.packedGroup 6 0x5a00ec0b70006078200bc70f003e01ca00ac01b0dde005c066801d0a6200d401986e1099a149c4598029044e0d541bb8031274a20740468015022100a600d86ef002e033400e80330a4e133401a86e1116600a4346833b07ee00c2019c01b060a00a41104031811600fa00ec0170082006c3778017019a12949599395107a469406d80ff0cee4cf411040178a9e005c1db80ff0779005e00086850dde153c00986e90dda02fc0648061006200cc02982ad002e0b0419b82cb0d9e1b34077800708ba202400e811502b607c200bc6ef006a000434286ed017e03242a780310066014c00980170ac24c0c1628055021e045422e8157005e1ae40d5805781fe088a02ac001000e049400240178dda000415e954501b2005a029cc91065613ea019c001011208fc08a800680630424018401b8066006c02a808f000201b4027803500c6038c02b80a105de27fc707811101aa026c8e28053022a09ac008405780360154027854f00ea170c0318127000200d4047806d0e2229c498a831d00de004c04f814b00ae043c3f0405581ea006e063805f0102006c2a780828037017c063808100aa1c7c18d8107009e00d42e19293014e006c03cc6e10569017e06380fd013a017c2a7807880ef0354008405f80ee047402f871f01e2040402780350a0e170c370927323ae29c4445867706120ebc05687d31a1e036208ec71f05ea516c39485f3017e035c33b860d0202013c70785c3024612248a483af19e103c603b835706d60bbc02f4089847e02240e440d581aa03c2035c58700d5046e13e952c81ef03fc18b40f580c603ec047406b80d650ba079c0a302ed01ee0798001113e08242de8007036e01ec6cd40f38002082408e80f1825a001a006c00d01c237da075c3af214902be3758c5b00b5006e1af80af014d005600d801481a7006c9f540a58036029205dc01b0175031e00d81a68067006c01940c5803603da05ec01b135102d600d80f080cb006c03240b380360672058c01b033102be00d842c815b006c98940ab80360fb2054c01b2359029e00d8bae8143006c1d0409f80360e7204ec01b1639026e00d8398811f006c1cb408380362eb2040c01b175501e600d8b1e80ef006c46f407580360e4a037c01b072101b600d838480c7006c16c405f80362c8202ac01b1529014e00d823a80a304b40fc404b81ea001a020c225006f006c039838f005606ca018c0fb0449009e081810903fd008e99d84d680430a14009401f9b46033200dc0d30002031c001846a8033100404a8480801f084400380550025002601180090492006404d8bd480130024007801f17a9003e011811500120a440fb800300460454004802100360a4408c805f00ea023c00780770b8a045c34a8160804300240118115000612ac24e84ad0256014a00dc0310046045400180190042009c006801b015e3c547848f551ea63c7c0b282408037000c0138021003616340048023022a04740e7824700e638dc1c483de804f00840048023022a000c25584a7093a12b409584691aa900860048023022a000c00c8209004200c40118209003600240398291022a000c00c800d02a2053401b80270096059404f8f08803700240188023022a000c00c801b04120084006831102a2053401b8027929e01b40358e4a804312ac253849d095a04ac04d8d548037002401880230522045400180190042006c013849d095a307a013c0230006014408a401b8006120a004c003090601040188023052204540018019004e09d4104801b00121094006803702ca055201bcf15014e39ea004c0091ea202a4227401b8062009c13a8023041201041488115000600dc031915f003604640474063806a0d640558078806f008c14881530229009e0118291022a060c020803100460a4408a80030032018c04080270046010414881150006006401b8f09013e3f2c2e2822701060d52013c023048e010401882910432000c00c806f013a00dc7e78f091ece3df42d38027075a1e8c907814305aa0c2c0fc8fa0813f02e404790d0806f010401880230522045400180370172023c006816521a23c5201bc0190006008c0188041048e027c01b8008813f00c4001804100460a4410c917b20563d440b1908b0b4e009c1d687a3241e050c16a81f8813b00640018023022a0a44018804100c60206287804b001a14f47ca805f0102027c04e8162813f05f40b39009013b1b0440440819f963d9c0b8880903e63e8203bcf5101523ba2031c70f291e1c3c066838d03f206c429e91191f42402409480bd0c76059408c80b90b26018a037c023022a0a440c14041804601dc08a40318046093c0018115008212ac095824d0522053c0188003006a01bc03bc4ab000600fa037c4ad093a0ccc09a83590035014e19981011765014686881308083008c122824d049e0a4408a80030062006c01a800d027a0bda01bc0c717a9008e00c821700ee53a2005c25f018a002a001c019006e085c011829100a6000c04f81830081000e01b8023013e02cc0588019000600d4037884904aa0142037c251026d01464248ed503e2092c19f80ea8007006401b809f016602c402888490046000c0f882470395000e04f80b10166014c00c8051008202740408ed503da057c01a833d0142000c1a9405182be014c01b8023013e02cc04e80b10102) (ReplayFast.packedGroup 6 0x2cb40508b26817b012c0274085806a153c29880a5019a02f459680b9164e003402581108037021400d401582ba0052064c0f90035031e245801a81870d9400d40bb8a52006a05cce4d003502de3f6801a8167357c00d40b1a91a0052056c0150c3a006a055c4d9002902a624d8014814f286400a40a58036556c00a40a1aaae006a04fc98100290276612801a813726bc00a40998efe006a04acd050035024e6fd801a811f1fac00d402b8056006a046cc590035022e5ee801a8113168400d408793a6006a041d1f700350206a3e801480f711dc00d40779bae006a03ac45b003501be1ed801a80db111400d406b8a4e006a033c5250035018e18d801480c30c3400a4059851a005202bc28900290156247801a808f129400d4045820e005201ec10b002900b61b38014805309fc00a4023820a005200cc35f0029003e38f8014801b00340078031006d003600d80150046003c253828d005a000400c8369001a0a4485a8029065203aa006c0150036129c1468119001a011c0228a8680530ab40e490c280470054007802d00324a5c0838015003614c45458a99153a1c7c63e877f007a02f200cc037001f003c027802d0046025400c89130025008e00781208033005404a83710025003e00780230032019c089858900c64c1a00cc067004600b400c93cb0052000410680570036128444283108053008c2c080588047120c01680cf012e025423f84e909e20ffc02a806100ce008c01480b880cf00040874061802a29841d7801b0dda02a416780c280ab006c2508001041a043c0ac80550622015e47a801280ab13c42748589004500b6025805500ae01840338001022a043c035802d00ae0184033804b00aa000408a810f01e601ae2c485ed0bf631cc5e9922480cf018402b80550096018c033802d8036128402b85bd08fe13a41f7893f0a7e00b2033c04b01e6012c030805700aa018e00086ed021e162a030c01b0096150c03980630942015c02a80610002045403380f280c3006c2a1807300ae01842294067800231cc087955107e5018e00d805500963bbc031917308a6000410682091fa201ac84640618b1a02aa02bc01b002a0184250805700aa012c2a18073020a45f421a955b0b8e000408a810f047e5544503405780ae0186030818d00c7012c05580190aba004a030c0550096033c090405780ae1ca400a801b00ae041407e955b2aa22cc202bc0550096015c0008115021e006c00a84a1006a0d7411f810501fa45742e38ab280af005400d84a100aa012c298813b2ab600d407e800106ba2cb408a83db047e02ec8aa4055801e012e0808014809303f400a4041812a53f201fcb6d0c362eca01bc015021a04040838a9a8067043400a4027803601249c74015804e554401380150066153c0d74033802a037a017c01b010e2f72013c015004e00cc02082f5005d00ce00d804b006e00cc292871d1c0620f401f80f6804f006c2f9804b006e00cc013805500ae149447382770422040c096801100bf02540094057803617cc01b804b0b8612840198027002a01040178e0f223e27fc088860d0c5618940fa80570cc609dc10880e880af006c42f927901f60c5a02ac5f3009600dc013801500aa01040178e0f13fe001c088862b01c1015600d85250266239a025c033004e012c02a83a90206028c00c801280ab012c07f80328097009c00a8041005e1ca404c403fa4f2006a01bc033007e019c01b403f807e14c401980b101f600540e280270222383a01fc033004e1c3c03982d701f600fa019c227003600cc0ff8041094a01cc2928c851082218c41f8839107a46940008503004e088499c8dd70cee1bb402a822307760c0408480a3021e012a02ac0bf0be609ec00a8203077a03b464880e9040e15bc08d830101224ae2019c0150a6200bc0198027044e1c3c04c803f03fe011411088ff003500fe08885428067006c11381ff007e04a4019803d0efd00fe00d8027044e07fca2d81690cee022c3bf8032804f00fc0138531002a00bc88f8e291c1e27fc12a812904d602941088076809b04a400e403f804e14c400a802f007e0bd4a2d8e2913fe41142da82c9059e2faa01fc0270a62005401781f5223d00be06680b2804f01540008027008200fc22c8067005e015c15b402f803612940398525190a2104431883f107220ec4088503077601346a7802e809b0c04103861b009901560138001022a0844003812d0125009e0138040809b043c097801b091e085c10785f300f6197a01fc015007e00dc02680ff054d013600d804d007e00dc252852500e6015408b802f190a4b0c6a7405580361a84026803f006e009c039838d0e1a183424b8001022a001c02e8042809b00fc0268036807f0cec00d8073091e08940ff82270a4a3214000883b107e204441c8027007e034c02a82071982186c03f84db02720c04087814080ab0ef400a80ed040500fe00d8001091e01cc1128525190a20ec4088015040607fc222803f040e0e3408a804b16aa001a01fc01b091e01cc2928c85107e20e441d8811088a186c85e84db009604e4087845c802b005402a803f0586040c0ff403f802a1bbc00b803e80ab006c3778017006a1b8400a82ed03fe00fc16184a500a60d2418b945f1bae20ec051808c80a7304400d403f8a62153c0584029817e1a0c376401f8dde))) (q (ReplayFast.packedGroup 5 0x1bc048814900ba06da017c00300022ecc0398b6d007e0054045885d10c201fc40888390106138409c80dd005b043c05a401f800201cc015801b0dda008c33b80b5013e04fc43d811510c600fc04d4005aaa2001400dc489008e01540068bb3014a35aa002c005003e554401080030092000c000807312262efc03180d1018a1bb403586770132004401180b50762015c04f85c510f60f4443183d90136006c08a803e80470004087803a803f1a049104005800200140878115023e5544011802d01d21af41b181f5036207e400f815709fd00b616486ec8047000410680e6804300f400140058002008408f8023000a085c0e780bf0072001a011c89f01cd008616288ae803f000c01e80b4800700d4001802d153a007c460802f00662a7c12e8081111e218c010800d0062122408885c3014e016454586670c1a0b82010c003005a2a740198a9f0102223c431802f04ba007c4608a9700aa01b45e78617010e02ac1f7804f150e016433385bd0042008a019c001005a00bc0018a9d003e1ca454d804700ce140c642883f107200dc54680b100660eec1bc8011150e2a5c087805d0096010c5454037805e1ca4001804d071a2a2c014805300962a5c01b80108097186c025405380062a6c0168a9d003e019c47385f30dda19dc0468a98806f00bc3948036809b000c01787291536011c0168a9d003e019c642884110c6489c306804b152e18ac5458029012600dc008404b805e1ca401b8001000600bc3948a9b008e00b454e801f00ce321441d881100f601fc420886301362a1c0878006805f000c0168a9d005e2a5c0258a9f00a6021c0658a9a8097000c54b80551182016c306804b1536013442e881100f6027402781851131013600188c100b6183437585f3005a2a7400f80af215e0164027404b8dd219dc00188c100b6183437585f300aa00b454e801f00ce321406488410162218c3c08015151500be001802d153a007c374867715320264018801100662a6a016c54f00062a6caa88a9f005a2a5c54c801f00ee00cc008402d80a600d200fc003001e007c0398a9d0f822a7a011c001009900761f7801c8023028c00640038046000a003c211000e04b40084003812e02140328adb005a00bc5929551166608fc595804b000218640068003091200a403980a3014201bc559810f218100be042809715b600b4014806500e6015401780950be6138c2728727015a2cca04bc085006e000408a808500ca554459988e900e600d40038b2b017204b45928097002102862e382b910ba219c3ca88070df2138405b40858a62029404287290f820bd447780d70c1a02f402585430222) (q (ReplayFast.packedGroup 4 0x141568049007a01cc108800716ee002c03f869101122eca00dc003009200f45a440158006012401e80051781004600180490021004e02480028023000c010800900262d2400a8bb30022009c5dc40158006000401080131692015c01a800517821b84489807300aa01b430b80c301521244055885d111e045c33388170d3201a42de808302c20072009c001006a00840028bc10012043c0098bb30152223c40b80b300fe001a009c0010012043c01089130017017c0034009808a000a002c003008a5544001803d022e00142b285610aaa00242b7804100250026001800100e600ac031801b000a159400480d3018a01ac00580150be61bb40118677016a027c2e2887b07a2218c03a809b007e045407681f91d3d00560018001000a01cc015800901a6002c5d9801b003e2db401f801501162174430807f102220e404184e1027200b4003401f8006002c038850b00c61a7c2b285610aaa01cc07687df16ee1a3c92385bd0b8a4dfc05a400b80e21a7c2b285610aaa00a402b8b6d016a1f7c048937e80130004002855f00e600ac2b285610aaa007c004802904ee015c5b680b501da009403e812f10ca0af4371800b00a20b4a004c0030002007c2f980730056018c00d80050aca15842aa802f022a03b43ef8009214a432c0fc80c1018a) (ReplayFast.packedGroup 3 0x8017000a000c003800d008a0442003c005000e00043878013001e1f0448b805b0c1a0bd42f98bb501762eea003c0050012013a000c0030092000c0028009009e00d400080630b86023c9498bbd003201e2000c0050012153c027800105ea383c2f981111776031c5da40018002001400180090a9e013c5e18007021e2d2c0138bba800f00142a78917006a001c005807f176a02cc71a80a8800b000c0228003002200f4024800500c22dda002c001002a045400240158006007400d8015006a012401e801100e62ddc5b680e510ee49a200ec001021e001600180150022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41793 : (runProg 6 (evenMask 217) (s41793,get4 s41793 0) p41793).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6297 := (m.poolC false [17, 20] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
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
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h56 h70 h78 h90 h120 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u94 := (R u126 (R u90 (R u78 Z1564 78) 90) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u77 := (R (R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94) u110 110)
  have u74 := (R (R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94) u110 110)
  have u111 := (R u109 (R u77 Z2321 77) 109)
  have u105 := (R u109 (R u77 Z2324 77) 109)
  have u101 := (R u109 (R u77 Z2326 77) 109)
  have u125 := (R u109 (R u77 Z2327 77) 109)
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u76 := (R u90 (R u78 (R u74 Z497 74) 78) 90)
  have u66 := (R u90 (R u78 (R u74 Z502 74) 78) 90)
  have u106 := (R u90 (R u78 (R u74 Z504 74) 78) 90)
  have u13 := (R u77 Z618 77)
  have u79 := (R u109 (R u78 (R u77 Z648 77) 78) 109)
  have u69 := (R u109 (R u78 (R u77 Z653 77) 78) 109)
  have u93 := (R u109 (R u78 (R u77 Z654 77) 78) 109)
  have good : Claims4 f s41793 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3653,(R Z7513 u94 94),(R u1 Z3 1)⟩,⟨Z1114,Z4791,Z1114,Z1114⟩,⟨(R u107 Z1828 107),Z5375,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2770,Z6831,Z2770,Z2770⟩⟩,⟨⟨Z308,Z3866,Z7610,Z308⟩,⟨(R u56 Z1211 56),Z4895,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R (R Z2044 u101 101) u111 111),Z5502,(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,⟨(R u126 (R u90 Z2979 90) 126),(R Z6956 u70 70),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨(R u16 Z785 16),(R Z4208 u79 79),(R Z7740 u94 94),(R u16 Z785 16)⟩,⟨Z1409,(R Z5013 u76 76),Z1409,Z1409⟩,⟨(R u43 Z2247 43),(R (R Z5732 u93 93) u106 106),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3246,Z7069,Z3246,Z3246⟩⟩,⟨⟨Z1006,Z4555,Z7841,Z1006⟩,⟨Z1593,(R (R Z5260 u79 79) u93 93),Z1593,Z1593⟩,⟨(R u49 Z2529 49),(R Z6716 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3471,Z7419,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z88,Z3710,Z7540,Z88⟩,⟨Z1152,Z4814,Z1152,Z1152⟩,⟨Z1869,Z5400,Z1869,Z1869⟩,⟨Z2827,Z6856,Z2827,Z2827⟩⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z3996,Z7644,(R (R Z350 u69 69) u79 79)⟩,⟨Z1241,(R Z4937 u76 76),Z1241,Z1241⟩,⟨(R u56 Z2061 56),Z5558,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u107 Z3044 107),(R (R Z6973 u70 70) u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z883,Z4266,(R Z7769 u94 94),Z883⟩,⟨(R Z1435 u26 26),(R Z5035 u76 76),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5767,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3283,Z7103,Z3283,Z3283⟩⟩,⟨⟨Z1027,(R Z4626 u106 106),Z1027,Z1027⟩,⟨Z1629,(R Z5280 u79 79),Z1629,Z1629⟩,⟨(R u49 Z2578 49),Z6740,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3519,Z7447,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z141,Z3761,Z7571,Z141⟩,⟨Z1172,(R Z4849 u93 93),Z1172,Z1172⟩,⟨Z1888,Z5430,Z1888,Z1888⟩,⟨(R u56 Z2845 56),(R Z6886 u70 70),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4054 u76 76) u79 79),Z7660,(R u16 Z367 16)⟩,⟨(R u90 (R u74 Z1336 74) 90),(R Z4957 u76 76),(R u90 (R u74 Z1336 74) 90),(R u90 (R u74 Z1336 74) 90)⟩,⟨Z2093,(R Z5662 u93 93),Z2093,Z2093⟩,⟨Z3085,(R Z6997 u70 70),Z3085,Z3085⟩⟩,⟨⟨Z960,Z4336,(R Z7786 u94 94),Z960⟩,⟨Z1471,(R Z5199 u79 79),Z1471,Z1471⟩,⟨(R (R (R Z2484 u80 80) u110 110) u111 111),Z5797,(R (R (R Z2484 u80 80) u110 110) u111 111),(R (R (R Z2484 u80 80) u110 110) u111 111)⟩,⟨Z3324,(R Z7141 u94 94),Z3324,Z3324⟩⟩,⟨⟨Z1044,(R Z4735 u76 76),Z1044,Z1044⟩,⟨Z1660,(R Z5306 u79 79),Z1660,Z1660⟩,⟨(R u56 Z2639 56),Z6790,(R u56 Z2639 56),(R u56 Z2639 56)⟩,⟨Z3559,Z7464,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z3828,Z7593,(R (R Z189 u66 66) u76 76)⟩,⟨Z1189,(R Z4870 u106 106),Z1189,Z1189⟩,⟨Z1969,Z5473,Z1969,Z1969⟩,⟨(R u56 Z2862 56),(R Z6939 u70 70),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R Z4092 u76 76),Z7696,(R (R Z405 u70 70) u80 80)⟩,⟨Z1384,(R Z4992 u76 76),Z1384,Z1384⟩,⟨(R u43 Z2222 43),(R Z5708 u93 93),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u45 Z3121 45),(R Z7014 u70 70),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z990,Z4484,Z7805,Z990⟩,⟨Z1577,(R Z5219 u79 79),Z1577,Z1577⟩,⟨(R u113 Z2512 113),Z5829,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3382,Z7401,Z3382,Z3382⟩⟩,⟨⟨Z1098,(R Z4772 u79 79),Z1098,Z1098⟩,⟨Z1754,Z5335,Z1754,Z1754⟩,⟨(R Z2680 u120 120),Z6810,(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3606,Z7491,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3671,Z7525,(R u1 Z9 1)⟩,⟨Z1125,Z4798,Z1125,Z1125⟩,⟨Z1840,Z5381,Z1840,Z1840⟩,⟨(R u126 Z2780 126),Z6842,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z321,Z3881,Z7617,Z321⟩,⟨(R u56 Z1219 56),(R (R Z4922 u76 76) u79 79),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2049,Z5527,Z2049,Z2049⟩,⟨(R u126 (R u90 Z2990 90) 126),(R Z6961 u70 70),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R u16 Z795 16),(R Z4218 u79 79),Z7745,(R u16 Z795 16)⟩,⟨Z1413,(R Z5018 u76 76),Z1413,Z1413⟩,⟨(R u43 Z2251 43),(R Z5746 u93 93),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z3261 u111 111) u125 125),Z7076,(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨Z1015,Z4564,Z1015,Z1015⟩,⟨Z1605,(R (R Z5265 u79 79) u93 93),Z1605,Z1605⟩,⟨(R u113 Z2549 113),(R Z6721 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3491,Z7424,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,Z7547,(R u1 Z101 1)⟩,⟨Z1156,Z4818,Z1156,Z1156⟩,⟨Z1875,(R Z5407 u106 106),Z1875,Z1875⟩,⟨Z2832,Z6863,Z2832,Z2832⟩⟩,⟨⟨(R u16 Z355 16),Z4016,Z7648,(R u16 Z355 16)⟩,⟨(R Z1251 u120 120),(R Z4942 u76 76),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u56 Z2066 56),Z5565,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z3063,(R Z6977 u70 70),Z3063,Z3063⟩⟩,⟨⟨Z906,Z4274,(R Z7773 u94 94),Z906⟩,⟨(R u90 Z1441 90),(R Z5041 u76 76),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5773,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u126 Z3293 126),Z7110,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z1031,Z4648,Z1031,Z1031⟩,⟨(R u16 Z1633 16),(R (R Z5286 u79 79) u106 106),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2602 113),Z6747,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3525,Z7451,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z161,Z3767,Z7576,Z161⟩,⟨Z1177,(R Z4854 u93 93),Z1177,Z1177⟩,⟨Z1943,Z5449,Z1943,Z1943⟩,⟨(R u56 Z2849 56),(R Z6893 u70 70),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R u16 Z371 16),(R Z4064 u76 76),Z7664,(R u16 Z371 16)⟩,⟨(R u90 (R u74 Z1343 74) 90),(R Z4961 u76 76),(R u90 (R u74 Z1343 74) 90),(R u90 (R u74 Z1343 74) 90)⟩,⟨(R Z2100 u120 120),Z5667,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3093,(R (R Z7002 u70 70) u94 94),Z3093,Z3093⟩⟩,⟨⟨Z969,Z4360,(R Z7790 u94 94),Z969⟩,⟨(R Z1490 u13 13),(R Z5203 u79 79),(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u49 Z2491 49),(R Z5804 u106 106),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3339,Z7146,Z3339,Z3339⟩⟩,⟨⟨Z1065,(R (R Z4740 u76 76) u93 93),Z1065,Z1065⟩,⟨(R (R Z1674 u80 80) u94 94),Z5317,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨Z2648,Z6795,Z2648,Z2648⟩,⟨Z3581,Z7469,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3842,(R Z7597 u94 94),(R u1 Z195 1)⟩,⟨Z1193,Z4876,Z1193,Z1193⟩,⟨(R (R (R Z1993 u70 70) u101 101) u110 110),Z5481,(R (R (R Z1993 u70 70) u101 101) u110 110),(R (R (R Z1993 u70 70) u101 101) u110 110)⟩,⟨(R u56 Z2866 56),(R Z6943 u70 70),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4102 u76 76),(R Z7704 u94 94),(R u107 Z558 107)⟩,⟨Z1390,(R Z4997 u76 76),Z1390,Z1390⟩,⟨(R u107 Z2228 107),(R Z5712 u93 93),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R Z7022 u70 70),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z994,Z4502,Z7811,Z994⟩,⟨Z1581,(R Z5225 u79 79),Z1581,Z1581⟩,⟨(R u113 Z2516 113),(R Z5842 u106 106),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3395,Z7406,Z3395,Z3395⟩⟩,⟨⟨Z1102,(R Z4776 u79 79),Z1102,Z1102⟩,⟨(R Z1780 u66 66),Z5353,(R Z1780 u66 66),(R Z1780 u66 66)⟩,⟨(R u49 Z2694 49),Z6814,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3616,Z7495,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R Z7531 u94 94),(R u65 Z27 65)⟩,⟨(R Z1143 u94 94),Z4803,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1850,Z5385,Z1850,Z1850⟩,⟨(R u56 Z2791 56),(R Z6848 u94 94),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z325,Z3885,Z7626,Z325⟩,⟨Z1228,(R (R Z4927 u76 76) u79 79),Z1228,Z1228⟩,⟨Z2053,(R Z5539 u93 93),Z2053,Z2053⟩,⟨(R u43 Z3018 43),(R Z6965 u70 70),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4232 u79 79) u106 106),Z7750,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1421,(R (R Z5023 u76 76) u106 106),Z1421,Z1421⟩,⟨(R u107 Z2276 107),(R Z5755 u106 106),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u56 Z3269 56),Z7081,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨Z1019,Z4572,Z1019,Z1019⟩,⟨(R (R Z1621 u79 79) u93 93),(R Z5270 u79 79),(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,⟨(R u113 Z2553 113),(R Z6725 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3498,Z7430,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,Z7556,(R u65 Z117 65)⟩,⟨Z1161,Z4825,Z1161,Z1161⟩,⟨Z1879,(R Z5420 u93 93),Z1879,Z1879⟩,⟨(R Z2836 u120 120),Z6870,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z359,(R Z4026 u106 106),(R Z7652 u94 94),Z359⟩,⟨Z1267,(R (R Z4946 u76 76) u106 106),Z1267,Z1267⟩,⟨Z2077,(R Z5574 u106 106),Z2077,Z2077⟩,⟨Z3073,(R Z6981 u70 70),Z3073,Z3073⟩⟩,⟨⟨(R u90 Z924 90),Z4302,(R Z7777 u94 94),(R u90 Z924 90)⟩,⟨Z1448,(R Z5048 u76 76),Z1448,Z1448⟩,⟨Z2435,Z5780,Z2435,Z2435⟩,⟨(R u126 Z3302 126),(R Z7128 u94 94),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z1035,Z4698,Z1035,Z1035⟩,⟨Z1638,(R (R Z5292 u79 79) u106 106),Z1638,Z1638⟩,⟨(R u113 Z2612 113),Z6782,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3543,(R Z7455 u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z165,Z3794,Z7583,Z165⟩,⟨Z1181,Z4860,Z1181,Z1181⟩,⟨Z1953,(R Z5461 u93 93),Z1953,Z1953⟩,⟨(R u56 Z2853 56),(R Z6900 u70 70),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z386,(R (R Z4080 u76 76) u93 93),Z7675,Z386⟩,⟨(R u90 (R u74 Z1353 74) 90),(R Z4969 u76 76),(R u90 (R u74 Z1353 74) 90),(R u90 (R u74 Z1353 74) 90)⟩,⟨(R Z2177 u10 10),Z5684,(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨Z3098,(R (R Z7006 u70 70) u94 94),Z3098,Z3098⟩⟩,⟨⟨Z980,Z4392,(R Z7795 u94 94),Z980⟩,⟨(R (R Z1541 u26 26) u62 62),(R Z5210 u79 79),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u49 Z2499 49),Z5815,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3355,Z7158,Z3355,Z3355⟩⟩,⟨⟨(R (R Z1089 u69 69) u93 93),(R Z4744 u76 76),(R (R Z1089 u69 69) u93 93),(R (R Z1089 u69 69) u93 93)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5322,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2664,Z6800,Z2664,Z2664⟩,⟨Z3586,Z7478,Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z263,Z3854,(R Z7601 u94 94),Z263⟩,⟨Z1197,Z4882,Z1197,Z1197⟩,⟨Z2006,Z5487,Z2006,Z2006⟩,⟨(R u113 Z2928 113),(R Z6947 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4112 u76 76),Z7713,(R u16 Z582 16)⟩,⟨Z1394,(R (R Z5003 u76 76) u93 93),Z1394,Z1394⟩,⟨(R u107 Z2239 107),(R (R Z5719 u93 93) u106 106),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3220,(R Z7027 u70 70),Z3220,Z3220⟩⟩,⟨⟨Z998,(R Z4533 u93 93),Z7818,Z998⟩,⟨Z1585,(R Z5234 u79 79),Z1585,Z1585⟩,⟨(R u113 Z2521 113),(R Z5856 u106 106),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3437,Z7411,Z3437,Z3437⟩⟩,⟨⟨Z1106,(R Z4781 u79 79),Z1106,Z1106⟩,⟨(R u43 Z1789 43),Z5362,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2720 113),Z6819,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3632,Z7501,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3686,(R Z7535 u94 94),(R u1 Z39 1)⟩,⟨Z1148,(R Z4807 u106 106),Z1148,Z1148⟩,⟨Z1862,Z5392,Z1862,Z1862⟩,⟨(R u56 Z2796 56),(R Z6852 u94 94),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z345,(R Z3976 u76 76),Z7633,Z345⟩,⟨Z1233,(R (R (R Z4931 u76 76) u79 79) u106 106),Z1233,Z1233⟩,⟨(R u56 Z2057 56),Z5546,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u107 Z3035 107),(R Z6969 u70 70),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4244 u79 79),Z7756,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1431,(R Z5029 u76 76),Z1431,Z1431⟩,⟨(R u45 Z2300 45),Z5761,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u56 Z3273 56),Z7094,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨Z1023,Z4592,Z1023,Z1023⟩,⟨Z1625,(R Z5276 u79 79),Z1625,Z1625⟩,⟨(R u113 Z2557 113),(R Z6730 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3505,Z7436,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,Z7567,(R u65 Z127 65)⟩,⟨Z1165,(R Z4843 u106 106),Z1165,Z1165⟩,⟨Z1884,Z5424,Z1884,Z1884⟩,⟨(R u56 Z2841 56),Z6874,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z363,Z4031,(R Z7656 u94 94),Z363⟩,⟨(R Z1279 u26 26),(R Z4952 u76 76),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2084,Z5585,Z2084,Z2084⟩,⟨Z3077,(R Z6993 u70 70),Z3077,Z3077⟩⟩,⟨⟨Z941,(R Z4327 u93 93),(R Z7781 u94 94),Z941⟩,⟨Z1457,(R Z5194 u79 79),Z1457,Z1457⟩,⟨Z2456,(R Z5790 u106 106),Z2456,Z2456⟩,⟨(R Z3315 u120 120),(R Z7137 u94 94),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z1039,Z4707,Z1039,Z1039⟩,⟨(R u16 Z1644 16),(R (R Z5298 u79 79) u106 106),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2617 113),Z6786,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3550,(R Z7459 u94 94),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z174,Z3823,Z7589,Z174⟩,⟨Z1185,Z4865,Z1185,Z1185⟩,⟨Z1961,(R Z5467 u106 106),Z1961,Z1961⟩,⟨(R u56 Z2858 56),(R Z6935 u70 70),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R Z4084 u76 76),Z7681,(R (R Z401 u70 70) u80 80)⟩,⟨Z1362,(R (R Z4973 u76 76) u106 106),Z1362,Z1362⟩,⟨(R u43 Z2212 43),(R Z5697 u106 106),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3102,(R Z7010 u70 70),Z3102,Z3102⟩⟩,⟨⟨Z985,Z4412,Z7800,Z985⟩,⟨Z1573,(R Z5214 u79 79),Z1573,Z1573⟩,⟨(R u113 Z2508 113),Z5822,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3373,Z7166,Z3373,Z3373⟩⟩,⟨⟨(R (R Z1094 u69 69) u93 93),(R Z4750 u76 76),(R (R Z1094 u69 69) u93 93),(R (R Z1094 u69 69) u93 93)⟩,⟨Z1731,(R Z5329 u93 93),Z1731,Z1731⟩,⟨(R Z2675 u120 120),Z6806,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3601,Z7482,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R Z271 u14 14),Z3861,Z7605,(R Z271 u14 14)⟩,⟨Z1203,Z4888,Z1203,Z1203⟩,⟨Z2021,(R Z5494 u106 106),Z2021,Z2021⟩,⟨Z2949,(R Z6952 u70 70),Z2949,Z2949⟩⟩,⟨⟨(R Z750 u13 13),(R Z4194 u79 79),(R Z7736 u94 94),(R Z750 u13 13)⟩,⟨Z1400,(R (R Z5007 u76 76) u93 93),Z1400,Z1400⟩,⟨(R u43 Z2243 43),(R Z5725 u93 93),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3236,(R Z7033 u70 70),Z3236,Z3236⟩⟩,⟨⟨Z1002,(R Z4542 u93 93),Z7831,Z1002⟩,⟨Z1589,(R Z5255 u79 79),Z1589,Z1589⟩,⟨(R u49 Z2525 49),(R Z6597 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3463,Z7415,Z3463,Z3463⟩⟩,⟨⟨Z1110,Z4787,Z1110,Z1110⟩,⟨(R u107 Z1815 107),(R Z5370 u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u56 Z2750 56),Z6824,(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3639,Z7505,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3654,Z7517,(R u1 Z4 1)⟩,⟨Z1115,Z4792,Z1115,Z1115⟩,⟨(R u107 Z1830 107),(R Z5376 u106 106),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u126 Z2777 126),Z6833,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z309,Z3868,Z7611,Z309⟩,⟨(R u56 Z1214 56),Z4897,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R (R Z2046 u101 101) u111 111),Z5507,(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,⟨(R u126 Z2983 126),(R Z6957 u70 70),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4212 u79 79) u93 93),Z7742,(R u16 Z786 16)⟩,⟨Z1410,(R Z5014 u76 76),Z1410,Z1410⟩,⟨(R u43 Z2248 43),(R Z5733 u93 93),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3255,Z7072,Z3255,Z3255⟩⟩,⟨⟨Z1007,Z4556,Z7847,Z1007⟩,⟨Z1594,(R (R Z5261 u79 79) u93 93),Z1594,Z1594⟩,⟨(R u49 Z2530 49),(R Z6717 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3473,Z7420,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3712,Z7541,(R u1 Z89 1)⟩,⟨Z1153,(R Z4815 u93 93),Z1153,Z1153⟩,⟨Z1870,Z5402,Z1870,Z1870⟩,⟨Z2828,Z6857,Z2828,Z2828⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4004,Z7645,(R (R Z352 u69 69) u79 79)⟩,⟨Z1244,(R Z4938 u76 76),Z1244,Z1244⟩,⟨Z2062,(R Z5560 u106 106),Z2062,Z2062⟩,⟨(R u107 Z3045 107),(R Z6974 u70 70),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z899,Z4268,(R Z7770 u94 94),Z899⟩,⟨(R Z1437 u26 26),(R (R Z5036 u76 76) u106 106),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u45 Z2330 45),(R Z5768 u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u56 Z3284 56),Z7106,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨Z1028,(R Z4628 u106 106),Z1028,Z1028⟩,⟨Z1630,(R Z5282 u79 79),Z1630,Z1630⟩,⟨(R u49 Z2579 49),Z6742,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3521,Z7448,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z158,Z3762,Z7573,Z158⟩,⟨Z1173,(R Z4850 u93 93),Z1173,Z1173⟩,⟨Z1889,(R Z5443 u93 93),Z1889,Z1889⟩,⟨(R u56 Z2846 56),(R Z6888 u70 70),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4056 u76 76) u79 79),Z7661,(R u16 Z368 16)⟩,⟨(R u90 Z1337 90),(R Z4958 u76 76),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2096 u120 120),Z5663,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z3087,(R Z6999 u70 70),Z3087,Z3087⟩⟩,⟨⟨Z962,Z4350,(R Z7787 u94 94),Z962⟩,⟨Z1473,(R Z5200 u79 79),Z1473,Z1473⟩,⟨(R (R (R Z2485 u80 80) u110 110) u111 111),Z5799,(R (R (R Z2485 u80 80) u110 110) u111 111),(R (R (R Z2485 u80 80) u110 110) u111 111)⟩,⟨Z3328,(R Z7142 u94 94),Z3328,Z3328⟩⟩,⟨⟨Z1051,(R Z4736 u76 76),Z1051,Z1051⟩,⟨Z1669,(R Z5311 u79 79),Z1669,Z1669⟩,⟨(R u56 Z2645 56),Z6792,(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3572,Z7465,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3829,Z7594,(R Z190 u66 66)⟩,⟨Z1190,Z4871,Z1190,Z1190⟩,⟨Z1981,Z5476,Z1981,Z1981⟩,⟨(R u56 Z2863 56),(R Z6940 u70 70),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4096 u76 76),(R Z7698 u94 94),(R u43 Z519 43)⟩,⟨Z1385,(R Z4993 u76 76),Z1385,Z1385⟩,⟨(R u43 Z2223 43),(R Z5709 u93 93),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 Z3195 126),(R Z7016 u70 70),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z991,(R Z4492 u106 106),Z7807,Z991⟩,⟨Z1578,(R Z5221 u79 79),Z1578,Z1578⟩,⟨(R u113 Z2513 113),Z5831,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3384,(R Z7402 u94 94),Z3384,Z3384⟩⟩,⟨⟨Z1099,(R (R Z4773 u79 79) u93 93),Z1099,Z1099⟩,⟨Z1755,Z5337,Z1755,Z1755⟩,⟨Z2681,Z6811,Z2681,Z2681⟩,⟨Z3608,(R Z7492 u94 94),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3672,Z7526,(R u1 Z12 1)⟩,⟨Z1128,Z4799,Z1128,Z1128⟩,⟨Z1841,Z5382,Z1841,Z1841⟩,⟨(R Z2783 u120 120),Z6843,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z322,Z3882,Z7618,Z322⟩,⟨(R u56 Z1220 56),(R (R Z4923 u76 76) u79 79),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2050,Z5529,Z2050,Z2050⟩,⟨Z2999,(R (R Z6962 u70 70) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z796 16),(R Z4220 u79 79),Z7747,(R u16 Z796 16)⟩,⟨Z1418,(R Z5020 u76 76),Z1418,Z1418⟩,⟨(R u43 Z2252 43),(R Z5751 u93 93),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3262 u111 111),Z7077,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨Z1016,(R Z4566 u106 106),Z1016,Z1016⟩,⟨Z1607,(R (R Z5267 u79 79) u93 93),Z1607,Z1607⟩,⟨(R u113 Z2550 113),(R (R Z6722 u70 70) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3493,(R Z7425 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,Z7552,(R u1 Z104 1)⟩,⟨Z1158,(R Z4820 u106 106),Z1158,Z1158⟩,⟨Z1876,Z5409,Z1876,Z1876⟩,⟨Z2833,Z6864,Z2833,Z2833⟩⟩,⟨⟨Z356,Z4018,Z7649,Z356⟩,⟨(R Z1252 u120 120),(R Z4943 u76 76),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u56 Z2068 56),(R Z5566 u106 106),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z3065,(R Z6978 u70 70),Z3065,Z3065⟩⟩,⟨⟨(R Z907 u26 26),Z4280,(R Z7774 u94 94),(R Z907 u26 26)⟩,⟨(R u90 Z1443 90),(R (R Z5042 u76 76) u106 106),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5774 u106 106),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u126 Z3294 126),Z7112,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z1032,Z4656,Z1032,Z1032⟩,⟨(R u16 Z1635 16),(R Z5287 u79 79),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u113 Z2603 113),Z6779,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3528,Z7452,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z162,Z3769,Z7577,Z162⟩,⟨Z1178,(R Z4856 u93 93),Z1178,Z1178⟩,⟨Z1944,Z5451,Z1944,Z1944⟩,⟨(R u56 Z2850 56),(R Z6895 u70 70),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z372,(R Z4066 u76 76),Z7667,Z372⟩,⟨(R u90 (R u74 Z1347 74) 90),(R Z4963 u76 76),(R u90 (R u74 Z1347 74) 90),(R u90 (R u74 Z1347 74) 90)⟩,⟨(R Z2101 u120 120),Z5669,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z3095,(R (R Z7003 u70 70) u94 94),Z3095,Z3095⟩⟩,⟨⟨Z970,(R Z4378 u93 93),(R Z7791 u94 94),Z970⟩,⟨(R Z1492 u13 13),(R Z5205 u79 79),(R Z1492 u13 13),(R Z1492 u13 13)⟩,⟨(R u49 Z2492 49),(R Z5806 u106 106),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3351,Z7149,Z3351,Z3351⟩⟩,⟨⟨Z1067,(R Z4741 u76 76),Z1067,Z1067⟩,⟨(R (R Z1675 u80 80) u94 94),Z5318,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2652,Z6796,Z2652,Z2652⟩,⟨Z3582,Z7474,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3845,(R Z7598 u94 94),(R u1 Z200 1)⟩,⟨Z1194,(R Z4877 u106 106),Z1194,Z1194⟩,⟨(R (R (R Z1994 u70 70) u101 101) u110 110),(R Z5482 u106 106),(R (R (R Z1994 u70 70) u101 101) u110 110),(R (R (R Z1994 u70 70) u101 101) u110 110)⟩,⟨Z2893,(R Z6944 u70 70),Z2893,Z2893⟩⟩,⟨⟨(R (R (R Z559 u73 73) u76 76) u79 79),(R Z4103 u76 76),Z7705,(R (R (R Z559 u73 73) u76 76) u79 79)⟩,⟨Z1391,(R Z4999 u76 76),Z1391,Z1391⟩,⟨(R u107 Z2229 107),(R Z5714 u93 93),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R Z7023 u70 70),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z995,Z4504,Z7812,Z995⟩,⟨Z1582,(R Z5226 u79 79),Z1582,Z1582⟩,⟨(R u113 Z2517 113),Z5844,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3432,Z7407,Z3432,Z3432⟩⟩,⟨⟨Z1103,(R Z4777 u79 79),Z1103,Z1103⟩,⟨(R (R Z1781 u66 66) u106 106),(R Z5357 u106 106),(R (R Z1781 u66 66) u106 106),(R (R Z1781 u66 66) u106 106)⟩,⟨(R u49 Z2699 49),Z6815,(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3617,Z7496,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z3682,(R Z7532 u94 94),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,⟨(R (R Z1145 u70 70) u94 94),Z4804,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1853,Z5387,Z1853,Z1853⟩,⟨(R u56 Z2792 56),(R Z6849 u94 94),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z332,Z3886,Z7629,Z332⟩,⟨Z1229,(R (R Z4928 u76 76) u79 79),Z1229,Z1229⟩,⟨Z2054,(R Z5541 u93 93),Z2054,Z2054⟩,⟨(R u107 Z3028 107),(R Z6966 u70 70),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4234 u79 79),Z7753,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1422,(R Z5024 u76 76),Z1422,Z1422⟩,⟨(R (R Z2294 u76 76) u106 106),Z5756,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3270,(R Z7086 u94 94),Z3270,Z3270⟩⟩,⟨⟨Z1020,Z4580,Z1020,Z1020⟩,⟨(R (R Z1622 u79 79) u93 93),(R (R Z5271 u79 79) u106 106),(R (R Z1622 u79 79) u93 93),(R (R Z1622 u79 79) u93 93)⟩,⟨(R u113 Z2554 113),(R Z6726 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3500,Z7432,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,Z7557,(R u65 Z118 65)⟩,⟨Z1162,(R Z4838 u93 93),Z1162,Z1162⟩,⟨Z1880,Z5421,Z1880,Z1880⟩,⟨(R Z2837 u120 120),Z6871,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z360,(R Z4028 u106 106),(R Z7653 u94 94),Z360⟩,⟨(R Z1275 u26 26),(R Z4947 u76 76),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2079,(R Z5576 u106 106),Z2079,Z2079⟩,⟨Z3074,(R (R Z6983 u70 70) u94 94),Z3074,Z3074⟩⟩,⟨⟨(R u90 Z927 90),Z4304,(R Z7778 u94 94),(R u90 Z927 90)⟩,⟨(R u90 Z1450 90),(R Z5050 u76 76),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u16 Z2450 16),Z5782,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨(R u126 Z3303 126),Z7132,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z1036,Z4700,Z1036,Z1036⟩,⟨(R u16 Z1639 16),(R Z5293 u79 79),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2613 113),Z6783,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3545,(R Z7456 u94 94),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z166,Z3799,Z7586,Z166⟩,⟨Z1182,Z4861,Z1182,Z1182⟩,⟨Z1955,Z5464,Z1955,Z1955⟩,⟨(R u56 Z2855 56),(R Z6932 u70 70),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨Z389,(R Z4081 u76 76),Z7677,Z389⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z4970 u76 76),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R Z2178 u10 10),Z5686,(R Z2178 u10 10),(R Z2178 u10 10)⟩,⟨Z3099,(R (R Z7007 u70 70) u94 94),Z3099,Z3099⟩⟩,⟨⟨Z982,(R Z4400 u106 106),(R Z7796 u94 94),Z982⟩,⟨(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R Z5211 u79 79) u93 93),(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R (R Z1542 u14 14) u26 26) u62 62)⟩,⟨(R u49 Z2505 49),(R Z5817 u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3357,Z7159,Z3357,Z3357⟩⟩,⟨⟨(R Z1090 u93 93),(R (R Z4745 u76 76) u106 106),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5324,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2669,Z6801,Z2669,Z2669⟩,⟨Z3591,Z7479,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),Z3858,(R Z7602 u94 94),(R Z268 u14 14)⟩,⟨Z1199,(R Z4883 u106 106),Z1199,Z1199⟩,⟨Z2017,Z5489,Z2017,Z2017⟩,⟨(R u113 Z2934 113),(R Z6949 u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z589 u10 10),(R Z4120 u76 76),(R Z7733 u94 94),(R Z589 u10 10)⟩,⟨Z1395,(R (R Z5004 u76 76) u93 93),Z1395,Z1395⟩,⟨(R u107 Z2240 107),(R Z5720 u93 93),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3232,(R Z7029 u70 70),Z3232,Z3232⟩⟩,⟨⟨Z999,(R Z4534 u93 93),Z7822,Z999⟩,⟨Z1586,(R (R Z5247 u79 79) u93 93),Z1586,Z1586⟩,⟨Z2522,(R Z5861 u106 106),Z2522,Z2522⟩,⟨Z3439,Z7412,Z3439,Z3439⟩⟩,⟨⟨Z1107,(R Z4783 u79 79),Z1107,Z1107⟩,⟨(R u43 Z1801 43),(R Z5363 u93 93),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2734,(R Z6820 u94 94),Z2734,Z2734⟩,⟨Z3633,Z7502,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3688,(R Z7536 u94 94),(R u1 Z41 1)⟩,⟨Z1149,Z4808,Z1149,Z1149⟩,⟨Z1863,Z5394,Z1863,Z1863⟩,⟨(R u56 Z2797 56),(R Z6853 u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),(R Z3982 u79 79),(R Z7634 u94 94),(R (R Z347 u69 69) u79 79)⟩,⟨Z1235,(R (R Z4932 u76 76) u79 79),Z1235,Z1235⟩,⟨Z2058,Z5548,Z2058,Z2058⟩,⟨(R u107 Z3037 107),(R Z6970 u70 70),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4252 u79 79),Z7759,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1432,(R (R Z5030 u76 76) u106 106),Z1432,Z1432⟩,⟨(R u45 Z2306 45),(R Z5762 u106 106),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3274,Z7097,Z3274,Z3274⟩⟩,⟨⟨Z1024,(R Z4600 u106 106),Z1024,Z1024⟩,⟨Z1626,(R Z5277 u79 79),Z1626,Z1626⟩,⟨(R u113 Z2558 113),Z6735,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3506,Z7439,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,Z7568,(R u65 Z128 65)⟩,⟨Z1166,Z4844,Z1166,Z1166⟩,⟨Z1885,(R Z5425 u106 106),Z1885,Z1885⟩,⟨(R u56 Z2842 56),Z6875,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u16 Z364 16),Z4032,(R Z7657 u94 94),(R u16 Z364 16)⟩,⟨(R u90 Z1284 90),(R Z4954 u76 76),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2086,(R Z5653 u93 93),Z2086,Z2086⟩,⟨Z3078,(R Z6994 u70 70),Z3078,Z3078⟩⟩,⟨⟨Z957,(R Z4328 u93 93),(R Z7782 u94 94),Z957⟩,⟨(R Z1464 u76 76),(R Z5196 u79 79),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2478,Z5791,Z2478,Z2478⟩,⟨Z3318,(R Z7138 u94 94),Z3318,Z3318⟩⟩,⟨⟨Z1040,Z4708,Z1040,Z1040⟩,⟨Z1647,(R (R Z5300 u79 79) u106 106),Z1647,Z1647⟩,⟨Z2626,Z6787,Z2626,Z2626⟩,⟨Z3553,(R Z7460 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z177,Z3825,Z7590,Z177⟩,⟨Z1186,Z4867,Z1186,Z1186⟩,⟨Z1962,Z5468,Z1962,Z1962⟩,⟨(R u56 Z2859 56),(R Z6936 u70 70),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z402 u70 70),(R Z4086 u76 76),Z7682,(R Z402 u70 70)⟩,⟨Z1365,(R Z4974 u76 76),Z1365,Z1365⟩,⟨(R u43 Z2213 43),Z5699,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3103,(R Z7011 u70 70),Z3103,Z3103⟩⟩,⟨⟨Z986,Z4418,Z7802,Z986⟩,⟨Z1574,(R Z5215 u79 79),Z1574,Z1574⟩,⟨(R u113 Z2509 113),(R Z5823 u106 106),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3375,Z7398,Z3375,Z3375⟩⟩,⟨⟨Z1095,(R Z4768 u79 79),Z1095,Z1095⟩,⟨Z1742,Z5330,Z1742,Z1742⟩,⟨(R Z2676 u120 120),Z6807,(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3602,Z7483,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R Z272 u14 14),Z3862,Z7607,(R Z272 u14 14)⟩,⟨(R u56 Z1205 56),(R Z4889 u106 106),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2022,(R Z5496 u106 106),Z2022,Z2022⟩,⟨Z2960,(R Z6953 u70 70),Z2960,Z2960⟩⟩,⟨⟨(R u16 Z782 16),(R Z4196 u79 79),(R Z7737 u94 94),(R u16 Z782 16)⟩,⟨Z1403,(R (R Z5009 u76 76) u93 93),Z1403,Z1403⟩,⟨(R u43 Z2244 43),(R Z5727 u93 93),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3237,(R Z7035 u70 70),Z3237,Z3237⟩⟩,⟨⟨Z1003,(R Z4544 u93 93),Z7834,Z1003⟩,⟨Z1590,(R Z5257 u79 79),Z1590,Z1590⟩,⟨(R u49 Z2526 49),(R Z6599 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3464,Z7416,Z3464,Z3464⟩⟩,⟨⟨Z1111,(R Z4788 u93 93),Z1111,Z1111⟩,⟨(R u107 Z1818 107),(R Z5372 u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2759 u62 62),Z6827,(R Z2759 u62 62),(R Z2759 u62 62)⟩,⟨Z3641,Z7506,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,(R Z7522 u94 94),(R u1 Z5 1)⟩,⟨Z1121,Z4794,Z1121,Z1121⟩,⟨Z1833,Z5377,Z1833,Z1833⟩,⟨(R u126 Z2778 126),Z6834,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z310,Z3875,Z7612,Z310⟩,⟨(R u56 Z1216 56),Z4902,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2047 u111 111),(R Z5521 u93 93),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u126 (R u90 Z2985 90) 126),(R Z6959 u70 70),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4214 u79 79),Z7743,(R u16 Z787 16)⟩,⟨Z1411,(R (R Z5015 u76 76) u106 106),Z1411,Z1411⟩,⟨(R u43 Z2249 43),(R (R Z5738 u93 93) u106 106),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z7073 u94 94),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨Z1008,Z4558,Z1008,Z1008⟩,⟨Z1597,(R (R (R Z5262 u79 79) u93 93) u106 106),Z1597,Z1597⟩,⟨(R u49 Z2531 49),(R Z6718 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3488,Z7422,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3713,Z7542,(R u1 Z91 1)⟩,⟨Z1154,Z4816,Z1154,Z1154⟩,⟨Z1873,(R Z5403 u106 106),Z1873,Z1873⟩,⟨Z2830,Z6858,Z2830,Z2830⟩⟩,⟨⟨Z353,Z4010,Z7646,Z353⟩,⟨(R Z1249 u120 120),(R Z4940 u76 76),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u56 Z2063 56),Z5561,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z3047,(R Z6975 u70 70),Z3047,Z3047⟩⟩,⟨⟨(R Z904 u26 26),(R Z4270 u93 93),(R Z7771 u94 94),(R Z904 u26 26)⟩,⟨(R Z1439 u26 26),(R Z5037 u76 76),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u45 Z2331 45),Z5769,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3287 u62 62),Z7108,(R Z3287 u62 62),(R Z3287 u62 62)⟩⟩,⟨⟨Z1029,Z4632,Z1029,Z1029⟩,⟨(R u16 Z1631 16),(R Z5284 u79 79),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2587 49),Z6743,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3522,Z7449,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z159,Z3763,Z7574,Z159⟩,⟨Z1175,(R Z4851 u93 93),Z1175,Z1175⟩,⟨(R u45 Z1892 45),Z5444,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2847 56),(R Z6889 u70 70),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z369,(R Z4060 u76 76),Z7662,Z369⟩,⟨(R u90 (R u74 Z1341 74) 90),(R Z4959 u76 76),(R u90 (R u74 Z1341 74) 90),(R u90 (R u74 Z1341 74) 90)⟩,⟨(R Z2098 u120 120),Z5664,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z3089,(R Z7000 u70 70),Z3089,Z3089⟩⟩,⟨⟨Z967,Z4352,(R Z7788 u94 94),Z967⟩,⟨Z1477,(R Z5201 u79 79),Z1477,Z1477⟩,⟨(R (R Z2486 u80 80) u111 111),Z5801,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,⟨Z3335,(R Z7143 u94 94),Z3335,Z3335⟩⟩,⟨⟨Z1063,(R Z4737 u76 76),Z1063,Z1063⟩,⟨(R (R Z1672 u80 80) u94 94),Z5313,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u56 Z2646 56),Z6793,(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3575,Z7466,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z3830,Z7595,(R (R Z191 u66 66) u76 76)⟩,⟨Z1191,Z4873,Z1191,Z1191⟩,⟨(R (R (R Z1991 u70 70) u101 101) u110 110),Z5478,(R (R (R Z1991 u70 70) u101 101) u110 110),(R (R (R Z1991 u70 70) u101 101) u110 110)⟩,⟨(R u56 Z2864 56),(R Z6941 u70 70),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4100 u76 76) u106 106),(R Z7700 u94 94),(R u43 Z522 43)⟩,⟨Z1388,(R Z4994 u76 76),Z1388,Z1388⟩,⟨(R u43 Z2224 43),(R Z5710 u93 93),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),(R Z7017 u70 70),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩,⟨⟨Z992,Z4494,Z7808,Z992⟩,⟨Z1579,(R Z5223 u79 79),Z1579,Z1579⟩,⟨(R u113 Z2514 113),Z5836,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3385,Z7403,Z3385,Z3385⟩⟩,⟨⟨Z1100,(R Z4774 u79 79),Z1100,Z1100⟩,⟨Z1756,Z5339,Z1756,Z1756⟩,⟨(R u49 Z2682 49),Z6812,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3613,Z7493,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3675,Z7527,(R u1 Z16 1)⟩,⟨Z1134,Z4801,Z1134,Z1134⟩,⟨Z1847,Z5383,Z1847,Z1847⟩,⟨Z2787,Z6844,Z2787,Z2787⟩⟩,⟨⟨Z323,Z3883,Z7622,Z323⟩,⟨(R u56 Z1221 56),(R (R Z4925 u76 76) u79 79),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2051,(R Z5532 u93 93),Z2051,Z2051⟩,⟨(R u43 Z3005 43),(R Z6963 u70 70),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u16 Z797 16),(R Z4224 u79 79),Z7748,(R u16 Z797 16)⟩,⟨Z1419,(R Z5021 u76 76),Z1419,Z1419⟩,⟨(R u107 Z2273 107),Z5753,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R Z3263 u111 111) u125 125),Z7078,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z1017,(R Z4568 u106 106),Z1017,Z1017⟩,⟨Z1616,(R Z5268 u79 79),Z1616,Z1616⟩,⟨(R u113 Z2551 113),(R Z6723 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3495,Z7426,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3721,Z7553,(R u65 Z115 65)⟩,⟨Z1159,Z4821,Z1159,Z1159⟩,⟨Z1877,Z5411,Z1877,Z1877⟩,⟨(R Z2834 u120 120),Z6868,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z357,Z4020,Z7650,Z357⟩,⟨(R Z1253 u120 120),(R Z4944 u76 76),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u56 Z2069 56),Z5569,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z3067,(R Z6979 u70 70),Z3067,Z3067⟩⟩,⟨⟨(R Z908 u26 26),Z4294,(R Z7775 u94 94),(R Z908 u26 26)⟩,⟨Z1444,(R (R Z5044 u76 76) u106 106),Z1444,Z1444⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5776 u106 106),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3296,Z7117,Z3296,Z3296⟩⟩,⟨⟨Z1033,(R Z4676 u106 106),Z1033,Z1033⟩,⟨Z1636,(R Z5289 u79 79),Z1636,Z1636⟩,⟨(R u113 Z2604 113),Z6780,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3533,(R Z7453 u94 94),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z163,Z3773,(R Z7579 u94 94),Z163⟩,⟨Z1179,(R Z4858 u93 93),Z1179,Z1179⟩,⟨Z1949,Z5453,Z1949,Z1949⟩,⟨(R u56 Z2851 56),(R Z6896 u70 70),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z376,(R Z4068 u76 76),Z7668,Z376⟩,⟨(R u90 Z1348 90),(R Z4965 u76 76),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5671,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3096,(R (R Z7004 u70 70) u94 94),Z3096,Z3096⟩⟩,⟨⟨Z971,Z4384,(R Z7792 u94 94),Z971⟩,⟨Z1521,(R Z5207 u79 79),Z1521,Z1521⟩,⟨(R u49 Z2495 49),Z5808,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3352,Z7151,Z3352,Z3352⟩⟩,⟨⟨Z1068,(R Z4742 u76 76),Z1068,Z1068⟩,⟨(R (R Z1677 u80 80) u94 94),Z5319,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨Z2662,(R Z6797 u94 94),Z2662,Z2662⟩,⟨Z3583,Z7475,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3847,(R Z7599 u94 94),(R u1 Z206 1)⟩,⟨Z1195,Z4878,Z1195,Z1195⟩,⟨(R (R Z1995 u70 70) u110 110),Z5483,(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨(R u49 Z2902 49),(R Z6945 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4104 u76 76),Z7707,(R u16 Z570 16)⟩,⟨Z1392,(R Z5001 u76 76),Z1392,Z1392⟩,⟨(R u107 Z2230 107),(R Z5716 u93 93),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R Z7024 u70 70),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z996,(R Z4514 u93 93),Z7814,Z996⟩,⟨Z1583,(R Z5230 u79 79),Z1583,Z1583⟩,⟨(R u113 Z2518 113),Z5851,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3434,Z7408,Z3434,Z3434⟩⟩,⟨⟨Z1104,(R (R Z4778 u79 79) u106 106),Z1104,Z1104⟩,⟨(R (R Z1782 u66 66) u106 106),Z5358,(R (R Z1782 u66 66) u106 106),(R (R Z1782 u66 66) u106 106)⟩,⟨(R u113 Z2708 113),Z6816,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3619,Z7497,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3683,(R Z7533 u94 94),(R u1 Z36 1)⟩,⟨(R (R Z1146 u70 70) u94 94),Z4805,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1856,Z5389,Z1856,Z1856⟩,⟨(R u56 Z2794 56),(R Z6850 u94 94),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z333,Z3888,Z7631,Z333⟩,⟨Z1230,(R (R Z4929 u76 76) u79 79),Z1230,Z1230⟩,⟨(R u56 Z2055 56),Z5543,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u107 Z3031 107),(R Z6967 u70 70),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4236 u79 79),Z7754,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1423,(R Z5026 u76 76),Z1423,Z1423⟩,⟨(R u45 Z2297 45),Z5758,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3271,Z7089,Z3271,Z3271⟩⟩,⟨⟨Z1021,Z4586,Z1021,Z1021⟩,⟨(R Z1623 u79 79),(R Z5272 u79 79),(R Z1623 u79 79),(R Z1623 u79 79)⟩,⟨(R u113 Z2555 113),(R Z6727 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3501,Z7433,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3737,Z7558,(R u65 Z125 65)⟩,⟨Z1163,Z4839,Z1163,Z1163⟩,⟨Z1881,Z5422,Z1881,Z1881⟩,⟨(R Z2838 u120 120),Z6872,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u16 Z361 16),Z4029,(R Z7654 u94 94),(R u16 Z361 16)⟩,⟨(R Z1276 u26 26),(R Z4949 u76 76),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2080,Z5578,Z2080,Z2080⟩,⟨Z3075,(R Z6984 u70 70),Z3075,Z3075⟩⟩,⟨⟨(R Z932 u66 66),(R Z4325 u93 93),(R Z7779 u94 94),(R Z932 u66 66)⟩,⟨(R u90 Z1452 90),(R Z5055 u76 76),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u16 Z2451 16),Z5787,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨(R u126 Z3306 126),Z7133,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z1037,Z4705,Z1037,Z1037⟩,⟨(R u16 Z1641 16),(R Z5295 u79 79),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2614 113),(R Z6784 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3546,(R Z7457 u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z167,Z3800,Z7587,Z167⟩,⟨Z1183,(R Z4862 u106 106),Z1183,Z1183⟩,⟨Z1956,Z5465,Z1956,Z1956⟩,⟨(R u56 Z2856 56),(R Z6933 u70 70),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z398,(R Z4082 u76 76),Z7678,Z398⟩,⟨Z1360,(R Z4971 u76 76),Z1360,Z1360⟩,⟨(R Z2179 u10 10),Z5688,(R Z2179 u10 10),(R Z2179 u10 10)⟩,⟨Z3100,(R (R Z7008 u70 70) u94 94),Z3100,Z3100⟩⟩,⟨⟨Z983,Z4402,Z7797,Z983⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),(R Z5212 u79 79),(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩,⟨(R u113 Z2506 113),Z5818,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3359,Z7160,Z3359,Z3359⟩⟩,⟨⟨(R Z1091 u69 69),(R Z4746 u76 76),(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5326,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2670,Z6802,Z2670,Z2670⟩,⟨Z3598,Z7480,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R Z269 u14 14),Z3859,(R Z7603 u94 94),(R Z269 u14 14)⟩,⟨Z1200,Z4884,Z1200,Z1200⟩,⟨Z2018,Z5491,Z2018,Z2018⟩,⟨(R (R Z2942 u105 105) u125 125),(R (R Z6950 u70 70) u94 94),(R (R Z2942 u105 105) u125 125),(R (R Z2942 u105 105) u125 125)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4190 u79 79),(R Z7734 u94 94),(R u16 Z729 16)⟩,⟨Z1397,(R (R Z5005 u76 76) u93 93),Z1397,Z1397⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R Z5722 u93 93),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,⟨Z3234,(R Z7030 u70 70),Z3234,Z3234⟩⟩,⟨⟨Z1000,(R Z4535 u93 93),Z7826,Z1000⟩,⟨Z1587,(R Z5248 u79 79),Z1587,Z1587⟩,⟨(R u49 Z2523 49),Z5867,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3460,Z7413,Z3460,Z3460⟩⟩,⟨⟨Z1108,Z4784,Z1108,Z1108⟩,⟨(R u43 Z1802 43),(R Z5364 u93 93),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u56 Z2737 56),Z6821,(R u56 Z2737 56),(R u56 Z2737 56)⟩,⟨Z3635,(R Z7503 u94 94),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3707,(R Z7537 u94 94),(R u1 Z42 1)⟩,⟨Z1150,Z4810,Z1150,Z1150⟩,⟨Z1864,Z5396,Z1864,Z1864⟩,⟨Z2807,(R Z6854 u94 94),Z2807,Z2807⟩⟩,⟨⟨(R (R Z348 u69 69) u79 79),(R Z3984 u79 79),Z7638,(R (R Z348 u69 69) u79 79)⟩,⟨Z1238,(R (R Z4934 u76 76) u79 79),Z1238,Z1238⟩,⟨(R u56 Z2059 56),Z5550,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u107 Z3041 107),(R Z6971 u70 70),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4256,Z7762,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1433,(R Z5031 u76 76),Z1433,Z1433⟩,⟨(R u45 Z2307 45),Z5763,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u56 Z3281 56),(R Z7098 u94 94),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨Z1025,Z4604,Z1025,Z1025⟩,⟨Z1627,(R Z5278 u79 79),Z1627,Z1627⟩,⟨Z2575,Z6736,Z2575,Z2575⟩,⟨Z3512,(R Z7444 u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R Z7569 u94 94),(R u65 Z130 65)⟩,⟨Z1167,Z4846,Z1167,Z1167⟩,⟨Z1886,Z5426,Z1886,Z1886⟩,⟨(R u56 Z2843 56),Z6877,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z365,Z4040,(R Z7658 u94 94),Z365⟩,⟨(R (R Z1306 u73 73) u93 93),(R (R Z4955 u76 76) u93 93),(R (R Z1306 u73 73) u93 93),(R (R Z1306 u73 73) u93 93)⟩,⟨Z2088,(R Z5658 u93 93),Z2088,Z2088⟩,⟨Z3080,(R Z6995 u70 70),Z3080,Z3080⟩⟩,⟨⟨Z958,Z4330,(R Z7783 u94 94),Z958⟩,⟨Z1467,(R (R Z5197 u79 79) u93 93),Z1467,Z1467⟩,⟨(R (R Z2482 u110 110) u111 111),Z5793,(R (R Z2482 u110 110) u111 111),(R (R Z2482 u110 110) u111 111)⟩,⟨Z3320,(R Z7139 u94 94),Z3320,Z3320⟩⟩,⟨⟨Z1041,Z4728,Z1041,Z1041⟩,⟨Z1656,(R (R Z5302 u79 79) u106 106),Z1656,Z1656⟩,⟨Z2628,Z6788,Z2628,Z2628⟩,⟨Z3555,Z7462,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z186,Z3826,Z7591,Z186⟩,⟨Z1187,Z4868,Z1187,Z1187⟩,⟨Z1964,Z5470,Z1964,Z1964⟩,⟨(R u56 Z2860 56),(R (R Z6937 u70 70) u94 94),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R Z4088 u76 76),Z7684,(R (R Z403 u70 70) u80 80)⟩,⟨Z1371,(R Z4976 u76 76),Z1371,Z1371⟩,⟨(R u43 Z2214 43),Z5701,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3104,(R Z7012 u70 70),Z3104,Z3104⟩⟩,⟨⟨Z988,(R Z4470 u93 93),Z7803,Z988⟩,⟨Z1575,(R (R Z5216 u79 79) u106 106),Z1575,Z1575⟩,⟨(R u113 Z2510 113),(R Z5825 u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3378,Z7399,Z3378,Z3378⟩⟩,⟨⟨Z1096,(R Z4769 u79 79),Z1096,Z1096⟩,⟨Z1748,Z5331,Z1748,Z1748⟩,⟨(R Z2677 u120 120),Z6808,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3603,Z7485,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R Z273 u14 14),Z3863,Z7608,(R Z273 u14 14)⟩,⟨(R u56 Z1208 56),(R Z4891 u106 106),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2032,(R Z5498 u106 106),Z2032,Z2032⟩,⟨(R (R Z2968 u26 26) u62 62),(R Z6954 u70 70),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4200 u79 79),(R Z7738 u94 94),(R u16 Z783 16)⟩,⟨Z1407,(R (R Z5011 u76 76) u93 93),Z1407,Z1407⟩,⟨(R u43 Z2245 43),(R Z5729 u93 93),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3242,(R Z7036 u70 70),Z3242,Z3242⟩⟩,⟨⟨Z1004,Z4553,Z7836,Z1004⟩,⟨Z1591,(R (R Z5258 u79 79) u93 93),Z1591,Z1591⟩,⟨(R u49 Z2527 49),Z6685,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3465,Z7417,Z3465,Z3465⟩⟩,⟨⟨Z1112,Z4789,Z1112,Z1112⟩,⟨(R u107 Z1819 107),Z5373,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u126 Z2768 126),Z6828,(R u126 Z2768 126),(R u126 Z2768 126)⟩,⟨Z3649,Z7507,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3658,Z7523,(R u1 Z8 1)⟩,⟨Z1122,Z4796,Z1122,Z1122⟩,⟨Z1837,Z5379,Z1837,Z1837⟩,⟨Z2779,(R Z6839 u94 94),Z2779,Z2779⟩⟩,⟨⟨Z320,Z3880,Z7613,Z320⟩,⟨(R u56 Z1217 56),(R (R Z4921 u76 76) u79 79),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R (R Z2048 u101 101) u111 111),Z5522,(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,⟨(R u90 Z2987 90),(R Z6960 u70 70),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u16 Z794 16),(R Z4216 u79 79),Z7744,(R u16 Z794 16)⟩,⟨Z1412,(R Z5016 u76 76),Z1412,Z1412⟩,⟨(R u43 Z2250 43),(R Z5744 u93 93),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R Z3260 u111 111) u125 125),Z7074,(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨Z1009,Z4560,Z1009,Z1009⟩,⟨Z1603,(R (R Z5263 u79 79) u93 93),Z1603,Z1603⟩,⟨(R u49 Z2532 49),(R Z6719 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3489,Z7423,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3715,Z7543,(R u1 Z100 1)⟩,⟨Z1155,Z4817,Z1155,Z1155⟩,⟨Z1874,(R Z5405 u106 106),Z1874,Z1874⟩,⟨Z2831,Z6860,Z2831,Z2831⟩⟩,⟨⟨Z354,Z4012,Z7647,Z354⟩,⟨(R Z1250 u120 120),(R (R Z4941 u76 76) u93 93),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u56 Z2065 56),Z5563,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z3052,(R Z6976 u70 70),Z3052,Z3052⟩⟩,⟨⟨(R Z905 u26 26),(R Z4272 u93 93),(R Z7772 u94 94),(R Z905 u26 26)⟩,⟨(R u90 Z1440 90),(R Z5039 u76 76),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u45 Z2334 45),Z5771,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u126 Z3291 126),(R Z7109 u94 94),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z1030,Z4640,Z1030,Z1030⟩,⟨Z1632,(R Z5285 u79 79),Z1632,Z1632⟩,⟨(R u49 Z2588 49),Z6745,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3524,Z7450,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z160,Z3765,Z7575,Z160⟩,⟨Z1176,(R (R Z4853 u93 93) u106 106),Z1176,Z1176⟩,⟨(R u45 Z1898 45),Z5446,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u56 Z2848 56),(R (R Z6892 u70 70) u94 94),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨(R u16 Z370 16),(R Z4062 u76 76),Z7663,(R u16 Z370 16)⟩,⟨(R u90 Z1342 90),(R (R Z4960 u76 76) u106 106),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2099 u120 120),(R Z5666 u106 106),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z3091,(R (R Z7001 u70 70) u94 94),Z3091,Z3091⟩⟩,⟨⟨Z968,Z4358,(R Z7789 u94 94),Z968⟩,⟨(R Z1489 u13 13),(R (R Z5202 u79 79) u106 106),(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u49 Z2490 49),(R Z5802 u106 106),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3337,(R Z7144 u94 94),Z3337,Z3337⟩⟩,⟨⟨Z1064,(R Z4739 u76 76),Z1064,Z1064⟩,⟨(R Z1673 u94 94),(R Z5316 u93 93),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u56 Z2647 56),Z6794,(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3578,Z7467,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z3831,Z7596,(R (R Z193 u66 66) u76 76)⟩,⟨Z1192,Z4875,Z1192,Z1192⟩,⟨(R (R Z1992 u70 70) u101 101),Z5480,(R (R Z1992 u70 70) u101 101),(R (R Z1992 u70 70) u101 101)⟩,⟨(R u56 Z2865 56),(R Z6942 u70 70),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4101 u76 76),(R Z7701 u94 94),(R u43 Z531 43)⟩,⟨Z1389,(R (R Z4996 u76 76) u106 106),Z1389,Z1389⟩,⟨(R u43 Z2225 43),(R (R Z5711 u93 93) u106 106),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 (R (R Z3206 u94 94) u125 125) 126),(R Z7021 u70 70),(R u126 (R (R Z3206 u94 94) u125 125) 126),(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩⟩,⟨⟨Z993,Z4496,Z7809,Z993⟩,⟨Z1580,(R (R Z5224 u79 79) u93 93),Z1580,Z1580⟩,⟨(R u113 Z2515 113),(R Z5840 u106 106),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3388,Z7405,Z3388,Z3388⟩⟩,⟨⟨Z1101,(R Z4775 u79 79),Z1101,Z1101⟩,⟨(R (R Z1779 u66 66) u106 106),(R Z5352 u93 93),(R (R Z1779 u66 66) u106 106),(R (R Z1779 u66 66) u106 106)⟩,⟨(R u49 Z2688 49),Z6813,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3614,Z7494,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3677,Z7530,(R u65 Z26 65)⟩,⟨(R (R Z1142 u70 70) u94 94),(R Z4802 u93 93),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1849,(R Z5384 u106 106),Z1849,Z1849⟩,⟨(R u56 Z2790 56),Z6847,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z324,Z3884,Z7623,Z324⟩,⟨Z1222,(R (R (R Z4926 u76 76) u79 79) u93 93),Z1222,Z1222⟩,⟨(R u56 Z2052 56),(R Z5537 u93 93),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u43 Z3009 43),(R Z6964 u70 70),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u16 (R Z803 u14 14) 16),(R Z4228 u79 79),Z7749,(R u16 (R Z803 u14 14) 16)⟩,⟨Z1420,(R Z5022 u76 76),Z1420,Z1420⟩,⟨(R u107 Z2274 107),Z5754,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3264,Z7079,Z3264,Z3264⟩⟩,⟨⟨Z1018,Z4570,Z1018,Z1018⟩,⟨(R (R Z1619 u79 79) u93 93),(R Z5269 u79 79),(R (R Z1619 u79 79) u93 93),(R (R Z1619 u79 79) u93 93)⟩,⟨(R u113 Z2552 113),(R Z6724 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3496,Z7429,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,Z7554,(R u65 Z116 65)⟩,⟨Z1160,Z4823,Z1160,Z1160⟩,⟨Z1878,Z5416,Z1878,Z1878⟩,⟨(R Z2835 u120 120),Z6869,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u16 Z358 16),Z4024,Z7651,(R u16 Z358 16)⟩,⟨Z1254,(R Z4945 u76 76),Z1254,Z1254⟩,⟨Z2076,(R Z5572 u106 106),Z2076,Z2076⟩,⟨Z3070,(R Z6980 u70 70),Z3070,Z3070⟩⟩,⟨⟨(R u90 Z920 90),Z4296,(R Z7776 u94 94),(R u90 Z920 90)⟩,⟨Z1446,(R (R Z5046 u76 76) u106 106),Z1446,Z1446⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5778 u106 106),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3300,Z7118,Z3300,Z3300⟩⟩,⟨⟨Z1034,(R Z4692 u106 106),Z1034,Z1034⟩,⟨(R u16 Z1637 16),(R Z5291 u79 79),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2605 113),Z6781,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3540,(R Z7454 u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z164,Z3774,Z7580,Z164⟩,⟨Z1180,Z4859,Z1180,Z1180⟩,⟨Z1950,(R Z5459 u93 93),Z1950,Z1950⟩,⟨(R u56 Z2852 56),(R Z6897 u70 70),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z385,(R Z4074 u76 76),Z7673,Z385⟩,⟨(R u90 (R u74 Z1349 74) 90),(R (R Z4968 u76 76) u93 93),(R u90 (R u74 Z1349 74) 90),(R u90 (R u74 Z1349 74) 90)⟩,⟨Z2176,Z5682,Z2176,Z2176⟩,⟨Z3097,(R (R Z7005 u70 70) u94 94),Z3097,Z3097⟩⟩,⟨⟨Z979,Z4388,(R Z7793 u94 94),Z979⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5208 u79 79),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u49 Z2496 49),Z5810,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3353,Z7153,Z3353,Z3353⟩⟩,⟨⟨Z1072,(R Z4743 u76 76),Z1072,Z1072⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5321 u106 106),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2663,Z6798,Z2663,Z2663⟩,⟨Z3585,Z7476,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z250,Z3849,(R Z7600 u94 94),Z250⟩,⟨Z1196,Z4880,Z1196,Z1196⟩,⟨Z1996,Z5485,Z1996,Z1996⟩,⟨(R u113 Z2921 113),(R Z6946 u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z573,(R Z4110 u76 76),Z7711,Z573⟩,⟨Z1393,(R (R Z5002 u76 76) u93 93),Z1393,Z1393⟩,⟨(R u107 Z2238 107),(R Z5717 u93 93),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3211,(R Z7026 u70 70),Z3211,Z3211⟩⟩,⟨⟨Z997,(R Z4516 u93 93),Z7816,Z997⟩,⟨Z1584,(R Z5232 u79 79),Z1584,Z1584⟩,⟨(R u113 Z2520 113),(R Z5854 u106 106),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3436,Z7410,Z3436,Z3436⟩⟩,⟨⟨Z1105,(R Z4779 u79 79),Z1105,Z1105⟩,⟨Z1784,Z5360,Z1784,Z1784⟩,⟨(R u113 Z2714 113),Z6817,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3620,Z7499,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3684,(R Z7534 u94 94),(R u1 Z38 1)⟩,⟨(R (R Z1147 u70 70) u94 94),Z4806,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1858,Z5390,Z1858,Z1858⟩,⟨(R u56 Z2795 56),(R Z6851 u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z336,(R Z3974 u76 76),Z7632,Z336⟩,⟨Z1232,(R (R Z4930 u76 76) u79 79),Z1232,Z1232⟩,⟨Z2056,Z5544,Z2056,Z2056⟩,⟨(R u107 Z3033 107),(R Z6968 u70 70),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4242 u79 79),Z7755,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1430,(R Z5028 u76 76),Z1430,Z1430⟩,⟨(R u45 Z2299 45),Z5760,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u56 Z3272 56),Z7091,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨Z1022,Z4588,Z1022,Z1022⟩,⟨(R (R Z1624 u79 79) u93 93),(R Z5274 u79 79),(R (R Z1624 u79 79) u93 93),(R (R Z1624 u79 79) u93 93)⟩,⟨(R u113 Z2556 113),(R Z6729 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3503,(R Z7435 u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,Z7560,(R u65 Z126 65)⟩,⟨Z1164,Z4841,Z1164,Z1164⟩,⟨Z1882,Z5423,Z1882,Z1882⟩,⟨Z2839,Z6873,Z2839,Z2839⟩⟩,⟨⟨(R u16 Z362 16),Z4030,(R Z7655 u94 94),(R u16 Z362 16)⟩,⟨(R Z1278 u26 26),(R Z4951 u76 76),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2082,Z5580,Z2082,Z2082⟩,⟨Z3076,(R (R Z6992 u70 70) u94 94),Z3076,Z3076⟩⟩,⟨⟨Z936,(R Z4326 u93 93),(R Z7780 u94 94),Z936⟩,⟨(R u90 Z1454 90),(R Z5193 u79 79),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u16 Z2455 16),Z5789,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3309,Z7136,Z3309,Z3309⟩⟩,⟨⟨Z1038,Z4706,Z1038,Z1038⟩,⟨(R u16 Z1642 16),(R Z5297 u79 79),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2616 113),Z6785,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3547,(R Z7458 u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z173,Z3814,(R Z7588 u94 94),Z173⟩,⟨Z1184,Z4863,Z1184,Z1184⟩,⟨Z1959,Z5466,Z1959,Z1959⟩,⟨(R u56 Z2857 56),(R Z6934 u70 70),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R Z4083 u76 76),Z7680,(R (R Z400 u70 70) u80 80)⟩,⟨Z1361,(R Z4972 u76 76),Z1361,Z1361⟩,⟨(R u43 Z2211 43),(R Z5693 u106 106),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3101,(R Z7009 u70 70),Z3101,Z3101⟩⟩,⟨⟨Z984,Z4404,Z7798,Z984⟩,⟨Z1572,(R Z5213 u79 79),Z1572,Z1572⟩,⟨(R u113 Z2507 113),Z5820,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3372,Z7164,Z3372,Z3372⟩⟩,⟨⟨(R (R Z1093 u69 69) u93 93),(R Z4748 u76 76),(R (R Z1093 u69 69) u93 93),(R (R Z1093 u69 69) u93 93)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5328,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2674,Z6803,Z2674,Z2674⟩,⟨Z3599,Z7481,Z3599,Z3599⟩⟩⟩,⟨⟨⟨Z270,Z3860,(R Z7604 u94 94),Z270⟩,⟨Z1201,Z4886,Z1201,Z1201⟩,⟨Z2020,Z5493,Z2020,Z2020⟩,⟨Z2946,(R Z6951 u70 70),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z732 16),(R Z4192 u79 79),(R Z7735 u94 94),(R u16 Z732 16)⟩,⟨Z1398,(R (R (R Z5006 u76 76) u93 93) u106 106),Z1398,Z1398⟩,⟨Z2242,(R Z5724 u93 93),Z2242,Z2242⟩,⟨Z3235,(R Z7031 u70 70),Z3235,Z3235⟩⟩,⟨⟨Z1001,(R Z4536 u93 93),Z7829,Z1001⟩,⟨Z1588,(R Z5253 u79 79),Z1588,Z1588⟩,⟨(R u49 Z2524 49),Z6297,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3462,(R Z7414 u94 94),Z3462,Z3462⟩⟩,⟨⟨Z1109,Z4785,Z1109,Z1109⟩,⟨Z1807,(R Z5368 u93 93),Z1807,Z1807⟩,⟨(R u56 Z2747 56),Z6823,(R u56 Z2747 56),(R u56 Z2747 56)⟩,⟨Z3637,Z7504,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3708,(R Z7538 u94 94),(R u1 Z45 1)⟩,⟨Z1151,Z4812,Z1151,Z1151⟩,⟨Z1866,Z5398,Z1866,Z1866⟩,⟨Z2813,(R Z6855 u94 94),Z2813,Z2813⟩⟩,⟨⟨(R Z349 u69 69),Z3988,(R Z7643 u94 94),(R Z349 u69 69)⟩,⟨Z1239,(R (R Z4936 u76 76) u79 79),Z1239,Z1239⟩,⟨Z2060,Z5556,Z2060,Z2060⟩,⟨(R u107 Z3042 107),(R Z6972 u70 70),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4258,Z7765,(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1434 u26 26),(R Z5033 u76 76),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u45 Z2309 45),Z5765,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u56 Z3282 56),Z7101,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨Z1026,Z4620,Z1026,Z1026⟩,⟨(R u16 Z1628 16),(R (R Z5279 u79 79) u106 106),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2576 49),(R Z6739 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3517,Z7445,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z139,Z3760,Z7570,Z139⟩,⟨Z1168,Z4848,Z1168,Z1168⟩,⟨Z1887,Z5428,Z1887,Z1887⟩,⟨(R u56 Z2844 56),Z6882,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z366,Z4048,(R Z7659 u94 94),Z366⟩,⟨(R u90 Z1335 90),(R Z4956 u76 76),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2090,(R Z5660 u93 93),Z2090,Z2090⟩,⟨Z3083,(R Z6996 u70 70),Z3083,Z3083⟩⟩,⟨⟨Z959,Z4332,(R Z7784 u94 94),Z959⟩,⟨Z1468,(R Z5198 u79 79),Z1468,Z1468⟩,⟨(R (R (R Z2483 u80 80) u110 110) u111 111),Z5795,(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R (R Z2483 u80 80) u110 110) u111 111)⟩,⟨Z3322,(R Z7140 u94 94),Z3322,Z3322⟩⟩,⟨⟨Z1042,(R (R Z4734 u76 76) u79 79),Z1042,Z1042⟩,⟨Z1658,(R Z5304 u79 79),Z1658,Z1658⟩,⟨(R u56 Z2633 56),Z6789,(R u56 Z2633 56),(R u56 Z2633 56)⟩,⟨Z3557,Z7463,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z3827,Z7592,(R (R Z188 u66 66) u76 76)⟩,⟨Z1188,Z4869,Z1188,Z1188⟩,⟨Z1967,Z5472,Z1967,Z1967⟩,⟨(R u56 Z2861 56),(R Z6938 u70 70),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4090 u76 76),(R Z7688 u94 94),(R Z404 u80 80)⟩,⟨Z1383,(R Z4978 u76 76),Z1383,Z1383⟩,⟨(R u43 Z2216 43),Z5706,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u45 Z3119 45),(R Z7013 u70 70),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z989,(R Z4472 u93 93),Z7804,Z989⟩,⟨Z1576,(R Z5217 u79 79),Z1576,Z1576⟩,⟨(R u113 Z2511 113),(R Z5827 u106 106),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3380,Z7400,Z3380,Z3380⟩⟩,⟨⟨Z1097,(R Z4770 u79 79),Z1097,Z1097⟩,⟨Z1749,Z5333,Z1749,Z1749⟩,⟨(R Z2679 u120 120),(R Z6809 u94 94),(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3604,Z7489,Z3604,Z3604⟩⟩⟩,⟨⟨⟨Z300,Z3864,Z7609,Z300⟩,⟨(R u56 Z1210 56),(R Z4893 u106 106),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R Z2043 u101 101) u111 111),Z5500,(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,⟨(R u126 Z2973 126),(R Z6955 u70 70),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4206 u79 79),(R Z7739 u94 94),(R u16 Z784 16)⟩,⟨Z1408,(R Z5012 u76 76),Z1408,Z1408⟩,⟨(R u43 Z2246 43),(R Z5731 u93 93),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3244,Z7068,Z3244,Z3244⟩⟩,⟨⟨Z1005,Z4554,Z7839,Z1005⟩,⟨Z1592,(R (R Z5259 u79 79) u93 93),Z1592,Z1592⟩,⟨(R u49 Z2528 49),(R Z6713 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3470,Z7418,Z3470,Z3470⟩⟩,⟨⟨Z1113,Z4790,Z1113,Z1113⟩,⟨(R u107 Z1827 107),Z5374,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u126 Z2769 126),(R Z6830 u94 94),(R u126 Z2769 126),(R u126 Z2769 126)⟩,⟨Z3652,Z7509,Z3652,Z3652⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41793 ok41793)
