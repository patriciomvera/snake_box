import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s34509 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 92368305192988) (lf 8560027923010472411158) (lf 90117)) (node (lf 92370051022980) (lf 6845693980) (lf 92370051022980) (lf 92370051022980)) (node (lf 16040714439) (lf 8412724203990356328502) (lf 16040714439) (lf 16040714439)) (node (lf 1007735) (lf 5682263782215928414216) (lf 1007735) (lf 1007735))) (node (node (lf 92919001391241) (lf 15301927012) (lf 7969885237237047148570) (lf 92919001391241)) (node (lf 4228243495) (lf 9150404808059149271080) (lf 4228243495) (lf 4228243495)) (node (lf 123709622493337) (lf 954875276826345544) (lf 123709622493337) (lf 123709622493337)) (node (lf 3514795) (lf 8560054936911655288840) (lf 3514795) (lf 3514795))) (node (node (lf 1812127763) (lf 954846689523761176) (lf 8781695104366632828964) (lf 1812127763)) (node (lf 96114251522628260181950494) (lf 954863182198259756) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6913024067) (lf 1008918473562914892) (lf 6913024067) (lf 6913024067)) (node (lf 3227961) (lf 7969687071156861091852) (lf 3227961) (lf 3227961))) (node (node (lf 972861642219094152) (lf 8855419023669752184856) (lf 7674755370644922777670) (lf 972861642219094152)) (node (lf 57729259970569) (lf 1117018059967332396) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117024664621449384) (lf 139654083887216) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3457383) (lf 747678904554356756) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1204359) (lf 92368037265448) (lf 7453367393773962166294) (lf 1204359)) (node (lf 783718705347707014) (lf 1144030862041055260) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 132506252353741) (lf 112155286896698) (lf 132506252353741) (lf 132506252353741)) (node (lf 135255098540210) (lf 6051207670890045292552) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 42334217805837) (lf 1144034161448697946) (lf 999890383049900064) (lf 42334217805837)) (node (lf 131953073651856) (lf 1116985074618269736) (lf 131953073651856) (lf 131953073651856)) (node (lf 122610245066955) (lf 1117009263874179144) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293455) (lf 7453376393276635529224) (lf 3293455) (lf 3293455))) (node (node (lf 5704491029) (lf 819738701910687768) (lf 7674737338654227218470) (lf 5704491029)) (node (lf 1613893) (lf 128649974464556) (lf 1613893) (lf 1613893)) (node (lf 128108474425509) (lf 119860995244116) (lf 128108474425509) (lf 128108474425509)) (node (lf 3162439) (lf 6272640659568023879692) (lf 3162439) (lf 3162439))) (node (node (lf 18143888236557) (lf 9372062965723380514840) (lf 8781695125257353756746) (lf 18143888236557)) (node (lf 129206509478091) (lf 1008906378532044854) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584194667) (lf 9150639026026098540640) (lf 7584194667) (lf 7584194667)) (node (lf 3482023) (lf 8560036929110215540756) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 12214951990) (lf 747682203089240090) (lf 2483134469)) (node (lf 128104447402149) (lf 1144039658134208540) (lf 128104447402149) (lf 128104447402149)) (node (lf 14295916739) (lf 1008922871206674490) (lf 14295916739) (lf 14295916739)) (node (lf 136905775456473) (lf 7969687068957837836296) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 81605370723245044590002182) (lf 1144046256076603504) (lf 1044949469739221024) (lf 81605370723245044590002182)) (node (lf 34638307581975) (lf 119858042454056) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202833862875) (lf 123152148201544) (lf 140202833862875) (lf 140202833862875)) (node (lf 3375389) (lf 8781650052977196253192) (lf 3375389) (lf 3375389))) (node (node (lf 100615582834835) (lf 1026904284635660312) (lf 8560172049193664806954) (lf 100615582834835)) (node (lf 954875284410613892) (lf 1026932871938015276) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129454243941) (lf 9371972926716181774420) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342673) (lf 7969885229540465754124) (lf 3342673) (lf 3342673))) (node (node (lf 6375858207) (lf 100059182366748) (lf 6375858207) (lf 6375858207)) (node (lf 12249124497688531386436) (lf 1144014369366540342) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 69826438324327) (lf 1144046255204073574) (lf 69826438324327) (lf 69826438324327)) (node (lf 3416479) (lf 7969885233938512265236) (lf 3416479) (lf 3416479)))) (node (node (node (lf 73735) (lf 9060532296) (lf 7453232287984164061210) (lf 73735)) (node (lf 90068884532267569981440010) (lf 92365822197800) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 118761551708356) (lf 1117012562409111610) (lf 118761551708356) (lf 118761551708356)) (node (lf 14093884496544902398014) (lf 7674584199774221926408) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1187857) (lf 6715371531134182948888) (lf 7305793448880598712356) (lf 1187857)) (node (lf 991257) (lf 9371954888128416448552) (lf 991257) (lf 991257)) (node (lf 53332287299617) (lf 1117024657037197384) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162411) (lf 8781316788803793485836) (lf 3162411) (lf 3162411))) (node (node (lf 5972893719) (lf 8412670144302153367576) (lf 1044946171204288574) (lf 5972893719)) (node (lf 113263053914246) (lf 15033172012) (lf 113263053914246) (lf 113263053914246)) (node (lf 66528037642313) (lf 125359358771296) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342687) (lf 8559964871516177481748) (lf 3342687) (lf 3342687))) (node (node (lf 11476967587) (lf 1080963973643681820) (lf 11476967587) (lf 11476967587)) (node (lf 6376005711) (lf 9150539923744552026166) (lf 6376005711) (lf 6376005711)) (node (lf 9372026984762365821102) (lf 1044925281758674980) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 819738704125280280) (lf 6125012669280108625942) (lf 819738704125280280) (lf 819738704125280280))))) (node (node (node (node (lf 155659) (lf 116557561364508) (lf 8191102048734865047574) (lf 155659)) (node (lf 125355399856260) (lf 954875276826345500) (lf 125355399856260) (lf 125355399856260)) (node (lf 53331750412365) (lf 9150593966940080570422) (lf 53331750412365) (lf 53331750412365)) (node (lf 1007699) (lf 6272559592575707807752) (lf 1007699) (lf 1007699))) (node (node (lf 756688309476966532) (lf 1138790) (lf 7969903251635556663322) (lf 756688309476966532)) (node (lf 1433767) (lf 1026913080728567848) (lf 1433767) (lf 1433767)) (node (lf 123159866671256) (lf 112157031759944) (lf 123159866671256) (lf 123159866671256)) (node (lf 3260681) (lf 909801896486092808) (lf 3260681) (lf 3260681))) (node (node (lf 12013707411) (lf 83569729175576) (lf 891803990382592038) (lf 12013707411)) (node (lf 5033746499) (lf 1026920777309929516) (lf 5033746499) (lf 5033746499)) (node (lf 15772442819) (lf 9371954907919625748556) (lf 15772442819) (lf 15772442819)) (node (lf 3391803) (lf 765688905285763084) (lf 3391803) (lf 3391803))) (node (node (lf 50031738724379) (lf 9150593950447406153752) (lf 7969930297422576746566) (lf 50031738724379)) (node (lf 57730333745161) (lf 136347495743532) (lf 57730333745161) (lf 57730333745161)) (node (lf 109412288176133265261609034) (lf 8855464095949909688410) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3391851) (lf 891794094777696276) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1335435) (lf 1116985075893731368) (lf 7674737329858134196246) (lf 1335435)) (node (lf 1384489) (lf 835612) (lf 1384489) (lf 1384489)) (node (lf 1080987069898670284) (lf 125351037042746) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8121147447) (lf 7305586267904576503816) (lf 8121147447) (lf 8121147447))) (node (node (lf 81000834017453136398098442) (lf 1144037459983581280) (lf 122052099424288) (lf 81000834017453136398098442)) (node (lf 3959873587) (lf 8265060171711282511912) (lf 3959873587) (lf 3959873587)) (node (lf 122060489244826) (lf 15301640264) (lf 122060489244826) (lf 122060489244826)) (node (lf 3227925) (lf 8560181037701221892104) (lf 3227925) (lf 3227925))) (node (node (lf 83572884127876) (lf 9371765728147973521432) (lf 8560199068592405823526) (lf 83572884127876)) (node (lf 55531042054213) (lf 119852807815212) (lf 55531042054213) (lf 55531042054213)) (node (lf 127558718603428) (lf 128657088397396) (lf 127558718603428) (lf 127558718603428)) (node (lf 3342663) (lf 8560036924712169029644) (lf 3342663) (lf 3342663))) (node (node (lf 1279038238836817932) (lf 92363808899100) (lf 8781650092559614853200) (lf 1279038238836817932)) (node (lf 129207314800843) (lf 1116992771199549494) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194661) (lf 1080989262411513956) (lf 7584194661) (lf 7584194661)) (node (lf 3506547) (lf 8781415872393642328084) (lf 3506547) (lf 3506547)))) (node (node (node (lf 4630814725) (lf 1138746) (lf 891797393312579610) (lf 4630814725)) (node (lf 15637749925) (lf 1144042956669141020) (lf 15637749925) (lf 15637749925)) (node (lf 981901281160872082) (lf 1117009263874179130) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 136905708339416) (lf 747672307484590088) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1433745) (lf 819738698689249304) (lf 7231871364596804927524) (lf 1433745)) (node (lf 100617260679318) (lf 128654135607336) (lf 100617260679318) (lf 100617260679318)) (node (lf 140202699612367) (lf 125351171489864) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178785) (lf 666609712812425228) (lf 3178785) (lf 3178785))) (node (node (lf 819738705199775878) (lf 1116976278525247512) (lf 8781559999676346351658) (lf 819738705199775878)) (node (lf 1026937276964839556) (lf 1117004865827602476) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 66528037642343) (lf 8855491114249139077204) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473749) (lf 8560226075896518934540) (lf 3473749) (lf 3473749))) (node (node (lf 122056462254230) (lf 123151745122332) (lf 122056462254230) (lf 122056462254230)) (node (lf 114912724082885) (lf 8265060179407863906358) (lf 114912724082885) (lf 114912724082885)) (node (lf 110621361578709332299202606) (lf 9372063010803357253738) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3539325) (lf 7969903248337021779988) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1122439) (lf 139647305891912) (lf 7453250302382673575962) (lf 1122439)) (node (lf 128654337392778) (lf 1144006672784916520) (lf 128654337392778) (lf 128654337392778)) (node (lf 1777753) (lf 1144037459110920250) (lf 1777753) (lf 1777753)) (node (lf 17114775774) (lf 7231871349203642138632) (lf 17114775774) (lf 17114775774))) (node (node (lf 2214731785) (lf 7822176175558769311768) (lf 8560172045895129923620) (lf 2214731785)) (node (lf 34638576050203) (lf 9150611973642008690728) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025179345) (lf 954875278034370636) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309867) (lf 675616914080448524) (lf 3309867) (lf 3309867))) (node (node (lf 1677893641) (lf 9150539907251877609496) (lf 1071984262045827134) (lf 1677893641)) (node (lf 40136939708425) (lf 16107044908) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807456308923179341512744) (lf 139653010145376) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473761) (lf 6125012668180596998164) (lf 3473761) (lf 3473761))) (node (node (lf 12013854883) (lf 116553870163996) (lf 12013854883) (lf 12013854883)) (node (lf 7449731147) (lf 125356540198966) (lf 7449731147) (lf 7449731147)) (node (lf 62129856946257) (lf 1044949471014486096) (lf 62129856946257) (lf 62129856946257)) (node (lf 83572212432920) (lf 7453178242589612261398) (lf 83572212432920) (lf 83572212432920))))) (node (node (node (node (lf 548883) (lf 128652189450268) (lf 7674611229068567592982) (lf 548883)) (node (lf 88858040197222780681601030) (lf 1117004865827602460) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 62128917192777) (lf 8855464076158700388406) (lf 62128917192777) (lf 62128917192777)) (node (lf 679987) (lf 7453151213295266594824) (lf 679987) (lf 679987))) (node (node (lf 352267) (lf 16644104312) (lf 8191327230915257237530) (lf 352267)) (node (lf 16040452263) (lf 918826688061177896) (lf 16040452263) (lf 16040452263)) (node (lf 1117015867454554264) (lf 1144026463994478664) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3195149) (lf 1044909887320473608) (lf 3195149) (lf 3195149))) (node (node (lf 14161207443) (lf 819738698957897752) (lf 999890383050096678) (lf 14161207443)) (node (lf 14161584323) (lf 1144014369366392876) (lf 14161584323) (lf 14161584323)) (node (lf 59930430971941) (lf 9371972922318135263308) (lf 59930430971941) (lf 59930430971941)) (node (lf 3211583) (lf 909804095509102604) (lf 3211583) (lf 3211583))) (node (node (lf 85232590957989897410068490) (lf 9150611964845915668504) (lf 8191327255104513048646) (lf 85232590957989897410068490)) (node (lf 58829174317131) (lf 1117024657037197356) (lf 58829174317131) (lf 58829174317131)) (node (lf 131407411962059) (lf 8855491117547673960538) (lf 131407411962059) (lf 131407411962059)) (node (lf 3539307) (lf 999880487445200916) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1597603) (lf 1105964) (lf 8191264178321450680342) (lf 1597603)) (node (lf 2751782921) (lf 1053962166686400540) (lf 2751782921) (lf 2751782921)) (node (lf 1080987069898670224) (lf 136347495497786) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 17114800375) (lf 8191029983444245594120) (lf 17114800375) (lf 17114800375))) (node (node (lf 112159649513604) (lf 1117018061242564708) (lf 909835981346619424) (lf 112159649513604)) (node (lf 417813) (lf 8855355982071061905448) (lf 417813) (lf 417813)) (node (lf 1826911) (lf 16643981384) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 7969930263337716285448) (lf 3277079) (lf 3277079))) (node (node (lf 116558232961156) (lf 981868287690752024) (lf 8560226090190170095654) (lf 116558232961156)) (node (lf 117111747289283) (lf 128649974579244) (lf 117111747289283) (lf 117111747289283)) (node (lf 65428391796839) (lf 981901273845153876) (lf 65428391796839) (lf 65428391796839)) (node (lf 3195211) (lf 909804095509348364) (lf 3195211) (lf 3195211))) (node (node (lf 2214846487) (lf 981877083783626780) (lf 2214846487) (lf 2214846487)) (node (lf 8634058124478226456714) (lf 12214403126) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7315693613) (lf 9150639028225121796196) (lf 7315693613) (lf 7315693613)) (node (lf 3424633) (lf 999880487445446676) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221568645) (lf 136348770959418) (lf 999883785980084250) (lf 13221568645)) (node (lf 1400875) (lf 92362869407784) (lf 1400875) (lf 1400875)) (node (lf 1531272257522516036) (lf 15301640250) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1007707) (lf 936823494652723208) (lf 1007707) (lf 1007707))) (node (node (lf 1695883) (lf 981868287690506264) (lf 8560036937906308562980) (lf 1695883)) (node (lf 135252212498582) (lf 8412697174696010661928) (lf 135252212498582) (lf 135252212498582)) (node (lf 1144037465621479582) (lf 1144039658134208584) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3293473) (lf 666609714825691148) (lf 3293473) (lf 3293473))) (node (node (lf 18143619768341) (lf 8265060162915189489688) (lf 936856480001851454) (lf 18143619768341)) (node (lf 12027628456416746422278) (lf 1008922871206674476) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500754985) (lf 9372026969911710318676) (lf 66527500754985) (lf 66527500754985)) (node (lf 3277145) (lf 5682272796012252938260) (lf 3277145) (lf 3277145))) (node (node (lf 10625756950164884652048) (lf 136347495268380) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 114362968260804) (lf 9371864823832450269238) (lf 114362968260804) (lf 114362968260804)) (node (lf 132507192090799) (lf 738667312957390860) (lf 132507192090799) (lf 132507192090799)) (node (lf 3441023) (lf 8191291198819703324692) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1122313) (lf 14228185172) (lf 909811792090742810) (lf 1122313)) (node (lf 1351139264859291684) (lf 7822239234749645635624) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 48933972287513) (lf 131948912361530) (lf 48933972287513) (lf 48933972287513)) (node (lf 3187075) (lf 7969741112153366380552) (lf 3187075) (lf 3187075))) (node (node (lf 1187981) (lf 8633832914803465977880) (lf 8560181053094384680996) (lf 1187981)) (node (lf 11585104749883086422042) (lf 1144006672785391656) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709958062288) (lf 9371900864724097204300) (lf 123709958062288) (lf 123709958062288)) (node (lf 3522861) (lf 6051225687487578062860) (lf 3522861) (lf 3522861))) (node (node (lf 5972959257) (lf 125354526933016) (lf 8560181070686570725444) (lf 5972959257)) (node (lf 57730333745223) (lf 1026943867054456876) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789388457) (lf 136354743648356) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391845) (lf 7305604288900155785236) (lf 3391845) (lf 3391845))) (node (node (lf 8338730055520019054755) (lf 136347495383068) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027448523) (lf 136351656640566) (lf 14027448523) (lf 14027448523)) (node (lf 1657386792662171728) (lf 630578716770140168) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 10201686040) (lf 909809593067241494) (lf 10201686040) (lf 10201686040))))) (node (node (node (node (lf 1138821) (lf 92368305455144) (lf 972859988790198294) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 1026937269984591900) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 101553901350691461298454544) (lf 8855491097756464660534) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023603) (lf 8559955857719852957704) (lf 2023603) (lf 2023603))) (node (node (lf 1400971) (lf 17046790270) (lf 909817289648668704) (lf 1400971)) (node (lf 1384593) (lf 1026913080728682536) (lf 1384593) (lf 1384593)) (node (lf 12765696389844703002698) (lf 1026937269984591944) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162383) (lf 7969876220142187741192) (lf 3162383) (lf 3162383))) (node (node (lf 1946329107) (lf 100065759117336) (lf 7674728331454972461094) (lf 1946329107)) (node (lf 15235342531) (lf 475180) (lf 15235342531) (lf 15235342531)) (node (lf 13134550210374361710628) (lf 9150639015030982262860) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3350935) (lf 6272631652368769122316) (lf 3350935) (lf 3350935))) (node (node (lf 119857371897994) (lf 1143997876692369432) (lf 8781695123058330501190) (lf 119857371897994)) (node (lf 99740291179273090748661770) (lf 918834384642457654) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130857656139946) (lf 8855464099248444571744) (lf 130857656139946) (lf 130857656139946)) (node (lf 3375473) (lf 8191093040436098662420) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1409359877) (lf 136348770959404) (lf 8781587010278994346006) (lf 1409359877)) (node (lf 7046766629) (lf 1117015860944044060) (lf 7046766629) (lf 7046766629)) (node (lf 5704933443) (lf 1053954470104891450) (lf 5704933443) (lf 5704933443)) (node (lf 2039929) (lf 693629113566707720) (lf 2039929) (lf 2039929))) (node (node (lf 647185) (lf 1080992562758418538) (lf 936859778536783904) (lf 647185)) (node (lf 4228309031) (lf 8412670153098246389800) (lf 4228309031) (lf 4228309031)) (node (lf 105785658228184424664121374) (lf 1053962166686400584) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195163) (lf 8191327221019652587528) (lf 3195163) (lf 3195163))) (node (node (lf 10256524826167014998022) (lf 918817891968155672) (lf 8781695105466144456742) (lf 10256524826167014998022)) (node (lf 117111747289221) (lf 954875276826345516) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808136231) (lf 9150593983432754987092) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490125) (lf 7969876222341210996748) (lf 3490125) (lf 3490125))) (node (node (lf 4228112411) (lf 1053934678895296540) (lf 4228112411) (lf 4228112411)) (node (lf 44535388921925) (lf 100062403821622) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574827) (lf 9372063007504822370404) (lf 69826572574827) (lf 69826572574827)) (node (lf 3187075) (lf 7674728321559367811092) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 1138760) (lf 8191093043734633545754) (lf 11074183301)) (node (lf 58827831877675) (lf 11274649640) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311307530437) (lf 17046683706) (lf 119311307530437) (lf 119311307530437)) (node (lf 2089087) (lf 6125057697579801018376) (lf 2089087) (lf 2089087))) (node (node (lf 1433759) (lf 1080947480969052184) (lf 891802890870964260) (lf 1433759)) (node (lf 991287) (lf 1008898682353614888) (lf 991287) (lf 991287)) (node (lf 1843297) (lf 139646433280072) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 7674512144379207122956) (lf 3227943) (lf 3227943))) (node (node (lf 2214797335) (lf 9150503878454858579992) (lf 1071965570347876414) (lf 2214797335)) (node (lf 113263053914246) (lf 1080980466318344236) (lf 113263053914246) (lf 113263053914246)) (node (lf 62129454227497) (lf 14630568026) (lf 62129454227497) (lf 62129454227497)) (node (lf 3473755) (lf 7305586274501646270484) (lf 3473755) (lf 3473755))) (node (node (lf 2617548835) (lf 12214255644) (lf 2617548835) (lf 2617548835)) (node (lf 114362968211596) (lf 8412670160794827784246) (lf 114362968211596) (lf 114362968211596)) (node (lf 140203773485231) (lf 972858891627593748) (lf 140203773485231) (lf 140203773485231)) (node (lf 83572212072472) (lf 8781623037976501747732) (lf 83572212072472) (lf 83572212072472)))) (node (node (node (lf 79791760605864921497911300) (lf 14630838362) (lf 7674728324857902694426) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 8412535045109425029160) (lf 1433647) (lf 1433647)) (node (lf 66526963769369) (lf 1144042956669141050) (lf 66526963769369) (lf 66526963769369)) (node (lf 3318163) (lf 7305676339897124077576) (lf 3318163) (lf 3318163))) (node (node (lf 1712273) (lf 819738698689380376) (lf 8191327236412815376420) (lf 1712273)) (node (lf 69823216705567) (lf 9372062974519473537064) (lf 69823216705567) (lf 69823216705567)) (node (lf 7181475939) (lf 131955086458956) (lf 7181475939) (lf 7181475939)) (node (lf 3473717) (lf 7231817308207136849932) (lf 3473717) (lf 3473717))) (node (node (lf 119307280507017) (lf 136349643374616) (lf 8560226106682844512324) (lf 119307280507017)) (node (lf 57729796874309) (lf 1117015860944044076) (lf 57729796874309) (lf 57729796874309)) (node (lf 1117024664621449384) (lf 17046683750) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3539301) (lf 8191048004439824875540) (lf 3539301) (lf 3539301))) (node (node (lf 6778331173) (lf 589852) (lf 6778331173) (lf 6778331173)) (node (lf 13893198023) (lf 8634058111277509328950) (lf 13893198023) (lf 13893198023)) (node (lf 16175194345) (lf 7453115184498247565320) (lf 16175194345) (lf 16175194345)) (node (lf 83571944243224) (lf 6125057705276382412822) (lf 83571944243224) (lf 83571944243224)))))) (node (node (node (node (node (lf 155653) (lf 9328492572) (lf 7453232285785140805654) (lf 155653)) (node (lf 125355601207458) (lf 128649974579228) (lf 125355601207458) (lf 125355601207458)) (node (lf 16040845519) (lf 1008906378935009334) (lf 16040845519) (lf 16040845519)) (node (lf 974947) (lf 666607513789169672) (lf 974947) (lf 974947))) (node (node (lf 6198790635083801870468) (lf 15301959780) (lf 8560181047596826542106) (lf 6198790635083801870468)) (node (lf 7449468967) (lf 92363809046568) (lf 7449468967) (lf 7449468967)) (node (lf 136903762026649) (lf 13690830920) (lf 136903762026649) (lf 136903762026649)) (node (lf 3178761) (lf 8781415865796572561416) (lf 3178761) (lf 3178761))) (node (node (lf 5570256915) (lf 10200907800) (lf 765703200279183398) (lf 5570256915)) (node (lf 1597507) (lf 12214255660) (lf 1597507) (lf 1597507)) (node (lf 15772459235) (lf 8634085144969901506636) (lf 15772459235) (lf 15772459235)) (node (lf 3277113) (lf 8559982881516640485388) (lf 3277113) (lf 3277113))) (node (node (lf 118757524684936) (lf 9150566928849641881624) (lf 8191264204709729747014) (lf 118757524684936)) (node (lf 57730333810761) (lf 1144039658134208556) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925227) (lf 139654620758136) (lf 1925227) (lf 1925227)) (node (lf 3309929) (lf 765693303332274196) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1335431) (lf 92368305700904) (lf 7674728322658879438870) (lf 1335431)) (node (lf 819747502366670982) (lf 14630469660) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 123709085556881) (lf 116553870278714) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023543) (lf 6124994647185017716744) (lf 2023543) (lf 2023543))) (node (node (lf 80999653353768227677749252) (lf 1053965467436007520) (lf 909820588183601184) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 1144006672785145896) (lf 1466419) (lf 1466419)) (node (lf 122610245066907) (lf 1144030862041055304) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326223) (lf 7674737322161552801800) (lf 3326223) (lf 3326223))) (node (node (lf 83418980732527781374738436) (lf 8633895965198249279512) (lf 7969885243834116915238) (lf 83418980732527781374738436)) (node (lf 46734412128323) (lf 112155286896684) (lf 46734412128323) (lf 46734412128323)) (node (lf 125909316706469) (lf 123159530176596) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227975) (lf 7231871351402665394188) (lf 3227975) (lf 3227975))) (node (node (lf 15944730714125) (lf 92361929850908) (lf 8191327260602071187536) (lf 15944730714125)) (node (lf 120410282221763) (lf 1026920777309962294) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315742821) (lf 9150666047623862812768) (lf 7315742821) (lf 7315742821)) (node (lf 3506545) (lf 8781397857995132813332) (lf 3506545) (lf 3506545)))) (node (node (node (lf 4630618117) (lf 981884783653765174) (lf 765696601867157530) (lf 4630618117)) (node (lf 11342766217) (lf 131948912361500) (lf 11342766217) (lf 11342766217)) (node (lf 14295916691) (lf 1026937269984591930) (lf 14295916691) (lf 14295916691)) (node (lf 136905708339416) (lf 8191047997842755108872) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1187979) (lf 1144050654123114616) (lf 1071975465952673824) (lf 1187979)) (node (lf 65425170161703) (lf 123156577386536) (lf 65425170161703) (lf 65425170161703)) (node (lf 123710025195679) (lf 1080987063388209224) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440925) (lf 8781695088973470040072) (lf 3440925) (lf 3440925))) (node (node (lf 100615985504407) (lf 83569729404952) (lf 7674737340853250474026) (lf 100615985504407)) (node (lf 1026932878448541828) (lf 112157031759916) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500755045) (lf 1053958868151615572) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375445) (lf 8560181039900245147660) (lf 3375445) (lf 3375445))) (node (node (lf 10671579287) (lf 4832198684) (lf 10671579287) (lf 10671579287)) (node (lf 12249124497688531386380) (lf 7822338321638029361206) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 69826438324303) (lf 1144050653250650214) (lf 69826438324303) (lf 69826438324303)) (node (lf 3441021) (lf 8191246162823429537812) (lf 3441021) (lf 3441021)))) (node (node (node (lf 188423) (lf 9328967752) (lf 8191102050933888303130) (lf 188423)) (node (lf 95668988559498) (lf 1053934678895329320) (lf 95668988559498) (lf 95668988559498)) (node (lf 118761551708308) (lf 1144034160575987770) (lf 118761551708308) (lf 118761551708308)) (node (lf 140204310388959) (lf 8191093033839028895752) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1140957193) (lf 756688304174596120) (lf 7453367401470543560740) (lf 1140957193)) (node (lf 8120508441) (lf 1026913080863129640) (lf 8120508441) (lf 8120508441)) (node (lf 1585320401457315920) (lf 1144046255204073544) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195179) (lf 5682272791614206427148) (lf 3195179) (lf 3195179))) (node (node (lf 18143619751945) (lf 954846690732048408) (lf 1071967769371164734) (lf 18143619751945)) (node (lf 44535120453701) (lf 15301640236) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642281) (lf 15033221216) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375457) (lf 8781325800401094754324) (lf 3375457) (lf 3375457))) (node (node (lf 12013838499) (lf 1116992771199516700) (lf 12013838499) (lf 12013838499)) (node (lf 7449747535) (lf 9371900852629469298742) (lf 7449747535) (lf 7449747535)) (node (lf 1144046262788145326) (lf 936856482887630916) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 819738704393715736) (lf 6272586621870053474326) (lf 819738704393715736) (lf 819738704393715736))))) (node (node (node (node (lf 286731) (lf 1138716) (lf 8560036930209727168534) (lf 286731)) (node (lf 125355601207428) (lf 981896874993221660) (lf 125355601207428) (lf 125355601207428)) (node (lf 53331750395977) (lf 9371954895824997842998) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007667) (lf 666607515802435592) (lf 1007667) (lf 1007667))) (node (node (lf 756688309946753158) (lf 15704612970) (lf 8560199061995336056858) (lf 756688309946753158)) (node (lf 1958063) (lf 1053934678895444008) (lf 1958063) (lf 1958063)) (node (lf 1117015867454554264) (lf 1053954470104891464) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3293449) (lf 936823494652968968) (lf 3293449) (lf 3293449))) (node (node (lf 14161191059) (lf 1080947480969183256) (lf 909818389160509478) (lf 14161191059)) (node (lf 97322144410151951708749891) (lf 1053942375476805676) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15772442787) (lf 8634103159368411021388) (lf 15772442787) (lf 15772442787)) (node (lf 3440955) (lf 76969974956044) (lf 3440955) (lf 3440955))) (node (node (lf 85231410240267290920763402) (lf 1026904284770107416) (lf 8191291226307494019142) (lf 85231410240267290920763402)) (node (lf 99135754527527676485861384) (lf 1080992560946429996) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 109412288176133265261609002) (lf 9150612001129799385178) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3441003) (lf 909808493555613716) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597579) (lf 1144006673658003496) (lf 8191246163922941165590) (lf 1597579)) (node (lf 2751782949) (lf 16107044892) (lf 2751782949) (lf 2751782949)) (node (lf 1008921229322190992) (lf 6845694010) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523800679) (lf 7453160220494521352200) (lf 8523800679) (lf 8523800679))) (node (node (lf 79174300680324) (lf 125353386098788) (lf 891820483057057824) (lf 79174300680324)) (node (lf 12282388643) (lf 8412634124301227360296) (lf 12282388643) (lf 12282388643)) (node (lf 122060489179290) (lf 835656) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162391) (lf 8781541966586139164680) (lf 3162391) (lf 3162391))) (node (node (lf 954846693886673028) (lf 83567716024344) (lf 8781559997477323096102) (lf 954846693886673028)) (node (lf 55530236715013) (lf 123151745351724) (lf 55530236715013) (lf 55530236715013)) (node (lf 1044961022799544484) (lf 131955623329876) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3408201) (lf 765688906628022284) (lf 3408201) (lf 3408201))) (node (node (lf 1279039888305586188) (lf 918826688060915740) (lf 8560289168072744091736) (lf 1279039888305586188)) (node (lf 129207314768067) (lf 1144014369366425654) (lf 129207314768067) (lf 129207314768067)) (node (lf 7584194637) (lf 1117018059967348836) (lf 7584194637) (lf 7584194637)) (node (lf 3252619) (lf 891794094777942036) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9463472261) (lf 119856096297018) (lf 909811792090497050) (lf 9463472261)) (node (lf 128104447385737) (lf 1117024657037197340) (lf 128104447385737) (lf 128104447385737)) (node (lf 1744981) (lf 1144030862041055290) (lf 1744981) (lf 1744981)) (node (lf 16712007896) (lf 882780298318970888) (lf 16712007896) (lf 16712007896))) (node (node (lf 1695889) (lf 83566776254488) (lf 7453232293481722200100) (lf 1695889)) (node (lf 135252212596902) (lf 131952670539816) (lf 135252212596902) (lf 135252212596902)) (node (lf 140202699612319) (lf 1053967664244621384) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211553) (lf 6051198665889813790732) (lf 3211553) (lf 3211553))) (node (node (lf 819742003801809030) (lf 1143997876692123672) (lf 8560226092389193351210) (lf 819742003801809030)) (node (lf 56629748359235) (lf 1144026463994478636) (lf 56629748359235) (lf 56629748359235)) (node (lf 62129454243913) (lf 9150639019429028773972) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490133) (lf 8781623033578455236620) (lf 3490133) (lf 3490133))) (node (node (lf 53328528777241) (lf 125351036813340) (lf 53328528777241) (lf 53328528777241)) (node (lf 114912724082829) (lf 918834386387435574) (lf 114912724082829) (lf 114912724082829)) (node (lf 110621361574202983892762670) (lf 9372063014101892137072) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3359103) (lf 8191264177221939052564) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1237127) (lf 13691347020) (lf 8191120065332397817882) (lf 1237127)) (node (lf 24741897609229) (lf 819747495050919976) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287332425) (lf 1053967664244621370) (lf 53332287332425) (lf 53332287332425)) (node (lf 17114710238) (lf 7305658325498614562824) (lf 17114710238) (lf 17114710238))) (node (node (lf 5435957257) (lf 92369177608216) (lf 7453376408669798318116) (lf 5435957257)) (node (lf 32439015923739) (lf 9371972902526925963304) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709958062288) (lf 8634031101774372962380) (lf 123709958062288) (lf 123709958062288)) (node (lf 3375405) (lf 7231799293808627335180) (lf 3375405) (lf 3375405))) (node (node (lf 5972893717) (lf 9371900836136794882072) (lf 7674737355146901635140) (lf 5972893717)) (node (lf 48933703852103) (lf 16643981356) (lf 48933703852103) (lf 48933703852103)) (node (lf 108807751456828358694338600) (lf 15301656676) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490145) (lf 6272586620770541846548) (lf 3490145) (lf 3490145))) (node (node (lf 15235080355) (lf 119852807700508) (lf 15235080355) (lf 15235080355)) (node (lf 6375989319) (lf 12214648886) (lf 6375989319) (lf 6375989319)) (node (lf 62129856913489) (lf 1044953869060997208) (lf 62129856913489) (lf 62129856913489)) (node (lf 954846692946640920) (lf 7969687076654419230742) (lf 954846692946640920) (lf 954846692946640920))))) (node (node (node (node (lf 548899) (lf 131950724382748) (lf 891795194289569814) (lf 548899)) (node (lf 88859811084653856798556166) (lf 14227767324) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 101553310987325458780586000) (lf 9150611981338590085174) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13651140118577370775602) (lf 7674512142180183867400) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 614411) (lf 16644137080) (lf 8560262112390119358490) (lf 614411)) (node (lf 1433769) (lf 954855485617012776) (lf 1433769) (lf 1433769)) (node (lf 1794139) (lf 14227767368) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 7305793433487435923464) (lf 3244301) (lf 3244301))) (node (node (lf 12013756563) (lf 819738699897421848) (lf 1044926379994890278) (lf 12013756563)) (node (lf 15235326147) (lf 4832313388) (lf 15235326147) (lf 15235326147)) (node (lf 57731139018789) (lf 1117004865827815500) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244351) (lf 936825693675978764) (lf 3244351) (lf 3244351))) (node (node (lf 120407194820755) (lf 9371972893730832941080) (lf 8560262136579375169606) (lf 120407194820755)) (node (lf 50032947060803) (lf 1144046255204073516) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407411962027) (lf 9150639022727563657306) (lf 131407411962027) (lf 131407411962027)) (node (lf 3285391) (lf 1071938082556870676) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 1138732) (lf 7969930271034297679894) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 1080983764853276700) (lf 7046766631) (lf 7046766631)) (node (lf 1080987069898653840) (lf 954875276826345530) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16712130743) (lf 8559964864919107715080) (lf 16712130743) (lf 16712130743))) (node (node (lf 139275) (lf 128652189450342) (lf 936857579513495584) (lf 139275)) (node (lf 303125) (lf 9150503887250951602216) (lf 303125) (lf 303125)) (node (lf 53332690034767) (lf 17046683720) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293463) (lf 8191291192222633558024) (lf 3293463) (lf 3293463))) (node (node (lf 116558434312324) (lf 83569729290264) (lf 8191327237512327004198) (lf 116558434312324)) (node (lf 125907840311491) (lf 131948912115756) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616135) (lf 8855419056655101018196) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342667) (lf 7305793435686459179020) (lf 3342667) (lf 3342667))) (node (node (lf 4228128799) (lf 1008898681950502940) (lf 4228128799) (lf 4228128799)) (node (lf 8634058123378647646346) (lf 981884780365283382) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7315497005) (lf 9371999957110039068772) (lf 7315497005) (lf 7315497005)) (node (lf 3449251) (lf 1044916484390240276) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000375941) (lf 112159514787912) (lf 6125057707475405668378) (lf 10000375941)) (node (lf 25841543503907) (lf 92363808931880) (lf 25841543503907) (lf 25841543503907)) (node (lf 1531272257522515988) (lf 835642) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1007675) (lf 972852292208558088) (lf 1007675) (lf 1007675))) (node (node (lf 1302663) (lf 1026904284635299864) (lf 7453250307880231714852) (lf 1302663)) (node (lf 1107986125593821334) (lf 9150566937645734903848) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9371954918371161129118) (lf 128649974825032) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326241) (lf 7231790286609372577804) (lf 3326241) (lf 3326241))) (node (node (lf 1677910037) (lf 8412634115505134338072) (lf 1044942872669356094) (lf 1677910037)) (node (lf 98531217785703672605851654) (lf 1026937269984591916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273269289) (lf 9372062998708729348180) (lf 57731273269289) (lf 57731273269289)) (node (lf 3359067) (lf 675621310113693716) (lf 3359067) (lf 3359067))) (node (node (lf 10625756950164884619280) (lf 100060390408220) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 936861435992506508) (lf 116560447045686) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203907735759) (lf 936825696562053132) (lf 140203907735759) (lf 140203907735759)) (node (lf 3473791) (lf 8560226080294565445652) (lf 3473791) (lf 3473791)))) (node (node (node (lf 40134926082057) (lf 14228217940) (lf 972862187813453850) (lf 40134926082057)) (node (lf 1351139264859291660) (lf 100066832859176) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 66526426865689) (lf 136347495743546) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195139) (lf 8191102041038283653128) (lf 3195139) (lf 3195139))) (node (node (lf 14026940557) (lf 8855193843688383250456) (lf 8191291207615796346916) (lf 14026940557)) (node (lf 34638576148527) (lf 8855491090059883266088) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101264080) (lf 123158993305676) (lf 15101264080) (lf 15101264080)) (node (lf 3375413) (lf 6125012663782550487052) (lf 3375413) (lf 3375413))) (node (node (lf 5972893705) (lf 10201382936) (lf 8560199085085080240196) (lf 5972893705)) (node (lf 48933166964745) (lf 123152148201516) (lf 48933166964745) (lf 48933166964745)) (node (lf 136904835899561) (lf 139653278580836) (lf 136904835899561) (lf 136904835899561)) (node (lf 3424613) (lf 7453178241490100633620) (lf 3424613) (lf 3424613))) (node (node (lf 1351717) (lf 139646432919580) (lf 1351717) (lf 1351717)) (node (lf 14027448519) (lf 139650191573046) (lf 14027448519) (lf 14027448519)) (node (lf 1657386792662138960) (lf 6051162634893771505672) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 1008889888475185176) (lf 936831191234117654) (lf 1008889888475185176) (lf 1008889888475185176))))) (node (node (node (node (lf 1204357) (lf 11275395112) (lf 999881586957074454) (lf 1204357)) (node (lf 100616656707747) (lf 116555078336540) (lf 100616656707747) (lf 100616656707747)) (node (lf 123709085573325) (lf 9371999931821271629878) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859795) (lf 8781316786604770230280) (lf 1859795) (lf 1859795))) (node (node (lf 1663115) (lf 1080983766665396314) (lf 999889283538255904) (lf 1663115)) (node (lf 1974441) (lf 92365822427176) (lf 1974441) (lf 1974441)) (node (lf 12765696389844703002650) (lf 116555078336584) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211535) (lf 8191237149027105013768) (lf 3211535) (lf 3211535))) (node (node (lf 1946361877) (lf 8043600154838469885976) (lf 8191237165519779430438) (lf 1946361877)) (node (lf 14161633475) (lf 119852807700524) (lf 14161633475) (lf 14161633475)) (node (lf 13134568224772871192612) (lf 9150666036628746534988) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3547567) (lf 7305649320498383061004) (lf 3547567) (lf 3547567))) (node (node (lf 119857170497674) (lf 9150638986443679940632) (lf 7969930299621600002122) (lf 119857170497674)) (node (lf 99740291233317385788735498) (lf 954863182198292534) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130857655943338) (lf 9371972933313251541088) (lf 130857655943338) (lf 130857655943338)) (node (lf 3408241) (lf 6272640663966070390804) (lf 3408241) (lf 3408241)))) (node (node (node (lf 2483101701) (lf 139647305891884) (lf 8191327228716233981974) (lf 2483101701)) (node (lf 57727112224777) (lf 125351171489820) (lf 57727112224777) (lf 57727112224777)) (node (lf 6107586627) (lf 1144026463994478650) (lf 6107586627) (lf 6107586627)) (node (lf 8121147481) (lf 7305604282303086018568) (lf 8121147481) (lf 8121147481))) (node (node (lf 385055) (lf 1117021359777448042) (lf 1044946171204288544) (lf 385055)) (node (lf 4228309015) (lf 954855486825070632) (lf 4228309015) (lf 4228309015)) (node (lf 12913288357932668928030) (lf 1080983764853276744) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3244315) (lf 8560262102494514708488) (lf 3244315) (lf 3244315))) (node (node (lf 10256632915856673923078) (lf 954846689523990552) (lf 909820588183765034) (lf 10256632915856673923078)) (node (lf 125907840311429) (lf 13690830892) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214782563847118798918) (lf 9371954912317672259668) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178833) (lf 8560172032700990390284) (lf 3178833) (lf 3178833))) (node (node (lf 6375596059) (lf 1080956277062172700) (lf 6375596059) (lf 6375596059)) (node (lf 44535388921869) (lf 1053942375476953142) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826572574823) (lf 1080992560946430054) (lf 69826572574823) (lf 69826572574823)) (node (lf 3219847) (lf 8191237155624174780436) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 119856096297032) (lf 8560027925209495666714) (lf 13221666949)) (node (lf 58827831861283) (lf 981877083783659560) (lf 58827831861283) (lf 58827831861283)) (node (lf 119311307530389) (lf 1026940568519524410) (lf 119311307530389) (lf 119311307530389)) (node (lf 69826438225983) (lf 7231862342004387381256) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1695903) (lf 1116976278524887064) (lf 909817289648881700) (lf 1695903)) (node (lf 8120623145) (lf 8634085125178692206632) (lf 8120623145) (lf 8120623145)) (node (lf 53332690018385) (lf 1080992560946430024) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260711) (lf 7969660049559096819724) (lf 3260711) (lf 3260711))) (node (node (lf 48930482233367) (lf 116558433779736) (lf 936859778536783934) (lf 48930482233367)) (node (lf 113263053914246) (lf 1117009263874179116) (lf 113263053914246) (lf 113263053914246)) (node (lf 66527500738633) (lf 131956025983066) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162463) (lf 7674521155976508391444) (lf 3162463) (lf 3162463))) (node (node (lf 2885984291) (lf 981884780365135900) (lf 2885984291) (lf 2885984291)) (node (lf 1695823) (lf 954863183406465078) (lf 1695823) (lf 1695823)) (node (lf 1144046262788374734) (lf 882787998591647766) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 756688302966505479) (lf 8560289130689348747284) (lf 756688302966505479) (lf 756688302966505479)))) (node (node (node (lf 79791760605869319544422404) (lf 14630871130) (lf 8560172040397571784730) (lf 79791760605869319544422404)) (node (lf 3154468903) (lf 819747498003709992) (lf 3154468903) (lf 3154468903)) (node (lf 66526426767385) (lf 1117024657037197370) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326211) (lf 7453250292487068925960) (lf 3326211) (lf 3326211))) (node (node (lf 1204243) (lf 83566776385560) (lf 8560262117887677497380) (lf 1204243)) (node (lf 11732412989545260630046) (lf 100059450884140) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6778806339) (lf 136353133035596) (lf 6778806339) (lf 6778806339)) (node (lf 3522869) (lf 7305604284502109274124) (lf 3522869) (lf 3522869))) (node (node (lf 119307280490633) (lf 139648178307096) (lf 8560262135479863541828) (lf 119307280490633)) (node (lf 44535120437257) (lf 1144037459110920236) (lf 44535120437257) (lf 44535120437257)) (node (lf 131957033566376) (lf 131957099724906) (lf 131957033566376) (lf 131957033566376)) (node (lf 3359079) (lf 8559982885914686996500) (lf 3359079) (lf 3359079))) (node (node (lf 6778363941) (lf 119852807815196) (lf 6778363941) (lf 6778363941)) (node (lf 14966972619) (lf 8855419040162426601526) (lf 14966972619) (lf 14966972619)) (node (lf 16175194321) (lf 7674476113383164837896) (lf 16175194321) (lf 16175194321)) (node (lf 83572212678680) (lf 738672806421889046) (lf 83572212678680) (lf 83572212678680)))))) (node (node (node (node (node (lf 286725) (lf 9060286492) (lf 7674593214670058078230) (lf 286725)) (node (lf 1026913085091496068) (lf 131948912115740) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8781650092566125297862) (lf 8634085132875273601078) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974931) (lf 6051198663690790535176) (lf 974931) (lf 974931))) (node (node (lf 684626317392527492) (lf 1106022) (lf 8781541976481743814682) (lf 684626317392527492)) (node (lf 7449600047) (lf 954855485616898088) (lf 7449600047) (lf 7449600047)) (node (lf 136904298930329) (lf 981896874993221704) (lf 136904298930329) (lf 136904298930329)) (node (lf 3211529) (lf 882780298319216648) (lf 3211529) (lf 3211529))) (node (node (lf 10134659219) (lf 981868287690637336) (lf 7453250308979743342630) (lf 10134659219)) (node (lf 4765294659) (lf 981884780365135916) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 8855446073854818779212) (lf 15369789635) (lf 15369789635)) (node (lf 3309881) (lf 738667307118886924) (lf 3309881) (lf 3309881))) (node (node (lf 118757524668552) (lf 1008889886260592664) (lf 8560199086184591867974) (lf 118757524668552)) (node (lf 48933703852041) (lf 128649974825004) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030076801067) (lf 1008926170144309338) (lf 61030076801067) (lf 61030076801067)) (node (lf 3342697) (lf 81368021467156) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1597575) (lf 1116985074618007559) (lf 8191237156723686408214) (lf 1597575)) (node (lf 819750800968704134) (lf 15033171996) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 132505178579089) (lf 589882) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523817079) (lf 675614715057192968) (lf 8523817079) (lf 8523817079))) (node (node (lf 81000833945388945089052676) (lf 1117015860944044039) (lf 999892582073188384) (lf 81000833945388945089052676)) (node (lf 450611) (lf 7822338313941447966760) (lf 450611) (lf 450611)) (node (lf 122610245001371) (lf 14630469704) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178773) (lf 7969885227341442498568) (lf 3178773) (lf 3178773))) (node (node (lf 117108257235091) (lf 8855256894083166552088) (lf 8191246172719034187814) (lf 117108257235091)) (node (lf 46734412161093) (lf 116553870278700) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474179749) (lf 125358553464916) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260743) (lf 7453232280287582666764) (lf 3260743) (lf 3260743))) (node (node (lf 18143888187405) (lf 819747494782369820) (lf 8560262142076933308496) (lf 18143888187405)) (node (lf 129206375243971) (lf 1053942375476838454) (lf 129206375243971) (lf 129206375243971)) (node (lf 7315742797) (lf 9372026976508780085344) (lf 7315742797) (lf 7315742797)) (node (lf 3359091) (lf 7305676346494193844244) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2483200005) (lf 100064618659894) (lf 84666556350490) (lf 2483200005)) (node (lf 15637749927) (lf 136347495743516) (lf 15637749927) (lf 15637749927)) (node (lf 14698569923) (lf 116555078336570) (lf 14698569923) (lf 14698569923)) (node (lf 16712122600) (lf 8559982879317617229832) (lf 16712122600) (lf 16712122600))) (node (node (lf 1187975) (lf 756688302966538264) (lf 1071978764487606304) (lf 1187975)) (node (lf 100617327796375) (lf 125355600674856) (lf 100617327796375) (lf 100617327796375)) (node (lf 140202833862863) (lf 1117015860944044104) (lf 140202833862863) (lf 140202833862863)) (node (lf 3490077) (lf 5534689831825006821388) (lf 3490077) (lf 3490077))) (node (node (lf 6715326495144419672198) (lf 1053925882802536472) (lf 8560181056392919564330) (lf 6715326495144419672198)) (node (lf 1026937276495052932) (lf 1053954470104891436) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731273498697) (lf 1080980466318491732) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391829) (lf 8781559983183671934988) (lf 3391829) (lf 3391829))) (node (node (lf 14966579355) (lf 116553870049308) (lf 14966579355) (lf 14966579355)) (node (lf 12249124496039062568972) (lf 112162400469046) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 69826438291535) (lf 9150666053121420951658) (lf 69826438291535) (lf 69826438291535)) (node (lf 3473789) (lf 8560181044298291658772) (lf 3473789) (lf 3473789)))) (node (node (node (lf 319495) (lf 128652189450312) (lf 8560036932408750424090) (lf 319495)) (node (lf 1053937981793255562) (lf 1080956277062205480) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 117112082825364) (lf 1080987063388209210) (lf 117112082825364) (lf 117112082825364)) (node (lf 140204243271902) (lf 8560027915313891016712) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 2214731789) (lf 756688305114120216) (lf 7674728330355460833316) (lf 2214731789)) (node (lf 1405189058061467672) (lf 8634103139577201721384) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 1585320401457315872) (lf 116561923440716) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244331) (lf 6124994649384040972300) (lf 3244331) (lf 3244331))) (node (node (lf 2214797333) (lf 8634031073187070640152) (lf 1044949469739221054) (lf 2214797333)) (node (lf 48933166964805) (lf 835628) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129453998121) (lf 131956428636256) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408225) (lf 693635708623208468) (lf 3408225) (lf 3408225))) (node (node (lf 15235063971) (lf 1144014369366392860) (lf 15235063971) (lf 15235063971)) (node (lf 5302214727) (lf 119858981978166) (lf 5302214727) (lf 5302214727)) (node (lf 1144045712696787118) (lf 972886379418288198) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 83572212318232) (lf 693636810148102166) (lf 83572212318232) (lf 83572212318232))))) (node (node (node (node (lf 548875) (lf 119856096296988) (lf 765694404186161174) (lf 548875)) (node (lf 1368103) (lf 1008918473160097820) (lf 1368103) (lf 1368103)) (node (lf 62127843418185) (lf 1026920777444524086) (lf 62127843418185) (lf 62127843418185)) (node (lf 811091) (lf 7231790284410349322248) (lf 811091) (lf 811091))) (node (node (lf 106507) (lf 16107233392) (lf 8781559990880253329434) (lf 106507)) (node (lf 11745452199) (lf 1116985074618155048) (lf 11745452199) (lf 11745452199)) (node (lf 136354006204568) (lf 1080976068271767624) (lf 136354006204568) (lf 136354006204568)) (node (lf 3326217) (lf 972852292208803848) (lf 3326217) (lf 3326217))) (node (node (lf 10403111059) (lf 1116976278525018136) (lf 936839987327385638) (lf 10403111059)) (node (lf 13356277955) (lf 1080963973643681836) (lf 13356277955) (lf 13356277955)) (node (lf 1053967672365564066) (lf 8855464088253328293964) (lf 1053967672365564066) (lf 1053967672365564066)) (node (lf 3473723) (lf 882782497342226444) (lf 3473723) (lf 3473723))) (node (node (lf 85232590831888008332066826) (lf 8634103130781108699160) (lf 8560226107782356140102) (lf 85232590831888008332066826)) (node (lf 1663051) (lf 1117021358502264876) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261412394) (lf 9371972930014716657754) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3457387) (lf 936830091722489876) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1335443) (lf 4832198663) (lf 8560181045397803286550) (lf 1335443)) (node (lf 22542605918217) (lf 16643981340) (lf 22542605918217) (lf 22542605918217)) (node (lf 1080978823360118928) (lf 128649974579258) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8523800631) (lf 7674521149379438624776) (lf 8523800631) (lf 8523800631))) (node (node (lf 918813498284261508) (lf 1053967666459263076) (lf 936856480001851424) (lf 918813498284261508)) (node (lf 12282388627) (lf 918826689806041128) (lf 12282388627) (lf 12282388627)) (node (lf 120410617757850) (lf 15704342600) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211543) (lf 7674755336560062316552) (lf 3211543) (lf 3211543))) (node (node (lf 116558434312338) (lf 954846689523875864) (lf 7969930279830390702118) (lf 116558434312338)) (node (lf 55531042086981) (lf 125351037042732) (lf 55531042086981) (lf 55531042086981)) (node (lf 125909249589412) (lf 136353669906516) (lf 125909249589412) (lf 125909249589412)) (node (lf 3457353) (lf 7453250294686092181516) (lf 3457353) (lf 3457353))) (node (node (lf 1302559) (lf 954855485616750620) (lf 8781695136252470034526) (lf 1302559)) (node (lf 8043708269824413548682) (lf 918834384642572342) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584194605) (lf 1144039658134224996) (lf 7584194605) (lf 7584194605)) (node (lf 3375481) (lf 909808493555859476) (lf 3375481) (lf 3375481)))) (node (node (node (lf 10000343173) (lf 128652189450298) (lf 936833390257373210) (lf 10000343173)) (node (lf 15637749897) (lf 1144050653250650140) (lf 15637749897) (lf 15637749897)) (node (lf 46734814781461) (lf 14630469690) (lf 46734814781461) (lf 46734814781461)) (node (lf 1040507) (lf 891787497707929608) (lf 1040507) (lf 1040507))) (node (node (lf 1302667) (lf 83567715778584) (lf 7674593222366639472676) (lf 1302667)) (node (lf 135252212596886) (lf 136350717116456) (lf 135252212596886) (lf 135252212596886)) (node (lf 1144037465621479630) (lf 1080989262411497544) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3244321) (lf 6124985642184786214924) (lf 3244321) (lf 3244321))) (node (node (lf 819742003734659206) (lf 7822338305145354944536) (lf 8191327239711350259754) (lf 819742003734659206)) (node (lf 56630151028807) (lf 14227767340) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454243881) (lf 9371999948313946046548) (lf 62129454243881) (lf 62129454243881)) (node (lf 3539285) (lf 8560289126291302236172) (lf 3539285) (lf 3539285))) (node (node (lf 10625473221738958618640) (lf 6845464604) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 112713566560397) (lf 8855355989767643299894) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735787) (lf 909801899774525448) (lf 140203907735787) (lf 140203907735787)) (node (lf 3383707) (lf 8560199058696801173524) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1368199) (lf 1080976070084001868) (lf 8560054946807259938842) (lf 1368199)) (node (lf 59926403964941) (lf 819747495990444072) (lf 59926403964941) (lf 59926403964941)) (node (lf 66526963769429) (lf 1117018059967332410) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204243271902) (lf 7453232278088559411208) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 5436088337) (lf 8412471985918548705304) (lf 7674737337554715590692) (lf 5436088337)) (node (lf 11585104751532957909034) (lf 1080956277062680616) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101313240) (lf 8855392030659290234956) (lf 15101313240) (lf 15101313240)) (node (lf 3440941) (lf 7453160222693544607756) (lf 3440941) (lf 3440941))) (node (node (lf 2214797321) (lf 119856968712216) (lf 7969885260326791331908) (lf 2214797321)) (node (lf 57729796874311) (lf 17046683692) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751488355205353373736) (lf 128658162139236) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3514795) (lf 693635710636474388) (lf 3514795) (lf 3514795))) (node (node (lf 12013887651) (lf 125351036928028) (lf 12013887651) (lf 12013887651)) (node (lf 7449731143) (lf 128655075131446) (lf 7449731143) (lf 7449731143)) (node (lf 13577312605488510992464) (lf 5460866824533992112136) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 954846693215076376) (lf 8191048005539336503318) (lf 954846693215076376) (lf 954846693215076376))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348770959388) (lf 909809593067487254) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 981901273039798300) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 101553901283135817486237712) (lf 1080963973644075062) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023651) (lf 7969660047360073564168) (lf 2023651) (lf 2023651))) (node (node (lf 1155211) (lf 17046757502) (lf 8781623041275036631066) (lf 1155211)) (node (lf 16174669993) (lf 11274879016) (lf 16174669993) (lf 16174669993)) (node (lf 52232909840411) (lf 981901273039798344) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260685) (lf 7453367386077380771848) (lf 3260685) (lf 3260685))) (node (node (lf 14161240211) (lf 7527091320773662916632) (lf 1071947978161766438) (lf 14161240211)) (node (lf 13624729795) (lf 112155286781996) (lf 13624729795) (lf 13624729795)) (node (lf 13134568226422340206660) (lf 1144026463994691660) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3277119) (lf 972854491231813644) (lf 3277119) (lf 3277119))) (node (node (lf 86871821664394) (lf 1080947480969658392) (lf 8560289158177139441734) (lf 86871821664394)) (node (lf 58829979623499) (lf 1144050653250650156) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411765419) (lf 9371999951612480929882) (lf 131407411765419) (lf 131407411765419)) (node (lf 3309935) (lf 7231862348601457147924) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1089541) (lf 128652189450284) (lf 8191291199919214952470) (lf 1089541)) (node (lf 57727112241161) (lf 123152148201500) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728595) (lf 981896874993221690) (lf 1728595) (lf 1728595)) (node (lf 17114783927) (lf 693629111553441800) (lf 17114783927) (lf 17114783927))) (node (node (lf 253969) (lf 136348770959462) (lf 999907975236206624) (lf 253969)) (node (lf 169328146415636) (lf 9371864816135868874792) (lf 169328146415636) (lf 169328146415636)) (node (lf 69825498701915) (lf 1026940568519524424) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326231) (lf 8560226073697495678984) (lf 3326231) (lf 3326231))) (node (node (lf 1237015) (lf 1080947480969297944) (lf 8560289140584953397286) (lf 1237015)) (node (lf 125908377182403) (lf 136347495497772) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616103) (lf 8412724220483030745172) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391821) (lf 7453367388276404027404) (lf 3391821) (lf 3391821))) (node (node (lf 6375612447) (lf 1026913080728420380) (lf 6375612447) (lf 6375612447)) (node (lf 8634058124478159274122) (lf 1008906378532159542) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 9150666049822886068324) (lf 1957999) (lf 1957999)) (node (lf 3473785) (lf 7305793440084505690132) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11074117765) (lf 116557292929096) (lf 738675005445144602) (lf 11074117765)) (node (lf 32438747504683) (lf 918826688060948520) (lf 32438747504683) (lf 32438747504683)) (node (lf 1531270608053633044) (lf 16107044922) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1007725) (lf 999873890375434248) (lf 1007725) (lf 1007725))) (node (node (lf 1433735) (lf 83569729044504) (lf 8191120070829955956772) (lf 1433735)) (node (lf 450601) (lf 9371927866530652176424) (lf 450601) (lf 450601)) (node (lf 1144037465621381278) (lf 131948912361544) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3162407) (lf 7305577262904345001996) (lf 3162407) (lf 3162407))) (node (node (lf 48929945346069) (lf 918817893713018904) (lf 936857579513495614) (lf 48929945346069)) (node (lf 12027736546106405347334) (lf 116555078336556) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66528037642341) (lf 123159932829786) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391835) (lf 6272568606372032331796) (lf 3391835) (lf 3391835))) (node (node (lf 10625756950164750401552) (lf 918834384642424860) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 114362968260748) (lf 8043735279319965663286) (lf 114362968260748) (lf 114362968260748)) (node (lf 140203907735727) (lf 1044912087619141644) (lf 140203907735727) (lf 140203907735727)) (node (lf 3506559) (lf 8191327227616722354196) (lf 3506559) (lf 3506559)))) (node (node (node (lf 79790579942186610048679940) (lf 116557293076564) (lf 1044919782925123610) (lf 79790579942186610048679940)) (node (lf 11068532857727317475340) (lf 8043600163634562908200) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 66526963769417) (lf 1080992560946430010) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227907) (lf 8560036922513145774088) (lf 3227907) (lf 3227907))) (node (node (lf 1187977) (lf 9150341748868272947224) (lf 8560226089090658467876) (lf 1187977)) (node (lf 69823216705591) (lf 9150638995239772962856) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859683) (lf 125358016593996) (lf 1859683) (lf 1859683)) (node (lf 3391797) (lf 6272586616372495335436) (lf 3391797) (lf 3391797))) (node (node (lf 84122774184073) (lf 128653061865496) (lf 7969930296323065118788) (lf 84122774184073)) (node (lf 57729259986953) (lf 1053965465221333036) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803241) (lf 16107044966) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457381) (lf 7674539170375017906196) (lf 3457381) (lf 3457381))) (node (node (lf 3020234789) (lf 112155286896668) (lf 3020234789) (lf 3020234789)) (node (lf 14966989007) (lf 8265123229802647207990) (lf 14966989007) (lf 14966989007)) (node (lf 1657386792527921232) (lf 7231754255613330292744) (lf 1657386792527921232) (lf 1657386792527921232)) (node (lf 1026904286984699928) (lf 972859988789952534) (lf 1026904286984699928) (lf 1026904286984699928))))) (node (node (node (node (lf 1335429) (lf 11275427880) (lf 1044917583901868054) (lf 1335429)) (node (lf 100617059377319) (lf 1080980466318344220) (lf 100617059377319) (lf 100617059377319)) (node (lf 132505178595533) (lf 9150666024534118629430) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859763) (lf 5682272789415183171592) (lf 1859763) (lf 1859763))) (node (node (lf 1155085) (lf 1117012563684425818) (lf 1044925280483049504) (lf 1155085)) (node (lf 16174620817) (lf 1053934678895558696) (lf 16174620817) (lf 16174620817)) (node (lf 12765696389844702937114) (lf 1053958868151468104) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3244303) (lf 8560172030501967134728) (lf 3244303) (lf 3244303))) (node (node (lf 46731190542357) (lf 8264961083723387158552) (lf 8560172046994641551398) (lf 46731190542357)) (node (lf 15235375299) (lf 123151745237036) (lf 15235375299) (lf 15235375299)) (node (lf 13134568226422339960868) (lf 9372026965513663807564) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3457347) (lf 7453223273088327909388) (lf 3457347) (lf 3457347))) (node (node (lf 981871590588432522) (lf 9150666008041444212760) (lf 8191291228506517274698) (lf 981871590588432522)) (node (lf 113813212455107) (lf 12214288438) (lf 113813212455107) (lf 113813212455107)) (node (lf 129207784521898) (lf 1080987063388258400) (lf 129207784521898) (lf 129207784521898)) (node (lf 3441009) (lf 7453232284685629177876) (lf 3441009) (lf 3441009)))) (node (node (node (lf 4630585349) (lf 100064618414134) (lf 8560289131788860375062) (lf 4630585349)) (node (lf 7046766601) (lf 1080989262411497500) (lf 7046766601) (lf 7046766601)) (node (lf 6107586579) (lf 14227767354) (lf 6107586579) (lf 6107586579)) (node (lf 8121032793) (lf 7453178234893030866952) (lf 8121032793) (lf 8121032793))) (node (node (lf 647199) (lf 1144042957541720170) (lf 972891874627551264) (lf 647199)) (node (lf 3691307031) (lf 9150539916047970631720) (lf 3691307031) (lf 3691307031)) (node (lf 12913288357382577569822) (lf 1117012562409111624) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3277083) (lf 8781623031379431981064) (lf 3277083) (lf 3277083))) (node (node (lf 10256632915856606773254) (lf 10201137176) (lf 1071950177185021994) (lf 10256632915856606773254)) (node (lf 125908377182341) (lf 981896874993221676) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214782563847118798886) (lf 8855464092651374805076) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211601) (lf 7453376395475658784780) (lf 3211601) (lf 3211601))) (node (node (lf 4228112407) (lf 1116985074618007580) (lf 4228112407) (lf 4228112407)) (node (lf 42336231399437) (lf 1080963973643829302) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574799) (lf 1117021358502264934) (lf 69826572574799) (lf 69826572574799)) (node (lf 3375485) (lf 7453376399873705295892) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13221798021) (lf 125353386082376) (lf 6272640667264605274138) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 1008898681950535720) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 117112149942421) (lf 1053962166686400570) (lf 117112149942421) (lf 117112149942421)) (node (lf 14093884496544902529118) (lf 7305649318299359805448) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1695919) (lf 1143997876691763224) (lf 999889283538468900) (lf 1695919)) (node (lf 335897) (lf 8855446054063609479208) (lf 335897) (lf 335897)) (node (lf 53332690018337) (lf 1117021358502264904) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309863) (lf 8191020978444014092300) (lf 3309863) (lf 3309863))) (node (node (lf 1677910025) (lf 8043735262827291246616) (lf 972888576092618814) (lf 1677910025)) (node (lf 13356253318) (lf 1144030862041055276) (lf 13356253318) (lf 13356253318)) (node (lf 66527500738601) (lf 136354072559706) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277151) (lf 7969669061156398088212) (lf 3277151) (lf 3277151))) (node (node (lf 2886000675) (lf 1026920777309929500) (lf 2886000675) (lf 2886000675)) (node (lf 5436465227) (lf 8634031089679745056822) (lf 5436465227) (lf 5436465227)) (node (lf 1144046262788374702) (lf 1044917585177280534) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 756688309341978648) (lf 8781695095570539806740) (lf 756688309341978648) (lf 756688309341978648)))) (node (node (node (lf 79791760605869320014209030) (lf 15033491552) (lf 7453376403172240179226) (lf 79791760605869320014209030)) (node (lf 4228243499) (lf 8633895973994342301736) (lf 4228243499) (lf 4228243499)) (node (lf 103972048137830297449857048) (lf 1144046255204073530) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3350935) (lf 7674611221371986198536) (lf 3350935) (lf 3350935))) (node (node (lf 1543675923) (lf 83567715909656) (lf 8560289139485441769508) (lf 1543675923)) (node (lf 11732696719070832541726) (lf 100060390408236) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 6778806307) (lf 139651667968076) (lf 6778806307) (lf 6778806307)) (node (lf 3178809) (lf 7453178237092054122508) (lf 3178809) (lf 3178809))) (node (node (lf 84122707067016) (lf 8265123213309972791320) (lf 8560289157077627813956) (lf 84122707067016)) (node (lf 57730333745221) (lf 1053967664244621356) (lf 57730333745221) (lf 57730333745221)) (node (lf 136355080077480) (lf 136355146301546) (lf 136355080077480) (lf 136355080077480)) (node (lf 3408231) (lf 8781343814799604269076) (lf 3408231) (lf 3408231))) (node (node (lf 125905424130211) (lf 123151745351708) (lf 125905424130211) (lf 125905424130211)) (node (lf 16040714443) (lf 9150566945342316298294) (lf 16040714443) (lf 16040714443)) (node (lf 16175145169) (lf 7969624018563054534664) (lf 16175145169) (lf 16175145169)) (node (lf 1053925885017407512) (lf 7231862349700968775702) (lf 1053925885017407512) (lf 1053925885017407512)))))) (node (node (node (node (node (lf 548869) (lf 9328721948) (lf 7969741119849947774998) (lf 548869)) (node (lf 1026913085091496068) (lf 136347495497756) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1712209) (lf 8855446061760190873654) (lf 1712209) (lf 1712209)) (node (lf 1007715) (lf 6124985639985762959368) (lf 1007715) (lf 1007715))) (node (node (lf 756683911430455428) (lf 835595) (lf 7674755346455666966554) (lf 756683911430455428)) (node (lf 1433771) (lf 11274764328) (lf 1433771) (lf 1433771)) (node (lf 136354476007636) (lf 1026932871938015304) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227913) (lf 891787497708175368) (lf 3227913) (lf 3227913))) (node (node (lf 10403094675) (lf 1026904284635430936) (lf 8781415882289246978086) (lf 10403094675)) (node (lf 5033730115) (lf 1008906378532012076) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 9150593979034708475980) (lf 15369789603) (lf 15369789603)) (node (lf 3359035) (lf 747674506507845644) (lf 3359035) (lf 3359035))) (node (node (lf 1269787) (lf 8855446045267516456984) (lf 8781560015069509140550) (lf 1269787)) (node (lf 57729796874249) (lf 131948912361516) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076604459) (lf 9371954915616207143002) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359083) (lf 882786895388737556) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1204363) (lf 1116985074618007563) (lf 8560172038198548529174) (lf 1204363)) (node (lf 819750800901554310) (lf 15301640220) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 132506252353681) (lf 119852807815226) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147495) (lf 7231799291609604079624) (lf 8121147495) (lf 8121147495))) (node (node (lf 81000834017446539126980612) (lf 1117015862219309152) (lf 111055640969248) (lf 81000834017446539126980612)) (node (lf 483379) (lf 112161460944936) (lf 483379) (lf 483379)) (node (lf 122060489244874) (lf 15033172040) (lf 122060489244874) (lf 122060489244874)) (node (lf 3195157) (lf 8191246156226359771144) (lf 3195157) (lf 3195157))) (node (node (lf 117108257235077) (lf 9150404799263056248856) (lf 8560181054193896308774) (lf 117108257235077)) (node (lf 55530505183301) (lf 589868) (lf 55530505183301) (lf 55530505183301)) (node (lf 127558718603460) (lf 14227914836) (lf 127558718603460) (lf 127558718603460)) (node (lf 3293511) (lf 7969741114352389636108) (lf 3293511) (lf 3293511))) (node (node (lf 1279039888305635348) (lf 92362869375004) (lf 8560289163674697580624) (lf 1279039888305635348)) (node (lf 129207314784459) (lf 1080963973643714614) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742765) (lf 9372063005305799114848) (lf 7315742765) (lf 7315742765)) (node (lf 3424627) (lf 7453250299084138692628) (lf 3424627) (lf 3424627)))) (node (node (node (lf 4630683653) (lf 9328721978) (lf 882790193923620890) (lf 4630683653)) (node (lf 11342749833) (lf 1117021358502264860) (lf 11342749833) (lf 11342749833)) (node (lf 14698569875) (lf 1053958868151468090) (lf 14698569875) (lf 14698569875)) (node (lf 16712122584) (lf 738665108095631368) (lf 16712122584) (lf 16712122584))) (node (node (lf 1302673) (lf 83565836730392) (lf 6272640672762163413028) (lf 1302673)) (node (lf 135801968320663) (lf 11275124776) (lf 135801968320663) (lf 135801968320663)) (node (lf 140202833862815) (lf 1144037459110920264) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522845) (lf 5682263784414951669772) (lf 3522845) (lf 3522845))) (node (node (lf 711652314142883974) (lf 1080947480969412632) (lf 8781541985277836836906) (lf 711652314142883974)) (node (lf 8412670172895966150788) (lf 1080976068271767596) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273498665) (lf 1144030862041202772) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424597) (lf 7969930265536739541004) (lf 3424597) (lf 3424597))) (node (node (lf 14966579351) (lf 360476) (lf 14966579351) (lf 14966579351)) (node (lf 12249124497688531337228) (lf 8043699250522946633782) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 110621361578709332567638062) (lf 9372026982006338224234) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3506557) (lf 7674755343157132083220) (lf 3506557) (lf 3506557)))) (node (node (node (lf 581639) (lf 136348770959432) (lf 765696603209416730) (lf 581639)) (node (lf 128654538793098) (lf 1116985074618040360) (lf 128654538793098) (lf 128654538793098)) (node (lf 118761551593620) (lf 1117015860944044090) (lf 118761551593620) (lf 118761551593620)) (node (lf 17114775790) (lf 747672309095251976) (lf 17114775790) (lf 17114775790))) (node (node (lf 5435957261) (lf 7527028270378879615000) (lf 8191237164420267802660) (lf 5435957261)) (node (lf 34638576115739) (lf 8855464068462118993960) (lf 34638576115739) (lf 34638576115739)) (node (lf 1585320401054597152) (lf 8412670172889455689804) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260715) (lf 6272568601973985820684) (lf 3260715) (lf 3260715))) (node (node (lf 48930482233365) (lf 8855392002071987912728) (lf 999917870841004094) (lf 48930482233365)) (node (lf 57729259987013) (lf 15704342572) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500509225) (lf 136354475212896) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440993) (lf 6051225691885624573972) (lf 3440993) (lf 3440993))) (node (node (lf 11476983971) (lf 4832313372) (lf 11476983971) (lf 11476983971)) (node (lf 6375989323) (lf 123157516910646) (lf 6375989323) (lf 6375989323)) (node (lf 1974385) (lf 972891876976427088) (lf 1974385) (lf 1974385)) (node (lf 83571943997464) (lf 7305604289999667413014) (lf 83571943997464) (lf 83571943997464))))) (node (node (node (node (lf 286739) (lf 125353654517788) (lf 7453250300183650320406) (lf 286739)) (node (lf 56628540153895) (lf 1080976068271767580) (lf 56628540153895) (lf 56628540153895)) (node (lf 62128917192781) (lf 8634103147273783115830) (lf 62128917192781) (lf 62128917192781)) (node (lf 811059) (lf 7305577260705321746440) (lf 811059) (lf 811059))) (node (node (lf 221195) (lf 16107266160) (lf 8560226083593100328986) (lf 221195)) (node (lf 16040452267) (lf 1144006672785031208) (lf 16040452267) (lf 16040452267)) (node (lf 136354476007576) (lf 1117004865827602504) (lf 136354476007576) (lf 136354476007576)) (node (lf 3178765) (lf 999873890375680008) (lf 3178765) (lf 3178765))) (node (node (lf 12013723795) (lf 1143997876691894296) (lf 972868784883220518) (lf 12013723795)) (node (lf 13624713411) (lf 1116992771199516716) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 9150611993433217990732) (lf 1876069) (lf 1876069)) (node (lf 3162431) (lf 891789696731185164) (lf 3162431) (lf 3162431))) (node (node (lf 85232590957989897477251082) (lf 8855464059666025971736) (lf 8781587036667273412678) (lf 85232590957989897477251082)) (node (lf 50033081294923) (lf 1144042956669141036) (lf 50033081294923) (lf 50033081294923)) (node (lf 109412288167125515646877738) (lf 1080983764853375066) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3506539) (lf 972858889278324756) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1597587) (lf 9328721964) (lf 7674755344256643710998) (lf 1597587)) (node (lf 57727112241189) (lf 17046683676) (lf 57727112241189) (lf 57727112241189)) (node (lf 8855446076609906966672) (lf 131948912115770) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7986798647) (lf 7969669054559328321544) (lf 7986798647) (lf 7986798647))) (node (node (lf 112159850864778) (lf 1080989264223535204) (lf 1044942872669356064) (lf 112159850864778)) (node (lf 100067571941522) (lf 8633995053186144632872) (lf 100067571941522) (lf 100067571941522)) (node (lf 999919527894007962) (lf 16107044936) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227927) (lf 8560199052099731406856) (lf 3227927) (lf 3227927))) (node (node (lf 954846693886673028) (lf 10201022488) (lf 8191291208715307974694) (lf 954846693886673028)) (node (lf 97926090784102505085681668) (lf 6845693996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 127558718357668) (lf 139652204838996) (lf 127558718357668) (lf 127558718357668)) (node (lf 3162443) (lf 882782497342472204) (lf 3162443) (lf 3162443))) (node (node (lf 2214846491) (lf 11274616860) (lf 2214846491) (lf 2214846491)) (node (lf 8634004080183119200394) (lf 954863182198407222) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315693645) (lf 8855491123045232099428) (lf 7315693645) (lf 7315693645)) (node (lf 3408249) (lf 972858889278570516) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074084997) (lf 131950724382778) (lf 972862187813208090) (lf 11074084997)) (node (lf 1044928033423917192) (lf 819747494782402600) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933972254741) (lf 15033172026) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007723) (lf 909801896485847048) (lf 1007723) (lf 1007723))) (node (node (lf 1433739) (lf 10200776728) (lf 8191102056431446442020) (lf 1433739)) (node (lf 1107986125593821334) (lf 139649252048936) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1008928926708908190) (lf 1117018059967332424) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277089) (lf 6272559594774731063308) (lf 3277089) (lf 3277089))) (node (node (lf 1253401) (lf 112160387203096) (lf 891820483057057854) (lf 1253401)) (node (lf 56630151012419) (lf 981901273039798316) (lf 56630151012419) (lf 56630151012419)) (node (lf 66527500755017) (lf 9150666041026793046100) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227993) (lf 8781695091172493295628) (lf 3227993) (lf 3227993))) (node (node (lf 87046200935750735069642768) (lf 131948911886364) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 114912724033677) (lf 9150503894947532996662) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192090831) (lf 972852294557827080) (lf 132507192090831) (lf 132507192090831)) (node (lf 3408255) (lf 7969930269934786052116) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1630343) (lf 1117004867103031372) (lf 891797393312825370) (lf 1630343)) (node (lf 59926403915789) (lf 7527091329569755938856) (lf 59926403915789) (lf 59926403915789)) (node (lf 66526426865737) (lf 1144039658134208570) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162371) (lf 7674593206973476683784) (lf 3162371) (lf 3162371))) (node (node (lf 9731940489) (lf 756688307127386136) (lf 8191246171619522560036) (lf 9731940489)) (node (lf 11585104751532957909018) (lf 1116985074618515496) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101313232) (lf 9150539935839179931724) (lf 15101313232) (lf 15101313232)) (node (lf 3457325) (lf 7674521151578461880332) (lf 3457325) (lf 3457325))) (node (node (lf 48930482233353) (lf 123155503644696) (lf 8191246189211708604484) (lf 48930482233353)) (node (lf 44535120453641) (lf 1080983764853276716) (lf 44535120453641) (lf 44535120453641)) (node (lf 136905372803301) (lf 131956697071716) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375461) (lf 7231817312605183361044) (lf 3375461) (lf 3375461))) (node (node (lf 15235113123) (lf 128649974464540) (lf 15235113123) (lf 15235113123)) (node (lf 7449862223) (lf 131953610063926) (lf 7449862223) (lf 7449862223)) (node (lf 1657386792662171752) (lf 5682227753418909384712) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 10201653272) (lf 738672804677025814) (lf 10201653272) (lf 10201653272))))) (node (node (node (node (lf 1106053) (lf 819747500218302504) (lf 936831191234363414) (lf 1106053)) (node (lf 88859811120685952419553286) (lf 1008922871206674460) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 101553901350691461298487312) (lf 1144014369366786102) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023635) (lf 8191020976244990836744) (lf 2023635) (lf 2023635))) (node (node (lf 1269899) (lf 17046683659) (lf 891802890870751264) (lf 1269899)) (node (lf 1974447) (lf 981877083783888936) (lf 1974447) (lf 1974447)) (node (lf 50033349713947) (lf 1008922871206674504) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293453) (lf 7674728314962298044424) (lf 3293453) (lf 3293453))) (node (node (lf 1220629) (lf 7822239225953552613400) (lf 7305793449980110340134) (lf 1220629)) (node (lf 14161600707) (lf 116553870164012) (lf 14161600707) (lf 14161600707)) (node (lf 13134568226422340206628) (lf 8855491109851092566092) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3309887) (lf 1044912086343483404) (lf 3309887) (lf 3309887))) (node (node (lf 981871590588432522) (lf 1116976278525493272) (lf 8781650087062056714310) (lf 981871590588432522)) (node (lf 99739700883462732043010058) (lf 100060390441014) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857656139978) (lf 9372063002007264231514) (lf 130857656139978) (lf 130857656139978)) (node (lf 3342703) (lf 7453223277486374420500) (lf 3342703) (lf 3342703)))) (node (node (node (lf 872488965) (lf 131950724382764) (lf 8560226081394077073430) (lf 872488965)) (node (lf 2751766537) (lf 1080987063388209180) (lf 2751766537) (lf 2751766537)) (node (lf 6107603027) (lf 1008918473160097850) (lf 6107603027) (lf 6107603027)) (node (lf 139654621749430) (lf 6051225685288554807304) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 385041) (lf 139647305891942) (lf 1044943972181000224) (lf 385041)) (node (lf 1499191) (lf 116559507521576) (lf 1499191) (lf 1499191)) (node (lf 69825498701855) (lf 119853613269064) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162395) (lf 8781587002582412951560) (lf 3162395) (lf 3162395))) (node (node (lf 84022336846697872777953286) (lf 1116976278525132824) (lf 8781650069469870669862) (lf 84022336846697872777953286)) (node (lf 125908377247941) (lf 139646433034284) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273252903) (lf 1008922871609426004) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457357) (lf 7674728317161321299980) (lf 3457357) (lf 3457357))) (node (node (lf 2080595991) (lf 92365822165020) (lf 2080595991) (lf 2080595991)) (node (lf 1679437) (lf 1026920777310076982) (lf 1679437) (lf 1679437)) (node (lf 62129856929895) (lf 9372026978707803340900) (lf 62129856929895) (lf 62129856929895)) (node (lf 3506553) (lf 7453367392674450538516) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221601413) (lf 1105992) (lf 7453223280784909303834) (lf 13221601413)) (node (lf 58827026571307) (lf 954855485616783400) (lf 58827026571307) (lf 58827026571307)) (node (lf 1531272257522401300) (lf 16643981370) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 25502367852) (lf 1044909887320227848) (lf 25502367852) (lf 25502367852))) (node (node (lf 1695879) (lf 1053925882802176024) (lf 8560054952304818077732) (lf 1695879)) (node (lf 450585) (lf 8412724196293774934056) (lf 450585) (lf 450585)) (node (lf 1144036915530023070) (lf 136347495743560) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3211559) (lf 7453151215494289850380) (lf 3211559) (lf 3211559))) (node (node (lf 18143619768329) (lf 8855355973274968883224) (lf 1044943972181000254) (lf 18143619768329)) (node (lf 12027736546106338197510) (lf 1053958868151468076) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129454227529) (lf 125358956118106) (lf 62129454227529) (lf 62129454227529)) (node (lf 3440987) (lf 675621312126959636) (lf 3440987) (lf 3440987))) (node (node (lf 1335331) (lf 954863182198259740) (lf 1335331) (lf 1335331)) (node (lf 112713499443340) (lf 8265096208204882935862) (lf 112713499443340) (lf 112713499443340)) (node (lf 140203773485263) (lf 738671711003901972) (lf 140203773485263) (lf 140203773485263)) (node (lf 83564762955783) (lf 8560262109091584475156) (lf 83564762955783) (lf 83564762955783)))) (node (node (node (lf 79791760533807327459983364) (lf 1117009265149542484) (lf 7305793443383040573466) (lf 79791760533807327459983364)) (node (lf 1351139264859242508) (lf 8264961092519480180776) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 53332287234073) (lf 1117021358502264890) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260675) (lf 8781397851398063046664) (lf 3260675) (lf 3260675))) (node (node (lf 14026940553) (lf 9371702677753190219800) (lf 8781587017975575740452) (lf 14026940553)) (node (lf 69823216705583) (lf 9150666016837537234984) (lf 69823216705583) (lf 69823216705583)) (node (lf 6913040483) (lf 13691043916) (lf 6913040483) (lf 6913040483)) (node (lf 3424565) (lf 693631312589963276) (lf 3424565) (lf 3424565))) (node (node (lf 119307280507029) (lf 131951596797976) (lf 8191291225207982391364) (lf 119307280507029)) (node (lf 48933703852101) (lf 1080987063388209196) (lf 48933703852101) (lf 48933703852101)) (node (lf 136355549880548) (lf 16643981414) (lf 136355549880548) (lf 136355549880548)) (node (lf 3506533) (lf 7969687075554907602964) (lf 3506533) (lf 3506533))) (node (node (lf 55528357437477) (lf 116553870278684) (lf 55528357437477) (lf 55528357437477)) (node (lf 16040730831) (lf 8412697182392592056374) (lf 16040730831) (lf 16040730831)) (node (lf 132507192074449) (lf 7305541231908302716936) (lf 132507192074449) (lf 132507192074449)) (node (lf 1026904287253135384) (lf 999881586956828694) (lf 1026904287253135384) (lf 1026904287253135384))))) (node (node (node (node (lf 1597573) (lf 1026913083346157608) (lf 7305793441184017317910) (lf 1597573)) (node (lf 6715398561535624495238) (lf 1117009263874179100) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 132506252353743) (lf 9372026953419035902006) (lf 132506252353743) (lf 132506252353743)) (node (lf 1728691) (lf 675614713043927048) (lf 1728691) (lf 1728691))) (node (node (lf 24740957888517) (lf 1144034160575987719) (lf 909818389160312864) (lf 24740957888517)) (node (lf 1974417) (lf 1080956277062434856) (lf 1974417) (lf 1974417)) (node (lf 12765696388194831515674) (lf 1080980466318344264) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260687) (lf 8781532959386884407304) (lf 3260687) (lf 3260687))) (node (node (lf 5704458261) (lf 8412535036313332006936) (lf 7453376409769309945894) (lf 5704458261)) (node (lf 8338874188302428700867) (lf 125351036928044) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474425541) (lf 9372062994310682837068) (lf 128108474425541) (lf 128108474425541)) (node (lf 3178821) (lf 8560027917512914272268) (lf 3178821) (lf 3178821))) (node (node (lf 18143888236565) (lf 9372026936926361485336) (lf 8781587038866296668234) (lf 18143888236565)) (node (lf 120410416455883) (lf 981884780365168694) (lf 120410416455883) (lf 120410416455883)) (node (lf 1071985919098699946) (lf 1144037459110969440) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3457393) (lf 7969741118750436147220) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1409392645) (lf 12214919222) (lf 738675003700281370) (lf 1409392645)) (node (lf 11342766245) (lf 1117018059967332380) (lf 11342766245) (lf 11342766245)) (node (lf 14698586323) (lf 981901273039798330) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988264484952) (lf 7674539163777948139528) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 647215) (lf 1117024658312331376) (lf 999913472794427424) (lf 647215)) (node (lf 34638307680295) (lf 9371900844932887904296) (lf 34638307680295) (lf 34638307680295)) (node (lf 123710025195727) (lf 1026943867054456904) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293467) (lf 8560289124092278980616) (lf 3293467) (lf 3293467))) (node (node (lf 87421443301523) (lf 1008889885857742872) (lf 7674728333653995716650) (lf 87421443301523)) (node (lf 1026937276964839618) (lf 1008918473160097836) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1908841) (lf 9150611997831264501844) (lf 1908841) (lf 1908841)) (node (lf 3244369) (lf 7674737324360576057356) (lf 3244369) (lf 3244369))) (node (node (lf 6375596055) (lf 1144006672784883740) (lf 6375596055) (lf 6375596055)) (node (lf 44535388872717) (lf 1116992771199664182) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574767) (lf 1117024657037197414) (lf 69826572574767) (lf 69826572574767)) (node (lf 3391869) (lf 7674737328758622568468) (lf 3391869) (lf 3391869)))) (node (node (node (lf 7231862348606289805445) (lf 125353654517832) (lf 7305658335394219212826) (lf 7231862348606289805445)) (node (lf 90068884478223274941366282) (lf 1026913080728453160) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307415701) (lf 1080983764853276730) (lf 119311307415701) (lf 119311307415701)) (node (lf 14093884496544902529086) (lf 7453223270889304653832) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7600842271574581133446) (lf 756688303235072024) (lf 1044925280483262500) (lf 7600842271574581133446)) (node (lf 991273) (lf 9150593959243499175976) (lf 991273) (lf 991273)) (node (lf 53332689952801) (lf 1144042956669141064) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326247) (lf 8559955859918876213260) (lf 3326247) (lf 3326247))) (node (node (lf 48929945346057) (lf 8265096191712208519192) (lf 999910174259494974) (lf 48929945346057)) (node (lf 13826056326) (lf 14630469676) (lf 13826056326) (lf 13826056326)) (node (lf 57731139051561) (lf 139652607492186) (lf 57731139051561) (lf 57731139051561)) (node (lf 3318163) (lf 8191029990041315360788) (lf 3318163) (lf 3318163))) (node (node (lf 11208532131) (lf 1053942375476805660) (lf 11208532131) (lf 11208532131)) (node (lf 5436465223) (lf 8855392018564662329398) (lf 5436465223) (lf 5436465223)) (node (lf 1080995317913600174) (lf 909811795379175450) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 83572212203544) (lf 693636808134836246) (lf 83572212203544) (lf 83572212203544)))) (node (node (node (lf 92918464454789) (lf 15033524320) (lf 7674737332057157451802) (lf 92918464454789)) (node (lf 7449468971) (lf 8855256902879259574312) (lf 7449468971) (lf 7449468971)) (node (lf 136904298930389) (lf 1144050653250650170) (lf 136904298930389) (lf 136904298930389)) (node (lf 3482023) (lf 8191120055436793167880) (lf 3482023) (lf 3482023))) (node (node (lf 1812111379) (lf 918817891967926296) (lf 8781650068370359042084) (lf 1812111379)) (node (lf 11732696719070564040734) (lf 918834384642424876) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 7181492323) (lf 8855419052257054507084) (lf 7181492323) (lf 7181492323)) (node (lf 3211577) (lf 7674539165976971395084) (lf 3211577) (lf 3211577))) (node (node (lf 118757524684948) (lf 981868288496320536) (lf 8781695121958818873412) (lf 118757524684948)) (node (lf 48933166948361) (lf 1080989262411497516) (lf 48933166948361) (lf 48933166948361)) (node (lf 136355549880488) (lf 136355548954736) (lf 136355549880488) (lf 136355549880488)) (node (lf 3424615) (lf 738671705165398036) (lf 3424615) (lf 3424615))) (node (node (lf 125905424130181) (lf 125351037042716) (lf 125905424130181) (lf 125905424130181)) (node (lf 14966972615) (lf 9371927874227233570870) (lf 14966972615) (lf 14966972615)) (node (lf 132507124957392) (lf 5534689829625983565832) (lf 132507124957392) (lf 132507124957392)) (node (lf 1080947482513244184) (lf 8191093041535610290198) (lf 1080947482513244184) (lf 1080947482513244184)))))))
set_option maxRecDepth 524288 in
private def p34509 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x62a35cc0910d9e1b2c3c987bb0dce1ae495c52e583724a34945d28b03994a360dc806505824a321adc021005e0d6a971c6bd04c14a262e6866a8d7b4a2435e47178ebe1c5a916c28100ca06e495286d924594b860db86dd857a1b7236cc6d90f561c4a801c2b90576400a399c7190e65480602792008107013404146b78f721ada96fc3f707a94b7607e8151026d4b6e04b81c525a14b66017801b06894b5e07a808780d2021a8f0c04f23c1490e0ef8204a3a7490c13051c98132472234fc05123a5125e24b91ca81831a7c06052a180ca4a8296ac0f50046007496752d381f20fcc06f52d181f20fd406f40a7a4a2029a967c24d010d020e0ba8082a59b024493952cb8e421a0a33ec061012619f495852c9a516074a963c06102da08c403a80050421495692a80c0a58b09ec91647318f761cc292bc099050e037a1d8c09b07611a6603080c10d321ee43418079000a082a25ec65b09791c8e060925702711a7606086990d3a1ee43d586830e4601dc0038350a58703c496043b581360ed2960c06d0512037a95fd27503a54af61fa84d6a5770b0436e52b984c2003c0c552b78b6e337a95ac037014d4ac61ee806106124ac2959c06125630dbc1a952af81821a7434380788d471a8c06052ad80c2055c09c52ab8b0e0e6a8eec4df23b94aa634c80c08417082c10952a780c208b401d8074a54b0ba417d525b80c200f41c08076a477137c20c46dd80c2496c3af86dd0422003c002923aa4b7018434586b324b5495692a82168e2b1e4c38a52a38bfa0a8291ec0c1247a074a950c101036e024417482c103164a3494fc6af0d754a763af86e8a5370a2c2f2529980d6071c0a346bf8372023c35f47298e321ca235fc2fb03161c5c3af86bea4a34944060529783c2080234dc69b01814776060841923ba1a6294ac28b0bfd4a4e93a81cca52301640ef8200a51f1a1c349528d820204da12ec2e904b91c263e08708a5171abc36652898f261b9a943c46909d94a16034804d01ea021a941c6e90ebe1a5a936c09501e249b233cc6790e814a0632b87af0f821efa340c6810e951d563e087548f631ecc3d846a18d4203023a2c7c10e89484610e82ca8f971f343e59210a4ff0fdc06f527d809a02224e6c0ef139949ee032869f0db603042e28218a487030492186e28dc31ee437051ff809e47fa93cc1dd0a72086293bc7ab0db149d636686878f561a1a939c0630182495c09e47078f9a1c1a348c7bb0d21472e309865723961e92938c65723961f2a937d1bb0edd48ce30992330edd49b602a80aaa4d71eec3715255a4aa1b62930c06524c149a60d781a101820294928c6990f721a3a4e6c095009602aa36ac9cd03f628ea33ec7290cf3030433e86a28ce31b5436e86710cf21a0c3939250a4cf1a740605251a4a201e2932c7ab0e45498e36e875f0e4d49860ee8212a4bf0c241ab525d8202494a92dc075000604da8efc04f23bd496604d83f101bd494e92980c08d5f1eac35752578d5e49563d5869ca4a71a7c8fa8136a4a3001c1a95229812a48a2355c7b90d55493e031803b01d2055c915c075018248ac341524d8f261af291bd2370da9492e0db8136810b01a404252498f721b52923c069010549163dd86b88e431ee439052438f761a6a920c6c9039d48fe0e680c1247b48ac3644199812e0662358c6b10f261b6a91dc13700ea48e635592378f721a0a91ac6cb0d4f1eec35352338f9a1e928f5c09b23d548c633c86dca45f1f3c3c4c7c10f11082e36e80c10cf21a82101c203003a082a0cec097033948b60ee8210833b04340ce522b8f721a62914c0530155022603480888f3f17bc33fc67f0f3d489e25884eea37b46f431f5225803e00c4100522380a24752910c0970339481e23a84110ac2481a0f4c1e903d61882340c6810f6d487e0e584e4a43b189c2a7863ea43706240d352118c4a484237ac7c10de9486606e84d4a42f18cc323521583ca00ca330c62d0cc1484e27187450f821d92908c64d0cc11e9e3d386128e8f1ecc3a3520f8c62199a3a9c7cd0ea5483633786208def1ecc37b520b853e1c7e14b80de8cdf00b4017850c887b0cdc1e8432f886e10f419780150e3e1ee43375209874e0f423ccc64d0cba17b43e587cd0f31481e31f843389c61ec43d98766885310a40658432a40b006c0178340a4070784131520180d203d41238082a3ff01a41258088a3b30c548ec51fd820a04a28fdd1fb1d620db475251fba3f23ad41b88ea28e1f1ee438751f987060dac75451f78e4a47d63c986b0a3e7034406b8032a3e316a48f7c51d23db195c3b987b30f8507960f181e50c410d6603783f906b147ae1fd83b4a3d318c4266436180de0d828f3c5ff0516100c06f475b8f721d6a8f2c6310c8d478e1fa8430a3c301a407a8247010d477e034824b010d47763dc873aa3b70a2c2f151d981360fe41d651d181360c3c8e851d787e61346037830d06b5133626880db0999475603480f7010d474e03480f7010947461e483f10759473e1f98358a39b126432b875323971f343de51c9851e099a8e3c1e704c547163d787718f821dc28e1c6510b6609c48e0c6570dde1e843e251bf8ca20e5424f51bd8f5a46ee3e687caa37312143234197822a065a8dbc441088600ca8dac1e7051a089a8d9c5ab078146c65d8847517cd46be20684111a0d) (ReplayFast.packedGroup 6 0x6943dd80fd0d5a1acc8fa86770d221a9c935923101824b740528123043209b419184390a020d3c18587a4831f0b044e68efd209606cc13d809100ca01340c79057240205ec84486970466422c97687b9210e41f427083df24791a5e96284b38db6097e8fa813a831f09ec0ee826b04be1b9493b91052589040e388827b03ba02440328e5f20c23fc49278dcd1d12393c17487c90d2e1ae4130810304da073c373926b249a1a6c3d484b3031d493e13d9283249e478486d524f84f64a0c0ee92b32542493c998817524024cf484c4ff1813a09ec0ee81a10dd2393c853804d05d2098437286af251a3fc4973817502514cfe14585f905414cc699e8f8aa49f4cf47f851058452021a865c2b92589397e72f8710a0c306e40d790a69cbf09ec0ee8e5f1e623c9617481b90572493a72fd26d139a397c744822b25c51c469988e6d21963c94071910520c2442c13e82e9267e1c4484f533fa196418479281a1213d4cbe2fe8430a1974cc4736932f24da08dc865532fa66239b4830909f26824cfc01d932ea67f06bc94946e185d209f435b86e1267e003c130534181e2067c9148f9ca67f0ba40dc818aa67b09f41748710a67703d40258086a6634184882909f139a3c9499880e5034206bc99cc04104d6028c34ac6950d9e073299bd00325dd1c460d78710a66b03d404253338b9e037a998d1e121954cbe93690caa65b04140a6532b80ba0d02994c02b06c14c9e0278086a64b4b1c1a2532380360212990c03703424a4a98fd30b05d94c764e68f2ca6370ffc268531987fe0d7a98bc5030b391a4e3548692a62b0af492586b1042d4c4e0ba8084a3fb05d48fe5311870a138403e9275039d4c3e1ff8360a50709ac941530d854e0bb2985c7070f514c260188342a60f00b4104529f82724a7c0c653058b3a140c28582088d7b062c35e8260a607079410453018d0e01e297fc40109a149e693c86e4a5fb053c97952fb860a0d4a97cc10502894bde20080dea5eb0af496286b124954bce0258084a5e31d4c24c52dd8146001412f44b38ea612cc24c52d3835e067c01c9292a59f03cc1e780aca50701040ed80a32506097a963c3130622188295cc0752472492a95ad2710cb94ace0d18618a55b1efc3b584e2a55704140a352a98e721efa93dc04f010949e693b92c4a4d3055c925526381e602aa927d24f04c1186607f87c885930b2430c82d0a4bf498c1a952558c7a0b92927c6e70e2a0bea34bc27d0d2d029e04680a684170194105523b80ca49528fdc28324f510ee0729268865f10ec19751f9809a02128d9c0e9258d19f61f2867c8ce3019c33847cd8362493a3e4c27d25710976048825c8f8f0f8491d47c581264aaa25ec3ef09791f0e03392788f830f9c92f47bd8a7e47ea3ddc1b125b91ee603792ce8f6701bc96947ab83624ab23d3c3df25651e8604692b48cc319343304797870a47e203cc06100f101d6030807480f7018403d407780c201da03ec06100f91636327858c8b1f193c2c7458b8c9e162a2c4c64f0b111276328849c8933194424c418b811e062a108c0650421097e048825e831b023c0c64191811e06421a9c06706a5028e04680a28733024c1cc435180ce0d421abc06706ad0d560338354831f023c0c7421580ca085210cc0650431084e0328212842f019410b413d80c604f209cc063027104ee031813a826f018c09b439781260e5a052c08d014902a604680a88f2b103c8d94261812209821cdc09307351976326865c85db194c176449f8ca2127a24dc65109350bc632982f085df194c177465f8c9a197a041c06b01051e4e3d987a68eff1ecc3bf47738f661dca3b6c7c10f791cd63e087348ceb1eac33a474f8f561d3a380c7ab0e011aa63d586a88e5f1ee4954471b8f721cba37dc71b0df51bc638d86f08d8f1c6c363476b8eda1daa3a5c76d0e951ce63b687388d8b1db4362430b8f420c2a3c6c7a10f191e063d087808e6f1e8439b472d8f421cb23bac7a10ee919ee3e6867a8f0f1f343c3477b8f9a1dea38cc7190f2d1e1638c87848ec31c643b047418e321d023afc75f0f291e0e3af87828e0b1d7c382475d8f261d723a8c7930ea11c0e3c987028d9f1e4c36746738f7619ca32bc7c90cad1efe3e386568f7b1efc32b47a98f7a195a3d2c7c50cad1c763e186568c271ea4309467b8f4a184a185c71d0615005633d80148cef19dc00a46758cea0052339c67300294a4e074806125254bbe17481b904fa0bea962c0652589492e08080632495480e04c9202a39f01bc8e743ad81360eb2058c0950161087e036821e875f026c1d743b381360eca113c06d044d088e0368222844301b4110422580da0892131c09904c5099604c826484cf026413351c78132471a134c09904d105160358144829701ac0a5414d80d60532045c069011502b604a80ac815f0254057414980d605220a3c06b028d065e04b8196832b025c0ca419b812e066a1aec06f06b90d7e037835e86b30c541ac52ed81ee477a8dac06d23694bae02580ef01094ba6282831ea5274a4c03a52a58a1200ca377c7a10ddd1c4635c81cc8157025405546e3811e077417482610dc61eec38881b905724a92973c0fb020a4ae4374c6e90342067c76b46e99e22068c7c5469781220ba413086e90ebe1a5c95c800301454b8e15c922ca57302440dc82e925c6)) (q (ReplayFast.packedGroup 6 0x90c150519d84b216e489e5183885a13ba8c0c2bb200d458e27b8516a2c314f43bd876e8fab1dac3ea4f3d8c663cf2099c107032904b6099801b0259457e30d8526a2bb10fc230515b851e480a8a4c47f21c544ee28a83498ee61e2a19fc33f003e0d221e5c3cb0851442e3d2867f0be944161878340a1d712d427250e3887e118a86dc7450ee214543068450a1a710fc23250cb887e42e619b8464a163470413a50a78f4a1e342c750a38c3614a4293805d06220d0284fc3a70959423619b852ca1131084279508788a641f63a587bea0e3140c2cb5069874e129a830c6c50f7d415e3b284e2a0970c8423050158a0e00ca807c6c70351400e20785ab07853fc6283850500653fa621f84a69f5b109c2774fa78baa037a7cec12103513e5e30b86689ee71e343d24f458226065279ec56f0c893cd62b88f318a0614a2792c7a9054e1c1c1784f11a50218fa77ec2a705e11ae635c9003057a442a744c3f5084e037a73dc437093d39b6032872724ca48c4933800b0425397e00d82009c9f015c056430185d20c0271ec3b1076a0c3c1ec4ddf86120dd46e6c35313734b2c03c47c180c61f048fb813c900300f41b483530f774b2c03b46e59e8a14e479e46e3809602b2368c28b0bf60fdc2ef46b9a0064052251c1c3021a06520cbc4a3032d1ab612492a28c330aec09b418f81ea01440c740b3832a066408a84a68107020c05986191cf605b485146a7854203742164619829e03d4851816523f23e9a059c0b30dc6186407486a72095186637180e10106053c30c8e3d209603949798efc8c331b8c05980830d5a186437180e10106053c8fc46ad829e1b9490080e1029e021402586ad0da2039435c46e381061b8c3dd816d20951eee04180b30dc605b4353c6a7214d1c4628592a48dd31ba41f083eb23011ba68ce83df23051b9e28686208d4f08c435346e381661b8c30c8e3c8dcb393c0b28e108dc703d40598083029e47e437146a784f61a9a371c6e3209605947b946e3829e480407a827b25fa1ba436892831f2e059484c46d19dae0594788461984f6077430c40b3810602cc736816d213d0c6618c83170c4102ce041814f01ea47e40594103812209f417491d28167020c7ce8165213d020e0818083016639ec07490a28d7b48dc10940b38106040c85180e52639020e081808301d2412c081808301c603a4788810301c248a4059434ba58e0d02059c103010603ac074871103ba02cc05b8065214e3e2c85c82e901fe00e413086e50d0e49dc33a926d06064264116807b24c20d2c8e790b08107040c0418e3d139a3bf4072904a8d730acc84c46b78f261d5c24c418f849a021a041c1030e22063c35c86b7010637e40728e4e8d73063c38881dd020602dc30c805301c2020c88292f526264052041c1dd016e038417482610dca1b9c93b8715219608a404193368c333c94744418f8e22077408180b7031e18643718fad23c20acc86d46b79e62039485346ad9f16039476b46a783ba1ab230cce890c3238420c7c6a70dd249b435b819f031d1ade1158f968d4f077435386ad85d20ae493c82608d4f3eb40cf90a68d37174c3324217835e4c82081c217020641a4388913b050206e411882b90d2e1a6c796803700ea1a0c34286b724921a44108800f0d4e028c0c691c301491a9e0d090a28d370a0411882b90d361a5e0ec92a7246e0842280c6150c890c2e2008360842f040c73d8711042e08ac3534217820639ec388869702061c44834913b042e0c2c8699201048e3cb415c80f521460684972900f0a02050c4d2430b85720a040ec82110db647d4946900f01ea0acc1858fa6842f040c796871120d20a2c8a4913b057206e4140808f00ca428c0d081cd0d9a1b4436492770e2e1cbc10b85c505fd1a5e34b8e7a8d4f47848694697a27603d483486970d3749b4869469780960ae414081d904221b6c8fa928d201e0acc9898fa68d1f009c0a6440981e248a20e7c0f10155040e08181cf0e22102483882311dfa00dc03a86832492432a204d071046203c415c92c524621a2c03a80350155073e081871104f6024403281cf01e203e483084091e62429c8ad8037034208c497a92d3262201d480a8fad22ba1a0c082817725321cbc1f0915e8813418413d81dd05d209841188696839f040c388823120c21c44081827b03ba0244032868f0d2e09841748f31006e01d434186850d12492439786910d9e49841ed90a7034202940e783b709b210248ad842f0bf617f48b1853522c11a5e13d809100ca1b94935868724ee1a6c03a807d24c20f6c01e8037069a3cd42688f3c8d1f1c44081868f214e4b4c9148fac8d1f09ec0ee809100ca0ba413086e524d649b434392770d364a9c03a807d24c20f6c01e834d21c6134487546778bae1992280c069048e200406f89b90542173c2cd44398d5649021a7c019010d0c8e281852686170134989418f84564262081c71104f607740488065020603d407880f91c7a3a247278df920c23ab417481a10d721af413086e1039e000c935868f0d36102405241038e2209ec0ee809100ca040c8388e3d209606cc4e68efd031e3fa418582b9039a1b3436886c90d9e49dc38b872f258a0bfc1ed82330cb247ec845908d0bf2476a185c1a51ee601348fe418f939a3bf482581b31bbe09ec0ee809100ca0b040c78f73007e) (q (ReplayFast.packedGroup 6 0x4c5c8ad8596a01b0e9c1eb4ffd8e721dda7f6c5290a4e01748824fdf8b6602847c2c7a50e6e0f1a797c5a90b7213e489d85889dc74aa43ca48a78b6e13fc2c4487b8902438a424c0570161210e287857a90831dcc3ce46bd8906191a347c6bd00f1020e4248841010621ec419880b26fe1a3c4218189114e191c77b8ee304b2222a771c099012e417415c9066914f009c00c847f090a04ac9ac4843a6fe1a3c42188a704b2222c77b864708fe3b8a77bc09b01324dba771c02700321214095868f1f09210e17a88431dc63e0c44c48438fda11fc8f288429dc74dfc01580270892418a453d37f0d1e026488182bd201921ee041884126e2034406780991072205443d9361117e229c44e87ed1f064de446185e1233a22ea453c83926c222fc2d688150552062445393631175229e9b088390136006404c8029012e4c5c4588867116a15dc2a2820903f6416a43dc68f019e026c04a80990052025c43780a110f6096445d9317114e22740c4822726e9229e458886f012a00ac00c87ed1f0621dc1a388c3065a0bd4797487b8d1e025404c8ee705763caa041d37101062104154887b114e1fb444e8839102a21bc3478095012e02840c48ee305763bda453c0d10186026c04a8099114e22ec2cd83d51e4717ec21848a79072169c12c87ed113a4c2c0c4881490f74dc4041883910820aa4329868f10ee3ff443d88bf0b5a3c8c45d88bf114e0344061843101323f7c20888669fc718bc27f91ca9e47026c04c859d09ea472c31788b490f74dc40418f23114e210434788771ffa20e4067809b013200a4433846b0536087c43d9317117640447f18fed11860aa432987490e861e3433d90c90c46199a43dc82910ce21dc41c802b003200a44588345040a0ca443d50c98b6a09642d38fe30b15404604d809508a20c841eb4ffd8136025c21a8437095a22727f6c2a905ea4112791d371010620e4420868f1e453f8e27f88b490f707dc43d4fdf8552096482282bb20213c8e4378877114e034406780c3012a00ac00c80990052219c1a0842b08160c94791913f1e6e087c135823f21c93c8e20583251dd7446415e902290f73ff415e90c890d707dc28e408381064dfc420868f10d61fb443d880a90d7202c041937f10821a3c435887b81a2033404b887b099e3fb2435d37f0d1e0254015801926f620cc439864510b24da443580a1064a0d0477582bd1e45020e04d8097096212ac420868f22223f8c43d937f0c8e026c04b8099010612547ef809526ea1914258802b003220cc43f880b1116028425a931710d622641a2866527020f4a7efc0c30032025c241887f10161fc404281cb1fbe0af48204fe390f620cc9bf8099012e0964405818920ba0af47f1458f8b4a163a9c2c40d0bd94e0e27b91caa22318c443d887f096a2262777d1111dde0ee4775511187760ef4811501ba0360af48885063804e00647c281310252120c3258183031e11827efcfdf02da38727f6c1891fda0af4831538181a2030c2fb8430a6ff033c0148226a6fb103c956536981360254015801926d20344061809b012a15bc9a5537b81a2033404d80970c2e18c426a84ae89cb493c27253798136026498b8095005600649b4519d85ea46729bbc5b50cd54dd677182bd1de5184e30993738e961142407c09b0132169c2d88811262e203a9b8c2d910814dbe30a859ca6db133c335536b8b6a199a9b4c34507ad3e167848f8505d24d6237cc7750df14d9e0fd8ef0a6cb3dfc0d08ecaa01f403c32b5359812a025c9ac8f84a6c7096498553618136025421083d4a6bb13e428b504384b23c227c1c09b012e13042554f098132410c78481a103463e0a784d043012a0264767819f1e11202621b84528fdb026c04b935c8fb31f6408d81210fd91f663ec811f10113d467a88ec503423d4a2c7c4f904b20e542c7535f8df61d329aec43f09594d669ac82c11ea23f7c0d28ee2a6b700dc03a5359812a025c8208f69034a3bca9abc7a50cfe17b2985c65326160bc29aac5a704b20bc42c5870d8f1a1c329a9c79f0f494d463d287750a29410e04a8099012e3bd482181a51ed522863c6858a9087228417a88429bbf0f946ef4f739ee6162a938d2710cbd4cf63d2867f0be14cde98f88b90b5a20d298fc5a10b4e20da822c653263d22b645685a90b4622e2456c8ad0b4222ba7c2c095012e3c2e82293371f0a068c7855045a67a41129a7c5ab0f7d4d36382868aa69710c41ea5349896a126a340c68108a53bfe0d2819f1dfd4d1e04d809507a94d1683e8450a68718fc3d793418ee21db430385168d1f0334347533d9eda069477b5337833e06847684f1583463c52998c28d03ce088291cd239026d4c8614481df047e0882552cab9154a0c9c549531f8b4e096498f531d83da07bc310531383be0904110531187d20c2429c8356a5fb0a040e09266a5e7136c25d52e78c56197a972c40106bd4b762fe83f308594b2e1439202a567156c2aa8cd4a54b16a48b152a18a92153c2a18ccc8f971f2c3d6528d89f2146a42ec32d064a2172941c3bb07723b4a940c67f0f691eee3dd835082bf3b6c0af8ec4802b1ccc00a49b987be0dbc4dc8354a4f306dc080818aa49f1dac3df52418b0e171a391c0630e4548de02e8032a3fb0fb42998352a3f7037406591f78442007404351d3838604340a651c38512) (ReplayFast.packedGroup 6 0x458627b92a50b7645829d9c6150c3609140f493a9851208829a6c05701554cbe0288084a57703d49d95261803e0d82927c5af0a2946a629c93a8a26f10dc228512fa49e139a88dc493099d412625292209e0306940cf8f00a07b06fc09c503ba0760dec1c0918ca07745ac1c39170a06b06f440b502b834a03940525025807e068c09146bb82461aa435d501781a600840ca456d807e03942b64fb58a4e3c3e30d84649c97392c72883631c993bee1b18e2c908b0db44224679a50217ca20bc679082d3ab62dd853a9d3f4a3c9534e3586e60dbc1ba91a49c4707741054e1f8df214726f8c27b24c11a5e11686968c8718c43214def82b606c40e94dcd9d5a0ef46fd4885a1560dbc856486ba17e0dbc85a485d90ba0e141c3919290bb46241c4918c90ab1494702484586ce3a5a41ec4f90b46145a21dc08f087520c627b8514902f0a0495d4805806e48aa2b6c1a50ad91fe63fc904903463c3a3fcc1a5033e3bea3fac6250cb91fae1d385968fbb0c241cb46938d26380c6f681a11c011a4e3498df1034638d2349c1a5033e37ba345c1fb0b6214722b6c0a50d26048a107c2b30a31001600980051b9903563188644818b083c42280c509061fba062c20f018a18e43ee910d0c8a185431882d11c3e1fd4430883d276e1fac07580d50bce387c0368025002e0f7c3fc8805226a08f403e868b0d1a1e0c3a0856d082a143c1db8346900b03540358537207a08c415e829b102d1fe68be853722351fd670f832110aa218441e80d5276e179c1ef87eb01d600f403b868d0e821054293885c8fd701b403490171ce51f7642b87dd0ade1fac06247f38b6221aa3eec88110ae1f7408b853f10e22114234832908ae1d243ba888509ee14542d888308fbb1f740628025002e215c71183450ade1fae43e841111191f7603580690fd605f410780c50fe61f7411887f48fe715d43f987e68feb0314037806d004a005c3f3836f06f61fcc88b856f06891fae3f58855024220123f5c20f018a01bc0368069004a005c7da87eb0fe615bc3fc83450fea0ca47498e690a7217e474f4fb580d601a40be4e2380de388c724c36f06f63ed2711c06f00d2383670783631c1921d60358069226d1ffe0358f532049083e9da8845018a01bc035902b041e1ffc1b7837b02d205747ac845f203d083e036806b00d2083c71181591c91083e42b8875018a21f4208888d0aea083a815c845029e122280bc06b00d238c475f82bd202d21d643a88569c3f01bc0348e1f232a0e1c7534875818a01a432282d110ea387e1b7836d1d7d21d6037806b00d23a9c0ae902a8fff0b5c41e47f38fe610443ff4845908a0314037806d00d601a48d48eb9207644cc8c882bd06de485c41e4845818a46a43238633107e215c1b593b690030c14400420f903620fc107888485a3035c0698e1e818b0b44036806b00d246a40628e311ce60af490b883e818b0b4432382d12352035c06286330c62192c897881b0aea10c443a9035108944be06b80c500da08c4997912ea353035c06986471c3f18c426a476382c2387a168c0d701a60b4426a8762a26f3d4c89b8165232f05646ff513780d63d4c03491259c3e054c70150e78042005c0954f5382da05a40ae8f529fef0864358813c8ec71d8c035902502ba05b47fb502580d601a471881591ca9405e29b884481ab035c06a806f00da178c455c821226a44942999136904320848ca8535232d208629b853923591d8e410876305a2035c069806d09aa21d445585fd225d22ae3b182d11042034c06b84d510ea15d42fe80691d6608c440d487581ae0354062806f00da10c42f1912f231614e48d448218ff21d8c168863901ae034c062806f00da01a4012801709061354812882108623acc897918b0462405c1a29177007a0da4172934d00f520860128017004615d42b7882110c221d445583450652081c0fc90e6a04b035c062806d00d6009400b9035086215bc430887511560d14194911b057a409281ac06d00d640d23b1d10d107e034c16880d709aa4edc23486450c46034c06b84d500da225443e888509c61d8c8dd865d0a7214cc89a53b780de01b4035902b057a4492886c6330c890b46318864501ae031499782d0a0af432482b50178ae62082168c63100da01ac168883f00da405c15d82bd2219405e036806b200a0ae480b5035a25e0af481a53b580da01ac16453b3849a022a9d8c01d043d001e344872506de0d4400380768dbb057436e53af8ce2084a9d6c61b0c3e07c29d5c1d927530a0c10953a788264c06980873ea74b014404451f3a3e60d829d1c3cd27430c3c1d6523f836648fa9cfc6350ccd4e7624a8190a73706dc080813ca73306f407e81530c314e5e18e8620a72b00740945393818a030c187805b00654e4613d8218a71f016c1a1529f836e04040cf8151253d4e3619e80590a594e2e1fe8591063a0eba9c4c6271ae94e1e0c3838d09554e063d2878d0b111d663c68758a6ff38f41ea537b83124d529bac7870de54dc621184ee94334dbc469811f14314dbe08d812112c14da60358147004e037a9b1c06d044200a406f535991f20284464530b8f5e1dc428a52a98c4e18fa888c5af22214676194915b89f2145289fc6350cd14446193855b0a294416312863ea19316a4235855720c70ca486d444d8c1a113428d50118a06)))) (q (q (ReplayFast.packedGroup 6 0xeca5a2c5ab0b5a2d125becdaf0b5a16a45be4daf9b5e16c45c554ef8c4e3c42a76c6511e2153ae23a8caca99707eca6554e9896a355aa73d1ed22b54a6e94d85fea9cb07ec0fc8a5ca9c71bdc30782b4a90712d46b3513b89f2520c2a1913aa9c30b8448f54df85b20b7c53c54dd8ae2149aa6dc40b09c547162ad84750a2e471431f54d983f6296aa6bc4691e21535606d9220a9a70e0c1be837122d5532e38e86f70ee60ad4a65851aa9a30b7c527538f887e4e3aa67c2d91791533628381fd0a514e3e23090e3061e4e3aa65c321022e1192a64c2b90f161dfc29e54c7887e531602e94c380b21192a60d47f076510ce2199104a45f520c91794b4a97f16c43b65373a6e61ddaa5ec4371ab952ee29f80d4a9730cb41948c8a88a7047c22954b788d60ca422854b58b8218ac32e54b3886e4d12a58c2d9160d52be16c8b04a95b0cb486d54ab85be29a2a54c2d915f9529e0fd9460a8c74a54a3154a58ee6458a3c1c7830e4d51bea378776a94707e45344223803a088a1e2c64f0789528631982caa93f15bc06a464388d2190a280c5010a4d527694d9486a02b14bc294833b2029526e30b8644a93307cc2945431a8620ad2a4bc42109dd52563199484a92710842ff4295853a0a5406f54918c621992a47c57501a952360fd8b02a9170b645f153e98ee64fa428b53cb80aa02c21e2c32d0b4a1efc38e90a70e721dcc1e2826b27954e5e18d9396a9131e943c69482a90f15bc2ff54858aea19125a0c5a3168151fe018801f28fd520e27f85c10b11520605083c49a17342c2d885af1689342e5be85b31a152d062d385a5168151fe18e830f0a5a149c2b88200a8fb0d04296547b8df20ad2a3ac7770ef21bec3a59475056951e62a192a8a8ef0fc427754758c221152a39c5a50b46343aa38d1c5220951be3a58456a8db101c2754f939efa3e4c0d08ee0a8d70fc41d7546988de32b283ed07d08ad519e0909086a8cb0c541fc83aea8c70ff42f254618c9e13e42d1945fa3da145a9c0c64f09f2168c9c0545d87920fc42308441087e0ed2a2dc3f1086151662b3854f15c5515e1f884eaa8ab06244ff4a7f85b20b7c53f4a7d85b20b7c53e5453876a0fc41ec512f839644baa28cde923e1513e16c8c10a89b00bc00f812ea89700b49105449882215942f6544788ae1144159844ca88b0c741da544388aa51063a58776a87f18d4165543d863a0c3c293543b85b22f7aa1cc549255150de2368d64a86b158431f54338642149a0cec1c3033950c63088452a85f15542f7542d89ee15042d49350a857104489754298f3617b26a4c62b0b7619726a1cd490b76350aa13c5b90b823352a12c5b90b823512a11c4b51a415086090811f11b91ef623a8c928f2f1ef43cb541f8652436c3d7541d8dee1d5aa0dd3dd0305506617082df11e1505e2db8d4699b715bc294485d90ba336aa0aca4b0242353aa09c7930f154b9e2dd92e6a8230b64600540f8a6e46f2a06c64d0eda1ebc882540b8b4236d2a04c46b08da333aa03c7af0c7d50160908a4691c30b6417082df11c1500e3188668a80311ac2368cb0a7ff4f1c52550a78c9e168c27c90a69e4b194c792500f8242403a9fecdc50b5236c29d3c0eb274d4f4e0e3814c820706e408152e184624b8221cc0e908714ede0b693b6a2c315048b04ead8c563ab2003c0eb000d1b7611886dca5fb019497e52f387c24bca4dcc0eb13711f060df87c0860309f4180467d81d619f29e5c5a327a54e7620393caa04b03fc812484586ea21120ddc1bb273946762d1919ca7f706fc09e52b38a864aca96ec0f925b91ab607c86ac8c3306f430c52d382c64b4a12ec27d04b91f1e07687c6897b070425e47c384fe1f0a102c05d04090e5e1ee8396a77b0a249de44d3838a134a824c1c5209140ae01f902aa51b168c94648a78b42229a8e1c0f523854a962a092a48f7303d43dc47a181c61e820cbc1c5032d471e14691c6a7f30ec41d7843f061e11929fbc539275d4fd604780911df94fce201828f01bd4fc620784e2a7df19343d253ed8ca61e929f5c1fb04e94fa629f8644a7cf1e6c2f753e58a8e07dc2d89162a7c70a24112469d8d3a000400687baa7c316a428a53df82ae205a33cc6790c7d4f760a5932d03094f6e07980aea7b30ff414785950bbd4ebe00293aea7af07641158210a72307749c853d580b204c29e9c32d2519413e82793d30b5616a468553d3a09e36bc2d78d16a09f16842d285a31a193c565ab85ad1a913c067808f15209d4f467a98e2f02a638529e7c16b1bfd4f362ab854b0ac236aa9e5c36f20754ade42e92b719b121762dd85b919a515362a685490ac62a6a2a6caa10a9a335a3dec85d0f791e5e42e8eb50f2e3aea71acc99024227fa42ece3510b94f2619683291521345666c83271a294f1e2a085570aaa335a950cccf25423322259c4b304214a2e0ac81010342039494546e383b20a0410840ef81de1b8a9e2c06500ce417a102c2490a4a078410253c3887e12a29e0c1c5026546f631291bd0cb94ce649482d913410e5e18383b9072d02ee05d80b703424ce2934c281057248ea21cc1b702ae10e493453bf82da03a403a53bd848a0892945c1b125161862269c3fb094a134a9ddc509074a165a9dcd3b903ea07e44e553b9934607ec4da53b783664a4a2eec1df044d176e2ed80dd0bb9) (ReplayFast.packedGroup 6 0x3462b26c5a10b4a346a3e5c7cb2209592e17082df11d1198625a86608bc3036406d85e0ac93025404d83d6ac8f025c04d84acac8b0cdc29356438a0a0cd429356418286060ab1fc52f0a5214141a0563d859208fcb1dc5292c731874b1bc615059958d6239846f127956f631295bcaa6710dc22a4bd797ae54cab19c43f08864882b18c221059158bea418d5cac5b141ca3e5045a08a35f2913c407244d58ae12c8270a45f2bbc9178af4a6eb4dd42c55235a46a048a63cc6530c9e31e2631c6510ca6318ab14c33508821192a25d44b04c5586e04d961a95e3159c2a78af0ac4f0a1c1335625a8fe0ebab11c28705161662b10c28704c555860639560ac3f070c0a355f98a0614a4afc961d80ba149aab3c1e104d1078e30e81e32acd397e0168e5eac370c3c019561987661414187852ca8fb0074018947cac2f03f409c48f785be0b8447b431b86360eb2b0ac1110299582e23286170c3e46dc0ef82ca97af2f5c23a960a955316cc55455a5818e5692b09c5b50b311afe13e86bea803500425646bf85d21afaaffd5ff1729584628190710b3a0784afe560faa9212b2b06d5871ab9582e5d78bb508da2efab04c551165d2ad62d98ab499b333642a88aa2ac0f1e1c2c55605a7a605f2a91c2692bfa41c2a90d5232a41580e0888620ac032afc89b8ad4abff372412c8c7eabfb16742e88262abf72cac2368b24abf3140c2ce92970a5157ce15595f2a59f015c96755f7966a2de42358b5aabeb071c0c155f3855a00caaf8c3f5085557be1488220abdb57b449d8479192d57b6239846d127d508ea118d22abd7187c1655533aa662f82af4cc170c7d579e2378c24aaef55dc4b74ac1896a2b02af2c2af0c411a76033869cabc718dc3104d1d88163472af0c6332bbd0426084810b0c41577e15682caabbb0a9c1528ba0abb7071c16455d983ba040aaebc447095157563138d78aba71044a868c84aba316e43cc4e3d8516199a4b2d33f241d11c6696897908e232c21cec3d51c7a0e748f5494592ca11bc239894492cb327423d8964ab9f11bc23d895aab9b2c9c23d8902a8d32d342378b269a5351a469455cb886e56a2713d0231c4e0dbc80f55c985aa571e16b88f4ab8b0b645d655c38c4a3602ae0c1fb161956fe30b8460ab7b18ac6bb55bb83f62e22adcc1fb03f2299aadbc3dd082d56d6186835cab6713e42c455b18a8a36faad7c4371ab556b6326864f1a99568619695a0ab5707ec5c854298ee250a2ad4d55b0f51569e24684ec9b1f15146c7535d89f207ec152935cab4b032c26b55a3a4664a92ad0c329191d5676196959cab3f1314335559d86523212acdc4371699561e21b8d2ca37f15042db95868847108c20d80de8eb31d648df54e185b25382accc11708c54a360fd947b25191afe07f86beab2f16243ac849caa33193ca8c559586621192ac9c475164d5646308849aab17045cac5558f8a86458aac6c4692b170c8423355898b62168c5c655878b624d4a675c4b119d5561616c8beca94707eca515583865a0ca464652f1a5e21dba9aec67b0ede4d72ac0c7732549190e29f8642aaff2f9416b896ca9b307e4a6c557d85ae260282bc46b20ad2df65be957b8b42169c2d18b7eaaf312d46ad5577896a25b2abac4f90b15539e32794e69b2319443278d90a0af104482b50c9a19250a2450c7a509f22282ab9d20f0806500aab8c7590b114bde03792f6aadf00c4224556d872a0f02685c1fb164d2d065a08d0aaad70cb489b94410a3955a620683c0aacf149cab2c05d0401558e06584d4aac3036c215555f8b6a12c4a48536d81ba0a3c9b6555d8f46138a217c0db085d556e3a9849aaab31224325555797ca0b5456047a38ed61e8aaaac40f0816327aaa9c4b12805554625885890b6a5242aa7c395114d55363158caaa937526c256554b8c9a193c6e4554987f60ebaaa3c2d917a55516a809281287133ae2da866496af33ac2d985a516ad33ae67585a71671550e2dc85ecaa8300740188340a69318149a24d958c9e3652681c43726912dd65ba85a50b4e2cfa5bacd030b662dd2a9fc57103fe14baa9ec46d08de11cc49f4f159e2a16842d38b58aa7716b478855398a0e07f4296465f8c5a197aa9bc2d9175d54d6208910aaa6730242358bbeaa5f0b6453b4bd797ae11bc5da540187f613529a5c0950136030c068934a8f7b54bca0087bd1a5954c6a9794012a4634b2a97cd231ace11bc6534c178c4a18a43138c16aa5b051c164552b87f60ff4a48552989fe16dc2c555278c523c42a92c5b92379548e23c8475127954864b7847b194d547e06584ceaa3b0a0434b4d938ca2193c6c95453a8a60f5aa8dc3d701e610c2a8cc7a90ea646faa8bc3372a2b0c3c1d755138b721fd2a7ec2d929f95446241864aa9e753cc2d385a11725543e170890ea6730b8499c4b45968a16942d385a1168d4976031925caa1b103c2058cbaaa171c3c36454f5a9ea169c2d08b90aa1354242d285a7169154265c685b31a31541e2d385a11619541616c8bfaaa0711a423355018b7615242f64bd585b22f52a7fc1e5040153f6170891c9b2b19343288d94a9f711d42b0940ca9671944a5954f9881e02841e154f7863a149aa7acdc50b5a2e32a79cdc70b5a2e3a6e8c0a11ba1345e2b980d4971707ec8f74b45968a345c2d98b8aa9e307ec28d4daf861e)) (q (ReplayFast.packedGroup 6 0x171600881a503420394040895919fa118c234847f1dca108419b85c51ff217a447e8941200f07ecb0b50018b5a16a45964ff98bd2251a772c1a503423b927a8c0c701b610b2772c5e91bdf24e405088fc99fb03940408959034a068404e84d908b2110c27681971c023ddc01b816f00ee1a243678def03a63d440d6814692b312040c2493587e254523e5c38d094d0046072808109e611fc22f848100220694277931b034202743e5826d038a066425283d50bd22564050890c8fb70dbc7ac47cb834a06842e2c5e9129100460728081034a13cc22f848109de4c6c0d084d9002217147b88f751c0209b41ef803702da23f416f80a1274d171604e81c50332593c25283d519f916fe0ca85bd80363b92136cf711eea0dbc700401184da16d4008426d81ca13bc25884f3263611a47fc91bd0a9e09b2008c0e509de13cc98d84691ff2189400887af243a18fc136c5670b7d004607284ef096213cc98d8469090216f4800864d03421364384876d05b20b7c00885c5126a09b448545c581ca02342ff829b0a7e1f2c8de81b3050a074c36487db0b8a1cba800c0e501020694279845f090206842f44ff98b7a039404084f308be12047fc426d854e09b41784ff9834a06842f4894705be3e7e14d88e48bd305b4793961f1c0116f6279845f08d213bc98d84b101ca02042de85490ac616fe16c80108b7b0694072808d0f9646f4a0681b30b7e16f42f485ad0b56384c3d0806124a11e9e1318e0880230274279845f090213bc04084d91f3e06840d280112c3e3c2c70081b3006e4efc0b692be80233c9c7fc81b102ea074c07d80110d9a49943d38ffb838a06523d3cf711eea1e9c7004ff99e4e37fc7ac8f5b06de250a7f0c1c702953e7e279848108fe3e7a7d0c1651e4d3e7e46a82e114893c9e7a99196810303d40404ee98122023c77a4cfd96da028467e470181fa1c02772c02f06850856018802f04291c060d88151034a00fc35cd23503a5085615792c6841714e4105417583624b2409b4081a65e1204276808109464f04b484081a65e053c040848109e6488c27683f500d21364121829b0526091c10a842d259e0adc1db83c90e02020c0ba80df035a074c36586911dd23b9479386b905723f82793c2b91ff13b9615c8ee49dd33f947748ffb0d73068402080a4842b4cbc0a78081090213cc91184ed07ea01a426c829b042a10b40e983c9036606bc38081751fc908563669277265e12042799223045213b41fa805100d2093414d8247085a4b3c1db83310792473c35c870102ea049416480831e4e00cc0eb8215042214dc14090129e4f4004371901c8e03120427984ed07ea05fc43d8463038e135c30d811124ae16740a686d1273d1ae636586910d9a1c040a786b924aa402c868817505663e8235cd0071e4e05d48158f9e810306c426c81d30d9a1b2c3578081027517869cf808281034cbc09a848109e65a4409284ed056e1cc409a922307ea01a4121829b052610b41db83310792020c04080df0d72473cb34830907ca0e642c196270bc20af415d91030b0e4452b34c2bd2cd15a46240817ead1b03dc04550d9ad1a4362b47ca010aae290ab46c2b31f55087e0f3828d043d587e086961ea647052c0a480c726455a2e7368353001b0034009820aad134ecc990852cad0f4abc25684a90a565a1618795488b970fbc2e55683898212a2b40c105029159fe1488224a8af12fca2b84a6acfb0a442ee567b87ba1052b3cc05d041159de08e8456ac2f15542d49429a686180c300945ea55f186c25484ad063a55228cfc3fb075945862dc9429107944be8b082b921934b9c93792a491230174b0d488d8ca644ba440c3e707c20fbc8cf487d9b6216bc68c487180c24aba42bc1bf2c2d20fe1f2830906a107be133826303de165a40dc10d2091034e2818598818b59cc44880d310fa031406a91e5096214fc24194910b6a21c49da8857107e0b5440d85730aea22344409017882216a48644ee389064792448c7ef05ae4ed441f40d3a02e2244b3b80d30042005c0948021002e3b8ab3bc06b00d221d40be87eeaceb0b5c41f4f5f82ae3d7a771c4830261034e168887d01a63b8c32388909dc701ac03481810fde11e49e848798b563b8a069c021002e04c40698879018a59ce448901780da01ac16c82c9107d034e21f80d701a6135480b567187da07643dd566b871a165a168d66b05a221f43118857240e0b7c446829b103559b60fd92a4acd70b44b3586352cd959be15382eeacd759ac43c566d85b220fab35c4b12ccd503e29c940eacd30aec8845275a4ea01da168c891018a18c416888792ccf185c80b489586d245e243cc87d112a12d443c5017a02e12a2804c2bb05724022b32d1ed249d598e0908456859f187430a82ceacc3194c153867a8d031a0431f565f9e1e14b28b0c62b22c10c060dc8300ab67168cad955758b4655d28adc5a322b5318e3268c6298f3193463c565d8c6646e27f1c64f1fc5125e32884968d2b059434a525380c6494a92fc2b90dc51eee29c925f23511eae1bd803d00ed001e0ab800706de47d43d5801100061eea095d2050255596e02d8340acb318c48dc5657898e13bab2ac5710a51594e24084629f4f174c7d35651890213b2b27c4c109dd020624084f309da0fd4263814d0306488c040829301bd5936b268dc50b56) (q (ReplayFast.packedGroup 6 0x10b419b81831196236446985ad054e0ad42ab8e1e84a713cc2fe829b0306192c46d82df1189029602080a3014a0edc07c842d0536060c0fa88c483a303940ad809d08be02040c180111199062e22f818282cf140c0b3416f821204a20adc09d08be13b4279805b00220394040806b020a071c0ad809b0792586c49a850b02cf588c968415b88be13b40e3845d02b604cc256415b88be13cc27681c7020a01ac203805b0252059c0ad85b505164b44406880310261944407933c82b7071c1fa815b2835059e0e3806b07ea482c2fd808302b74e7c26b4139a63a098a04ec09d02ca03940408011013a00fc22584d90e0204e40ad895903aa236c36686cb0d521a440919025014a03ec1db816705be23140b784ef23ae062c0a3829b1ea1062e07281d50d921d6c3eb808d1c62387471481b507d61cbc0cd84930972232c17b8e2482df13a494c8e2d1c3a0eec8248e2a82cf13cc2768619069a38720adc95909b2112c23f921709da18647f08e1d1c5e06bc07f81670d7104e622584d901ca0274380803f01022564008816303aa1b3434386a91dca01d481282df11b611fc279921709da18648eb8fe108f90276072808112b2004404e84f308fe04e40ad84ef263600dc0c5816d02dd062e0d781b104da587c3ed8f5a82df4a4c16f88da82b70394040801112b2027409c84ef09b2056c79388ce82b7384c98d8e0f06da38641ef806701ca0234b0f929904da00b400d802f01f606bc0e886cb0d924914348872f0316056c05480a3076e010442a834282b709e412a87a6827313bc26c88cd02da384c793931b1c1e0f7c072961f2532380407d81af03a21b2c36992450e8206342098493076e0eec708809f87f64e8204ec01113f203940408959002202740c385e9119d02768eb80e501022564008808d09b202740d781d10d9a1b2c3648691013e383c01b80a50146056c9e18fc323a204e47de415b876e01840d784e907ea0d3423190e31f823d6418d816f02023ef44688393071e19d439781d704a609e41318fa4813f019c072801109b202044ac809d035e074436592450d9202343a8874f013e13a487191d102b60dcc7d78fc91eba0f9493c843905e61cba0adce151bfe056c467474f99fa04040c6849323a21d3c2748def1c2a0dc470c4def86e60dd47eb4cfd9bfe0dd47b0475181ca00440408959013a0d349e1809f23a2288c3a7c74f06ea385c24a8e108e9f3f6c24a8fcc869b13a40e384630886051a04fc06701ca004426c81af03a21b3434386c9010202349e191d1069a385c7e5803707ca027c397434d80ce03940d781d10d9202341f5872f04f20d34705828104fa381c70481e70b8b0914110434d81ca06bc0e886cd0d0e00dc04f4139892a05b4468409f84f203e42fe82a104524efa04ed1d701ca023426c8e011ee201841b98f7709d23de40da83eb03a21b243978f6d050209f47b491c71ed5004604f801101ca020404e845f09da4f041fa845d08be016c07c81a101ca13648eb81390252053c0c1806b038e4f7492b82b72cba0d342e285fd085a0cdc1e48581095a091426b86590e9e38e41b990728e9f06cc3a7950b03a51d3e17f828104fa41721a6c0f901ca420471d906f071200dc0d9908303a617f4366842d0d0e0cdc9df82290b0104e69e081a101f6041423e8159036203940e986cd0d5e04e204ec01101f2027c0d281a101ca020404e808d09b225642f491d7069a38047858f7100c200dc1b9837503663ddc7bd81d309d217f436686c91ef21a1c1f580750e5e08a413c82a0869b0d3430cc4ed032e118a1a6c0e501022564b0f8011013e475c0d081a50bd2023426c845909d21d4467e8619032a066c06c81ad094e074c1e4830f0d9a1b247a883430d0e17f414d801d006a1d3c1108e411bde019c1a6872e9bdf383c7e2823d00e9186607c80e5011a136400d802f01f60d0c21083c9016603640d682a103a608a436686c90d0e1abc30c8e0f006e4efa30cc0671bde3d5c397827d0c323d527abc3e507d604e48184def9f6240f47ab4cfd8022027c22c84e90ea2039404089592c3e475c0d081a50bd2023426c833719fa129c059819b01b206b47a8802d01f6074c2fe829b0d921d3c1108def00ce0d343978e41850209f47cd4def9eb259a40ba4cfd81f20fc449a842d0a0617ec2cc475181f20a1c965962704c600740168031032a066c06d84a7074e10b41a185fd1e611d3e7058fab06ea3eca1a6c34d07d625cc7af8e168b8b17141b983711c8917167208375212511f670e8feb06e63f9a04fc5c508be13b402d80e5010213649e0809f0342053c09481051bde33f204fc09f0c72039404081a10b8a117c27693c100220fd426c847d1dca1a1434486910d9e074c0d681b303621d3c7f2863d00d603e492b907520ce17f421683b7066e1e842c0826b049241523a7c1a11ff111f604f80e5010206842e2845f09da4f0400883f51c8218e407c863d1c8a17f421683370aed027e07280810342171422f84ed27821364225809f029e3fe423e874f0ea21b3434481d303663b9471c4ff981ca390401b80770d121b3c0e981b320e53b9601b8076813f117c02d81a101ca04a4016810519fa027c6f7c16f02b6387204fc44b1bde23f423e8337013e1d44b3c89410d1207ec03b8e3699fb03947208feb006e06c40ab927503a5) (ReplayFast.packedGroup 6 0x385407a80ef0536022a077d1e101de45c432580ff090a13540e2818c81df43c41bb919302f60acc7e240458bfe173c94a80251c2a1fe402280f501be071c0e281230d76063490480ef02a106368f08f310c8a192c30b8483213e0cfa0a8c18d02a20de48a78f33203e4a2c8554151a16605448aa46e186f2462235dc0ff0c95048e07a91e1010a013402892eb031a048c85983792155063683f837920ed048e86c812306f20546814928b1e7d048e799928b203d03fe24284cc808b17fc2e792950ff238542f3879702463a8c726837901da3a4c02284cd09b211fcad284d710c606b40e381c51cd63a1c3ed8e291c760a0404780ff251637da07fd3a300ae02b475083b72b6d011670a85ff252a173c7268493062603fc735932110c63974225845f09aa383c0d681c7038a01147148e3b020205440cf86bb03190c4e2ff802508fe130c8f380f106261a961d3938b05a10c4e1ea833f20223cc207fce150bfe173c72680ff038a135207fc5831c76526c1d3938b0b2a39e40ee82d108be383c07f819f0f923a1a168cfed067d048e2ff85cf070e42cc81d8e150b060b44189844b08be116426a84cd1f7e071c0e28163007240a48aa84ad20fe03f42ca819f2286048c37086a4862717fc94a87f92166218c890823510ea0cfc1db8ffd21da3a7c1a2803106253a7e074805b00ae3efc79f81631d3e40aa189c34506260c3cafe4ffd80ba0d14018967890eb4a542ff8863224200942e790b301d23854798805d10ea3ff414e80df02da071c81481ad102e45527fec2011e6121d679881fd2a8257e41d384cc85a34a541c390b3207611fc168912110c74c84798910d044e1f9e00e803106890b462428387046a03a40b686450c663f84814903522a90096034806f05a200943f3879708fe1214873882390ea1fba3f3c2d10fce1ffe23f864a8fcf0b4432584850fce439c43a402585a2009406bc4e90c95009616880250c9611fc24290e70ffe1fba012c64509620b44a4b86150962035c0129667075a165c2fd84ef05a30b4432248198b4a54623fcc86310321fe416f882290331fe42a888630a9e2062431c29b10c53e4e15384ff26f5218e431888e9e5b194c327884c90e721cc236887e9e13133c89f4f0182423e4a45cc81311723c2277ac2590136025404c809701423cb477a839503122132179cf0105e53fe619b964890c71fe42b0854910c5212e328865310953fae258913e916b0e542d2957109311fe63fc80d12651219eb1582592c0e1baa3fcc7f9053622d44334fe781420f1a7f2c5e30b353f5e29f83752075192631986488ff322d43fc4fbda6ca3d9a741cf05207e068c7bf48bf81a203343f6847f099d22d629f910d01051fe63fc823d10511fe60418fbd1f4a034406780990a7e1fe4886829b117622d442885df117e20e412c85b71d06451c1218537220d3f2e29b8eaa90cf22d445f854b10cd1fe6041853f221a1fe2783c1a31e0d1fe67de8fa5117600a4067822110a220e412c88391052006404c8029040207d411990c684ab1fe412a4fc99d96144c7694fc181860d3a7dec0830a7e3ef47e0910d11613f06041853f0a8a44344334fbd8a7e443445a48b9906e22e412c884e9f6700c401782ae9e1f0cdc787908c9f63193c2d2876c9f5f00bc2228fab895a3fec2534fa58132026c98b4f9b88d247927c0d331276616627bcc2d517e13dde2d4942e9ee3137c0da81d28f434a3c3d04f6d922e04844644ad7a9ca2dc40fa8ad69ed716bc1e38ffd0a393da616f8a709ec30b7c4724f5f85be23b27aec2b31eb3529438e4f57a46614527aac5a91e4f13dc9a84f0d8b5216ac67a4ef98242281a779c5a329cd34e651c81211a713b9621384f29a6b11bc69a4e41997e502464c4d3588ea34d271cc11f143d38c601682269c5f11bc54a4e2baaee25ea712c5a5072a565a70fc2a704b20bc270ec62d0c9a0bd49384e158b9a483a705d43d075d382616495df2531381e08480329c0310fc2318def895a4f042534cfda1b6501a58fc5b526ad21562da939e901f0074984480d80a602c2401c33708c11f6e030806300ce38a2051c4b50fe900fe0d2803f01ca028c2d9902a8faf2c7c0fc8a508f7710dc27c832d249e0e5497847a780b611823ccc107021612a23adc5410b7618ac3cc475188420f423a7c1a5033e3bca380c6172bd51b4e048808f20d91b2e1f693f68d73176c2ef84030cd11aa614782648ceb0fcc1af4619864e493a2f4c55529cd158e2b19129230a14e48d045638ac6447c299912a8ac714dc29a918688fb14dc29c8fdc887310e40d1819f1e1910e677c81a5208d095612a8ed483a307447664393a8d220e21a6c0f7239e00ac00f80df0526021a179cedb1eee06847c7426d9ede06847c342559f1206847b841d19ed206847c0415b9da63b3476a83ed03b20c141b287ba815302a40ad81d115ce152457141d583f207d458441d18a861554576415b8aa215742b18da8815302a45508ae90aae2bda054c0a919c2157c6da40a98aca153204ec8b103f620e2040c58710c900460728081013a117c0ad8011014b05640b681711c5d00460728081002202740ad84d903aa1b2c34881d108be13cc27683f5014a02a2129c02d025102a622f84f301f213b41fa825501520edc129842c84ab117c27980f909da0fd408b832104a6))))) (q (q (q (ReplayFast.packedGroup 6 0x15a20f3ced1039b3b240ac81b100ce088c76c83df01da084476681cd045203d414491f6839b019c76481b102b20f7c07682111d9a0aec12f85130d661abc38b87050d9a1c4c17281d3039a3b3c26f81e705fa023c06082851dc2090caf742fd83521b048dd87071dfa0bec17e82850fe9144e43a8ec884bf3b240ac81b104bd084615d81d904560a0410884b38db649dc8fa9267001204da111c2bb1d9205640d882231d9a076411582810965088e1118ed30486488a111c0f7026a088cb1c85130bfa470a289c32103e63b7c295823906ce144c1218a98a1a30aec76250c7a3ae3b52856c639091d15ae1be863d0ad542ae833801f010d424e1c0908386c20c347694ff785d20642007c1bd00c60b04005926724e649dc0078218801700240058ff6a10309e41448ecd1da2077416082190d624e6a83cc1b31da141de0879602a0eb076c13d822d04251f3607c8ed92076038407a8ded1d9241d47668091019241dc76a88bf044208a43e6827d1da141de76480f51bda03e476c80e1000d41d60d8827b0db941ce1f091dca0df0ddc5484f53845203dc9938f52a0db08a48ef80871d96007c833822b1d99419e8fd8360a0bb01a407a80dea063023c8185055a3a213ba823c52524850e5e07c8ed91d92038406580c71da64a0c3d5837b0d061a3438d8741072e104c24984d909be133c76e5031832a3b1a816c59504c91c4e048827d24cd02f60a1806b017a411c389902d1da91c4e1ed835e817b40fc05f8ded07b6050c03586751daa0fac1f283ed1dba3b5c77084e9017a026c26a84cf1d9a18d425082c50522188406f938b0b22109435c40bf82f240c205ec071017a02fc1ed8143056e3b44764818509d2135432c82ff0e261a1c93b91b2a0930fac1f39034a06340ec8188ed8a08f061407b903f9db240ee1ef83dd206b3f1476a5031a06203dc0c25031a0620612816c3db205940c60a1806b07b60d3476a902d87ca0fb476b8ee101360a2c06f501fa58e48da809d013203d40960d681b1035e3b147638179021a051a811cedb02f24a6280fc407071a063c1e9928301ea09348ef808715223b2c00e822b27523b3280dc36d1dbe404e1b1818f1da520fe1fe883f1dad22fe06588bea0133b347cf815a9ffb03ac03c4783a762021a2b4c5331da63f241b391fd0f0615a2111c2430446021a7fac14305993f1e18381751da5388e0488e228d970dbc3654935879224d218ac315239d1a3e000800b0d1d3f161ac8ed68d33024c1ee86989037206c7634fa1a38e3b3a7cfd1e11ea708ac7654f498266118a799cf331d320dbc8ba4f3386c60da47584c5d8c9e31724afd5ed2a7a11ec23a895e9def241c750c5b312a53a7e2d885af1695394e2d788fe9143096445047638ec6394c0ae8ff48ec705cc3b14e79a84225aa72cce590236047c4e24e59920204844634c5d8ca2194c62e4e45a5063ee271dce3b1f8e0ef476c4e3b877e0ee476b418d81d64c040c6434782ae04ea0f5c03103d651f41a34a1b8afa17fa45fc03106c121d60d8813a90c70f7c270836b08311f26262869a8e7b01741a346a580a604c2189c3b9031a161c39e873107310a7602d8130831b0ee4b3d417580a2021a0a8c27f2481048e09190d1047a3962091c237047239d2080d0092035035e46a811f143501160f18202804b19140128e1501ae185c1fa91e909aa55840e2909e804b192c01285ff0b6a12c4022832302021934aa6865d0f9e32a4a5f8b2682033854659404b8b5e2c8a022c5ff0b9e385402281c509aa01140e281510bfe173c70a831309ad011602280250c8a18cc02540ef9ea63e84892404b8096244c16e829b14d9012e16b82d51f3d01162ff8e1501fe120c352949a804b009470a864b0096054402280f500a2479c04281c5031a03fa022d319008a192c0258e1501de04041ba836d1ca2048c0e28e3f02ea11fc22f84cd1c26124c94f4175a6320114077810106da0dd409181c51c7e3a2c94a804b1ca2218c7378537050208cc0ac931482474a542ff85cf0c96012c0a8802501be385409140ef82ea4c6402280ef06ea0db471640ef82ea4c6402280ef06de38ca0bac5ff0c96012c0a885cf252a009470a81c70246037a080d319008a03bc1b78e91057600942ff85cf26320114325804b02a203bc1b78e57036203b41ef86450c66056490581c51c8a023c080925304fa0a0474091b51ce903be75a85ff0c96012c0a885cf004a3854322861701de031c091d5a506261352077d0c102da03a48f381c7038a459481b908f02460aec080817509b2393c84f84cc80974c64022804b108a02b48bc83691d6902b61b783631d39012e98c80450c96009470a80f50c8a012c77b808523ce03fc0bc81c5241202b4077404b81ea006402591e7038e0714077c0ef02460d8c81391531e7642bc945907a8247423c8b2903721824a2c7a440ef86ce0db48a89023215a41e49458f36808b17fc2e792951c2a01148c680ef0f2e3aa481d80eb0246053c242848310c6135489381c7038a40b48ab908305024b82091c045004a17fc2e7929501de1e5c754903b02a242dc70a812301be0a743e48863224e05b411888ea8f9311fc26a46bb868a0c3c1ea4151803200ac7d288bf0689048e02280ef1d5240ec06381c7038a40b484190b722ae4a2c9a68f4281df01148c685ff0b9e) (ReplayFast.packedGroup 6 0x38403d80df1db20fc41fb83f51dae12bc7708edd0cda125432d8d5e8d331a6476a8067021a3b1c7188ed10372043c08882c70c420adc04785c90e423b843c28ed907be1a8438b802d25de3b3c2c986a88f0b04347638e31056e3b4434c8ed50e423b84010802700020fdc07c80de8e43019c0dc808f0b9200b41f686a10e2e4bbc3c24699821a3b1c7188ed10372044416382b7011e1724017830b06b20d847708ed707b60fcc1ff8ed91dba12bc336807b092a196c44f86990d4117262e48ee1209209e4016822100024c8412182451d9637b476f88630e423b62839c15d2571406e1b7901b1bd941263608ecc9f9300c41ae44198a6a0a0c11a82130dbe1d0438c84189ea70f8c1f683e91db23b5476b809b0f6521c614580df080644fa431c2290002091476f87f910c60a649604863880215a476a42fd8d121c0c36786830e1e06f40ab93b70a260bf4172428587c60a14933478380ca01ec11882b9258a49dc38981b31d911d7620080010516417400c87f90f723b7a39dc7f91dbd056e03d8ecd1daa07648d486df0e823b240ad88630bd6063c76f471f851649fa366c7131d9d0d561aa81c11da10d561b7807b07da019c13f80910e5e1a0c1aa85391d9a4c84765803b0d9a01e21aac09104fe0fb4033807b0d461ca41b7835488fb11f476686e385120914150447d86e237b41ef807b00ce000429c8ee108060a2c2ef85831da211f492b80df1d9e025c0ee81031d8d11f6140806b1d8a06f436e4371800209347e090131dae0fec960905d1d9a0a2c29c8ee0860b0fd407b83051db613a421885fd07ea03dc1828edb09d210c403480011dbe1fe438f4305a6323b541828edf06e201a41fa80f700023b7c3fc80df1daa4b041458ecd08fa088c1498a9a860b03dc1fa93191daa01a400092ed1d9609340c78fc11da6037c960830506ca0a2c7668ee11ea659c2117c00104f24172111c22f23c23b2a0e6d231272101ee0768ec88003000476a80db06bd00060008ecd1da20a0403d8ed91d9203b41118ded06de0f7c25c8539039a3b8225cc231275d073603d8ed9039a3b1476480ed07be070c763808f035a000476680651da20a04397873b038e3b7426f82231bda0dbc20983b720e6179c060875d01b6036429b85e31dbe1964a0184b90afe124c24a82291dae21c49d0803d1da5088e0008ecd00ca01ec76c81cd1d8a3b2407683df03863b1c04781ad1da20a0493392770dc605e411182b726451b8e03d8ed9039a3b1476481c71dba137c76d84f106d6329a111c0011d9a031c93d808b1d9608a437141cd9da201ec76c8ec907be03b40038ded00023b340638281001e14dc76f91df039a3b2a03dc0011d9a1e0c76f823300f504ee00f808480f704ec03d8ded00023b348f08ecb043f497c768413b9d92000476681ad0db647d410f8ec502b20af409d421f8f063b7c0008ecd01b63b447e48edb044614dc10f4fc980023b3476881c31d8e01ec6f680c701b205e404292e3003a1e161318ece84471b6c38186df0f063b7c03d8ded00023b34111869f029e0ae492a422380f637b48f087850f06088c76f478380f637b4364c0c701b20934951407b9da201ec76f80011d9a06b406d80c705021e0c76281c3038e3b1c76e8ec9011e03a486c85fd1f921b240e984d908613f260008ecd00ca06b4824872e8f0700047668281035a3b2407486dc80f701ec05cc0e91d9101ee05c80011d9a08d40d6807b1daa14dc1ba968b0d830a04768407ba1b20d6476b80011d9a08d403d8edd01721b0492d91d71da51b0604980011d9a1a1c1f0d2fd1da102e60008ecd046a02e403d90491db901ee0008ecd035a071c762807b1da10d1e8168ed680f74f7c76440019d9200041f0816d000206b412282431dbe37b4881806100f63b7434486870d9e3b2407481d3068e144c26c8ec51db2070c763808f0ad617ec77085c907de499a2b5c0db018e10c21f0c2431bd9088e7698fc90ad501ee000822300021b0411f8ecb007601ea075c4d11da901ee03a807b01d60e041ba8ed9218e3b4a10fc35f1da90006000821f1bda1e0c0a180c70115087e764816d220e000476480e900c2071c76e8ed10d8206b406380d900ea1a1c892821f1d9e1c4c1f783e105423b842fd8ed8a24b0004360814311d5441e06c803b1d96420e0ef8220800300048834f7182ba37b2000c0c7003a021c7648ec51bda055c0008ee1068e3dc2000cded02ae03a40d690352106449400080030076494c765827f25963b3a892c1570d82420c07481ad224a01d40049238a24b436403086c1035a03a42e4922a8f07031c06c87828d831b0411480c701b247da360c0d91bda447c76f93130d81447e11e8deca20f03641105103838e3b141a38ec89ee33dc476f50e78eba1c9286cc16d1d9140d61f683e92069420e15b80d904493dc6063933e90eb4cc476743479bda08f476882bb1bda03a40d693211d9600ec03a86830d560d1a34cc71705fd17261428ed0896f00f484143158b0e0c5476b4419850608d41ed83ff07e60fe42e48edd1db23b5c1c380eb0d3212dc20c483f81d621c2390c7f91da20a1477080f907ee4b02382c24305124b5411046cda6421b0611b8eca8ad300ec2b48ee10a6626e22b4c03b070e3ff43418721107d144e075816d1ee1097e2f58223848a3b7a108ced3060a)) (q (ReplayFast.packedGroup 6 0x1ac0368ded1d8a06040af8ecd057a4ed43f0401387ee17dc8ed91e50da200040058fa50aed003e05c8dec801b09147e48220801703e438f40078002009c010802f03763b540098ec70226045400383db07da0fac1f283df1dc23b7476b8ed9094a0ed41d685910c42198c269828b0845001e007800b1dba001c77083470206030476285c901f63b240d88218800f002c76e800f0206004c76381bb1daa030476285c901f6006c010802700024b6c76c800d04523b240d880071bda417407a83fb248e3b5c0a780930e450036007800b1dba06ec76a810d1d9a14e408180c11d8a1724130800c801f043476681bb1daa030476285c9027a0a340078ee0827b03740868ecd03763b540608ec501f602d403d8ed904ba0a2c143813d1dc23b3c359853903990a360868ecd01823b142e480fb051e3b4476781bd05824b32007c539001e3b42086c289021909860d88ec8821b04340058edd020606ec76a80c11d8a09846f680071d9109860168243044104360058edd020603047628021004e000476c83f51d92037c0d880f71bda055c0058edd00263b1c0dd8ed501823b142e480fb0e461a7404983691dae3b4c25291d082070084013800101c201ec06f83f51db1002e0058ecd03763b540108027005a00047688103021a038403d8ed90e3e0a2477082c70a66171476f410d9da203ec0608ec502064fec357800b1d9a06fc0098ec70226018c2e4802d24e61c4c767828d068e089c77082cd0c6a196c44b400b84c206ec76a82c31dc214e408680c11d8a06fc2e480fb058e002c939410d81823b1407d82871d9e3b44160810d27f50b0e145834705863b221a3c02d0122024c1a38ece85870a2c2e180c11d8a06fc2e480fb0433056439140738b2a1aa2006ce6d001a0d5a009c0131dc20b0c76680c11d8a06dc2e4802700020a2c2e1807320ba1b746f6407380263b840608ec5036e023c0dd8ed500c617241ed83fd07ee1a8c76b8ed90e520c2480d83508027004c0dd8ed505863b3429c80c11d8a0a1c8408ece802706ec76a82c31d9a14e40608ec500260af4163401381823b141618ecd057a06ec76a83ed01823b140db85c9011e018c35187290d4248c41618ecd0a7203ec929923b0432004c0ec83531d9601cc34c42c783763b540608ec501f60084013800101c201ec06f8ed907ea0fc476e87c11dad0b0e0dd8ed501823b1407d8021004e00b400082c301c201ec76c828925821c7c968822704420fc47708edd056e091476b8edf0a661f02161c2c701823b141ad828d1d9e3b4415d82c286b7023c0608ec5036e172416380fb005a089c15b927286030fd427484ce858f06ec76a8021004e00041f683eb07be3b8476e8ed905224b42161c0c11d8a023c0db85c900c612ba15fc3f31db1098606082bd1d8909760608ec5004e000412e41bb805e06ec1b0425d81f23b4496082c11d9906ee0dd82b701823b1401680dd044e0af476641bb86b60ffc76e80c11d8a0f6c0df83f31db201ec07d85c907f23b5c0499253029e032c00d80851ee1064611a868f24750436358939082074344060c0c102060a2c770410382061b5c06082891d9a3b441438ecf021a3b5415c87c2821b030406e835a8207043476380c11da20a1c76782e905123b340ee810301ba172407d802f24d6491413081910b06161c24983b51dad040e0868ec7035e3b22060ced1058e3b34032810d1d8e023c2e480fb005a06e425e85c30182493408183db0802100c1fe86a31daa3b7476b8733092a06ec18482e90e2e0e6a081c0270042000406f80c1249a12f42e1810d1d8e06e41638ecd0222043c07d802f005a1d7c39081031dae40b413291eb1d9e124c7fb4103805e12f4390830b1daa170c0868ec7011e17240dc82c71d9a01940878111004e008400080df0ebe1a8c39986a1253a030438a924d01f600b4184889f04ca179476786590cc60774174830104ba1884081819105860afc27a85a7092d227e03280010b060e6c24990c70c42164c44f50c78cc6135a390c4bd0b860434763808f0b9206e41638ecd00ca00bc0878111004e008400080df0ebe1a8c39980c1249a03ec0168edd218e3b5c24a81bb05d23b3c132858307360c2439050c79d8e40b4824c4a9076940b603285830b2a227eaec8ece8ebf227c3af8edc913f00041858ed507be3b6444f83e51dad227e44f8425084e55242e684d4818312f42e1810d1d8e06e41638ecd00ca023c2e480c1207600bc25e810d1d8e06e404785c9058e3b3403285c30182009c01080010ebe3b749688ed89c6340b4767489f8bbe178c2c887858cc618823afc3eb0e430c2c76a45c38042009c00080e100f6037c1fb8ed8897b043476382c71d9a008401380011dc2170c070807b01be3b641f983f507e23b5476e8ed7092a12f238bc58304ca3b3a25ed31121ce12f22e1cee1021a3b1c04785c903720b1c7668065206a1a843af9231005e1c5c76e85c30a720d7476a45c38cb60b1c76685c9005a172c2c182651d9e4e4415b85c28e2f0b1c7668065021a3b1c04785c9037240d43509231005e4c3c76a8539057249a49eb82311d961a668f08dec8b87043476382c71d9a172401682651d9e0ae40dc8065011e0ba49c88ba50db649dc38a92670b860c02257c6a10e2e4bba163ce311da20b1c0868ec70222008401380010d32) (q (ReplayFast.packedGroup 6 0xfc49888ed6816f0dbc7fe407980c637b401d801313723b62036c06d00f23b52036c00f1dbe01b476c92dd23ae0d641eb406d80c637b40078edf016e0924765803b045201b41ed83f908023b5c770815f080e0dec71d818d060e3ff42db86830e360e62036c0631bda003c76f80b704923b2c01d806d1d9a08a42688ed306f63ff43419249043d01e6007806d1d9a02dc14980791db20a6c0318ded1dbe0924765803b04520dbc23e8ffd1dba1a2436785131d91040e0a38ec4816f01b4766800f1dbe040c2f385f90bfa0a5c7708ed9050614e476a807b00023d4c0318ded00c202dc1ac83ff1dae3b740498ed10cb6070435187190b8e05442c196271d9d040e0368ecd001e3b7c99f82a11dc2037414385391d9e3b542688ed30afe15ec1b08359241e4c5c1818ed702063b641eb92dc82070fa40318ded00f60dec95b8312816f01bc99480de80f300040098ee10a723b541f993290f6501b60078edf048a0a2403692a31db101b60078edf048a4cc4767800100da3b841449363022a3b540318ded27660dbc1aa8edd07f6167476b858700c637b49908ecb048a08dc54e406d848a4cfa007c0631bda00043fc800f016e040c766806d027a4c8476581151daa14cc770800b00f1045614480631bda003415f4103801e1fe400085350a6e3b8476a828b25ed003e00780631bda01bc76a837510c1003e0318ded047a1fe40318ded0002003c766813d05124c84765811502063b543d9800d1db1056e0f482208207018c6f6803b1bbe3b5c1f880798ad23b62007c1031dc2018c6f68001050606bc92b8ecf001e37c4924868300f23b541f6815a80f3018c6f6909300c637b425b8078835f0a0c3fc80631bda000406e83db022a056c76a87b31db217ac20c81dd1d9e4b2c0ec8eca82b70dd49d7411580c6003a081c7f900c637b4000800b05163b6406f807b07b610041fe84031daa3b5c76e92b10126499405b8ddf00763b2c99083e11d9902de031911e816b0454766406381ea040c76a80631dbe056c766853702063b5405b8ee1016a018c76f87f91d9201a4000800b051606bc76c80df1dae01ec1ef836d08060c2476e8353036a137c39292650d9e1cfc0e98413029e4a0c028924682b702dc77080b52bde007496b4103816e1d7477040b780c63b7c05b85331daa14d476680b50206032445f82208207018c76f80b5016e14cc76a853521563b3205bc1031db2018c76f80b71daa02d49118ed306ce02d407b80631dbe4c9c76582391535040e05b8ed500c63b7c07a85eb016a47840ba8ecb0472084205bc0b700c63b7c08180b5044647ec76641039d920ffc76e83f31db2137c05a84ef15b102de05b80631dbe1fe400080f52582088c76640b780c63b7c3fc8001016e3b3407a92c0816f02dc76e8ed10cb63b240da83ef00c63b7c3fc822f00d2000407a92571d9e37c471186df00f61c6476c83150b9502de034800101ea495c7678ed1057237c436b873101ea02d40038001245a3b1c9108493094a3b5c1f48fc70f8902d60318edf0ff201a40008229048e090c7658ecd020602dc05a807b1db2002c770853527561b6c38a8ed105720bfc32d83051db9040e1218ecd0d82018c76f87f90002040c82e83db04863b341148ec900d2056c770800b0eba100c76c8ed51dba0db429b81b52d15056e0318edf0ff20004081905d07b6090c7668065048e3b2c1148ec90a6a4eac93b81b124ce06d476e83f5204a0ffc76c815b1db506c676f8ecd0a6a221a081c2431d9a08a40318edf1d9209e414582871dc23b447678535036640d471140bfa5c63b1a031c24d1d923f040818ed900f602fc76281b100c603d40dd8ee107c6478404381591d96007c0e68ed520ce3b3415e828309664f5a0e6c0bf03ce3b120ddc1031db200043ae81af1daa404c76b4103817e3b140dd8ed525da040a0ddc3f324c21ee20d7c3fd0516417205fc0070002051c0bc8edb043208ec76a8ed9039a0dac05f84f1194d02fe0038001029a051c11d8ed904323b548098ed7035e1c14766818f1da603d404d807b017e0dc41fd81bb1f3e417413c8e6c835f3b240da81af10363b7211dc21902f23b6c29f80131dc24bb4765818f0e0a402210cc00102f23b6c034835904323b641f9834c84333b5c203824d031e03d476983d3250641b483741cd9d92001c26f84e120463b720ddc3df06c64bea081c1e71d9500369908ecb0076040c20083f91dc23b5c0068edf070e08ec2f5818d02bf56d47694103821a000409e81030e7504f6000810d258104569908eca821b3b240b693211d9600ec76480f91db20384003810d27c646d4114824510c63b3c03a8edf1dc21f34346838704be3b143a087c727a63b72086d3211d9600ec76480f91db201840709079021a08dc76f8075048a1a1c998903b1d9e1c4c768410d81f23b64764907926423b2c03080e1000e000411d838700fa1a2434386cf021a3b14768851320623b7414292991dc202f4431871310e9043607080f91db20e1c9908ecb047601f434186ab1d920adc01d87cd24960bf476840c18a0614b205cc29126c5004e0008edf07ee03e414581031d9a1b442fb8013085a10c42748edd1d9206d40608ded01723b14035800b1f4a4de423f8576820709149b140c1a0ba09341a740b982b203a411888171da1004e76f801300d2) (ReplayFast.packedGroup 6 0x13463b684110eca4d5c25ecceb09c512e611084b7a642141c29444b38bf24e7a257c4c90d35125e788863f0c0e4c2a23ec5ab26f907362d581cc883358549968462882b08742ef4413831256a2200c18d06850ffe2d6871c87f3151427b85af23da18620e9c1fd03a50fbe220818d2b290fae26384c524150436086918887d316b413843e1868a015c1ea43dd83f6458a1ddc5170df20c4a1cdc39b1b7e17046e2439b8b7216ec6de43979b86372c2db8dc880c3023403080e310090dc61fb8f2286b713fc2e0853c86af02cc255435586a6037c265866886a7132433b43518142470413b434f8b661db21a6cd2f08e625ea1a3c59d0b2e0a3c2f141038b76040a18cd5cf127a11cc64942bf88be0afa18ace5f27a904ae02d845f02550c4e15382b4860f4a64a014305872a1d642c4421189b63522091c12304210c0eac18c9f064e33b217fc18d0a1a19bc9ca42fd887e0e9c6f7846480db140c03780c1201a078402a806c85db1f3c38487552b220bba163c1950336071425342c39d2e0eec74a42879dde4082142c285050e2aaa15fc05b289a0d12021c0370082010c72d428d805a00c4aa0901506890a1e5528285064a2a62142d3c91549035e06b81210236258a13cc05726490996329876c84c316e4aba425f8b9a4e7a12ec259016908ee12182c8846b162c38682ec845f149c191850528a5088e830921a843f3c5c1de90ae84330c641ae4213aba6543467f41238466048a002c005279a08142ad854f1b5108169e682051b690846091823104563992102c50f279a56c20f3c03104c609a414793ba83bb11b478841d98a1601ba044c04f0111074e7f8852a839b103c2f641bd863a0eca0ddc5cd0ccd06d62e8933283630cb492741af867211920c8c6050c02421a0c6c02f003e04a20b9c11f023628720b0c11f023628520afc11b1495055e16e8acc82a305447ad81691c5905460a9815d1c2504f68e8809f09d504de30b861f0599045675c8ebd0cb63a32086cf3306f63a92081c5a90a8213dc2f688410a2903ae3e48ee501bd02fe07c91e2817b02943b140b9854e168c0fd8e1f04b24fac0d182b4816f16cc05090b0816b1684a9440818b6e152c2f6407d8b6a034a03dcf312d0d01de2ad851c80df0e9c2ce406d81560324079920904c9018e1e8926307ad008e32895ca802758bc32e400f8c3a1854165400d8b5a16dc27f886680134f440b08173279d001e15c82fe800b4a8495993c719c1000e2ed85e307fa1672000c001001e3b32000c6c10002001407c903e80030004762800501c2032c0318ded00c23b440de80f91db23b240ab800f1d9a0b0440b82350d2e3b7c76580070e5e494c34180030f5601dc769836f01d5001e00280f91db2000476280e100c637b404880091d9e04dc10291f51da61a243d540019da2001476480f91db2003476a8007000205340a380bd029e0adc07080631bda01840d9800f1d9a0a0434b8ecb002614e429b8ee11dbe17e412480231da60e5c3d58ed70d0e4f6436640238a4a15ea009c00501c2018c6f682810d2e3b2c76481b301f23b641b78061100206447698edf040a02d4767400f800a018c0868dec801b001c000814d028e02f40a780050196018c6f684d1072e3f12002c0631bda00140098ed9001e3b34144800c801f018c6f6823100263b64002806f00c637b400080231d96003c767807b00da3b5c04d80df05163b8476883e30f0501b60118ecb001e3b3c0098ed900c637b41ee806c80f7004c76c80631bda0f6c036c7831da1003e03d80131db20014037800f1dbe018c6f6800124ae01f410283f90bce3b4c76b803d06f60632011c0131db20014037806d00c637b4000802280f7004c76c800500de01b40078edf00c637b40008229049209147658ecd0047008c341924920ea4eac7678ee10802495a011c0631bda01ec0038001254e053c0ae8102802700040078edf000a0fcc0408ecd001e3b7c2fe800507e6004c770800100de495c767827f00da008c05b82a0804707740318ded045209241098ecb249200ec05c400580da003c76f80631bda008c00985fd1dc200147668283016e1ab41508ecb045200ec0ec8213249202e67648683277d02de1438ecf1da2018c6f680070002065411880be800b003c0028edf00020206122828926c501e61e4842c8047001476a806d00023b640118ed700f23b3c04c925725823b340358ec500c637b413086c10cf901e612880231dae3b540318ded1db20dbc002800f1dbe000403c8ecd048a4ecc05c92c10b3e0204770407980da018c6f692b10e4e48c41188df080473b64002800101364b047668ed500da01e4770828b01be008c71883df00c637b41b7807b04f612e205ac71324ee4e4203ec287054101e60318ded050608c40318ded00f61b2a002c0631bda001411b8231016900160368ed500c637b408a8ed900f60dbc00283fd1dae4ac4394868d21b201f2002c3db1daa018c6f6806d022a3b6403d836f0ce2001477091a91d9a01e476b83fb1dba0d547d0407987b63b5403680631bda045476c836f00f600143388ee123523b3400780791dbe4ac493287290dc61cfc34685e7016e105401a803b2506411c7654115801e01b403c80dd25463b7a03ccedf00c637b41148249048a3b2c766803b00f23b849d586df24921ca434180b71db2)))) (q (q (ReplayFast.packedGroup 6 0x309419f8ca9065a41ec74183c11e4e33521e0ce83285a32dc0c48a0085d70cb47698c2e85cf0b9c17583c11dbd27fe6468c81190e32242d4854109ee208e59189f503f604841dd43c1aa560eb400f8031078232546118b25193227dc05882090dc302840c4936687833b2c74183c1196a32ec65b959d23da372a1e0cedb2a560eb400f802f165a27fc71a813101621b82175cc8305ce47647418ecd1d963a0c1758c9f1dae3262175ced10aee0014765833f1d0610dc1e08c2f19c2335466683030c4e13dc83d914105d63d5a1e0c4371d960e347418ca9065a21e47678cc10f7e52cc411873908d20f02768c0051d963a0c12885951da2327c64c8c9b0cae50b43788b2522160efc1394ed1995e15dc002833f19520cb483d917122fe471c88e85391856062476842e785ce1b0c76fcc8d164632242d68ed5190d1b0e7418ecd1d961b0c76d8c9f1dbb2c9464d8ed59d063b5276dcecb065a1c967cd94b28d872cb464c8c290c6238d44ff80a103123e7432387250d853b4e741942d18550b9e1738e831da632146478c21191a32045918c87191216b421b8ed989ee189c15391ca9da70cfc7658e83000a15dc6548ed3193e3b5e64d8b251dab1e943ba966c9da70cb48a0907b184a0ba48a942e785ce18c4907931d0bb2098a767ce8328590b9e6418e831d9a3b2c2bb8005067e3b4c65482e718462c940c480a120f6422c78183b927b6423a173c437065a454c83d81891d9e0b9a769cecb067e00142bb8ca913ee10dc196915320f63b44173ce83185e338466a82e70c4e13dc7ab4ed19d0650b45004ecf908230aa766ccb5192a32ec65b959d28593b2e2d585af19993b2619e938d08c93b1e058884900aa0302762cca12b42333a75ec7110c413a9666a879519111c4600b87109d2b3be46504e8d85b22e5a741c653184939e626084ec87c30f8490441d3802e074a411c65123991fbe1988460858750d42b0928118fd04be1708ae8818b03e49604069a0ee051a010c2c31be9005e0629673002e01a431987ee802f0314b3980690042005c323847f025e208a3f7d6750fdd39b61b491189c73180430486809c634fc467581cc9c4708dc11890ce9c0f0da4859406ba8824f82034c48500d601a40c14537a2d2445429b91589be3169c7f144db8b5e136a6f6c5af09ee59926efc2bb0572402a3e1c7c32225372e27b85410a2936fe3b787790e0e1bc437d80b8912b0c9c050840b1ed5151e44a85471b56157c66b45478aa6151c667489595422ba42a28aee815b02b475a8895231936f6313862914f536a62cb859d051e04e26c7c2db13a502b69ce80ad1d5133fe7f0940299fb0cdc7da4c7f8b564e121a4d15b069256ca633c2df14bd2a9616f8ae4834b06947de41a3954a068c0d08f8c954b00040cf8f12949706247924a159372156c2aa89f385b22ef24dcd44f0ac2257616c8bb6834b3a0c0d2819f1de11a6e378869a8dc30284000436786ce1b82496d17b23260d8c8d248cbacc60484356408f811e497245fc4a107f60c6a048c091011e41aa10fc21f2175227e8db8464912f16ec051488d8c421116223844500650a1e77782871dda0efc81748878cce135a43ac46d1585219e11b93be90c7042c9ea48618a060d1a42bd3d5053a14b2420c6511ea9208631986bc903715cc88648178626319a402c47b12ed2006326865318fd1f8627484288fbb02649f947cd896a32ca3e4c5090a161a8a3e3d17f2282161c8b947c588de11b459547c3857a40723e0c069009a381a3dcc3a90ec51ece41091348f5705cc09088d88f07370c6e585411b711d8e25f84aa82c700e4074816300e91d7e07c8430872f0e6c1cb475d88420f5407887408eb70cb4a3781b08eb354844bc8cb108ee359a0cbc1972782118a3a0c3d5269a0f4239fc73f1a1e16cc5c0473f8b6216bc5a4473bab122e042d38db08e6717e4069472f8c6a130433443c1896251b41e047299006186c84647278afe3cc2392c74708d22022391c5730c891c869af880889bb16a49c14023886e06243298023210e1374111471f8aae405a38cc41111191b5e36b87ae8e2f11b440444d38ab616bc26947158566585a389c3fd07591c36a108e7902362882382c02702511be6017801f02611b8e4f9812118951b7e902829c8dbb038c9ad416182c204844ae46d78e8a2022053c0e5014d1b3e367811b1c711b3e4b4812111b5057e0af899c89cf1db43b28325081611ac83e84e7034a3e12366cf45241a0652365c52d01824aba360c6c113d2047c46546c18242046c49646b393de0484623456d81fa15b2358c5bd1f551abe8da82270522034a356d35f05691aa6089819a8d47049409380328d4316bca56435b8c560d6a056c36d01591a761d18fae8d37169cb1546998b521d6a34bc0d926d91a3e1f287dc86e303e41b8468d82f647e2343c095258505560aa88568cfb08ac92f4671811a3ba230cc5b1299517ae2d8935c8ba3155c6c745cb8c9e46fa2e4c5af2ad5171e2d1913a8b8b1894aea4471863211c22e1c2d92b9116262ad9458861b0c3418b84648b070d648eb83d48ad3016490a4513825204b402d915c80f30fc403c410d821a3ccc1b9836b06ca3a5a086c10d0a260dfc1bb8ea28a2745ac1c28e92821b04348b644e18c2a187410c44db865a11b467e44d38e3a3c443b986032221) (ReplayFast.packedGroup 6 0x1dcc0fd844c86a732bc0aa85cb09b6163c61286311d06400406a853f19521c743d486570dee1dcc38386f106a62c9c4fc80b919590d4e1a98b270c860c843454643874e546c90445e983f60eea26dc5cb1d06190c26d8c9f1932320464b85a92aaa17a425891e508d24ab22f4c4db193e190c64b8c812aaa32642d486770b95136e32185cb09b632a48f280d508d214fc6418caf0d421d9425885e889b71a6c2e586430c62191c23480d50a7e320c65784db194d1a6e2e58643199a321c65f8ecb081e333433bd4910b6a3a0c06a853f26ad190e2e5863102aa13048dc913f0c8624ec16b8bae8c8739e42348ca9190618c48dc893d01aa14fc4fc811d0eb613dc65545e9a7e2329a2e5ccb1195e32a42e587bd192615542d48e831e22181438a90868b9732a42aa85a902aa172c260964f0bd219a43cd879d0c2e188c33587890f6241a425385b50c7e0e34ad98d288bd3101c9bb85ec8b9732a42e58c9f190232842f48c970f7a103c2aa85a91d063c449ab86290b6a4e7c5d745e98b96328464f8ca90aaa16a40aa8e83098239e489f84692a4e2eba2e5c33f0b9610a42f48c8f19c23b14662840f090e1ef48ba45e98b9632a474185e9191a0c0ca1b8ecb0c271c743b98747288d17a63de85550b523a0c788871d0c061dcc0d88c828b97055426085cb19c244fc4f945cb82aa39e423484c1227e32a42e58ec51d0650b466b45cb8b5215542e4ce830e3a3c443b986030c5206c45d6458f8982500a26dc32d0b52436c3b2879b27e2557c0e644bb8982525a173c32d09b6180c3029373249d0556173815508a70e3c5d882d50c62521454a444f889e0b5416b88e4889f29b416e8912871f12cc88642eb886e047c356845282ab0b9c0aa8ca105be0a6c549415582aa0b9c17587bd08d24222175ce8305d632d465e8b290b621c743d89479196d0bae25d838f05ce12ec21b85310b1e0b64227825f06920baa2c7c2df053626a2227ce8315fa16c4a5f82eb08261ebc2e684b128f2113a1c7cccf166a3a540fd838e8a630b7c14d8a9889773a0c6148c271626279c2d8843728cd0bae74182eb1fd6104a175ce830e3a1ec4a3c8bb919a613e4175449b85c20b64489444f8cca18d45dc43c5803e47aa1a4c5b10b462cc2173c2e7193e32642d48edc85cf32bc1738c25194a40044fc843706910e3e390831286933a0caa98412860b14c441e42e785ce32546118c9f19323284a9b85550b523a0c89f84b1164a07ec4fb83ff08261dcc306851685cf00146548c2505ce32f46708437054e2cd40fd8349060a19a21a4ce830c46335c27b95a2860b12c45038e9503120c12173cca9184a0b9c65d843705b22ef489f84b1166628140fd818902420c1624d941d06250b9e2d48e830f4a19fc173939f0b6a17ba173ce830b52195c37d87a50eea0b6457e81fb0d16585c227831282ab05541738e150692322c6428c211902321c27c85a3060a2eb4886853f10450c1621b8c89054e13e431783050b6a483a1a4cc9305ce055470a84bb071e329419685af0c6252141a48a9d078a2eec88692170a7e11a42e481f716610f1621b8e83078a334a25dce83196a30a466584370b4a0e542c784b1199213fc25d88b510aa2eda2c7ce83227e33245db84bb89fe12ea298c69b0ef112ee154862f0f261adc3c59550878b13dc154862f0c26190c7ab438f984e0d2461642e785ce320a182ce830f261e2caba825916450b9e0aa82e718490bae15486290f250b9e6528ca9060a324c741843705ce337466b84f905d60e3c2da8531273e2efc59a82a92826163a1c7c4f9072a3a0c45a95b309621e2c89f8bbf055218bc3c942eb89f210dc1968e8322b60bac3b786230c6a19ec1548bbe85cf0b9c2a18cd3072a0f1459742e7886e32b4175863505cd0c1612f83052a6e3282182c25f0b5e3a0c1968437060a335c5df84f7055218bc7ab829b0a8d0c1612f83050aba150c14d8a9a860b10dc173ccab065a16bc74184f70c4e3d5c1548bb0837f16cc59641bb8c2a06ea0aac155037e322c6448c87191a172c59141bf82aa06fc1738305192a567465c94bb1de50c161738155037e0e3c25d8349060912ee1738155209e06fc64e94b9086e3a0c7cd934485cf05540df838f05ce32621c7cc2d1852308c6138349a9760cb41ca87bb2abe0d220dfc155209e3a0c0df8c85191e30846408c87086e3b6464441bf82aa06fc64a8c23193a3264182c395214e096459241bf82aa06fa175c395065a1eec675834885cf32d4665843728aa20620dfd04f000a06fc1738caf065a3b3c66985e919ad0b9e65a8ccb199a332421b85b709fe515418241bf985a30a46138c2f18560e5419685b7069105560df89ff02aa326464d8c9f1d963b545924155994a0b9c1968ecb0e4a0552173cecb05ce05540c38cb5199a47942348e830f52572ca598753096239eca4894bb07722c7a0dfc2eb184105566418c9305ce3b2c2bb8005033a061c19f865919520cb481381bf065a32ec66a8155106106fe196867682ab1ddc3a5876f0ea610dc73d9137093611541c781bf02aa1ad43b084bb25e6136421491788cef3b3c65542e79dbe1b0c17343c1805a55ba175cc2905d6308a173cc8305ce3b2c61283c11932328464d8627086a3a0c15393828353062405081a88637185c18d88bf0ced0f0600285771d96)) (q (ReplayFast.packedGroup 6 0x32663fc853f0a5e14a419e8724954758ec0f182cd0c2a149c02e8dcc809f0a6c027408981124e9429748ef91de15442b3894291df23942a788ee809f14fc2ae804f199a38946fc8e351d4a54849d287f906660cec35b961f056e04b470a8e5f252e0b2c0a38617038e332c2548c991546153c06b4ea58ff2157429f8e3506660cec35b8e250a520a3474ac6151d1b0b2c744c297044138d629785272642003a712c33722be200a6fccdf90ab9385625b820085a714bc293861d0c2a4c841694df98ff214fc66c833306761adc16686150a52373610084b705913366297852703c658da669c7f90a7e1ad629783330d69333e0f18528999b42b4027c29b0ff21574027833306761adc66687f90a7e14a435a8615197933368f086390aba32ec24383150309332e8488eb922ce44cc8a6823d245933262a78ac6809f157429f85270c2a18743fc804f0e4a32f60a082cc809f157431c8cbb090e14fc297804f00b2061265dc7f90a7e1096b21833719fa149c28386a2883b109420e80de95e32bc466c4aa384c20b7c55149f78c6a27da4a9c8d312a602844834cb98b4a0e54a444cb7a9261084a31875c996b4eb400b4ca18ab6012264ec2e1133132664768fd48c23194c3084b1385c223ba552caa50b4e319a2c4d3c307f630ba2aecb130536088e2c4855d0b12088c54c4c9783de166a64ac17f030601348ea442b81f210aa642c48109e532060be817508c931ae86985bf278530be21f8dee91db0b8471542e3818e558a097c6391ebe0b8c09788ec985b10fc3104c2b85be2baa614c1430591309e23d88ea9653050c5944bb5976a118c23083310d452ed6220858f0d460ce42334b2f89aa07142564b299f5a037a13cc3d104f20f523d3c7a708c515a62b48464962718e40024afd85c225da573c1070335280e89f8403273d27ee89f939f0532100c14580de86a316cc1a848a185c22582416c2e112e1198616f8ae68c23193c635453185c2263a28bc6b70c41127616c8bd6889f12c4a36438f881e3f7a1a4cb9719610bb617a8661096a0624176432f8b622e2a130cca5096a329a12dcfe9126a13ba0d3c43f2ca212040cb84f3095a4e3c1d3945c82ab46c4a0640b984b20982024c1a700920e3c0d3804902aa18c4a428ee3089d012665881a70a6201242d8834904be52a2024c531034e0554741804904b6097c19787a90f4a1c7438386ef0dee127428b80b90fda12ba05cc0b91971145e41784af1651127642384af184d0cbe0d38807095e27ea12dc0490a62055474682d91d062ecc57e843f054e186427b8bb8809314c40d38e8316262e5c12f913f273e12c42da88a103121ea43d284130ea61c1c3ba860d0c221274178809300924d5466981fb2b1d0126306882d16622cbc12d8e250a8620c419780490a2d22860d3939f0b6a097c74189c31142280a589c531034e3a3412f8c2d1856150ca538b12972f0b645d849e787d644fa298c531034d12be31a913f095e24f626586769227131c2764855891e438a111c5511991069e0aa88551dc624f416b81a702aa21547718ccd140a251c5de83530236443429f8c2f166607ec1dd84f719a9069e614815510aa40044f381a7273e44342da853f1d064d4a0d3cee312262ed45cb811b03963a0c32b86c7034e061c3df876b04462ecc9e191e5096211a490f49e793a64e7c88685b50a7e279c3cfc79f27d930a60aa88b510a9308e0c48b969843046c1dd4bb785320a4c06f4b4180164e7a42ac85519520d4c74186570df630bc1538b3303f60ad40028f5d19a9215665483531d061e943ba8b4110aa4a9466b4b4185b2055465483531d061e9433f8b410aaa3a0c3d287750cae1bec5cb8afd03f61a2c18996170642045ca814b41a73e16d47bb4b258d72199a58fc40f13e92a4e03482c88b3f3d4427743bfa66216721dcc7110b3d0576143815d004300846e683b9077e37e24ffc4c70bbe19aa4fbc4c70cd125761708940916b11fc8f2489f83f6294a448c1fb165d22367528cc090e3093c028933490ab07ec59a455d8aba150c54d4823853e19dc390959e8fbb28049f289c2802f005c44f47c9802e1f723ddc0171119111600b84448f27005c3e44569802e15a2351c0170d450fae00b83ea86ab005c1aa4295802e0a52146c017051903ae00b80ea836b005c0da478b802e49623bcc017203d1d8600b88908017005c005475b802e21c2392c0171fe1059e00b81668e43005c7d34715802e586a361c0172c15108e00b84228d6f005caf946b5802e4052356c01724ad1a8600b8e888d37005c9684677802e482a2e4c01723cd037e00b80de8067005c019458f802e46da26dc46920f912ee5dc82d71285114e196893886a716c42d48b3283771304834415586a6114c0aa835309b606ec25d8ca919621ef41a4869a837717340dd87ea89b70d4c612815509b6326464085af0b1e09943d78ca10f7a51e464d458f898244fc64d8baf09ee0aa433485c90cd6185c64e85b52d06061c9aa8b2489b719dc2c787bd168232a434d8ec509b62cd234dce830e3a1ec4a3c8caa8cef0d4c0aa84c12c9e172e2fd866a8b1f0cfc1a9815504be17243de84870b96012c321858f191e3b1459a8a0701423ce2321c0f1015d172e12f895d199d172626092888b1f17242a18caa809716c402544db8b623a0c38e934520fa) (q (ReplayFast.packedGroup 6 0x2b2740c37b06d240a22c3ceaf1d02161c76146a781f21a9a7c2d199230a161c8a24f81866e10a2799cf331ac93dce98c92e529212b4e559839515a53dc62a5898a9ed704747afc32928de46727aad42719c53d4e4bc8d67039628b27a4c25916b53ce62058d1a9e6755e46c04b1f9e66104458f4f33aaba17d2791c28b0bbd3c5e20683251fcd3c4e3d2877506521454306934499bf1c7c675905690bb217466f443d9e1e0cdcb14945300aa02ac06580f3076a10f2783c47b12e13c0e21f8edf061e12b277cc69d0d6d3bbe0c88f1085230a443334eed9ff23c3c8468125024e1c9222ac5150c1a1152772c1171dc93b863cd8ee09dd311d46b142d385a632a2772c32121a53b862dc8c7e9dbf10fcb0793c29883045c2334c339866103c62047ab8b4a29521e3c0a1078d05ce3d5817312cd0f1e20683c69947012465145478512089a173c46d05cd088e1118546851b00a414641eb83be07aa6e5c5a91b953b7621083d890cf00ec4334cd180923342209c65308253b6e3278f728bd7193c2f544b9851212e2040c5a101010a3600e828c83d700740f540078502001a76cd6331e913b5e1228f809dab16a48b047c58f8a57da769c5b329f1059e7d281668f8b57ec3e2847516a13b462378bd29d9f45f48ca83691d7d162661783af01b604cc2c4494d86520c9c4a64c6b81b631aa22ec621258e1174b2d4ecd996611bc6974b2198f239e462e49ef8ca6193c5908dd513de028461c4ecb85c224526e0c6530c9e2e926dbcdb70a863702752cd2b08e625da751c2d913c13a56ad784509d1b061408281829c4b0a945d34dbba9d235823a7c6290c4e30320e8c1d10e9e3c1c8204a8b8ca6193c5454d5985b2013c16f8a7a9547189c5514cc99ab212d46b14cbd85b2303a645d2230a5d306e9ac8914981f303c58485a31615303e2d385b1181d3056326864f18352e1e16c8a4e955f169c5574b31865a598a551c62917d528065008549140915462a8804f172d15462a785610aa2013c16c829b182927ee16c8c0c8aa3332416c804f14da15445dc49f593ea2c8c2d28b3093eb169c2d98c8a908b3f5c4228e9306f23a8a477c48121111de6329864f18e9157616c8bcc8a9b18242284311854e232a169c46f1a49044602780eb8c72156c1a4404f8ff214fc2ae804f0c6a0444075850304be0c8cb21833d0d6e18842a694cd0b1d078e31a8aa281d703ac3bc804e81d723bc2ae80eb0222013c3fc853f05a6590c0ff863519aa1adc65e40eb8a9a1fe4027811103c6175431a89f7090203aa0f1c55d009e18d408882d31cbe14fc0f18311273e174c2b440bd8a4602f22b4c635059a19a40a184ce862330b4291856885a704442ae853f170e0cf44fa85288223013c31a855d0ff214fc16989fb0a063cc419194cd06220ab4310811105990c4628183109643194c3278b209547199c1458b2493f7013c16987798c6a1fe43bc829b16491de606c89fa896f034c98b85d707590b4e2a6804f1b7615742ea86350a7e44fc1698aa3244a1de2169c7f90a7e0b4c02e83330d6e12da169c53f05a6071c7124dbb8aba013c29f85290a0e187431a8e8c8acf36ec2b34e358c3a0b32712c7f9083a49b41ec45d58baa4e7a70fc54f195d385611d817c9bf3110c66a4dc784b2387c9c3858c809f371c0274dcd8b5a16ac5a14dc78ac21524655404f9b8e153c0278cae9b8f013c6ba4dbb8b4216b45c24cd98c9a193c6e3431199aa1d841888da899ab07fc0fe80328113163c04447cb89621f2a5c3c53f0a5d2ca62938af119f92bce06c80c705412bc630a861d059a04140a380d915452ad653285a715e5159e6dd85a7170d15362b386390a9a2a7c2a88cd48acf159c2b0854f15d921d643a8ab694d32ad453440898d46594a027c29b009e15745788b290a7e17fc642808919b2100c2774cd98a7e0a7c94a96430ff24a6c06f95f9075a333626184ee811314fc19b808919b12bc614d804f08421574203853f16522bc43268ccd064214bc72f8568999b37e46668dcd1fbe58245294dcd952215446444ccd9352154450045698a7e590c3fc85270c3618542b44b298536157429f8b29199a37326fcc5670a9e29844db8fdf155937362ae8b290a7e37343bc4b298aba013c31c87f90a7e524c8448cb70eba123414585cf074e12e4164814309ae2ca2666c031199923be17088ee999b007c100963e99974cc4af78598896f12dc7464c998b9e4e82551c5070442003a54ec653189527d63fc963902821c9225bc4b70595022629f808919f9013e14d804e9387270c2d989f48ef3149c9958528817b11643104089820a04a402c8c98809f15740278a9d11de333466580890a7e02f430d8779020a118a3bcc55d0a0e185430e861b0ff232643bc8aa2817b149c294833d1cbe04a4871814701b637e49d095f8811314fc04480bc9bf3036cab0929a9997013c6fc95412aca013c6fc95410a7e157466585289bf314fc2ae85271b9b18746e64ccd953a42b2551c55d0a7e590c3fc856919312a762ae804f15462a7429f8ccd244a078c6e6932b0a4d373630a85071d193336294962d1997187474a4aa38a7e2a8a54ec14309462bc43fc853f052e0a7c66585ff0b9206d49e18a9c999714fcaf8878b278657e454eccc9153a15446554a9d8c9a2a4454d8a9d19722a5a664c5671991) (ReplayFast.packedGroup 6 0x51cc43e42f185e239ec83bc25120eb0e3498b4bcd961a16cc5e64a13a0ce284a837c4f90ab207dca2f506d89f213fc571506b89ba35fa833c437144537b61968dec887b432c21e504196d6028467d4ab1a08229942d98ab088f32d8423c8902a0c320245af505b8312416a82bd33b03092c6e32886531635413e1d39010a08f13047cb8faaa08b036c0ca49ff81b2036c4ff495192a22d242d58b90a08316b42d58a548d2f1a5c9014fe18aae3c4a5b8cfe116e140fe2449216926319443298930a0774ff42d1940a9feb18d47fa50358996064caeb503188d641f2817d5810e3940b60f48290a04f0cec296471988ee1c62762c0ad009133be6778ec4a04b3ebc06e8e48a047086c10e8fae912b151444a502188221034506501f8b3a165c2ec9202a03b18d416692990cd110e625b830f262d09b621c826d00010a46148822698ef194c3278c76971b2e347798b80910f4724333459f833207142cf466d84c6036406e85d9110e19b26d6c01f003a17642eb8263075a167268dc199038a19a24a8c5b30b5a346a4a3c951128d30d6a29805324c602ac1e880cb28890b0e32886531b5a3a0c1618c34813f027c2cb501b8cc6467c2cb4db7875a027c6db471180321c4243fc47510fd40664fb8720a02f31e480ac5c51e21404e62e8f10a01b06d42cc500b838e128c9e14b839d3e2e0a388c02b068a59220f3c71103ce00ca804cd2b08de32ba625c635242130ee32686530c1230ec7f18c4aa00318e43de4ffd8c463c427fbc6271ad53f1627a8fc48a7b13dc29e4ff188060d1a6ccc5b116192dc66cc85ad16e131363288653189906ee2608f9703753f2e482880912013e7e7e58f9e9fd74e3c7004b839a2216cc5c14d978c9a19446cb4e4b88ea2cfa703c35926323fa2442ce4b110a0dec70341f18a0607c47aa4fe3865a510c0d84f8786b24bfc2cb4dfd81ba089a6a6c40309ad31ae7c38b910b522e02358cc6b0d61261e4c38dfc8ceb4b9433a85fe927700c46a644539276114c4a04fe18b6216a45bb4fd7abea506a7e5c8530b52241a7e4c38909d93f1eb0284ee892f180424b4fb787b20f5c2b580f70f153d262d485b1139d352ea2d83d69a87128c99681c7095131ae6d7968518d64fe2624cd4b1e923122673cce7284a350a299c5350a664422226c7a520fa4d143ba844c9d5714240f3c1e71f4d390606480cb0bc535362848fb69a6b043412583649a1f390469a8d7099cf3544a0b8d4c990f321c1b583851d55321e75b8373231d1e0e32692b486cf1e0c788436586ce534c1b2917906d645c2496c64d0ca22ffa1b3c367125906fe67385af0b622ce2025c04b037e321a1b3c36722ea0db48b6436586ee0d948c642bd857a00e2677ccef1a1e34fa673cb530b66339a2a3c547049d345638e877323de458c68a4fc58b3a3a642cb4d0f864a0ca46874cef864e0ca46774fc198ae41145b54c8fa35e323a3c1c64d26863f022aac5550f053a862d88ea09f8338e46a04eef9c723bba10fc28702b2087a7ded38f185d3edeafe85969f5b00bc7d64fb5a97a421a6dbc5d70cd53186328865318c1316e328865318b536b6328865318bd004eade80128aab36dc2a485551b5921ce43988929f5f098c0014fad87563eaa7d3c3a50b393e86a0084a89b1334f44048d889a1b194c6374b7f9e1a3e845bf85b31a193e862d785b1168d33266648d789f3f214c4854f9d80062df27c3c5ad0b6236d27b7d1ad1ed758bc6c148538b5a16c44c747e9813602543f4815d10a53d062088bcc9e7f10447404efb864e0ca459c4ebb91ce16cca064eb587061d7a740ce81046e08c48664d8f9b1e281a742c69304620742740ce61045639ba735c36921d933167358f3e930f261c7a3438987ea10b21c1c0dd01960a82116c22d0d250dfe860836f216d0df61bf8cc507120df41c18e969ce339c4714ce2906d20dec8aa4e71a2a23a141b7914e9c67095434983690872000471981a11edd39269d083469c8b39247dc83691f7d38367068e129c7738ec7228fb69c673e1c1b48f8886ff3314719837f06ee3ad2719ce9d070a45e2662ce71198a0de41bd8eba998b3ac41c091a4991f3384647840f1989251e4a38939081e24fa116c1a5045a0742160ce33058239d2714ce8706c63a2a1dccf510771261e1c2836f1e8125467b58987081a2542713c35925ca41c215ec2bd1c4e3a0477d8e289f3711847fc858e9f0b030c06782a0984f37dc652485d984e2b32422c84510b93dae205841112ad39de799841119e539ae15e8c1a905f20bc73585331ced3d560608715262d0ee621683f70f1603441dc4ef59d7e08c489a4eaf845639ca001c0030b313a6614782629ce345ec8ba83871d31211e42388de90b7016c1a2484794be298c4d18f6b14ad20be29a8fca900f21944298847105e201c77a885a9cdb039491e4e699cd239bc1b58e6a9cd30dcc1c291208f9b1f3415e82b920311f368c0910e850739c4891836f225909ee13d8283050244f218fd2e5063d00e601c87cc8f8f2a8c78845878b0e1f1c1b48f8487e70fcc3af4e5d847a08c4893836f2261396e1189138994b397473083631cb51f367348e6e84c3098465287cd198d39a673483631cd537de118803980720dec1b79116807339b48904037807200dc0004df59bea37ec1b18df6908b4adc7aa40ad908a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x140c79886390afe17e42cb8ed707520b24805867694ef071c9e14733a20a4aa464e435581821ccc28195411e6a3e940408a772c460a64557863506a92abe2818aa9ac463eba53bcf35018255042818dad204929b68e3870093e7233c23d89f891e7253c23d8c828f73592c239846f1ec11ab616f8ab082cf0b7c479409f8a0603047d2808113e60cd419e86b7013e3cd40b38c2d0c6a408c3dc41679e6a030419a85030d5a408c724902501b600b4a96848109e6059cb2847b9ac460a6416484a327861ee426180de813f030479886390afe140c7d28a6d215a17e404f84ee94db17e42fe84ef0b2e33341fd867694bb592c47b91050f5e1d1489b8457023e25b24f9c503018202043998f3513e51cce31c87271e6258b439949f39a861cbc6d649d3a81a307a4d5c6510ca62e7a051cc7118be319463e85c10145020616c808105be29ca453c9ab13520c94873481985be54ba3d5c5cd01a5172e16f82d90b951e1659e8784869f29641a78aa68ef31de43d58a628ef319541a78aae8e6b2aa452e45cb94ee11d4536449d81ea022c0ba8087090212722aec8232cae131c2e5449d824e119a227cc851ea259441fa842d01ee1204a0d41f18ca62a3a040c29b010218e43bc849d0ef202040f8943b08de27ca0f8c77903e22d1404085510aba11a439a8e8305b21db45e08bbb0f9e16e4a89844f26ad1cd623795ad05b21db45f18bc31dc22f722aec4691cf2157416c8bc308de2eb22aec37705b22fb45d98baf13a610dc611881886ef11bcaa3408185361de4040837705b20f0e603847517790dde040877908d207c461c855d168a36443d282d90e6e30644f08b0d177a2fec6e680a1072a0ddc1e140818ef207c45a2855101021cd45dc877908d215440f88b4501021cd445390e322ba0cd42c4473588d230e460a8734987310fc871945722ba545c6174c159b2a561416c8bb1081a0b649ab85b917e502063bc808110092ee6a6784752b89229e60a864f0f4a1e3461c8395114e0b646018475177130e616c8bf508ea2eca60ac2d9180a11d45dd40818ef211a40f88b451cf21cd4ac28fb10f36193c3d2878d05b202045d9954f17710206206808117d52e9616c8c148ef32e940f88b450aa21de43e34ba58aa22e9461c863f287218a45e54c398f5e07c45a2876d04ca193c61c4ba58aa22a8c31f81f1168a1ebc1328fb105b22e9266cccd91b9f2d147884dcda9023f9c1ca840717f63214abe4bc5890228860c685888e6b0b645e243c78e8a1cd43b6940d0c123a0c2288b5d14420f1c6784c9188223422446c5ef0bea32442da85bb20e20e344468475081a3402648c5ef0bea16d4838838d1a1211d443c8c909a13331c2068d08967b16ac2d68e4b1645225e31c93388f9b193432890d91d0513ae2d585ad1b9a2cf459f8897169507c628180c11f0e3cd42a8863903e218dc27587cd1b9e1ef424395e90f5e1ec43a292052a8210a41908215055e0d043108051086a36dc2288b390e39373e281843f185a36a406c8139000536a67a28fa08f9b3cd40f884eb0a0603042a887cd2a8240923e6c503100a18e472480dd000646d406d86371546318c09c84592c2a1f347888bcda1822f32275c1f11e6a030428184eb1a875504682c2931f5d13ae31c81f10c6e3cd4060850309d610fc6d483a90d5e476c06946afa63a5882275c3350a06392468290c70d5e41c48e8919f09d51abe1fb840309d507c631c81f108d21abc3de8e791b591abe0f886af100b0b648d84785991a16cc86846af88d239e488142c3900a32ba0f8c0c10f0a55040f8962101a507c679a863901820b0c3c295410d5e350c2148487240a2a8c2818f87064215442ec863f0f5e1d14157826303e201446db8f111672432c7aa4db79b6e3a0a6a1d2050982411c1d4964f01f2460a3c2c2c31e623cd40608639067a373c3c280d31bca0934b108d4321d9379642a8129005a0a4c1314785887e0cf428187851bc943b601690ec8f0b09346a1817d21da128c08787852785350e21f845f1a86060a6f2c8550252042433187989b9f3e94260866b2c9e3d4400542c3858636b26dbcdcf1bca0dbc6f342c39e6a0b0a4f5c65313d50b0e0608551066a2a8c6db90710b6a0b0c5518f1121820b645e651099e1606940e8867d0db2001a883d0c11455440e06083351e6a1ab621c8db720e2175c14c86ad085a595a3d0c7a10db943b60be84a327a64f0a873c9b1226e26b27aacf5519f13416724902501ba07b40014c8d991a11d468250d988ea361a868cb7708ea2cca720c3a70fd60d1c72090cd87ee1d02865c5ad08ae04844e3454d8a9a1db27aac5b316d136b606085032a82481485385d91b5a098c7aa50bb871a42ea863c4592bc543062d685ab167542ee2da9070a16f27d42378b56a16317e476b50ad8bee47448384b0baa0e2c2c2d68c1895ff16bc2d88afe94ab16bc2d88a548e67588439950ab94be16cc55550a781a641c413180dd27410bb66c18a2d18ae0bb45f8442f818e10ba05ec0bd21a53ede4e68fb6a1270f040f4466d8cda09a2848c63501b22c92845c0c72a3d42069ed84f29d230fdc1fa866a85830b04748507994aa29940e68a5c802b0c2400a868e9cf717642eb80de9c6309649b58eda99db1d943cd8e3085b70b6c5804b39967233b42d98b58967316b42d58b3890fb) (ReplayFast.packedGroup 6 0x2404b3689628ef30cb46f6868b1211167e0fd91f088f70a6c229c2df05c223aa1a4c1a1009e000c1a48c2305c2264c4a084019e0e50321a4c00318460b844bd864d281a23ccae681fb23de517c19384f7128508764a6845281cf18d49cf85d9043a039c54941a183420d240018a1486070a6414980df085a33320d0c1a111c20d2400186390af20c0c240908105be0b645c38a6f14f226941e3c1fb01423c7a1c4c6091fc50c0e0d08349000618e42bc82df05b2293c5388a6f14f629e40fd8de11bd90b0e326910a83430d2400181a106060e24a708469172e100423d82c311e610fc4b9896d064e2102181c1a10692190c1818389990a594414c83888607000c31c857716fe2a8c1708f111baa0b6460d41a1834211a41a480030c7215dc5cb833f05320c0c1b2931909e10c0e2348fc883430d2400186390aee190c1e38aa303421de4b2741a18692000c5cb8b7f0606167c0d04303a86a3c443d786510ca6316c8318c3e8343000c19f944f06063cec85790e920f606840fd89ce8ef3000c1a483c705323a4421643038606513a1e3cb7f281a2e5c60b863f0f5e174c3bc83c715b6301c6a0477999e2418c68845d385b2274a2adc0f70859153e14c82930106037a1a4c5d3000618e41a4855b0a9e27ea2e9c77917ba174c04185fb2cae19da3bccbdd01061de25eec29b11c22f742408c852ca2107c64a8083038e19da415c2df10552f7614d80030c720d2416f8bdd08de2ada643c6531a2931f616c8bf295ff0b6457f440188c61e9c2008460980f143c6034c71887e3eb262fc3371f3506de00e81b6989714247d347ef88821fba594c3371651311e2d38dc69873193c65c41d38ca256a20dbc02903a5023e0db808e90c303744304c2385c22bc202fc46500be32d2576ce590b622862556cad915da07345564c19854a0a9c535477987d619aa358c43f14421ac43bc4c158b7631fa173cb7b16960b9c5ae4c07865a0c9c6514bfb88ea536a16dd3e505b52f76567940d14ab29548554bc1810619da5d9cfb3272d2dd63b890db1062147455d81f716a92bc677b8ea11ca52b76af38c3c95b711bc192854c953f4d5c9c44945897e0ea47f448d198fe55a42da966a9113189c444478ba2ba434c351848e8da3140c2ce8c9901a515362a687af0c7e18049a4454d8e8a1532202c6530c9e311a1aac2df159d058622b9137023e0584468434d99ce11bc4224081968a1db2001c081069a4e7c31a835508d2000c31c86d1080a1ef45d98a03227e2bcc2c484ce880b02041a6939f0c6a000c20246d18102000c1aa834d0da24e7c31a846917662512368d39f0c6a10165d98af0869b0d54368952100060d54368834d08d202043c5829b05320a4c21485db0b1213345ba8a9f080a037c56acc290286090c0c14a9f8a5e09143808460880b56d46d784048b133804871915d061e16224fac33508c11e2e00183550da227d42a8878b1772193416f8adb17762a7c23a8adc8f170204001835508d20d34368888d14d217f42fc818f066a56d40c18185028616242668b752982101433b46d1869a0d54234800301021544368878b053630e45a28d9511e60b0c9a9910b081a21123c5c35508d21e2c4a2c6a709e51e2e040835508d22b521a6c3550006154485b878b128a0d343278bbb1d4a0a6c3dc478b86aa18e43de835508d21e2c14d8bbd85323f24279478b86aa000c85b83551d9a000c6948c790aa21e2c8048bbb8b724d4a3c5c355010211a4b16829f052e088461484f309da17f464a841f0f16428c0a08fab09ad2abe21f8aae977335a423a8cb295b753ac56d4b7590fe201a4facb7508ea27d25d9c28b05361ae25d7c10910ad2e7e0d28f0b0d2654740e84b3d828e110c2324af18bf2223256ac4f30bfa223629484b9001d0d56001808106aa18d49cf888d05161ae428385f90a510d56001855106aa2d1480b46d1aca2321407c86d107ea4e7c2169625053617f417b84b9185129a6296852f2d12003a446c635273e0a2c35c829b0bf257bc00785288f9b12b4b4284a88f0b569427747799442434a39ac2c905560882275c52d15e2597a1aac0030aa20a6c63c85c50c7e1ebc3b682f985be1de217bc4812ca2321470092bc841756d43cb41d7891e3802073c6150c3a312c592409f89460b32001c09f0102140c1aa80c1066a0cf47d286b709d611a4a908f31031e2cf45cf87cd2c460c842a880e7000609443c2876d0f4a1e6c3778737111a43446468273014228aa073c0810a060d5406083351f4a0cf435b809f09d654842348f31031e2cf45cf8f872c463cd485685f90b2e034c76b93a104a20f6c13181d701ce29a416f8a8f15aa292c4df40e7899a1f34a90814f05be1cd43d487a50e0e1bbc5438a59261a4fd417b82f904e601840738c8704c23b02073c65b1d4e3acc73980e704151cd639a847515292cf6b208b3c94d30b7c5344b3d887e30b431a8aaf9db23e82275caaf01020d5406083351f4a0cf435b809f0aa22cf479a8b9f0b8a18fc3d691bb09d6318c80a44eb89d63d525cfc635273e44fc25b82cd2116071c3e44b3d9e6218e42bf85510102097c2e2863f0f5e2abc631834f85be0d3a557c63901023cc47d280c10a06027c1aa833d066a1adc5578f35185a18d421f9623048a000c59e8c291bc92cf67d084a305912abe1aa8fa50102)) (q (ReplayFast.packedGroup 6 0xb6a1e1c6250c9a0a6c16dc1dd1e2106863aa83c303420b6c2368818834306843aa83c722091d561e180770a1e0b6c3aa8a7f172e16a4237941f22091d5631c84212112525c23484b10b9b46f42e5c5b50ff50f1e3db876b0f5e1d543a2864d297e0b641e343c385360b641c491050f5e068416c81dd0fc90b6e16c8f6883430b6c16c81a10b9a172c43d84691c0245745cb83c3071a0c8423a8f2f180921ee0d081dd2819172e0d081dd0b9517360d081dd00ee0e9c43d85cb8c722f5ca0642db85b2068403b81dd05b6503428ac46905c20e24700945d190a246216dc1a103ba0b6c03b43899da22e5a16dc3a7281a11a470090090b9a13ca0eec5a91b31068603b829b0342150c16c850f181e0e220d0c2d900ee0a6c0d088190c4a1934a6885b103ba0b6c3ba87b50b96441216dc0770a2a2f6c16d8a7090f7380428a846928e121b679485391e85213e8ab8539222521060908a24907b123484448138ca227aa28ac43f074e0bf47d58321005a3f1428a47fb8536286a3fbd4970842595c26286768fcb1db49a081fb16351c5e21083e1874e0f822a1c421199a4d8414f8741073e19da1e3c9c1160e2c04582846d0e2e340c0cf90ea83430e9c3ae407785b2068403b8111179207cc5e5862709ee2eb457f91c48343068403b854305b22f2a0d5cdbf1079068603b811103e606ac16c8bcb15fe2e6431384f722c60eec3b78117078e068203bc2d90b5e04440f98b97064e01dc3ba85af27da2e723a7c059260e04a236bc2a71c4918f640796788c1f131c2a745cd880e0b0a2adc64d1a19137631394ec892f04841eec6d722090f1eb3084352ca506864ea81211785044616f81110006068456242118f9e1e6c108950086870b7c16c8a6e834304440d080030c720d0c2a883c7273e16d416f8a55092e15e41ee86531bc207ec52843dd8e3a1db43b9879b20f20f745564497a73e1734545871d0ee6125a1e3c1110342154457f82df05b2293c0fd85cb28510e262e5940c868704440d080030c720e2402782df14aa1b841a18475078d125e52c83dd158d11ee55d83dd14ad0f1e2be8a5313522a4432183c686870d0c57083f98eea4fba1c4c1a102222bfc1c485cb0dc10e262a18d5886872b5c8b182df15b10446001811100960d0c14d83890ca631421c4c00316fe4e7c2da804f0eda1e6c2f78d6e8687000c08881a100960d0c1c494108687000c088874f053611ec5bf8f110ca60b645d141118aa2044402580030712000c14d8b7f03420d0c59f8d01092e30da1a1c1a102220a6c00183f916fe11a42ad8b7313922c745bb86270ca60a9c26e83431e4e10d48258b508ab7012c9cf85b5227e12c40888469034207ec9a0855b0ca6517c8f7860d09ee0c841968a351a6e45742098d848ab71e6c2f78c6487f3000c5bf81a1296207ec16c8c0307f22e8224bc4f703f6194ca2f445383f60b64488892107f3194c7ac438988ea01220d5c2d91d95044602580031942012c001829b16fe50a40fd8111168e2d0ca1c87af04ca2c52088c0490b5e114a025c04b009e000c14d8a148097012c08880031ae504460888003009633d2088c1a10006012c0d5811085cf0b8448341ab9ac211d465441118006012ca0685b316c5012e088863d009505c60fd8dd082d705c40b581aa8097012c0018b830342044417384751d062c9c0fd8d1485cf000c5c18b7b03f6321c634404b82220b9c1c484750c9a000c591804b03f6517c27b8c8887130b9c0d08cf285cf04441c4847505ce2c9a1c4c1a10c9a0b9c5b983f916550b9e32685af0f4a1dd432b86fb022211a417381fb0d16517c190860f18820ad2088c1110712000c5c184971696134e0fd9428892f0e240018b83285207ec59b845389a60c9c24b4389a20a1ebc326940d297e114a173c00305360b9c1c4847b809e26e21c4c2e70342000c31c8d0f05ce0a6c0018b7f281a29046a0834982423bba173c11105cd0d0e27b8ded02420e22173c2e703424002173c1a10536000c5bf940d285207ec17341a1800618e40d0834908f60d0c2ad913f273e0a2c15080f901ea32142c08049067e4c64056455b868611ec1a480030ab63214b2883f50fca2bcc26b47e589023ef443d455b88f6000c16f855b15891b86a0694a32851156e23d80030dc206821a1c47b0342000c2ad89f7273e208c2fc85fb053e00a400c80270056021c1a191f31d89156e23d800305be2b1400181a1069211ec2ad86e185be013c14286e1137e2a3ca518ecd06222afa370ca550c9a2e2c52c455b990a5944240841f192a050c17b938f09ad11ee0d0804f00060a6c5bf864308f618d489f89f70982346c9cf8a03053216d414980df1096156c9a988ae8ab7212c0018b7f26a620dc436884f10261b8444d447b8692000c14d8b7f0342013c2ad847b05a650346888cd115b6350223dc00303420d2414d855b009e11ec2348bbc88f7000c5bf847b281a180c300945f0fbf07ec5b6447b80062dfc23d455b990a594424083f50ab6060c4ac81431f7a135a30cc6f906b911ee78894290c0e0acc61d44538b5e2cea1a4c45308f60684001834913ee280c14c861905c21fdc3bcc0e701bd1866170913f098224c414c8a0313ee013c3bc80e701be4da43fd87df0fca04dc27b82a70c311de65bf871d0ee621043bc88ff12aa59b44ab484192ce) (q (ReplayFast.packedGroup 6 0x1dd46bb854509ee53c459a41718c9a29345ca81711a3d18161978f271711171e21f8fa08a2b2dfca4a873e8a2713342878f6b0aee07ec87e44d3a0d20e9c1e3447998ee0cba0c8ccd7064e344a075c0eb032206fe17087f08323064407582df1039064607580190052143c104819102224d840df85a90b6220da0dfc1910a1e03ac00c802904120444388850f003200a41048111037e11a4279840726c21fb4425804f2216223a0dfc50f003200a410481110e221fb44258c85080e033404d82f7273e16d42878019005208240889361009e2a7c788419181d606442d485b1053620da0d0c64d14c906460c880eb0a1e006401482090e2204420c8c0eb009e1fb4425819108d228d441941918fda0344066804f099e44fca06889881d703ac0c885b1092e064407581be8323064423c80eb06310646075804f08f211a4269819108d2125c6268a34832306442878203022203ac397915d1c02068447b8321071a50642e3889a89a70b840758191055a11e4234850f09a6318c0278a351205134e21f915d21c638043d38513005a082408883c909e511e602784790dc203ac24b81fb0322280c4fb96170cee059a23cc04f281a03ac0c882ad09a6543a156d39f140627dc14c90190ef1064607581910b62125c0dfc50f05c20a6c7cf419181d606fc4af81bf01d6013c1708955120239640c88514837f03ac02782ad037e11e423482e1126228d20dfc1bf055a44fc25880eb009e0b8449889551e22231c48288fb0c0a104a156c0eb0c7206fc31a913f0996215495582cd055a123c289449785be0b8446f41bf837e03aca9041bf809e5034075804f05c2255448740eb809e143c07581bf0406044431d85b112b223bc2a184970aba52aa24bd469092d18ee07581bf0c761a942d181bf0c76143c075820302221a940a7804f0c720adca0683550c6a4e7c501913f13ee346c2da867716821d6c145858101c203c407a839d07b23aac190885b051a08845ba8123173e1e6c7bb89ba8d4b3214b28848107ea32540a18b4109ad18ee075850f037e080c088820f0fae168e16f8910858750341aa420f8902068416141bf81d6143c0d3863b0b6251a431d80eb0a1e069c02781bf0b460a6c10745a38b6216a44ab86a4837f18ec07589570a1e069c02785a3220a1ebc3f28543037d168e2d885a90b46143c74f8b8f17261a7438b463b81d622bc31d8469047f255c27684f307ea08fa4e4c9571d9918ee075863b12af280c4fb8bb6915f03ac3eb846909da12fc2618bb68faf03ac397863b809e50344e744d3809e134a0d3cc852ca212041fa81a7047e27dc5a0423f95aa135a075c23f115e03aa24bc2df14ae296c24b89a2895f12bc2b440eb847e18ec07587d68ad3280c89f84cf0ad22bca3ebc9c9047e18ec027850f28524ee43eb86531e221814a338b4c8ad3280c89f8569099e0aac7448c288c7708fc31d88af8b6216ba31dc50f047e080c088804f13f611a431d8bb50556255c2b48bb90c9a0b7c52c81fb115e045c1e14569940615a2532c1fb0785255e287823f040604444fd8469176a013c21f915d064221d40f48957177107a6155863503d250fa528ca03227e286e57984ce93f708fc4e485af85be2962107c5b10b523d245b7849716b106fe2d785b10a1e06fc5918efb041d08fe11f829b0fcb16c42d48b688eab03646148143238e58e414d8f9c8d4b0a6c5c9423f847e1d54800423f809e50343aa89fb009e273c9cf8a03227e16d425884cf1852050c7fa829b047e385415681110d4a0a741ec84070fca1d943cd87af09c63ddc9548d9c8eab1d5450d8a512b262d82528c64d08d2013c51ac1fb23de562c1e14715a1c6049421f87a722ba2abc7008c2904361c5250dca1b142a2ee250dc9eb17711d563aa89fb139e28569cf8a03227e133c61481431fea0a6c10d823f082a38541568111024e079a4fdc9cf13d7280c4ead13f13a7132c5db49cf96da27260278954883f03e406f841f054126e61d08c9692b316c42d482df14c9255e3268f2692ab16c4269420f8ee21d1422884570c1a083a488ce2f156d22be788958d23dd226e16f8b1290f74cec99380f707b121d67748caa90331d2ca5b4389899a0e2487e416785c2059a103c0290032081a3aac04f2819183e47684cd2322503c89945d381b2036c2f24331828605f218fc33127760e9418f45159e2250a41598e3888db0acc22b44538556086c16543c79fe2165a1e1c71d29c6517a1c4cf33254a332216dc58f1d79075e1c191da81d70b7c43a407781d60b6403b41a1874e380203bc07723620684a469428834316c45814155874e075a03bc07717da529c5814077834201dc0aa82db08d20e2484481dd0786594464284b107ea11b44d589e517562c445ff841303f61834a2f43c380ee0b6c234908903ba0b8422988f885b701dc16d83c32ca2120464283f521120f1c236c4c70c1e106464a43c782aa07742e9900716210f0e04181a11356055403b88970fee0f0a16dc1a11356055416d83c383ba1f1a16dc07726f21fdc63e42c389023214a2e8e00834305540d080770a2a05540d08bed0b4637043e341a180ee06ec5f9415585b206840aa85b103ba0a6ca6841a185b201dc0d082db08d242240ee83c3190a101c1618bee87870b8448c42db85b201dc0d086250c9a0f0c47084812112) (ReplayFast.packedGroup 6 0x280c39884ce90cf014c3198453221a5254379485583f6240a0b4cf9902d2398a425ccc9285a3cca40bc16d02ca385a3d3c429217e3e4472a8169128d146e1308f331c664084885451385ca251c38190bf02e343cc759868910cd0556326865318d1014e14d8053000e03ac0aa863501cd0556287903b18ee0e5c3b687cf02aa10fc42a8def071a4e046be4155872e004c6c14053800e03ac289829b02e20554630850f0a3618d489f8eab18d612c40e38137059a1adc19c81af0f4e014c08b846907b2101c38e92ad0dee205a28dc50f1ed6133428d481796f207ec40b451b800a15dc2478759235505c614d81550aaa055463081710a1e31ac6308f6b0a3505c62878c6b064205c2289c00701d6143c14d85128ee7036c06c85e3192e0eb401885091f5d15565018f088a37146c811870105924aac232451b8eda1f3c38e87730a1e186c27a96392556119419086050a361554ad58d492b7520de265913e90670f1c7f448198236265a3d1d5e12a591de626195a68ec712fc1cf835681cf2c9484880e68e630914aed441b81960e8420d87408de70a4c122800f1f5d184e23f92168bd310fc84f84d32c3e58e22c1c2090c7a00b409490d28a8313dc2f44515899a3dac8d545138aee0014247875908521e4c8d245118c6657aa22ad61f14ee171a0f3c51120f906e62dd8782800f001c3fc809b012a009c00c8029012e03ac28781b92cba214440a809d041220e40d282a70b62045c0988c2f07760ad4b28889d0c1a1bcc25881892ab506e600380d10186026c04a802b0032143c0f394950c661af4218834507a606e20f3c00701d6224a003c29b000e079c4ab965d01d6143c6358005082b1054696444d897e51dc3b141ab83f606aa20ac415065232c220ac80123de1c7415987730e8e11521d1c5b10ef10d4e27b83ba83cf0a6c0f342658b523f8210dc64d1539079e075800703ce086c886853f04ca3594653832908990996132832d8b52160c1948e830e3a1dcc3988caa84cb35d427b8353065215042d88b688437143c24387bd0aee00146f5850f000a31ac7898cb083cf34b488692170a7e11a40f3939f227e16d42588d230a1e012429f8d2b0b52104427187a30bd9079e6918d2709ee079c2d48c931a5e104432441e796b235442d881fb0c9a517a0dcc1e703720cb41948c828373079c28780eb0746485c234910d0a7e18cc28a81b90092086c41887770e961144b31860914561344512421b8a1e01246b18cdf1ae906e628780eb0746485c234910d0a7e14540dc88310eee1d2c22886090c2506e66b1850f01d614540dc821a83cf079c20a8c9283cf143c07583a3242e11a4886853f0c661454289826510621dd4287804908520cfc0f393ed1bc630cc62a426599d2351469b8c4504ca33b2289c50f01d60e8c886853f0a2a10a419f88190436144c79348198852143c19f8b551a8a144c19743a388520cfc24383a286a73a0c59983530ef307eca2f47319a164a92387c05524c5192632685bb26ad160e2d4870f285a1efc38e874b0ee6160c30693e10aae32aa2c1d4b71955150679386491d0511362a085a91ac6372c79387770c9a18243a5845108d247946b441b98b52143c387942d0b0611342ab8469112206e22c1c5a90e1e1c743a387a50eea50b48f793e111221834a5b45418a82155c66043d786b2160c1eb4711a4de372a387c6070c123a0ca5b855700d5192623586131062182440c87768c77305467945138c9a3a0c6488de2843710a4287833f043619347418de31a3a369210dc50f0f4a1c743ba87471aea20c4226854508d2086a226c53f0c92001220ac329064e33921d1ccef0f7a1e4c8ba421ba88e327a102d0e121ca0dbc65241e79e4e3c4c6a284d11a6d06e674187a50eea113428d84f71935001e28781a7000d05c60028604800f0a6c00340b18b622daa01ec03d277d001e102812701d6053c11482b705ca1bfc39880b1000e05c431a939f140644fc20a82cb21223be426741719042176c1cb83b7022e208428780050aee144c2498e0723321a3c8d083a3073e1a8c10d812598522eda058c205024a049c075800701623aac0f386b702e102c641081170e22144a003c205104203ac0a78229056e0b9437e870f0a1e02c432c913f2782001a0b8c21b287d001e2148793000a15dc8b2908f25de06e4003914b238e44c2058c205024e02c441080eb0a1e31ac00281710321081614d80eb1042143c102903b0c76552c00285770bb60e5c3bc90d3064218123f2c1950b8d081614d82050c77280c89f89eb099e050c70a4205904203ac2878205029e08a415b82e50e061a2400285770c7613347b58fdb056643f43f282471d7d1f9636e926d1e9918ee21f9069074e0b8c8f18740840b2084075814f04520adc17286fd0d56143c21487930c764e7c02482050aee3f4c8b29399206e050c3ebc2991cf518ee21480eb0a1e1e4c31d80050aee3dac26691a68c7703ac28785150c751f26220831e8f27323c6d18f3919c11de62668f6e8e2f41a43f5806f213e0b8c0e287c88a27143c6cb8c6b000a0f0c0f9851316d51c463c98e4088f3143c23c8b8c8dc33bcc8f78f2703f62e120b8c64d1d0605c45268da7172a347c6e181f31129064630281910f4a1dd4302916303f62d241938b348c77143c86983210c7a21240b887a50c0a)))) (q (q (ReplayFast.packedGroup 6 0xd841a2881d013a08842fe81f9184e2162073c821000e00ec06780cd005208843d1403b8c6600ec322809d01ce0584323847f2cba05a4003853f08d2150c16e850f05562bc410e851d0eee1d2c4a78b31119d039e003803b013a0584319965d0c8e11fc322853f08d2143c4d78311023a16c452a80e70fd10c4628785430509047618883b9023a115c3a4877510620f8a1dcc8e3054e1e9a073c69d01cd0c464748abb150a295c4d684f70b6207ec61040e781ce13a41f04161807602740b083b90a1e001c175965d0c66191c322853f08d20c4463183ed05ba23f44a1894b125613dc9f2862b054e48ca1f6c32908a21d243ba87f303f2146427b82dd12110ee6319803b2cba191c23f816902c10bae319965d13ee175412f805f011d05a616e895a82c300ec00383b90c661914323965d0a7e11fc2348161113e2a5c4728a83054e0baa0b0c32902c21d243ba83e302d220c21f1c68b14c10ee6319864708fe001c55b4311886e0b744b642e984a2584c2f742c5a68a18349a841f18c9a07c215fcd4b085109fe3158d268077001c287803b221a0afc003803b04fe485c31982c50b622c9c2d8846905d20ca458c8311138d0ba62d886bd16990b1690b86330d7a11a4174864d058a3a0a174d217000e18cc35e8469221a14fc07442c59a5e0ca4517831118b103a6a2f87a50c1a13dc3ba80e91a4e3c4c84381210fb903a60748a9a84ff485c28786330d7a11a4886853f04fe0afe257857a84ff07e444f94a30c9a03a40b4c5b114b103a63d28f130eea11ea01dd217013a1cc401d8488811f18cc408403ba21a17e42fe82972c4e001c2878203007607e416e910d25764e7c31980070a1e0adc0b48e35011e1cd4616408f899a38ac302909b1cc6435487990ff1ffe0884074827f07c600b4047819b20b105a631984a300be115406d81c71c560d7c82c8e6321aa43cc87790dd05d20dbc495403b852e443495d80070a7e18cc40b803b1c6a03bc0848129003a58c201dc007221a14fc40b92172576143c101803b0bf24e7c2fe829f2c4e18cc15b84a300be115406d81c706be0244321816905fe0afc22d8621058a0ee4130888502da32921dcc51302da398a048c3ef0fb100ee88685f90bfa485c95d96270a1e0aac01d80ef031a102415f83d9077228841d9403b8556143c56b93b903964e7c31984a300be115406d81ad038e53641af87fd0122395485a90a9214a42fc862803b10d60fb413e883e902f231447188df035623c2408c73505991ff62878ad7096a528a0cfc57b221905a6266850f040605a40cf47e9908e294a3ecc3b50e811e9e15588e911962312398c09d0d63443431982970bf23b5c2888139008518167118e6282d306940b489b3137e12d44d8419f8a1e080c71582ab118a426c7cc819f20b10ee6155815d03f22a9a155c1fb05550c368108e80855707e446f40e3831a0c3204ed10d000e210a029c02d05564072021c5991dae003a003c0eb0a1e001c0298019004e010c40a8129012a00640148097013a08240d24043a92a014c06880cf019a030c01580270032001c114850f056e485c1b0808508d2181423f812926d20d143ec83b90bbe4e7c06780d10bbe143c45680950002006401583450ff200a404b820900861ac407188451ebe339a071ce1b01c63df47b190731c351ac63fc88b3106a150442643b98186006404280cf004e02649bc83b909161fa2302c053019e525406886050bbe4e7c0618431003200a428782090d62230445488b7107621a445e84110b6e07ec87b46b18a1e014c00c94950c0a22b479687f9004e001c09488b917761ff4451884d10ca1c64408460580a6026c0138099000e181418396390b391816029949501a2033c04d80991fc9057e4cd81ab11b5014e14d805281730624b3740538e62001c02982ad01d6143c63586052a961ea43c386b10f4e057c08d8a4d13e2291c05c89d08c0b1cc4075800700a60ab43d3815f0d9e045c2878c6b1002205c1908605285a20649ff481788ca185c30d87d78c3e408c16547a7800e014c39882ad01d6143c0028c6b10020f0c0fd8b6a8e63014c90b847f221a14fc00382ad0a1e1cc438680d715da19347ae4731a42e11fc234910d0a7e0ab428786f316fa31e43d38f130e62529c65647a78a1e2df45328b4c8e633c4c59346f38c66114c88682ad0de51ac64cd89a1126e267405c890c8d531334053466fa13e41a425181c51e8a0b32245ce451c190ec606583a1219a325a140d10d0de6091415594a080a7014c003903f091654c4075812d0d9e3d4c7c74147a73e20dc3eb40e7874e41a425586170c3e587c16640a7a27e3dac7ea4065a8f64a9202fc0690cde051a029c73100a618cca4a800701ce001c02987310a1e219c3588053292a001c39888670852176c63c863308a609a48869217045203ac15b84cd0c860914124824d294257843d186a901b606b41d8835f00be04ac094803502e20984715884b1102221401c8e71064e05b40328281194a37d40fd80a682e305c4289816d1d1e39cc73f922d1c85144e85490a120a248b485241718852144a02fc4cd0852017c190884b0f4e205c17289470e0605c2433d10d07de219c44ac455112309141644867a21a52542668299048a52843d185110d5215ac06d90490e811cc6029910d10ce280c4ea84cfa27e) (ReplayFast.packedGroup 6 0x485c0478179094605dc31986bd000e03fc0ad94a10546068474081ad1b7629046c680c51ac2314426f81891ec906b63028e231d5d06865758ae5136a2a245718a5f20da2b442e0937a82b708841e0815a8123008c01d809081d72bac25a8ad08123485c31984891e7a52548868007053e0a5c2fe808f00be115406d809101d60b744b840eb95d62b945718ad118722aaa01dc6b10047008c9cf8a0300763c8c886921701d615ec2b48af3029e44fc9cf8633056e176473d8503011e2d040708177094605e407881ad03d219bc1108b9f0342283c4dd8a37140a102c74041a18c6603ac89f910d242e15ec28181ad0cde4e7c2ec808f02f2128c0a782b702ee07a41108b9f096211a429f81a1163e270c1868ab0835b1c0425083be83434e7c2ec808f094618cc15b81e90cde08845cf89b3141a27f42068e8081d74e7c31981e30bb2023c183802d0442577a01dc02303c644340a384ce8047008c01d8043221a15ec579863301d606ac16581a12d1106ae30f8da88343443490b857b0a3e0c8463c86330d7a11a429f82cb0c42083421a81ab29e64d140d08d50835706ac78a856708a21d243c0835b1af616b45b341ab98f206ac9a28d2a835731e40d0d3450eda339c9f340eb808631e488692170af62bcc31986bd08d214fc53483831d6a0c840758b45032202043cd8d810342442ca5982131a1103ae075937f0d0e0b2a0d0cce719e2073469d41918f7e1d2c0b893452cc6419a0b8c27f19ce508c3c1403b804600ec0cf4163956a16b42d08a6281d70ccc19d86b68077485c24484eb242e443428f803a80874434319838323b63b5c02187010d5d00ee319833d08b20cd428b4023a42e00ec0b182810c7208a415b814f05ca1c0c34486fd249218cc35e881b242e11a488680eb01fe008a0b1c17711224432075ce15048a050c25187011f41011e204945280472df40038229056e3854122824d2c4e128c01180eb0a26058c73f92c51ce5008e2ad87bf0e96176c0118d6b1b12011c2db85bb1b6503ae6dd80c5948204846a040238ab61ea43df91bb0e9635ac6c492e7148231bc6cd8d8d00463502023cfa31f5248b47be403ba07e443444a910d0502206c01d863308a609a400382290c720adc2668047031a2b9c17f87c11ae636ec1228170808f1334319845304d2206c114910d0c72001c15b8245049a190caf087a3033606b40b88dbb2212290201dc867207d00462ed83971cb647847614007807603ac44980c5008e004401d800701d6143c02489f714064e7c10195b916821574145905d0eb6321405485811cca03c487a816106de0f5c87840eda8ea1472062c011008e00ec00380eb03220314adc850f040605a407641918076001c28780a9000e0044075803b008e143c0b4850f18d610520b4c481190a594464a83f502860bdc26b820f271d03b62be81610eba32dc076835921e10586677833f21d103b6033909d0bce13641db875d2926106c21094970cee165487a81ad038a437c86b86d301da0f7c13e84168233315c1538fc081d306d42ff4047800e00ec0628046816304841898c56808f011c008803b000e03ac2578119100202c4adc87bd01d1046625795b90a1e080c0b08b950b6215f408c4161900256e4287820302c210fc0b4873b08f23b941e141699002143c04f873f03210586287962f099a15f487e409f8e2e427c30e8615013d039e3f583a70c361854357859a808f03ac003803b2b72011c2878c6b01ce4e7c2da93410f3617bc63d94150ca60f0a073c0eb0076001c073415f82422af2073d5b90a1e31ac40083c328c21e94a2f86ef09ea039ca0a83e902be5014624415f8f4a19fc37782e907d1039e5ad812113a1011e07380eb0076001cadc850f18d6080c008814f056e011c5b5815f0c6a221c63b850f0b02012486b81611b4254d46e24161a0de096463d415fab72143c63582030b020462073c0eb0076001c073801082333784532832f022e0c8486984cd1ed643f2073c50f0af22dacadc820301ce18d489f8569087e19bc3c98feb0fc243d2073cde10a1e31ac19787a503220c843ba82fd0711011eadc850f18d60b94412882714ce2a344de86ff0ca60cbc1e1945f008e046427d84fd0ce5031628782228023001c01d801101d6031407382dd0abe2522073c8f514ce26f40fd85b10236039c57c939f04be16d457a8a8d09f209649ba831281cf193432b86fb06262a32062c011000e00ec07580c505ba07e448680e71342097c0af893681cf16c4326945f09ee265a062c8f514ce26f408d809d15f2097c57a81ab151902762d881a08023027401d80eb000e04742ac85a903f2143c1018011025a1b3c6eb83c2802303ac01d809d023a004401d82dd01d624342ac85a9018a26849cf85b502c103162ac864d0b5228d204ec00701d600ec0088a670a1e080c05481fb0a1e1604550885d21f50046008816901d600ec23482dd03f225a449b82a701ce0ca446588da802303ac01d8169013a039c08e8559000e143c0fc85810406127457983831cca048c34380c51e3e43d484e837b002243a20b4c03b000e03ac57b850f01521604003803b01d616a4287820314ce07ec6f088f5137a046c532416185ba1e7c49b411d85ba2672073c2dd12910276247803b81ce143c003803b040e034406780c300560064014910d010e)) (q (ReplayFast.packedGroup 6 0x8c2578978814f008c17e82dd061a0bfc08c8979090e029c1148b6b03ea200418881df1afa169c38e86f71a5a02c451641df8a06027c036806f03220e9c223829d26620a3c82b8c29083a0f5208cc02305fe0bf416e80a7045225e40ef8b6b046e16242348d832a1220043b687a902321d943e787070f0e35dc15884b10cb635f46238c568563536ca5a8d18846f10fc776843d298e047409985c683bf008c17e82dd05fe029c21f89790452140c764811d0b8e0654251802d19960b2208ec0c7028630a40438c81264222340c59688814f004417e80a7023a0b741148023095e4e7c12f81df1306236c4cb85b5126e3e4c4cd411d8452008c2b4811c814f0c3417f82fd063e0e4401184cd090e1ef405382291ed608dc15883d721f10e4601184cd090e1ef40538f6b07220ac611487bd090e13347b5960d1b2e08dc5b590f91afa0c54ab385a70d52453415882590dc656f43d487830b0a19ea11bc4cd1ed608e411b822b0a2a3ae4899818f2d110e46281822907220ee21efc3a10ced0ee679890f9045642c489940a78d9e04b4053431f80460bf418682ff1ed6133418f8d9707722dac67d8a2d03ea0d421ebc503244a584404883ad1852037406583bfa40640321dcc229066e3bb465d887b244a0d7476783b904523bb49128337008f011c21e43b98a4208a41c8d01101220e841c4cc290ced0c7e16e8978862334b4516830719f50c3600880231afd0c1e2d984e680e747242c980732a450bfe01182a285fb008c566802300220a6c6bf42a3800e35c20a3c48f039900460a382df0021082e77680028023008c6b38011028e159411485e70046001c20882fd0546082c4a894f5074e15fcafc420b841610449cf913f0b6a12c43de955d2891082e0f48565100254d20efc2dd1219004601180111acd00fe21f81de8023008c0a382a3000e159420882fd0bce004431a939f0b6a00fca7a8c7726ad00460a380230546082c003856508220bf420885650452179c2bf801112a210a46f485652a690046114857f066e3bb40088cfc85fb08a42f38581040631ac5c081f51bc2442a105c2290bce001c155843f091e438c8ae880324fa10a42bf820a8547008c0a38229054615a46cb856516d60ba62d69534854710440a385e700460a8a008c32325220042155c2dd13210a8e1148a510eb2123c1148f6b099a3ad48d14277a20a1ebc3c4870904ed09fe38b8a6d00dd08664f5821884ef54942dc81558962311a0a3c1471586051c13b827f00460b840aa85ad16c10a0628183371dda54e40ff858f002e0c7c35141558502013c0aa87bd1e22194c62742818c4e358a0aac28113d6013c0aa85c50eda3c443cd846910ea2ee40e6863a8503013c1408a1505461db432686511b0d0a8e3e787af0f36179c2e2863f08d221d45dc81cd0c92305473b8d4885031d644c284dd12f909fe0038d6084ef051c138c0231acd086689f8555099e071cb1e41dfa98e53fa0a3c1df08ea013c0a382190c6a44fc2588a59240e16b430084d08433051c10c826d8b5a296210cc14703be53ec567421391ee23b421941df828e008c56641ab866e54e434e878a828f06ac0ef913f09624e7c2da84110046051c02792070c02189c9ab85ad16c9051e20881470a9635da0a3d13f09624e7c2da85e7028e16b44a8821309c61da433f85f2842711a40e687c4828f4e7c2da935718ee051c630420da20a1ed433f821280eb104403a41df8822077c02784750b8a18fc3da867f041a16b410c8b6c8483140c720421996ca084e2dd85f2841b013c2fa41df8046077c0f4c5ad16d5077e2088d770a9619246c141cd8fde1ca46fc88028357008c0d5913f09624e7c2da8007039a11d46b841cd8bce001420884e30ece1da43d8867f0bda31ac7fb94348357008c0038b631ae635c42d694fa8343264c1708db88323140c3f541718b764d4a072c5ad26a5038627095b50a4d031627187d51a9102460ef8cca80eb152c32440439ee2250201fc43f0a0630b46388ec90d6d00f672c85ad02e500d657987a28047008c01a94951e7a080a01ac023242e11a4886853f0c6618e415b8091029e1af40628203244a397c579852506ba00f49cf913f140615a45a0819527aa12c43ad932123c23c8c93680e12942413c35b803500863a140728075138639c46fb88851bea38340d98695007d03966538a0d146e285c6fb8325081a3a5a03acb1f1455010e1728ab10e061a2403a869313762c7c4d9403d8046024490b80c5244a0d7488682030a4a2bcc72f86330d7a053c0f984690a7e18e415b8043032a4c8496583831d6a478493693d518f25284380867109aa0f640d59049168a00f474281a1144a28bc0c880e51c5227e2072ca13168a05c43d48657210e1d4c37889c704e209dc13e86bf01ca4f14681923f141628c41c886e8834322140d08ca6807b0b9428d87030e3a144c3448747007a229c55b41b5aa9a49c20d0cb4518f21394799953504c10316124910c807b1a4c01e826c8123008c0488af326421e8a048d10d0046206c120903f0c66114c28882092cf2530a01cc22b007100ee0b68e128047443401184b30c66008c79e9495242e443400380910d7a00ec14f82970bfa023c0a18177094605e406281ab05960864110801d01564c940d08a271c6606940fa8b2c83432a6471989b4818b) (q (ReplayFast.packedGroup 6 0x15fc0b48af3100208bc19d817502fa050439283830542588c26b94f5072e13bc6bf8407267905a69b895a509620904a7a83971b0656f43c1416195e63214b2883f509ae083c35340a7937a0284559408f88420cdc1ec926d24523c3a045c4270f0901a62bf8b2880bf00d405a80a6806b00440118f3d016a2bcc886965d0c6600d414493b300d2023a011c011016a080c00380230c6a1cbc68d805f17022ba42be82231b1631b451f81f520b5017e175819e8047004405a81ab0406001c0eb805f17022ba4011857d044607d40b4816080bf0044309910d2cba18cc0038a19025a1ac4321800112a6017c063808b0bfa03bc0e384ee80bf4aec02f80ee83af02d40d580071ae2004421086b1292e150cad2839d0e820f140e741ab800e15ec886857b04062e0457480a91b5636e46da81f50b76075c8804171849614b20abd31906b20d7418b84a6816b0a6c05a40e7891a1b3c238812d02ad00ce9558032816b004405a80e72cba255c400817112a235fc6c195bd1aee16ec0b14171acba255c4008125072e360ca7a95bd1afe058e3d287830cfe12c427784070be104964ab85030836408c0924147890259440e6823f097e0c0a073c011016a597415140b580220ab40a3881b016a039c5b585ad1afd039e0968471091a1b3c0ab8d2d1bb2039c2388cfb20fa0c946584157872e176c7ec40e78a0639047da40b5828e004405a881b12a20554a7a40b580220ab40a3881b1b060ab40ab881b1afe206cade864d04520adc3d287810f1a19fc0b180e7072e1e0c93881c1016a35dc2a58c3104ba337205ac0b519ae31fc68940b5816a337460a8d1881cf206c28180e70a7e533455440e78a0619343d2867f0e6e195c37d817119ae265c5228c731a26234408d83130642039a0b8c64d02e1058e59a8b491712152c60a415790360ab419b83ef1002055421e83971afe360cade878309624dc491483d928a6101c3cc935719aa334a0aac3372a720ab428180c11f5e00cc0ff80d925561b0a0a3c011028e31ac3798b7c828f001c0088d71055a001c379855b16c635bc3d2878d1ad6314412e8d6c824f0b7c1708eba81cf07cc06040a782ae25e2011c2ab15d10046008802301ce029a08ec2971dae26e41c440d3a596034a073c2df1529008e14d8022816b0d6c05a80e70db24b12011c127023a029c008802305c224fc6608cc30432331c2dd8627165616b4027940d0f0611a43de871504c1049e08e8011000e32fa08ec12704320472093c29b014e00440278e830b8a049c5dc8ce32a762cda093c04f164e3a0c6578cab0b5a50343b68210823b001c0088ca881cf097405a825705f5029e01180111961028ea7a954b0f4a1e346bb8d7d1afe2dac12e8c568067408c1644013aa9653d43d487070f4a1e343b687cf072e00ccade865d00262dac6be815518ad00ce6e495ff0162370a008c0a70066004416f8ac280230a6c01980111ac900ce0518033014e11d402780e704be12bc0d594191136193ca7740e78022028c05382df1595028e05182190065028e008829b03bd027e16f816281230e9c7d54033814e013c23a85c50c7e1ebc0518033012219541a740919e220b7c0f840338066039c05380a3009e11d42e2863f0f5e024463c811c8123140c13f40338066039c05180a708ea013c093809f0121049e2e2863f0f5e318c08ec76d01d70b7c2d785a71591027e053804f0146039c0198023013e121c23a85c50c7e1ebc631876d01d613343a28e27023a0c540bf961102860f7a08ec2df08ea3cc40608321067642b4b00847505be16bc56090f9053e063c13780ab130d03ae266847514ba23b410981ab06c6389c8c8409f8046039c05180a701d610fc04f80031cbe531c093811d0fc9049e247812921c5027e21f8803013e08dc24740eb814e013c23a803301ce171431f87af0146318c788812705f202460538003244a0d74011850307ae02440754127814e028c0738c630b8a11d40278f11066e051c21e81ab1dda049c912806328a60ed406592288357125c2d39418828f039c19b80a30066008c05384750a06389c06080912c220e841c480eb91ee123c307889a81cf001c05180a708ea013c01185c50afa051c2438deb01d6039c19f917b05be0a12073c007009e3c44552809f074e039c30b861f06e209e2075c4cd23560b7c0754147814e013c23a85c50c7e1edc3b587ad23761ebc0518007040600cc01181110ab6051c21f809f154a1db20a3cd731b76138c3fa84070b950466212814681470a6c019c011014e00cc0278167004615fc0ef80a303562bcc08c41ab8562140cafc83a71fd9046621285c70232000a051c4752b8618fc3db876b099a3ccc5fd91ab19f2109424340338022029c0ef804f08ea008c0518afd0066121c1588e270356000c2148d350a4a46942058cf88563360423a940d04e30ac45b441ab8a061c5c30b87d68067013cae181ab000607fc0fe8cd90a0620cc1d580332046050416440a38022029c0ef804f08ea570c31f87b70ed61eb48dd87af0e8a1bd401184cd1e662fec57e8cf90146121c271840704e246441ac95b507a10ac62d38d7a84e334ac1b18e9481470cdc77682812a7207cc0ff8017022e0c4c0518c7483bf001c6b740a7814e09c208cce5f032902c627f8eda814f0bf416e8011004635fc05382fd0452) (ReplayFast.packedGroup 6 0x3c0238fa5009e003c0238fa5002601a4066809b05ee0a6c0259337004e006409880530726202c445904315b9014e3fc80528097009c00c813101a2033c2f28095012e230c43b839b1e022052009c00f008e3e9403480d1019e012c7d28f2d0ff20a6c99b801310e6028c4448f1080273e9414d93371e5a1fe47fc87ed100e004c444887f1e2101a600780071036220a004c00f0186002406880cd019e4d8c9b482c88013002400780471f4a013e06880cf00974e7c14d85de8013003c01380190252003c0238fa50536206c025800f01a20334027861f0011013e0078027003201a4094804e80d3003c013901c809f003c0238fa50536206c025800f01a2033402786170013025c04d80471036002425684d701860a6c7fc9182801300640618085019e03440669369091e00243f8404f801e033c06180d1019a4da4166404b837e039a023c00f000e220a01dc1a3209a068c77f8f748073059401d40358072309a019c4b524262022011c4810112163c4fa401189020732007c04b0066008c0088047001e00d403480810b46012c0118003002200cc03483151cbe07cc0279105281a1ebc37a874523c20cc433b8195089a0f5c5ab82df2862048445340818096008c008800f13ce0d52034c297037100d60088033008e003c0258169006a017ea4b81cf003e0cec3a8854323d500d602580110066003c0238169139a106c33b84090661003e019804b15e6011c00880230c7200d431a872f273e2d040074035802200cc0258023009e05842d180350d5a0b0a029c5c50c7e01a43d74035808e012c01186390afe00d4011804b0706476c04f80d31e6100d601185c50c72012c2bf8047009e014c01a8c631e21011e02580110066008c02389e704060444a4b84b1000e23bc1698421009e18e42e68c2a808f001c025802318ce19842d680330022080c027811100be0b4c023872f273e316c2da9352808f319c2d6804680bf083c352404b8536004401989570046012c2e2814700be000c0408ecd28d2402432685ad01160d340b1408b83fa140c6824081800607cc4ab85c5028e013c31f87af0dea1d140348b39286204848834069a81a1db4329821b0dc638e202fc0110066255c011804b0b8a051c027812500be11a44e49469201234a427984ed0b5a101c25895d080bf0044019804b024a255c01185c5009e18fc3d691bb00a653cc2b38271041a489c6a4405398f217140278f1080970a6c0038023002200cc4ab81a7009e0b4c0258b7f008d012e01180110066001c0d38957009e012c5be875508362eda025c2d3008f171431f87af0ab61db2019c01100660ab49cf8053227d00ce0118033008e23dc3268497009e18e402588f313e616cc05086570d8e05ac7b082df10b9012e0938496808f011c0088543000e008c019812f008e004431c883d0116023a023c0330046011c24b81670b5a23dc312864d009e3c44326811103e602ba023c007004600cc097849702ce16b447b804f0c7201a43dc940c80670a6c0088023008e012c0a08033016a07fc0fe8445009e18e4246847102ae515c39987af00be31e4040405f8c7211c4246804b03fa140c7d780c924f610b46db805e8283004401180470066013c2e2814118f216245a294d68283251418140b580964f2c0f9804f0c72001c0d08b7f0c4a02d4450812d143200041b3847312a502d6a6385828067008c0238c630066017e02581f3009e18e423885c50c7e3c443d78b39007a1bd43a294308067008c023804b18c6017c0fe81ff03e6013c2c785c500662d1478895cd015f23cc1a889f28067140c3b990250066119202fc0071059011e00880230c72011c02f87790ec62eda02fc023008e017c02781cd0bd22bf423482e112f60b84497890304ee25d202fc007105a008a023c0470896008c027805f2b5e4e2475281730d01017e631844b009e58d42e287331e221ebc01e85ad0e8a4182023c05f00460044057804705c2259a057c01100be318c011804f0c72171402384710c7e1ebc3a2876d007a16b41708fca808f0cdc0aa83ef008d017e01180070a62001c173863903422574003804f0b5a100201ac3a72bf1008e01a8011004602d402f863513ee1cbc9cf913f00a62d04411800f851632140ad857f001e333c16540538c6a014caf78e08814f03d40ba405f8046050402f80b5002206ac14b81b9015e30a420f81410022017c01180b503560a5c0dc80a7062a1b7c53440a78282004402f8023033e02d40d58297037202bc6148035014d02be25c968903d60882053c4ef263213cc14b81b9015e19dc2e483fb080612fc0eb8199014d075e993817902ea47ec167852c814f0a5c0eb90710a4a420c0538e85140e28446fb802083af41c414b962d0442029c7428a2c814f299c4de8aef15ea029c56986e503a106e66428481093a590420f41ab80460504008805f016a1084a4b8169139a067c3a0922907f60cc433b419f853e05020b4d49708420f541fd86771852333425c937f023b17e408e4141802202d401a814112a235fc35384ef0962360c6bb95bd0371050600880b50046017c0b080350afe05a40d5819f062a1ad40a0963a835702ac00d80550d69067e0088023006a017c05a857f02d22bcc0cf8763048253d46c1888d2582397c8f08701145a06547d584a91d0a0e34258922e833f))))) (q (q (q (ReplayFast.packedGroup 6 0x1c02d86450c961854234808500f601cc0c98039264605442934039800e046402d81b90c96191430a808500f601cc0c9864b0c8a1854042807301c2149c0958039013d01ee3228615004a192c06a80070cea336c293948702ce07cc095967d05364f2c72f814900f5021601280072ac2149c0a5812b0d3e03ba02dc1b901ce0a6c0dc8119033e0094003842900e611dc0c98097019602940a98fcf217a016c97c816d018e0214758415382ca42f2065c0250646054c06592eb091e0df2065c0a522ea3d1c1de919a814b0094247409780e6009421481b9033e029497581510646032c04b8153a8ca123c1b240cb86464bac0398025085206e400391f90196382c0f5821e82a3054409581591fe6054c7c6415982b205947ad4151a066056485e40a5804a10a40dc819f02a2057409580a5217905760398025085206e419180ad28ca20340ae419f800e0b845e7419388163d0208cc1b9004a064c0738025033e4d2c0dc807308ee06fc0e5811903ad07ae2a88d770a9630720ebc1b9037e0094096811b09223e3a0cfc1b9004a067c14d80e68373001c48c4025800e06e448c81b9119e06e40f5894f03ae03540dc81ed12ee108465b802509dd07b60eb81b90ffe191430a864b08d20354039897b12b6240c32681210b5a099483e943312e107ae0dc890303d6075e0eb81b912f107ae1db864301421ffc09680010566192c23487ff0372256c15288cb03bf0c9403941d78372001c16c891881cf0b7400388e101cd06e617081b8839f001c5f841b98372001c16b8bf0837f0b5c00382e113c506e600382d713b20b5c3ff812d0c9611a406a800700e6046c0dc829b17d62fbc5f98bd30a9616ec3268fdd04ca176c5f4832316060c842d6907c83730b5c0dac00705ba29ca0d6c00705ba293a0d5c69f09dd069e3d9865b109d068e00388e10b86249a0d0c7570e160bc20cfc56f0327191432586152c8a12220c5c031003e082204ac4ff0b8202520c0ce3d054102562d3825905520252034c06915bd05d6153937a82d745fc7a783bd234105a659784cc82cf478429441638ade521c01280d508065272085c12d0252042c23041618b521ea20adc00700ee537a0aac1f70ab20c12049c46f00e5019e0038546802b019c0498014828f0e8496f9070824f094483a849e80f30f248e880790852203c19f85bd27264522086c10d00e5012e093804a828b0b7c5f8414185b22b3209dc01d04a5027e04f813b06ea0db4728413ba1660e1c726412f9bbe1f0a093c38506e64552092ce690505044e003808281d7124c26640e99d22131427740e3800e126c0038bbf05ae2522069c09b0ede372a04dc5bb0c5a46ec3bd92e7057214f204ac2f5046901ce04a8ca919563a0c003807317622a5416c8cb10ae603546598b27013632bc2dd85ad036a0bd4612409b80e60a6c54a4095984a143c0248cb31956001c0398bb1152a0bd459381fb21920a6c6574073800e0b545d84045800e0114065947f0759011602280730a4215c404d922507660eb406e80db077d01ceb0c80c1013201142b793a10196393c2b881750da2036c2818003012a01cc00e802d03da58b406981450252038c073d5c71501038e077822d11b5034e069863708b9034e9d080db2bc61164b0a8180812b0254b0c80c127421b4406e80db289502562b892251cbe53541d6404581360254a1e804507660eb406580db01d1011604a80450bfe4e2c7f6409f86fe395a022c09f298e4c849e581f3008a033c04c8095013617fc1fe938b0a4e4bfc8f086770536128c0c9807b031604a203dc17d01de038c03d8e83127223f41a888cc80f70b2472e80e700f60b042a980d281cf245460d891d081637ea071c1f111be23141a888e6813f0254294938b0bfd011604f804527863fb204fd43d0c36140caa484a880f71f0c119823d1ccd011625288bf00f6025404c85ff2716149cb42932101c6071c14d80450c420b2404f40e387f6026c33b40cf812a026c2ff83fd2716149c9d084ef015f130c33b409f804a18da04ac09907e202d428183231e62027c9d080af05a210fc9e180cf09da11fc04a40d392660bd44cc40cf8c4207940898760816b51ac49a94f6813f140c04d809f015e588c35040af87e210aa051c2d911f1027e1f883232742130cab0409981321eac96580990a064a241fd809b0a5a24f49d0409981320c3c18e852d0a4e15c404f409981320eba04fd2252c4a0266aa483fd0cd5025e71d8153050d01ce03990a6812b001c31b408f83c20822045c5a9205d02263888d4881034c5c430920280d30b54604405387820792027d403241e131c73d404b9d0e0dac74540478d2600ec1b78254806b0d7c1ae80cb0275009e071835c80270dc4907400f9e1e000a004c02d00360822003c00f0012001c7d28013012a006404c8029004e3cf4100803526c2000c4378851117620a440a8839014209640fa8f18806b003c00980d1019a030c06793630136025c01a85550e0212b201ac013000e003c06880cd0186033c9b180190052080401a8f3d1f4a21cc3fc8893105603aca0640359e7a003c06880cd018600647fc87ed0006155426b808710523dac0d64027801e00240098f84800f004c00780d1019e0334061802b0032001c40f820705be22c48868821068a217c043836126c615ec2fe80348027) (ReplayFast.packedGroup 6 0x192c29f82d505ae0734070809b02c32b0c2b98d608137193404d816081c306f416b81cd01c20b5c0b6897110aa44ba0e6d1e51ad203844bd41bf86ba0d7c0188dfc837b485c32581bd23ca192c29f813716ca35e404e8d6a837b15cc5f582d5158d038627692171fae192c12680e082870ebc7d54137826e191c08b8617037a118c6934137826e192c0de81cd0aea050c0df41cd837a04dc32381170c96185c8f28463038734bc0678573037f0b5455b40cf9a5601cc69280cf05ea30f20dec137022e048408f88cf030a06f4126864a837b0b544d741bb85aa2b2a09bd217026e050c90b8bd28287191c30b9598826f04844ec408582422772028c093010a0144b288c8507ea11a409b8083028606f4a0d80f701be0a5c1498181244656fa0a1c13700ee0214049846900a21544b2881c7190a3f5c364849d048e090c0b5812f17d104de0288093010a321423481bb037a050cb2081370476488c23041bdaca2321495e82f728ba16220ddc085012611a45908051190a15449cf89f7168216d444585fb263e06ea04fc2d9013d06ee9a9888e8127024c16c800717a50216003880480a3548418c8469010a05ac012852500a106e61f78c34836f0a2c90741aba00a14e481441a78b5a13420d1c5b1077505160038144833f13dc1d140c5882203120cec54500e5064e48e816d80f60b542b988ea819f155c06792e682d71ca4001416785ea197a0b2ca19064e0ca410e811b1411058e28f810881a312c406884a682bb001cac240119ff200420acc007112d025e04b807a8233189c08c41539ff207320a8cff90849052601681b6828f071cb0a408d811a39b2095c6152035042e2d2956c81c31214b2e84f309da3f5c8ea8c9500364f4a068c38d10f1033e27b85a90b761f3c3e887d30ee21dfc33f8dcb1d5a0d8c2f640cd8b5a1efa040cfed010102d605a968f147502d62a2854b147902be4368f4e80cf4104516405faa2e434a02eccd50afd002e260800b0cd501662a48e1e8017593c02c8f830bf603e400589ff037610b202cc4c101b6593c1f8835680af4234001405180a2119a02ac5ab1e2d014602c810a808b18c4246402980a2015c022802900be015425384c10052017c02a8045094e12fc2619647052a00a4022805f00aa129c003805d09d2109c0338fd70049019e9938c8a80bb00a402f8055008a129c25f80d0808b50f40224055887e428a028c02900a2130c25f800717810146014805f000601542b89225008a014418a863909de13b41ab84ab25da12340e1817c808b017c022954928d613ba02ac29b008a00a402f800300aa149c957861b1cbe3eac7fd80b509dd015602f80030a4614940288045005248148518fed058e1f32028c05f005210fc022805108c22f1423240518052014425f84c30fda19da028c029008a096a014c00700520114028805d0ae229f2014c05100be01742b8853f00aa00a432780070686305c2d28f10805300a4943405580aa014402e857100ce001c16f8dbc80cf014429f805d0c9e017c2b88f110b4a001c1a1405d80a2015e2b7857101990156028802908d213c42fb866a80a30094070848100be014430a805480a3017c070848100a201562948527023a0d0414d922480a30384240805f00a258fc283829b04010146028861d0a0e015ca9f852f00b23a2402a805d00520b2c3348507008a09a474480e109c2017c0de848500a200a427785fb00ce02bc7428a94815f363c4d440679c66019c5168551019e161c0d38a4880cf28b41a1855102d501760ce817c80af0384242805f00ba000c02b85050902596c283805102fa06740338e89015e28b208ed61d0a51038601484ec80a300a402f80e1023a4784294852f0c3a18540289651069504762fe802909dd038601480e10ae25a3427740e1805247840d5852e80530a6c014856f01c2033656680c3800e3de2014c0c3023a00a406685ff038e13a464a80248187047402280c2823b00a41f540e18052011408e83eb019a174c09540d1808a4a6a066d5a5257a1722061c5d31a9900a606880cd09ae178406880cd09ae051c01480c300320804070414781a20334a4f84d682570a5c02f800323c204742ff869b09d2071c0c18024823b017c00185fd1cbe478400388e1190a0c547e3405f808a017c2109497008a0e741ea83fb199a4d8433b41198c56360a070c72126c2000c44940ab81c2068a022c29b0a06011408c926d01e214b419d80aa82330114a4b842109e6140cb118fa51dba0cdc0b18119091a089408e84b882330114a4b81471f4a140c2109623053e037c0e396571dba0cdc05384f302c60b242468637175e05f2067c2df136d02be1168acc808b01140678118808b04647d285fd0bf23b5c277804507f602ba08cd0710a0617e479892cb0b39039e0ea8a4f03f629e2071c9e305aa26f2070c14f01cd032e12c82a90c5e13fc2db825d299208d2052c00729fa262203dc03905ae00944b740398072001c0128be6807300e404f807b0b6206e400381ad0536077203dc00717d600e403d809f00e613dc32680070a8a5234a2f409f800e2fa204bc039010a00e40038c13012e001c2d88b0e812f001c58780070072304c6bb84f700f619340fd945f0a8a038a03dc03900f6073c042c00700ee538203dc00701aa2fca02dcbd1081e307a01cc1190372)) (q (ReplayFast.packedGroup 6 0xb540038beb0c9a001c0cf8b02807303d416a82dd000e00e449489210a7e15bc326891f033e23e207ac2d5000e2fcc039810f0c9a0b540038bef01ea2c0a087c10f000e0b5416e8918821f00cc24282d5000e2f9a07ac56505d1038e2418032818b08a406280330099031607a846901c6048c24180c505aa14fc003807317d22fac5e981f9065213dc21b93730a31031616a80e3024615bc242846900e603d40038be70452001c5f78beb001a2fcc08780c481ff00a42bf40e3824603d4003848501aa03fc08a8229000e4f8c07141238452013208ac2d517e6043e25a8be681c7043c119822b01c643f2087d135047208f486791e11ce503d616a800717c9038e8f08ef481171964045920f0bf20352064c1c52805022e04580e31a420324073c06b12d9038e04580731a662dbc19480330ba21a2c23487770e96598c51940c99abe18c40398cdf23723552045c06b0192038c48281fb12fe24c404540e39dc6357a064c0e309060322071d1e51abd03260358980818f169c71840ab853600fa053c0072a09026600382df05b229d204bc2d917ed024e73a8ea90a723b0a043c09705b225e202fd2251cbe050a027c55101263c4201fc04d001b035490785f923ca11a406a853f280618c401f806b000e021c475892f1262017c16a87e3124a248498c807311f2232468d85ad03ea13440068193124622d402784e9025a03c407a8046810f55cca01803f2cb2286a02fc631241e001cb3f9573007e01ac475892f05aa246c3f18925123e07e447c82031192346c0aa81891246414c2ec823115e6417471b404d809a0b540a0404d800e0514539403f801601ac003804d015601cc475803301aa18c490782d509124aecb3f85f906e22474492803f1e7d013602f800b000e020c02680a70516021c06a84871fae0262053c007241e19ac2438fd6810f0134003808300be002c14593bd06e24cfc2fc92e5018e03c4039941b010e121c3209403014e05f48e9814d095a00b400d810f0f76164435c40a7800e4f0499683150df2029c14e816310b5029e00382bd07b2045436580e6810f001c30d84472c2a05f44318857053a045415e80e6809b017c00580f5009a121c4b280d4809b03d4043804d0036001c041817f029a036426580999f2e060a02fc007087e026402f8461014e3f5a02fc00b09921fb426586771d6a048c06481810c2a588c02f868d014e434a02fcee30afe055c039843f000e06d40568c81269a474c256804700be038a091cee309921fb4265867700e6002c75a8007044a037c82e80f1036a434c0be931b23a605340238e5f0afe048c4d282d91379038e0ad80e2836b10fc22f8def06b215fc0564099887e1fb4005866b0952129c0ab828b06e2474c0c1809901ea1a34640409982fa117c099840907b2031c579933f01323b120c1c1b50952474c0c1928502fd06d626484cb20ba3f5a0a3c00b0c2e186c223843f0cd2215c243814702fd06b60358978834721f4014964c834300942928464831f0624a9987470341049620785ab01823cc4190853f10f242ec9ab411f801654c2070c00b1c81033e25e85ec80330064382406b85ae01ac0038bea80d701cc0a78039024a068c2ba80e10376046c29f800700d62e9c08f81fb15f501ae092806b037a001c5f38125029e033c2348039034615d407081bb023614fc00381cb0ca613dc28781ad0b52063a0d6c653285657041dd41a381c213dc287814f0376046c01c853f05ba001c53581ad01ce068a070c14f024a01ac0de81bb0072001c0da85750ae630446008ba301c21c62035c1bb024a0b74003807314e6053c01c80070aea2fbc0a780390ae6001c5f4814f019e11a408d80390a7e001c27b85a900d62e6c1dd81fb160101ae194806b2ced06f623f80328377001c4ec418f961a067c60841378b521342092c2e1039d047e2d483c30c16019208ac205194a0dec73540e58b321c4c2ce4075887e4af2025cf6d0236047c4eb403380ea00cc8f28137009606ec6c0864b0ae635bc29f809d16d1012e03a804a81a70d649728596819f00cc03a921717de0b5c4bb40758c9615bc03a8575158a192c2b78075242e0b545f440758c9604dc29f91e5242e01d4067809d05aa2fca067c2d5160501d62ba8acf0a7e027452c404b8066485c5f74033837a192c29f80330642033c03a80d301ca01d4025864b0ae60b5c4b840e5839a01d603a80ce809700cc2f3864b0096063c092404b8096033c0198321037a192c90b857317d216a41fc8dca809700cc325818f038608a406780330526485c0c280e5029e06f42dd85e723ca10247eb941b0306012c06d91d30bc6430c08a9095042e3d2a0e1c0330c96063c2f38125a42e2bcca0d40cf819e0a940de81370c96479416a8acf0ae635cc3ef8064809756d43259217283615ac5798245024a01cc15c804a824b049403940e5a42e3f5c27640cfa3ca485c5f94033a3ca485c01980cf17e503862d68b08819f00cc03ad2170c9606f42dd864d0a7e039458140338bce06f409b864b0c8e185430b91e501c207342b981c30b7601cc2088461019e11ac019871f1aae01d4abd8f0d09a635b20e1c64b039a15cc323861701c2179c0de81370a7e47940398d7309ee11840e1846b065251bc9f041cd85aa479456781bd05aa03840398a5902db16b403a40e1837a) (q (ReplayFast.packedGroup 6 0x13dc27f8db0810718c40418087815635fa041c6311a5a18c4b0680531aba194451681e928cd017630a86170fd6198c83440598c620132029c6310f79013e8498290808b06ac81c403d9b6a31ecad58352801f014c04f8087007a001c02280ab0a0a15440078523009e30d421e400f801e0162022c087013e014c03780ab008a016402b843d02a607f4084845b2bc901662a8804e801f015c776800f066e06e2029c007013e140c029805700e60ddc04f805301820c8428180570aa202ac01e8aa305b2016475180a70dae2f7c5d38121031d01664d5863f2a761eb457d8b051382566c062405380b200f40228053013e016428180ab010e07f431c857f2c8901660438eab013e02ac7d285030c72028c02c96450886017202cc09f0a06011401e8aa3010619a404f81ff008a140c5d78059203d028e04f8087008a140c31082af021242e472f801b203e2a8c051805980b209242934059813e00f40228087074202ac7d28321079a01642638bb680b3346c31c8157090e0bcc509881301fe04a43d78059140250d452140a3808a19a2043c045013e00f40018007010e140c80f831b1766079433684b6810f027c00380a30052021a051c007014602ac043c03d18ba01445a28551010e3c42051c03d013e000c34b80450a06407c25b80071765020e72f8053022a5792022c10d007a185c0518083008a027c0018615203e02f40148639015a3fb205ec481027a1182022c09f0106000c05180290c46185401e8639279602f40179225031a58a40cd8471008a0bcc072901f04923fb2072c8130aa2373a05ec09f0106028c01486230c2a00f405e84b701ca15440289012817b027c0418003007a559c0f08e990179020e051809f0052185431c80830a4e02b42964083813e028c31a8083066603d42928025007e335414c829323c203a406f84c7020d03d604f80a30c6a00a4311855101ea131cb2b84ed0cd6101c23485b50cf2051e16c8bee81eb027c05186390c2a14a407a863502263a442a741138c6a13bc262854e814700fc0868615013e044c051824d048e14a2095c1710645044e04f803d00061a5c21c8112814700fc04f810d015618d430a86170c72389c14c8293076210c408980a3066e121a051c8030146061474688568147028c29f80590f2e12ea051c6390f7a36dc0514129942603fca03411386460924296410d815618d401e8c5d00a2154404840c78cd2100c33340bd825619aa04fc00700bf01dc04f403d807a056c089805f0992274a02fc66900be19ac31c803d0c2e41a408892890016062c18580c7278602f2063c009040606542178249048e18f476240bd8e7a01cc243857708520d9202fd13f00ee00f465e86110aa201443e3403d80be002c31c8487007a01be31c804c809f0144037804e807b00f4063853f00be15c4003805100de024605e87c680df194c32784050d6638e201ec03d0c72140c086800300de0644003828f028e0242086c0ab018e002c31c852500da10a42bf824b1c4e0432063c00b00be40042a8805f018e140c798901f074e3cc4281811f9fda407a063c05f000e37ac055804f809e02f616c8b0a809f013c043c6030c4618a40ae8b9d018e2c0a01ec05f001618e4248805f0c72047c04380ab01ae05cc01e86270a923c4432986c0810f18e405e853f00d6021a05ec05f0c72047c0968dd90156028e003806b15fa1f1c2d680a28123098c133802d0121017e005863900be02f4247816a817b531c02f87ed087e02f48718803027637bc0948a21040240d40c140bd8302017e31c820b00be02ac056c2490afd017e00580ab02a210a4105843f0326162402f80bd21a605ec6f79465015a01ca02fc43f244a397c02f90451dbd064e1918c71007e082c3f681fd017a1a8c87140bd8416148c19a80ab0fda335481a80bd203e060e1d48bb6817b117c19b88490a4a11a42a88b451e0627bc7a28ffd0179060631c800b091d058e2b7829b00663cf423481632a22191430a8cdb0a4e07cc190800d156e306446589ae82c70a6c0a1c06b001a23aa049c82f012504fe0a18536820f04fc0e4810702f9055e2348c5f0f7905560c0853f028a055432286150066038c69381571ad6060c23485270a520c840f988cb1451055e51481631a4e04840a281810306055c6bc864d006611a4039832903ce232a0b1c163028906060a281571af22d9451481811ad60274035812112e6038c6934181945200345638183028a00cc23487230ae618540c08cf72c8a149c2948d27064207cc4654181828a0034563881b17d615cc5148b6502ae35e40c08d630c9a0b5c4b995111a4e0c1c0394181830205120c1c2a718a505160a28d7682af055c693816381c605520abc1811ac601cc0b18d6b0c62337c6ba948f02ad0606019848502a9058e318872302af0034563415580d625ca0a2c00705b22faa0a1c533109d050622092e8824f0a6c02640e581ca2d12091d027000504569128e5f0891043e23a8d2281ff1d143b68451138a16b450e40f581fe15f2062c7070ea606240938efc8187154c039400d85be003201cc4850065003606180390452003201cc2d5000e2fcc039822901ea00e407180c5022a0b54003810f0abe154c60641158ade191430b861519b6149c08e92251cbe080494b834103b23eac1cf89352535043e16a800717d2) (ReplayFast.packedGroup 6 0xcaff416d8006561a0b5c00329e90596001950882bb000ca41415b800640ea0acc0031149055e00182e482a7000c6964147800635fa09ec00317e104de0018c56825b000c6b3412b800633ea094c0031a0d048e00189bc823f000c51c411d80062f8208ac00315f1044e0018b908223000c5bc410f80062e52086c003181104260018d82820f000c6a940ff80062ea207ac003161d03a60018a4c81c3000c55940df80062daa05ac00314cd02960018a2c8123000c4f140878006287a040c0031af901fe00181ac80df10fc03b405f8c6e2eca001c0070005016e8698076809f129c03b40479e06434a005c00b23ca121423f807300be016c0238f73009d011e8f284850286035403791e5090a47fc29f92eb08fe15cc09691e5090a01ac023805b08fe002c039807f0002254c4a681fb1f2901fe0398165010101be8f2848500db01ac481405ba3ca011c242847f09b20cfc037807a808f06dc8f2847f00be4d1ca0184c7098a037c242800b00da016c7b9807f025a01cc02792d92532488407788cf01e2011a040c0770ca228641978e58809f04b4318848b000e33fc025804f057901fe975807f0d760f62037c573028501b668b805a80bf4794274940280bb02d4039405ba3ca12140a14057801601da028d48d17d1003e9558b3c800703a400180510aa2003c048405180060142007c00f1749000e02f806f1f4a140c02d80570006017400782490a06020202ec1fd010e18e4011858f00da068202bc05b00de017c28180871f4a18e402e805700220cdc0fe801700db003c31b816e80bb1544007805d00da0b6460f8be3162227942d6834880db01cc237948a80bb017c02d855100e60ddc02e86250c7e1ebc3a282d91d462f7cb31812106420f74036807680bb189432682d92a762c044e0812100ba0f7403b405d8a06038202dc2d9028e1544037805f00e6016c234847500ba054c5e4800f081a16ac60586491805016e2a8807300b6003c0528bcd281a2f8c56d8bd0814b016c02f800f028e15440528be3162216b42a6832100da24b460b953a814b50342d68b0280b7051c02f8fa500de01ac31c807300b60a04052892111f2003c20885ad2a8a056202dc05f0aa210a45e6940d179a003c5888c0b17a2016c76389e50142374c80a40e9853601ba073d4c52605039606e83b081a359440e39690814f152c03940998aae01ca04bc5bb1aed022e206807280ef001c03b808a80fb16ec70e405580aa01ca03bc099295e16b403b800f1abe1894326876d0f5e01cca1a846f17a901de0078d5f013201dc03986250c9a158416c8bf5160a11d4a9d407780e6034403b800f1abe026416c8b0500fa0b8416f891b002229d203ec5ad0ac219340888bc703e61db420680b70f36550c2f6825100fa2fe203bc077012d026604c808b8116357204cc0a705360262045c03301161214073408b81ca022c0b18d5a8117022c6ab40e581ca01cc6aa815502da2d7a072c08b1abe355c68b9556811755fc071807301ca022c6af864d1a6215140cf8b4e81cb01cc1948a230116357c326803308d2048483e85b116bd034616c89da819f2ebc0004085810a2f62062c37b00e502f61b78072815b0e1c03940a386ea01ca04fc32900e50126051809f001e34fc024948f1a79027e0078d3f2cb2027a024c00f009234fa051c00d1571027e0358960809301243188653013e1c8c0068a84813f348c74184110c62194c32a860701aa14fc019846918862c5c0fd93e90ece1e74067404981aa14fc3188d23006611a404f8049026e069c5a9409f80e618c439180d50a7e348c0198469034e003452b408783fe048a041c5d713710176237810e80a7003c04180530016021c02e8dad007e0924043805d0106185408f405d8c6206b40298087010600a400586310c2a0174393857f0646047494b8599262e198c82a405d80a6027c33184ef0106027c2ec8663010e3e94029800b0c2a108c02e8c4b262e4744296812b020e335202ec083013e021c30a859500ba407c798405d8106027c2ca86150a7e407c029800b0c62021c04180c1013e17647d284231226101c2da802900ba0c84234960d08a21d2433f85f31afd027e02980870106002c31a861520e2027c8e8812b0cd6131c1808fd6813f014cb2b8112810f18c4029800b2c1a35dc02e86350c462fc44498d5d1ae20a9432884f70cf61dbc04381b119f61fdc83540879ae215140244083810e18c431a800f0106014c005960d0c4600145f88d7d1ae217ac5b54087801e020c0298631010e10843fd8663292d021e31a800f010601243188d77013e014c0058d932c1a188c0d18cef1ae215147ab82a517e1020e041863100a600a46bf4083810618c45b5408380a6002c3188d770c6a020c5f68bfd0b6e18c46bb84ff0c6a278c0ba8ba881070a94029800b0c6258346bb8df11af90176318800f1a59014e00786310106021c02e80531afa359c3188d770b6e1684327805980e610442a5935680a7016431880530536353a029c083010e01743188d7d0146016431880530c2a35fc1528b6b145a01cc09080ad11964a340f996551ae102b6190832929ba35c2051c6310c6a2fc2043c6311ace020c31880531a5a33ec0ef8631010e18c467d86170146114430480d108f9028e3188cfb0c2e1d243a287370eca1e543e593f0813f)))) (q (q (ReplayFast.packedGroup 6 0xb8c07591e302e60c840848103028d00c60c28145000600440ae81090d32051a008c1b903b90016026800300ea0044002402f8006049c017803100a7001c2274031824e051401880a7028d00c6023812702f605140ba81090c92051a017c047009a051403a848f0eb210a40bd8de7021204ac0a385ab00b100ae001850900a600ac0178481035a011c06981410b2e00c449d83468063079c023800307ee173c201817b0aee07740ae91a6805f000c220846100061fbc02380070c6e0852015c01f005e00ac018804d000601d4003848f0fde011c31b8fb305b5014e1d28047000e017a027c0d92431000e09b804f00a6000c003805700aa179c084807d0279000e025800280af01fc02b806901c20454262803e80d3013c32987bf0d8a1ea4383875300fe053c0298d2302b2047c21b921b1496062405c81d3093e06cc13e900f07ce023202bc05300ae04b201fc0070a9e00fa029c04f0ca6015432b86fb054e179c0298069020e03a408782b503f60614060816f016101a60298653009e1db43e78069000e025a034c00700aa01a4027815f012101a6027865300aa1e943c6800700d202042dc8e1d032e03d2034c055054e194c0278121018201a202cc5bb0305014e01f80550bce011c02984d9269601640da81b7176d014e02c84b100a6011c329804f00aa1ea43a984d90bce05b424c8413071a003409180c705321d7c3a0405980a6194c02780550cca16d402c8144812f01540838097023901a60c281c5013e01a2045c1b903ae06ec30d83c680cf029c065404f809e01560938146809f16b406f4047826e011c32980ab02a604ac0a380df269e1ce402a80a4808f011c09b865302fe02ac0958147269e4fb439c8775014a019c06f9003071a013c0c2966d0289013e9a7876b0e72026c05b804e810f0b1c0dd406981320b12023c0ab028e033c023806b0302001c02580570156113c06f8137010204ac04581ab0f221e3c36387390352042c0ef8086808f04dc003811b019e02040bf80690252044408682590326047c050810504ea1bb437586f70e0e1e1c1898efd0b1a000c0c38046820b0284040825903e60accb13864304e63cac00086eb05720aec3c38f211dce16342c582450946041427a852b008e0a720d5c081026e065e12e8144823706140678081026e02ac0038145000a4f1c08680cb0221033e096811b025a001c0358181032e012c03380ce832f02ac227418382f6029c9ab40cf80a6140c76380ce813702dc04d8ed2809f01bc0cb804e82ff02ac0ba40c18e3a1bdc15a81f3018105ce0dc83d081d303a408341679c263f4c0518fbe824b455489081ab228502c60a280b10101046e0558004812f025c0b340b78f4a049439b81f31da641dc05b40b182e202c2089c1c30c4103b6088819b0225035e7e68fdb092a3dea002c185028a05cc00280d709ee012c1dd813681af07ec06f409b872a020203ec13702be051a03ac07f004b01ac0de80250ae614fc00380750016012c04d8f9f00fa035c04f80ec81af001c4b3896312d644bc48b409b80d600942b9853f00ea002c0038f9f013601f2068cfc31f7607547e8407d931e262c4c9891f00fa24ba04dc00703f623e4485890f0136242204ac98b120e26344c98095123d01d62ba8024809701d40bf80390d8201d40bf8039000e012c005870d02360bd403a80d1001600e438680d7004a01ac14d82b30ae6236486488d2823705fc00380d100ea00e4005870d01ae048408d891705ea009414d82b30ae6259c864936e82ff05fc09080a481d30484074417f80ea054a0afc0971c39045626381d881c3014c33440d180ea050c01c800d02be048a03ac1bd03c2045c0de80e100fe3214b2980d100e903862638117000e0384240841902fd03860de807e818724bc46a88c711ba232404a88d6816b1a4c05182548153060c096402383d2051405a80e1004602ac0618114804703840f480231f0202a2070c1e90536008c7c081e6816b07a401181e7066e3e040a280c30c9a101c190829b01c202d47ef812283d307a414d80e381c6050a0f4c0231f0207a40f5c155033a35ba0f4c1e90bce008c053809908520cdc0038c0c83d3179c01180a7013210a419b803309060b5c4c540238a7e1ffc0114029814e030c56540238a7e05140f380250052030c0538acb067a1fe429f94cd0045079e0a2819d030907961fa911a82bb057408441e1aca201fa0eec06f009d0766334965100a5075e0dc8076832f01bc25893f108d2065c2309685037501ce1c5807283ab0d8c03941cf86da01ca0e6c36900e5072e1bc807283930cac03941c7870201ca0e2c46b00e5070e24984488333124c0cc4077895601da0ddc4ad00ed06e61d38076836f132c03b41b5899201da0b0c161025906c67d28280835b14243e4408381ba020a034c00700d106ae00692e2834f003497a4141866a05020d1c00d277d055e0068156834301246a040cb8b4e032a0cdc41100e5064e2db814481830304190903100e506460aa8a59033e2b120c7d13522521254832418b855e1b9a07fc2a7054a03fa023c3b7071a0e5403b8c2f008d000e0018d38830b000c6b840978006025a0c1c00305d900f6001803c82bf000c0af4181800625e2033c00300cd01a6001806882f7000c3c94175800625420b9c00318d505c6001839682df) (q (ReplayFast.packedGroup 6 0x1dc003870f24c6039400e801b003e089c1578eb50026093c28686410225005e000801d005a04c2004c0030c620024055800d15961c8c000801701aa14fc695800b98aa04845b481551ade16c42a040098006002c06a8019033618c4391853f004200242d485ad16c5008600180190c621c8c3298c510ca6002c000832d1879006600c800d150d0066001800b0336035429f8653001216b40068a58802f000c00580d50a7e003400c819b002e269c32980090b5a268a00bc0030016035429f8019033618c43918017065a27b432980090b5a272a00cc0ab1455005e000804913d216a432980030016035429f819b0013000c318803308d20022005c00d0006002c0008c4f0ca6348c06a86310156005c39180190042027c0b0402180062dc40008d230242136c01940198006002c51240178006002c56140158a8e0a340a440138006004639185730c2a149a007c00300720092004d35719d64ab2000c001001e03c49a64001800600cc007845f08b20c8424181bd00221a7c8eb800700d6050c14d8f81085215ac03c83390002023c00480e7260a065404386411206004c4bb4001800600cc241806b001e06f400881430d3e001c14d892f0ad6052c21483b71f0201e400691d70046101c22f8019002a00dc0d186830d0a1c6c348800105664b4c8158f1d1de2005c78d4001800600cc007845f0022101c241869f0046475c0de8143000e0a6c7c0807908520edc2b5814b00d624bc00c80151f3e003400087a1042e00847b380bf016500861358f24802b000c019848300d60a9c3ed8007001e117c190844b08d201cc39587090042383c0008e051bfe3844020801507ca0aec177930d017610ea010c2b31c4215b46f940198032391c1598e028033001c2b5814b08520edc006801900023e247bf8f8b0dba1e8400a830907ca1a0c0fd871b131e262c03383988033003415990991e0a425c7f786dd01fa1a0c355871b207a1a3c0f2909a802f06643474011800600cc24181430022000c019848300d90046003806b0536004400180330906003c19083370042190400b88cf000600cc241800f066e25c40018033001e116419b80e708be07ec0d280c90d9a020c01f4017802e214c4b8801912f50086001801701aa00844b881fb00f6066ca28402190a6263c4cf801987f21a2a00bc017131e06744ca40178132010a009c003125e194406a80c3012a02d42cf4011800600cc241800f064206f400880170536004a00bc003001e18c406487230b7d004e467897b0c9a25dc4b7838f129d004600180330906003c22f81bd002618f40b180108027000c0198483001e117c0de801310e20a2411394cd101d004e00185750023251c010400f800600cc24180352576000c01a80330c8214fc24181bd0026016c32880170aea15cc00c856b001e079400380ef004e004433285b5008e25da008c003037a15d4019856b03ca120c0088003037a15d43af80030066120c49781bd0aea10a42b9853f01ca0914080802e8033000c01a80170ae615d4009805b0ca200cc320853f090606f400c806b004e25dc9b58046804f000c01984831f3d008601d88ce8033000c009805b0066120c0de80270055004e00180330906050c0018045037a006400980028033000c019806b006a190402284830276006400385730e9e5884204968108b640b4055818d06ba06f41ec894700a600f4a958055004100f6001806b176e032401e4045800600cc2418143000e000c0198483006a15d40c6835d08b619040de9681048a0a641498409057e0f6409c806b128e014c01e813301b6178c0aa8045009e07344bd8eb70b7625da01ec03d039a049483f4055839a013c81440539dd6306c79b404f998a4482010c3d31bf6008473e8e6104d623fa015c0eb005500d600180170c8a185c06a8033090606f414c829b009e4cd401a920123f206bc02d806b01d610a44a3801101a20acc879404f8006005c32286150c2e4434019848308ca149c09d874f0a8d0136a8d8428806300c405681cb039e3a4a018c0311d3a07547544031818a02f48b8402b805600c2023c96f03364d5a017c02f123d00f673e8e6f1c5a069c71f403180623a6c75981d51d4d00c601880c5017a45ba018d177039a462a017c92311f20054182402b80d6004200bc0e30005005647c81fb123d00464bd84b512dd001603a81428007013414d807f009a000c00a8047000a05441248eec800b00440b580050102193c0a2818503ce078c0158321002e045c01e80310b6e00ba018c14503f603fc032402f81da4d5a015c16b0102193c37040178006079c0c28145009e016a00ac04d000a004401583b7002e06140ad81e7000e05c400181450232020427f864f01621db4793938128c21df40e4838d03b602a429d801500de03ec043401780060cdc7fc8eed2a7207fc00b86a3000e017c031402b800a00440b880810c9e05140b28183028d0016026800300ea0a6c002805280230134001802f0056004447780748023001c001802f005602ac07280a900de06e40b48010805701fc003804d000600bc0d881e7030a0014015835d028a00c4072804f002206dc2a7404f81be19440cf40318aee079c0c281450062013c0ae80eb232a04240ea8089028d013e001808b037204f400891d3078e013c2858227025d00c60c281450062) (ReplayFast.packedGroup 5 0x17cc2dd8d728017000c0f98015001a00840038019033605f400b85470a7e15cc005401b800604840f98015001a008400380090036007400c819b02fa005c2a385730049007600181f3003a191430a8529000600cc23496630e921dd43a38121004200240aa8025014e372c6ee83ff16c50076001803308d2598c3a4872d0eea1d2c090800d00420004004853f0ae601cc038817d02aa009437c8dcb10b62d8c6ed80cc8037000c01984692cc61d243ba874b024207cc0068021001200142b98155004a372c6b98b630c9a0332002c003006605dc0bc8007001a00041278547000a06fc1468030802b000c00680070002003c01984690036348c512801f0ae6007400c8023004e232c0f98014804f001c006800f2bb9008e00083210396031401886191c310076001800d003e15cc00d8007003a001400b854703e6008c19080128047000c006800f144a00046918007006611a4aee88ca803f000c004800d001e0004691801b004200cc234801e800b00140b38fd31c2656d40e38fb8803b0074010c29b001900760018009001a003c0008d23003600cc234801d0ae6007a00ec0710042007401140218006003400780011a46006c019846908ae0c8404f80271ac100760018009001a003c0008d23006611a43a487470e5a007405380730642027c0098d60803b367c5b9864d07fd00660018033000e0004006800f08d2006400e86450c2a0a6c0108027064200a40cd8d2308ae1d3437d852903e6577415a4029803a003414d80030032008401383210c8a1854003803308d200045f78a2b1a560a94a4c88ca804f1404001402180120084012cd811ade2da40f5809c804700340078d648043000c000800d001e002401984690336348c00fcb711ad2193483e809f1ac10076126800c8033003414d801b03360072006c1430006002401c800d158605545678019159600a40cd826d0c910066001800d003100760008a2b024234aa00dc04b000221046914005801a000c002829b0033058c00481f103222b140ce8154800b000c00c8039000900660018407000210a42b58019079e0f2400380bf07e61d7c1b88eb5016603741ed80e503de08a403b801b0c8a556430a814f003a14a42ee91e102aa024c4558563092a007c051905f0a6a421200fc8ab027e07040c780af04f6018200ec00125b21f9c14e814d2cf2089c0048001003a017406b812f056627844f280851daa277a00ec1a51e16074433e82b90db61c0c0ab401b8006000401986410ae6085496c87e70386062a00cc429003203dc21880dd1f6d006600c80f9057d0066001856b0852000401983cb01e601348f180dd0166))) (q (ReplayFast.packedGroup 3 0x400280150012066c0aa8b4d000e34ba002c0150042001451580090336055451789c7000f029c2d68648800b000c0028021000e00cc234966311961d1c30582a517de0ffc581400580060034010803308d2002c00285730daa11b43a487751456372c51340058006002c0f98021006611a432286150566115c0028749002e1cb4038801900e614a402e400b8036000c0f981350016007432286150a52000c01984692cc61d243a191bb0eea048401080070012007a00bc007001a05f400b8546803f055401280511b960aec9738d72803b000c01984692cc61d2433f87750242003401080090a7e15cc0aa80251b96) (q (ReplayFast.packedGroup 2 0x14190800b013e001c0098d6e800f000c002800b013e0c8400a800d001200440cd8155000e2d8a004c0091ae6004e009800c801700141908015001a0004004800b002e2d7400c80130341006600480011a8e029c10d819e802f066c0008155000e2d32005c001002d00160058001000a005e0108d2a8017) (ReplayFast.packedGroup 0 0x60014006800f0002122401940058042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34509 : (runProg 6 (evenMask 217) (s34509,get4 s34509 0) p34509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h43 h46 h64 h88 h94 h96 h100 h107 h115
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u95 := (R u96 (R u94 (R u88 Z1634 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s34509 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4052 u78 78),Z7213,(R u1 Z4 1)⟩,⟨(R (R Z911 u86 86) u90 90),(R (R (R Z4997 u78 78) u100 100) u115 115),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u71 Z2022 71),Z5488,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2938 57),Z6732,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z184,(R (R Z4598 u43 43) u107 107),Z7379,Z184⟩,⟨(R u7 Z1146 7),Z5100,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2281,(R Z5653 u100 100),Z2281,Z2281⟩,⟨Z3337,Z6827,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z398 1),(R Z4774 u86 86),Z7566,(R u1 Z398 1)⟩,⟨Z1579,(R Z5212 u86 86),Z1579,Z1579⟩,⟨(R u57 Z2521 57),(R Z5733 u115 115),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3583,Z6928,Z3583,Z3583⟩⟩,⟨⟨(R Z596 u92 92),Z4880,Z7818,(R Z596 u92 92)⟩,⟨Z1834,(R Z5301 u86 86),Z1834,Z1834⟩,⟨(R Z2718 u100 100),(R (R Z5815 u43 43) u107 107),(R Z2718 u100 100),(R Z2718 u100 100)⟩,⟨Z3789,(R Z7069 u80 80),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4170 u115 115),Z7266,(R u65 Z25 65)⟩,⟨(R Z966 u115 115),(R Z5020 u78 78),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z2070,(R (R Z5521 u93 93) u100 100),Z2070,Z2070⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6750,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z267,Z4648,(R Z7420 u80 80),Z267⟩,⟨(R u88 (R Z1231 u86 86) 88),(R Z5136 u100 100),(R u88 (R Z1231 u86 86) 88),(R u88 (R Z1231 u86 86) 88)⟩,⟨Z2332,(R Z5670 u100 100),Z2332,Z2332⟩,⟨Z3388,Z6863,Z3388,Z3388⟩⟩,⟨⟨(R u26 Z459 26),(R Z4808 u115 115),Z7613,(R u26 Z459 26)⟩,⟨Z1712,(R (R Z5231 u86 86) u93 93),Z1712,Z1712⟩,⟨Z2590,(R (R Z5753 u43 43) u107 107),Z2590,Z2590⟩,⟨Z3642,Z6959,Z3642,Z3642⟩⟩,⟨⟨Z654,Z4903,Z7842,Z654⟩,⟨Z1900,(R Z5424 u93 93),Z1900,Z1900⟩,⟨(R u62 Z2774 62),Z5848,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3830,Z7105,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4336 u43 43) u107 107),(R Z7294 u80 80),(R u1 Z41 1)⟩,⟨Z1000,(R Z5046 u78 78),Z1000,Z1000⟩,⟨(R u121 Z2117 121),(R Z5544 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3105,Z6775,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z317 7),Z4728,(R Z7481 u80 80),(R u7 Z317 7)⟩,⟨Z1358,(R (R Z5157 u43 43) u107 107),Z1358,Z1358⟩,⟨Z2430,(R (R Z5688 u100 100) u115 115),Z2430,Z2430⟩,⟨Z3451,Z6882,Z3451,Z3451⟩⟩,⟨⟨Z522,(R Z4843 u100 100),Z7665,Z522⟩,⟨(R Z1760 u100 100),(R Z5262 u86 86),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2667,Z5778,Z2667,Z2667⟩,⟨Z3696,Z7018,Z3696,Z3696⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4922 u78 78) u86 86),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1945 u46 46),(R Z5453 u100 100),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2836,(R Z5867 u115 115),Z2836,Z2836⟩,⟨Z3875,Z7154,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4494 u100 100) u115 115),Z7326,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,(R (R Z5068 u86 86) u115 115),Z1049,Z1049⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5564 u93 93),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R Z3234 u64 64),Z6801,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z334,Z4753,Z7539,Z334⟩,⟨(R u28 (R u26 Z1410 26) 28),Z5177,(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨Z2472,(R Z5705 u100 100),Z2472,Z2472⟩,⟨Z3517,Z6900,Z3517,Z3517⟩⟩,⟨⟨(R u28 Z556 28),Z4862,(R Z7785 u95 95),(R u28 Z556 28)⟩,⟨(R (R Z1817 u107 107) u115 115),(R (R (R Z5278 u43 43) u86 86) u107 107),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨Z2683,(R (R Z5796 u43 43) u107 107),Z2683,Z2683⟩,⟨Z3757,Z7051,Z3757,Z3757⟩⟩,⟨⟨(R u65 Z843 65),(R Z4963 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1986 7),Z5471,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2875,Z6395,Z2875,Z2875⟩,⟨Z3990,Z7175,Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4084 u78 78),Z7224,(R u1 Z12 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5002 u78 78),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2032,Z5492,Z2032,Z2032⟩,⟨(R u57 Z2943 57),Z6736,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z191 u100 100),(R (R (R Z4604 u43 43) u107 107) u115 115),Z7384,(R Z191 u100 100)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R Z5109 u93 93),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R (R Z2290 u100 100) u107 107),(R (R Z5658 u100 100) u115 115),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3355,(R Z6850 u95 95),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4779 u86 86) u115 115),(R Z7598 u95 95),(R u65 Z421 65)⟩,⟨(R u1 Z1672 1),(R Z5216 u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2550 121),Z5737,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3591,(R Z6934 u80 80),Z3591,Z3591⟩⟩,⟨⟨Z609,Z4887,Z7823,Z609⟩,⟨Z1838,(R (R Z5305 u86 86) u115 115),Z1838,Z1838⟩,⟨Z2740,Z5825,Z2740,Z2740⟩,⟨Z3803,(R Z7075 u80 80),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4184,Z7273,(R u65 Z29 65)⟩,⟨Z970,(R (R (R (R Z5024 u43 43) u78 78) u107 107) u115 115),Z970,Z970⟩,⟨(R Z2077 u100 100),(R (R Z5526 u93 93) u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z3022 57),Z6757,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z271,Z4672,(R (R Z7458 u80 80) u95 95),Z271⟩,⟨(R u57 Z1248 57),Z5141,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R (R Z5674 u43 43) u100 100) u107 107),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3415,Z6867,Z3415,Z3415⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4812,Z7621,(R (R Z487 u78 78) u90 90)⟩,⟨Z1726,(R (R Z5250 u86 86) u100 100),Z1726,Z1726⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R Z5757 u43 43) u107 107),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3651,Z6969,Z3651,Z3651⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4909 u78 78) u100 100),Z7847,(R (R Z677 u30 30) u46 46)⟩,⟨Z1911,(R Z5429 u93 93),Z1911,Z1911⟩,⟨(R u62 Z2783 62),(R Z5854 u115 115),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3840,Z7117,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4388 u43 43) u93 93) u107 107),(R Z7300 u80 80),(R u1 Z45 1)⟩,⟨(R u88 Z1009 88),(R Z5053 u78 78),(R u88 Z1009 88),(R u88 Z1009 88)⟩,⟨(R Z2131 u107 107),(R Z5549 u93 93),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3121 u92 92) u122 122),(R Z6780 u80 80),(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4736 u78 78),Z7493,(R u71 Z321 71)⟩,⟨(R (R Z1388 u92 92) u95 95),(R (R Z5161 u43 43) u107 107),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2441,(R (R Z5693 u100 100) u115 115),Z2441,Z2441⟩,⟨Z3469,(R Z6886 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R Z543 u107 107),(R Z4847 u100 100),Z7677,(R Z543 u107 107)⟩,⟨(R Z1764 u100 100),(R Z5266 u86 86),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2671,Z5783,Z2671,Z2671⟩,⟨Z3712,Z7029,Z3712,Z3712⟩⟩,⟨⟨(R (R Z754 u80 80) u95 95),(R (R Z4930 u78 78) u86 86),(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,⟨Z1951,Z5457,Z1951,Z1951⟩,⟨Z2850,Z5871,Z2850,Z2850⟩,⟨Z3879,Z7159,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4512 u100 100),Z7337,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5072 u86 86),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2242,(R Z5571 u93 93),Z2242,Z2242⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),Z6810,(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4758,Z7544,(R u7 Z339 7)⟩,⟨Z1461,Z5181,Z1461,Z1461⟩,⟨Z2485,(R Z5712 u115 115),Z2485,Z2485⟩,⟨Z3524,(R Z6908 u95 95),Z3524,Z3524⟩⟩,⟨⟨(R u28 Z560 28),Z4866,(R Z7796 u95 95),(R u28 Z560 28)⟩,⟨Z1822,(R (R (R Z5282 u43 43) u86 86) u107 107),Z1822,Z1822⟩,⟨Z2689,(R (R Z5801 u43 43) u107 107),Z2689,Z2689⟩,⟨Z3761,Z7055,Z3761,Z3761⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4969 u78 78) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1993 7),(R (R Z5475 u43 43) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2881,Z6683,Z2881,Z2881⟩,⟨(R Z4004 u100 100),Z7182,(R Z4004 u100 100),(R Z4004 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4108 u78 78),Z7233,(R u1 Z16 1)⟩,⟨Z938,(R Z5010 u78 78),Z938,Z938⟩,⟨Z2047,Z5496,Z2047,Z2047⟩,⟨(R u57 Z2947 57),Z6742,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4614 u43 43) u107 107),Z7392,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5127 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2294 u100 100),(R Z5662 u100 100),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3373,(R Z6854 u95 95),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z428 65),(R Z4799 u93 93),(R Z7602 u95 95),(R u65 Z428 65)⟩,⟨(R u65 Z1694 65),(R Z5221 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2573,Z5742,Z2573,Z2573⟩,⟨Z3608,(R Z6940 u80 80),Z3608,Z3608⟩⟩,⟨⟨Z625,Z4892,Z7827,Z625⟩,⟨Z1874,(R Z5310 u86 86),Z1874,Z1874⟩,⟨Z2757,Z5832,Z2757,Z2757⟩,⟨Z3809,(R Z7079 u80 80),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4218 u43 43) u86 86) u107 107),Z7280,(R u65 Z33 65)⟩,⟨(R u28 Z978 28),(R Z5032 u78 78),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2081 u100 100),(R (R Z5530 u93 93) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z3045 121),Z6761,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4688,(R Z7468 u80 80),(R (R Z298 u78 78) u86 86)⟩,⟨(R u28 (R u26 Z1291 26) 28),Z5145,(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨Z2401,(R (R (R Z5678 u43 43) u100 100) u107 107),Z2401,Z2401⟩,⟨Z3427,Z6874,Z3427,Z3427⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4818 u93 93),Z7625,(R (R Z491 u78 78) u90 90)⟩,⟨Z1743,(R (R Z5254 u86 86) u100 100),Z1743,Z1743⟩,⟨Z2618,(R Z5763 u115 115),Z2618,Z2618⟩,⟨Z3663,(R Z7003 u95 95),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z710 7),(R Z4913 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1921,(R (R (R Z5445 u43 43) u100 100) u107 107),Z1921,Z1921⟩,⟨(R u62 Z2790 62),Z5858,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3860,(R Z7142 u95 95),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4416 u93 93),(R Z7304 u80 80),(R u65 Z65 65)⟩,⟨Z1023,(R (R Z5059 u86 86) u93 93),Z1023,Z1023⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R (R Z5553 u43 43) u93 93) u107 107),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6788 u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4743 u78 78),Z7499,(R u71 Z326 71)⟩,⟨(R (R Z1392 u92 92) u95 95),Z5166,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R Z2450 u107 107),(R Z5697 u100 100),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3473,(R Z6892 u95 95),Z3473,Z3473⟩⟩,⟨⟨Z547,Z4852,(R Z7771 u95 95),Z547⟩,⟨(R Z1787 u43 43),(R Z5270 u86 86),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2675,Z5787,Z2675,Z2675⟩,⟨Z3729,Z7037,Z3729,Z3729⟩⟩,⟨⟨(R Z782 u32 32),(R (R Z4935 u78 78) u86 86),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5463,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2855,Z6047,Z2855,Z2855⟩,⟨Z3883,Z7164,Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4554 u43 43) u107 107),(R Z7364 u95 95),Z141⟩,⟨(R (R Z1098 u24 24) u30 30),Z5092,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2257,(R (R Z5578 u93 93) u115 115),Z2257,Z2257⟩,⟨Z3318,Z6814,Z3318,Z3318⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4764,Z7550,(R u88 (R u71 Z363 71) 88)⟩,⟨(R Z1472 u30 30),(R Z5186 u115 115),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2505 u80 80) u128 128),Z5716,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3534,Z6918,Z3534,Z3534⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z4870 u43 43) u107 107),Z7801,(R u28 Z565 28)⟩,⟨Z1826,(R Z5292 u86 86),Z1826,Z1826⟩,⟨Z2705,(R (R Z5805 u43 43) u107 107),Z2705,Z2705⟩,⟨Z3776,Z7061,Z3776,Z3776⟩⟩,⟨⟨Z859,(R (R Z4977 u78 78) u93 93),Z859,Z859⟩,⟨(R u71 Z2007 71),(R (R Z5479 u43 43) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2902 u24 24) u64 64),(R Z6716 u80 80),(R (R Z2902 u24 24) u64 64),(R (R Z2902 u24 24) u64 64)⟩,⟨(R (R Z4016 u43 43) u107 107),(R Z7196 u80 80),(R (R Z4016 u43 43) u107 107),(R (R Z4016 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4144 u100 100),(R Z7261 u95 95),(R u65 Z20 65)⟩,⟨Z943,(R Z5015 u78 78),Z943,Z943⟩,⟨Z2055,Z5503,Z2055,Z2055⟩,⟨(R u121 Z2957 121),Z6746,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4620 u43 43) u107 107),(R Z7405 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u96 (R u88 Z1225 88) 96),(R Z5132 u100 100),(R u96 (R u88 Z1225 88) 96),(R u96 (R u88 Z1225 88) 96)⟩,⟨(R Z2316 u46 46),(R Z5666 u100 100),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3382,Z6859,Z3382,Z3382⟩⟩,⟨⟨(R u26 Z446 26),(R (R Z4804 u43 43) u107 107),Z7607,(R u26 Z446 26)⟩,⟨(R u65 Z1701 65),(R (R (R (R Z5226 u43 43) u86 86) u93 93) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2584 u58 58),Z5748,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3613,Z6947,Z3613,Z3613⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4897 u115 115),Z7832,(R (R Z649 u78 78) u93 93)⟩,⟨Z1894,(R Z5420 u93 93),Z1894,Z1894⟩,⟨(R (R Z2767 u118 118) u125 125),Z5840,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3826,Z7092,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4248 u86 86),Z7286,(R u1 Z37 1)⟩,⟨(R u28 Z985 28),(R Z5040 u78 78),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u57 Z2091 57),(R Z5538 u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3071,(R Z6770 u95 95),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z306 7),Z4712,(R Z7474 u80 80),(R u7 Z306 7)⟩,⟨(R u28 Z1346 28),Z5151,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2425,(R Z5683 u100 100),Z2425,Z2425⟩,⟨Z3443,Z6878,Z3443,Z3443⟩⟩,⟨⟨(R Z515 u43 43),(R Z4838 u100 100),Z7632,(R Z515 u43 43)⟩,⟨Z1756,(R Z5258 u86 86),Z1756,Z1756⟩,⟨Z2632,Z5772,Z2632,Z2632⟩,⟨Z3677,Z7012,Z3677,Z3677⟩⟩,⟨⟨(R u7 Z719 7),(R Z4917 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1925,(R (R Z5449 u100 100) u115 115),Z1925,Z1925⟩,⟨Z2827,Z5862,Z2827,Z2827⟩,⟨Z3866,Z7147,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4480 u43 43) u100 100) u107 107),Z7317,(R u65 Z69 65)⟩,⟨Z1032,(R (R (R Z5064 u43 43) u86 86) u107 107),Z1032,Z1032⟩,⟨Z2164,(R (R (R Z5558 u43 43) u93 93) u107 107),Z2164,Z2164⟩,⟨Z3211,Z6793,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z330 71),(R Z4748 u78 78),(R Z7532 u95 95),(R u71 Z330 71)⟩,⟨(R u28 (R u26 Z1398 26) 28),(R Z5173 u115 115),(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨Z2454,(R (R Z5701 u100 100) u115 115),Z2454,Z2454⟩,⟨Z3501,Z6896,Z3501,Z3501⟩⟩,⟨⟨(R u28 Z552 28),Z4857,(R Z7781 u95 95),(R u28 Z552 28)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5274 u86 86),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2679,(R (R (R Z5791 u43 43) u107 107) u115 115),Z2679,Z2679⟩,⟨Z3738,Z7046,Z3738,Z3738⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4957 u43 43) u78 78) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5467,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2866,Z6155,Z2866,Z2866⟩,⟨(R Z3976 u78 78),Z7169,(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4590 u43 43) u107 107),Z7372,Z164⟩,⟨Z1129,Z5096,Z1129,Z1129⟩,⟨Z2261,(R Z5583 u93 93),Z2261,Z2261⟩,⟨Z3326,Z6822,Z3326,Z3326⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R Z4769 u86 86),Z7561,(R u88 (R u71 Z370 71) 88)⟩,⟨Z1569,Z5192,Z1569,Z1569⟩,⟨(R u57 Z2512 57),(R (R Z5722 u43 43) u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3568,Z6924,Z3568,Z3568⟩⟩,⟨⟨Z581,(R (R Z4874 u43 43) u107 107),Z7810,Z581⟩,⟨Z1830,(R Z5296 u86 86),Z1830,Z1830⟩,⟨(R Z2714 u115 115),(R (R (R Z5810 u43 43) u107 107) u115 115),(R Z2714 u115 115),(R Z2714 u115 115)⟩,⟨Z3783,Z7065,Z3783,Z3783⟩⟩,⟨⟨(R u26 Z879 26),(R (R (R (R Z4993 u43 43) u78 78) u100 100) u107 107),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u71 Z2016 71),Z5484,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u88 Z2911 88),Z6725,(R u88 Z2911 88),(R u88 Z2911 88)⟩,⟨(R Z4030 u115 115),Z7202,(R Z4030 u115 115),(R Z4030 u115 115)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4056 u78 78) u86 86),Z7221,(R u1 Z5 1)⟩,⟨(R (R Z912 u86 86) u90 90),(R (R Z4998 u78 78) u100 100),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R u71 Z2023 71),(R Z5489 u115 115),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2939 57),(R Z6733 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z188,(R (R Z4600 u43 43) u107 107),Z7381,Z188⟩,⟨(R u7 Z1148 7),(R (R Z5103 u93 93) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2284,(R (R (R Z5654 u43 43) u100 100) u107 107),Z2284,Z2284⟩,⟨Z3351,Z6828,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4775 u43 43) u86 86) u107 107),(R Z7569 u95 95),(R u1 Z405 1)⟩,⟨Z1659,(R (R (R Z5213 u43 43) u86 86) u107 107),Z1659,Z1659⟩,⟨(R u121 Z2538 121),Z5734,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3585,Z6930,Z3585,Z3585⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z4881,Z7820,(R (R Z597 u80 80) u92 92)⟩,⟨Z1835,(R Z5302 u86 86),Z1835,Z1835⟩,⟨Z2719,(R (R Z5816 u43 43) u107 107),Z2719,Z2719⟩,⟨Z3799,(R Z7070 u80 80),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4172 u115 115),Z7267,(R u65 Z26 65)⟩,⟨(R Z967 u115 115),(R (R (R Z5021 u43 43) u78 78) u107 107),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨Z2071,(R (R Z5522 u93 93) u100 100),Z2071,Z2071⟩,⟨Z3018,Z6751,Z3018,Z3018⟩⟩,⟨⟨Z268,Z4660,(R Z7428 u80 80),Z268⟩,⟨Z1235,(R Z5137 u100 100),Z1235,Z1235⟩,⟨Z2334,(R Z5671 u100 100),Z2334,Z2334⟩,⟨Z3390,Z6864,Z3390,Z3390⟩⟩,⟨⟨Z462,Z4809,Z7614,Z462⟩,⟨Z1717,(R (R Z5247 u86 86) u100 100),Z1717,Z1717⟩,⟨Z2596,(R (R Z5754 u43 43) u107 107),Z2596,Z2596⟩,⟨Z3645,Z6963,Z3645,Z3645⟩⟩,⟨⟨Z657,(R (R Z4904 u78 78) u86 86),Z7843,Z657⟩,⟨Z1902,(R Z5425 u93 93),Z1902,Z1902⟩,⟨(R u62 Z2777 62),Z5850,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3831,Z7106,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4340,(R Z7295 u80 80),(R u1 Z42 1)⟩,⟨(R u88 Z1002 88),(R (R Z5048 u78 78) u115 115),(R u88 Z1002 88),(R u88 Z1002 88)⟩,⟨(R u121 Z2119 121),(R Z5545 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3118 u122 122) u128 128),Z6776,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),Z4732,(R Z7485 u80 80),(R u71 Z318 71)⟩,⟨Z1359,(R (R Z5158 u43 43) u107 107),Z1359,Z1359⟩,⟨Z2431,(R Z5690 u100 100),Z2431,Z2431⟩,⟨Z3454,Z6883,Z3454,Z3454⟩⟩,⟨⟨Z525,(R (R Z4844 u100 100) u115 115),Z7668,Z525⟩,⟨(R Z1761 u100 100),(R (R Z5263 u86 86) u115 115),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2668,(R Z5779 u115 115),Z2668,Z2668⟩,⟨Z3707,Z7020,Z3707,Z3707⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4925 u78 78) u86 86) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1948 u46 46),Z5454,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2839,(R Z5868 u115 115),Z2839,Z2839⟩,⟨Z3876,Z7155,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4496 u100 100) u115 115),Z7329,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5069 u86 86),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5565 u93 93),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3254,Z6803,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z335 7),(R Z4754 u93 93),Z7540,(R u7 Z335 7)⟩,⟨(R u28 Z1414 28),(R Z5178 u115 115),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5706 u100 100),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3519,Z6901,Z3519,Z3519⟩⟩,⟨⟨Z557,(R Z4863 u115 115),(R Z7786 u95 95),Z557⟩,⟨Z1819,(R (R (R Z5279 u43 43) u86 86) u107 107),Z1819,Z1819⟩,⟨Z2684,(R (R (R Z5797 u43 43) u107 107) u115 115),Z2684,Z2684⟩,⟨Z3758,Z7052,Z3758,Z3758⟩⟩,⟨⟨(R u65 Z845 65),(R Z4964 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1987 7),Z5472,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2876 u115 115),Z6611,(R Z2876 u115 115),(R Z2876 u115 115)⟩,⟨Z3992,Z7176,Z3992,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4088 u43 43) u78 78) u107 107),Z7225,(R u1 Z13 1)⟩,⟨(R (R Z916 u86 86) u90 90),(R Z5004 u78 78),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z2041,Z5493,Z2041,Z2041⟩,⟨(R u57 Z2944 57),(R Z6739 u95 95),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z192 u100 100),(R (R Z4608 u43 43) u107 107),Z7386,(R Z192 u100 100)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R Z5111 u93 93),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨(R Z2291 u107 107),(R Z5659 u100 100),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3357,(R Z6851 u95 95),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z422 65),(R Z4781 u86 86),(R Z7599 u95 95),(R u65 Z422 65)⟩,⟨Z1680,(R Z5218 u86 86),Z1680,Z1680⟩,⟨(R u121 Z2551 121),Z5739,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3593,(R (R Z6937 u80 80) u95 95),Z3593,Z3593⟩⟩,⟨⟨Z620,(R Z4889 u115 115),Z7824,Z620⟩,⟨Z1844,(R Z5307 u86 86),Z1844,Z1844⟩,⟨Z2741,Z5826,Z2741,Z2741⟩,⟨Z3805,(R Z7076 u80 80),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4188,Z7275,(R u65 Z30 65)⟩,⟨(R u28 Z972 28),(R (R (R Z5026 u43 43) u78 78) u107 107),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z2078 u100 100),(R (R (R Z5527 u93 93) u100 100) u115 115),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z3029 57),Z6758,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4674 u115 115),(R Z7461 u80 80),(R (R Z294 u78 78) u86 86)⟩,⟨(R u121 Z1276 121),Z5142,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R (R (R Z5675 u43 43) u100 100) u107 107) u115 115),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3422,Z6868,Z3422,Z3422⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4814 u93 93) u100 100),Z7622,(R Z488 u78 78)⟩,⟨Z1728,(R (R Z5251 u86 86) u100 100),Z1728,Z1728⟩,⟨(R Z2610 u122 122),(R (R Z5758 u43 43) u107 107),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3653,(R Z6973 u95 95),Z3653,Z3653⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4910 u78 78),Z7849,(R (R Z678 u30 30) u46 46)⟩,⟨Z1914,(R Z5430 u93 93),Z1914,Z1914⟩,⟨(R u62 Z2786 62),(R Z5855 u115 115),(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3854,(R Z7138 u95 95),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4392 u93 93),(R Z7301 u80 80),(R u65 Z62 65)⟩,⟨Z1012,(R Z5054 u78 78),Z1012,Z1012⟩,⟨Z2136,(R Z5550 u93 93),Z2136,Z2136⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),(R Z6785 u80 80),(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4737 u78 78) u93 93),Z7495,(R u71 Z322 71)⟩,⟨(R (R Z1389 u92 92) u95 95),(R (R Z5162 u43 43) u107 107),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2443,(R Z5694 u100 100),Z2443,Z2443⟩,⟨Z3470,Z6887,Z3470,Z3470⟩⟩,⟨⟨(R Z544 u107 107),(R Z4848 u100 100),Z7680,(R Z544 u107 107)⟩,⟨Z1768,(R Z5267 u86 86),Z1768,Z1768⟩,⟨Z2672,Z5784,Z2672,Z2672⟩,⟨Z3713,Z7033,Z3713,Z3713⟩⟩,⟨⟨Z771,(R (R Z4931 u78 78) u86 86),Z771,Z771⟩,⟨Z1954,(R Z5459 u115 115),Z1954,Z1954⟩,⟨Z2851,Z5872,Z2851,Z2851⟩,⟨Z3880,Z7160,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4520 u43 43) u107 107),Z7340,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R Z5088 u93 93),Z1082,Z1082⟩,⟨Z2253,(R Z5573 u93 93),Z2253,Z2253⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),Z6811,(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4759 u43 43) u107 107),Z7546,(R u7 Z341 7)⟩,⟨Z1464,Z5182,Z1464,Z1464⟩,⟨(R (R Z2501 u110 110) u128 128),Z5713,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3527,Z6909,Z3527,Z3527⟩⟩,⟨⟨(R u28 Z562 28),Z4867,Z7798,(R u28 Z562 28)⟩,⟨Z1823,(R (R (R Z5283 u43 43) u86 86) u107 107),Z1823,Z1823⟩,⟨Z2690,(R (R (R Z5802 u43 43) u107 107) u115 115),Z2690,Z2690⟩,⟨Z3762,Z7056,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4971 u78 78) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1995 7),(R (R (R Z5476 u43 43) u107 107) u115 115),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2884,Z6695,Z2884,Z2884⟩,⟨Z4010,Z7184,Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4112 u78 78),(R Z7258 u95 95),(R u1 Z17 1)⟩,⟨Z940,(R (R (R Z5012 u43 43) u78 78) u107 107),Z940,Z940⟩,⟨Z2052,Z5497,Z2052,Z2052⟩,⟨(R (R u57 Z2948 57) u58 58),Z6743,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4616 u43 43) u107 107),Z7393,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u96 (R u88 Z1213 88) 96),(R Z5128 u100 100),(R u96 (R u88 Z1213 88) 96),(R u96 (R u88 Z1213 88) 96)⟩,⟨Z2295,(R (R (R Z5663 u43 43) u100 100) u107 107),Z2295,Z2295⟩,⟨Z3375,Z6856,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z430 65),(R Z4801 u100 100),(R Z7603 u95 95),(R u65 Z430 65)⟩,⟨(R u65 Z1695 65),(R (R (R Z5223 u86 86) u93 93) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2576,(R Z5745 u115 115),Z2576,Z2576⟩,⟨Z3609,(R Z6941 u80 80),Z3609,Z3609⟩⟩,⟨⟨Z638,Z4893,Z7828,Z638⟩,⟨Z1876,(R Z5311 u86 86),Z1876,Z1876⟩,⟨Z2758,Z5833,Z2758,Z2758⟩,⟨Z3823,(R Z7081 u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4220 u43 43) u86 86) u107 107),Z7283,(R u65 Z34 65)⟩,⟨(R u28 Z979 28),(R Z5033 u78 78),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z2082 u100 100),(R Z5532 u93 93),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z3048 121),Z6762,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4696 u115 115),(R Z7469 u80 80),(R u7 Z302 7)⟩,⟨(R u28 (R u26 Z1302 26) 28),Z5146,(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨Z2403,(R (R (R Z5679 u43 43) u100 100) u107 107),Z2403,Z2403⟩,⟨Z3428,Z6875,Z3428,Z3428⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4821 u93 93) u115 115),Z7627,(R (R Z492 u78 78) u90 90)⟩,⟨Z1744,(R (R Z5255 u86 86) u100 100),Z1744,Z1744⟩,⟨Z2619,Z5765,Z2619,Z2619⟩,⟨Z3670,Z7009,Z3670,Z3670⟩⟩,⟨⟨(R u7 Z713 7),(R Z4914 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1922,(R Z5446 u100 100),Z1922,Z1922⟩,⟨(R u62 Z2792 62),Z5859,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3861,(R Z7143 u95 95),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4472 u100 100),Z7307,(R u65 Z66 65)⟩,⟨Z1024,(R (R Z5061 u86 86) u100 100),Z1024,Z1024⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R (R (R Z5554 u43 43) u93 93) u107 107) u115 115),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6789 u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4745 u78 78),Z7506,(R u71 Z327 71)⟩,⟨(R Z1393 u95 95),Z5170,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2451,(R (R Z5698 u100 100) u115 115),Z2451,Z2451⟩,⟨Z3475,Z6893,Z3475,Z3475⟩⟩,⟨⟨(R u28 Z549 28),Z4853,(R Z7774 u95 95),(R u28 Z549 28)⟩,⟨Z1788,(R Z5271 u86 86),Z1788,Z1788⟩,⟨Z2676,Z5788,Z2676,Z2676⟩,⟨Z3733,(R Z7038 u80 80),Z3733,Z3733⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4954 u78 78) u100 100),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1973 u118 118),(R (R Z5464 u43 43) u107 107),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2859,Z6083,Z2859,Z2859⟩,⟨Z3884,Z7165,Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4556 u43 43) u107 107),(R Z7366 u95 95),Z161⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z5093 u43 43) u107 107),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2258,(R (R Z5579 u93 93) u115 115),Z2258,Z2258⟩,⟨Z3319,Z6815,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z364 71),Z4765,Z7558,(R u71 Z364 71)⟩,⟨Z1564,Z5187,Z1564,Z1564⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R Z5718 u43 43) u107 107),(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,⟨Z3563,Z6919,Z3563,Z3563⟩⟩,⟨⟨(R u28 Z566 28),(R (R (R Z4871 u43 43) u107 107) u115 115),Z7806,(R u28 Z566 28)⟩,⟨Z1827,(R (R Z5293 u86 86) u115 115),Z1827,Z1827⟩,⟨Z2707,(R (R Z5806 u43 43) u107 107),Z2707,Z2707⟩,⟨Z3778,Z7062,Z3778,Z3778⟩⟩,⟨⟨Z864,(R (R Z4978 u78 78) u93 93),Z864,Z864⟩,⟨(R u71 Z2010 71),(R (R Z5480 u43 43) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2903 u24 24) u64 64),Z6717,(R (R Z2903 u24 24) u64 64),(R (R Z2903 u24 24) u64 64)⟩,⟨Z4022,(R Z7197 u80 80),Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4154 u43 43) u107 107),(R Z7262 u95 95),(R u65 Z21 65)⟩,⟨Z945,(R (R Z5016 u78 78) u115 115),Z945,Z945⟩,⟨Z2058,Z5505,Z2058,Z2058⟩,⟨(R u121 Z2961 121),Z6747,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4640,(R Z7408 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u96 (R u88 Z1226 88) 96),(R (R Z5133 u100 100) u115 115),(R u96 (R u88 Z1226 88) 96),(R u96 (R u88 Z1226 88) 96)⟩,⟨(R Z2318 u46 46),(R (R Z5667 u100 100) u115 115),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3384,Z6860,Z3384,Z3384⟩⟩,⟨⟨(R u26 Z452 26),Z4805,Z7609,(R u26 Z452 26)⟩,⟨(R u65 Z1703 65),(R (R Z5227 u86 86) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2585 u58 58),Z5750,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3620,Z6952,Z3620,Z3620⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4899,Z7833,(R (R Z650 u78 78) u93 93)⟩,⟨Z1897,(R Z5421 u93 93),Z1897,Z1897⟩,⟨(R (R Z2769 u118 118) u125 125),Z5842,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3827,Z7095,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4252 u86 86),Z7287,(R u1 Z38 1)⟩,⟨Z986,(R (R Z5042 u78 78) u115 115),Z986,Z986⟩,⟨(R u57 Z2100 57),(R Z5541 u93 93),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u28 Z3081 28),Z6772,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u7 Z314 7),Z4716,(R Z7477 u80 80),(R u7 Z314 7)⟩,⟨(R u28 Z1347 28),(R Z5152 u115 115),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2426 u43 43),(R Z5684 u100 100),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3445,Z6879,Z3445,Z3445⟩⟩,⟨⟨(R Z518 u43 43),(R Z4839 u100 100),(R Z7654 u95 95),(R Z518 u43 43)⟩,⟨Z1757,(R (R (R Z5259 u43 43) u86 86) u107 107),Z1757,Z1757⟩,⟨Z2634,Z5773,Z2634,Z2634⟩,⟨Z3689,Z7014,Z3689,Z3689⟩⟩,⟨⟨(R u7 Z720 7),(R Z4918 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1928,(R Z5450 u100 100),Z1928,Z1928⟩,⟨Z2830,(R Z5863 u115 115),Z2830,Z2830⟩,⟨Z3868,Z7149,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4484 u100 100),Z7318,(R u65 Z70 65)⟩,⟨Z1041,(R Z5065 u86 86),Z1041,Z1041⟩,⟨Z2166,(R Z5560 u93 93),Z2166,Z2166⟩,⟨Z3231,Z6798,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z331 71),(R Z4749 u78 78),(R Z7533 u95 95),(R u71 Z331 71)⟩,⟨(R u28 Z1403 28),Z5174,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2459,(R Z5702 u100 100),Z2459,Z2459⟩,⟨Z3503,Z6897,Z3503,Z3503⟩⟩,⟨⟨Z553,(R (R Z4859 u43 43) u107 107),(R Z7782 u95 95),Z553⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5275 u86 86),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2680,(R (R Z5793 u43 43) u107 107),Z2680,Z2680⟩,⟨Z3750,Z7048,Z3750,Z3750⟩⟩,⟨⟨(R u1 Z817 1),(R Z4958 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1977,(R Z5468 u115 115),Z1977,Z1977⟩,⟨(R Z2872 u115 115),Z6203,(R Z2872 u115 115),(R Z2872 u115 115)⟩,⟨Z3977,Z7170,Z3977,Z3977⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4592 u43 43) u107 107),Z7375,Z165⟩,⟨(R u7 Z1141 7),(R Z5097 u115 115),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2262,(R Z5584 u93 93),Z2262,Z2262⟩,⟨Z3327,Z6823,Z3327,Z3327⟩⟩,⟨⟨Z387,(R (R Z4770 u86 86) u93 93),Z7562,Z387⟩,⟨(R Z1574 u32 32),(R (R Z5208 u86 86) u93 93),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u57 Z2515 57),(R (R Z5723 u43 43) u107 107),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3570,Z6925,Z3570,Z3570⟩⟩,⟨⟨Z587,(R (R Z4875 u43 43) u107 107),Z7813,Z587⟩,⟨Z1831,(R Z5297 u86 86),Z1831,Z1831⟩,⟨(R (R Z2715 u100 100) u115 115),(R (R Z5811 u43 43) u107 107),(R (R Z2715 u100 100) u115 115),(R (R Z2715 u100 100) u115 115)⟩,⟨Z3784,Z7066,Z3784,Z3784⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z4994 u78 78) u100 100),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u71 Z2018 71),Z5485,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u88 Z2914 88),Z6726,(R u88 Z2914 88),(R u88 Z2914 88)⟩,⟨(R Z4032 u115 115),(R Z7206 u95 95),(R Z4032 u115 115),(R Z4032 u115 115)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4074 u78 78) u100 100),Z7222,(R u1 Z6 1)⟩,⟨(R Z913 u86 86),(R (R Z4999 u78 78) u100 100),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2024,Z5490,Z2024,Z2024⟩,⟨(R u57 Z2940 57),Z6734,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z189 u100 100),(R (R (R Z4602 u43 43) u107 107) u115 115),Z7382,(R Z189 u100 100)⟩,⟨(R u7 Z1149 7),(R Z5105 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2287,(R Z5655 u100 100),Z2287,Z2287⟩,⟨Z3352,(R Z6848 u95 95),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z415 65),(R Z4776 u86 86),Z7572,(R u65 Z415 65)⟩,⟨(R u1 Z1663 1),(R Z5214 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z5735,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3586,(R Z6932 u80 80),Z3586,Z3586⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R Z4884 u115 115),Z7821,(R (R Z598 u80 80) u92 92)⟩,⟨Z1836,(R (R Z5303 u86 86) u115 115),Z1836,Z1836⟩,⟨Z2732,(R Z5818 u115 115),Z2732,Z2732⟩,⟨Z3800,(R (R Z7073 u80 80) u95 95),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4181,Z7269,(R u65 Z27 65)⟩,⟨(R Z968 u115 115),(R (R (R Z5022 u43 43) u78 78) u107 107),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨Z2072,(R (R (R (R Z5523 u43 43) u93 93) u100 100) u107 107),Z2072,Z2072⟩,⟨(R u57 Z3019 57),(R Z6755 u95 95),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z269,Z4665,(R Z7431 u80 80),Z269⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5138,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2336,(R (R (R Z5672 u43 43) u100 100) u107 107),Z2336,Z2336⟩,⟨Z3412,Z6865,Z3412,Z3412⟩⟩,⟨⟨Z470,Z4810,Z7615,Z470⟩,⟨Z1723,(R (R Z5248 u86 86) u100 100),Z1723,Z1723⟩,⟨Z2602,(R (R Z5755 u43 43) u107 107),Z2602,Z2602⟩,⟨Z3647,Z6965,Z3647,Z3647⟩⟩,⟨⟨Z663,(R Z4906 u78 78),Z7844,Z663⟩,⟨Z1903,(R Z5427 u93 93),Z1903,Z1903⟩,⟨(R u62 Z2780 62),Z5851,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3833,Z7111,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4350 u115 115),(R (R Z7298 u80 80) u95 95),(R u1 Z43 1)⟩,⟨(R u88 Z1003 88),(R (R Z5049 u78 78) u115 115),(R u88 Z1003 88),(R u88 Z1003 88)⟩,⟨(R u121 Z2126 121),(R (R Z5546 u93 93) u115 115),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z6777,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4733 u78 78),(R Z7487 u80 80),(R u71 Z319 71)⟩,⟨Z1381,(R (R Z5159 u43 43) u107 107),Z1381,Z1381⟩,⟨Z2435,(R Z5691 u100 100),Z2435,Z2435⟩,⟨Z3456,Z6884,Z3456,Z3456⟩⟩,⟨⟨Z540,(R Z4845 u100 100),Z7671,Z540⟩,⟨(R Z1762 u100 100),(R Z5264 u86 86),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2669,(R Z5780 u115 115),Z2669,Z2669⟩,⟨Z3708,Z7026,Z3708,Z3708⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4927 u78 78) u86 86),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1949 u46 46),(R (R Z5455 u43 43) u107 107),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2842,Z5869,Z2842,Z2842⟩,⟨Z3877,Z7156,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4500 u100 100),Z7330,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1072 u86 86),(R Z5070 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5569 u93 93),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6804,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4756 u100 100),Z7541,(R u7 Z336 7)⟩,⟨(R (R u28 Z1419 28) u32 32),Z5179,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5708 u43 43) u107 107),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3521,Z6904,Z3521,Z3521⟩⟩,⟨⟨(R u28 Z558 28),Z4864,(R Z7789 u95 95),(R u28 Z558 28)⟩,⟨Z1820,(R (R (R (R Z5280 u43 43) u86 86) u107 107) u115 115),Z1820,Z1820⟩,⟨Z2685,(R (R Z5799 u43 43) u107 107),Z2685,Z2685⟩,⟨Z3759,(R Z7053 u80 80),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z847 65),(R Z4965 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1990 7),(R (R Z5473 u43 43) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2877 u115 115),Z6639,(R Z2877 u115 115),(R Z2877 u115 115)⟩,⟨(R Z3996 u93 93),(R Z7179 u95 95),(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4092 u78 78),(R Z7229 u95 95),(R u1 Z14 1)⟩,⟨Z917,(R Z5005 u78 78),Z917,Z917⟩,⟨Z2042,(R Z5494 u115 115),Z2042,Z2042⟩,⟨(R u57 Z2945 57),Z6740,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4610 u43 43) u107 107),Z7387,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5113 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z5660 u100 100),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3359,(R Z6852 u95 95),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z424 65),(R Z4782 u86 86),(R Z7600 u95 95),(R u65 Z424 65)⟩,⟨(R u65 Z1689 65),(R Z5219 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2556 u115 115),Z5740,(R Z2556 u115 115),(R Z2556 u115 115)⟩,⟨Z3594,(R Z6938 u80 80),Z3594,Z3594⟩⟩,⟨⟨Z621,Z4890,Z7825,Z621⟩,⟨Z1871,(R Z5308 u86 86),Z1871,Z1871⟩,⟨Z2743,Z5827,Z2743,Z2743⟩,⟨Z3806,(R Z7077 u80 80),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4205 u86 86) u100 100),Z7276,(R u65 Z31 65)⟩,⟨Z973,(R (R (R Z5027 u43 43) u78 78) u107 107),Z973,Z973⟩,⟨(R Z2079 u100 100),(R (R Z5528 u93 93) u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z3031 57),Z6759,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z295 u78 78),Z4680,(R Z7463 u80 80),(R Z295 u78 78)⟩,⟨(R u121 Z1277 121),(R Z5143 u115 115),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R (R Z5676 u43 43) u100 100) u107 107),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3424,Z6869,Z3424,Z3424⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4816 u93 93),Z7623,(R (R Z489 u78 78) u90 90)⟩,⟨Z1729,(R (R Z5252 u86 86) u100 100),Z1729,Z1729⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z5759 u43 43) u107 107),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3656,Z6976,Z3656,Z3656⟩⟩,⟨⟨Z705,(R Z4911 u78 78),Z7852,Z705⟩,⟨Z1919,(R Z5443 u100 100),Z1919,Z1919⟩,⟨(R u62 Z2787 62),(R Z5856 u115 115),(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3858,(R Z7139 u95 95),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4408 u93 93),(R Z7302 u80 80),(R u65 Z63 65)⟩,⟨(R u88 Z1015 88),(R Z5056 u78 78),(R u88 Z1015 88),(R u88 Z1015 88)⟩,⟨Z2145,(R (R (R Z5551 u43 43) u93 93) u107 107),Z2145,Z2145⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6786 u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4739 u78 78) u100 100),Z7496,(R u71 Z324 71)⟩,⟨(R (R Z1390 u92 92) u95 95),(R (R Z5163 u43 43) u107 107),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R Z2448 u107 107),(R Z5695 u100 100),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3471,Z6888,Z3471,Z3471⟩⟩,⟨⟨(R Z545 u107 107),Z4849,Z7682,(R Z545 u107 107)⟩,⟨Z1771,(R (R (R Z5268 u43 43) u86 86) u107 107),Z1771,Z1771⟩,⟨Z2673,Z5785,Z2673,Z2673⟩,⟨Z3715,Z7034,Z3715,Z3715⟩⟩,⟨⟨(R Z779 u32 32),(R (R (R Z4932 u78 78) u86 86) u115 115),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1957,Z5461,Z1957,Z1957⟩,⟨Z2853,Z6007,Z2853,Z2853⟩,⟨Z3881,Z7161,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4544,Z7341,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1086,(R Z5090 u100 100),Z1086,Z1086⟩,⟨Z2254,(R Z5575 u93 93),Z2254,Z2254⟩,⟨(R (R Z3263 u95 95) u125 125),Z6812,(R (R Z3263 u95 95) u125 125),(R (R Z3263 u95 95) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z4762,Z7547,(R u7 Z343 7)⟩,⟨(R Z1469 u30 30),(R Z5184 u115 115),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z5714,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3530,Z6911,Z3530,Z3530⟩⟩,⟨⟨(R u28 Z563 28),(R (R Z4868 u43 43) u107 107),Z7799,(R u28 Z563 28)⟩,⟨Z1824,(R (R (R Z5284 u43 43) u86 86) u107 107),Z1824,Z1824⟩,⟨Z2692,(R (R Z5803 u43 43) u107 107),Z2692,Z2692⟩,⟨Z3763,(R Z7059 u95 95),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4973 u78 78) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1996 7),(R (R Z5477 u43 43) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2899 u64 64),Z6713,(R Z2899 u64 64),(R Z2899 u64 64)⟩,⟨Z4012,Z7185,Z4012,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4116 u78 78),(R Z7259 u95 95),(R u1 Z18 1)⟩,⟨Z941,(R Z5013 u78 78),Z941,Z941⟩,⟨Z2053,(R Z5500 u115 115),Z2053,Z2053⟩,⟨(R u121 Z2955 121),Z6744,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4618 u43 43) u107 107),Z7394,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u88 Z1215 88),(R (R (R Z5129 u43 43) u100 100) u107 107),(R u88 Z1215 88),(R u88 Z1215 88)⟩,⟨Z2310,(R Z5664 u100 100),Z2310,Z2310⟩,⟨Z3376,Z6857,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z431 65),Z4802,(R Z7604 u95 95),(R u65 Z431 65)⟩,⟨(R u65 Z1698 65),(R (R Z5224 u86 86) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2581 u58 58),(R Z5746 u115 115),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3610,(R Z6942 u80 80),Z3610,Z3610⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4895 u115 115),Z7830,(R (R Z646 u78 78) u93 93)⟩,⟨Z1879,(R Z5312 u86 86),Z1879,Z1879⟩,⟨Z2761,Z5834,Z2761,Z2761⟩,⟨Z3824,Z7087,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z35,(R Z4240 u86 86),Z7284,Z35⟩,⟨Z980,(R (R Z5037 u78 78) u115 115),Z980,Z980⟩,⟨Z2083,(R Z5534 u93 93),Z2083,Z2083⟩,⟨(R u121 Z3057 121),(R Z6764 u80 80),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4704 u115 115),(R Z7471 u80 80),(R u7 Z304 7)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),Z5147,(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨Z2404,(R Z5681 u100 100),Z2404,Z2404⟩,⟨Z3430,Z6876,Z3430,Z3430⟩⟩,⟨⟨Z493,(R Z4823 u93 93),Z7630,Z493⟩,⟨Z1746,(R (R Z5256 u86 86) u100 100),Z1746,Z1746⟩,⟨Z2620,Z5768,Z2620,Z2620⟩,⟨Z3672,Z7010,Z3672,Z3672⟩⟩,⟨⟨(R u7 Z714 7),(R Z4915 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1923,(R Z5447 u100 100),Z1923,Z1923⟩,⟨Z2825,Z5860,Z2825,Z2825⟩,⟨Z3862,Z7145,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4474 u100 100),(R Z7311 u95 95),(R u65 Z67 65)⟩,⟨Z1025,(R Z5062 u86 86),Z1025,Z1025⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R (R Z5556 u43 43) u93 93) u107 107),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u62 Z3181 62),(R Z6790 u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4746 u78 78) u115 115),Z7509,(R u71 Z328 71)⟩,⟨(R u28 (R u26 Z1396 26) 28),Z5171,(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,⟨(R Z2452 u107 107),(R (R Z5699 u100 100) u115 115),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3498,Z6894,Z3498,Z3498⟩⟩,⟨⟨Z550,(R Z4854 u115 115),(R Z7777 u95 95),Z550⟩,⟨(R Z1790 u43 43),(R (R Z5272 u86 86) u115 115),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2677,(R (R Z5789 u43 43) u107 107),Z2677,Z2677⟩,⟨Z3735,Z7041,Z3735,Z3735⟩⟩,⟨⟨(R Z784 u32 32),(R Z4955 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5465,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2860,Z6095,Z2860,Z2860⟩,⟨Z3885,Z7167,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z162,(R Z4570 u115 115),(R Z7368 u95 95),Z162⟩,⟨(R Z1101 u30 30),Z5094,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2259,(R Z5581 u93 93),Z2259,Z2259⟩,⟨Z3321,Z6816,Z3321,Z3321⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z4766,Z7559,(R u88 (R u71 Z366 71) 88)⟩,⟨Z1566,Z5188,Z1566,Z1566⟩,⟨Z2507,(R (R Z5719 u43 43) u107 107),Z2507,Z2507⟩,⟨Z3564,Z6920,Z3564,Z3564⟩⟩,⟨⟨Z574,(R (R Z4872 u43 43) u107 107),Z7808,Z574⟩,⟨Z1828,(R Z5294 u86 86),Z1828,Z1828⟩,⟨Z2710,(R (R (R Z5808 u43 43) u107 107) u115 115),Z2710,Z2710⟩,⟨Z3780,Z7063,Z3780,Z3780⟩⟩,⟨⟨(R u26 Z875 26),(R (R Z4991 u78 78) u100 100),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u71 Z2012 71),Z5481,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2904 u24 24) u64 64),Z6723,(R (R Z2904 u24 24) u64 64),(R (R Z2904 u24 24) u64 64)⟩,⟨Z4026,(R Z7198 u80 80),Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4156 u43 43) u107 107),(R Z7263 u95 95),(R u65 Z22 65)⟩,⟨Z948,(R Z5018 u78 78),Z948,Z948⟩,⟨Z2059,Z5506,Z2059,Z2059⟩,⟨(R u121 Z2962 121),Z6748,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z247,Z4644,(R Z7409 u80 80),Z247⟩,⟨(R u88 Z1227 88),(R Z5134 u100 100),(R u88 Z1227 88),(R u88 Z1227 88)⟩,⟨(R Z2319 u46 46),(R Z5668 u100 100),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3385,Z6861,Z3385,Z3385⟩⟩,⟨⟨Z453,Z4806,Z7610,Z453⟩,⟨(R u65 Z1704 65),(R (R Z5228 u86 86) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2586 u58 58),Z5751,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3627,Z6953,Z3627,Z3627⟩⟩,⟨⟨(R Z651 u93 93),Z4901,Z7834,(R Z651 u93 93)⟩,⟨Z1898,(R (R (R Z5422 u43 43) u93 93) u107 107),Z1898,Z1898⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z5844 u115 115),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3828,Z7101,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4322 u100 100),Z7290,(R u1 Z39 1)⟩,⟨(R u28 Z990 28),(R Z5044 u78 78),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u57 Z2102 57),(R (R (R Z5542 u43 43) u93 93) u107 107),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u28 Z3091 28),Z6773,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u7 Z315 7),Z4720,(R Z7479 u80 80),(R u7 Z315 7)⟩,⟨(R u28 Z1349 28),Z5155,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2427 u43 43),(R Z5685 u100 100),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3446,Z6880,Z3446,Z3446⟩⟩,⟨⟨(R Z519 u43 43),(R (R (R Z4840 u43 43) u100 100) u107 107),(R Z7659 u95 95),(R Z519 u43 43)⟩,⟨Z1758,(R Z5260 u86 86),Z1758,Z1758⟩,⟨Z2635,Z5776,Z2635,Z2635⟩,⟨Z3690,Z7016,Z3690,Z3690⟩⟩,⟨⟨(R u7 Z722 7),(R Z4919 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1931,(R Z5451 u100 100),Z1931,Z1931⟩,⟨Z2833,(R Z5864 u115 115),Z2833,Z2833⟩,⟨Z3873,Z7152,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4490 u100 100),Z7320,(R u65 Z71 65)⟩,⟨Z1044,(R Z5066 u86 86),Z1044,Z1044⟩,⟨Z2171,(R Z5562 u93 93),Z2171,Z2171⟩,⟨(R Z3232 u64 64),Z6799,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4750 u78 78),(R Z7536 u95 95),(R u71 Z332 71)⟩,⟨(R u28 (R u26 Z1408 26) 28),Z5175,(R u28 (R u26 Z1408 26) 28),(R u28 (R u26 Z1408 26) 28)⟩,⟨Z2461,(R Z5703 u100 100),Z2461,Z2461⟩,⟨Z3505,Z6898,Z3505,Z3505⟩⟩,⟨⟨(R u28 Z554 28),Z4860,(R Z7783 u95 95),(R u28 Z554 28)⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),(R Z5276 u86 86),(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,⟨Z2681,(R (R Z5794 u43 43) u107 107),Z2681,Z2681⟩,⟨Z3754,Z7049,Z3754,Z3754⟩⟩,⟨⟨(R u1 Z823 1),(R Z4960 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1981 7),Z5469,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2873 u115 115),Z6227,(R Z2873 u115 115),(R Z2873 u115 115)⟩,⟨Z3978,Z7172,Z3978,Z3978⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4594 u43 43) u107 107),Z7377,Z166⟩,⟨(R u7 Z1143 7),Z5098,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2268,(R Z5585 u93 93),Z2268,Z2268⟩,⟨Z3328,Z6824,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4772 u86 86) u100 100),Z7564,(R u1 Z389 1)⟩,⟨(R Z1576 u32 32),(R (R Z5210 u86 86) u100 100),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R u57 Z2516 57),(R (R Z5724 u43 43) u107 107),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3581,Z6926,Z3581,Z3581⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z4876,Z7815,(R (R Z593 u80 80) u92 92)⟩,⟨Z1832,(R Z5299 u86 86),Z1832,Z1832⟩,⟨(R (R Z2716 u100 100) u115 115),(R (R Z5812 u43 43) u107 107),(R (R Z2716 u100 100) u115 115),(R (R Z2716 u100 100) u115 115)⟩,⟨Z3786,Z7067,Z3786,Z3786⟩⟩,⟨⟨Z894,(R (R Z4995 u78 78) u100 100),Z894,Z894⟩,⟨(R u71 Z2019 71),Z5486,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u88 Z2923 88),Z6727,(R u88 Z2923 88),(R u88 Z2923 88)⟩,⟨Z4036,Z7207,Z4036,Z4036⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4076 u78 78) u100 100),Z7223,(R u1 Z7 1)⟩,⟨(R Z914 u90 90),(R (R Z5000 u78 78) u100 100),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2030,Z5491,Z2030,Z2030⟩,⟨(R u57 Z2942 57),Z6735,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z190 u100 100),(R (R (R Z4603 u43 43) u107 107) u115 115),Z7383,(R Z190 u100 100)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R (R (R Z5106 u43 43) u93 93) u107 107),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5657 u100 100),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3353,(R Z6849 u95 95),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z418 65),(R Z4778 u86 86),Z7577,(R u65 Z418 65)⟩,⟨(R u1 Z1666 1),(R Z5215 u86 86),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),Z5736,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3589,(R Z6933 u80 80),Z3589,Z3589⟩⟩,⟨⟨Z599,Z4886,Z7822,Z599⟩,⟨Z1837,(R (R Z5304 u86 86) u115 115),Z1837,Z1837⟩,⟨Z2735,Z5822,Z2735,Z2735⟩,⟨Z3801,(R Z7074 u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4183,Z7270,(R u65 Z28 65)⟩,⟨(R Z969 u115 115),(R (R (R Z5023 u43 43) u78 78) u107 107),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z2076,(R (R Z5524 u93 93) u100 100),Z2076,Z2076⟩,⟨(R u57 Z3020 57),Z6756,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z270,Z4668,(R (R Z7455 u80 80) u95 95),Z270⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5139 u43 43) u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R (R Z5673 u43 43) u100 100) u107 107),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3413,Z6866,Z3413,Z3413⟩⟩,⟨⟨Z481,Z4811,Z7616,Z481⟩,⟨Z1724,(R (R (R (R Z5249 u43 43) u86 86) u100 100) u107 107),Z1724,Z1724⟩,⟨(R (R Z2607 u118 118) u122 122),(R (R (R Z5756 u43 43) u107 107) u115 115),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3649,Z6967,Z3649,Z3649⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4907 u78 78) u93 93),Z7846,(R (R Z675 u30 30) u46 46)⟩,⟨Z1905,(R Z5428 u93 93),Z1905,Z1905⟩,⟨(R u62 Z2781 62),Z5852,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3837,Z7112,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4376 u93 93) u100 100),(R Z7299 u80 80),(R u1 Z44 1)⟩,⟨(R u88 Z1008 88),(R Z5052 u78 78),(R u88 Z1008 88),(R u88 Z1008 88)⟩,⟨(R u121 Z2128 121),(R Z5547 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),(R Z6779 u80 80),(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4734 u78 78) u86 86),Z7489,(R u71 Z320 71)⟩,⟨Z1387,(R (R (R Z5160 u43 43) u107 107) u115 115),Z1387,Z1387⟩,⟨Z2437,(R Z5692 u100 100),Z2437,Z2437⟩,⟨Z3458,Z6885,Z3458,Z3458⟩⟩,⟨⟨(R Z541 u107 107),(R Z4846 u100 100),Z7672,(R Z541 u107 107)⟩,⟨Z1763,(R Z5265 u86 86),Z1763,Z1763⟩,⟨Z2670,(R Z5782 u115 115),Z2670,Z2670⟩,⟨Z3710,Z7027,Z3710,Z3710⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R (R Z4928 u43 43) u78 78) u86 86) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1950 u46 46),Z5456,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2849,Z5870,Z2849,Z2849⟩,⟨Z3878,Z7158,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4508 u100 100),(R Z7334 u95 95),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5071 u86 86),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5570 u93 93),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),(R Z6809 u95 95),(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4757,Z7543,(R u7 Z338 7)⟩,⟨Z1459,Z5180,Z1459,Z1459⟩,⟨(R (R Z2480 u46 46) u64 64),Z5711,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3522,Z6905,Z3522,Z3522⟩⟩,⟨⟨Z559,Z4865,(R Z7791 u95 95),Z559⟩,⟨Z1821,(R (R (R Z5281 u43 43) u86 86) u107 107),Z1821,Z1821⟩,⟨Z2686,(R (R Z5800 u43 43) u107 107),Z2686,Z2686⟩,⟨Z3760,Z7054,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4967 u78 78) u93 93) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1992 7),(R (R Z5474 u43 43) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2878,Z6675,Z2878,Z2878⟩,⟨(R Z4002 u100 100),Z7181,(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4100 u78 78),Z7232,(R u1 Z15 1)⟩,⟨Z926,(R Z5009 u78 78),Z926,Z926⟩,⟨Z2044,Z5495,Z2044,Z2044⟩,⟨(R u57 Z2946 57),Z6741,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4612 u43 43) u107 107),Z7390,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5114 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z5661 u100 100),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3372,(R Z6853 u95 95),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z427 65),(R Z4783 u86 86),(R Z7601 u95 95),(R u65 Z427 65)⟩,⟨(R u65 Z1692 65),(R Z5220 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z5741,Z2560,Z2560⟩,⟨Z3606,(R Z6939 u80 80),Z3606,Z3606⟩⟩,⟨⟨Z623,Z4891,Z7826,Z623⟩,⟨Z1873,(R Z5309 u86 86),Z1873,Z1873⟩,⟨Z2744,(R Z5829 u115 115),Z2744,Z2744⟩,⟨Z3808,(R Z7078 u80 80),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4208 u86 86) u100 100),Z7278,(R u65 Z32 65)⟩,⟨Z974,(R (R (R Z5028 u43 43) u78 78) u107 107),Z974,Z974⟩,⟨Z2080,(R (R Z5529 u93 93) u100 100),Z2080,Z2080⟩,⟨(R u57 Z3033 57),Z6760,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4684,(R Z7466 u80 80),(R (R Z297 u78 78) u86 86)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5144,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2347 u125 125),(R (R (R Z5677 u43 43) u100 100) u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3425,Z6872,Z3425,Z3425⟩⟩,⟨⟨(R Z490 u90 90),(R (R (R Z4817 u43 43) u93 93) u107 107),Z7624,(R Z490 u90 90)⟩,⟨Z1734,(R (R (R Z5253 u86 86) u100 100) u115 115),Z1734,Z1734⟩,⟨(R (R Z2612 u118 118) u122 122),(R (R Z5760 u43 43) u107 107),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3661,(R Z7001 u95 95),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4912 u43 43) u78 78) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1920,(R Z5444 u100 100),Z1920,Z1920⟩,⟨(R u62 Z2789 62),Z5857,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3859,(R Z7141 u95 95),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4412 u93 93),(R Z7303 u80 80),(R u65 Z64 65)⟩,⟨(R Z1020 u92 92),(R Z5058 u86 86),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2151,(R (R (R Z5552 u43 43) u93 93) u107 107),Z2151,Z2151⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6787 u80 80),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4742 u43 43) u78 78) u107 107),Z7498,(R u71 Z325 71)⟩,⟨(R Z1391 u92 92),(R (R Z5164 u43 43) u107 107),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2449 u107 107),(R Z5696 u100 100),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3472,Z6889,Z3472,Z3472⟩⟩,⟨⟨Z546,(R (R Z4850 u43 43) u107 107),(R Z7769 u95 95),Z546⟩,⟨Z1777,(R Z5269 u86 86),Z1777,Z1777⟩,⟨Z2674,Z5786,Z2674,Z2674⟩,⟨Z3727,Z7036,Z3727,Z3727⟩⟩,⟨⟨Z780,(R (R Z4934 u78 78) u86 86),Z780,Z780⟩,⟨Z1963,Z5462,Z1963,Z1963⟩,⟨Z2854,Z6015,Z2854,Z2854⟩,⟨Z3882,Z7163,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4548,(R Z7363 u95 95),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1095,Z5091,Z1095,Z1095⟩,⟨Z2256,(R Z5576 u93 93),Z2256,Z2256⟩,⟨Z3317,Z6813,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z361 71),(R Z4763 u115 115),Z7549,(R u71 Z361 71)⟩,⟨(R Z1470 u30 30),(R Z5185 u115 115),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),Z5715,(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,⟨Z3531,Z6912,Z3531,Z3531⟩⟩,⟨⟨Z564,(R (R Z4869 u43 43) u107 107),Z7800,Z564⟩,⟨Z1825,(R Z5289 u86 86),Z1825,Z1825⟩,⟨Z2703,(R (R Z5804 u43 43) u107 107),Z2703,Z2703⟩,⟨Z3775,Z7060,Z3775,Z3775⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4975 u78 78) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1997 7),(R (R Z5478 u43 43) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2900 u24 24) u64 64),Z6715,(R (R Z2900 u24 24) u64 64),(R (R Z2900 u24 24) u64 64)⟩,⟨(R (R Z4014 u43 43) u107 107),(R Z7188 u80 80),(R (R Z4014 u43 43) u107 107),(R (R Z4014 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4130,(R Z7260 u95 95),(R u65 Z19 65)⟩,⟨Z942,(R Z5014 u78 78),Z942,Z942⟩,⟨Z2054,(R Z5502 u115 115),Z2054,Z2054⟩,⟨(R u121 Z2956 121),Z6745,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4619 u43 43) u107 107),(R Z7404 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z5130 u100 100),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2313,(R Z5665 u100 100),Z2313,Z2313⟩,⟨Z3378,Z6858,Z3378,Z3378⟩⟩,⟨⟨Z440,Z4803,Z7605,Z440⟩,⟨(R u65 Z1700 65),(R (R Z5225 u86 86) u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2582 u58 58),Z5747,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3611,(R Z6944 u80 80),Z3611,Z3611⟩⟩,⟨⟨(R Z647 u78 78),(R Z4896 u115 115),Z7831,(R Z647 u78 78)⟩,⟨Z1893,(R (R Z5419 u93 93) u100 100),Z1893,Z1893⟩,⟨(R (R Z2766 u118 118) u125 125),Z5837,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3825,Z7089,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4244 u86 86),Z7285,(R u1 Z36 1)⟩,⟨(R u28 Z984 28),(R Z5039 u78 78),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u57 Z2089 57),(R Z5535 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3069 u107 107) u115 115),Z6765,(R (R Z3069 u107 107) u115 115),(R (R Z3069 u107 107) u115 115)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4708 u115 115),(R Z7472 u80 80),(R u7 Z305 7)⟩,⟨Z1341,(R (R Z5148 u43 43) u107 107),Z1341,Z1341⟩,⟨Z2411,(R (R Z5682 u100 100) u115 115),Z2411,Z2411⟩,⟨Z3441,Z6877,Z3441,Z3441⟩⟩,⟨⟨Z514,(R Z4824 u93 93),Z7631,Z514⟩,⟨Z1755,(R (R Z5257 u86 86) u100 100),Z1755,Z1755⟩,⟨Z2623,(R Z5769 u115 115),Z2623,Z2623⟩,⟨Z3675,Z7011,Z3675,Z3675⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4916 u78 78) u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1924,(R Z5448 u100 100),Z1924,Z1924⟩,⟨Z2826,Z5861,Z2826,Z2826⟩,⟨Z3863,Z7146,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4478 u43 43) u100 100) u107 107),Z7314,(R u65 Z68 65)⟩,⟨Z1027,(R Z5063 u86 86),Z1027,Z1027⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R (R Z5557 u43 43) u93 93) u107 107),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z6791 u80 80),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4747 u78 78),Z7510,(R u71 Z329 71)⟩,⟨(R u28 (R u26 Z1397 26) 28),Z5172,(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨(R Z2453 u107 107),(R (R Z5700 u100 100) u115 115),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3500,Z6895,Z3500,Z3500⟩⟩,⟨⟨Z551,Z4856,(R Z7780 u95 95),Z551⟩,⟨(R Z1791 u43 43),(R Z5273 u86 86),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2678,(R (R Z5790 u43 43) u107 107),Z2678,Z2678⟩,⟨Z3737,(R Z7044 u95 95),Z3737,Z3737⟩⟩,⟨⟨Z811,(R Z4956 u78 78),Z811,Z811⟩,⟨(R (R Z1975 u110 110) u118 118),Z5466,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2865,Z6115,Z2865,Z2865⟩,⟨(R Z3973 u78 78),Z7168,(R Z3973 u78 78),(R Z3973 u78 78)⟩⟩⟩,⟨⟨⟨Z163,Z4584,Z7370,Z163⟩,⟨(R (R Z1102 u24 24) u30 30),Z5095,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2260,(R Z5582 u93 93),Z2260,Z2260⟩,⟨Z3323,Z6817,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z367 71),Z4767,Z7560,(R u71 Z367 71)⟩,⟨Z1568,Z5190,Z1568,Z1568⟩,⟨(R u57 Z2509 57),(R (R (R Z5720 u43 43) u107 107) u115 115),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3566,(R Z6923 u95 95),Z3566,Z3566⟩⟩,⟨⟨Z576,(R (R Z4873 u43 43) u107 107),Z7809,Z576⟩,⟨Z1829,(R Z5295 u86 86),Z1829,Z1829⟩,⟨(R (R Z2713 u100 100) u115 115),(R (R (R Z5809 u43 43) u107 107) u115 115),(R (R Z2713 u100 100) u115 115),(R (R Z2713 u100 100) u115 115)⟩,⟨Z3782,Z7064,Z3782,Z3782⟩⟩,⟨⟨Z877,(R (R Z4992 u78 78) u100 100),Z877,Z877⟩,⟨(R u71 Z2013 71),Z5482,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2910,Z6724,Z2910,Z2910⟩,⟨Z4028,(R Z7199 u80 80),Z4028,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4168,Z7265,(R u65 Z23 65)⟩,⟨Z964,(R Z5019 u78 78),Z964,Z964⟩,⟨Z2064,Z5507,Z2064,Z2064⟩,⟨(R u121 Z2963 121),(R Z6749 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z264,Z4645,(R Z7417 u80 80),Z264⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z5135 u100 100),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R Z2320 u46 46),(R Z5669 u100 100),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3386,Z6862,Z3386,Z3386⟩⟩,⟨⟨(R u26 Z456 26),Z4807,Z7612,(R u26 Z456 26)⟩,⟨Z1706,(R (R Z5229 u86 86) u93 93),Z1706,Z1706⟩,⟨Z2589,Z5752,Z2589,Z2589⟩,⟨Z3632,Z6957,Z3632,Z3632⟩⟩,⟨⟨Z653,Z4902,Z7836,Z653⟩,⟨Z1899,(R Z5423 u93 93),Z1899,Z1899⟩,⟨(R Z2771 u125 125),(R Z5846 u115 115),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3829,Z7103,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4334 u43 43) u107 107),(R Z7293 u80 80),(R u1 Z40 1)⟩,⟨(R u88 Z997 88),(R Z5045 u78 78),(R u88 Z997 88),(R u88 Z997 88)⟩,⟨(R u121 Z2115 121),(R Z5543 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6774,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4724,(R Z7480 u80 80),(R u7 Z316 7)⟩,⟨Z1352,Z5156,Z1352,Z1352⟩,⟨Z2429,(R Z5687 u100 100),Z2429,Z2429⟩,⟨Z3447,Z6881,Z3447,Z3447⟩⟩,⟨⟨Z520,(R Z4842 u100 100),Z7662,Z520⟩,⟨(R Z1759 u100 100),(R Z5261 u86 86),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2666,Z5777,Z2666,Z2666⟩,⟨Z3691,Z7017,Z3691,Z3691⟩⟩,⟨⟨(R u7 Z723 7),(R Z4920 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1937,(R Z5452 u100 100),Z1937,Z1937⟩,⟨Z2834,(R Z5866 u115 115),Z2834,Z2834⟩,⟨Z3874,Z7153,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z87,(R Z4492 u100 100),Z7325,Z87⟩,⟨Z1046,(R Z5067 u86 86),Z1046,Z1046⟩,⟨Z2177,(R Z5563 u93 93),Z2177,Z2177⟩,⟨(R Z3233 u64 64),Z6800,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4751 u86 86),(R Z7537 u95 95),(R u71 Z333 71)⟩,⟨(R u28 (R u26 Z1409 26) 28),Z5176,(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,⟨Z2463,(R Z5704 u100 100),Z2463,Z2463⟩,⟨Z3506,Z6899,Z3506,Z3506⟩⟩,⟨⟨Z555,Z4861,(R Z7784 u95 95),Z555⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z5277 u43 43) u86 86) u107 107),(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,⟨Z2682,(R (R Z5795 u43 43) u107 107),Z2682,Z2682⟩,⟨Z3756,Z7050,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z840 65),(R Z4962 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1984 7),Z5470,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2874 u115 115),Z6271,(R Z2874 u115 115),(R Z2874 u115 115)⟩,⟨(R Z3984 u86 86),(R Z7173 u80 80),(R Z3984 u86 86),(R Z3984 u86 86)⟩⟩⟩,⟨⟨⟨Z179,(R (R Z4596 u43 43) u107 107),Z7378,Z179⟩,⟨(R u7 Z1145 7),Z5099,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2280,(R Z5586 u93 93),Z2280,Z2280⟩,⟨Z3335,Z6826,Z3335,Z3335⟩⟩,⟨⟨(R u1 Z392 1),(R Z4773 u86 86),Z7565,(R u1 Z392 1)⟩,⟨(R Z1578 u32 32),(R Z5211 u86 86),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u57 Z2518 57),Z5729,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3582,Z6927,Z3582,Z3582⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R Z4878 u115 115),Z7817,(R (R Z595 u80 80) u92 92)⟩,⟨Z1833,(R Z5300 u86 86),Z1833,Z1833⟩,⟨(R (R Z2717 u100 100) u115 115),(R (R Z5814 u43 43) u107 107),(R (R Z2717 u100 100) u115 115),(R (R Z2717 u100 100) u115 115)⟩,⟨Z3787,(R Z7068 u80 80),Z3787,Z3787⟩⟩,⟨⟨Z906,(R (R Z4996 u78 78) u100 100),Z906,Z906⟩,⟨(R u71 Z2021 71),Z5487,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2925 u118 118) u128 128),Z6731,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩,⟨Z4038,Z7212,Z4038,Z4038⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34509 ok34509)
