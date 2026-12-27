import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s29220 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 57349) (lf 57349)) (node (lf 10805813401) (lf 7895909108658213191704) (lf 10805813401) (lf 10805813401)) (node (lf 8707854109071898132676) (lf 9150612001129799385178) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66528037642341) (lf 7453250305681208459296) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 94569476931722) (lf 8855491081263790243864) (lf 94569476931722) (lf 94569476931722)) (node (lf 12544308434414017740820) (lf 5903633718300100444168) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 62129856913457) (lf 8560226109981379395658) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10403094675) (lf 1008900883591462956) (lf 10403094675) (lf 10403094675)) (node (lf 171531867439128) (lf 9150539918246993887276) (lf 171531867439128) (lf 171531867439128)) (node (lf 16711884953) (lf 5903633720499123699724) (lf 16711884953) (lf 16711884953)) (lf 1941725)) (node (node (lf 84122774184073) (lf 1026937272601968724) (lf 84122774184073) (lf 84122774184073)) (node (lf 8486466157489704943750) (lf 1117015860944044090) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1013431976446263456) (lf 7969759133148945661972) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3309861))) (node (node (node (lf 1335429) (lf 3375461) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 1008889885857595416) (lf 15235080355) (lf 15235080355)) (node (lf 14027448523) (lf 9150666049822886068324) (lf 14027448523) (lf 14027448523)) (node (lf 61030076604459) (lf 7674755351953225105444) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552966797) (lf 954846693215076376) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292645) (lf 1035913683047759900) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232641372183) (lf 8559982879317617229832) (lf 52232641372183) (lf 52232641372183)) (lf 974965)) (node (node (lf 83418980732527781374738436) (lf 117657073008694) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4765294659) (lf 125351036928054) (lf 4765294659) (lf 4765294659)) (node (lf 999920078253867162) (lf 8559982881516640485388) (lf 999920078253867162) (lf 999920078253867162)) (lf 3514795)) (node (node (lf 17044376608787) (lf 1008926172627337306) (lf 17044376608787) (lf 17044376608787)) (node (lf 15637979273) (lf 8855464088253328293964) (lf 15637979273) (lf 15637979273)) (node (lf 15504007331) (lf 7305631311597431685142) (lf 15504007331) (lf 15504007331)) (lf 3211569))) (node (node (node (lf 4630585349) (lf 3506539) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 8855355973274968883224) (lf 56628540203047) (lf 56628540203047)) (node (lf 12396716473473078771728) (lf 747680009770287126) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1071985919098699946) (lf 8560262118987189125158) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695889) (lf 1116976279532273688) (lf 1695889) (lf 1695889)) (node (lf 62125695672337) (lf 8855464061865049227292) (lf 62125695672337) (lf 62125695672337)) (node (lf 8191327264458147414166) (lf 7453277314084833198088) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1859795)) (node (node (lf 47830836387863) (lf 112159514787898) (lf 47830836387863) (lf 47830836387863)) (node (lf 1613893) (lf 1008923970718318646) (lf 1613893) (lf 1613893)) (node (lf 53332690034775) (lf 8560054939110678544396) (lf 53332690034775) (lf 53332690034775)) (lf 3326223)) (node (node (lf 15944730714125) (lf 1080987064931844192) (lf 15944730714125) (lf 15944730714125)) (node (lf 99740291179273090748661770) (lf 8412724220483030745172) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1062977070777794724) (lf 7969786155846221561878) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3350935))) (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (node (lf 15637717129) (lf 9150548914451132366872) (lf 15637717129) (lf 15637717129)) (node (lf 6107586627) (lf 909823890007081008) (lf 6107586627) (lf 6107586627)) (node (lf 62129856897071) (lf 7674755358550294872112) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10805715085) (lf 1035913685262712860) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 1008900880973905964) (lf 3959873587) (lf 3959873587)) (node (lf 12691900407449987498008) (lf 5534689831825006821388) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 2023655)) (node (node (lf 18143619768329) (lf 954875280517398604) (lf 18143619768329) (lf 18143619768329)) (node (lf 8412670172895966150788) (lf 1080992560946430006) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 53332690018337) (lf 8560289126291302236172) (lf 53332690018337) (lf 53332690018337)) (lf 3277083)) (node (node (lf 990879889489035404) (lf 1080990363466727526) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 44535388921925) (lf 8855446079352376918102) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407143526567) (lf 7969714100451206758426) (lf 131407143526567) (lf 131407143526567)) (lf 3391821)))) (node (node (node (node (lf 548869) (lf 3440987) (lf 548869) (lf 548869)) (node (lf 10805780625) (lf 9150287705672744402968) (lf 10805780625) (lf 10805780625)) (node (lf 8707854107422429315212) (lf 9150666044325327929434) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1621361844068098148) (lf 7674755349754201849888) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 614411) (lf 136348770959367) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 7822194192156302082076) (lf 1417261) (lf 1417261)) (node (lf 119311307415701) (lf 7231799291609604079624) (lf 119311307415701) (lf 119311307415701)) (node (lf 1657386792662138928) (lf 8781623070961850581072) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 12013723795) (lf 1035922481355735084) (lf 12013723795) (lf 12013723795)) (node (lf 32439015923739) (lf 9150548925446248644652) (lf 32439015923739) (lf 32439015923739)) (node (lf 50033349713947) (lf 7305586270103599759372) (lf 50033349713947) (lf 50033349713947)) (lf 2023647)) (node (node (lf 119307280507017) (lf 1053958870366240852) (lf 119307280507017) (lf 119307280507017)) (node (lf 13356277897) (lf 1117018059967332410) (lf 13356277897) (lf 13356277897)) (node (lf 7181475939) (lf 7674755343157132083220) (lf 7181475939) (lf 7181475939)) (lf 3260711))) (node (node (node (lf 1597575) (lf 3506533) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 918817891968040984) (lf 1351717) (lf 1351717)) (node (lf 13893198023) (lf 9150666053121420951658) (lf 13893198023) (lf 13893198023)) (node (lf 13355992207350703931434) (lf 7453367402570055188518) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 7527046286980775231620) (lf 1008889888475185176) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 792728653582860428) (lf 8855355975473992138780) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122610110881991) (lf 7305631303900850290696) (lf 122610110881991) (lf 122610110881991)) (lf 974947)) (node (node (lf 10537312403) (lf 125351036895239) (lf 10537312403) (lf 10537312403)) (node (lf 6644359235) (lf 963882476215304246) (lf 6644359235) (lf 6644359235)) (node (lf 15101305051) (lf 7674566187574735667212) (lf 15101305051) (lf 15101305051)) (lf 3260681)) (node (node (lf 32437673615379) (lf 1035947770391609434) (lf 32437673615379) (lf 32437673615379)) (node (lf 15638143113) (lf 9150639015030982262860) (lf 15638143113) (lf 15638143113)) (node (lf 1876069) (lf 8560009908611962896406) (lf 1876069) (lf 1876069)) (lf 3326257))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912193109417990) (lf 8265096191712208519192) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15101206733) (lf 909809595953266710) (lf 15101206733) (lf 15101206733)) (node (lf 15906726061) (lf 7674728333653995716650) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187857) (lf 85771235541020) (lf 1187857) (lf 1187857)) (node (lf 11216124826914795126800) (lf 8855491083462813499420) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9076798001593970114710) (lf 7969885227341442498568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 991349)) (node (node (lf 84023517438318590189256710) (lf 123154362794042) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11953868503918561476612) (lf 1117010363385823286) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 12913153249393488019486) (lf 7674728317161321299980) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3227925)) (node (node (lf 10478020865789331144716) (lf 1035953267681312868) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 120410282221763) (lf 8486529211176512684116) (lf 120410282221763) (lf 120410282221763)) (node (lf 57731273252903) (lf 7453376400973216923670) (lf 57731273252903) (lf 57731273252903)) (lf 3195205))) (node (node (node (lf 1237127) (lf 3473785) (lf 1237127) (lf 1237127)) (node (lf 127554490237064) (lf 9150566928849641881624) (lf 127554490237064) (lf 127554490237064)) (node (lf 14295916691) (lf 5903588682303826657288) (lf 14295916691) (lf 14295916691)) (node (lf 13503521126143398363182) (lf 8781560002974881234992) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 11879456905) (lf 1080949681804935196) (lf 11879456905) (lf 11879456905)) (node (lf 1466515) (lf 1080958476085575724) (lf 1466515) (lf 1466515)) (node (lf 119311441764505) (lf 6124985642184786214924) (lf 119311441764505) (lf 119311441764505)) (lf 8121032793)) (node (node (lf 48929945346057) (lf 1026932874555457612) (lf 48929945346057) (lf 48929945346057)) (node (lf 12027664488512300269574) (lf 1026937269984591930) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1585320401457315872) (lf 7453160227091591118868) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3440925)) (node (node (lf 2080595991) (lf 1117019159478976523) (lf 2080595991) (lf 2080595991)) (node (lf 1495239061920104460) (lf 8855464093750886432854) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407143297191) (lf 7453277323980437848090) (lf 131407143297191) (lf 131407143297191)) (lf 3178833)))) (node (node (node (node (lf 548875) (lf 3162463) (lf 548875) (lf 548875)) (node (lf 1335331) (lf 7895981166252251250712) (lf 1335331) (lf 1335331)) (node (lf 6376005711) (lf 9150612004428334268512) (lf 6376005711) (lf 6376005711)) (node (lf 16712016103) (lf 8781559994178788212768) (lf 16712016103) (lf 16712016103))) (node (node (lf 1663115) (lf 774702708119928856) (lf 1663115) (lf 1663115)) (node (lf 33538124898341) (lf 8633850931400998748188) (lf 33538124898341) (lf 33538124898341)) (node (lf 972894631594852500) (lf 7969669054559328321544) (lf 972894631594852500) (lf 972894631594852500)) (lf 132507192074417)) (node (node (lf 7748434236364146507923) (lf 1116987274916986924) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178115550791936065562) (lf 9150593961442522431532) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12765696388194831515674) (lf 8191029985643268849676) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3187075)) (node (node (lf 119307817394313) (lf 981902375839809622) (lf 119307817394313) (lf 119307817394313)) (node (lf 15638143175) (lf 1117024657037197370) (lf 15638143175) (lf 15638143175)) (node (lf 7181459523) (lf 5903651740395191353366) (lf 7181459523) (lf 7181459523)) (lf 3195179))) (node (node (node (lf 1335443) (lf 3178857) (lf 1335443) (lf 1335443)) (node (lf 1351843) (lf 1026904284635545624) (lf 1351843) (lf 1351843)) (node (lf 16040714439) (lf 666609718516678668) (lf 16040714439) (lf 16040714439)) (node (lf 130307900334283) (lf 8560181054193896308774) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 647185) (lf 1035911484024225799) (lf 647185) (lf 647185)) (node (lf 1062946280693858444) (lf 8855392004271011168284) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122609976631495) (lf 8560009900915381501960) (lf 122609976631495) (lf 122609976631495)) (lf 1007699)) (node (node (lf 10268876933) (lf 126452897726518) (lf 10268876933) (lf 10268876933)) (node (lf 14161584323) (lf 1117004865827602486) (lf 14161584323) (lf 14161584323)) (node (lf 15101305045) (lf 7231871351402665394188) (lf 15101305045) (lf 15101305045)) (lf 3244301)) (node (node (lf 120407060603027) (lf 1117012563415990362) (lf 120407060603027) (lf 120407060603027)) (node (lf 1044953874094915720) (lf 8412679184486756958292) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 13134604255219359170596) (lf 7453232285785140805654) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3277113))) (node (node (node (lf 10000343173) (lf 3441009) (lf 10000343173) (lf 10000343173)) (node (lf 11879637157) (lf 8855392002071987912728) (lf 11879637157) (lf 11879637157)) (node (lf 15101206673) (lf 999883787524096026) (lf 15101206673) (lf 15101206673)) (node (lf 15906676941) (lf 7969903260431649685546) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957261) (lf 954848892238331932) (lf 5435957261) (lf 5435957261)) (node (lf 16174686381) (lf 954857684640120876) (lf 16174686381) (lf 16174686381)) (node (lf 48934106603545) (lf 8191264170624869285896) (lf 48934106603545) (lf 48934106603545)) (lf 8121147495)) (node (node (lf 118207768879251) (lf 126452897726522) (lf 118207768879251) (lf 118207768879251)) (node (lf 15369543875) (lf 1080987063388209206) (lf 15369543875) (lf 15369543875)) (node (lf 15101321431) (lf 7969903243938975268876) (lf 15101321431) (lf 15101321431)) (lf 3211543)) (node (node (lf 88521223348365) (lf 1080989262411497479) (lf 88521223348365) (lf 88521223348365)) (node (lf 129206509461699) (lf 8855473099850629562452) (lf 129206509461699) (lf 129206509461699)) (node (lf 108203214782563847118798886) (lf 7674755344256643710998) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260743))) (node (node (node (lf 9739988966106397196292) (lf 3219847) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 32438747504683) (lf 8855446045267516456984) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698569923) (lf 7969624018563054534664) (lf 14698569923) (lf 14698569923)) (node (lf 16175194319) (lf 7674755370644922777670) (lf 16175194319) (lf 16175194319))) (node (node (lf 14027202705) (lf 94567328563244) (lf 14027202705) (lf 14027202705)) (node (lf 11946721428) (lf 9150503889449974857772) (lf 11946721428) (lf 11946721428)) (node (lf 14564384921) (lf 7305577262904345001996) (lf 14564384921) (lf 14564384921)) (lf 16712122584)) (node (node (lf 1677893641) (lf 1117004867103031372) (lf 1677893641) (lf 1677893641)) (node (lf 98531217821735768159698950) (lf 1026938369496236090) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025179297) (lf 7453178241490100633620) (lf 123710025179297) (lf 123710025179297)) (lf 3178785)) (node (node (lf 1318945) (lf 1080992562758418538) (lf 1318945) (lf 1318945)) (node (lf 130306155323595) (lf 8855491115348650704982) (lf 130306155323595) (lf 130306155323595)) (node (lf 8781695141208057757862) (lf 7969903251635556663322) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3342673)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 8855211858086892765208) (lf 11208532131) (lf 11208532131)) (node (lf 7449731147) (lf 8634112179761805312100) (lf 7449731147) (lf 7449731147)) (node (lf 1908965) (lf 7453250307880231714852) (lf 1908965) (lf 1908965))) (node (node (lf 42334217805837) (lf 83572212318232) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538393350157) (lf 963856087936057372) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232775721031) (lf 6272586614173472079880) (lf 52232775721031) (lf 52232775721031)) (lf 1085498367919587504)) (node (node (lf 46731190542357) (lf 112159514787894) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009373) (lf 9150620983040286703660) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066955) (lf 7231817308207136849932) (lf 122610245066955) (lf 122610245066955)) (lf 3293443)) (node (node (lf 972861642219094152) (lf 1035945568885194763) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15638077637) (lf 9150548943038434689100) (lf 15638077637) (lf 15638077637)) (node (lf 15369789635) (lf 8781343815899115896854) (lf 15369789635) (lf 15369789635)) (lf 3375405))) (node (node (node (lf 1089541) (lf 3359083) (lf 1089541) (lf 1089541)) (node (lf 1876133) (lf 7822338305145354944536) (lf 1876133) (lf 1876133)) (node (lf 62128917192781) (lf 909804098797781004) (lf 62128917192781) (lf 62128917192781)) (node (lf 1071986469458690250) (lf 8191264187117543702566) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 647215) (lf 1053925884748972056) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 8486484144393913319452) (lf 3154468903) (lf 3154468903)) (node (lf 122609976533143) (lf 7305658325498614562824) (lf 122609976533143) (lf 122609976533143)) (lf 111830139851395718072385586)) (node (node (lf 14295474325) (lf 131950455947318) (lf 14295474325) (lf 14295474325)) (node (lf 15235342531) (lf 1035944469373550646) (lf 15235342531) (lf 15235342531)) (node (lf 14832803997) (lf 6494019602851450667020) (lf 14832803997) (lf 14832803997)) (lf 3211535)) (node (node (lf 119857170497674) (lf 1035951068658057312) (lf 119857170497674) (lf 119857170497674)) (node (lf 50032947060803) (lf 9150548947436481200212) (lf 50032947060803) (lf 50032947060803)) (node (lf 128108474179749) (lf 8781397859094644441110) (lf 128108474179749) (lf 128108474179749)) (lf 3440955))) (node (node (node (lf 11074183301) (lf 3424627) (lf 11074183301) (lf 11074183301)) (node (lf 15637815463) (lf 8412679151501408124952) (lf 15637815463) (lf 15637815463)) (node (lf 5839167571) (lf 909820591069544490) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 8560262121186212380714) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 1008892087498440732) (lf 3288604689) (lf 3288604689)) (node (lf 1974449) (lf 1035922479140749356) (lf 1974449) (lf 1974449)) (node (lf 66526963769429) (lf 8560226073697495678984) (lf 66526963769429) (lf 66526963769429)) (lf 7986667575)) (node (node (lf 117657878806662) (lf 131950455947322) (lf 117657878806662) (lf 117657878806662)) (node (lf 15369674949) (lf 1117018059967332406) (lf 15369674949) (lf 15369674949)) (node (lf 14967038159) (lf 7969930265536739541004) (lf 14967038159) (lf 14967038159)) (lf 3326231)) (node (node (lf 720662262378037388) (lf 1117018060974129252) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8634058124478226456714) (lf 9150666041026793046100) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407277777063) (lf 8560226081394077073430) (lf 131407277777063) (lf 131407277777063)) (lf 3195211))) (node (node (node (lf 1188963496839159814) (lf 3441021) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 90068884478223274941366282) (lf 8855464059666025971736) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933972254741) (lf 5903624711100845686792) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040911055) (lf 8781560015069509140550) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812111379) (lf 954857688331354156) (lf 1812111379) (lf 1812111379)) (node (lf 7986405415) (lf 8412670155297269645356) (lf 7986405415) (lf 7986405415)) (node (lf 16711885013) (lf 8191020978444014092300) (lf 16711885013) (lf 16711885013)) (lf 1007707)) (node (node (lf 5972959257) (lf 981901276328181844) (lf 5972959257) (lf 5972959257)) (node (lf 14430101703) (lf 1080983764853276730) (lf 14430101703) (lf 14430101703)) (node (lf 123709622460577) (lf 7969714097152671875092) (lf 123709622460577) (lf 123709622460577)) (lf 3293473)) (node (node (lf 87046200935750735069642768) (lf 1117024658312331376) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 114912724033677) (lf 8855446081551400173658) (lf 114912724033677) (lf 114912724033677)) (node (lf 1908841) (lf 8560262112390119358490) (lf 1908841) (lf 1908841)) (lf 3473749))))) (node (node (node (node (node (lf 90117) (lf 3227993) (lf 90117) (lf 90117)) (node (lf 10805813393) (lf 8264843990133075312664) (lf 10805813393) (lf 10805813393)) (node (lf 8117504253868195217548) (lf 8855473103149164445786) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1621357445551800420) (lf 7453277327278972731424) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 106507) (lf 83571943604235) (lf 106507) (lf 106507)) (node (lf 128654404575370) (lf 9150638986443679940632) (lf 128654404575370) (lf 128654404575370)) (node (lf 12544308436063486509076) (lf 6051207670890045292552) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 62129856716849) (lf 8781587038866296668234) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013707411) (lf 1008900883859898412) (lf 12013707411) (lf 12013707411)) (node (lf 171531867439128) (lf 8265105209906579554348) (lf 171531867439128) (lf 171531867439128)) (node (lf 9150593986187843240088) (lf 6124994649384040972300) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 1933532)) (node (node (lf 119307280507029) (lf 1035944471588290644) (lf 119307280507029) (lf 119307280507029)) (node (lf 14027382981) (lf 1035953265466703930) (lf 14027382981) (lf 14027382981)) (node (lf 1013430876934635680) (lf 7453277320681902964756) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3162407))) (node (node (node (lf 1597573) (lf 3391845) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 1026904284635512856) (lf 12013887651) (lf 12013887651)) (node (lf 14027448519) (lf 8855491124144743727206) (lf 14027448519) (lf 14027448519)) (node (lf 13355992209000575549514) (lf 7969903257133114802212) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 6346382602072256233604) (lf 963853892201398296) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 1053928081825677340) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511432038939215151126) (lf 6125039683181291503624) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 958563)) (node (node (lf 10182981044251920580612) (lf 119856096297014) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 5033730115) (lf 126450682773558) (lf 5033730115) (lf 5033730115)) (node (lf 999920078253801626) (lf 6272613637970259607564) (lf 999920078253801626) (lf 999920078253801626)) (lf 3178761)) (node (node (lf 32437673631771) (lf 1026940570868416602) (lf 32437673631771) (lf 32437673631771)) (node (lf 15638143185) (lf 9150611993433217990732) (lf 15638143185) (lf 15638143185)) (node (lf 15772442819) (lf 7453205264187376533526) (lf 15772442819) (lf 15772442819)) (lf 3244337))) (node (node (node (lf 1409392645) (lf 3539307) (lf 1409392645) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 9150503878454858579992) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027448525) (lf 765694408279801878) (lf 14027448525) (lf 14027448525)) (node (lf 16175177963) (lf 7231916403891613597738) (lf 16175177963) (lf 16175177963))) (node (node (lf 1695883) (lf 1116976279800709144) (lf 1695883) (lf 1695883)) (node (lf 1369121227842879504) (lf 9150611967044938924060) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9076798002144061571222) (lf 7453367386077380771848) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1859763)) (node (node (lf 47832447000599) (lf 116557292929082) (lf 47832447000599) (lf 47832447000599)) (node (lf 46734412128323) (lf 1026938369496236086) (lf 46734412128323) (lf 46734412128323)) (node (lf 53332690001951) (lf 7453277316283856453644) (lf 53332690001951) (lf 53332690001951)) (lf 3490067)) (node (node (lf 18143888187405) (lf 1080987065200279648) (lf 18143888187405) (lf 18143888187405)) (node (lf 99740291233317385788735498) (lf 8486511196778003169364) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1892455) (lf 7453367393773962166294) (lf 1892455) (lf 1892455)) (lf 3547567))) (node (node (node (lf 319495) (lf 3408249) (lf 319495) (lf 319495)) (node (lf 15637815433) (lf 8265123213309972791320) (lf 15637815433) (lf 15637815433)) (node (lf 14430150867) (lf 972874284790382640) (lf 14430150867) (lf 14430150867)) (node (lf 13503521126143666995278) (lf 7969903263730184568880) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 11879456909) (lf 1035913683047514123) (lf 11879456909) (lf 11879456909)) (node (lf 3959840803) (lf 1026915279751823404) (lf 3959840803) (lf 3959840803)) (node (lf 123709622509781) (lf 5682263784414951669772) (lf 123709622509781) (lf 123709622509781)) (lf 2023639)) (node (node (lf 2214797335) (lf 981896878281670732) (lf 2214797335) (lf 2214797335)) (node (lf 1630279) (lf 1117024657037197366) (lf 1630279) (lf 1630279)) (node (lf 53332689952801) (lf 5903633724897170210836) (lf 53332689952801) (lf 53332689952801)) (lf 3326235)) (node (node (lf 2214846491) (lf 1080990361923141643) (lf 2214846491) (lf 2214846491)) (node (lf 44535388921869) (lf 9150593984532266614870) (lf 44535388921869) (lf 44535388921869)) (node (lf 127008828350631) (lf 7453223280784909303834) (lf 127008828350631) (lf 127008828350631)) (lf 3457357)))) (node (node (node (node (lf 286727) (lf 3473755) (lf 286727) (lf 286727)) (node (lf 15100813465) (lf 774702702684110872) (lf 15100813465) (lf 15100813465)) (node (lf 1695823) (lf 8486529217773582450784) (lf 1695823) (lf 1695823)) (node (lf 15638257893) (lf 7969903254934091546656) (lf 15638257893) (lf 15638257893))) (node (node (lf 1155211) (lf 702645113813434392) (lf 1155211) (lf 1155211)) (node (lf 26941055131685) (lf 8264916049926136627228) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510330671253) (lf 7305586267904576503816) (lf 121510330671253) (lf 121510330671253)) (node (lf 1657386792661942320) (lf 8560289163674697580624) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14161207443) (lf 1035922479140667403) (lf 14161207443) (lf 14161207443)) (node (lf 11585104750433446281258) (lf 8265123224305089069100) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 12765696389844703002698) (lf 7453160222693544607756) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 1958111)) (node (node (lf 88520954912905) (lf 1080980467862077524) (lf 88520954912905) (lf 88520954912905)) (node (lf 14564335815) (lf 1080990361923141690) (lf 14564335815) (lf 14564335815)) (node (lf 7181492323) (lf 7969903248337021779988) (lf 7181492323) (lf 7181492323)) (lf 3309863))) (node (node (node (lf 1204363) (lf 3539301) (lf 1204363) (lf 1204363)) (node (lf 1315075282931302404) (lf 954846689523875864) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 14966972619) (lf 675614719150833672) (lf 14966972619) (lf 14966972619)) (node (lf 131407546245347) (lf 7674728331454972461094) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 139275) (lf 1008889888743620632) (lf 139275) (lf 139275)) (node (lf 1062946280693907620) (lf 9150503880653881835548) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122610110881943) (lf 7453205256490795139080) (lf 122610110881943) (lf 122610110881943)) (lf 974931)) (node (node (lf 14295408787) (lf 125353386082358) (lf 14295408787) (lf 14295408787)) (node (lf 97322144410151951708749891) (lf 1026932871938015286) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 14832853205) (lf 7969714092754625363980) (lf 14832853205) (lf 14832853205)) (lf 3293449)) (node (node (lf 85231410240267290920763402) (lf 1053962168901124186) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1044953874766020804) (lf 9150666036628746534988) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 57731139264581) (lf 7453223278585886048278) (lf 57731139264581) (lf 57731139264581)) (lf 3408183))) (node (node (node (lf 4630683653) (lf 3309935) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 8412670144302153367576) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027432081) (lf 765696606900404250) (lf 14027432081) (lf 14027432081)) (node (lf 16175177957) (lf 8560172049193664806954) (lf 16175177957) (lf 16175177957))) (node (node (lf 1140957193) (lf 85771235573788) (lf 1140957193) (lf 1140957193)) (node (lf 1369155862660497424) (lf 9150638988642703196188) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1777753) (lf 8781541966586139164680) (lf 1777753) (lf 1777753)) (lf 958565)) (node (node (lf 84023517546404981246148614) (lf 123154631229498) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11953940561512599404548) (lf 1026940568519524406) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 12913148743045081579550) (lf 8560172032700990390284) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3293461)) (node (node (lf 10478020867438799912972) (lf 1035953265466703883) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 129206375243971) (lf 8634103163766457532500) (lf 129206375243971) (lf 129206375243971)) (node (lf 56631493189671) (lf 7969885235038023893014) (lf 56631493189671) (lf 56631493189671)) (lf 3162439))) (node (node (node (lf 1368199) (lf 3506553) (lf 1368199) (lf 1368199)) (node (lf 127555161342088) (lf 8412724187497681911832) (lf 127555161342088) (lf 127555161342088)) (node (lf 14698602707) (lf 7231754255613330292744) (lf 14698602707) (lf 14698602707)) (node (lf 13503516619794991923246) (lf 7969930285327948841008) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14026940553) (lf 1116978478555529244) (lf 14026940553) (lf 14026940553)) (node (lf 12013838485) (lf 1116987273641410604) (lf 12013838485) (lf 12013838485)) (node (lf 15101272279) (lf 6272559594774731063308) (lf 15101272279) (lf 15101272279)) (lf 13872496543863466164312)) (node (node (lf 5972893719) (lf 1035940071326973963) (lf 5972893719) (lf 5972893719)) (node (lf 12027736546106338197510) (lf 1053958868151468090) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1585320401457250336) (lf 7969669061156398088212) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3490077)) (node (node (lf 6375596059) (lf 1117019160754192486) (lf 6375596059) (lf 6375596059)) (node (lf 1495237412451287052) (lf 9150611998930776129622) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 135805189808295) (lf 7453367395972985421850) (lf 135805189808295) (lf 135805189808295)) (lf 3211601)))) (node (node (node (node (lf 286739) (lf 3277151) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 8043555118842196099096) (lf 2617548835) (lf 2617548835)) (node (lf 7449747535) (lf 8855473106447699329120) (lf 7449747535) (lf 7449747535)) (node (lf 16712016103) (lf 8560262115688654241824) (lf 16712016103) (lf 16712016103))) (node (node (lf 1155085) (lf 83571943850008) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 8855211860285916020764) (lf 24741897609229) (lf 24741897609229)) (node (lf 990909030104334484) (lf 8559964864919107715080) (lf 990909030104334484) (lf 990909030104334484)) (lf 132507191877809)) (node (node (lf 1220629) (lf 9060171830) (lf 1220629) (lf 1220629)) (node (lf 11585104749883086422042) (lf 8486529189186280128556) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825607806998102042) (lf 8781325796003048243212) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3195139)) (node (node (lf 720660063086346376) (lf 1008923973335646294) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14564253833) (lf 9150539935839179931724) (lf 14564253833) (lf 14564253833)) (node (lf 7181459491) (lf 6272586621870053474326) (lf 7181459491) (lf 7181459491)) (lf 3244331))) (node (node (node (lf 1597587) (lf 3228009) (lf 1597587) (lf 1597587)) (node (lf 1417381) (lf 1053925882802421784) (lf 1417381) (lf 1417381)) (node (lf 16040845519) (lf 666609718919331852) (lf 16040845519) (lf 16040845519)) (node (lf 131407411962059) (lf 8781541983078813581350) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 647179) (lf 1035911486239457304) (lf 647179) (lf 647179)) (node (lf 3288719403) (lf 9150539909450900865052) (lf 3288719403) (lf 3288719403)) (node (lf 122609976631447) (lf 8781370829800298774536) (lf 122609976631447) (lf 122609976631447)) (lf 811091)) (node (node (lf 117108257235077) (lf 126450682740747) (lf 117108257235077) (lf 117108257235077)) (node (lf 15235326147) (lf 963886874261880886) (lf 15235326147) (lf 15235326147)) (node (lf 15101305037) (lf 7305658327697637818380) (lf 15101305037) (lf 15101305037)) (lf 3260685)) (node (node (lf 85772310036618) (lf 1117012563684425818) (lf 85772310036618) (lf 85772310036618)) (node (lf 1044953874766020744) (lf 8486466160781729382484) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 107598678058756990325784612) (lf 7674593214670058078230) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3309881))) (node (node (node (lf 10000375941) (lf 3457393) (lf 10000375941) (lf 10000375941)) (node (lf 11208532105) (lf 9150539907251877609496) (lf 11208532105) (lf 11208532105)) (node (lf 16174948497) (lf 909815093511405600) (lf 16174948497) (lf 16174948497)) (node (lf 15906676909) (lf 8191264189316566958122) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731785) (lf 963856091224653852) (lf 2214731785) (lf 2214731785)) (node (lf 11879686289) (lf 963864884029079596) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769431) (lf 8560199052099731406856) (lf 66526963769431) (lf 66526963769431)) (lf 8121147479)) (node (node (lf 83573018345606) (lf 126450682773515) (lf 83573018345606) (lf 83573018345606)) (node (lf 117111747289283) (lf 1035953265466703926) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321423) (lf 8191264172823892541452) (lf 15101321423) (lf 15101321423)) (lf 3227927)) (node (node (lf 121506840682645) (lf 1080989263955099748) (lf 121506840682645) (lf 121506840682645)) (node (lf 129207314768067) (lf 9150621005030519259220) (lf 129207314768067) (lf 129207314768067)) (node (lf 108203214755541699262988326) (lf 7969903249436533407766) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3293511))) (node (node (node (lf 9739988966106397196292) (lf 3375485) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827026571307) (lf 9150593950447406153752) (lf 58827026571307) (lf 58827026571307)) (node (lf 14698569875) (lf 8559919828922833928200) (lf 14698569875) (lf 14698569875)) (node (lf 16040943847) (lf 7969903275824812474438) (lf 16040943847) (lf 16040943847))) (node (node (lf 7674638256168252833928) (lf 94567328596012) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1343636) (lf 7896161321232462676012) (lf 1343636) (lf 1343636)) (node (lf 136903762043033) (lf 7453151215494289850380) (lf 136903762043033) (lf 136903762043033)) (lf 136905708339416)) (node (node (lf 5972893717) (lf 963886877550231636) (lf 5972893717) (lf 5972893717)) (node (lf 13893165251) (lf 1080981565829988410) (lf 13893165251) (lf 13893165251)) (node (lf 123710025113761) (lf 7969687075554907602964) (lf 123710025113761) (lf 123710025113761)) (lf 3211553)) (node (node (lf 53328528777241) (lf 1117021359509012586) (lf 53328528777241) (lf 53328528777241)) (node (lf 121509793849541) (lf 9150639020528540401750) (lf 121509793849541) (lf 121509793849541)) (node (lf 9076843046387410583718) (lf 8191264180520473935898) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375445)))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 1106053) (lf 1106053)) (node (lf 11476967587) (lf 9150359763266782461976) (lf 11476967587) (lf 11476967587)) (node (lf 6375989319) (lf 8855473108646722584676) (lf 6375989319) (lf 6375989319)) (node (lf 1974505) (lf 7453277329477995986980) (lf 1974505) (lf 1974505))) (node (node (lf 80999653353768227677749252) (lf 918817895927611416) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068316686594672508964) (lf 1026906483658768412) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 52232775720983) (lf 6493947543058389352456) (lf 52232775720983) (lf 52232775720983)) (lf 1085498367919390896)) (node (node (lf 46730922074117) (lf 116557292929078) (lf 46730922074117) (lf 46730922074117)) (node (lf 1450145) (lf 9150638997438796218412) (lf 1450145) (lf 1450145)) (node (lf 122610245066907) (lf 7453178237092054122508) (lf 122610245066907) (lf 122610245066907)) (lf 3318163)) (node (node (lf 972865490711134344) (lf 1080981567373705302) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 14027366537) (lf 9150566957436944203852) (lf 14027366537) (lf 14027366537)) (node (lf 15369789603) (lf 6051252714582900473878) (lf 15369789603) (lf 15369789603)) (lf 3457325))) (node (node (node (lf 872488965) (lf 3391851) (lf 872488965) (lf 872488965)) (node (lf 15369281669) (lf 8265060162915189489688) (lf 15369281669) (lf 15369281669)) (node (lf 62127843418129) (lf 936825696562053132) (lf 62127843418129) (lf 62127843418129)) (node (lf 1071986469458690218) (lf 8560199068592405823526) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 81605370723245044590002182) (lf 1053925885017407512) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 8855446047466539712540) (lf 7449468971) (lf 7449468971)) (node (lf 135804653068439) (lf 7453232278088559411208) (lf 135804653068439) (lf 135804653068439)) (lf 2023651)) (node (node (lf 14295408773) (lf 131950724382774) (lf 14295408773) (lf 14295408773)) (node (lf 14161633475) (lf 1053958868151468086) (lf 14161633475) (lf 14161633475)) (node (lf 14832738461) (lf 7231889365801174908940) (lf 14832738461) (lf 14832738461)) (lf 3244303)) (node (node (lf 1286173) (lf 1035951066443415563) (lf 1286173) (lf 1286173)) (node (lf 58829979623499) (lf 8412697198885266473044) (lf 58829979623499) (lf 58829979623499)) (node (lf 1062977070778040484) (lf 7453250300183650320406) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3473723))) (node (node (node (lf 13221666949) (lf 3473779) (lf 13221666949) (lf 13221666949)) (node (lf 15637733513) (lf 8486466127796380549144) (lf 15637733513) (lf 15637733513)) (node (lf 6107603027) (lf 909820591472197674) (lf 6107603027) (lf 6107603027)) (node (lf 62129856929895) (lf 7453367408067613327408) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5436088337) (lf 1008892087766876188) (lf 5436088337) (lf 5436088337)) (node (lf 16174686353) (lf 1080958476085542956) (lf 16174686353) (lf 16174686353)) (node (lf 53332287332377) (lf 8191327221019652587528) (lf 53332287332377) (lf 53332287332377)) (lf 2040055)) (node (node (lf 1253401) (lf 131950724382778) (lf 1253401) (lf 1253401)) (node (lf 14295801989) (lf 1053968763756265526) (lf 14295801989) (lf 14295801989)) (node (lf 1008928926708973774) (lf 8191291194421656813580) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3522841)) (node (node (lf 990879889489084564) (lf 1117018061242564708) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8634058123378647646346) (lf 8855419057754612645974) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 135805324288199) (lf 8560262110191096102934) (lf 135805324288199) (lf 135805324288199)) (lf 3244363))) (node (node (node (lf 1122437) (lf 3473789) (lf 1122437) (lf 1122437)) (node (lf 90068884532267570048622602) (lf 9150611964845915668504) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12544308436063486623812) (lf 7453151213295266594824) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1080995317913796814) (lf 8560226107782356140102) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1812127763) (lf 963864887317676076) (lf 1812127763) (lf 1812127763)) (node (lf 11437512780695877238806) (lf 8486457131592242069548) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564368537) (lf 8559955859918876213260) (lf 14564368537) (lf 14564368537)) (lf 1007675)) (node (node (lf 5972893705) (lf 1008922873824018516) (lf 5972893705) (lf 5972893705)) (node (lf 15503843527) (lf 1117012562409111610) (lf 15503843527) (lf 15503843527)) (node (lf 1013431976714764496) (lf 7453223277486374420500) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3326241)) (node (node (lf 10625756950164884652056) (lf 6346382606463792283672) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 121510062301325) (lf 9150593986731289870426) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129454243941) (lf 8560289133987883630618) (lf 62129454243941) (lf 62129454243941)) (lf 3490133))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 155653) (lf 155653)) (node (lf 123705863938193) (lf 8412417942723020161048) (lf 123705863938193) (lf 123705863938193)) (node (lf 8707800064226900869260) (lf 9150621008329054142554) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1621361843598311524) (lf 7453367399271520305184) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 221195) (lf 9328574471) (lf 221195) (lf 221195)) (node (lf 1053936882281627786) (lf 9150666008041444212760) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 119311307530389) (lf 6124994647185017716744) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129454063665) (lf 8560262138778398425162) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161191059) (lf 1026915282100977708) (lf 14161191059) (lf 14161191059)) (node (lf 20938948632) (lf 8412679162496524402732) (lf 20938948632) (lf 20938948632)) (node (lf 1794139) (lf 6272568601973985820684) (lf 1794139) (lf 1794139)) (lf 16577847519)) (node (node (lf 88520954929289) (lf 1035944469373550603) (lf 88520954929289) (lf 88520954929289)) (node (lf 14564253893) (lf 1053967664244621370) (lf 14564253893) (lf 14564253893)) (node (lf 1859683) (lf 7969786154746709934100) (lf 1859683) (lf 1859683)) (lf 3211559))) (node (node (node (lf 1204359) (lf 3424613) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 1080947480969265176) (lf 15235113123) (lf 15235113123)) (node (lf 14966989007) (lf 9150639029324633423974) (lf 14966989007) (lf 14966989007)) (node (lf 13355992209000575549482) (lf 7453250308979743342630) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 7526974222789667537028) (lf 981868290710913048) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304007577741) (lf 1080949679992553500) (lf 130304007577741) (lf 130304007577741)) (node (lf 103367511405016791359471638) (lf 6272613635771236352008) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 958547)) (node (node (lf 10268876947) (lf 123154362794038) (lf 10268876947) (lf 10268876947)) (node (lf 6644342851) (lf 128649974464566) (lf 6644342851) (lf 6644342851)) (node (lf 990912328639266970) (lf 7305631306099873546252) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211529)) (node (node (lf 32437539397651) (lf 1026940571136852058) (lf 32437539397651) (lf 32437539397651)) (node (lf 14564335753) (lf 8855473095452583051340) (lf 14564335753) (lf 14564335753)) (node (lf 15772442787) (lf 7674566193072293806102) (lf 15772442787) (lf 15772442787)) (lf 3260721))) (node (node (node (lf 2483134469) (lf 3162479) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 7896161310237346398232) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15101206735) (lf 792716006044074006) (lf 15101206735) (lf 15101206735)) (node (lf 15906726117) (lf 7453277332776530870314) (lf 15906726117) (lf 15906726117))) (node (node (lf 1695879) (lf 774704907143184412) (lf 1695879) (lf 1695879)) (node (lf 1369155862660497452) (lf 8855473069064303984668) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 9076770979996205891734) (lf 7674728314962298044424) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1728691)) (node (node (lf 47832447049751) (lf 116557561364538) (lf 47832447049751) (lf 47832447049751)) (node (lf 55531042021443) (lf 1035945568885194806) (lf 55531042021443) (lf 55531042021443)) (node (lf 12913153249393756520526) (lf 7674638245168773726220) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3178773)) (node (node (lf 10478020867438799962132) (lf 1117015861950873696) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 113813212455107) (lf 8855446078252865290324) (lf 113813212455107) (lf 113813212455107)) (node (lf 61029942616135) (lf 7674728322658879438870) (lf 61029942616135) (lf 61029942616135)) (lf 3457347))) (node (node (node (lf 581639) (lf 3424633) (lf 581639) (lf 581639)) (node (lf 96768164659336) (lf 8634058094784834912280) (lf 96768164659336) (lf 96768164659336)) (node (lf 14698586323) (lf 5460866824533992112136) (lf 14698586323) (lf 14698586323)) (node (lf 110620845065368920025317422) (lf 8191264192615101841456) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14026940557) (lf 1053928084040663068) (lf 14026940557) (lf 14026940557)) (node (lf 3959840787) (lf 1035922479140782124) (lf 3959840787) (lf 3959840787)) (node (lf 14564384981) (lf 5903624713299868942348) (lf 14564384981) (lf 14564384981)) (lf 16577781975)) (node (node (lf 48930482233367) (lf 1008918476045942860) (lf 48930482233367) (lf 48930482233367)) (node (lf 56630151012419) (lf 1117004865827602490) (lf 56630151012419) (lf 56630151012419)) (node (lf 53332287299617) (lf 6124994653782087483412) (lf 53332287299617) (lf 53332287299617)) (lf 3375389)) (node (node (lf 2214846487) (lf 1080990363735162982) (lf 2214846487) (lf 2214846487)) (node (lf 42336231399437) (lf 8486529212276024311894) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805726941383) (lf 7453232287984164061210) (lf 135805726941383) (lf 135805726941383)) (lf 3490125)))) (node (node (node (node (lf 155659) (lf 3490139) (lf 155659) (lf 155659)) (node (lf 15100813457) (lf 7527046284777389129752) (lf 15100813457) (lf 15100813457)) (node (lf 5436465227) (lf 8634103170363527299168) (lf 5436465227) (lf 5436465227)) (node (lf 15638257893) (lf 8191264183819008819232) (lf 15638257893) (lf 15638257893))) (node (node (lf 1269899) (lf 702645114081869848) (lf 1269899) (lf 1269899)) (node (lf 33538393350187) (lf 8412490002516081475612) (lf 33538393350187) (lf 33538393350187)) (node (lf 990910679573217476) (lf 7453160220494521352200) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1657386792259289136) (lf 8781695132953935151192) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 12013756563) (lf 1080958477629521964) (lf 12013756563) (lf 12013756563)) (node (lf 11585104750433446281242) (lf 9150566939844758159404) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 12765696389844703002650) (lf 7674521151578461880332) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 16510730462)) (node (node (lf 119307817394325) (lf 1117009264881107028) (lf 119307817394325) (lf 119307817394325)) (node (lf 15638077639) (lf 1117019159478976570) (lf 15638077639) (lf 15638077639)) (node (lf 6913024067) (lf 8560199058696801173524) (lf 6913024067) (lf 6913024067)) (lf 3326247))) (node (node (node (lf 1335435) (lf 3359079) (lf 1335435) (lf 1335435)) (node (lf 10773348923200854310916) (lf 963853888912834584) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16040714443) (lf 693629117257695240) (lf 16040714443) (lf 16040714443)) (node (lf 131407546245323) (lf 7453376409769309945894) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 253969) (lf 1026904286984699928) (lf 253969) (lf 253969)) (node (lf 1062946280693907596) (lf 7896161312436369653788) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 135804250415303) (lf 7674566185375712411656) (lf 135804250415303) (lf 135804250415303)) (lf 974899)) (node (node (lf 10537345173) (lf 125351036895243) (lf 10537345173) (lf 10537345173)) (node (lf 13356277955) (lf 1035940071326974006) (lf 13356277955) (lf 13356277955)) (node (lf 14832853197) (lf 7453223273088327909388) (lf 14832853197) (lf 14832853197)) (lf 3326217)) (node (node (lf 85232590831888008332066826) (lf 1080983766396960858) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 972891882010476680) (lf 8043744303011894837332) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 57731139018789) (lf 7231871356900223533078) (lf 57731139018789) (lf 57731139018789)) (lf 3424567))) (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (node (lf 15503515811) (lf 8486457120597125791768) (lf 15503515811) (lf 15503515811)) (node (lf 132506252353741) (lf 909811794976522266) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175177933) (lf 7453376411968333201450) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214731789) (lf 918820095219302428) (lf 2214731789) (lf 2214731789)) (node (lf 1369155862660481040) (lf 9150666010240467468316) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 53332287348821) (lf 7674755336560062316552) (lf 53332287348821) (lf 53332287348821)) (lf 958549)) (node (node (lf 84023517546408279848181766) (lf 125353386082362) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 13758931139) (lf 1080983764853276726) (lf 13758931139) (lf 13758931139)) (node (lf 123710025195735) (lf 7453376395475658784780) (lf 123710025195735) (lf 123710025195735)) (lf 3326229)) (node (node (lf 88521223397517) (lf 1035953267949748324) (lf 88521223397517) (lf 88521223397517)) (node (lf 129207314784459) (lf 8855464092651374805076) (lf 129207314784459) (lf 129207314784459)) (node (lf 61029808136231) (lf 8191246163922941165590) (lf 61029808136231) (lf 61029808136231)) (lf 3211591))) (node (node (node (lf 1630343) (lf 3539321) (lf 1630343) (lf 1630343)) (node (lf 127555161325704) (lf 8486511163792654336024) (lf 127555161325704) (lf 127555161325704)) (node (lf 14430134467) (lf 7453115184498247565320) (lf 14430134467) (lf 14430134467)) (node (lf 16175194347) (lf 8560262124484747264048) (lf 16175194347) (lf 16175194347))) (node (node (lf 11879587985) (lf 1116978478823964700) (lf 11879587985) (lf 11879587985)) (node (lf 1458340) (lf 7822338316140471222316) (lf 1458340) (lf 1458340)) (node (lf 123709622509721) (lf 6493920523659648335884) (lf 123709622509721) (lf 123709622509721)) (lf 136905708339416)) (node (node (lf 18143619751945) (lf 1080976070084001868) (lf 18143619751945) (lf 18143619751945)) (node (lf 12027736550504384708614) (lf 1080980466318344250) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1585320401054597152) (lf 5903651739295679725588) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3522845)) (node (node (lf 6375596055) (lf 1080992562489983082) (lf 6375596055) (lf 6375596055)) (node (lf 1495239061920055308) (lf 8855473100950141190230) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 9076870068535266394310) (lf 7453376403172240179226) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244369)))) (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 8264916047727113371672) (lf 2885984291) (lf 2885984291)) (node (lf 5302214727) (lf 9150621011627589025888) (lf 5302214727) (lf 5302214727)) (node (lf 1908967) (lf 8560289137286418513952) (lf 1908967) (lf 1908967))) (node (node (lf 24740957921293) (lf 83572212285464) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538393350181) (lf 9150359765465805717532) (lf 33538393350181) (lf 33538393350181)) (node (lf 990910679573102740) (lf 8781325793804024987656) (lf 990910679573102740) (lf 990910679573102740)) (lf 132507057856721)) (node (node (lf 46730922074131) (lf 9328607286) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094124077) (lf 9150611975841031946284) (lf 4094124077) (lf 4094124077)) (node (lf 122610379350219) (lf 6125012663782550487052) (lf 122610379350219) (lf 122610379350219)) (lf 3252619)) (node (node (lf 7969714099905612644488) (lf 1026938371845161046) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15637995657) (lf 8265105227498765598796) (lf 15637995657) (lf 15637995657)) (node (lf 15504023779) (lf 7305604289999667413014) (lf 15504023779) (lf 15504023779)) (lf 3260715))) (node (node (node (lf 1597603) (lf 3309929) (lf 1597603) (lf 1597603)) (node (lf 15369347237) (lf 1080947480969297944) (lf 15369347237) (lf 15369347237)) (node (lf 1712209) (lf 675616918174089228) (lf 1712209) (lf 1712209)) (node (lf 131407411765419) (lf 7674755353052736733222) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 385055) (lf 1035911484024225803) (lf 385055) (lf 385055)) (node (lf 3288719399) (lf 8265105201110486532124) (lf 3288719399) (lf 3288719399)) (node (lf 118211661586583) (lf 7305649318299359805448) (lf 118211661586583) (lf 118211661586583)) (lf 811059)) (node (node (lf 14295441557) (lf 126453166161974) (lf 14295441557) (lf 14295441557)) (node (lf 13624729795) (lf 1008922871206674486) (lf 13624729795) (lf 13624729795)) (node (lf 15101304989) (lf 7453232280287582666764) (lf 15101304989) (lf 15101304989)) (lf 3293453)) (node (node (lf 981870491076804746) (lf 1026943869403299936) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1044953874766004360) (lf 8634040113371674230868) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 13134604253569890156580) (lf 7969741119849947774998) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3359035))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 15637733541) (lf 8043744270026546003992) (lf 15637733541) (lf 15637733541)) (node (lf 8855446076609906966672) (lf 909817292534661156) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 15906480301) (lf 8560199070791429079082) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473609) (lf 963856091493089308) (lf 3288473609) (lf 3288473609)) (node (lf 16174686381) (lf 1008900880973873196) (lf 16174686381) (lf 16174686381)) (node (lf 53332287348761) (lf 8781559980984648679432) (lf 53332287348761) (lf 53332287348761)) (lf 8121147447)) (node (node (lf 963853893275631750) (lf 126453166161978) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 14295867589) (lf 1053967664244621366) (lf 14295867589) (lf 14295867589)) (node (lf 14967070935) (lf 8560199054298754662412) (lf 14967070935) (lf 14967070935)) (lf 3277079)) (node (node (lf 121506840682637) (lf 1080989262411497483) (lf 121506840682637) (lf 121506840682637)) (node (lf 8043708269824413548682) (lf 8855491114249139077204) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108608643271) (lf 8560199059796312801302) (lf 128108608643271) (lf 128108608643271)) (lf 3342663))) (node (node (node (lf 1188959098322862084) (lf 3391869) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 32438613270563) (lf 8486529178191163850776) (lf 32438613270563) (lf 32438613270563)) (node (lf 1744981) (lf 5534689829625983565832) (lf 1744981) (lf 1744981)) (node (lf 131407411994831) (lf 8191264204709729747014) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1204243) (lf 918828891312324652) (lf 1204243) (lf 1204243)) (node (lf 3691405351) (lf 8043735273822407524396) (lf 3691405351) (lf 3691405351)) (node (lf 15101272277) (lf 7674512144379207122956) (lf 15101272277) (lf 15101272277)) (lf 16712007896)) (node (node (lf 2214797321) (lf 963886877818667092) (lf 2214797321) (lf 2214797321)) (node (lf 14430036163) (lf 1026940568519524410) (lf 14430036163) (lf 14430036163)) (node (lf 123709890961569) (lf 6272613642368306118676) (lf 123709890961569) (lf 123709890961569)) (lf 3244321)) (node (node (lf 53328528777233) (lf 1117021359777448042) (lf 53328528777233) (lf 53328528777233)) (node (lf 121510062301381) (lf 9150666042126304673878) (lf 121510062301381) (lf 121510062301381)) (node (lf 9076870068535266164902) (lf 8560199061995336056858) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391829)))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 1138821) (lf 1138821)) (node (lf 11476983971) (lf 954846689523843096) (lf 11476983971) (lf 11476983971)) (node (lf 7449731143) (lf 8855491123045232099428) (lf 7449731143) (lf 7449731143)) (node (lf 2040041) (lf 7453367401470543560740) (lf 2040041) (lf 2040041))) (node (node (lf 81000833945388945089052676) (lf 918817896196046872) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068316684945203691532) (lf 1080949679992520732) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 48934106488855) (lf 7453178234893030866952) (lf 48934106488855) (lf 48934106488855)) (lf 1085498367650955440)) (node (node (lf 46731190509573) (lf 116557561364534) (lf 46731190509573) (lf 46731190509573)) (node (lf 1441952) (lf 9150666019036560490540) (lf 1441952) (lf 1441952)) (node (lf 122610245001371) (lf 7674539165976971395084) (lf 122610245001371) (lf 122610245001371)) (lf 3326211)) (node (node (lf 972865490711117960) (lf 1117010364392734806) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 15638143173) (lf 8634085144969901506636) (lf 15638143173) (lf 15638143173)) (node (lf 15772475619) (lf 6125039690877872898070) (lf 15772475619) (lf 15772475619)) (lf 3522861))) (node (node (node (lf 1409359877) (lf 3441003) (lf 1409359877) (lf 1409359877)) (node (lf 15369347237) (lf 8412634115505134338072) (lf 15369347237) (lf 15369347237)) (node (lf 12396644407632502292496) (lf 972854493581082636) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1071986469458493610) (lf 8781559997477323096102) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1187979) (lf 1080947480969019399) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 9150593952646429409308) (lf 7449468967) (lf 7449468967)) (node (lf 135804116066455) (lf 8781397851398063046664) (lf 135804116066455) (lf 135804116066455)) (lf 2023635)) (node (node (lf 7822122132367603810436) (lf 136348502523958) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15235375299) (lf 1080980466318344246) (lf 15235375299) (lf 15235375299)) (node (lf 8265136760400524181660) (lf 7453250294686092181516) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3260687)) (node (node (lf 18143888236565) (lf 1053965467167572064) (lf 18143888236565) (lf 18143888236565)) (node (lf 58829979607107) (lf 8855419056655101018196) (lf 58829979607107) (lf 58829979607107)) (node (lf 1044961022799544484) (lf 7969759134248457289750) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3506491))) (node (node (node (lf 13221798021) (lf 3506547) (lf 13221798021) (lf 13221798021)) (node (lf 11879620745) (lf 8634040080386325397528) (lf 11879620745) (lf 11879620745)) (node (lf 5704933443) (lf 972870986255499306) (lf 5704933443) (lf 5704933443)) (node (lf 62129856929839) (lf 7674728336952530599984) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5436219409) (lf 1026906486007955484) (lf 5436219409) (lf 5436219409)) (node (lf 16174686353) (lf 1116987273641377836) (lf 16174686353) (lf 16174686353)) (node (lf 66526426865689) (lf 8560262102494514708488) (lf 66526426865689) (lf 66526426865689)) (lf 16712130791)) (node (node (lf 18143619768341) (lf 136348502523962) (lf 18143619768341) (lf 18143619768341)) (node (lf 15369543813) (lf 1080990361923141686) (lf 15369543813) (lf 15369543813)) (node (lf 1843297) (lf 8560226075896518934540) (lf 1843297) (lf 1843297)) (lf 3162395)) (node (node (lf 990879889489084556) (lf 1053968763756265483) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8634058124478159274122) (lf 9150566962934502342742) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 128108608413863) (lf 6272613645666841002010) (lf 128108608413863) (lf 128108608413863)) (lf 3342667))) (node (node (node (lf 1187977) (lf 3506557) (lf 1187977) (lf 1187977)) (node (lf 90068884532266470469812234) (lf 8855473066865280729112) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12544308436063486623764) (lf 7969660047360073564168) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1974385) (lf 7969930299621600002122) (lf 1974385) (lf 1974385))) (node (node (lf 82814444134824463330082835) (lf 963864887586111532) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8120623129) (lf 8634031084182186917932) (lf 8120623129) (lf 8120623129)) (node (lf 16711950553) (lf 8781316788803793485836) (lf 16711950553) (lf 16711950553)) (lf 1007677)) (node (node (lf 84628054144109948558278664) (lf 1008922874092453972) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 15503909063) (lf 1026943867054456890) (lf 15503909063) (lf 15503909063)) (node (lf 1013431976714764448) (lf 7453232284685629177876) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3195173)) (node (node (lf 10625756950164884619280) (lf 702645108646051864) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 130306155323533) (lf 8634103167064992415834) (lf 130306155323533) (lf 130306155323533)) (node (lf 66527500755045) (lf 7453223284083444187168) (lf 66527500755045) (lf 66527500755045)) (lf 3539285))))) (node (node (node (node (node (lf 286725) (lf 3391835) (lf 286725) (lf 286725)) (node (lf 15100813469) (lf 8855139800492854706200) (lf 15100813469) (lf 15100813469)) (node (lf 8707854109071898132620) (lf 8855491117547673960538) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1621361844068098150) (lf 7453376406470775062560) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 352267) (lf 126452897726475) (lf 352267) (lf 352267)) (node (lf 128654337392778) (lf 774704901438930972) (lf 128654337392778) (lf 128654337392778)) (node (lf 121510599237781) (lf 6493929528659879837704) (lf 121510599237781) (lf 121510599237781)) (node (lf 1657386792662138960) (lf 8560262142076933308496) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10403111059) (lf 1026915282369413164) (lf 10403111059) (lf 10403111059)) (node (lf 33539064422427) (lf 8855401020266358947884) (lf 33539064422427) (lf 33539064422427)) (node (lf 52232909840411) (lf 7231799293808627335180) (lf 52232909840411) (lf 52232909840411)) (lf 2023663)) (node (node (lf 119307817394327) (lf 1053958870097805396) (lf 119307817394327) (lf 119307817394327)) (node (lf 15637995717) (lf 1080989262411497530) (lf 15637995717) (lf 15637995717)) (node (lf 6913040483) (lf 7453376399873705295892) (lf 6913040483) (lf 6913040483)) (lf 3227943))) (node (node (node (lf 1335431) (lf 3457381) (lf 1335431) (lf 1335431)) (node (lf 8338730055520019054755) (lf 1116976278525100056) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16040730831) (lf 9150666050922397696102) (lf 16040730831) (lf 16040730831)) (node (lf 13355992209000575352874) (lf 7453277330577507614758) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 7527046280383705464964) (lf 981868290979348504) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 1116978477548388380) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311441748167) (lf 7231844327605877866504) (lf 119311441748167) (lf 119311441748167)) (lf 1007735)) (node (node (lf 117108257235091) (lf 123154631229494) (lf 117108257235091) (lf 117108257235091)) (node (lf 5033746499) (lf 131948912001078) (lf 5033746499) (lf 5033746499)) (node (lf 999919527894007962) (lf 7453205258689818394636) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227913)) (node (node (lf 50031738724379) (lf 1035947767908483083) (lf 50031738724379) (lf 50031738724379)) (node (lf 15638077577) (lf 9150621000632472748108) (lf 15638077577) (lf 15638077577)) (node (lf 8634112179769926238370) (lf 7969714098252183502870) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3309873))) (node (node (node (lf 4630618117) (lf 3244399) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 8043735262827291246616) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16174948559) (lf 891795197846405142) (lf 16174948559) (lf 16174948559)) (node (lf 15906726093) (lf 7453367404769078444074) (lf 15906726093) (lf 15906726093))) (node (node (lf 113259362467974) (lf 85770967105564) (lf 113259362467974) (lf 113259362467974)) (node (lf 11216124826914795126800) (lf 9150620974244193681436) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9076798002144061472918) (lf 7453376393276635529224) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 135255098540210)) (node (node (lf 84022336846697872777953286) (lf 119856096297018) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 55531042086981) (lf 1080981565829988406) (lf 55531042086981) (lf 55531042086981)) (node (lf 105784551419033653416149022) (lf 7453367388276404027404) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195157)) (node (node (lf 10478020867438799962124) (lf 1117015862219309152) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 120410416455883) (lf 9150593983432754987092) (lf 120410416455883) (lf 120410416455883)) (node (lf 61029942616103) (lf 7969876227838769135638) (lf 61029942616103) (lf 61029942616103)) (lf 3178821))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (node (lf 127555161342116) (lf 8855419023669752184856) (lf 127555161342116) (lf 127555161342116)) (node (lf 14295916739) (lf 5682227753418909384712) (lf 14295916739) (lf 14295916739)) (node (lf 13503521126143666798638) (lf 8560199074089963962416) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10805715081) (lf 1080949681536499740) (lf 10805715081) (lf 10805715081)) (node (lf 1466531) (lf 1053936877918699564) (lf 1466531) (lf 1466531)) (node (lf 136903762043093) (lf 6051198665889813790732) (lf 136903762043093) (lf 136903762043093)) (lf 2039929)) (node (node (lf 1677910025) (lf 1026932874287022156) (lf 1677910025) (lf 1677910025)) (node (lf 56630687948871) (lf 963886874261880890) (lf 56630687948871) (lf 56630687948871)) (node (lf 1585320401457315920) (lf 7305586274501646270484) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391773)) (node (node (lf 6375612447) (lf 1117019160485757030) (lf 6375612447) (lf 6375612447)) (node (lf 44535388872717) (lf 8634103164865969160278) (lf 44535388872717) (lf 44535388872717)) (node (lf 135805726941351) (lf 7453250302382673575962) (lf 135805726941351) (lf 135805726941351)) (lf 3539277)))) (node (node (node (node (lf 286731) (lf 3539291) (lf 286731) (lf 286731)) (node (lf 1008894837687255184) (lf 7822194189957278826520) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 5436465223) (lf 8855464099248444571744) (lf 5436465223) (lf 5436465223)) (node (lf 16175145191) (lf 8560199065293870940192) (lf 16175145191) (lf 16175145191))) (node (node (lf 1400971) (lf 774702707851493400) (lf 1400971) (lf 1400971)) (node (lf 26941055131661) (lf 8486276978811053899804) (lf 26941055131661) (lf 26941055131661)) (node (lf 990910679573217428) (lf 7674521149379438624776) (lf 990910679573217428) (lf 990910679573217428)) (lf 132507192074449)) (node (node (lf 14161240211) (lf 1116987274648551468) (lf 14161240211) (lf 14161240211)) (node (lf 11585104750433446215706) (lf 8412724198492798189612) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 12765696389844702937114) (lf 7969669056758351577100) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3162371)) (node (node (lf 119307280490633) (lf 1117009265149542484) (lf 119307280490633) (lf 119307280490633)) (node (lf 14027382921) (lf 1080992560946430010) (lf 14027382921) (lf 14027382921)) (node (lf 6913024035) (lf 8560262109091584475156) (lf 6913024035) (lf 6913024035)) (lf 3162411))) (node (node (node (lf 1597579) (lf 3424615) (lf 1597579) (lf 1597579)) (node (lf 1315106069256880132) (lf 1008889885857628184) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14966972615) (lf 720650715424620552) (lf 14966972615) (lf 14966972615)) (node (lf 131407546245291) (lf 8191246172719034187814) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 385041) (lf 1026904287253135384) (lf 385041) (lf 385041)) (node (lf 1062944631225090188) (lf 8265096193911231774748) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311441649815) (lf 7969714090555602108424) (lf 119311441649815) (lf 119311441649815)) (lf 1007715)) (node (node (lf 117108525703317) (lf 125353654517814) (lf 117108525703317) (lf 117108525703317)) (node (lf 13624713411) (lf 1080976068271767606) (lf 13624713411) (lf 13624713411)) (node (lf 14832853149) (lf 6272640659568023879692) (lf 14832853149) (lf 14832853149)) (lf 3195149)) (node (node (lf 85232590957989897410068490) (lf 1080983766665396314) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1044949476048404616) (lf 8265105231896812109908) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 13134604255219359170628) (lf 7305658333195195957270) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3227961))) (node (node (node (lf 9463472261) (lf 3408241) (lf 9463472261) (lf 9463472261)) (node (lf 126455045701766) (lf 8634031073187070640152) (lf 126455045701766) (lf 126455045701766)) (node (lf 123709085556881) (lf 909811795379175450) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175177901) (lf 7674755355251759988778) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288473613) (lf 954848891969896476) (lf 3288473613) (lf 3288473613)) (node (lf 1450157) (lf 94561892745260) (lf 1450157) (lf 1450157)) (node (lf 66526426882133) (lf 7969903241739952013320) (lf 66526426882133) (lf 66526426882133)) (lf 2023543)) (node (node (lf 84023517546408279781031942) (lf 125353654517818) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14295802051) (lf 1026943867054456886) (lf 14295802051) (lf 14295802051)) (node (lf 15101321435) (lf 7674755338759085572108) (lf 15101321435) (lf 15101321435)) (lf 3162391)) (node (node (lf 121506840682651) (lf 1053967666459263076) (lf 121506840682651) (lf 121506840682651)) (node (lf 120410416439491) (lf 9150611997831264501844) (lf 120410416439491) (lf 120410416439491)) (node (lf 65427854647335) (lf 8781541974282720559126) (lf 65427854647335) (lf 65427854647335)) (lf 3227975))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 8634085116382599184408) (lf 1400875) (lf 1400875)) (node (lf 14430134419) (lf 7674476113383164837896) (lf 14430134419) (lf 14430134419)) (node (lf 16175194343) (lf 8781623053369664536624) (lf 16175194343) (lf 16175194343))) (node (node (lf 14027071633) (lf 94567060127788) (lf 14027071633) (lf 14027071633)) (node (lf 1458324) (lf 8633995055385167888428) (lf 1458324) (lf 1458324)) (node (lf 16711885015) (lf 7231790286609372577804) (lf 16711885015) (lf 16711885015)) (lf 16712122600)) (node (node (lf 2214797333) (lf 1117004866834595916) (lf 2214797333) (lf 2214797333)) (node (lf 12027736550504854511622) (lf 1117009263874179130) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 123710025179345) (lf 6272586620770541846548) (lf 123710025179345) (lf 123710025179345)) (lf 3490079)) (node (node (lf 10551960966121102983190) (lf 1080992560946429963) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 114912724082885) (lf 9150621006130030886998) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870068535266394278) (lf 7674755346455666966554) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3293521)))) (node (node (node (node (lf 548899) (lf 3342687) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 8412490000317058220056) (lf 2886000675) (lf 2886000675)) (node (lf 6375989323) (lf 9150666047623862812768) (lf 6375989323) (lf 6375989323)) (node (lf 16175145189) (lf 7453232293481722200100) (lf 16175145189) (lf 16175145189))) (node (node (lf 24740957888517) (lf 83571943882776) (lf 24740957888517) (lf 24740957888517)) (node (lf 26941055082509) (lf 85765799723036) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 5903651732698609958920) (lf 1761367) (lf 1761367)) (lf 132507057660081)) (node (node (lf 46731190509587) (lf 112159246352438) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094124061) (lf 8634112148975479734316) (lf 4094124061) (lf 4094124061)) (node (lf 121510733373595) (lf 6272586616372495335436) (lf 121510733373595) (lf 121510733373595)) (lf 3260675)) (node (node (lf 972865490711134356) (lf 1035945571099918422) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 14564335813) (lf 8855401037858544992332) (lf 14564335813) (lf 14564335813)) (node (lf 15772459235) (lf 7453178242589612261398) (lf 15772459235) (lf 15772459235)) (lf 3309867))) (node (node (node (lf 7158066364012550996100) (lf 3342697) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351813) (lf 1116976278525132824) (lf 1351813) (lf 1351813)) (node (lf 62128917192783) (lf 909804098395127820) (lf 62128917192783) (lf 62128917192783)) (node (lf 129207851638955) (lf 7969903258232626429990) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647199) (lf 1053925882802143239) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 8855401011470265925660) (lf 7449485359) (lf 7449485359)) (node (lf 135804653068487) (lf 7453223270889304653832) (lf 135804653068487) (lf 135804653068487)) (lf 679987)) (node (node (lf 10537312389) (lf 128652189450294) (lf 10537312389) (lf 10537312389)) (node (lf 14161600707) (lf 1026937269984591926) (lf 14161600707) (lf 14161600707)) (node (lf 14832804045) (lf 8191102043237306908684) (lf 14832804045) (lf 14832804045)) (lf 3162383)) (node (node (lf 981870491076804746) (lf 1026943869671735392) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1663051) (lf 8855401042256591503444) (lf 1663051) (lf 1663051)) (node (lf 13134604255219358924836) (lf 8560036930209727168534) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3391803))) (node (node (node (lf 13221601413) (lf 3359091) (lf 13221601413) (lf 13221601413)) (node (lf 11879637129) (lf 8265105198911463276568) (lf 11879637129) (lf 11879637129)) (node (lf 1728595) (lf 909817292937314340) (lf 1728595) (lf 1728595)) (node (lf 8855504637150434525356) (lf 8781559999676346351658) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5435957257) (lf 981870490002604060) (lf 5435957257) (lf 5435957257)) (node (lf 1450129) (lf 1026915279751790636) (lf 1450129) (lf 1450129)) (node (lf 66526426882073) (lf 7969930263337716285448) (lf 66526426882073) (lf 66526426882073)) (lf 7986798647)) (node (node (lf 117657945956486) (lf 128652189450298) (lf 117657945956486) (lf 117657945956486)) (node (lf 13758931077) (lf 1080989262411497526) (lf 13758931077) (lf 13758931077)) (node (lf 14967070927) (lf 8781559983183671934988) (lf 14967070927) (lf 14967070927)) (lf 3293463)) (node (node (lf 121506572181645) (lf 1080989264223535204) (lf 121506572181645) (lf 121506572181645)) (node (lf 8634004080183119200394) (lf 9150639019429028773972) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407277777095) (lf 8781559988681230073878) (lf 131407277777095) (lf 131407277777095)) (lf 3162443))) (node (node (node (lf 1188963496369373188) (lf 3416479) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 58827831877675) (lf 8634103130781108699160) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933972369477) (lf 5682263782215928414216) (lf 48933972369477) (lf 48933972369477)) (node (lf 16040943823) (lf 8560199086184591867974) (lf 16040943823) (lf 16040943823))) (node (node (lf 1543675923) (lf 954857688062918700) (lf 1543675923) (lf 1543675923)) (node (lf 3691307031) (lf 8265096202707324796972) (lf 3691307031) (lf 3691307031)) (node (lf 123709622493337) (lf 7969660049559096819724) (lf 123709622493337) (lf 123709622493337)) (lf 1007723)) (node (node (lf 48930482233353) (lf 981901276059746388) (lf 48930482233353) (lf 48930482233353)) (node (lf 15503777987) (lf 1053962166686400570) (lf 15503777987) (lf 15503777987)) (node (lf 123709890896033) (lf 7453205263087864905748) (lf 123709890896033) (lf 123709890896033)) (lf 3277089)) (node (node (lf 10625473221738958618640) (lf 1117024658043895920) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 130306155323589) (lf 8486511200076538052698) (lf 130306155323589) (lf 130306155323589)) (node (lf 9076870067985174806694) (lf 8781559990880253329434) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424597)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 963853888912801816) (lf 12013854883) (lf 12013854883)) (node (lf 7449862223) (lf 9150639028225121796196) (lf 7449862223) (lf 7449862223)) (node (lf 1925227) (lf 7674728330355460833316) (lf 1925227) (lf 1925227))) (node (node (lf 112710479126669) (lf 954846692946640920) (lf 112710479126669) (lf 112710479126669)) (node (lf 11068316686594672459788) (lf 1026906483658801180) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 52232641470535) (lf 7969687068957837836296) (lf 52232641470535) (lf 52232641470535)) (lf 1085497268139327664)) (node (node (lf 10182728842672787832836) (lf 117656804573238) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1597507) (lf 116553870164022) (lf 1597507) (lf 1597507)) (node (lf 999920078253867210) (lf 7969687071156861091852) (lf 999920078253867210) (lf 999920078253867210)) (lf 3482023)) (node (node (lf 1269787) (lf 1008926172358901850) (lf 1269787) (lf 1269787)) (node (lf 14564237449) (lf 8486529206778466173004) (lf 14564237449) (lf 14564237449)) (node (lf 15504007363) (lf 7231844335302459260950) (lf 15504007363) (lf 15504007363)) (lf 3178801))) (node (node (node (lf 2483101701) (lf 3457387) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 8633995044390051610648) (lf 1368103) (lf 1368103)) (node (lf 12396716465226540220432) (lf 720658412006014998) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1062978719843958954) (lf 8560226090190170095654) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1187975) (lf 1080947482513244184) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 8486529180390187106332) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571270) (lf 7453250292487068925960) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2023603)) (node (node (lf 1237015) (lf 136348770959414) (lf 1237015) (lf 1237015)) (node (lf 8338874188302428700867) (lf 1117009263874179126) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1826911) (lf 7674611223571009454092) (lf 1826911) (lf 1826911)) (lf 3293455)) (node (node (lf 18143888236557) (lf 1053965467436007520) (lf 18143888236557) (lf 18143888236557)) (node (lf 99739700883462732043010058) (lf 9150566961834990714964) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1062975421309026468) (lf 7453277321781414592534) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3522875))) (node (node (node (lf 73735) (lf 3539315) (lf 73735) (lf 73735)) (node (lf 15637815461) (lf 8855401009271242670104) (lf 15637815461) (lf 15637815461)) (node (lf 6107619411) (lf 909823889604427824) (lf 6107619411) (lf 6107619411)) (node (lf 62129856897103) (lf 7453376415266868084784) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 9731940489) (lf 1026906486276390940) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 954857684640153644) (lf 1466419) (lf 1466419)) (node (lf 66526963769369) (lf 8560289124092278980616) (lf 66526963769369) (lf 66526963769369)) (lf 16712130775)) (node (node (lf 1677910037) (lf 136348770959418) (lf 1677910037) (lf 1677910037)) (node (lf 117111747289221) (lf 1117019159478976566) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332690018385) (lf 8560262104693537964044) (lf 53332690018385) (lf 53332690018385)) (lf 3195163)) (node (node (lf 990878240020267148) (lf 1053968765970890854) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1679437) (lf 8412724221582542372950) (lf 1679437) (lf 1679437)) (node (lf 131407143526599) (lf 7453205266386399789082) (lf 131407143526599) (lf 131407143526599)) (lf 3375437))) (node (node (node (lf 1253513) (lf 3539325) (lf 1253513) (lf 1253513)) (node (lf 90068884532267569981440010) (lf 9150620972045170425880) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 102762974708232082422267924) (lf 8559955857719852957704) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856913489) (lf 8191291228506517274698) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10134659219) (lf 981879286095626284) (lf 10134659219) (lf 10134659219)) (node (lf 20938407960) (lf 8855392013067104190508) (lf 20938407960) (lf 20938407960)) (node (lf 15101272217) (lf 5682272791614206427148) (lf 15101272217) (lf 15101272217)) (lf 208915397509180)) (node (node (lf 88520954929301) (lf 1026937272333533268) (lf 88520954929301) (lf 88520954929301)) (node (lf 127008023044291) (lf 1080987063388209210) (lf 127008023044291) (lf 127008023044291)) (node (lf 1013431976714698912) (lf 7453250299084138692628) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3227941)) (node (node (lf 10625756950164750401552) (lf 7822122132363240767512) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 130305886822541) (lf 8855464095949909688410) (lf 130305886822541) (lf 130305886822541)) (node (lf 66528037642343) (lf 7453232291282698944544) (lf 66528037642343) (lf 66528037642343)) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p29220 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18fa750c0e1011602940518ea1041d3f56034818502a51e56208841b0f293f4e02780df01161e0c05286ed8caa0aaa277c4ef0dbe1bb2782cf05037e06f46794f059a4e07046bb4efb851e1c423cace4d071e393a3c5c2cb0bfe098472a4787810e037c3ba879303ee09e40dd82890f0503de10b808700c6037c782878b0f0e205443087570f26051c13c80f705123bec6b8407981aa01e21c0c06d07011d863ca87609f1b03547c64fd183d23c5617b8f149f9f0b3c47f47dd8f821f723aec86f0eb93dd600c8f750f15057607b815d028d3f3601983609f970df4262473d8e7a02ea7e4c685087d3f1e0788423018d3f160788fc3884a031a7e0c05f1e653efe341843e9f7b15c42624fbb8f961c8a7dcc68305953e661938f989e773cec05d4fb785723c127dac0f11e791f6643887d89e7b023c06343d981220f623e7c05f01761cdc437872300ea001c783473b81763cf40a4407381761cdc39d886f10c21c8c3e7807300120da27d5c0bb0e6e1cec43788610e461f3c7d5836887bb02441ee4fb38c2a17b27d8c06b018d3d8603c8f6103f93ebe2ae843c9f5b017c7d5c00900e9112e22580c69f3f3e7c1ee4fa99ebe1e4a7d3c0d5082a1c527a4c40d00be3d227d2c05f06d53e8e20d8f8e9f4302ec39b886f0fd210fa7cfc029018d3e7602f800900e51d063a080ba9e2f3c5c3c94f9b80be05840a44f998c420f0a7cbc5631d6d3e567af87ec8e2b017c38a4f938e6e02ea393c72710c21e8c1654f9180be01e2780c0bb1e020b2a7c7c0bb0e6e21bc3918074893f127c7564f079e0e09127c6c1671e293b3676682ca9f13017c7c44f8b9ebe1e8a77fceff00f13e2601f80709f0f058406982b51e293e1602f80729f07017c02080729e8b158c2204f1580be3d1440a878b0486004c0038f149e8b017c39587571e893cee79d82489e37158c05d8f1b03f93c9600c80bb1e4a1c4a3cbc8150f2d3e0603484ab02a91f563e087d49eff103c39f47398e7202ea75bc0bb08823adc39b4747807a017c06981bd00e61d1c08f4f7d9ec207da7bdc45f0a8214323dbc8770f6d3de63a987748f2b21243ca4f778f2e205439a4f598116038c1518f589eeb205438c4f738dfe218c43b88749ee313ac2be4f6f86fa1322390c7210ff5201e43b880690cb219c432473f8e7e02ea3fac8770fe93db618e8f6b81c23bea3a3c74710e21c927b4c427018d3d9e30a85f29ecb037c3c1479184f202ec79287908f1f21bc3c74f6390c21e1a7b0c7751ebf21843934f5b80c63d6a7aec16103ed3ca603080bb1e7a053a3dac8810f691c4613c878f0e223ca27a0c7911e820b1a7adc03d00e11cbe438872e9d5b1ae437f8ead10ad3c3635c8f0d10413d6602a80a29eaf0e541334f4b810e018c10b8f4b04f21e147aac8710f213cee79d87869ea7081c18e4f3780c63d2a3c1c08b009e028a38dc7830f161c4438d87230fa63cda7a8c73b01751c5605d87370e761c4438a87230f9e3cde79b80749e9f21843e74f4d8f1620543e94f4b842e09127a4c32706d53d1e19384a106e13d160388005028d0b2616480ba9e87026c161872f1e8321c43d04f3f812210840634f399e7202ea3a9c8610ea53cf63a98f3b90c21cea79cc73d1d8e051a164c73f05921e9e38d87a69e6f00241b54efb8116074477d474f90de1d3a79ac061007e034c0b08f3380e23bfe05d8eff0e453cc642487609e5f06ec0fb4f2d85120b0a788cf110f053cae0f481469e531e7c1614f2790de1e0a3afc8710ebd1f2e43787ca9e4b21c439c4f23810e0acc06c8f1c9e4307dc3c1886f0ee13c7e063840b1e3b07dc05d8f1b9dfe1dc278cc0ff02a53c5e38a872700f11d563aa88490f113c560a380711e271d3c788c86f0e453c3e43887469e1b220442b4283811e0a0a785c04904553c2638d878a907721dc41d4f078f1602ec38d873e9e0b085c1214f03858602ec780c79f1dff21bc39b4efd84be0c7277dc0530145214e344871f8e3e214a77cc23905d906e604681b89def184c2f74ef586aa3bce29b848c89cf139c3784ef1843e08843634eef8db63bb630e86ee9dd70824774c2d706391c86390886a9dcf07c418e4ee580fa0eba771c1f30ad13b860d381c49dbf13c42624edd8dbe13bc378485990b21ae276dc7690fef219c3fb4ed981de0c7276bc80d103e1ef23f9c7f3100b22044024ed58a1a1ae4404886710b11ffe3f988810ffd0b7616e80c68b4f00c401985a69da71bac2b38ed190ca219c40d4ecf897212c40884ba78a66083a263c335098d2e8e5d18ecf0bf618045d34ecf975617f45d24ba397462e842ff8b9e9d9b1e0c437879e9d9703041074ec98fa23b1e42487548bb717542ed86c69d8b1b2c2db8ec38dfe209443388789d8310cc063481190de204275fc0ff02793af627e86f49d7719543814eb98db61bc275bc86f0fd1131e048842907a9130626386bd09813ad62bb87028b8308e42e04eb38a761c0a758c6f90776142c757c6ff100a3ab644088729d5708741404ea98df20eec3134ea790c6208e43b88229d4b0a6c751c6ff0f36215443d4ea18caa3a7e29987029d3b19e42f64e9b8df20eec2884e998bd23a4274bc44508a2031a0dac10f03693a5674a8bc5099e2f8274ac4d309b22eda749c46708d200da748c21d049d3a3e37c854108be142a375c6c90dd5) (q (ReplayFast.packedGroup 6 0x85404d8f7704f102ee6ff81e30116037c05d815b200e063c0c08e371b621e941448f6503763c8a3d2c0fb01b2078c15982c30f461e943a987af0eee05240fe84d30609401e6ff804f01be03640f182b31afa06f40fb87790f4e0b0c802c28920073d94800c0a71fdf14ec0ed4f2380c23fb479140bb81be022c03380d903c602ec6be8f031c2e098471d8fed0566021c7f782cb0f3e207c0308fff9b623fc607f81529e07021c1458ffe8177037c045806701b2078c15981bd02de3e6c0fb8e170ef209843d38ff11c75002e05d8d35019e0a3c159800b1afa0704021887c9d7b05c47c2400b9a6a002c65d803b019e0a3c15982c311021e8a13dc0ef041d002e8008e1704c238ec0c580e700b2033c14782b3010e0b0c38887a10016001c7aa887d04f606ec0d1820f1e063af47f6802b027a13d41198e370dd22442800c0cf051e021c7ffc2150e213cb639587a71e590cc619983310d8d3ff602a82a707fe029a796c0e104023cb27fdc7031fef015415380a70c9a191c54040bb817632ec06a8ff71c2e3fec6be81d11e8a3ff43c54ffb9c2e035401e81711f0a3fec1008ffd8e561e9c02a80e105663cb679680a29ff700f406a81711f0a1c9478780f900aa3fe675081bb023d3fde06a82b3007e0a2c10a8f9b04f235f43c98f451ebe056c7c247378dc6154438640bb9fe635f439b81d51f8e36c40af80bb01ba38d41d283a7040238ec71b86e91afa0e6c714849508f21bd45294fc79faa3e9e08482ee9f4b0a9c3814f9b85660a2c0248f928e6f013c0708f651d42029414481850caa36c439b80dd1c6a3e661fd87029f27085413c822b1f0f1dfc3c94f6190be20742b34f4d856a033c022829710f93d0e7a182789e973d8c7db4f4580a63d127a3c0d51fae3e146bf80391e8b0744750478b82b63e42181c2490f160c0a7a1c7931ec6090a79dc28907be029a79ac2b501620374727839b074e0e3c7238e551c9a0c842e482491e0f3d341b54ba78dd20c0a440cf5f00e901e602f807890ff017c7b0471185661c4243ec0831e8521ee0318f0690f3018c79d487781123e9a38dc0650e3521d60f28f3490e7035c21e487188223d12437c0891f31219e20b8f468e8f03e43a348618a762e9a0aec1e502b921760368fc690b307947cd485583ca3e1a426c40f1f49212e15c8f4a80eb017c03a407780be01da313c6f70c4d18a637b86288c4b1bdc31246238dee188a289c6f90a25143e37c850e8a171be428545b38d9616ca2dac6cb0b6906ae04281aa8487018c121427d810e09f213cc08704f106b604281ac835f02140d7436d80ca0db21b5c06506d5026e041809a878302241e0436980ca0da21b8c06506e10dbe032836e848f018c123424b80c6092a122c063048909260318248829f01840a7414980c205220a5c06102950536030814c828f01840a343bf81120efa04ec083013911fe366847e89071b3424144818d9a120223ec6cd08f909fe043827e878702241e1430b8df60c2a288c6f90a21143637c850c86271bec18943118df60c42187c6fb061d0c3637d830c88f71b3423d427b810e09ea2dbc6cb0b6d16be36585ae8b631b2c2d8484990ce2162417c867105d200643388008f5b219c3d6482590ce2092422c87710b91f8643b87e08ecf21dc3b3483390c220ca401c86110051ebe43087ae8eff21843bf474990c21d2240fc86f1f251c3e437870e8faf21bc42247c390de1f5a3dfc7c30f7d1e763e1879c8edb1f0c3b6475b8f861d6a0f7c81f03dd03f640f80fc903b207c40e480d903e20323fdc81f0ff51f9640f87e48ed7207c3b5432b90aa0caa41fc855107d1f8e42a87e2904f2154413471d91021c7241cc881107120b6440882c8f831f0442648378f8220da40bc7c1102d1fc63e087f0902b20544254835902a20d23d9c8150f651e0640a87809027212440947b190921ec23bbc8490eed1c4e43887128f9321c43e4477d90e21df237fc87f0dfd217e43e86fe90bb21d437f485b90e61bfa42bc87b0dfd1f1643c86fe8d73217c35c476f90ba1ae23a1c85b0d711c7642b86b886571f1419541ef8ede07ba07ec74301f9006638e80188e331c6400c47178e2e0062389c71300311c3e38780189feb034c038c05f00e13ede0318fb69e5703ec0308f2a9fbb078c7ee4f7b8df23dea273c6df09cd0f5604883d48153022c05440a78116029a74cc06b1d310f5e04883d687b702441ed424f80d6093a143c08f050d0a0604782809d57023c7554285811e0a120a9c06902a5055e034815682b301a40ac40a581160292051c08b014505560348154836b02340da41b3811a06ca0dbc08d036d3a460358e909fe7013c0e8818b1d4102ee05d8de49fd70ff4381473781be022c0f480611c4e0acc0438fed1e0502ee06f8067011607a40308e271c4a0acc0438feb0516385c1308e3b1fda02ec39b886f0f3e3fc61658fef8d021a1471e8f691c693fb60338fe89fd7019c159808703d201847818fe98816031a7e9c2b3010e1c427adc1e31eb51e0e06f878304663f4a7f3c1bb1fcb04847f1c45d1d593f8632887029efb085c15a871080e33df40384fdf98f607046364f1980d205fc78c4fdd810a03e40de81aa9ec315947b04fdb8b4600da7adc0d502da06f47be8f5a8f3721543cd4fd981aa3c5e02f8f169faf03547ad45978b2e) (ReplayFast.packedGroup 6 0x3e47eb803d0e461c943878f271e1e090c79b86d705ea163443e80571c3a11e4091487d98ae31540708fe7014510de21b887d1e121cac03c487d80aa03843d08289014606ec7b5828d042e0acc12182f51e6e1b5c7fd8063010e01e439187250f1e3c3c13f86fb203a35a462480f9007a1c3c090858d1fc51e8610b82b31fb209e221bc06f04c90b1606a82b305163ea2153c0d5042e0acc7d482791af61e4c7af8fd68323002c10b808703220a9c1628d27051e033c38842c585660b1405880dd019e31b46a7839b1a8e0e9c6aa838f10fa35343c685c906421f541b542c5842e021c21b82c518d910de0ad82b3206209846c387a107360e941c7900f051e35546a38d511a9a21f4190817302d617243c68cf31a161f5407f843702a9361e159900f051e35543428ecd10fb085c121903305ee342a3d0c217010e353c162c28f0e210a9e0c8800b05660a9c65582c501620374704839b074e0e3c7028e0f1c0e1bb619085c91e0e3cda162c15b05663c0c6fe82611c1e0b141cd83a5071e38147058e07064205cc0b585c91aee368c79b80ff0f1a05543ea8437892e0db2162c15b1e0637f41308e0f01be013c10b82b31c121a147a082891eca029c7f7902b0583018c04381e905ee05ac7db8e0b1e120e4c39f840f1c0d0a9e0c8815b0016038415380dd058233347a28c7b1f3632dc02a8ea103aa40b438142c181ba03840458067009e1bb413082c50512029c8098f6b1b0e0b02162c067042e0acc425827910fa1e4c7aa83a5071e3d8c3d0824305ee0b144308173086e3c646eb48619d0a172473946ed81ba21847b581d10dd921f674085c90b8e39c481a8e82854f06440ad82a71e8a31ec0af901d19190a9e070808b0016019c02782a7201e0a2405390131ed609841598fc710f9361e09f8f6b202d21f610b8063010e0b046c380f902be05cc6ea887d1ba6012c1c98dc90b920c846c5cf751e6d361e03180871ad207a417b816b1f6e362c78483930e7e103c6c347358b92103c43d42c19b12057c6e842a784ce0ea4807828905163dac6bd81731c45064600582b30e6a02c406e80cf0322353c6938c6d074e40f46aa903307361e346a3838f0faa35342e4832106d5064639a80dd0162032400582b3011606446558e0900ce0a9c4258f3705821e343e086651ed23842153c3a71c1e17241c78e068323002c0c88d8d1ff6323478c8e2101ba3334064820100aa028c05282a71f31388602a8ea103aa1c0c153901e9b1b363463d8f19204136367cd8cb68f07108c1c04191832207443c14191809e0374064800b1e460a2414582c11eca029c0dd81d51c42363407c8ff7030a06448138ffb2036374a710c2891eca07547f58e209e47002c8058f22a05b0a9c1fec3fd014d402e10b82b304f23d543d0900b0589409e7fd8dd0a0170984033808b01923f1c8134fdf8dc61c32791c0dd10c3099c1d38d891f36388239ac00b042e0acc80588611a4e32ac14782790f2e1cd48168d271e0a40bc6bb4861842e018c159808710c231b4147884b04f2170c3c987970ea61cd47918f19191a07a407d81490e7e125c1b3840b198e0e0418f832d0e32011c6614f2398da3f7c8178c7a90c3019c0738861031640c41308f23051e40de78c903c89c31ba42704f23842e3d0478c902711223c8c45d47898f121ec417f4861856640c481d903904c2403c147903d1aaa2184766903381ce019c81b486181ce19f481986850d02353c6ab842703be218422a503b830a40f4147903aa07b3fec685503b842e0acc13c87970e6a3fec6b48d0b0086070404d503981ce019c10b82b3010e083c1308711051e35547fd8d0b20660b2c3d18f63206f3cdc2e385c91faa355c6a6802b206b10c4063503399e6039c03386851a9e0e941cd8577088a354424a8d47018e11e44505031842e021c7818711051e34b2817c0430135409e7fd8dd79bae3752805c00b2016409c655902da0523fec815cff11b451bb606f80530dda0292814c1812045409e10b8087204b3dac1448710a0433fec646500b8016085c805902119553d061598f4104f1408e7fd8da2a043013c06f8087200a1c42805c00b201631ec7cd8cb71ff632348078289203f015407080a3040240767d38152a023191c381500ba0220a247b282012015406e10b8063010e0fe46e1804b08f204843a2870f06420e3c6e44dd78d0a1a046e88f691bad402e005828b009e038414480a71eca07546c6900b1ff6406c80cd0191fef03847fb804f014e3acc7b250198512406280dc2611f8e375280cc685202f03840278f6503aa029c7e390159fd63742805c26720160ea41d083a71c46125420084790c8e293a6c6cd7b1b1a06146b48ffb85ee3edc3aa8f2a9b1b019c070808b04c236347fd86851b12404e22180c6a023002c807c2171fa5402e13083a11c3921f66e9839f1b8510de6c686850b9236241c78d8681772014285400b801637fc06c80bb197621f402f80d903c60acc04381751e06385c02a900b0512403c0dd80a301ca38d47c887230e521cac40f87770f4e07f421b82caa01f05d406c81f70eea40367af8f90a0170acc04382c30e221e8c00390099ebe3e12803c3f9014d3ea610a803f04f23ea47c240bb801637fc06c80bb10fb34d40df828f0566021c43e80070e213dde207881e9e47192415647a5808a))) (q (q (ReplayFast.packedGroup 6 0x36ec78c8fc68323021415a806302d639441cf83a91c8e39541d283931c9e39341f38fa882ff039c15a808b009e3fcc0f78d7f02e60bcc7288261074a0e4c72a8e4f1c9a3bec2e48711049103de00580791bce03dc70081e302fe32fc0c88d3d035700ec0df8ff48323018c15a808501b2078c7e88dbb1eb635fc0d58e4f00aa06420d5c0ff10fe39440c18f811ca6104478d419181b203940d581bb03ee3fd43bc80410f4e391c16183f9032106ae07280a3014a0a241fc82c31c8e1e8c020900882ff38046f381e301b20ad474181bf03ee3d343ba87791c323d8c3d787a70606379c70080d9056a05fc7cc8dbb03c606fc0fb87750e921dcc3af87790f4e0b0c14c8f0105ea06aa780c1bf030235fc0218f788357379c70081bf03c6316462d815301ea06ac750ce8506153a0e69e80df01160ad40bf8f991b76019c0f180d9010a018c75081811d053a8606f808b00ce078c042815301fe3a0e6bf81bd1e3d05fe0f180d90eae1d3c3d38771058607dc14481bb037e3d9469e40f7801601e407b80cf01aa34f465f812383de3cd207bc00b00f2379c07b812302fe34f262bc2450317005c1b5417f997e00ec7c287251e1e0ad47e88dbb18ae05fc6bf80f90315315e15a8cbf1fa236ec65f803b1f0a1c9478781531e3203d46bf818b8382047a091c07900160ad46f380f7197e3f446dd80550316048a461c42f18ad0d1615a85c70d021992162c32b0e85048e65f80551e8e3d1475087251afe06ec78780f9007a047a02ac08500c600e4029805500ae3e146bf8e191c8e1c9407c82131e1e1df43898123068a08ba0c5c17f1afe3cb47eb40f7801601e46f380f7031607ac0f48e531b763c6474182611caa06140738fd502ae042c08484ab09761b1c72886f311861ba4541859d14fd062e03c80f71a7a002c6f38f01030a062c6dd82c51afd3c0603c80f71a7a002c6f382b51e020e941cd838f074e39447238e4d1caa17247958dbb0642011c7ea81571e3203d424b8d7f06da070423c87cd1e1e0482795c2f71e561d541244f0181ce01e407b800b1bce393c7808f191e75230e72a80670b8e172472b8e4d08620e4c0638e510de61ba44614f3b810a0ad40318dbb05ee3cac763873d112a3bea780ce4f1a7a379c04282b500c635fc1628dbb1d06098472a868501ce3f540158efb1e013a0e6f38d3d1afe07047a68e18858b010c0e080f905ee3cac3a88f0f023d03de00580791bce0ad47f981ef058a07a407b47119e4e1e7c3c687f10d0a0b1c79d843e858b3fcc6bf80f9009e022c073808500c60b1412180071fda1ce47a88f0f0ea6051c6dd81851ff10b1607380671e123fa439f41ef9fe60bdc07bcfc71b7501e6005821700f20a3c0678fd280f3002c10b8087056a018c03c8d1b01ee056c0f78e8301b205d40bc816302de1c4464e8df11b2e35c414480df009e0ea41c980ff014e0e946fa8ded1f020f7c6f78685081e37cc0f38fa083df056c15a8f451ae205c40b98c9d1be20e7c1d283a9072637ac6f78df51bda103c37640f79dce002c03c8d1b042e0ad46ef80f71ed63d14144817f04f2365c0eac79305ee3d2a07bc0791a36377c0058f7d193a0b146f1805501ee02dc05680e1042e0ad46b88fd70e461cb4793878f0fe23edc13c827f05ee0bd4144828d1b2e0c3405180a70f7a0f7c0f781d51bde40740c38df10abe10f20eac1d51fd53df607b80ad010e3fcc6b88f9b1bc63df47cd8de3009e02dc05680e1042e0ad417b8fb70f0a1e347aa87f104f20a2405180a703aa0f7c7f58def04c23f246fa40f7856a03dc7f98f45193a05fc06a8f151b2d03de6b88f9b1bc601547f180dd01aa327407b8d97030a3a840ea8fa5202d3f8e6b880e10116021c15a80631fc632747eb87231fcf3c9c40f8fb708160bdc6cb8fe580d2031a7f1cd711f36378c04380f71efb365c0c282611bea3df4144901881ef0ad417b80f69fb306047f847898f123eda7d4c685081e3e8203ccee700f13e6617b8f2a8f4b0a4c3d24f7981f2047a005cde50016389238bcec70e2d1a5634a87029e473fa4207806d1cbd3bee7f4840f00da39321fdc0e503ae0fec0524e858f6a216a741c0791bbd38861ef834a9c3b158424d81f91ef205226ebc5c910953636250814e9aab171c2e48e69206a397a62ac7bf0d7121860bc886098731e9c16547a1865a0e020c8c289014d01e600582170566064406a80790f42349c147803b04f21e4c7af8c491f091e8603c819100161e8410b8d551872059c78c8d0a9873085c6aa90368f4301e40c880d500de002c10b80630566021c62a815b0f420a341478c37187233cc81e80f9007a3f5c39187251ebe3c9c3c7870f1e1e090c79b827f0b1a0be417a8dd71a9e36341b28d4d071a09aa6ebc58d01f230e461b82b3010e361c6c6cf5103463f926c3c5c3063e102c1b284111a9a354c62bc4b907011e860ad87a098ab002c10b81911aaa01e462b8c549aab035415980871df5315e0b88cf298ab002c06a8217010e1c44147901d207931260b88d7702b621f60b3902a80f301e418e47618b860e0221bc1ab0ec209fa153ce0908261044708870b1c1901e60c880d50016085c0438079204a05c40ad8167203a35a203cc437054e015406a82b31e5a01e2153c2c5042e018c15980871ff636ac0c3817f1c460a9c6bd8289051a) (ReplayFast.packedGroup 6 0xec7c2418f837e0c6c6ff409b8016038c0008cbb1bca047c6ff809b031e00fc020803d1c2e38a46be8f5903433ff40eb8702831f078c7fa409b81c606ec0de8d7d00a60b3c05140018016389408f80011bfe34d40668de5037e078c12e8e1704c6085402282931c76026c39887330efe1ddc11681f90b5a38a41cf839b0dd900060058de51c4a047c6ff81e300ce022c000825d1c2e08540d080af0162036c71a8fc51c7207bc13e8181031e36c471b80fb0ac2126c0a4874f0ee207ea13ec25d1c2e013c0748d7d009240147c941ef837606f47b28d7d051206040c78db104fa38da0d0c25d1c2e022c0f180e900ce06840f782bb1c7a1c446be8181031e36c471b80fb1c3a16e2388c21501f2012406787450e961d743c08fdd04e208aa0f7c1a1011603a403387111afa06046d88fe903dd1c4610a81e301f2033c3a487868ddb38d42b28e368343022c0f180e900ce02140dd81bd1eca3d646be82891c2e06040c782151b6238dc0d080b9057638f413e85b99d8238e213ec0fb03c6126c2b081490ea21d647aa881704fa069c2a341a180c209e47aa8fe90e710006027808b1c4a03a412e8e1704c63fb410a8e3b034235f400080af01b638d41cd83fb1c5201342d685b905123fac05345b9842a09e47c3822c800303a412e8e171c4a022c7f6821504c638ec0d08d7d03c6000415d8e3d0b7206ec04580e9009e3fb403380c71d82109c71c8e350ac607e43bd87f1087a0f7c16780a68b73013c074825d1eca029415283f985a20c0e29b870285a304f408182ec800303a412e8e171c4a022c7f6821504c638ec0d08d7d03c602140008f65037607bc7ff429989ca118c77a41ef83c602140308f1c8003085414482a505a209e43c98f550efe1ce400088bd116e08b42fd863f0b3a22c20d0c04f01f206f402480cf0e961d343c087f1045608bc14485ad014e38a41ef839f073638dc71a80db0323159421e412386420da208fc31b001503de02181a080f30b3c7b5400b801637a403c80f7198205d40b381711c06048c6df40f79c8a389c08f80b101ee07bc70140f78162391407b8298823f056c7138e45042e021415c83031a86047c70181e302de05e40b18d831cc636fc07f8f8102aa39941d484af1cce397c2e4817f883621ea08fce2702b6039c1fc8dbf023e16e472f817f00563f520bfce2703223984033808505721bb40f5817f1cca09847608e671cd21724379c67f1e6e19943e0878c8ddb019c10b82b900c61cfc43d87971aaa09e4733829304c2386a2dcc3931cc605cc091cf191b05047e03382b9023e39841d3838f1cce397c2e48fe91e6e00ac3c681550faa048a08fc11f1e4600ac0aa43f9810a0ae403181e902d60bdc7318fb7074a0e4c7848e611efe397a181c0671c8a085c04282b90116037c07b8e0303c605e473183a9060503de0ad80df0116019c7228217010a0ae40318f451b0603e40b98e63073e0ea41c98e5b1cce397c190804b1aaa362a03cc00b1bd23914713807919823fec6df80f71c06078c1fc81ab1a8511e63918f9087f3022c06981e300d2021415c80631f221c8c40f8fe901ca39843a3811f1b060cae07f815881ef39147fd8dbf00d20ae407b80c901ae032c7308d4301160cac72f845d1cd2173479b83f91e1207443958d83007a01da22ec0691ed10fe615c884b1e6e0a2478480a30e5600e403b432b85720e341c18e671cb635540208f371e2201da07bcffb1b7e01a410b80850572018c6308c5f1f221c8c3928f270f1e1cbc7878fb71e6e09fc17c82f51e32360c07c803d0e1e0c7c2c680f71a8607043d28121013a386c23a845d07be0d0c3a18e5b065601741b085c90b72399a07bc08500c6022c0708d551cce03dc72f8fe90b9a207c73481eb1d82399207bc0f9010a0e441c683871cc6398472d8f2308f2207c0d1812080f3002c03c8e031c4e391407b80b103df036c0f740f79c4e37a470181e301ee350c0df82b90f4a386c1308e6707f2397c2e48f211e6d0fe61c78393071239847318e5b0aca0f9c02381f9013a1cbc3b940f79c4e078c0338217010a0ae404580df01ee0984181ce671aaa3fa443d40f783c6389c10b80850572018c70d826707420e9c1d483951cb639847318e5f009a159479183210e72207c7aa87130ee209fc0d281f880f3002c7228e2701ee02c403c82999a8603440f7ce6103230e6c0c88e5a83430a4c7c9419185720e9c1c78e670dda397a07bc00b1c8a389c6f48ffb1b7e01e46a180f703d639940bf82611cce061407380671c4e3f540ab802b097612ac25c8ec11aaa398c37985f50dd229fa0bfce27042e021415c80631c36099c02282930f4a0e541d082790342397c72d879706421c62091c497023e39841cd838f1cb6397c19085c906d9047e20784111cbe12e473240f781ce019c10b80850572018c7ea8f19005603d46c181c100861e9470d82611cce355479b887b0f0a3c8c3978f0f0e26398404e812107360d0c72d4079801639147138de91ff601e46df40cf8092047a03ccff31f8d002e0058063056a01e46f3808501ee056c0678cbf01aa05d40bd816702e238047288dbb1afe3d1407f8d3d02aa3e0401d84af1ca639340f58fa2819f056c0678e0102de058c6bf8ff11b75033e0bf80cf024634f20bfcde702fe06440f481ee832334f46f3819103df)) (q (ReplayFast.packedGroup 6 0x3c1c122418f8016063c0e8809a831f002c12e82f281ef015400580f701a6075402a80f70196034c005818f0636349a0c7c05501ee035c06980c90016063c029831b035638220c7c05501ee0004005808b01ae034c10b80ab015e0324031831b1aee382407c803d2046117442e8e111c0e173479b884b0f0a0a2438983211c0a015c80340f780aa002c07b8c9d031e346c06681d4831f0324027818f0636377c06d81ab1bdd063e18d825d1bc635c402480af01923e4c144818e81ef0154000800b01ee0c7c13f831b1fb207da18fc0f7063e014c064831b1956036c0d58ccc863f3f64064831b00a6408c06d902703570fec38182a507f903de0d580f704ff31b4066831b195503de10b80ab015a02bc031831b1e0a01c407c84370df60c24183825d01ee033461b8d2d0092033c3a2875d1e4e1c3c0d68fb71e6e118436b858d1d5903de69380f71bf907e60fc80cd01b6353a0fccd2701a238220fbd03d019a408a0d5c0b1015e032404581ab063632ac06d8ccd1ff6323422e885d19aa331c2e68f370f1a1f0433541ab81920c6c167818f809e400a090c04f1eb20a8c80040719aee033467940558242002c00080711bce015469e831b1c02038e0f181aa80ab07dc0c78d7f1bce022c071805503a238047c881e3010a018c39187291ebe1d3c3bb8f9903f236ec0348fe508163d4415e8e5708ba3b0472785631ca507de6f381bb00aa34f40df81a18636380202acde701c601547ac80a31c320a24109803f1f121c943be822a831f379c18d87471c0101c60908001001632fc0388de71a7a063c6dd825d1c320c6c70081e3037e07dc3ba8749019e3f646bf418f84ba386410982631caa0bdc7cc87571e121ecc12385c91c9a0e4c5d38e5080e332fc1318e5504ba386402780e91bce0c6c1678e0100e23d9405381e303ee14ec3ba81db0e061d4c323865107fe3e647238dbb0b5a060453b40cf81f2033a090c0010016063c09081a11a3600ec6278c4d0572085c7c287231e4e1e3c7db827f04f20c540d4c2e1034b3a1418641a181c604840d281a90e463e247c28de3008200f47ac8deb034235c20d4c0e301160ae47938fb71e6e0c6c17b8ddf1b2e079c7f28df3086610bc6fb85cd1bd90696071808b08f20ae404380631fcd048609081eb03c60ae410b808700c6069418d87111a4e383401d8f850e463c9c3c78f3704fe170c0d4870f0e160c7c70885cd1186381a153c42f07010696090831b01c6022c0f581e3016e0ae43888e0d00d23f94760842f1c22381c2e6871b1e6d048627082b9010e018c18d812101e20d0c0d2803b007a349c6a78cf310fe03fc6a881831f023e446a987230822207a0d2c21705723c5c13f808700c63e1439187291e4e207c3bb8f37054e06ac0fb8d4f034a361c38741218572021c0318f910e461ca440f877708160d0c7f2802b02a60484020803b007a351c6938cf303fa060c6a8887f0ac2353c6a983830e16353420e8d568243085c15c8f1704f23e443918f271f6e09fc37d834300c6021c40f840b1fca00ac0ac81531e6e1b5c39487b10eee1c94787872f06120d940d5829318a604846bb81831c1637f412f8e0f0dd20c121b2c2b91e4e3cdc0318087103e085c693874703ee07f467981a503061c3c6a883650ac2353425c8d5286870ae481e81ab0685138618d808b01c60ae403180871f221c8c40f840b1fca085c3c7827905121ca43bb874f068613843a3874c89c3038c0298f2f01450d0e7e88da2858b1cb43f8844082431d74090427d8c8e18fa090c0f903821c3c0d6809d024216341b2846106860b120c7c0010016138464e818f1b2e09f42dc46f38cee1c3213ec0b70636377c0f38df301d2019c15c825d04c60b3c6f18df504fa3b047e28df71bde171c37945b98636377c07480670572085c043806304ba0b3c6f1827d018e1d0c20581bb0e721bb47aa8d1b052609e213ec08b1a360a4c07b8891030235c20c7c18f03ca075618d8dde831f063c18d8ddf03ee0bdc13e418f8376075468d82f7031d075615c82171eca0a240ea827889c3138407480e301da03c46368cab199a06fc0f182b9010e018c0fb8771103e104c2088cd50e163342270c731063632ac0f182b91ff6323403485b918da06fc3d28743196e00ac12f8cd303c60ae40fb87751ec6200c79b85c70b92056466a8cc70e16125c2578cd1199e158427045b983c60ae410b808700c6022c3a180c70b7201c2398c2b90e620c6c3c387510f4a09746fe81e300ce1dcc6fe475181261d423c3c31b05721e1c3d2825d1ff636aa3c3c1bf20451d367cc8d688e630c6c398831b0e9a349c0f180670ea21dce3a1807f0056054a3afc66d0c791d467ec8f048e9b019c04580c708160ae43a681e303d638347608fc5085e38447048e070b9a3cdc3c687c10cca19fc1318e0e8e9b019c04580c70816013c15c8217010e018c376873f03761e5c3a182790512029c29d81db01fe40a40a94731a07a022c38880670e623fec6d187438572021c0318f1e8e631c4415c821700c606ec376471183c607a46d146ed80ce021c0458f65018e16e6144840b0f2109f67a58774831f063c15c821705263d0a0c7c25d1bc5026e1678f6480e306ec7b280a31956014c0de8c7a8003002c6f280011976026c69a811f1bfe078c0c780cb007601c20fdc0cb03df) (ReplayFast.packedGroup 6 0x21404480870b1a210c42087bf0fca203416a89a70a221adc18942d58112020c295852f0a5a2614471896b0632146c1f483eb1216278c21a834705aa185c34f458d8d461a944ee858d010a022404386270c52196435a870d0a7e1cc44d3850f101e1efc189c31312a51cc629788e30ddb0c5c4a946a38d4a277437b87310d461bb2398c54d0e051cbe3df86ec8d4b153435287028e233dcc37546ed810a021c18789528c2f185c4e546a592a61534042808901061a9418a83171216238c29c852f0a7626144d3896b086e202c3f1851b07d2278c21a866d05aa1a6a352c6fb010a021c18786a3810a02243de87bf101a1bfc36686a5130a144429589a68a9b15344f184e10c96190c32788391396277436586f70b2e216a2d2c21b050915362a685a50a3625ac323865113ba177c4e5451b8112020c28d45a58112021c3f186ed1396194c322890b13ba1bdc31486a30b491bb63f286cb0bbe27742f2885f0df6254a2f2c6490b2f165c48545df8112021c230454d8112020c420883f0fca15342dcc6550c8e194448589dd13961bdc36585a590ae165e18a89528b1b1b6c4f489330d7e254c2c6808501060bf445a82ed05de08cc089812d1216238c18c81c88b1b0b8404280870eca1ed4189454d92d6146e21c83e88a27021404480870e1a14fc2a78551134e2664499895308be0b841898ed70a25138604480870c96190c4e589dd08c31624314443788b614421ffc0630fa63d3c7848f51001e09121fec0890832207a1fdc08b01c2031a1fcc52d0a490d9606b80cb01aa35121a1c327066f0dac160cfbb00e9033e21784b1019e146c102855a854b03bc7e142a380c212844338ec9029d09fe020822f81aa01d2115c59d0c7107e629a81e083ef01041b581d59f763e12027c04f014906d634984270cf506ae0838fd482ff041c0d9411f8caa1022067c51b0369026e08681b280f311ac294854d0a3d01c60a981590956067202ac6e90c0d0116322859680170a2c10a8f408003002c00080711c4a011465f805502ea380202ac045197e056c0bd816702e239446dd8d7f01fe05547c08497095e394c726841b054634f401d80cb00ea1c8c3e5836f06d217241908e55073a391a022c15b04ba386410980451c0205e40b1816f1ca236ec6bf80ff1f02098c7298e55073e0e4c3ca8e471c9a01342d685c906420dac024c7cd0efa08ba022c25d1c32084c0318de7009235fc03c8d3d04c6011472a80551e3236ea02ac08500c603ec17b816b1ca20e7c1c98e471c9a17241908f75048d012612e8e19010a03e40b980491ca20e7c723825d1c32098c72a83930b5a015472640718002056c005817f00e2034c18d887d054901c60bf8001023e01c464e8ddf01b607dc6f74071823e05fc067800102b6002c04d807103560b0465541ab82fe033c000800b04ba098c1c783a5035608ac06681791aa106ae000815b02fe032402883a5071e002c13180cf07f63fc421a833710c2212c14480a702c64052038c1d504ba0e9c1c781ab00e205bc115409b823e05fc000815b00160d0c7f881f901920754027827f013607e21a1c17f00020d0c06d81631ba10d0e067821700c6021c0058343023e32ac6d1825d01f637f417b8393073e3edc7038e050f0a0c84026871286870004005831b066f368c0b58e0a82ff047c0bf833700010ce62d28fda866f05d4624431f863e104420d8e70863f39fc2078e7485f3177c2f286c6854b05c40ba8d76854703b47b581d100a60a9415183f9014905fe000815b023e05fc65581d50583058c7f88c8c83ab32ac0b78c7a82ff033c000800b03aa05fc6ef81f7874a05e46f8417f84ba0ae40fb8263071e0e940bf808b045605e416081bf1aa108ae6938dfd1c1e381c1498dd682ff056c1d2838f04c6019c15c8217010e3f140bf817902c63fc46e9417f9c1e381c70685c903d605fa0fbc25d057207dc0d5c25d01d2013c131838f074a06ac144827f1ec906ae15c821704f2212c3c988610efe06aa0eac00b019e0ae410b80870002056c0ea82630456377c6f78df502f2058c6f88d97072603fc6f68f810b92103c6f981e710f50b066a887a51c4508ae0058001019e056c0ea826304563fc4388422b82b60ae410b80871fe208ac1608163072637546e887351b910b06115816302f2374a115c2b91c120b046d141d581d208ac0ea81d9009e09fe0ec82cf200108ae6ef816f1ae1075612e80e9057207540fbcf0503ee1e946bd816f1bf907de679816f1a4d075615c821700c63d9414482790f261dfc0d581e30dd906ae6fe8f0b1aed068627585510af5033e00080cf1976047c0ba8dfe831f0ce419b86c682430fdc38140f78faa0da2067c00102b6033c08f8dff02c63ffa067c00b0002097470b8d7d1bca03e410a808704ba385c024826302e638ec71b839f072638a471685ad00ca0156190822f0f021c62000c00b00aa03dc0008cbf01a60682055cf110489000607b8055015602b405780c90002002c0c78e01019a34f406780db1c9e033469e80c9009e06aa067ce011bce316462d80631afe048407c81bd1c32084c02480cf0e8a1d2c3ae8f270e1e1e047ee81ad08c2084c12182450b1a08ac170831505f23154185418f81ee015405880af0002002c0c78d3d01a2393c12e839b071e0e9c70c8e471c9a395410985c90642)))) (q (q (q (ReplayFast.packedGroup 6 0x1eac43182fb0dd60b6411f85f9135e09a430082391349254e2a8857c92830244046846b0a4924ce045808d0ca30804328490b92f213644d0472f923a136449347218056054c100802b02a6022c0468651825a0762245c48b119600ac0a9812d0ca11a6e390847c8ca300ac0a9848b119618b6045808d04020762245c02b02a60564278802b02b21b8c48a802b02b2054c316848b11e60b3c18e448b89e6257c3648091063210044ad848b129601e439b8551128e19642c086f9086a215c18e871f057e1a2a245c4f312be100418e895b06321b2404582bf0916242c3288941013210e461d8d5910ae1ba4397465186321b5436480910116101c3288647129e1a6c4ab86010dee1c42485c55d12b61b2406180bd0122023421a845500fe0674089890b0e1a148c32c89470d161be438f885692171b2425985551dea251c4a286f909b2230e22d84e189c21f12245c0bd057e15744ad83190d9206ec0618091011e1c04461870d0c7a12e42aa89570dee215c03f871f033a122c21a84550d1a0fd42fc83b08917157448583ad091614f2461c55d12b60c64364808b0cb21c2c461890b1282026421c8d5b1a5215846ac490b8e021b24048808b0a6e14b42028945128e0d0426c845b0df2238e376847a9187256c06180bd086a1154345852d109e251c37c88448d3713644a281350bc918b6015815902a613cc4af86c9122a022c047820b1e320c6c4a588c309b2251435b84630c5a123c4a38ef506821c0437c8941055a23cc18c809910ae1f8c1f683eb086a10e41dd895b12ae19b434d48c38daa185c17982ef129e08a411986c311e60c6436f85f90c0217f44ad89550cde0df42f646df8d921bac43186af9046211435785b089e71b7c27986f0917b0704695405780ae029a112c2771d41088e11182250d8d201e40388190ad122de0788454916b106419385cd06e122c62e6836e910f03ec39d487f8a5a1d9243ec089082e207a098c13105e521b607680c685430a8410d8280900701a440148618b1216d2425c3e307c233ba421c689107b1c7c43441d583aa0da20b4ccf702d23382407c6410c8e0f52401c06d09811fae07780e119e90b0620782c106dd002e310800a8fcf173468447e18bd2093a3d7c81d10bd1e96323863a8f2f04340dc473b80c21cea3cac05d006d09e61598215051609e23c9c41d0b8a0daa3c8c10702b1160e18e8fc50b051e1e3fc88270f0b161c2d8478188b2133423e477f84660bb23b9c12d05dd1d9e09a82ee8ecb11ac290475d820206ca3a8c76710311d3637f87bf061d1d2e232848c8e931b2c42b47458c861c0a3a1c5af0e6b209441e473190ae1cbe38f868c8ddb1fec42f46b78a56119424746a58fea208c2d786538d6611ea327c4650925191616c86988c5b118c248461784720bca2f2c07f033916fe42b883f0c5116e6231848e8b2f13d4246454d8fee1ee228dc52d079a147a289c4f10985143e03f83b489c72024270c7f708f9100616c831c86271db437f42d58f921faa11ec3410b5d073641c885a81cb100416a89bb047a269c294854f01ca202c41f84e309c20c4c28f86bd0e1a179432c81cd13b9138e16a89bb047a269c2948702847b08f4381840101ca202c41f84e31396177c2f289dc89c710043298596847b138c37c80e510161f8c40682d51376022404187010a6a14cc29888e312d6261436683eb06820d1c4e5885f05aa26ec18c890b0a2608f435d85be89c71be4072880505aa26ec27185350a62238c4c286cd0dda216a271c0e5101620fc32c81cd13ba10042f2870288030394397880e839b0224043862681cb0214043895301ca073418743f1841a031a102c205018d039607282d51376146c381864f0b2d0fa609c82f0839b0b544dd851b01ca1eec41f84e10e05039616a89bb0a360224041808709c6269c2a7854d130a0c4c291851f00f2115c35e84730e1a196407289dd0cf6189c213883d0afe15ec3fb84cb08fa13fc45a81550232057c47181cd1a15039616a89bb110e02040448083010e19dc06387030c5e34f407283fb0afd0c4e4f183f112d615344c282d51376153c18983e90a1e1c321f4c08901061afc36786e30db626644f484cf0802218c3f083eb068e272c32287028627278c4ee8313085a19ea189c0850112021c38686bf0d9e1b8c36d899913d2133c1f487bf0802218c41d86290d6a0c4a200c6eb0c023be44e543e98112020c043886d0fce210c37583e90cfe189a1f8c2d51376153c4f184010a3e16e41f8870c8b730b544dd854f080216e428f43f18d9e1b6c1f889e888030b544dd854f0d7a1c3420085b9879a0f1c33d440185aa26ec2a786bd0e1a196422b854d130a0224043901113ba19ec3138427107a20fc2bd87f7099611ec1a085b90801153616a89bb0a9e278c232851f0a9a1b3c37186db133227a4352862d10c61f8430b83f112d51a9630089cb09ea0d64246462d8dd6132c26b848f026a22d21f8c2d51376153c1e689dd0c5a20f4432870307e219442bd89cb09961a8e30086ea8c5b177c7f089ca8c2f022404183e9086a163627a857a8a9b0b544dd854f08ca147c386842d0cf6143e316870289c70b544dd851b010a022421b850f0a22261429f845708be266437184e3097e15ec1c1848c8a37021404485290a62269c21b898485ab153438186a30a9a) (ReplayFast.packedGroup 6 0x1b0c31f870109f6123a326c12f09b217043fd864d0f621aac36a86d30f3611f423d892102320d0444a807f0c2a13c41be83b08f63136437d85c1103a0c543648891125e211443186eb0bf218042fe893b0f6224d2448c4d90df60c543648091011e22442d489cf0ca2275c42288630dd617fc32989cc912313642e0881d062a1b2437d884510c616a437585f90c0217f43af89f113be1ec616c831d03e219bc2b684350d391d7e3288091011e2794329c59d0ce61902328c6430ebd193630c84d90b821fec30b823902260bb424186c3068216f22d4c2e10449144e2d4851304721b0c17645c1862a1b2437d885e8a270244047863f0c9a273a097c6c90df6010c47886d5025e23e432888c5062e0bf444888a1120613642e088f50f62144c08984e08c9b08e42dd45138df60c5c26c85c111ea1ec43648091011a0bbc36286bf07f223fc0d3885f101a3dec28688fd0a7e144a2e0c6c910be21143e287fb10c6209437585f90b82044c17986170452241c1a386530b69170623e84830c9a0d041a387010b82241a4c2c2e1061922864788651118a0c5c17086c90df622842948c3691430c5c37d86a1186d222629486a08f630244046845708b60fe447f46518116023417e8651112104be478812f05fa2242097c7b10116023444488c5025e077a444c3170d921bec37f804711fe069c18b82e113751ffe105807f03351ec602388ff05c21b2437d8539130a2312326c091011a115c22d852511fd1136326844c880f112420342fb8116023417d47ad8dfe1db40e4479b8daa1b4449a472184ee2552226c0910116113420346b98b1216c2350c091011a153c291468b811e1a2c35081bf038235d2350c68b0116023c67581bd1a45122e4d588e485f714d410381dc853f228417e891c83df136c0c1c45b08f9060623e845b1245011e048808d0a56011a09fc6d90286134408c84a301fb1ffc23e40cd8b1209dc1dd8628808f1194292404389161c840c1802b02b2250437d815309e623b449f89b3062e0b840d3830d0f7e010c35086fe8087122c3908183005605640a984f311da0c5c49f82e1128226cc0d3830d0f7a1dac3dd879b008607240e381f1063a0afc023829f13c5011e089822905e5010e2458183005605640a984f3127e0b8439088ed062e25044d981a7061a1ef43b58047038a010c089802b02b2054c279815b011a0bcc18282330f62244439480951f0a033418d825d192d0336015808f011a0c747ea8c9b051e3262023c48b030600ac0ac815309e61c8447689411366069c0ad81f10386033402382f3063a0234182825d0f6231dc39481ee808f03343908183005605640a984f311da070c245893f05c204fc18b89411366069c18687b90f5a0bec3de880d0fee1efc44486fb01220204047808d030226646168c99193a0ae410b8135131e116c24086b901fa1434192804703ce105c79249e3859e24424ccc0cd030600ac0a9815b00763e1439487b106091d364fc89c7018602f4045808d12e211543a649558df6023c046831118963a12461c27706221894429c83f0f751eae42988568e9b10e404c8d1c8d47215c41385ae8d17022c047808d1a2e37740e18d6e868720fc31242ff882a0d0a0e6c1cd0c49060e3d58721091600ac0ac818311921b5438086c90116023c156895511890ab646482e10df60244047802d011a0c5411286ff11ca1efc31f859d061a16141278ead0002250428488d6844b1bec18a82248307122c015815302b20ab478c818103060c7416c831d057e250418b86c90df60244047868b05fe248c4d782e10daa04d448582cf11fe278c422804510c61a8c4d242ff82b604d40d3808b011a269c493872f1bc2327c68f81f500760bfa345c941062e1bec39b85510cb2160421a868b127626bc17089988d17215c38f868a855b00ac0ac848b0f56250438088c3055a1d3418b86c90df6024404786ff044a0bbc3df86c3061a18fc4d5c1a713551d364618941062e1b2437d86ff0f7e0c340d38fce855b00ac0ac89410e02024404782ad0c7e1b0c17742ad81161c0404782ad062e1b2437d89e9124623c449b81a704ee1d324f4c3170d921bec17089e9186f25ac47f49e9862e1b2437d896b13c71b2437d822513552506048808d12811d7e048808f0ebd255616782ac928311ac2aa852691870b7c17747ab8056054c3d584f102b11eae015815912821b24390848b0df6054c09f88c30b72255449188d705c21b5418b89e3121617947ea831b0c2e0bcc4d28229108a1b7c3d585f905f608fc13549e38416254a4aac02b1186054c4aa820b0bc925560158159118616e4390848b02a6056c045808d12aa3f544f181a713d224743978d731a3e327c08e80cb05ff0bfc7c28ba78f661caa4f4c02b02b216e44f189a785c2269a4f1c8c911b6234426c89dd8daa0b8436486fb05e6185c38182290466237c4628315044a1b7c47286010c8623a24aac8c3005617940a948c3805605644a087210916054c09f8f190302254c4aa813502261b2437d831d11861cbc17089cb130a236a4e5c6c90df613644c288d093771efc18648c38d921bec4dd88c9123a0c5c46149bb8d921bec17089a711a2116c23e87fb10be0c5416788c4934f1b244ccc6fb130b0c5c4b5c1a70349255636486fb1246235c17086d5062e04d418e890b108a)) (q (ReplayFast.packedGroup 6 0x1ecc38c415d811602340ae88c90c9a06020cbc7af0ad106060ae88c9124e23c418a86fb0116023448e86cd1dba24840c081df02261bb43c04181924e24842a0891d08b61b34380853b12323bb4048808f0d7618fc758893682bb249c05e802b003a02340dd81a702ba139c279891d112a083c09e81f3023235b20aec9270a0a23c418a86fb018602342ad89211ef615044068c5110bd04be04a893f01f71b6c27e86f0812b010c097818103de03ec4648927032e02544448922812b247444283150d921bec0458081011e02340d3845b0dfe216c3b68805107210dc2868095123202641dc8d1719fe07240e38275023a045c38b815c812b105c0d38885062a022c040808f011a0694299893b080e24dc13b83bd1a2e364c4aa8095012e07b435a82e505c61894389865d0e710696299844c832f011c49181a70a620c5436486fb0dfe1db43df8703032e069449b8277061d069618a86c90df61f1441281a70122022c047808d008a190c323892f1276246430080990f0a348430a8934832f069c18a822905da0bcc16f811312aa0a4c0e440fb825e060402181ef01f6069402386c905fa06a44d08197114d06a618a86fb034e06a20d2c04311b60bf4446819789ee082c09a81968347082c18e40fb825e22440978181008607bc0d2851301f626fc0d1901112c9068e4be8091011e26fc02289b7011600bc00e802d07be02641a385c106c2341c32182f7138634c4300824f0c2a352a07dc12f030207bc0d28513062a1b2437d80fb0dfe1efc4c281a70d4225e207dc12f030207bc0d283150d921bec07d86ff0f7e2614350848a81f704bc0c0804303de069428986d5062a1b2437d8091011e011420385c10c86211443180fb12da25a430086eb099613743ff889c81f71b2418a86fb0dfe1efc017801d0122023c022840706c226140d386a101320c5436486fb108a218c42f87e50122023c02280430116020404689af134a0d1c3af8d3b1a0e0fb46a38d1909ba133c13880fb081a10ec0d1873a8b830244047808d0c7a18fc36085250cda1cba203c0910116101a289c0910116236c4688513119a224447284078c8e101a289c2e10d92144c11288e48a270c5436486fb0f8a209442f87fb0122023c02288df068e1c0c32188e90c023b142d782290d660bcc0898480834b0b8409786c9044a04bc0c0804303de144c29985290e020b8436a83150d921bec2e0872f0ca206922e0c091011e234446b88e508b61702397c2e1062a1b2437d872f034b122c0d2472f8daa1b24048808b011e00b404680450c7e16142ce824f00021cbc04c87c51d5a159c412850912f226bc4d286010edf0d1c2d7472f92c23ab422d89628acf33fc17b8d148a271c0417086d5062a1b2437d8091011e236c4be85130a5a268422d81a70ace26fc2e0c63f0b0a3ab22b3c2e1062a1c82289c97d05c20c5436486fb12ca144c11289be8a271c04048808f008a18fc32889b70d86270c1a382ed0c0208a476241ef92660bec0f78926855b1dbc14fc7fb08f508f63fd876e83df0bf44554181825e010c045808d047a06040f7829f055a14e410081dc855b04bc11e8043030207bc14f8047062a1b2437d88d710be20743b381350d8a1afc156851303e215a429f854109f6130c46a42ad899601fc0cc429f8f360bf444641ef808606040f789330ace0a7c26c81f10b821fec40e85690a7e0244045808d05fa1cbc0ef852302260ab2397c53b0a5e074c44e88a70c2e116c457834708f5159e49983150d921bec045808d03ba0764297811310be0a7c3fd84d905fa0ab623e845b114d07be021818111a213642e087fb103a07bc15681f10a270b8436a83150d921bec048808f063a0894472804511be211443186eb0c020b6447442ad89b2024404685690a7e148c46b845b08fa044c4ee41ef91a213642e0881d0ff60b8436a83150d921bec38081ef0a5a233442288630dd617e415681f10ada10d421c88e905b21a7a156c5f90d920c7416c822511d2144c30088de83df1c04468855d0122022c46b853d08b611ec1a08405086a159c2a082ad11a906062ae83150d921bec045808d11921e6c397891d10be1fec40e81ef112a08040ee81d90a5e044c0c041ef811602340f781f103ba076429787b083df0244045856d0ad214fc450853b0a5e2464491845b03de11ec1f383e102be342a450c091011602340ef85230f63044c0f789228f37022c046864d8a720c3609c81de847b04bc18a86c90df6010c326823d123a1bfc42d80470eda201449181a71ef62484231830d0f3606ec2ae80bd011a225410781f3038a057c6c8479b88c6022c04684e91a3e026477a8918861b132c26f88951dea246404c81c9038e044c0f88196847b19340dd855d025e0c5436486fb05c21e6c42288630f6208f43af84d312ea25044e5890a847b010c097864d0f621b2418a86fb0f36211443187c5104a1bfc3df82e10122023c023830d034e1d7c26584d31322118c37184c3098a1c2c1be86410c7a26a42c287010bfa08f4246475f8daa1bac30085fd0ebd1ec636483150df61bfc3df82e103761ec402385a909160c323d8c22513111e6e17086c905fa1e6c3d888a10b522622450c2fd112222ec09a861691231b242d447b1862a26044e7804704ee26940d389548f3702440478045130222bc3b381350d8a) (ReplayFast.packedGroup 6 0x59c6b5478389a2135426b8bc68ebf1d7c4bd84d312e51d7e26c84cf13251d3606280bf00da019c014801b0c32186c1b0845507590ee62e683b88e8714dc249473988b611ea397c7af0ad9070e28e81b6837b070c0de8d1e8e4307b42508148889f172415a80d907fe0dc40088017089d1c6e036806b0dca17ca38bc21304851c4e03680690d821aec26446f18d8a1afc26446ef842e21ea36ec2b91e6d1b6e0b281e503f91a8666683e518dd1a5e3e88f4f1d8e3d4400681488beb1b0435d84c48be317d435d85f08d1707a4443466d8dc618b232ec65d18f231940df8c768cbb197463481c1192d19760e181bd18cd0cde00b8007066d194e0208f8506961f2439246518a5a1c0a2dac06900ce16d2326c139041d192e39187cb06d1191622c847a83ef0c840fb462d80da01a423184c48b8305ac64045b58a2616d40b785bb82c631d22dac0690a26019c2b3cc8102be31e2289c17502e2059c6b1414f84961d540a744fd80da01ac0348dcd05ee38ba279c06900ce13cc6478163195913ce0ba81671b49139e036806b0b2a17ca024c2130091122e39487d11f3a0da2240c6350c6e17b2227c2b510f511360b38f1488771c6c12244098d821b1411344078a5e07821f6c21307730af4122433d887a0c3e44087ec861b0cbc1ea41af8a0e06ba180c06103da1cfa171c33d0d8d081628e84c680f31b5459386d500f20c5c1028535153908161728079062e08142a884eb0af6200c74b420585f623a203cc2e50e6e154436882e3060227944f08c230cee01e41028ac480f31b44180807918061ab435386c912d50c06172873705c601e435686a70d9219cc603830112d62b22180c7370cf219cc4f689f10aa2081629a82051ee10b8e03c82e50e6e19642a886d10daa1b245ae893b12722d3433c82e3165e14cc063820d089e15fa03cc52905ca1b3c350846b0aa21d9439b8079085a13ac2a889530986200c102817e85cb1b4c36a8b4685c71a9c35483bb053b215c41f8622852f20fc405429380d2055401580c684eb1be417081a71da9010e04c8319008509c633781ef8dc21c320e3c6d10dd506ee1d88783076903ee2c485ae815714d42bf404b8632012a045c70103ba076c02980a68097026442b87e307d9011e2c487430c4501161a8835d006d010e0e58edb0901007e00f8fcc805f022c04782cf003b08cc15440018086000448a88f31dde257c36486d5003a256c17e8899005e253c3008047128a0114375886300960bcc31682291196025618c86de808f180402381350ece251c17986c50df208a431688cb06321b7c76284cb06821242025c7f5022604b44658319108a1ac423e4045899613643ff894a805f1b24048808f008a08e430b895705da044c09681350dee1b1436188cb128a0c643e287f70c32024404685bd0b760d0438084810a4a116c4a3402d815601d200ec61b00023bbc4af86c9122a23cc016801d049e07bc21a82fd080222640f8820104161944465894b12ae0c6433786e10dee211438688190a7e15aa00ec61b00023bbc4af891505b209ac03f82fd1131000600080fb00020bec0258095122223b400e8533005e1a844d9402f92220c5417d88ed05c2069c017872113e900be2998406803b010c048808b011e00b404689710132007413b89f5111226cc0d385670ca6093a00ec08b011e023468b81a7111226ca000c04b05c20254048808f1dde24440008047136600744b8802f13ea09dc1dd8c59044900be04a8eef00960b84000801d008e26cc488808b011a00bc32688ec805f069c328874c803b02440458537003a27d432383550811007629b80471366244418a808b011a09dc4aa81a7061a23b2000c0951dde244418a804b05c21bec4c786cd00020074017827083531b5c2c58eac805f024404786470c7e16142ce8ead0dae27aa00ec091011a115c22d83f91365000606180bd0002115430d80951dde24440258001018602f422a865113ea09dc4b8898f0d9a0c5417086fb003a00bc0d482bf1d4906a634c864b13b60d1c2c4830b0b6a20943dc402f84ee0c5437d865904ea0a7404c88ed0e160c2c0d487bb136620fc754401d812a007432889f4803b02544b8898f1222012c045802f003a023c13b81bb0c8a192c34b89db06c20d1c72182971a7506ee021808b011e00b434981bb052e341417b8d2f0cde093a0ddc0910116023c69c8e4501320eec47689b30e1606a2000c043012a012c7778911138e0b840e38001037627e213ac6cd1d4506ee30d82d9131e1b3434f864304e100064b8898f0d9a0244045802f003a023c04684390b5227d4000804513b60d841a381ba838f25c44c786cd05c20244017801d011e00b4127861503de27e421c81c706c20114138c22513e907be16c866f0d39071e048808b011e071c1a389db008a27d413b8d3f07ca393a0e3c08b011e3524724828f052639741288e1e8377069417b8e2a83530244046852f0a4506960d28d0d07c2341a0d2c3e307ca37120c0c6dd0ddd057668882f71a6d04be21c8f608097025437d8091011a24fc4788315025e249c0ae8923008e2474366885f0ff62504490804b0f0214fc089852701031b14177404b8df60c54366885f0ff62214048808b010202342668459032e07c423d847d0096044c0ec88c903e6045c0e181bd0d16346c18082750646))) (q (q (ReplayFast.packedGroup 6 0x36bc0338c851dde27140628113007a066403b87230e4a1cb43e587c90fe219346db826b04d2331c1cb8dad06421e4c6dc8693138222dc3008e20998f3bbc4e2806b00d236dc0338c8500da36bc6d980d7081e11043008cc1847226d2326c17100d2019c089819909f625ec0358c85007a01b46d786150c320e8c1ce89b9136a36cc6d68367068e0cf20b8c06900d63bbc4e284971152135c6da8503115201a4033806b190a02fc0b881751aca19346ce469b8d361baa65fc4a103a9267e235899e99770d041d64cb7892e1d7c4c684cd1389235615b88d491a30bdc468431f8a7e0c7a08fc0a1023d0f1e29683c6836314bc0d8474b8a561d2a0d4c6f70351216636581968d2f018479c440580c21a5a201c4050e02100a245c5cd1e0e0ee20eac16109163b1c42c8015000a0752656c6cb108932ae1be84f107651abe36586ae98f314a463c4c9f8232138264ec6d309ae1baa64dc737084e031c078831c993303a40634c9781de3da2646c6fb062e211263ec671018d31ee22d811908fa3b6c4664c798a9e15fa63bc4270e1931d614382ae98df1af435f811092f325e40ec4c698bce1b1a633c203063930b6236833e853709dc14d47f38dca1fca52ac09118cd06c60d88a548f5f1ebc0b8815f19212f765ee8c2d17e5319e197803698c30524006881e863f105c18f468b89421a2a62fc8390c49316e08586c6825304a401b4c5985ce0ba401b4c55825a0bca039c06500e5314e08181050d8d047e29d811e98a314bc28f4a5588e61482523ca47099e137452a4c4f803600a4033806d06c20ec25dacbb5099e137452e4bad89ae2942523ca4709ae2eb2579caf3099e13745084af395e6135c5074bb5976a135c5274c4d86ea0eca625cb011612134450d49e593ca2082624c1530989076e3c881da9877162431149df885a277a61bc449075930b61dd8b9897b7116c22c8bda9847112427589f0983327d417649e588be1c7239cc9e50e71300e2fd865b05212ff653584d717bd0a5e14b8e9a9683134c5a04b8385fa292a5a0c4df14b12ce62698bb0956b1b9436388858b3e22122f9c5a1049a17ca522c35309251dee3f8877a93f3134c26c8af28b7313942dc49f5846208dc01b45e589e217924f8c37d0755275e03f83b0852b156438642918d960a44422885b126e213c41c86890516275a148c295109e208c41d86b90522275a44ac6cb0dee22524f6c2db08a61a724f5c6eb1d4e1ae24f4c4dd099e295a4f2c91510c102ee05d882093c71cf4409854693bf02447cf46118c221bd24eec4cd1281201e26a88071d1d25d622f897493b710e4397473584520bb214ac5890d120a3414a873513af162431248018dee3b0c07d45238df21bdc5fe434390ae16241a143c78aae0f1c29144a382861b6422f85411ef6200425149cf8ab20de4260444b8886112a4e6c06d2069225644a87c49397063c1c049c78d9624da4e1c3470e7224542db49bf868e0a7a4ddc8b7076526de17e8a50936711b449949af847216f24d5c42107b126a63fb89a5934a11f24c8ceaf1321269608982ee86bb0d742de49a1808a16f24ccc70f0f8e0d2a4c7c701131d264622d850c931f076c0ef80e1014d262636a86d1167126060348067033125f6033806b04d525e63c8819292eb150475849718da61b545a0495f865e0f5a288c19f0a21221e37c895e90131b844434801900220224b6c153099125ae75386ea92d3132c388c6c90e210a7e07d829f1051259622d845917b910de1a3843692c716ac7564961868e238a4afc45b11c5256e03f83b292af20d43e94945928a20a24aac4350e5d238e36688e292a71b941be84be86771c3432c862285c70cec171494f899e13645ef4895904a22524a5c42d018d251e2fe81c6928b1fec24146ed8dda120a4a0c3470c8924fe37285ec9277133c55a49378dee162449acec30b610a7637b8589053924ce37186c6925f17e437549278ad23b443754923907e118248ec029123924862368036923b03141ee49198dca12fa48ac7fb1051242e37085f6920f11bc01b49038bfe071a47fc6010d1123f62c385fb0d451fce23786c6886f116c21b87f308f523d61be88a091e71364241432b8656066a39ac7350b6123c643186ea8b7f1b2c2df48ed8c2a17c2474c21d050d239643286ea91bf134c52245bf8dee16242df433d81ae0cf246dc0ff1f4d03f636980fc91af035c06f448b81ae122a461c3151185235606e8fb88583035c16042a383da0a8a468c2b51f19233618b8ee0916300f475e41af83d606ba438c41d116104fe22c813e90df036c4384867882a21ba3a3c06510cd05b60b68746919714c42cb48c98bf61e12462c5cd066d22f630d83ae8157081c05546139dce15b20c0c613030122ee27884c080e701cc001801103a922be17b8892914f1b0c2f9480f901e18ea195c1570656067221dc42d0c6a19ea19bc33708752286371846b0aaa12fa252c5550ec903f622c84a5099e03f244ec6010bfe2e0a44cc6010bfe306244ac34710c112962678459094906f60de88bd1bc12246298848e82e705cc63a488d94f229041a38a5081bf1594220404f81be013a444c4650a41221e3638331110b168401b488189b21b7a405c21d05091ffe0ba80d31f091f9602685ad06951ee62f686e502b11ece10c824e8f631a1475b47af98fa) (ReplayFast.packedGroup 6 0x3ec410883906761c34264829f0066054a19dc53f0aaa02ec531429f8c3e28ec4d08a6b0cb219e461d83d70776298c2aa851e843726845358a3b04ea29241a38d2b14e21b84360821b08d6298c14f84f914de16241dd80fb0176208429f8839067513e61be867309df185449f429f8bf218042778a728437115c4d08a6b147609d45248347043629bc28c84f9053d146626589e90c2229ca27ccd2b14e22684535860108133bbc539421b94ae1b0413a8a490dc219cc324870d142a13e428c8641145e0a0475586fb062a086c2048ef70bf229cc36989e90e2113e637086730e1a19242fb855b08560a04320427589f2119453184630d82115c51d89a114d622ac07e8081027604e47498a030bee29bc1dd82750cb230ec420880d1d36069c5174275934229ac36085f714de16245018a6314ae115c36586e10e1a14fc51086d904ea28ba2fbc6e10ce61c342ad842f085617dc10e864089f322ac07e84f9069e0d6c62c880902560bba41dc6730bd913e637084f90b420b9c36344f98e02123424984f902561c0424988ab01fa20ec09d8036907726846958a731a5a19245378701091a167c4d08a6b1a5629c430084cb0dc20ddc272833f14ae0edc36986eb10c620ec61d86591f6534b63808493091a29ac09c8a15099629c450183191a5a13e45394d2d8c02288451786d5046934ae30782710cde22ac07e82d90d3a0a9420049a18c1a165445580fd134118be219842b045517be37086730bdd102636086bd0bde18bc2044d2981aa1a1466a41dd8e0207724afc95f1f112afe3008abe9a4f14ac3814d238da6150476940bb88b616241a385af077602ea348c6910875348629c84929a3f023c64b4d1d97de29fc2688bd29a3717246634d19883a231268bc0cb00e9345629b84949003180440041bf99ee35cc0df8d789a2333bc6748cf1091710741098321091532460b1817502f23242186c42b0619257e7c582c2912313d444845bb8842257a0b7c16f03e2144c2dd4d0d8b6a222a683c087010a345a682cced19ce3c0c6754cd585660b2a668c10702a9333e2148335070133362e383ed0f1a20dc30140498b9201241b54cc787fe0dac660c011002e21ea2e9c5fd0ba532b61e683f88a5314a42a785209937082c2a88c9b0b0132ae09a82f2989715042b44af3881a10fa507cc59006e0494177493580fe32aa36fc6010d961b7c35486a71269271609a84fb0921268677c823905d20b9c4d049bd937a285426c8a0e93832c0458884db143526f626f84dd15ed26e65798c4a936b0c5442b499f862a32b24c9c61504d9143676b850c86871b2c1a1497b81ba3efa4a4c05f1f1d1f961f087e4925f0bdc7db49258836048a480c49d024523b607580671f85239620a832706d1070e08381c291b307b46c648a98636064a444c52b11111c6e1aa83ac8d271ca47c2465380da01ac476464d883a084c245462d834e3dea2fac4fb0d6d139e30f867a82e308a415f826481fb3bbc4e280fd132601b4034892505fa22a427381710d8a3b7a0b8c4e71dde271407e8993124a0bf44548171137206344e085ff0da21b2403680691df21dfc1768773136a240411488d911920c6441386df10ae132c37c899f0989139e07e86e3132511fe18c8ec283831b8c036806908d607021cbc4e50c5907062aa84c8831b01ac03382d90c3609aa0b8c06b00ce05c44e0860f05b209aa0b8c6151dde271407e89930dca01b4035806900ce1c6c27382690b3a17d44da8229137a132c49286010daa27aa07ec92500d6019c07e818d04d208e44da826b057e05c44dc806d0be2196477789c50da60bdc16c89c10c0223fc7188851093a23920c6c65302e30704492818d00d6019c0b882688383063477789c500d6019c2fe81c086cf08e4134418d924a063407e8143115217e477789c50da6125c035806704ca315417982cf11b204d44a4890106321d7c11ac6fb0e2106362fc8171845203f477789c50da60bdc11c89b50b0e16c44108827105a21a42e9849d128d03f677789c506ce03f411a8171072e0634492894905ea1bec30b82f3136a08a423f85f90c9a194e30a89b88c9b08d40b88eef138a1b4c36485cb0f0a208427d871d08b225ea23fc06b00ce0c6c1354397846a132c77789c50da601a40338193022604d44bd845908fa1fec4358397080227021cbceef138a01ac03386eb0bf218040e0ccc104d103f611a8eef138a01a403381c10326044c07e41c1817e01b40348025003606341008d6705e623640d982331b2a028c0e08d0881fb04d407e897a846b3bbc4e2823506cf22a417e8924846b3bbc4e286d3092e01ac03480670336066408981ff12f61d7c22c847d0ff621ac18d892f04d507fe0348067026a06620b8c4971dde2714035806902e219346b281ff1b6a04d43af41ff80d601a43268d6502e2056c0368daf00ce321427d818d12f6367422c80d31f221cb43f881ff0c2a18641d1839d137226d46d98dad06ce0d1c43941ff80d2019c0358c8501a63e4439687f10e521ddc39187cb099601b46d78eef138a36dc1358269072e0ebc6d98341081e110421e847f0bfe18043fc8f49136a1f8c11a83eb120202640ff439780d2019c0358c851f221c8c3e5806d1b5e3bbc4e280c5072e36b419087931b721a4c4e088b70c020f7c329464d80d601a40b8815b00da)) (q (ReplayFast.packedGroup 6 0x125c6aa849d0fcb0ea467b42d5864228bc149804919da03743428d57085a33cc57982d50fc9355e0738067018d252e06b80748093015467b839f19de0c84207825d19ce16b4026804910cf095c674429380aa33dc1cf8cef064233f469e867f19da09744334055945e039c0338293064e33cc4a5840f19fa171402a836f092e12746aacce1030a055a02ac67f0b8a0152149c29319fa17143c9867f00ab1f4c41a80548527039c2078d5506d2125c24e849919c233e40c284330525355651780e700ce031c7a787ed081e10cc67c855f0a860c6c676454381ba1a14220430d99ee0e7c677428d883a21347a4836f051a33cc2a1830d19f1219e2e285ad0f26255c30147db864e219c3ed8f4f0f251bbe04386ee9aa7021c0448ceb19e6108479e4d4b874e33ec34085cd083a0e9467b86e90c0e20c43e58f271a95353e1d38cf491ab35343d188d49a9b173420e8f4f1ec6352e1b58d49802e0ee23f7c0dd057a34622ddccef07de16ea393c415081e33cc67a809111d908461088217050e33aa1a2c681145e0ad41a28413083e33d467c87ef000e23b43938c648fdf1a042e382b51d9a0912332c2b500c621ec1648211042e0a241408cea847f1a042e380b7056a33d469e8cf100da10a419a87ef047e3cf467586dd0f1a1fc43e0897b0cca0f7c30f83d68fdf0cd42148681098e0f741ef861f087e0d1440a87ee847f0afc2fc823f1a92338c0f18ce501ce09aa6a4c51d19f207b40f38ce119ca041c6a3c20303651f3e3e08668805b33d42e182b5005a1f3c6a2c4130822350e67e8d3f8e1633e269ac0f31d8100b6001800f00591f8e4688ce08ccf3e44632430d881e199c42387d71e9e1fa41b5897b06420f7c1868cee8ccf0adc341840f0cd10ca61048152861b10ac048830d0a3a338c0f181e919ca33840348d3d19f6031c0738d3518c90a3600882b70d06037420780650e823e843e08667064e0c84194801101ba103c0328c3118660fac3ef87e31072215c314828d059134f646a85c5056e1a0c2078d3b8f3e1f5c3344d3999da0adc34180dd1a6a33ec61c8d378fa61cac7d687929a6b0adc06e8d1919d21a0c12a8ce7007e1c9e39380749a6328bc33f868119ea21746764d2f8826035c34182c51f2134b6748883b11d132be7de84c896ef1bdc5bb44b793fe280c26c8a08895b137426f8bc0894f12b425386c6896312c425b8ef08b83170465781671b4d17060bd85c08ba7161c2e94d2b81a63d724e0c7b304d926f64de89c096ef1be437d8b7698eb05d40b38d9e87cb31d46c483e519e931d61f383e119e50c3e06b830f15e5037e20780de8acf104c2b34af387c22bca2b3c0d708823e547c245138e76101400a836889c7116c271850a82df144c0b7856698bf1b240cb456d887215b261dc459099e11f25e1c159032506fe22d811908f906f60de81be94db0c5439743138626233214ec6cb0539298e33d873694af1afc36185ec945f00bc0004799853609dc62f879893431b0c2de493f859e0002453c6bf114d16b667385ad19dd0d0e32c834290771b842ce883a926f11ac29348f182c632a2455c23318a9049e093815109d206621fcc03308e206cc1fc40fb92d603ea420c5551fbd1eae36485ff0f55202632c870c9003158c0f381fc8f6f29cc21c8a428ba323242e88229047e09923b6c5fd14f91d26789814a8d5b0e4426446a38ab21322317c51d0ab515f6103857c8c233c342d745f79f7601da2dfc5870d4514663af899c8a132f0c26f8a4c89f3136426e8a6c8813136426e8a708677054c188c031049d0a7e5e685fd17a1075e26e8a5883030cec0c08a208393314c01b41818302072453786730456167431d826f134229ac36586e1115603f438687030c5e14540638a63145e1be417082d7063a080c50183171d41072614f8a15145e0c444d08a6b0b121bdc30f8d2b14e218040c086cb0812209c2d8822905da0bcc17381130e0631d404981d700a61bfc50182d10eda07240d3852b14c510264d0874914d50c464d08a6b0b121bdc6958a710c0206043658a2f062e280c3818eb3144214e42978a3b0daa0b845248a63068e116c78680fa853f0a7c18a8a2e853f268453585890dee34ac53886010d960a7c49b885b04521ed451782770b7e1024388831105be0bb2188c4cb0f6a0d0438e831108ee1424524874b14c51026356830a853f26845358d2b14e209d6365880084371d741fc4181945e086c32a8a150c8e29bc13b831503020a7c1a08d2b14e226845358eb914e6180407d88210f6a0c2c1708a208303086c32a8a150c8e29bc6958a71134229ac265818114e6180413a822905da288451782df0daa0c5413b86eb10c61edc185429b862a0a6a19dc18114e50a7e3088a730c2a26845358d2b14e2180410d864714de162432a87010d961b8445580fd14421b5414f82290d7227ac410833b05de10241be83770a3227d40958a4888130ec41d5807d20250cee53786f7142a1b1416f848d0e3a28bc2d28a4908ee09dc725429f942a29bc17982ed145e040c36282e704ee12341428a491cb227a41be8c4884eb26845358d2b14e2180410d864714de27ac36a8a20843710244d08a6b147609d452483471a5629c4300821b14ae146436986a511e1086e1be821b14de167427c421b843626845358a3b04ea29241a387010dc2) (ReplayFast.packedGroup 6 0xda23c8c16519ed1ba67c887230e9e3e6206dc0d701b61ba23bec38d19e1088e11182868e2f036406a86e999ca004c63246db99f6198e67e8461856e1182304c25519cd181e0b38c648c0b1264492854910261f422fbc16719c116b6250836e8603107c12d825719f633b415b868101b230e418044618d020b2a1f7c06d07d728bc06343a5857a102c33443458b8a17dc1b7430d88620e0216ac0b9015e01ac517832705aa170c748824f0f6633ac0188ce7056600fc67680750e461f2c1b4849702b23384250821f1d8233e216ac0af061a0b54676430d86c617e41598d2d19d50b561288d6519cd0b260768fe48527103c01f894b0e5a1fc439588350e461f5c3e580d7052633f433f85c50f2610fc3018f4906420fac3ef88390cc619a415d8460852700fc4a587230f9610b42198cf319f23d244728499094233dc67085c3007e252c39487770676061c672828d81ae0a4a123c43504b6096412a85d918ca33b41b28ce7007e0374678894b0e461ca43c78777048e0a342198ce519f20a4e0ba8800848f33b433d861f04f208b67488cea81bb00fc2ec8435070e0374677861f12961c8c3c787c304f233ac21d8cf307ca103419183c0829f19fc3418cfb01cf096467640dd886219ea02ac25704b633b469e8cfa809333cc00cc32706d5004e116805519ee004c1c98cf08027015467b8cd119f20e7c677814f19d2006467d8a2f01ce019c2e4832108360dac7a787ed002633847f28c97085a33d4679804919da03743428af2802733a400c8cfb0b92015467b839f19de0c846688cf908360dac3e98f090fa23b1c17b824700262362129cf3d19d501560a7805519ea28bc0338c9680ab053c00c8cfb145e039c0338055206a33c20a7c14f073e33dc00c8cfb07360e2467a805519e1053e00c8cfb19d233f42e382bd05920a4c67b825304ba33b4374860710623c9c3eb8245029e084430f83448527006467d83a5072633d41498cf0859333bc00c8cfb19d2171c33f868119ea33b412e8ce70b5a0fb43c687d5106e0b2467b8cd119f20e3c20f8cf10642219a164c6e90c09094e67385ad199900661ca8cf1045a098c1308ce919ce084c00c8ced056a1c5c3c687d50e4e355409183a119dd08b6073806704a6095c12d8ce719da33ec517822d018e33c4164842719ea0b5402a830c859328bc0338cfd052617143408cf5054a0e942108cf919ee33cc374849911ca255c303422d80ce039c51780c7084633d42188cfd0cfe10bc67c840b063633b406e81ab0dd2157c22087ed1066182412983890b5908861c58cf483570e4c67b40f7945e17242e38cf1206a33f200ccce719d2018c17b8ce103563f540c2826719c603d40ab83a11eae0e9c042849719de33c467a804d081e0c8407b8018829f037467a80af0192019c36e824919d6023c17b8ce11e7a11742118cfd1a9633c2006c00d001e053a10ac0870bd233c403285d919f6032406080bd042a319407580e703f233d46728ced081e1a14159828b05920b1c0f387a919f21fc40c480df19ed085610a82290bd233c42ec8cfb0b860324060803f00ea0bfc39187250e5633cc3c782210efa1e9c67682b3051609e411682c70c3e16b4342832f19ea0fbc1eb422181e233d4110840f082633c42f48cfc844303b467280f119ea032401f85c3010e088467882c1092e1b6c15d8cfd0bc2179c3c88ce110eb128469f479182b2042462d46db80be21d43c8881e844303b467280f119ea00fc4a585c304521c8c395872d1e4e20d43f8822119d217a42ee8cfd19f619fc30188d70b5a129e1c28cf68443085415c8244843f03a463280ed19ca03c467a80c91afa33a410f8d7f049d087e06480e918ca03b46728d7d19d20884678821f049d08860768ce501d231940b081e5010e017c0788cf5019207542508f8919f21c8c40f82bb1acd087e06480e918ca03c467a80ed19ca35f4674821f044200d40b080c10702129c67b8f890aca1ca43bb86da9aff1034207841119e633c467c84b1199d35f60f282b9089935ee0ad81611af3054c670495f85660a2c4af4d63892e12846b14d7783da07ac0f38ce119c633940d5828d18c9199e03e80c90ccd35d63e58e991d2233c46b9c5c306dd35c62088f969adf11346744d6d8c3e0a1a3aac015002e05243aa824498c31f443e98ec71e12052400982448ea71fb43f4875318c132661ca819119e107e60338c98838707e40e14d45856a0ae46768fb519d51e566a287ea86630cc43ca486786d617244334cd180ce039c1c983a519e233d41d48cfb145e3b04149418983ca078c6708ce3031212ac668419181b60194206808904c633b46ac81910fda3d440f381e503c633e46708ce3020e35a406f8d6b99ee06247c04d698d06359e3858cfc83233d3c4728497032207943c8c1e30f2106466ac80650112103406d881f0fd20ea406d840d19ee359c0c84d59856a35626b3c3a110950a360328ced01ba00fc03a87230f960a3467482b50fde33f4219842d19f233cc43e88e503da07ac24b879199c21e44671428d99da037401f80750e5a1fc439187cb051a170c69c8cfd086610b467c8cf311ca128424c8ce119ee061c19d428d881603747a48cf3085a33f4341828d0881359601f82fe9ac705646704d5b882633f2393c41b0e4e33e26acc25b19d1355e1318cec9aab))))) (q (q (q (ReplayFast.packedGroup 6 0xaec6748063010a0854018873f102a1bbc3358d6d19d50b761088cf103ea33cc0d78cfd057633a40838ce3010a042410a85c30b8e333c67d84af1d9e0e1c1c6839519ee33e46778cf50fd23192108c1af19fa00ac01280d5018e032415d8ce9020e338c10a85cd083a08420fac1af19fa00ac01280d5018e032415d8ce9020e338c10a841903ea33c42e68211842233940f18cc6842303240098d1918c907d60d78cfd0832035415d8ce90216042410a803303ea0e042e186e10d8e16742ea8cfb1a6219a44238f63042209120fac1af19fa1064015802501aa031c06482bb19d2018c0838ce3010a042410a84971d9e33e40f585070e7a204c2a541af8056009406a80c701920aec6748063020e338c042810b0212085401980310e0e1c2c3638cf903d606bc679841710fa141c39e87410f3e204c3ee854b092e07d41438ceb0dde170c33d867d05ba0b2c67641f58c3e16741e1830d064e33c20d7c6330fb5035615d8ce901aa205c675840b00c6041c6718085042a06bc678842f085210c467c8cf319fa07ac28383fd0c421d0439187dd0a8d06be15d8ce901aa205c67582170816018c0838ce3010a085407a8c31186607d467e8433085a33e467981eb0e7a3d4443d8f311e9e172c2e781af11ca0c1c184849e83eb085c205810719c608541dc85cd0f1a1bbc3ea81eb187233e4193842b19e5035615d81070216036c1258cf5084a108429381f518ca03540698ced10630c6c67241f599c6036c67a842119e6109467c8507084633f400981d903ea0e9c2f841f58026339467480db19ea108c67885cd157207d42228bf6902f102c15d8ce9020e338c10a881703d6078c67c8ce5086610bc0098cfd19e22314632481788160aec6748063020e338c04282150e7e3d443a08f091e9e1f7440b8cfd106210a467885cd1a9230e6205836a9063041c6718085042a102c15d8ce900c61d043ee881700620a1c6798cfd0816021410a80630e821f747a88f5f1e9e187c2a3850719f210bc67885cd0031151e20583c3064e0c8c6788cef07120e1463285471f21205e2058031086210cc2168cf119f233cc283832718711f6e1ee83d70a5a1482382c6330e0a1b1a125c0250056032406d80c7084e33d20c5c18b04951f660848107083e107420c8cf919e233cc7678cce8f9b00cc012802b0816104c1eb844b19e91c5620e805518ca34e412c87150b8a33ea15dc10b021200c412782bb19e2178e2f185eb0d8d0aee08581090062093c2f08cfd0b86041c671821506c60aec06c8c650f9a20c40f58cf9085610946798cf5102e34e23e6c41d0062036c06a8cf519da1084212825919e633e467d83270a0e0dac3ed87cd19d61f6461ccd6d078520c62f080d918ca33f420e85c3010a1c5206cccfd083a01941b18085002620c412d8ce519da33ec0f180d90e7e0b4e3d384608577042c0848031049e178467e80250056031c15d8c6500aa03ac67a42bb8056009406380c902160424018824f0bc233f420e85c3020e338c04282150e2a00ac01280c703c633943f5886d1a71085610a82bb19fa00c41698673049d278e67a87eb01d6339463281611f21205e678824f04a2170c4188ce71aca319215dc2b719da0aec10a82d30062093c12c883a85770b4c16d82bb19f90b6e01887e0857700ac01282bb19e610a406382b705ae33b215dc3b7042a0b4c018824f0fc2167411586410c920a0210ac2d3042a33f415d88e919d508561698031049e19e41698025005600c4063828719d60acc67682db042a1f7a16dc2db0cf517862f08c6885a733a415a8ced0056205c01280c7057233ac01882d30501205e67482bd19fa0ae467580310cee0a1a408c2bd19fa109c6a2454782f633da282c55f0822036c3f88817087a150c1ef8cfb098e0e1c2828cef10e6151a2a2cc650abe036c7c8841101b61c8c39688110fe2151421e4957887633aa439c06d0abe036c0f681eb03ce33846718ce5011a041c0bd8f830e5a1fc41f28335085221b46768957092e157c20880db1f061c8c39688110fe221cc2a2c3df098e14142a24957870205542eb815b1a5e33f23f4c05f0abe132c20880db1ea2207c7af87e91f0621cc1f2815b02d20f7c263850513c6125c0ab43a58b8e0af4122878d0f820e92492c413083a106467a8cf119e6024442e48d784b233ec51788d705ae3ec246bc431052633c23efc25119cd181667886050b8a098c67d46058ac6079c6788321081e0dac7a787ed10de19fc67d83a90c0a33da2b3c091085607e4048842b0e1633f42b38ce519e233bc21a8c65075e235c2e687de91af103c06d817503ed159e678840f01b6004c0768c651f6233a42e682bd066d037e40b87d519de036c2b38cf1081e037c09186830932350a2b3c56501b6159c67c841103ce21bc2a1843d0d0633ec1ef8cfd098e175c2828ccf092e151a2b3ccef0aca24941ca88d718ca33f402081770d06159a492c42900da132c21a83b511b301f406348d78aca07c406d843500da0afc1ca838718ca33bc0bb8f830e5a1fc41f280911a690f9606d843519e60f94206843c90cf10c451781f8906f036c6748cf104260ee43c687f10026339468880df0cfe0e8467d48338f1a3c9c3ea872306d6002403b483184c6095c2f8480199f60a4c67347d78fae1f7e12c8ce88faf17346b34405880a) (q (ReplayFast.packedGroup 6 0xc674800d19f2085401581e519ca004c3858c651a3233f2015c0d519c2000c67482f7001a33e46b3800319d2033c67880d519c2018410a85cd00563d447a78f63031500ae0678cf1000633a42e68659001a33e406c8ce30066021c04480e519d633cc215851d07ba18dc485400381b2338c087810d006207d4001810b001a33e407a80cf19e20354670805518ca07540158ce48223059c7c8402b80aa31940678cf1004a00ac69c825104b2200443640038216003467c80f501b2338c0678cf101aa338410a8497093a33dc0018141022233f402a8c6502c233942b881af19e6022438a411181b2338c087810d00620442001c10b01b2338c087810d0062000c632805503eb33f4088c5e1049d0156067805519e1000e0678cf101aa338424b810b001a33e407a82150062000c08881e519ca1c2c67e831b1a7106be215862e8007003467c80d919c600cc044800319e63e14215851d07aa1cb42ad83df0fe23eba088c0610e823f043ea8009049e170c426410b801a33e407a80d919c6033c67880d519c2018410a8025005633d4152842519ca031c0f280eb18ca05840858497093a33dc2b7855b0a3a33cc044881f0e46278a085c0cf19e2085403940f5804a00ac06480db018e109467a400d81b2338c29f8031001a33a4127810f021a17840f740df84b233ea006c10b019e33c40888cfd0b9a035467081ed0942085407a80df001a3ca2088c11119da07d4418824b01aa33840f680cf19e2128410a80f50409044606a8ce103da033c67884a1042a03d438b811118ca004c67281af19fa07d4102c1630e7507d60188087011233ac0a48cf2835f1c5c06a8ce103da033c67884a1042a06062e6810682231c5c08841498c6a0a1a088c0d519c208540f6844c820f0ffc660837081b304440838cfd01b233a406a8ce103d20854015824b029207e42268c648293041c67e80d519c207a404280cf19e2018410a840b085a10cc3a08cf319f21f5419384a106d1044606a8ce101b233a417b8ced01b233a40678cf101aa3384012802b0222102c2078727018e1fac632885519c904466768717020e33f406a8ce103d202140678cf1042a03d443a8f28820f033c67880d919d2173406a8ce1020e0bdc06f410781aa338406c8ce905ee033c678841d01aa33840f48215010a01843a087d50e7e3c2406c8ce90b9a062a06fc0cf19e2035467080f5004a00ac06480db018e33d4212842119f20a8c67940d98622067c08380d519c207a404280cf19e2018410a811119fa037c06c841d04aa319440f8ce70e46059c7c44111822233d40cf810701aa33840f48085019e33c40308215004a00ac21380c713c61c8c40f841b1a7d04460888ced033e041c06a8ce103d202140678cf100c2085420787150e7e33f43d385d919f61a141654111833e041c06a8ce103d202140678cf1042a044467a82510e2a095c6738cfd11ae3192088c19f020e02140678cf101aa338410a8025005603c47e28f69018e33e406f840b0d160e9c18d816e820f033c06a8717049633b412c80df98de295c2f686c10221033e06a8ce100c2037c08380cf19d2052467181e9042a02142ee8cfb0bd233f42f585c3004a00ac6988180832b108c67a41818e1a19a421787c1018e03243a04149821a043c2f1410b81aa0bdc67040cf81aa338417b80ce81bf037c632840b004a00ac46c40df81aa33840b380df01623e4206fc0cf01aa33840a48cf50216037a0a4c40b01ea02dc06a8ce10e461d3c0a4849700de041c1c5838d19ee33ec24d8cf9035e33b40fa84510f2a156c0ca86b70dea060426684d314a507d639587a70e463c9c058840b020e07d467485e90cc507d608385c3004a1b7412941af804a00ac7e241478082036c187843f19e60f7c1024107819e03546708031049e037e17b8ce8819f03546708061042a03d4067840b085e10a4211843119f233cc67a8cfd03da022406d87411e521fc424d8cf7070a0e446778cfb0cfe2bca067c0d5019e3b1c39480df18ca051c674810719da06bc0b4838504fe33ba0d7c7171f21052e1c38cfa821700c420987e119f9041e0858925020d051e06f8c65019e3b1c39487571e1208540a5814719da02c408540df819e1d643f8802b00260e3c1c4839319ca33d46778cf70aca0f9406f8ced0216219c6ad4147842a051c03a414b845e051e0038242819f03546708147016e07b40f281e919f233946718013021a043c63280cf19d2052c0d787eb07dd052e06a8ce101ea125c2548169029506be0858ced042a00cc1c085c305f2092467e878d0d061f3a067c0ad019d051e06a8ce101ea051c303801307261e44672410b81aa338410a80f5004a00ac06381f9019203b46328ce502c207940a386971d8e000c34940cf8056009406380d519c203d401981ed03ca07a467c8ce519c6004c067810d18ca178c1c08497095205a43a48f90820f0b6c67e40d5820e338c08581090066009401582bb19d2035406380c9035e33f40fa8cf3042233c41838ce501de0b2467682dd03d633e425c8381047e176c67d42dd8056009406a80c7060e33943f581af19fa0b2467686830826032415d8ce9020e338c04282dd0cc90c1e1088cf103ea33cc0d78cfd05760c1c20987d90f9a33d42ce838d0bdd0c1e0838ce303c60b740d78cfd0056009406a80c70192) (ReplayFast.packedGroup 6 0x974673825719d2004467d8a2f00ce004c06d8cf5001a33f42e383ed0f1a1f5405884210091004e0078ced04ae33a4074801119f628bc0098ce500ce000c0fc840b00c602d440882bd19ea33f44338205086603dc6788cf319f20c9c2b1836b0fa2204c6b1854880c7004467d8a2f001e33b40fc840b04ae33a40098ce500c633f4433843319e233e42e481e7198d018e0088cfb145e003c67681f90816095c674806304ba339c0098ce50b8e0fb47b180651ea2079c67c8425031210bc67a883719ed019667d8ce90b8e196404480e519e610a42f8400f801e33d41c78cf100ca33840078cf501d6004467d8a2f08ba33f42e28681056e107469d80b280cb004c67281e5001e33d40758717002233ec0338d5300ca33a440885c905ee1c9c43c406580ce03ac6a98a2f0026339447680c719f2109c1808cfc801f004c672800f19d2019467081e502c605e40b28cf082f3004467d86850e2e004c672817903fa1de43d38cd508c233ac74c8cfc82f3004c6728565035505960098ce500ca33840b181e50e2e004467d8a2f00ce34f467e81650ac633e403e8ec082cb103c0fe877b0a850196001807f02a5003e0088cfb0d0a004c6728003056a003c670817900ca33c405987a90fe221bc67c84b902b102ce38b82ca80cb0ad420785c90a861fb47a78f6318ad003e15a8717002233ec0098ce503ca003c678840f1a35003e032800f002633940f282b500c6004467d86850e2e28bc0338d7119f201f405984131d8233f2059c2b500c61ec2007c01319ca079415a80630e2e004467d80890166003c679833508520e4c67b81650a861fb43a98f63092e1d841224065802633940f2801119f615742b1856519f233dc0328089010a02cc6798ce3085614742ad84970952113c6784065802633942b28cf703ca0ad4031801119f61a1438b8393059633c47bb879e802307d40c88ced1ab2019467083a719ea004c67280db0fca103c0f28165093a0754008851283ab05940ea4191945e06440f18cfc83230e9c67a801319ca219c1028cf1032233ca0f1c3a119de0e9c67a801319ca0e546788605032233e42b38cf280cb01946a741c38e2e07f2032c1c300263394001806503ce078c67c8ce3097233c40c88cf30a3a06e2032c1c300ca33b41d08215042233e425c8566842b004c6728c9919e508460328ced145e081467e839500ca33b41d08cef002618146724205885a07e20e1c01319ca0e541d38cf119ea064467981c300ca355a0e1cce503ce078c67c8ce30856070c317406580ca07d61ca8cf082f3004c67280030ac615946b58cf880cb0ea40098ce5032233cc20780651ab2036c67b856502f2096c0fe8ce90eea1de43b88d4d0f4e207c66382cb19fa021c2e1867d12ad07560f2849d0809052e6788ce9056a019406d840b0006235467e842d086633cc67c8089064e052c00181e703da3394670801300c2319447287d50e5a06be7c8818b82b6054a0a7c2bf19fa10b4679843319f20c9c044806501b6102c0018219043a339c67582b31aee052e7a88f4f1ac60da2005cced0d0a1c5c218842919fa33cc1278219043a339c0058cea80eb035467c841101b60944673803f029610c42148cfd19e6096467d867f00ea0c3c3968cef0fe211042af84a681ab10bc06a814b945e051a06ac42f19da03541c084b1049d03561968cef00820cd4679842f01b601d4187868501aa33ea0a3c10f1f61050680687a2821f03b4672817504a2339c01f80ed19ca03c467a806f0192000c74888d719d63e1467e821f0e5a053c67087f110de04360388cf88217257c67540f58e2e000c7af8f9102b6054c0b440e78a86052a016c4350e2e00b206cc72d0fe2333c1c3849719de141467c84b919c235a446880b703d2051c67140d58e5a1fc439187c3081a0e1c677884b00820c3c191897b078219f42738cfc819f06cc67140ad815a33b438b8cfb0d1e109c1d3838d07460e646328cf119ee33bc0bd8f910e461e3c3e58f2701aa03bc06c8ce901ce33ac0478d1f1fca033c67080b71201039e0778427125e33845178fe481b301ac2ec8f3d04aa19ec6758ce70c3e09e206accfb015a1a3c21380d901aa33a206cccfb07460e9c0ce8ce5015a33b463280031af20bdc42a40d599da1c5c2ec82550cf6187c7488d04819f019c03480af8fc63192056ccfb074602b4033806900d63194670819902d222bc67440ad927e003202ac06901a6339438b8ced01b633d405880af019228bc7b4885d1f8a015467e8cf119f21f4c2e28f0900c20d14003803f048a339c1288ce880c3000c24b849902aa061c67b4005945e1c5c67680db19ea217467880b1015e33842fb8005094233e47e2806b19d2172417b8833049100162fb8ce1145e1c5c67680db19ea217467880b1015a02bc0028cf91f8a01ac67485c90eaa31841b540058bee3384517871719da036c67a885d19e202c400280550b5a01ac2e48ce8800b1f443ea8ec70e5a1c84002807680ab032406d8cf5145e1c5c6768f6919fa21740638cf108421e4c1938cf280331e3c00c805519d5006620c8e910f96170c2ee801919e1015631080e704f21822015c38d145e2174135400d81e23da2001c033019e33c406c8ce3021a043c001840b083a106c20a8cfd19f233cc28e870507b9000e0068cf901ea033c67880d519c2))) (q (q (ReplayFast.packedGroup 6 0x319400280c9000606ba003c00302a633b40308005019202fc05e800f18ca000c0058cf1095e12d425e84b919ee3bc467c824f0fc20dfc2ee8cfd006e33ec20f80390d02018c003400b82b60014064800f18ca11e43e5806102b6125c0058cf9001e31946768005019200342e189c104aa3a440858ce6801b106c3e5836e8017018424b8005001e000c25984bb00e23bc43f5824f081e35ca003c7eb033900160078c65000600140038cf1002233d40058055085e10c467c8cfd03ce07b46728ce100ca00340248cf70abe34ba006c00b000e33c402a842f19f207b40068ce080cb002c0038cf100aa10bc67c81ed19c2003c632800302b605ec0aa84af19ed0186001815880ab001c1f78cf0801b125c0088cf5001a001c67880050e2e003c63284af097233dc67c817b0abe151407a8cf30fda10f4073884a80170184675808f001a001c678806d000a002c67482b5001e319438b805f00aa3d440448cf30852031a030c00d000a002c67482b5001e319438b805f010e3d4402ac00f18ca00140088cf51ebe00b4677800719e20e1407a402d8082252a008c00719e201b4008401383ca3392006c00719e201b4002800b19d2003c63287170816004c01681691e7a33ac0068cf500aa33f41c18cef00823e141c6872319f63c9c2e386dc801b003467c800719e201b4209840d19fa33cc0488ec080ab003467c800719e201b45178ec0801b001c678806d001900b60038cf1005a33e42088220805b001c67884a90442003c63280b7000e33c4002800b19d21034679802d199d004e0038cf100da000c0ac84b919f20036208841719ea3cfc67940078006001c05b800d0026125c0ac4007801633a40038cf50032001415a800f18ca1c5c19b4049830e055200cc5cd0031004e0068069009210540098cf28093001c67a8005001633a415a8717020e060400cc5c9015a33f2009c0071e7e33d2006c005001633a400780ae800f0d8c002800b19d20ad40078c650e2e1fbc0a5840f19fa0cdc2e185c919f60034675808f018e01a46708013000e0224679861b0875001e02f881f1ea225247d587231ec6001c7c88143048500360058ce9001e319400287ef19fa0d8c0a5800d002633847f2808d19c607ac69f401383da34fa006c00b19d2085c043840f001e319400282b50e2e017c001881f1ea23eac3918f63092e3e44121815b02860554670400b80d6002c67a8f3f19e6004c0068cf08027002c67a806b0023108c1f5400d801633d4035800d19f210941f5400d882a02240058cf500d6001438b800f18ca003467d80ad19fa0adc0088949007e1822008c00f18ca000c0f68ce10032054c391878a801b001438b800f18ca28bc063842719fa0b4c69b400b80d6001415f800d19f628bc0638011001633c469e814f049d004667d801106f633c2008c5c3001e319400286850e2e34f467e842d0cea33cc7a487d30f4e34a41668ceb0512202a006c005057e003c632800d19e200442ec8d3919f900460068cf1000a0afc12a8ce7001e319401f894b0e561e9c69c8cfd0e2e091c33e822d05660042006c0050e2e003c63285dd04aa03546738cf9007e10440068cfd0d06018c1c88cf6801b00140078c6504aa339c30d80dc800b001467a8ced00920032002cced001a00141c68cfa801b001467d8cf1002602b467e800d19d20e6467783210c9a097c673401380aa33c40098cf500c233cc0328ceb1e7a003c6328f490faa1cb406d831b0b6a3e42032ccf10026003c6328cf500c233cc7a487d31e12003436e8ce880c333d402a80911f6233a4678801300c233f4063802700ca05246754065881e003c63280db05720cda030c2bd001e319406d8d1880ab00140098cf1018a030c67d800f18ca097c12c8ce719d200fc02a8cfd07da1e3479387d50e461ffc672894b19ea3f142108cf919e61d1c45a806119c101560078c65007e000c056843319ea33e46b182c0802701540098cf080ab00340078049005633d2024c00519f600346748049086233f415e8054809301b40078c65000a33ec12f8ce7007e003467480031e7a33ac04382b912961c8c793892f19c2056425c804919f1004e002800d19d2004c67a800f18ca33ec12f8ce7007e1f5c4a58cf90e521ddc146883080c7157c162894a80ab10bc2148cf919e60224024c38719de0e4467b800f18ca21cc3f4401399f602b467e85cd0ef9003606f8005801e319451780050b86004c674806b028e0944673804919e2171467e800d00c901260078c6500ea0652009c005145e171c2e48cfd139a33c2002c00500d6003c6328ce900d233840b382f71152224a002c01319fa28bc002804919d1001602a801319fa28bc0078c6500063ec41bd8cf100c633d42108cf3064e1e4c3ea872d04a2339c01f80b100ee062c002406381b602c43ef4055945e003c632806319d2051c1288ce700aa02c4678885d00ea33d202ac00f18ca001402a815b067502c60078c65007e0bfc679842100cb0a4c67a4063802633f45178049818e0af4517800f18ca102c024833719e2217467a867f074a085c67582a10426339a024c00f18ca000c002818b00a9004e517800f18ca003467a80c7085a33cc2188cf11e921f5439680db001e31940018f911af620c2008c28b058d003e00980db19ea0e3c0078ced145e07e4678800f19da) (ReplayFast.packedGroup 6 0x1b2c646400d88b6069c37d800d09c21584044409381260aa20bbc4d9030505ce0d3845b0a1a26120acc4ab02fe1d92084c10902b105a635f86c5044505960d9852481bf167406f40858dca0212039c23900e505861e483f882b71b442e940f789f603da030c6e500c1055629b8a44829f16742f7414d8076345a0a5c61b13d9021e0e880868107020c68341498d9a0ab20a3c6f70521050637b8c0281cf161c2fe84cf01cd04ce15f84350d1904462c389dd0bf624543b7410f8b0e163c4cc410d85ae319a085c53f124d039e0738644820f114c07fc3b50f420eca07bc13306b6124207ac6cd09c103be29a858281db1b3464f40eb82321a6a074c5350af9039e48a85ae80bf0c643e24043868e116408c8042802b032c01d8f850e461d3c3e5808300be07b420d872109423ccc00a814d04820dc2072c0c701c3155c37940df8ce608ac32086491d55037626280ff1891036e127826481b323343a88c4a81930eec14b86228187187406184d915a2032457a855d13f226f456f89a715120804067c12d0bc9032606184d913f223dc47c86c90aba26f406484cb0bf219f445088f510820de41ca8adf018e19ec37d8209019e2bb421c8731062e2a2406ac12d0339030e58084cd161215744de80c31222243c371870d0ab23bac06340c38aba26f45808add0c2a2c6436b86cd0192196406c85f90c3201fc58a8689109e030c422825f18aa02dc54a40c98192136430e80d515b9036637d8aea81ab032430e855d09b226f436682bf0bf2186430a8b151632161c36b8aeb0df60b8406a80b7063a080454a40c38b0e030a06ac85b0b7e11dc38e40cf8aaa11ac28d40c9857e17e42ae861d0c32185458089bd15f22bec03f89f90d92132c0678659019210d457d88f711f20c7410082091512031c56f831708621bec65d85be819f1b8c47b88f90e1a15640638209063903262c386d10d0e030e4278851104620bc2e8400f801e1b0465640bd8dc2154c05cc6790e1902de18c831715d502d636686ec816733141f18cc2816306946e14021804200c409e40af898e0eb4056c42107a902964a5840f0c9502760828920811f14c409a848f0d8a119c23489f505e1023631288530615022618b8312810f038402980a4810b13c47e5407780fe264a03ac4f113ad01ce77c8619134101c62de86c305e101961af874280c71654305835c80c3167c1bf85ec80831e0c02084dd09be2eba02ac4f90a1101262a0880680831e0c5f1878309b62ee201fc3190dbd00e601c8a7314a613345304039807227a4524403989b2237a016ca3914761364521402b9922170200cc3551a29004e32486388023076c0c9400f879a09f2006c6f90d9a2642005c65b0b161e62004c7af02d605ec0b94007882203441f18507035a1d8c79887dd0e660efc004809c800b034c65f4003800a0b5c0018ce9000e33840078c65002233940b0800b017200140648ced01e60adc159800d19fa33ac67880ad1d220b542fc85c30bce33cc0fb84810b75000e00880030026338c0d98017880e06e2009c00719c200140078c65002233940b080c90dd10046005800501da33b41598ceb056e33f415a8ce90172001c670800d19e2004439188751ae90046002800f18ca001c67080c90221003600582b319d60adc67e82b51d3233a2005c00719c20014064800f18ca002c05b800d00261faa006c00b001e005c00280f319ca0034678802b000e33840078c6502c2005c676800b001a33c400280c90032339c10c82550fc233ec67e8141002100660038ce1001e31940b0801719da00140648f8902161cac3d3801719da002c0068cf1000a03247488e990bba1b6a00bc00b016e001c67080050192003c63280f119ea004e6b7800d19e2003c6328411082633e467e85e901a9004600280c908c1003620e841b1a85002e0038ce1001e31940b3800719c2002c00980050016001c67081e919c6000c6a3400b802233a400b800d19da0014064800f18ca017c7998039008200fc677800b19cd005e0018087011202146758cf319c6087414088e90372192428b87028023003c632800719c2059c0038ce1000a03240078c6500be30c4619801119da005c39187290e5600643bb87a719ca0b0c0f28d2b103e0c6404287ac80331d3c0038ce1000a000c1018f99019d005e33380048023001c67080050192003c63280ed19ca0794226400d800e338400280ed19ca0794064800f18ca017c77f400b8432001405f80bd001e3194001824f0b8600dc52a832d19e621dc6784007800a003c632800701da33940ba800b002233a2005c00302a6001400380ed00c2003c006800b0f96001400380ed19ca03c467a8061092e03240078c650006103c43888e506de33f467985c30b9233ec3488ceb057201cc0f3810c8023000c0a98007001e31941288ce7007e00140078c65000e043c2e180f119ea03b40308497058200360ce84af19e1002e391800a800f01840068cf1097233e42578cf7001e3194676800719d2001406480f50eea1fb40088cf50822157c21e844101ce150c425868319de33ec6798cfd005a175c06c401180c2003467884b919f212bc67b8ced001e319400280ef19ca05dc0f3856103850036676800719d20ad4030849700161c8c3e58f27001a0064122801706d90036007800500060ca4079400b801e)) (q (ReplayFast.packedGroup 6 0x267422c80f4801b01ac03382690472003401f82d913ee0b3c487806b00ce09a4114806d13b21b2c12388eb0632030c26581ff04b2263422c809500be1384412811311920bbc45389e6812b1bec4ae400d801a0254061c1ed00da019c1d983b1189e0fd4090409580d6019c1b3400d807e0a6c07e84f103fe132c15f806d00d6019c16c82690472063408980950be2096c32c800d10c621a43fa871f01861e04143400d81fa132c15a82470d9203140148025045606cc38587db0a4e05e4300898b11ce256400689ac82f325fc46e894d001a268a061c99b11fe265204ac23904520b6404a80c310c60872061c8230fea030c3c0899b132a23244cb409584720b640bc809502f209e20c6c06700d222a20bcc5fd0c02278204ac2d90472274a01fc09500d601a4033824b04ca08e44be822902f23d4c18e8577041615e42b98695100606340d180091182223c45688bf1116091401f418d812a05e418e85790ae6200c4be85770d2a082c7a985f900ce01ac13282290472092c16383990c2a1b243a58199031a218c411821903b60c64482890d119224220edc8450d5e1be44d14199911e22cc45688a511161e1418c882504fd063617e8c9d123d05e64be85f9012a031405f80fd02f206341d1839903fe1154040820f05320ada0bcc095058e03f44be85f900ce01ac1328229047210d40c683a30c2a0b2c0bc861301fa01a403384df09b2076c44f853f033607c42b541799032206c41188650dd61364061c97f131623244c1409592fa025416385f900da01ac03480670496186430d861504ca0a6c7a982cb063a08a406181a305de1b1435f8caf048a1bac43188230fea08640cc81790f0a25420e3c6471d3d0666456897f04222652061c31d03e23d4c036806900ce13d411783ad0e160d041aa80c3120a22b44b388dd00120c6404c811303961da439b8865193a2652061cf530d9216dc41388690dd60a4c061806900ce05ec0b58c87192a1a0c64740c3911e22cc44583190a9e07944524095858e01b4035806701fa02541d683b3068217e430c861b04ca08a416580c306aa07b40cc84df09a619b4451419980d2019c375886310d6208c40e85b713a622b44b38c910ad9030e30a861b0c3217e407e874d0186066444f897f09be25ac2db419980d2019c26c86eb10c6208c3fa847b09061acc08985b3001222b2061c24b0bf203f40348067048e06640cd811303e2030c26c88f30ff21fec413886b0dd6071c35485b31391030e4bf88f71316260c46783190dbe1b440ed853f0bf203f449384d9018625fc4c58983119e0c640a08221130e1be4323865112ed025604a839d12f9025626582c700da01ac03383af0592091c278824b00e622f430a8265045202544698995133600fc47d4095845213c412385f909961b4c37588631046025410cc8e711ba232447040958dd6218c4118229012a08644a888c9129908660bc821885930b2405f8081041e0c72164c4cb058e140c164891b05fa227a164c2c700ce01b41d785f9059603f41648457059a3b9c49342cd8a7e1c4c1568932859303f42fc82cb0dd6218c3fa831d03e2249c29f82c885971b54368861512610b2615689a4858f01ac033826b0c3218544ec89e70496243c035806704d617e413282290f0a209c365895d0df626d20d1c02500363d4c0d14095845201ac03388e704d6092c11c85f9121a02544e941a3834604f2162c4ed05210b0e274866c858314fc40442bb900a18b215bc06d00d2019c015874b075a230445188a5086a134c69142b5843e1baa159ccb70a310ab603680690de10a8e18b8172853713fc148424780d2019c1008246852722fc17e8938849701ac03382cf04950a4603480670416066a122c2451146133c44f428d933a07044d8428b8a7a1c0a144c52b0c9d0a1e4c588ff12fd09fe37c87c484f317fc4e4425b8d821af4036806b1ecd096628084f11339095622c825392c6238a0ffc4fb03fd092e1198264849301a403384f10335091e0968192848b137426b8972810304e40408d208487059c6d04241844a27ca11fc06900ce31d46448163194d05c6035806710c621a4411871f0b6205c4344422f8a621632116c551100508ae036806b0b3a19cc48542218d9623f210fc6d30daa247a10ec1c70dd61b4c4cb42198df624ac48289950db20c543884217862a0c5c54a4215885610b4386421389f607b609a8981145e1d9c362821301ee283c1a781ec84270b9c3b34211823230ea104c9f91606133c57b4005863e334c7408e771c1e00146ea42058cfe1a1473741fd8f3a0a6a0fcc3771d3907de1dd843680831b2c3668bce8073010401c41f586ee295a006c317001907b674989c4834b11cc0d24085810a11b448341a588e200da058c1a50162342c1f38dd083cf103c209840d1cf1079637c85be83c708cc17941db8996200c3af41d9899e2eb2065c0cb1a3107560f381ed1b51072603380510391070e35e86bb0a421c0431d41af82be376a0d6c0031b020a3c6c241ab8b460f4c3204195832a06ac51384cf143d06ae26884dd1691065650e8b3309ae2cfa0c8ce890d0239aa0c5c5fb1629005e00b81d881872bdc0618afe81a7034c0658d2483130fc418e41878d8a119c23489f507d106061a389450edd032622f81a70191006627d801882ff07cc26d8c7a82f3) (ReplayFast.packedGroup 6 0xc24491404787760d1c05d82c1008d01ae41d814f098e037a034c00d018e0b5c0c44067801a0ce2026c00d183100fe370870d0cb20c2c35a8624805319cc0f74027801a04dc094402581e23ec200dc0b318d50036777818d00d20254013801b01a600a402683610a76009405f87031ffa0fdc0ee800d18f206e2006c06700da00fc034825f004e006c0698029009a0d8404a853b001a1c0c1fb83b3017e3ff40c681dd004a140c0e081b880d3009c01f806b00d2019c134810b073a0482026c06b00ce08e430c8268804f00fc026802706360292026c03f05b2003415f806d00ce230445f814d0216022c36a825f075e0ec421a84cb0d1a20f43754027809a01cc0698095007e0b3c0348067018a0bf417a890f13b22634020802719120d1c4b78eb312ba191c120402780ce01b401f8027018a057412f83af028a0bf40ba831b086a00fc167890f01a601cc020898d13b201a411f8c3f068e25bc22480fd14da25720aec06900ce320c18d81751b35051601f806d00d2019c265817b0762097c64140c581a624f448d84dd0189048e64981751b5103160138073007e0b3c16c893d125623bc49c8913062a1b7a026c02700e600fc16c806705ee022c0b58167009a24f449589390c020c6c04b408b801a224a026c03f05b201b403385f904be185465a8931127a24ac49c8587120617340b84027807e0c6c11482ed01a60514006808b0a060ab424b806b00ce09a41d1810b004e00fc1678281047e13cc026806d00d20294245815d02ea090a052c06b00d205e40ba81671b39013603580670e1601340918321018a029465e412380da01a40338dcf02ce332a062c04d0642103c09180a50fa63c240348067018a1c2c64a40c585ee058c7db8ca4811701ac033822904d205141d1810b004e00fc167828105da1b0c04a80c5017e01b403480290aba14d41038703015608fc279870b0a9e01343cb880f011624741ef81e7067a05740bc848b1966058c64a417980d601a40338c8502c6328a0aec06d00d2019c4788c8a828b08a40858067007e01a4090c31b0055042e17686bf0d8a01ac03382690bf2034c01f82cf001a01b403488c1111e225c1658315046a132c262824481a702540408355007e0b3c00d80bf014e025429c81390636078204ac00d012a034c4604095812a00fc16782d9001a0314036806701a622fc447888b029a224c18c86d5021603f4090822904be08e445688810dbe227c26582991375048604a800d004a006c17982ed027a1afc1cb410b812a13ac11640d3812a003401f80bf00da01a403380250036034c09e84e5072e200c01586bf041e15cc176825f0765034e05f806900ce00242da84eb041d025601f800d012a034c460831b0b69034e01f809505e6097c035806d05de229c11486170d920c6c01f82cf05b200342da8d0d117e223c45688b3112e232437d847e8197058c071409782ce058c6584095801a009400d813d017e00fc16780a3012a04844458893029a032c17b810b012e0ad443281790df6225a04bc659001a228c0a2803f059e223c16c88bf110601b40358067093a194c65c8d3311660c6c06980970cc2197c4a4410b801a00fc16c88bf1126228c15f806d00d61a244288865056a126c24e84fd0e1638ca065c00d1126228c01f82cf111e01b403380cb0996134c07e85310e0606640ae80990216226a0aec06d00d601a46898d0909321c2c0ae4199807e0b3c006888f05b222fc036806b00d2196432988b30cb622e4323889b01321f9c68140cb829a003401f82d9117e0afc036806b00d2019c15a886910ca1c7c3448179186a311c6158c41057a032a0bcc00d007e0b3c44786c900bd0536006803f05b222fc03580670bf2180413482391159048604a821f001a009400d813d017e00fc16780a305b201a403382fd118e23bc48f89390632135c0a6802b091205e409080fd03e601cc61f87110c0224aa090c2fd024105e6034806700560bf448f84d7007e0b3c47783190d9201b40b38163195230bc250819709ea03f20a6c09505fa247c26b803f059e23bc463800d004a006c09e80bf014601b4033820f0242059c27a8cc918e2128404c8cdb122e15cc38d412180da01a403384f51a1e026448b810b86aa30da04ac00d007e0b3c460890f11d6267449e8143001a009400d813d08ea02fc01f82cf014601a4033810b02ea05ec090818d005634042448099029a05e439287c9012e02520c6c31b007d048605f806d00d2372c0908da082f302fc034823f1b8e048627a820e821701a4033831b0056320427a81f301f902561908348801b042c04a800d0bf200fc12f8121048e06340bc82f2831b0a6c08584cb03da0aca0bcc2b510c61b2409a88cf191a250a090c03f001a097c167829b021602542fc824701fa136415a88630fea2194090811305e5048626c86c901861e0447d805f11a5042e16282c3012a00342fc803f02160b3c12f88f7058601b4034824705da233c48d86c50d7e250c18c86d5098a1bec4b4410b81fa025400685f900da01a426c82cb049222ec0f8810a81871a9c358869a812b030c265803f059e003412f824705e632ac04a88eb0226263405b86cd09c2116422d828c818700fc167890f001a097c036806900ce066c4c082910402044c475831905da32ac36286bf131a257426286fb0566)))) (q (q (q (ReplayFast.packedGroup 6 0x1bdc2c481e10f8a290451a808b08b6299c29685a91d76286203cc15d058e083c0ae807905f22a0453c86f70bfa07841298a4114be112429981a085f305742fc811905fa2d841668b570dee02d40f082dd0682308c59742c782ba07ba107c9b7058907be50382fd1539064e59e84dd1449054603184ff00fe02fc51785f9058e24d205fc20b0655018e05f8595145e17e403189af1df203161a8814c817f05742fc80bf06fa054403a801f010b17e449a81510dca0df42f98a2f026202140c682db0f7102fe012860102ba083c0628bcb181a2f9c0ee813100fe1b243e28193017e07ba062c02505ea057410786010d9203141628af90b522da2062c6c90dee1f1417a860105f203145ef8b0f01be034c5be40c58d921bdc3e2813105ea01fc30080c5086a07bc58285a916e107be3fb8a2f0bf2037c322814d068207ba062c6c90dee216c41c86ff0f7e1f1417a86011ec21cbc29f81f103262c140628b7083271fdc03f80df0f02044c084c10903250be636486f70f8a2d0c56b80df01a62c82012c15d0d92009455d8a9d15822ac456484d90daa162437b87c503c22aa40a88ab708b2095606f82df1d5900960ae86c90bf2009449a8e9504aa0b145ea82f515fe16a45b6425582ba091c0ae85f9126a0b9436487c504aa1b240ae85c30bf224d416e82f505ca094c58385a916e507be1bb83ae824b2d445ab8b4713ba2cba012c07f02ba1b2451785f9024a0b145e68bd50dee16243e2882503de0df4278807516da0d04045886108ae08a448c807704d2109401241ef8d922f1421a8e951ec214fc0f78eeb084e031a092c15d0bf204941be815100ea04c41b082db00c104960ae8e9502ba091c0ae82e50d921f140928255983a2fc412a82df01bd0496098815d05ca10d42e186c9145e094c5f08be91ec2078429f8b9705f2044c09280f508ae2f6c296851f0792053402642f985ea2c1c17780d316e504c611b813085eb0b3c119807683c30d1c44a822903c1094e36487c50fee057422c80df18760b7c08b811d1d5a094c2c9859113aa274430188350e310b760ae82e50d922d5c5a382d504aa11643e282df135108ee16e85ff157d018e11d806283b307645db84dd14bd0af615e84d909be2872178cc0f0bfa304a16ecac50bfa2b0216dc42704690b5637d86f716490b4e22282c714c50b365ab85fd16b90b2e5a184d71445054637281508593109463b415186fa28bc2fc80750be60d341ab803702a20212163c45106fa154439b84eb08ba1302162cb3d0c022cda107ce950c02083a161c3b3076a0ddc1b0427f888e19c434e427985c2230a0aec27f145e17e4159807d02ba09e2160c6ab0daa1b444c482c11659083e4a7820e858325845a942598da2096215eca2109ba2cd215bc4f118990ad615a8a8f062e2b9215ac319062a2a82115c4ad04550ace16c82af84da1ecc135413981361d7417740818272020417782ad86b60d3c0a642a58dca0df4272846301ba16e20c3c139030e348214dc291046e08c414341b188d606c44b640d580fe035214bc09d01b90a4e36282e918910a4617682f3026e0532146c5f90dca0df42f98027945e17e40308a57004d0a1e0a68027804e0bba025c347009507fe09a85f4824f01fc51785f90dca118c1be812701ee01d42f981fe84ff19bc13cca2f0bf20b64108869c84b70a74313827716410236170808c84b31b4c36a8b4484970794177424995b60c5459341e185e60784123c6fb0dee2e3a122ceeb0172031a121c2fd16ad0906629813c80e308e4038423f88122f1426f8a5080e328bc2fc85bd00e216642cd81e4846b22dc76c8454845f24ec55741e1822602d20ebc1e103ae2ec2116c22d1766135c526422d89ba133c52d422b94d61364525419f833e21fa110cb9f003629d210fcbe518161e045e441dd8df6077210ec88908560596232852b02ca0404292421981fa1b1a028c35b076a014424a4211888e114c063420f96722f020f2c13b03c9027e04f80c6841b04ac0c642078e021a620ffc34f006d07f637d899e83ef07dc5f084d714e107de26f84d314bd07b62758a2f0bf2042c06381e786f2256a0f2c12b006d078626b84cf1495077e33c80c683bb1bdc5c2418988da0622077c20d1dd103ae26e80ea811f13dc04740e9840e0bec07780e8819b069c22f82970199076e0d384a283830b5c0634093859e08cc17681e3063a0b7c08981f10616072c137809283673bac06341a58c8e0c0a0b3c48502560634363401b8162059c00d86a107c20f9c63640018002031a05cc6e30ab202e20d1ccdd02ce376a0cdc14d05dd003600681a4810b00340424187801a061a0ccc00d192d03be00680ee81cb0034072408f801a023a04ec00d0139063600688848313003455a417b801a3cfa0bcc00d066105d60068c9a82e30034507415d801a31f20a7c00d14a905360068c58829300342254145801a27d2022c00d008904a600683fa82430034152411f801a3f12063c00d018d042e0068e96806f003401b40fd801a3a4a078c5a31365037e22c84cf1351034e16f8224818b09dc01f408d84ee023205fc1f112a90286050811f03be0edc28840bb89ba03b2059c1a7037e15344c24095812a1ae2055c5530155029632a80a1055d02560fe882a81170b8436a884880db16241dd845b068e07dc4a081490ff2) (ReplayFast.packedGroup 6 0xc6457140f7862a0c5c54640ed862e2e2a049c5ff0c0228bc2fc8315062e2c4c11d8233059e0a6c1338035049d009601280930c02037c00c815d05fa286418a8a348127024c06fc1e3059e1dfc0b4831d03a20072049c01905fa023e50b8315146101e6517829b06ee00cc372811d0519018e0318aa5062a2a4a031c31706322ba2013c65501d900960ae8019004a0bf4503831714690096300801905fa281418b8a3080031b84386831d0cf20b5c0004019817a009c01285ff0c022d4c031801909fe01e4074815080f300640318a2f011d006601380250c02018c2ff8b5302ba2d3c00c808502a100660498063004a009c3008b550dee17fc5a986c900f22d0c09a81ff00322d2c4ba8b2a8127018c01380250c0213642698b3701262d0a031c0250c02009c2ff8b53014a018a053c37d0dca02862f9810880c7009430080270bfe2d4c0318b550dee057436480a11686029c16284590f8a138408980df03c62c840698ad6814f18045a785ff16a6018c5118a2f014e2cac1aa81870c022d3c51186c9153621140f988190ad2312c29f8b4b02722222053c6c913b607cc0408a9a8143009c0128601169e17fc5a9806314462d5437b815d0d920df43728079058a21143e2885f10321fdc3b580a701ee2a6c146865901422d2c2aa81b0814314ec1ef8027004a18045aa86f70d922d3c42d8839100a1f143fb85ff16a6018c5118929125a05dc22d88870226046c08a834101422b5c12d8b21077a09dc1a586250f8e164c38740f7823206fc77181f3038a2d2c29f819e814f1b941be8b4f14462d5437b8a2f1656276c0f98a9b051a0a6c019811c80f3118c14c84e512a62cac29f812e80c7288c16584dd09be2cdc5a785310549009e0128601017a009c031852303fe009430080630dee02f403c4063804e084c0314093945e118c07b89c5026a0d3c0cd407596822ff2031c027145e02040494027817a009430081dd004d00461008010804f029c03a802700c6043e0ae8084804f029c03a80bd004a18045c180250c0202f403c8093004a180405e8a2f05fa0a6c535810f006a00cc1bb8a59004e1b9408ec46d0e1625b2049c0250c0202f403c86010d92216c42f82fd0f6a1dac5028a3105c2024c1128a16821f1b2442f87fb0f8a18043c080df0226078c51880d3142d042614982ed05de08dc14b40a780ea0296517806880f30bf453b4075817a00942ff860102ba28bc2fc8899179201e460582fd14ea04c403a85ff0c022f24364885f0ff61f1410f8be50226037c0f18b1301a6227203cc025017a17fc300815d145e17e417e8a75026e01e201fc20112f23bac053402582ba042405e8b57059a2d8437b803f145e17e4012877311560a6c35f86c303c20ddc1a185ec804b057408480bd007e0b345b086f7014a2d443648a9d004a07fc093885b169a2c9c15d8b468213043c08b803e810b1dcc174812d00fe08040428108822f1dcc174812d00fe08040678bc2821f029401f80bd021e084c012410f807e084c0ae80a5017a0bc414f803f145e17e40988247021e064c03ac075022e06ca018c1710062013208bc4f10886079a03ac4f10d92217c3fd84d900fe061421a872f055e07c445b819d0846044c03a834111e5043e0ae80bd0476029417882470d92216c41c81ef09b21b5422c81a907be068427088e3064a047408b85ab13a2043c60d41a988b2057412380a5017a0bc426c86d50dce1b245d181a112c21ad460e81a918350736517807283431b24129418580fe143c15b8360826f13fc53182d306f2273c1d981850aa21602052c0a5007e3bac0f640a5807e01e627f820b00fe0caa01fca2f007e02040ae80bd041e09540ae81a1047e02f401f86c900f22d841668b570dee162414681370cb2073413781e1046602920f0cb6115b609dc5934079807e02f40d0825502ba08fc51782fd150229e403c81e106fa0a345208659053a0a6c1db834d0b3e30b212ac15d05ca02f436482ab05fa2d845ab8255168d0aae3648a8114f2297c12ac6f70b12094e22c82550f8906860ae80bd145e06840348078834328bc0ae80bd05fa06820f7c9ef0bbe275209bc15d16c22d5c0f08b2e818b0bf459740bd945e17e4039c23905da011636182e705d201144d740718c2e3be40398137018900fe01f80bd06b201c205ec03f145e008630b8ef900e6008417480448117118c27280bc807f05740f7815d145e00fc04581a180d20b320c9cbe90bfa2fb2045c15d007e157417e808a807f057401f82cd02b30bf403cc76d14f100fe03c815d007e132c0fb8463017b1b941be80dd05260bba01fc15d0d9202f40ac8b5116c20b540f9885f10ae216c62f876b107e1ed429f8b27012600fc13b8ada82b30bf405e40ed84660b3c3bf8169055502f60ae86c901da289205cc6e106fa11ac05c84a50aaa14b4264893702a600cc1eb408b945e29e453885fd14fa01a605e806880f305743648079099607640c9815909ba2f545e686f70bfa16243e28bd10dca0df45b6829301160bbc22b80dc82b305743648a0701db2a0437b885f10b61dac3da8a350b52024c50c407982ba083c163807902ba17e436481a116a22d8451282cd16ae07cc37b811903c21cbc62f80ed016a0b7459784350a7e115c22d83410dca0df44f884c9169a14b40ac41a182ba1b2417e8a8114f2)) (q (ReplayFast.packedGroup 6 0xbcc17682e705020b5c51786bf0c2a06240c880230276017428180c70326066438682a7023e0eb20ccc30d036a0eb20c9c6c30d7e19dc386842b0c81064616b82ed0d861afc3628a2f05e60b440a682ad018e0dcc10a833e831b10ac386418985da1afc36282f3030f3fc40c041858d5a130a0c0c0c706f21a8a0bbc06301ee00bc0a082b482eb0aa41588649044505c6537801b173903f658b8afd01fa2bba084c109062a09dc18587bb0f7a20fc40686290d66162c2858bf68213285456a8af71616042454540b7842e02dc553416d82a21c420b4c0630e2103e6176826905ce093a00ace3f19b235746ec8e7b002a3a2a003cc7f19b231cc650865d19a603e40034167958630045c48c7b179d05662ce815882bb190c34f41598fe6062401b40cb99ba376c7098d5f019637e20aac20703320c720a8c02f13d603da09bc4031662006c513413581622aac5b28af1173609dc0d38d9282672a0c00d8ba8825f3d647b6412d94362c3456e8aeb16222c240ed8a94824f068c04a41258e963bcc1ec81239d960c72090c14d049502461318257114d019e31d863d0122019a02dc05b0481047675a827a82370f3c293411785da0b9c06d4097812e048a059ca8115922d845ea8b8f0166301a053ca4f14ee29944e18a3e812b376c72082f7014d00f65148a3d012a283201dc305174e045a001c03d0076000a08cc24f04d5017602d805d05e5045e1b281fb1162000a032cf6b1dd2028a026c537019e3bcc2478353025601940264025804a3a3473686831d0d04565dc8143167d023652d8a011422287c516858b0cb60c64046410f95862e245ac82a31801016617682ef00b23afa084c3170165041e2fd80fd8b0e0602075c6d309a61c4206ac2c10e2102fe060861b020d02264ff84cf140101de50184d3140101ce35f829306ea0532032c6c500c9018630c8072808b186402240418d920102027c46702a9009e37d8088800f07ac003401d845a3472008c4ed02e900060008131145e00c401380110996000400e820101a9007600884cb003a000410982f500fe02fc1048319045e13642698aac802300040988a2f00620044013c37f08da1b9430a84f100c21c2c25f4011800204c417a807f004e04b40084027800204c400e8a2f00620ddc17a80eb00fe185400c80fd0dd621a438f80d3021200bc03180fb13d60d0411483af026601da000c04f004e28bc14d859f0c2a000207ec6d30daa2b4c18c8a98809f0074013804e805f00bc18c83151545013e0278319062a03f2027c04f159e0c5c543404f809e0c5c17e8a0a809f0bf44fd402f95ce0c5c548402784661dfc01782cf004e0a4430a837704da295c03e81de804f1854167877f0466009c02740fd952e0bf44fe4087810e133c26e8a2c810f28ac26b8b6680a3210c375401d80a208cc0f182ed059e009c0b4801d010e0c72076c6c5013614a2074c6e101d1013e1368169009e0072028c05101d718340e6405180a2034e3078a2f05b21004045c66f04e2048434e4051945e01a4045821300a203ac74a80d281d728bc12240df8ab206ca045c051145e01a4045823f01a7091c00c86c90e22037c36a811316c22b6c59380d305dd022e5178051048e01a400c808b05ca07dc38840e9831a086206fc6c90f8a1c443fb86ab0daa11f459e40bb83ca0514179406585ce0794032814c814f39643c48e40810b37e46c78e1302da3372028c61500a228bc14d859f00030ddc37085ed0e1619e406382030001014602880848143161436187350b61024e5178615014d021651786150dc202140988eeb0062031c2cf81f8810b28bc03486e70142006436480bb108a218c04987110dbe1aac36a8229010a0bcc08980f516762b440698b1e814328bc03486e10c2a132c01c837d014102f638886ab0daa0212018c14d006102ee00c86fb0d4e1ac437b8aa316d603ac519409384561bac36a86ab166e288c05d8a9a810b0bb4177822902261b7c07a8b3680a30144040c79b010101465178051019e02f44654051945e02141aa853700a102161098657145e033c045861500321b246938b770126021426587110da61b544b88a99143e2ca40f989da810b0ab417380850921024e37080cf05da0bbc3638237041901460678493027612343708051012605840a640cf8d8a11a4233804c80a31854370814900a2024c36286c305ce1d0c0f28377067e17b41d7807d13bd024e17682ef046e059a028c6151dea014436086c508d2119c01b8145012502f61ad834f029a02942d08231012502961ad834f03ca03f44484093849a0a0c1134085825604ec3a581e501fa06341bb833f00e326ac1d54025840a064200cc0bd003100860388020803305740498085059a009400c80ed047603a427f8158812700640ae8093010b0294012407989fe02fa012c025010a05740678b5716c2162416680190dfa28bc3648117010201e412482c505ca2d1c013877f08b2049416f823c819f00640ae8a9d062e2c9a042c025010a180400c8b21062a037c56b40858c02006454d8317164100960128085021e045c08a403f825a22ac62a82370402033c008c0110a7600fa08ac15d003208ec076c31701da17f45c3410f82ba021400c809381262272042c025010a043c0ae801905ea018a042c02502ba0214300801902130bd407bc0f7153e) (ReplayFast.packedGroup 6 0x215c413878517de30542a08c04813b28bc02e8189027208cc1188281046e08e4114802d02ae0554777809d0072140c058800f03620bbc12080650b3a030c12c855b0182012a058ceef005a02742818039145e01740c48139046608c41408237047208a40ab8155015202c4060870b0186031c11a855b05ae06ac012814d06c218544e583ac8187048c765825f0195030638680290cee096406386eb02fe0b5c43186fd0df630f462e8c630d5e0a3c57140b185ca012c00680e101ca08d416b831d03e2028429f892714e22f145a88abb027e2f82050c0290a4e333c1e98361030d0276517805d046608c41408237047208a401681550242033c1a785a30d8e0bac0c984910512132c2ad802904b201ce02580598dd605fc43186fd0df21bec3578b74809706bc0b4402d945e012c02e802d016217e40c48059018e0b5c157837d1075016637186770529012e37180df0de606ca016ca2f0dc60554777805d046208cc11c8237050206b40588139031200b402080b700e6024402f804b03620bbc02c8159048202740c0824f05ae09ac0c2853f01363b0c050409b821e2f3a039c5551082003449b83d30c660534499404b80ba02c4119823701521b8c77780b7047228bc11881ad008206240aa853d0e06017c03980f105de01641b08241013a0604315863101821c3411a853f026e05cc00d87b714a6282453d804b143501ce02e80b1046608dc0548a2f02aa08e43718eef016e08c40d6804103120a0411486c50d860ba40a680730326054c1ba84cb018e08d426482d701e614fc38581f109de015202fc6f90df62dea02ac857032e03ec41388c9182100b651786e300ba02c40c48139046208dc0d68233050208e411481551dde1b240168647001e05240d882ef00b20564089824100ca02740c0824f05ae03cc13581f1030a14fc385863d076e06d406184cb137a0af402a809b045613144108829104a0d8c17e882d0ed6056c25b82f70632017c0e58c45051e310a061c2ef02261b24777817b017a1b7c37c80c3177506d6031823f035e317c5e284e317f106c636181830299062603e825d0246031a058c2330dc628bc1188281046e0a6c01985a301e20dd4236815305d613243858188805b28bc0aa805d047208cc1188237035a08a43718eef015206d407882ef00b205641b08241013a060412780c105ae09ac11a81850aaa06c41ea81bf09960af402a809b04561314410836305fa20b40ad802d05ee02c20dfc6c91dde03540bdc6fd02f506c611f8555036106d602e8233046e28bc11881ad02aa08e437182290d8a1b0c174814d00e6054c1ba84cb0992155438584ef0362035437e82b50da205fa06ac6df01aa1be437d8b748363018c06a81af8df21bec5bc41ad89ca048403980f08353186c159415d86ee185452b41558c360b643a2815502b9068e1a6812e81a701fc30d80d3056503265598bbf16de2e4c0648bb880872c6c5658c1f17e62f5c0218ba883432f645428acd181231ec5c8400b801629fa0cfcbab17b22b34610804317e9067600d8b6515562e4c63d8b9a812f025c00d8ba282e72aac5c98b9b02e62d92052c531014a033c2cb41179326045a0cdcbb503b205040eb41998036050c5cc4191834e10da06ec2ed0d7e1b1407784eb01ba0de4063418d89d601ca0afc1ad02be343c6e0828f1b79025604a81af1b1d06260c181ab00ce06e44c7409f869a05240c38ccf06e6027c2014187875609841d64183879609f20bfc6eb10c6208c38880f711920ad2071cd6119be38540718dfa82f703dc050882710d2215c05b8947056905d62d1864082c70e7c1ce826a825f05240978402820f2f340c18bfe813708ac464805481232b345ec8c0917222a140bf8c1680e30bf4166405d85e60bb451786bf0d860b9c02e81c900e20b6430d8267049e19bc0fa407185e60bb435f86c305ce28bc02e81c900fa01143628071018e0c741b9812303a6074438181750502064c32b807b869a0f1419f407185e60bb435f86c305ce28bc02e81c900fa3bb402282e90d8a044c1318257059e0a04048807b0102031c18d8ff1032606042818039013601c41e7855718a101c600c8373081606e4038833f069a0e6c02b8ba301a22f74083806d96ee2f645b18c21172230246138c290dae01b2083c10707762c3460081411809041e5eb8c25020e307a068ce371ca237c46a88e731ba639f415c81e901a2346a038c32f078a01c204dcddb012a058c709407b85da0b9c167828105e61afc3618a2f00ba072403d807d0d8a0b4415680c701360dcc0c9821d067e277c0c64071999e01c209dc5ff0c0229d417e8b5281fb2b345fa8a8516c62e4460b81db181102461bb809080bb017416c861b04d9017617682e700ba09b41328615049d03ee60a8b8d16320c540cb405d945e0b5c02e829101f60dcc06340fb80ba020417686bf1dda061c01c850302ae0bcc51782e7059e0a04148813b01f217e416b80450d861b1408980c70636064c015817b067e0d041a686570e0614bc5bb80fb1506298453d8a4314a611644df40fb84b20354375808f10c61a9407d80fd03fa28aa0bdc32f02f60eb20c3c2f305da28bc16b86bf0d8a061a09dc2d70c2a0ddc0ef8a5680bb0bb435f8eed00b9047e26b84df1729017616b82ed145e017407c80c703be0dec52b405d859e))) (q (q (ReplayFast.packedGroup 6 0x5243ed818704360d045bb804b016e00ec060404b82fe012a012c1a9003e06ec2fc80c3070208d40c3401780021b8c370805d145e3bbc00b8081021a140c017809f004900be30d82d904fe031a012ceef00021b8c00b80810a0600e40ab86bf05de1b8402e8233001e08c414282390cae093c38181d3063a097412f802b024e006402a40178066000437181570d7e0bbc37086cf0d7a0174119800f04620a1411b8239145e3bbc0c48065027a06a41a78017009a1d2c0db802f076a00941d8402f8e9608a42fc825f0246049411a802f016e04dc0998135138e066453d402f96ee02d402c8075009e01dc01789c7011a05dc18b84d315c100be0178a6f01d62972027c01b023d005e019813d031206a408984870e06195c0b0801702320b5c014c0c7078a068a00bc4cb045217e412f831d03e2005c05880c0802f2ddc0b6400180ba003c1188237047228bc7778001002e00dc0908287029a140c0c482ef048204142d38615005205241d9837b0bc6031c16b826a8053007c16183b1042200962118234802f0004517805d046608c411b8eef00660094040810d0a06031c20583730592061c1a68333029e05e402b82eb002e0c6c014824f009e186c13f404f821a01741198eef0102140c0c38057068200e40ab800f04620a1411c86570e0614bc0e7804f012a00645d180d100aa2f740af806d03162c62027c503007208a42fc8261001201540538259005a03544f5808e805b297c53e8a5101ce29e2014c61503be17b2012c001145e01747778189004a140c014834d02920eb41da833506e6097c2018129063900a602e82370066009409e82ef0d8600040ab8eef0a0628bc119800f046206240048039027208e411480a9005a048c18e80c70052186c04580be80530c740f881230152140c019813d001200e432b87030a7a00a408c867b046a17e4386853f0a2a015412c804f02a2249c1a08a7114d609d4537405594c229cc5298a7b14fe290c0888a84809f09640a8892702e2271c535402d8636097c04281bd00322822014c61506ee0b0c16d85ec804b28bc02e800f03120004067834f004a0bbc02782890d8600b401481230ab61c340d4867a80530b5c12f80c706e600a2016c61506ee00a61d789ab067d00961a78033145e08dc11c823304620bac074818f05c606a40d186570e06121c0c383b1023a3bf2000ca2f00ba08cc0078231046e08e47778025006e0484143814d11b611bc09c89330302169c16b809300023dbc05c831d099602dc02f853f03e2026c42c8a7317022af40508bc6804b28bc02e8233001e08c411b823904523bbc019837508da054c62484c90302132c272853f0aaa1c2c03e82d7021a01045bb814b063a04f40f882ef05be1b0c0ae824f0232058c2fc8c2d076e009405b80550121009601280590daa1b445918b5b044a2b62012cb7700c602cc62f810916fd003e517800f02623bac01880138b4600d406380250cee0f44009400f945e01741188233001e0a6c0868025818e0a04014400f801e17e402e8237047208c40168a2f1dde009435f86bb0dc20bbc0338503027a00cc0c4811903760a841b0864704fa0fcc381406780ba08cc11b8025001e08c40168a2f02aa04841a781a50dc217e4383828102ea333c1e880c7046a3b92012c00f0bf2017411b8239046608c40168a2f02aa3bbc0c48281004a140c033824105de064c0d88235058603fa033c5a30b3a06ec157836105ae052406383b30cee10bc3864025846608c45178281046e0484067834f0b46060c36382eb03260a24063806b05ae0aba007c05d046608c4517800f00ce0a6c0868707050200940634067801e1afc17786e10d76017411b8239046608c40168eef00ce140c09e803302021c1c38482810f4a19040e1801f199e02b40c3406780e601741198237001e1afc1778113047208c40168a2f02aa3bbc090812b013a03041a786bd0196132c24687010e0e0a0403340cb8dc208a40588707050207c40ba831d07a20702058c0b7016230445c48ac317d6036460040c181fa305c5fa84d5150901ce02e8233046e003c35f82ef0dc21b3c11c8231045200b451781551dde030401c813d02021c1c3848281038601ca060c05d046608dc00786bf05de08e4118802d145e0554090812b069e027437086cf0d7a08a405a87070502019c380848d0996016205ac1f7009502761e98164801f01741198231145e0a04007829b021a031c014c677004b0f440ba400f945e01741198231050208dc11c8229005a055c0aa8eef0272062404e80b7005200e42818025001e05240d8809105de044c09e824100ca00cc2ce80c3070203fc0c3825f06820c740f8803a814331ec5fd403b80be02d40588bce804b3bbc01680290a0600e404e8a2f00ba062409c823304620a0411b823902ae055405480c3018e08d416b831d03e2012401d870b0ab600940d5861506c20e041d6403b9dde28bc0aa802d00ba08cc11c831d03e201242818189027208c411b81570e1a00ec00680a0807702a428180390a7a1c0c3158241001200ec3db8cd680932c740cf8a84805301741198eef013a02dc5178231050208dc11c8229005a055409080cf069e168c36382eb0326124c2488289018e156c38084cb05ae00a431f80fd063a0edc0f880b118222fac53d8049180102c602f86cb00aa) (ReplayFast.packedGroup 5 0x5ac09a400d801a005c037819c801708a42658575063a0afc12e825f012e001c0998a85146e002c50d400f945e00040778069000a08e411b8003028a08c4052814d05de002437186cf0d7604140808529022608cc46d80a3045200bc77781c7003e1c1c3848281021618ec3208701076e15fc0f880150af601bc2658017000e28245348a53146e29ec0c88a42800f003c09d8006802f00340d08167002e259423e87f90ffa209c3ad88c902fa2fbc0a18b5e801b003409d8070802b333c05783af099617e4007801514d2294c53d89c31485005602f80b7002a005e5598b6f16022e4c5df81150132069c67f401592ca03d2009cab316de2efc08a81a71b31003e0068059000d00360208059035e00345e88bb7167a2f345b68bbd0b0e1e1417089e4801b2f6c23e87f9104e090c2db8785068e2e92004c0c70482154c37985a6800b000c517800101de00bc0348eef05e60bb408186bf0d860b9c0a6804501da02ec02d80c70392036c02981b905923fc42a980dd057e0b3c18d828101f21c342bf8581032617e432c89df0a66132c0028137026604d40cc800e800b09640028051000f2234016400584b22ddc00d800501ee2e843d58220800b0314375883d11fd000e517800101de00bc0348eef006a00cc01180a5027a00840f182f305de028c11486c505be1afc361818d01da055c063801303720a04164824f0816154c1b9870d0cb2277c19f8341069a195c381800304ba09841cf831d03e2001c00c8049000a00742fd8beb179e134453d4005803200140b3815f0bf62c62003c095032a26e400e86d7002a00345bb80410086162c064896509a218445f540038682055c00183b3001217e400389b9002a00365348a5314f600345414015976a07640a381d6800f2ddc0538007001f29a45298a7b001b011c521400784b205fc01640038682132c0b1839d0aea0afc0b78003003200165348a5314f61ce454140038106005407180a703aa001c002803d0006035c1dd83e31292284c1398d408003000403f803f0002034c0988a2f00620184775821300fe003c0158233014600341a680170d7e00a41774017818e0b241e28402801b01fc1098eeb00c204c4018802b046600d4012800d018e04e400b402b85da045c36286c3059e031c09c8373002e01ec012c6570515005e2ab811a8003003c5178eef00ba08c41198239046e0a1400086bf0dc21b8c1778157002e00dc0908287020200e4281818900ca06a4012803b02320b5c12880c7024e3b2c1e38019005603040968a7b14fe0504541403b8dc206240d486e30a0600e408986cf0d7a08a42fc825f01860c741c081f10e12)) (q (ReplayFast.packedGroup 4 0x40778005000601fc0088078800b031c08580aa800728bc00080ef005e01a47778003000a08a41188233047208dc0a280a5029a0bbc0898105020214a400486cf0dc6003c0638b77088a154c00385330af6132c005800d15062a145048a69146e29ec50d8a7f144e162432d81a704f1003600c817f14a2297c53e8a790f0e30ea005c001145e01a4077802f001e031c2228553000e14cc2bd84cb0afe07c40028239046e000c0a28231014a053417780090dc6041408085290466236c777800b02ce068400685fb17a62b1c6028c7b1719003607780c7088a154c299857b099615fc3d981130452004c006812f0636058a006c8290ff6277c006896508f9004e35c88c9184900365e98bd70cb6004a005c001145e01a4077802f001e031c2228553000e14cc2bd84cb000600140a28237029a0bbc08281010a522ddc11c82330462029400486cf022608a400c81510016006405e400b803202cc00589eb020d002e3fc88270d72090a003c001145e01a4077802f001e031c2a98445000a08e411985a5046e000c0a28231014a053417780090dc61b3c08281010a52044c777804111b6028c114801f0cae0f6c381800b0b0207c40068015000e02245238027010d00565418a0914c229a451b8a7b1486033450d400d801a26e400e819b0086) (ReplayFast.packedGroup 0 0x145e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29220 : (runProg 6 (evenMask 217) (s29220,get4 s29220 0) p29220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [57] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h64 h84 h90 h94 h95 h96 h100 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u96 Z3294 96) 126) 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s29220 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 Z796 96),Z4742,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1971,Z5826,Z1971,Z1971⟩,⟨Z2677,Z7428,Z2677,Z2677⟩⟩,⟨⟨Z194,Z3881,Z194,Z194⟩,⟨(R (R Z1070 u87 87) u93 93),Z4898,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R Z2161 u46 46),Z6749,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2885,Z7835,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z418 65),Z4226,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u28 (R Z1417 u26 26) 28) u32 32),Z5275,(R (R u28 (R Z1417 u26 26) 28) u32 32),(R (R u28 (R Z1417 u26 26) 28) u32 32)⟩,⟨(R u100 Z2288 100),Z6902,(R u100 Z2288 100),(R u100 Z2288 100)⟩,(R u126 Z3207 126)⟩,⟨⟨Z574,Z4568,Z574,Z574⟩,⟨Z1817,(R Z5570 u93 93),Z1817,Z1817⟩,⟨(R Z2505 u128 128),Z7114,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3775,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R Z4806 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2007 71),Z5860,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2735,Z7552,Z2735,Z2735⟩⟩,⟨⟨Z293,Z4012,Z293,Z293⟩,⟨Z1103,(R Z4974 u93 93),Z1103,Z1103⟩,⟨Z2207,Z6777,Z2207,Z2207⟩,(R u57 Z2933 57)⟩,⟨⟨Z462,(R Z4336 u91 91),Z462,Z462⟩,⟨(R u1 Z1663 1),(R (R Z5425 u91 91) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2344 u125 125),Z6930,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3337⟩,⟨⟨Z600,Z4624,Z600,Z600⟩,⟨(R u100 Z1860 100),Z5740,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u121 Z2548 121),Z7195,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3808,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z935,Z4856,Z935,Z935⟩,⟨(R Z2055 u36 36),Z6183,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R Z2771 u125 125),Z7628,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4042,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1198,Z5044,Z1198,Z1198⟩,⟨Z2237,Z6833,Z2237,Z2237⟩,(R u121 Z2961 121)⟩,⟨⟨Z500,(R Z4380 u93 93),Z500,Z500⟩,⟨Z1712,(R Z5474 u91 91),Z1712,Z1712⟩,⟨Z2402,Z6980,Z2402,Z2402⟩,Z3390⟩,⟨⟨Z657,Z4662,Z657,Z657⟩,⟨Z1894,Z5768,Z1894,Z1894⟩,⟨(R Z2612 u122 122),Z7244,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1012 84),Z4874,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u57 Z2100 57),Z6511,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2832,Z7718,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z362 71),Z4102,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),(R Z5228 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2267 u36 36),Z6884,(R Z2267 u36 36),(R Z2267 u36 36)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z551,Z4516,Z551,Z551⟩,⟨Z1763,(R Z5503 u91 91),Z1763,Z1763⟩,⟨Z2461,Z7034,Z2461,Z2461⟩,Z3446⟩,⟨⟨(R Z704 u94 94),Z4698,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1925,Z5799,Z1925,Z1925⟩,⟨Z2652,Z7303,Z2652,Z2652⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3737,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z801 96),Z4749,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1975,Z5835,Z1975,Z1975⟩,⟨(R (R Z2692 u20 20) u36 36),Z7474,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3966,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,Z4927,Z1076,Z1076⟩,⟨Z2177,Z6756,Z2177,Z2177⟩,⟨(R (R Z2900 u54 54) u64 64),Z7845,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4234,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1464,Z5283,Z1464,Z1464⟩,⟨Z2313,Z6910,Z2313,Z2313⟩,(R u127 (R u95 Z3256 95) 127)⟩,⟨⟨Z581,Z4576,Z581,Z581⟩,⟨(R u100 Z1848 100),(R Z5575 u93 93),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u57 Z2512 57),Z7158,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3782,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z864,(R Z4815 u93 93),Z864,Z864⟩,⟨(R u71 Z2016 71),Z5869,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2744 u54 54),Z7606,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z298,Z4022,Z298,Z298⟩,⟨(R Z1123 u94 94),Z5009,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2220,Z6786,Z2220,Z2220⟩,(R u57 Z2939 57)⟩,⟨⟨(R u90 Z472 90),(R Z4345 u91 91),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u1 Z1675 1),(R Z5455 u91 91),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2377 126),Z6941,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3355⟩,⟨⟨Z611,Z4632,Z611,Z611⟩,⟨(R u100 Z1864 100),Z5748,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2560,Z7200,Z2560,Z2560⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z942 u20 20),Z4861,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u100 Z2067 100),Z6209,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 Z2807 126),Z7662,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z334,(R Z4064 u91 91),Z334,Z334⟩,⟨(R Z1206 u32 32),Z5051,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2241,Z6865,Z2241,Z2241⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z515,(R Z4394 u93 93),Z515,Z515⟩,⟨(R Z1734 u36 36),(R Z5479 u91 91),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2426 u63 63),Z7011,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3415⟩,⟨⟨(R Z677 u46 46),Z4674,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1902,Z5774,Z1902,Z1902⟩,⟨Z2623,Z7272,Z2623,Z2623⟩,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3862,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4881,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u121 Z2119 121),Z6716,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2850 u63 63),Z7722,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4112,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5232 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2272,Z6888,Z2272,Z2272⟩,(R u28 Z3091 28)⟩,⟨⟨Z555,Z4532,Z555,Z555⟩,⟨(R Z1787 u36 36),(R Z5545 u93 93),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7047,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3454⟩,⟨⟨(R u7 Z716 7),Z4703,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5804,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2658,Z7347,Z2658,Z2658⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3750,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,Z4775,Z811,Z811⟩,⟨(R u7 Z1986 7),Z5841,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u100 Z2700 100),Z7478,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3984,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1081,Z4933,Z1081,Z1081⟩,⟨(R Z2186 u122 122),Z6760,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z2911⟩,⟨⟨Z436,Z4248,Z436,Z436⟩,⟨Z1472,Z5296,Z1472,Z1472⟩,⟨(R Z2320 u46 46),Z6914,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3318⟩,⟨⟨Z590,Z4592,Z590,Z590⟩,⟨(R u100 Z1852 100),(R Z5584 u93 93),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u57 Z2524 57),Z7173,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3793,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 (R u84 Z892 84) 90),(R Z4820 u93 93),(R u90 (R u84 Z892 84) 90),(R u90 (R u84 Z892 84) 90)⟩,⟨(R u71 Z2022 71),Z6029,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2751,Z7616,Z2751,Z2751⟩⟩,⟨⟨(R u7 Z306 7),Z4029,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1128 u94 94),Z5018,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2226,Z6791,Z2226,Z2226⟩,(R u57 Z2943 57)⟩,⟨⟨(R u90 Z480 90),(R Z4350 u91 91),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u65 Z1694 65),(R Z5462 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2386 126),Z6963,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3375⟩,⟨⟨Z632,Z4642,Z632,Z632⟩,⟨(R u100 Z1868 100),Z5755,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R Z2582 u54 54),Z7221,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3828,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z997 84),Z4865,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u100 Z2074 100),Z6281,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 Z2815 126),Z7674,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4084,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1221 84),(R Z5212 u91 91),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2246,Z6871,Z2246,Z2246⟩,(R u57 Z3020 57)⟩,⟨⟨Z523,(R Z4402 u93 93),Z523,Z523⟩,⟨(R u100 Z1741 100),(R Z5491 u91 91),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u127 Z2433 127),Z7023,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3424⟩,⟨⟨Z689,Z4681,Z689,Z689⟩,⟨Z1909,Z5780,Z1909,Z1909⟩,⟨Z2635,Z7278,Z2635,Z2635⟩,Z3647⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3868,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1025,Z4886,Z1025,Z1025⟩,⟨(R u121 Z2126 121),Z6727,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 Z2859 127),Z7818,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4196 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5266,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u100 Z2277 100),Z6894,(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨(R u28 Z560 28),Z4548,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1791,(R Z5553 u93 93),Z1791,Z1791⟩,⟨Z2487,Z7062,Z2487,Z2487⟩,Z3469⟩,⟨⟨Z758,Z4712,Z758,Z758⟩,⟨Z1953,Z5811,Z1953,Z1953⟩,⟨Z2662,Z7384,Z2662,Z2662⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),Z4781,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1993 7),Z5853,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u100 (R u84 Z2708 84) 100),Z7506,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨Z267,(R Z3996 u93 93),Z267,Z267⟩,⟨Z1090,(R Z4957 u91 91),Z1090,Z1090⟩,⟨Z2194,Z6767,Z2194,Z2194⟩,(R Z2926 u128 128)⟩,⟨⟨Z453,(R Z4328 u91 91),Z453,Z453⟩,⟨(R u62 Z1520 62),Z5305,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2332,Z6924,Z2332,Z2332⟩,Z3325⟩,⟨⟨(R Z596 u92 92),Z4603,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u100 Z1856 100),Z5723,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u121 Z2541 121),Z7187,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3527⟩⟩,⟨⟨⟨Z35,Z3801,Z35,Z35⟩,⟨(R u90 (R u84 Z905 84) 90),Z4849,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨Z2044,Z6079,Z2044,Z2044⟩,⟨(R Z2766 u125 125),Z7620,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z4034,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),Z5031,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2233,Z6811,Z2233,Z2233⟩,(R u57 Z2948 57)⟩,⟨⟨(R u90 Z485 90),(R Z4358 u91 91),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u65 Z1701 65),(R Z5468 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2393 126),Z6971,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3384⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4654,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1876,Z5759,Z1876,Z1876⟩,⟨Z2602,Z7226,Z2602,Z2602⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3837,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1003 84),Z4870,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u57 Z2086 57),Z6469,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2825,Z7683,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z342 7),Z4094,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 (R u84 Z1226 84) 96),(R Z5217 u91 91),(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨Z2254,Z6876,Z2254,Z2254⟩,(R u57 Z3034 57)⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4410 u93 93),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u100 Z1752 100),(R Z5497 u91 91),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u127 Z2444 127),Z7027,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3430⟩,⟨⟨(R Z699 u94 94),Z4686,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1921,Z5786,Z1921,Z1921⟩,⟨Z2646,Z7285,Z2646,Z2646⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3876,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1046,Z4891,Z1046,Z1046⟩,⟨Z2151,Z6733,Z2151,Z2151⟩,⟨(R u127 Z2868 127),Z7822,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4216,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1350 28),Z5271,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u100 Z2282 100),Z6898,(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u28 Z565 28),Z4560,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u100 Z1796 100),(R Z5563 u93 93),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2498,Z7078,Z2498,Z2498⟩,Z3473⟩,⟨⟨Z780,Z4724,Z780,Z780⟩,⟨Z1963,Z5820,Z1963,Z1963⟩,⟨Z2666,Z7393,Z2666,Z2666⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3727,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z798 96),Z4744,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1972,Z5829,Z1972,Z1972⟩,⟨(R (R Z2689 u20 20) u36 36),Z7438,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3895,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1073 u87 87) u93 93),Z4899,(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,⟨(R Z2162 u46 46),Z6750,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2888,Z7836,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z421 65),Z4228,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z5278,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨Z2291,Z6904,Z2291,Z2291⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z576,Z4570,Z576,Z576⟩,⟨(R u100 Z1845 100),(R Z5572 u93 93),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2506 u128 128),Z7122,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3776,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z4807 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2010 71),Z5863,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2740 u54 54),Z7553,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨Z294,Z4014,Z294,Z294⟩,⟨Z1114,(R Z4975 u93 93),Z1114,Z1114⟩,⟨Z2212,Z6780,Z2212,Z2212⟩,(R u57 Z2935 57)⟩,⟨⟨(R Z464 u26 26),(R Z4340 u91 91),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u1 Z1666 1),(R (R Z5426 u91 91) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2345 u125 125),Z6934,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3351⟩,⟨⟨Z602,Z4626,Z602,Z602⟩,⟨(R u100 Z1861 100),Z5741,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u121 Z2550 121),Z7196,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3809,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z938 u20 20),Z4857,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u100 Z2057 100),Z6187,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u126 Z2800 126),Z7635,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4044,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5045,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2238,Z6857,Z2238,Z2238⟩,(R u121 Z2962 121)⟩,⟨⟨Z503,(R Z4382 u93 93),Z503,Z503⟩,⟨Z1717,(R Z5475 u91 91),Z1717,Z1717⟩,⟨Z2408,Z6986,Z2408,Z2408⟩,Z3408⟩,⟨⟨Z663,Z4664,Z663,Z663⟩,⟨Z1897,Z5769,Z1897,Z1897⟩,⟨Z2613,Z7266,Z2613,Z2613⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3859,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1015 84),Z4876,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u121 Z2112 121),Z6519,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2846 u63 63),Z7719,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4103,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1253 57),(R Z5229 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2269,Z6885,Z2269,Z2269⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u28 Z552 28),Z4524,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1765,(R Z5506 u91 91),Z1765,Z1765⟩,⟨Z2463,Z7038,Z2463,Z2463⟩,Z3449⟩,⟨⟨(R u7 Z707 7),Z4699,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1928,Z5800,Z1928,Z1928⟩,⟨Z2655,Z7314,Z2655,Z2655⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3738,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u96 Z803 96),(R Z4770 u93 93),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1977,Z5838,Z1977,Z1977⟩,⟨(R u100 Z2695 100),Z7475,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3974,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,Z4930,Z1077,Z1077⟩,⟨Z2180,Z6757,Z2180,Z2180⟩,⟨(R (R Z2902 u54 54) u64 64),Z7846,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4235,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1469 u31 31),Z5285,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R Z2316 u46 46),Z6911,(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R u127 (R u95 Z3257 95) 127)⟩,⟨⟨Z583,Z4578,Z583,Z583⟩,⟨(R u100 Z1849 100),(R Z5578 u93 93),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u57 Z2518 57),Z7159,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3783,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4816 u93 93),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u71 Z2018 71),Z5963,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2746,Z7607,Z2746,Z2746⟩⟩,⟨⟨(R u7 Z302 7),Z4024,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1124 u94 94),Z5010,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2222,Z6787,Z2222,Z2222⟩,(R u57 Z2940 57)⟩,⟨⟨(R u90 Z476 90),(R Z4346 u91 91),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1680,(R Z5458 u91 91),Z1680,Z1680⟩,⟨(R u126 Z2380 126),Z6942,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3357⟩,⟨⟨Z620,Z4636,Z620,Z620⟩,⟨(R u100 Z1865 100),Z5750,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2563,Z7209,Z2563,Z2563⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,Z4862,Z943,Z943⟩,⟨(R u100 Z2069 100),Z6245,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u126 Z2809 126),Z7665,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4068 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5052,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2242,Z6868,Z2242,Z2242⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z517,(R Z4396 u93 93),Z517,Z517⟩,⟨(R Z1735 u36 36),(R Z5482 u91 91),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2427 u63 63),Z7014,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3418⟩,⟨⟨(R Z678 u46 46),Z4675,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1903,Z5775,Z1903,Z1903⟩,⟨Z2629,Z7274,Z2629,Z2629⟩,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3863,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1021 84) u92 92),Z4883,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u121 Z2121 121),Z6723,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2851 u63 63),Z7723,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z367 71),Z4114,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u90 Z1322 90),(R Z5233 u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u100 Z2273 100),Z6889,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u28 Z556 28),Z4535,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1788 u36 36),(R Z5547 u93 93),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7049,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3456⟩,⟨⟨(R u7 Z720 7),Z4704,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5805,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2659,Z7371,Z2659,Z2659⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),Z4776,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1987 7),Z5844,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u84 Z2701 84),Z7484,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z247,(R Z3990 u91 91),Z247,Z247⟩,⟨Z1082,Z4934,Z1082,Z1082⟩,⟨(R Z2187 u122 122),Z6762,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z2914⟩,⟨⟨Z440,(R (R Z4314 u91 91) u93 93),Z440,Z440⟩,⟨(R Z1473 u31 31),Z5298,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2321,Z6916,Z2321,Z2321⟩,Z3319⟩,⟨⟨(R Z593 u92 92),Z4594,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u100 Z1853 100),Z5715,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u57 Z2525 57),Z7176,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3795,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 (R u84 Z901 84) 90),(R Z4822 u93 93),(R u90 (R u84 Z901 84) 90),(R u90 (R u84 Z901 84) 90)⟩,⟨(R u71 Z2023 71),Z6031,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2757,Z7617,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z310 7),Z4030,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1132 7),Z5019,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2228,Z6792,Z2228,Z2228⟩,(R u57 Z2945 57)⟩,⟨⟨Z481,(R Z4351 u91 91),Z481,Z481⟩,⟨(R u65 Z1695 65),(R Z5464 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2388 126),Z6964,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3376⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4644,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u100 Z1869 100),Z5756,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2584,Z7222,Z2584,Z2584⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z999 84),Z4866,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u100 Z2075 100),Z6325,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u126 Z2816 126),Z7675,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4086,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 Z1222 96),(R Z5213 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2248,Z6872,Z2248,Z2248⟩,(R u57 Z3021 57)⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4403 u93 93),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1743,(R Z5494 u91 91),Z1743,Z1743⟩,⟨(R u127 Z2435 127),Z7024,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3425⟩,⟨⟨Z691,Z4682,Z691,Z691⟩,⟨Z1914,Z5781,Z1914,Z1914⟩,⟨Z2637,Z7279,Z2637,Z2637⟩,Z3649⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3873,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1027,Z4887,Z1027,Z1027⟩,⟨(R u121 Z2128 121),Z6729,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 Z2862 127),Z7819,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z386,(R Z4200 u93 93),Z386,Z386⟩,⟨(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),Z5268,(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122)⟩,⟨Z2278,Z6895,Z2278,Z2278⟩,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨(R u28 Z562 28),Z4554,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u100 Z1792 100),(R Z5556 u93 93),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2489,Z7064,Z2489,Z2489⟩,Z3470⟩,⟨⟨Z771,Z4714,Z771,Z771⟩,⟨Z1955,Z5812,Z1955,Z1955⟩,⟨Z2663,Z7385,Z2663,Z2663⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),Z4782,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1995 7),Z5854,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u100 (R u84 Z2711 84) 100),Z7516,(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩⟩,⟨⟨Z268,Z4006,Z268,Z268⟩,⟨(R Z1098 u54 54),(R Z4960 u91 91),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2196,Z6768,Z2196,Z2196⟩,(R Z2928 u128 128)⟩,⟨⟨Z455,(R Z4330 u91 91),Z455,Z455⟩,⟨(R u96 (R u95 Z1640 95) 96),Z5308,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2334,Z6926,Z2334,Z2334⟩,Z3326⟩,⟨⟨(R Z597 u92 92),Z4610,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u100 Z1857 100),Z5730,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u121 Z2542 121),Z7188,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3803,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z906 84),Z4852,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2046,Z6083,Z2046,Z2046⟩,⟨(R Z2767 u125 125),Z7621,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z4036,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),Z5039,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2234,Z6812,Z2234,Z2234⟩,(R u121 Z2955 121)⟩,⟨⟨(R u90 Z486 90),(R Z4360 u91 91),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u65 Z1703 65),(R Z5469 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2394 126),Z6974,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3385⟩,⟨⟨Z652,Z4655,Z652,Z652⟩,⟨Z1879,Z5762,Z1879,Z1879⟩,⟨(R Z2608 u122 122),Z7232,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3839,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1006 84),Z4871,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u57 Z2089 57),Z6471,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2826,Z7706,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z343 7),Z4096,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1227 84),(R Z5219 u91 91),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2255,Z6878,Z2255,Z2255⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z546,(R Z4412 u93 93),Z546,Z546⟩,⟨(R u100 Z1753 100),(R Z5499 u91 91),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2449 u79 79),Z7028,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3439⟩,⟨⟨(R Z701 u94 94),Z4688,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1922,Z5793,Z1922,Z1922⟩,⟨Z2647,Z7288,Z2647,Z2647⟩,Z3665⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3877,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1047,Z4892,Z1047,Z1047⟩,⟨(R Z2157 u46 46),Z6742,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z2874 u87 87),Z7825,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R u1 Z398 1),Z4218,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1367 u31 31),Z5272,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u100 Z2283 100),Z6899,(R u100 Z2283 100),(R u100 Z2283 100)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u28 Z566 28),Z4562,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u100 Z1797 100),(R Z5564 u93 93),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2501 u128 128),Z7089,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3475⟩,⟨⟨(R Z781 u32 32),Z4734,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1965,Z5821,Z1965,Z1965⟩,⟨Z2667,Z7395,Z2667,Z2667⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z799,Z4745,Z799,Z799⟩,⟨Z1973,Z5830,Z1973,Z1973⟩,⟨(R (R Z2690 u20 20) u36 36),Z7462,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3914 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1074 u93 93),Z4901,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2166,Z6751,Z2166,Z2166⟩,⟨Z2897,Z7838,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z422 65),Z4230,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u28 (R (R Z1420 u20 20) u26 26) 28) u32 32),Z5279,(R (R u28 (R (R Z1420 u20 20) u26 26) 28) u32 32),(R (R u28 (R (R Z1420 u20 20) u26 26) 28) u32 32)⟩,⟨Z2295,Z6905,Z2295,Z2295⟩,(R u127 Z3254 127)⟩,⟨⟨Z577,Z4571,Z577,Z577⟩,⟨(R u100 Z1846 100),(R Z5573 u93 93),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2507,Z7124,Z2507,Z2507⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3778,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R Z4810 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2012 71),Z5864,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2741 u54 54),Z7572,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z295,Z4018,Z295,Z295⟩,⟨Z1118,(R Z4976 u93 93),Z1118,Z1118⟩,⟨Z2213,Z6781,Z2213,Z2213⟩,(R u57 Z2936 57)⟩,⟨⟨(R u90 Z469 90),(R Z4342 u91 91),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u1 Z1669 1),(R (R Z5427 u91 91) u93 93),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2346 u125 125),Z6939,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3352⟩,⟨⟨Z605,Z4628,Z605,Z605⟩,⟨(R u100 Z1862 100),Z5744,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u121 Z2551 121),Z7197,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z940 u20 20),Z4859,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z2061 100),Z6191,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u126 Z2803 126),Z7637,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4056,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1204 u20 20) u32 32),Z5048,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2239,Z6858,Z2239,Z2239⟩,(R u121 Z2963 121)⟩,⟨⟨Z512,(R Z4384 u93 93),Z512,Z512⟩,⟨Z1720,(R Z5476 u91 91),Z1720,Z1720⟩,⟨(R Z2422 u63 63),Z6987,(R Z2422 u63 63),(R Z2422 u63 63)⟩,Z3412⟩,⟨⟨(R Z675 u46 46),Z4666,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1898,Z5771,Z1898,Z1898⟩,⟨Z2619,Z7267,Z2619,Z2619⟩,Z3627⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3860,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4879,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u121 Z2115 121),Z6713,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2848,Z7720,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z364 71),Z4108,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1254 57),(R Z5230 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u100 Z2270 100),Z6886,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u121 Z3058 121)⟩,⟨⟨Z553,Z4528,Z553,Z553⟩,⟨Z1777,(R Z5540 u93 93),Z1777,Z1777⟩,⟨Z2472,Z7040,Z2472,Z2472⟩,Z3451⟩,⟨⟨(R u7 Z710 7),Z4700,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1931,Z5802,Z1931,Z1931⟩,⟨Z2656,Z7326,Z2656,Z2656⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 Z804 96),Z4773,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u7 Z1981 7),Z5839,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u84 Z2696 84),Z7476,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3976,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1078,Z4931,Z1078,Z1078⟩,⟨(R Z2183 u122 122),Z6758,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7851,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4242,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1470 u31 31),Z5290,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2318 u46 46),Z6912,(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨Z585,Z4582,Z585,Z585⟩,⟨(R u100 Z1850 100),(R Z5579 u93 93),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u57 Z2521 57),Z7161,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3784,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z887 u20 20),(R Z4817 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z2019 71),Z5965,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2748,Z7612,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z304 7),Z4026,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1126 u94 94),Z5012,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2223,Z6788,Z2223,Z2223⟩,(R u57 Z2941 57)⟩,⟨⟨(R u90 Z478 90),(R Z4347 u91 91),(R u90 Z478 90),(R u90 Z478 90)⟩,⟨(R u65 Z1689 65),(R Z5459 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2382 126),Z6953,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3359⟩,⟨⟨Z621,Z4638,Z621,Z621⟩,⟨(R u100 Z1866 100),Z5753,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2576,Z7219,Z2576,Z2576⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z947 84),Z4863,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2070,Z6269,Z2070,Z2070⟩,⟨(R u126 Z2812 126),Z7667,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4080,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1208 u20 20) u32 32),Z5054,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2243,Z6869,Z2243,Z2243⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z518,(R Z4398 u93 93),Z518,Z518⟩,⟨(R u100 Z1739 100),(R Z5485 u91 91),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2428,Z7016,Z2428,Z2428⟩,Z3420⟩,⟨⟨Z680,Z4676,Z680,Z680⟩,⟨Z1905,Z5776,Z1905,Z1905⟩,⟨Z2632,Z7275,Z2632,Z2632⟩,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3864,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1022 84) u92 92),Z4884,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u121 Z2123 121),Z6725,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u127 Z2853 127),Z7728,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4116,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),Z5258,(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122)⟩,⟨Z2275,Z6890,Z2275,Z2275⟩,(R (R Z3118 u122 122) u128 128)⟩,⟨⟨Z557,Z4544,Z557,Z557⟩,⟨(R Z1789 u36 36),(R Z5548 u93 93),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7053,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3458⟩,⟨⟨(R u7 Z723 7),Z4710,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5808,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2660,Z7377,Z2660,Z2660⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),Z4777,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1990 7),Z5845,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u100 (R u84 Z2702 84) 100),Z7486,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨Z261,(R Z3992 u91 91),Z261,Z261⟩,⟨Z1087,Z4935,Z1087,Z1087⟩,⟨(R Z2188 u122 122),Z6763,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z2916⟩,⟨⟨Z444,(R (R Z4316 u91 91) u93 93),Z444,Z444⟩,⟨(R u62 Z1509 62),Z5301,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2323,Z6919,Z2323,Z2323⟩,Z3322⟩,⟨⟨Z594,Z4598,Z594,Z594⟩,⟨(R u100 Z1854 100),Z5718,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u121 Z2535 121),Z7181,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3799,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z903 84),(R Z4823 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2030,Z6035,Z2030,Z2030⟩,⟨Z2761,Z7618,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z314 7),Z4031,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),Z5022,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2230,Z6799,Z2230,Z2230⟩,(R u57 Z2946 57)⟩,⟨⟨(R u90 Z482 90),(R Z4352 u91 91),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R u65 Z1698 65),(R Z5466 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2390 126),Z6965,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3378⟩,⟨⟨(R Z647 u79 79),Z4650,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u100 Z1870 100),Z5757,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R Z2585 u54 54),Z7223,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1000 84),Z4868,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2080,Z6377,Z2080,Z2080⟩,⟨(R u126 Z2818 126),Z7676,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4088,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 Z1223 96),(R Z5215 u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2249,Z6873,Z2249,Z2249⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z541 u79 79),(R Z4404 u93 93),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u100 Z1749 100),(R Z5495 u91 91),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u127 Z2439 127),Z7025,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3427⟩,⟨⟨Z693,Z4683,Z693,Z693⟩,⟨Z1919,Z5783,Z1919,Z1919⟩,⟨Z2642,Z7281,Z2642,Z2642⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3874,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1028,Z4889,Z1028,Z1028⟩,⟨Z2136,Z6731,Z2136,Z2136⟩,⟨Z2863,Z7820,Z2863,Z2863⟩⟩,⟨⟨Z387,Z4212,Z387,Z387⟩,⟨(R u28 Z1343 28),Z5269,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u100 Z2279 100),Z6896,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨(R u28 Z563 28),Z4556,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u100 Z1793 100),(R Z5560 u93 93),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2493,Z7070,Z2493,Z2493⟩,Z3471⟩,⟨⟨Z773,Z4716,Z773,Z773⟩,⟨Z1961,Z5814,Z1961,Z1961⟩,⟨Z2664,Z7386,Z2664,Z2664⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R Z4803 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1996 7),Z5857,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u100 (R u84 Z2712 84) 100),Z7540,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨Z269,Z4008,Z269,Z269⟩,⟨(R Z1101 u54 54),(R Z4963 u91 91),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2198,Z6773,Z2198,Z2198⟩,(R Z2929 u128 128)⟩,⟨⟨Z458,(R Z4332 u91 91),Z458,Z458⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),Z5310,(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,⟨Z2336,Z6927,Z2336,Z2336⟩,Z3327⟩,⟨⟨(R Z598 u92 92),Z4614,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u100 Z1858 100),Z5734,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u121 Z2544 121),Z7189,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3805,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z908 90),Z4853,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z2052 u36 36),Z6087,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z2769 u125 125),Z7622,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4037,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),Z5040,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2235,Z6817,Z2235,Z2235⟩,(R u121 Z2956 121)⟩,⟨⟨Z488,(R Z4362 u91 91),Z488,Z488⟩,⟨(R u65 Z1704 65),(R Z5470 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2396,Z6976,Z2396,Z2396⟩,Z3386⟩,⟨⟨Z653,Z4658,Z653,Z653⟩,⟨Z1888,Z5765,Z1888,Z1888⟩,⟨(R Z2610 u122 122),Z7234,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3840,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1008 84),Z4872,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u57 Z2091 57),Z6479,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2829,Z7707,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z344 7),Z4098,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 Z1228 96),(R Z5220 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2258,Z6879,Z2258,Z2258⟩,(R u121 Z3046 121)⟩,⟨⟨Z547,(R Z4414 u93 93),Z547,Z547⟩,⟨(R u100 Z1754 100),(R Z5500 u91 91),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2454,Z7029,Z2454,Z2454⟩,Z3441⟩,⟨⟨(R Z702 u94 94),Z4695,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1923,Z5794,Z1923,Z1923⟩,⟨Z2649,Z7295,Z2649,Z2649⟩,Z3670⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3878,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1048,Z4895,Z1048,Z1048⟩,⟨(R Z2159 u46 46),Z6744,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2878,Z7833,Z2878,Z2878⟩⟩,⟨⟨Z410,Z4220,Z410,Z410⟩,⟨(R u28 Z1404 28),Z5273,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u100 Z2285 100),Z6900,(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R u62 Z3183 62)⟩,⟨⟨Z568,Z4564,Z568,Z568⟩,⟨(R u100 Z1799 100),(R Z5566 u93 93),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2503 u128 128),Z7101,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3489⟩,⟨⟨(R Z783 u32 32),(R Z4737 u93 93),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1966,Z5824,Z1966,Z1966⟩,⟨Z2668,Z7405,Z2668,Z2668⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z800 96),Z4748,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1974,Z5832,Z1974,Z1974⟩,⟨(R (R Z2691 u20 20) u36 36),Z7468,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3955,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1075 u87 87) u93 93),(R Z4922 u91 91),(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,⟨Z2175,Z6753,Z2175,Z2175⟩,⟨(R (R Z2899 u54 54) u64 64),Z7844,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4232,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1455,Z5282,Z1455,Z1455⟩,⟨Z2310,Z6909,Z2310,Z2310⟩,(R u127 (R u95 Z3255 95) 127)⟩,⟨⟨Z579,Z4574,Z579,Z579⟩,⟨(R u100 Z1847 100),(R Z5574 u93 93),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u57 Z2509 57),Z7152,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3780,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z859,(R Z4811 u91 91),Z859,Z859⟩,⟨(R u71 Z2013 71),Z5866,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2743 u54 54),Z7582,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨Z296,Z4020,Z296,Z296⟩,⟨Z1121,(R Z4977 u93 93),Z1121,Z1121⟩,⟨Z2217,Z6785,Z2217,Z2217⟩,(R u57 Z2938 57)⟩,⟨⟨Z470,(R Z4344 u91 91),Z470,Z470⟩,⟨(R u1 Z1672 1),(R (R Z5428 u91 91) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2347 u125 125),Z6940,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3353⟩,⟨⟨Z609,Z4631,Z609,Z609⟩,⟨(R u100 Z1863 100),Z5745,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2556,Z7198,Z2556,Z2556⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3821,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z941 u20 20),Z4860,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u100 Z2062 100),Z6207,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u126 Z2806 126),Z7661,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R Z4062 u91 91),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R Z1205 u20 20),Z5049,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2240,Z6863,Z2240,Z2240⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z514,(R Z4392 u93 93),Z514,Z514⟩,⟨Z1729,(R Z5478 u91 91),Z1729,Z1729⟩,⟨Z2423,Z7010,Z2423,Z2423⟩,Z3413⟩,⟨⟨(R Z676 u46 46),Z4668,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1899,Z5772,Z1899,Z1899⟩,⟨Z2620,Z7268,Z2620,Z2620⟩,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3861,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1018 84) u92 92),Z4880,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u121 Z2117 121),Z6715,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2849 u63 63),Z7721,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z365 71),Z4110,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5231 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2271,Z6887,Z2271,Z2271⟩,Z3071⟩,⟨⟨(R u28 Z554 28),Z4530,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1782,(R Z5542 u93 93),Z1782,Z1782⟩,⟨(R (R Z2475 u46 46) u64 64),Z7046,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3452⟩,⟨⟨(R u7 Z714 7),Z4702,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1937,Z5803,Z1937,Z1937⟩,⟨Z2657,Z7337,Z2657,Z2657⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3741,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z806 u79 79),Z4774,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u7 Z1984 7),Z5840,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u84 Z2699 84),Z7477,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3982,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,Z4932,Z1079,Z1079⟩,⟨(R Z2185 u122 122),Z6759,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z2910⟩,⟨⟨(R u65 Z431 65),Z4246,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1471 u31 31),Z5292,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2319 u46 46),Z6913,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3317⟩,⟨⟨Z587,Z4584,Z587,Z587⟩,⟨(R u100 Z1851 100),(R Z5581 u93 93),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u57 Z2522 57),Z7168,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4819 u93 93),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u71 Z2021 71),Z5971,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2749,Z7615,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z305 7),Z4028,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1127 u94 94),Z5014,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2224,Z6789,Z2224,Z2224⟩,(R u57 Z2942 57)⟩,⟨⟨Z479,(R Z4348 u91 91),Z479,Z479⟩,⟨(R u65 Z1692 65),(R Z5461 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2384 126),Z6959,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3373⟩,⟨⟨Z625,Z4640,Z625,Z625⟩,⟨(R u100 Z1867 100),Z5754,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R Z2581 u54 54),Z7220,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3827,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z969 u87 87) u91 91),Z4864,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2071,Z6271,Z2071,Z2071⟩,⟨(R u126 Z2813 126),Z7673,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4082,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u96 (R u84 Z1219 84) 96),(R (R Z5208 u91 91) u93 93),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2245,Z6870,Z2245,Z2245⟩,Z3018⟩,⟨⟨Z519,(R Z4400 u93 93),Z519,Z519⟩,⟨(R u100 Z1740 100),(R Z5488 u91 91),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u127 Z2430 127),Z7022,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3422⟩,⟨⟨Z682,Z4680,Z682,Z682⟩,⟨Z1908,Z5777,Z1908,Z1908⟩,⟨Z2633,Z7277,Z2633,Z2633⟩,Z3645⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨Z1023,Z4885,Z1023,Z1023⟩,⟨(R u121 Z2125 121),Z6726,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u127 Z2856 127),Z7729,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4194 u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),Z5264,(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122)⟩,⟨(R u100 Z2276 100),Z6893,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨(R u28 Z558 28),Z4546,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1790 u36 36),(R Z5549 u93 93),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2485,Z7056,Z2485,Z2485⟩,Z3465⟩,⟨⟨(R Z728 u31 31),Z4711,(R Z728 u31 31),(R Z728 u31 31)⟩,⟨Z1951,Z5809,Z1951,Z1951⟩,⟨Z2661,Z7383,Z2661,Z2661⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),Z4778,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1992 7),Z5850,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u100 Z2704 100),Z7495,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨Z264,(R Z3994 u93 93),Z264,Z264⟩,⟨Z1088,(R (R Z4952 u91 91) u93 93),Z1088,Z1088⟩,⟨Z2189,Z6764,Z2189,Z2189⟩,Z2920⟩,⟨⟨Z447,(R Z4326 u91 91),Z447,Z447⟩,⟨(R u62 Z1510 62),Z5303,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2330,Z6920,Z2330,Z2330⟩,Z3323⟩,⟨⟨(R Z595 u92 92),Z4602,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u100 Z1855 100),Z5722,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u121 Z2538 121),Z7182,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3800,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 (R u84 Z904 84) 90),(R Z4824 u93 93),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z2038,Z6077,Z2038,Z2038⟩,⟨Z2764,Z7619,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z315 7),Z4033,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),Z5026,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2232,Z6800,Z2232,Z2232⟩,(R u57 Z2947 57)⟩,⟨⟨(R u90 Z483 90),(R Z4356 u91 91),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u65 Z1700 65),(R Z5467 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2391 126),Z6968,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3382⟩,⟨⟨(R Z650 u93 93),Z4652,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1871,Z5758,Z1871,Z1871⟩,⟨(R Z2586 u54 54),Z7225,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3833,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1002 84),Z4869,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2083,Z6379,Z2083,Z2083⟩,⟨Z2821,Z7677,Z2821,Z2821⟩⟩,⟨⟨(R u7 Z341 7),Z4092,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 (R u84 Z1225 84) 96),(R Z5216 u91 91),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2252,Z6874,Z2252,Z2252⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4408 u93 93),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u100 Z1751 100),(R Z5496 u91 91),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u127 Z2441 127),Z7026,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3428⟩,⟨⟨Z696,Z4684,Z696,Z696⟩,⟨Z1920,Z5784,Z1920,Z1920⟩,⟨Z2645,Z7282,Z2645,Z2645⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3875,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1032,Z4890,Z1032,Z1032⟩,⟨Z2138,Z6732,Z2138,Z2138⟩,⟨(R u127 Z2865 127),Z7821,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4214,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1349 28),Z5270,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2281,Z6897,Z2281,Z2281⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z564,Z4558,Z564,Z564⟩,⟨(R u100 Z1794 100),(R Z5562 u93 93),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2495,Z7076,Z2495,Z2495⟩,Z3472⟩,⟨⟨(R Z779 u32 32),Z4722,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1962,Z5818,Z1962,Z1962⟩,⟨Z2665,Z7387,Z2665,Z2665⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R Z4804 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1997 7),Z5858,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2719,Z7541,Z2719,Z2719⟩⟩,⟨⟨Z288,Z4010,Z288,Z288⟩,⟨(R Z1102 u54 54),(R Z4973 u93 93),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2200,Z6775,Z2200,Z2200⟩,(R Z2930 u128 128)⟩,⟨⟨(R Z461 u26 26),(R Z4334 u91 91),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1659,(R (R Z5421 u91 91) u93 93),Z1659,Z1659⟩,⟨(R Z2342 u125 125),Z6928,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3335⟩,⟨⟨Z599,Z4622,Z599,Z599⟩,⟨(R u100 Z1859 100),Z5738,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2547 121),Z7194,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3806,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,Z4855,Z917,Z917⟩,⟨(R Z2053 u36 36),Z6175,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z2770 u125 125),Z7625,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4038,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,Z5042,Z1182,Z1182⟩,⟨Z2236,Z6823,Z2236,Z2236⟩,(R u121 Z2957 121)⟩,⟨⟨Z493,(R Z4364 u91 91),Z493,Z493⟩,⟨Z1706,(R Z5471 u91 91),Z1706,Z1706⟩,⟨Z2401,Z6977,Z2401,Z2401⟩,Z3388⟩,⟨⟨Z654,Z4660,Z654,Z654⟩,⟨Z1893,Z5766,Z1893,Z1893⟩,⟨(R Z2611 u122 122),Z7242,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3841,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1009 84),Z4873,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u57 Z2095 57),Z6509,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2831,Z7712,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z361 71),Z4100,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,(R Z5225 u93 93),Z1235,Z1235⟩,⟨Z2261,Z6881,Z2261,Z2261⟩,(R u121 Z3047 121)⟩,⟨⟨(R u28 Z549 28),(R Z4416 u93 93),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1756,(R Z5501 u91 91),Z1756,Z1756⟩,⟨Z2459,Z7032,Z2459,Z2459⟩,Z3443⟩,⟨⟨(R Z703 u94 94),Z4696,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1924,Z5796,Z1924,Z1924⟩,⟨Z2651,Z7301,Z2651,Z2651⟩,Z3671⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3879,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1049,Z4896,Z1049,Z1049⟩,⟨Z2160,Z6746,Z2160,Z2160⟩,⟨Z2884,Z7834,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z415 65),Z4224,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u28 (R (R Z1415 u20 20) u26 26) 28) u32 32),Z5274,(R (R u28 (R (R Z1415 u20 20) u26 26) 28) u32 32),(R (R u28 (R (R Z1415 u20 20) u26 26) 28) u32 32)⟩,⟨(R u100 Z2286 100),Z6901,(R u100 Z2286 100),(R u100 Z2286 100)⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨⟨Z573,Z4566,Z573,Z573⟩,⟨Z1805,(R Z5569 u93 93),Z1805,Z1805⟩,⟨(R Z2504 u128 128),Z7112,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3491⟩,⟨⟨(R Z784 u32 32),Z4741,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1969,Z5825,Z1969,Z1969⟩,⟨Z2671,Z7417,Z2671,Z2671⟩,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29220 ok29220)
