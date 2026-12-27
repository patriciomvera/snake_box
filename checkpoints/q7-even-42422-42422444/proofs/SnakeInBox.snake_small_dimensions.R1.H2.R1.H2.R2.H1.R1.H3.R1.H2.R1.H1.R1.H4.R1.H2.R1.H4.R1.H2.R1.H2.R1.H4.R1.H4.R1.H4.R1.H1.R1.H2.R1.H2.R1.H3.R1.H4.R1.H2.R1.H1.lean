import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s39813 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391829) (lf 90117) (lf 90117)) (node (lf 15100813457) (lf 8634103132980131954716) (lf 15100813457) (lf 15100813457)) (node (lf 140200551866543) (lf 15301804132) (lf 140200551866543) (lf 140200551866543)) (node (lf 7181492323) (lf 7305766414088694906892) (lf 7181492323) (lf 7181492323))) (node (node (lf 756683911430455428) (lf 1035913685531148316) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 6715398561535624495238) (lf 8412526040109193527340) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933703852101) (lf 1035940072535146572) (lf 48933703852101) (lf 48933703852101)) (node (lf 130857656139978) (lf 6493992586751244533782) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 10805715081) (lf 128652189450312) (lf 10805715081) (lf 10805715081)) (node (lf 11611185293) (lf 8265123228703135580212) (lf 11611185293) (lf 11611185293)) (node (lf 101553901350691461298454544) (lf 1080987063925211232) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986798679) (lf 7969849211738563002400) (lf 7986798679) (lf 7986798679))) (node (node (lf 972865490509791368) (lf 8264961085922410414108) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1387137825643986964) (lf 128655343566906) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426882121) (lf 7969885227341442498568) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195173) (lf 8781541988576371720240) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597573) (lf 3408231) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 810740299956912168) (lf 1351717) (lf 1351717)) (node (lf 15235326147) (lf 963886874261880904) (lf 15235326147) (lf 15235326147)) (node (lf 15369789637) (lf 6493929535256949604372) (lf 15369789637) (lf 15369789637))) (node (node (lf 112711552868493) (lf 963864887586111532) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318121824421) (lf 963864884029227052) (lf 97318121824421) (lf 97318121824421)) (node (lf 129207314784459) (lf 8412724220483030745172) (lf 129207314784459) (lf 129207314784459)) (node (lf 140203907735787) (lf 8781505945485701529622) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013723795) (lf 1008923973604081750) (lf 12013723795) (lf 12013723795)) (node (lf 16040468655) (lf 837769594302578742) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 6051162634893771505672) (lf 14698586323) (lf 14698586323)) (node (lf 140204310388927) (lf 7305676355290286866468) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 120409073868947) (lf 125354795368476) (lf 120409073868947) (lf 120409073868947)) (node (lf 135801968320663) (lf 15435874376) (lf 135801968320663) (lf 135801968320663)) (node (lf 120410617757850) (lf 8781316788803793485836) (lf 120410617757850) (lf 120410617757850)) (node (lf 3440941) (lf 7969903274725300846660) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 125905692598437) (lf 128654135607336) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377182403) (lf 1080990361923141704) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040911047) (lf 7305631310497920057364) (lf 16040911047) (lf 16040911047))) (node (node (lf 647215) (lf 1144016569262653498) (lf 647215) (lf 647215)) (node (lf 96218878664867) (lf 1144008871808794668) (lf 96218878664867) (lf 96218878664867)) (node (lf 114912724033677) (lf 1144030862041350228) (lf 114912724033677) (lf 114912724033677)) (node (lf 9372026984762365821102) (lf 7010483408616565243930) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14295474325) (lf 6346436651858344083484) (lf 14295474325) (lf 14295474325)) (node (lf 11216124826914795126800) (lf 1008906378532159542) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 118761551708356) (lf 7305631303900850290696) (lf 118761551708356) (lf 118761551708356)) (node (lf 3260681) (lf 8781442903887011250214) (lf 3260681) (lf 3260681))) (node (node (lf 88521223348365) (lf 8412634117704157593628) (lf 88521223348365) (lf 88521223348365)) (node (lf 1414164371814629418) (lf 119860995244116) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 17114603735) (lf 7231817308207136849932) (lf 17114603735) (lf 17114603735)) (lf 3359035))) (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (node (lf 56628540203047) (lf 8043744278822639026216) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217785703672605851654) (lf 9371900864724097204300) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175112361) (lf 7969885233938512265236) (lf 16175112361) (lf 16175112361))) (node (node (lf 7600842271574581133446) (lf 15436144742) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055131661) (lf 139650057355316) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 1026940569861783642) (lf 16040730831) (lf 16040730831)) (node (lf 1666396739890462770) (lf 7969876230037792391194) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14429642899) (lf 8486276978811053899804) (lf 14429642899) (lf 14429642899)) (node (lf 3691421747) (lf 8634058111277509328950) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415303) (lf 6494019600652427411464) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211543) (lf 7674737340853250474026) (lf 3211543) (lf 3211543))) (node (node (lf 12819095707) (lf 8265105201110486532124) (lf 12819095707) (lf 12819095707)) (node (lf 1417373) (lf 123159932829786) (lf 1417373) (lf 1417373)) (node (lf 1144034166482518174) (lf 7305649320498383061004) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3227975)))) (node (node (node (node (lf 548871) (lf 3424599) (lf 548871) (lf 548871)) (node (lf 2885984291) (lf 1035913684256079900) (lf 2885984291) (lf 2885984291)) (node (lf 1144019321196298414) (lf 15436021862) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15369789603) (lf 7674728317161321299980) (lf 15369789603) (lf 15369789603))) (node (node (lf 614411) (lf 1144000076588236828) (lf 614411) (lf 614411)) (node (lf 8486322024707295297670) (lf 11543314476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101460473106039095364) (lf 9372026965513663807564) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1071985919098699946) (lf 6494019608349008805910) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14027071633) (lf 981896878281670732) (lf 14027071633) (lf 14027071633)) (node (lf 3288719399) (lf 9371927873127721943092) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353741) (lf 1053967665184194660) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114783959) (lf 7969876233336327274528) (lf 17114783959) (lf 17114783959))) (node (node (lf 118757994430600) (lf 8855256896282189807644) (lf 118757994430600) (lf 118757994430600)) (node (lf 99517749035156) (lf 981886981401952314) (lf 99517749035156) (lf 99517749035156)) (node (lf 66526963769417) (lf 5682263784414951669772) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211559) (lf 7674728344649111994430) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204363) (lf 3391851) (lf 1204363) (lf 1204363)) (node (lf 55528894341157) (lf 102265856147496) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161633475) (lf 116556286296136) (lf 14161633475) (lf 14161633475)) (node (lf 125909249589412) (lf 6051225691885624573972) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 7526974222789667537028) (lf 981883684142137396) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879653543) (lf 918828890037256236) (lf 11879653543) (lf 11879653543)) (node (lf 8043708269824413548682) (lf 9371954912317672259668) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140203907735759) (lf 7969876227838769135638) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7748434236364146507923) (lf 1008926172627337306) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226791) (lf 117659958689846) (lf 12819226791) (lf 12819226791)) (node (lf 14430134467) (lf 7305541231908302716936) (lf 14430134467) (lf 14430134467)) (node (lf 3187075) (lf 7969786163542802956324) (lf 3187075) (lf 3187075))) (node (node (lf 8043618171440365453450) (lf 10469965852) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1107986125593821334) (lf 17046683720) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 745501) (lf 6272568601973985820684) (lf 745501) (lf 745501)) (node (lf 3244337) (lf 7674755370644922777670) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630814725) (lf 3506547) (lf 4630814725) (lf 4630814725)) (node (lf 125906229502117) (lf 918826688061177896) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182341) (lf 1144042956669141064) (lf 125908377182341) (lf 125908377182341)) (node (lf 15503777959) (lf 7305676346494193844244) (lf 15503777959) (lf 15503777959))) (node (node (lf 1302673) (lf 14228185172) (lf 1302673) (lf 1302673)) (node (lf 129205167038635) (lf 837768494790950964) (lf 129205167038635) (lf 129205167038635)) (node (lf 112713499443340) (lf 8412724221582542372950) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129856716849) (lf 7969714100451206758426) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108525670533) (lf 7822176177757792567324) (lf 117108525670533) (lf 117108525670533)) (node (lf 132503030849705) (lf 8043735279319965663286) (lf 132503030849705) (lf 132503030849705)) (node (lf 118761551593620) (lf 6493992579054663139336) (lf 118761551593620) (lf 118761551593620)) (node (lf 3195149) (lf 8781505954281794551846) (lf 3195149) (lf 3195149))) (node (node (lf 1302559) (lf 918820093944234012) (lf 1302559) (lf 1302559)) (node (lf 12819325099) (lf 128657088397396) (lf 12819325099) (lf 12819325099)) (node (lf 14698602703) (lf 7969687071156861091852) (lf 14698602703) (lf 14698602703)) (lf 3522875))) (node (node (node (lf 1122439) (lf 3539327) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952419553286) (lf 981877085797302312) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 127008023044291) (lf 963882478497087564) (lf 127008023044291) (lf 127008023044291)) (node (lf 15436906664) (lf 8781623037976501747732) (lf 15436906664) (lf 15436906664))) (node (node (lf 3288473613) (lf 15704612970) (lf 3288473613) (lf 3288473613)) (node (lf 1351106279510458380) (lf 1008905279020531764) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1695943) (lf 1053962167626055770) (lf 1695943) (lf 1695943)) (node (lf 1859795) (lf 7969903251635556663322) (lf 1859795) (lf 1859795))) (node (node (lf 118209782145171) (lf 7822230220953321111580) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550840499) (lf 1008906380142968886) (lf 12550840499) (lf 12550840499)) (node (lf 118211661586583) (lf 7674638242969750470664) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326231) (lf 8781587021274110623786) (lf 3326231) (lf 3326231))) (node (node (lf 1564831) (lf 8412697168098940895260) (lf 1564831) (lf 1564831)) (node (lf 34638576148511) (lf 131956025983066) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332287299617) (lf 6494019602851450667020) (lf 53332287299617) (lf 53332287299617)) (lf 3457353)))) (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 94569274638376) (lf 12013838499) (lf 12013838499)) (node (lf 9371806279240076607646) (lf 139653681234026) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15772442819) (lf 7969885229540465754124) (lf 15772442819) (lf 15772442819))) (node (node (lf 1663115) (lf 11275427880) (lf 1663115) (lf 1663115)) (node (lf 22542605918217) (lf 119858310889516) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 8486466160781729382484) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929871) (lf 7305703369191469744150) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1543675923) (lf 981901276328181844) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 9371954894725486215220) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322190992) (lf 1080990362460094566) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16577650871) (lf 8781541979780278698016) (lf 16577650871) (lf 16577650871))) (node (node (lf 85231410240267290920763402) (lf 8043618171436002656284) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3691307031) (lf 1053944575440011322) (lf 3691307031) (lf 3691307031)) (node (lf 15101272277) (lf 6272559594774731063308) (lf 15101272277) (lf 15101272277)) (node (lf 3326247) (lf 7969885257028256448574) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597587) (lf 3244399) (lf 1597587) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 11274879016) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 46734412161093) (lf 1053959967663112264) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400242012121219110) (lf 7231817312605183361044) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 253969) (lf 12214951990) (lf 253969) (lf 253969)) (node (lf 11342749833) (lf 954857687056285740) (lf 11342749833) (lf 11342749833)) (node (lf 1679437) (lf 8855473099850629562452) (lf 1679437) (lf 1679437)) (node (lf 131407411994799) (lf 8781541974282720559126) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10182836931262867980292) (lf 1144034161180262490) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1450033) (lf 126456051843126) (lf 1450033) (lf 1450033)) (node (lf 8043744303020015894674) (lf 7010438362724686807048) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3285391) (lf 8781505953182282924068) (lf 3285391) (lf 3285391))) (node (node (lf 18143888236557) (lf 963856087936204828) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120623157) (lf 123158993305676) (lf 8120623157) (lf 8120623157)) (node (lf 696397) (lf 7453160222693544607756) (lf 696397) (lf 696397)) (node (lf 3424565) (lf 8781623065464292442182) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221568645) (lf 3424633) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113757855906) (lf 7822338313941447966760) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1026937276495052932) (lf 7896161338824648720460) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135805726941383) (lf 7674638249566820237332) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433739) (lf 14630838362) (lf 1433739) (lf 1433739)) (node (lf 129205167022243) (lf 117659824472116) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465223) (lf 1035945570093285462) (lf 5436465223) (lf 5436465223)) (node (lf 16175194321) (lf 6494019610548032061466) (lf 16175194321) (lf 16175194321))) (node (node (lf 47830836371475) (lf 8412471988117571960860) (lf 47830836371475) (lf 47830836371475)) (node (lf 132503030800529) (lf 9371900852629469298742) (lf 132503030800529) (lf 132503030800529)) (node (lf 12618104419557713788950) (lf 6494001586253917896712) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3162383) (lf 7969885243834116915238) (lf 3162383) (lf 3162383))) (node (node (lf 2080595991) (lf 8265096193911231774748) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276699) (lf 119861129461846) (lf 105015911276699) (lf 105015911276699)) (node (lf 17114554527) (lf 6493974566855176880140) (lf 17114554527) (lf 17114554527)) (lf 3309887))) (node (node (node (lf 1122313) (lf 10470121500) (lf 1122313) (lf 1122313)) (node (lf 127004935774371) (lf 1026913082071089192) (lf 127004935774371) (lf 127004935774371)) (node (lf 1035945575865442438) (lf 981896877006602316) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 61030076604459) (lf 7969687076654419230742) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5435957257) (lf 983047) (lf 5435957257) (lf 5435957257)) (node (lf 11879686315) (lf 7896161325630509187124) (lf 11879686315) (lf 11879686315)) (node (lf 53331750412361) (lf 1026943868396666976) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023543) (lf 8781415878990712094752) (lf 2023543) (lf 2023543))) (node (node (lf 14563860629) (lf 8486313007608072929308) (lf 14563860629) (lf 14563860629)) (node (lf 12282388643) (lf 1053942376416755766) (lf 12282388643) (lf 12282388643)) (node (lf 135804116066455) (lf 7305766411889671651336) (lf 135804116066455) (lf 135804116066455)) (node (lf 3277083) (lf 7969849220534656024624) (lf 3277083) (lf 3277083))) (node (node (lf 1297089471455674396) (lf 9371927859933582409756) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 11732412989545260630046) (lf 126458870415456) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101206689) (lf 8781415867995595816972) (lf 15101206689) (lf 15101206689)) (lf 3244363)))) (node (node (node (node (lf 1106053) (lf 3457381) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 7895981175048344272936) (lf 15235080355) (lf 15235080355)) (node (lf 5033746499) (lf 954875276826345544) (lf 5033746499) (lf 5033746499)) (node (lf 195719848542276) (lf 7969930265536739541004) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 81000833945388945089052676) (lf 92368305848360) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288670245) (lf 128654404042796) (lf 3288670245) (lf 3288670245)) (node (lf 120410416455883) (lf 8265123246295321624660) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438324303) (lf 7231979443291280621590) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10403094675) (lf 116557561659476) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 1053941276905127988) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 1144046255204139120) (lf 5839167571) (lf 5839167571)) (node (lf 210015244697710) (lf 8781623044573571514400) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 120407060603027) (lf 116558702215196) (lf 120407060603027) (lf 120407060603027)) (node (lf 100617327796375) (lf 14362001480) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698569931) (lf 7305577262904345001996) (lf 14698569931) (lf 14698569931)) (node (lf 3260715) (lf 8781623061066245931070) (lf 3260715) (lf 3260715)))) (node (node (node (lf 872488965) (lf 3375473) (lf 872488965) (lf 872488965)) (node (lf 125905424130211) (lf 119858042454056) (lf 125905424130211) (lf 125905424130211)) (node (lf 97926090784102505085681668) (lf 1053965465221333064) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911075) (lf 6125039689778361270292) (lf 16040911075) (lf 16040911075))) (node (node (lf 385035) (lf 12483387450) (lf 385035) (lf 385035)) (node (lf 58827831877675) (lf 1008900882584829996) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388872717) (lf 1053958869091172436) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773452463) (lf 8781623039076013375510) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295408787) (lf 126453166309478) (lf 14295408787) (lf 14295408787)) (node (lf 62125695672337) (lf 139650191573046) (lf 62125695672337) (lf 62125695672337)) (node (lf 12544182333624451366932) (lf 5903651732698609958920) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3482023) (lf 7305676356389798494246) (lf 3482023) (lf 3482023))) (node (node (lf 10805813403) (lf 7822338307344378200092) (lf 10805813403) (lf 10805813403)) (node (lf 171531867439156) (lf 131955086458956) (lf 171531867439156) (lf 171531867439156)) (node (lf 15101288655) (lf 6051225687487578062860) (lf 15101288655) (lf 15101288655)) (lf 3211577))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113757855876) (lf 8043735271623384268840) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 56630151028807) (lf 8486457149184428113996) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870067985174806694) (lf 8781505944386189901844) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695879) (lf 15301640199) (lf 1695879) (lf 1695879)) (node (lf 8633913990596238000266) (lf 126455917625396) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449731143) (lf 8412724223781565628506) (lf 7449731143) (lf 7449731143)) (node (lf 132507124760752) (lf 7231979445490303877146) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10256777044239291965446) (lf 94568469331996) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1080961229026328720) (lf 963870383869182006) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441748167) (lf 7453232278088559411208) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293455) (lf 7674638261661448142890) (lf 3293455) (lf 3293455))) (node (node (lf 10805829783) (lf 8855392004271011168284) (lf 10805829783) (lf 10805829783)) (node (lf 1532077) (lf 128657222615126) (lf 1532077) (lf 1532077)) (node (lf 1008926177661403294) (lf 7674566187574735667212) (lf 1008926177661403294) (lf 1008926177661403294)) (lf 3195205))) (node (node (node (lf 9740205152082650513412) (lf 963856091493089308) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 100617059360931) (lf 1144006672785539112) (lf 100617059360931) (lf 100617059360931)) (node (lf 40136939708425) (lf 8855446073854818779212) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411962059) (lf 7305631311597431685142) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 9731940489) (lf 17046790270) (lf 9731940489) (lf 9731940489)) (node (lf 11611234445) (lf 9371900851529957670964) (lf 11611234445) (lf 11611234445)) (node (lf 62128917192781) (lf 9371981940512506298464) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147447) (lf 8781442900588476366880) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805747849) (lf 7527091322972686172188) (lf 10805747849) (lf 10805747849)) (node (lf 6863008549520194945170) (lf 112162668904506) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48934106603593) (lf 7305793433487435923464) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244321) (lf 7969876242132420296752) (lf 3244321) (lf 3244321))) (node (node (lf 15100813471) (lf 8855446047466539712540) (lf 15100813471) (lf 15100813471)) (node (lf 96114251522628260181950494) (lf 139653010145376) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6913040483) (lf 7674638245168773726220) (lf 6913040483) (lf 6913040483)) (lf 3211601))))) (node (node (node (node (node (lf 155653) (lf 3490133) (lf 155653) (lf 155653)) (node (lf 1008894837821505680) (lf 8855464061865049227292) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 140200551833775) (lf 139653278580836) (lf 140200551833775) (lf 140200551833775)) (node (lf 15504023779) (lf 7969849200743446724620) (lf 15504023779) (lf 15504023779))) (node (node (lf 106507) (lf 1053928084040663068) (lf 106507) (lf 106507)) (node (lf 8486285992611741450374) (lf 810742498980167724) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120437257) (lf 8855491109851092566092) (lf 44535120437257) (lf 44535120437257)) (node (lf 130857656139946) (lf 6272640665065582018582) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 11879456905) (lf 131948912115719) (lf 11879456905) (lf 11879456905)) (node (lf 792728653582860428) (lf 8486484157588052852788) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085573325) (lf 9372026976508780085344) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986798647) (lf 8781505950983259668512) (lf 7986798647) (lf 7986798647))) (node (node (lf 118757994446996) (lf 8412535038512355262492) (lf 118757994446996) (lf 118757994446996)) (node (lf 12148170917) (lf 131953878499386) (lf 12148170917) (lf 12148170917)) (node (lf 53332287332425) (lf 8781541966586139164680) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227941) (lf 8781587024572645507120) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204359) (lf 3424615) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 100066832859176) (lf 29140078370853) (lf 29140078370853)) (node (lf 13624729795) (lf 981901273039798344) (lf 13624729795) (lf 13624729795)) (node (lf 15369789605) (lf 7231799298206673846292) (lf 15369789605) (lf 15369789605))) (node (node (lf 112710479093893) (lf 94567329103916) (lf 112710479093893) (lf 112710479093893)) (node (lf 92919941079177) (lf 1008900880974020652) (lf 92919941079177) (lf 92919941079177)) (node (lf 129206509461699) (lf 8634085149367948017748) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507192090831) (lf 7305793441184017317910) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14161207443) (lf 1035945571368353878) (lf 14161207443) (lf 14161207443)) (node (lf 11745452199) (lf 12214403126) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 6272523563778688778248) (lf 14295916739) (lf 14295916739)) (node (lf 17114783935) (lf 7969759141945038684196) (lf 17114783935) (lf 17114783935))) (node (node (lf 6862900449933387776138) (lf 126454307012636) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855784546461073558) (lf 15704342600) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 794715) (lf 5682272791614206427148) (lf 794715) (lf 794715)) (node (lf 3522861) (lf 7969930296323065118788) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2483134469) (lf 3359091) (lf 2483134469) (lf 2483134469)) (node (lf 99517145063557) (lf 131952670539816) (lf 99517145063557) (lf 99517145063557)) (node (lf 125908377247941) (lf 1144040757645852744) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 7674566191972782178324) (lf 16040911015) (lf 16040911015))) (node (node (lf 81605370723245044590002182) (lf 1105992) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129204361732267) (lf 100067638165556) (lf 129204361732267) (lf 129204361732267)) (node (lf 114362968260804) (lf 8265123247394833252438) (lf 114362968260804) (lf 114362968260804)) (node (lf 9372026984762097385646) (lf 7231844337501482516506) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12147925125) (lf 6641584557038233780252) (lf 12147925125) (lf 12147925125)) (node (lf 11216124826914795094032) (lf 100063611781174) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 118761551708308) (lf 7674566185375712411656) (lf 118761551708308) (lf 118761551708308)) (node (lf 3293449) (lf 7231979452087373643814) (lf 3293449) (lf 3293449))) (node (node (lf 10805813389) (lf 8486421093999130017820) (lf 10805813389) (lf 10805813389)) (node (lf 1414164371814629402) (lf 123159530176596) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101255839) (lf 7305604284502109274124) (lf 15101255839) (lf 15101255839)) (lf 3391803))) (node (node (node (lf 188423) (lf 3408255) (lf 188423) (lf 188423)) (node (lf 88858040197222780681601030) (lf 8634040089182418419752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821732469624815622) (lf 8043744298613848326220) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16108011748) (lf 8781541973183208931348) (lf 16108011748) (lf 16108011748))) (node (node (lf 1187857) (lf 15435874315) (lf 1187857) (lf 1187857)) (node (lf 24741897609229) (lf 918833285130944564) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 8634112174264247173210) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 7674737332057157451802) (lf 2023651) (lf 2023651))) (node (node (lf 12282224791) (lf 774704905868115996) (lf 12282224791) (lf 12282224791)) (node (lf 3959857203) (lf 9371927874227233570870) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 7231916385199915925512) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227927) (lf 7969885246033140170794) (lf 3227927) (lf 3227927))) (node (node (lf 1302683) (lf 8412679153700431380508) (lf 1302683) (lf 1302683)) (node (lf 102266662387868) (lf 125358956118106) (lf 102266662387868) (lf 102266662387868)) (node (lf 1843297) (lf 7969732107153134878732) (lf 1843297) (lf 1843297)) (lf 3260743)))) (node (node (node (node (lf 155659) (lf 3490135) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 1053928082765594652) (lf 2886000675) (lf 2886000675)) (node (lf 1144019321196298398) (lf 139653412798566) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15772475619) (lf 7969876222341210996748) (lf 15772475619) (lf 15772475619))) (node (node (lf 1155211) (lf 774711504212951080) (lf 1155211) (lf 1155211)) (node (lf 1384489) (lf 112161729380396) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 1144026463994839116) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 7305676347593705472022) (lf 1957999) (lf 1957999))) (node (node (lf 14027202705) (lf 1008918476045942860) (lf 14027202705) (lf 14027202705)) (node (lf 4228259887) (lf 8486511179185817124916) (lf 4228259887) (lf 4228259887)) (node (lf 123709085556881) (lf 1080989262948466788) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114783927) (lf 8781532972581023940640) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269787) (lf 819740902141902876) (lf 1269787) (lf 1269787)) (node (lf 1499191) (lf 8412724206189379584058) (lf 1499191) (lf 1499191)) (node (lf 123709622509781) (lf 5903624713299868942348) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227943) (lf 7969876249829001691198) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335435) (lf 3441003) (lf 1335435) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 7896044225443127574568) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15235375299) (lf 1144030862041055304) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 6125012668180596998164) (lf 1892455) (lf 1892455))) (node (node (lf 7527046280383705464964) (lf 1008905281906409524) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11342766217) (lf 7896161321232462676012) (lf 11342766217) (lf 11342766217)) (node (lf 8634004080183119200394) (lf 8855464092651374805076) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203907735727) (lf 8781532967083465801750) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1220629) (lf 1026940571136852058) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 119858981978166) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 7674476113383164837896) (lf 14430134419) (lf 14430134419)) (node (lf 3195139) (lf 7231979450987862016036) (lf 3195139) (lf 3195139))) (node (node (lf 8043618172539877081226) (lf 139648446742556) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1107989974220062870) (lf 116561923440716) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 794709) (lf 6493929530858903093260) (lf 794709) (lf 794709)) (node (lf 3260721) (lf 8781560015069509140550) (lf 3260721) (lf 3260721)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565637) (lf 1008898681950765096) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026937276964839618) (lf 131949449314376) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131407143526599) (lf 8781415872393642328084) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433745) (lf 14228217940) (lf 1433745) (lf 1433745)) (node (lf 102816082649251) (lf 12080185396) (lf 102816082649251) (lf 102816082649251)) (node (lf 114362968211596) (lf 8486511197877514797142) (lf 114362968211596) (lf 114362968211596)) (node (lf 202317723713616) (lf 6493992588950267789338) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 117110136283269) (lf 7895963154052764991516) (lf 117110136283269) (lf 117110136283269)) (node (lf 97318390276241) (lf 8265096208204882935862) (lf 97318390276241) (lf 97318390276241)) (node (lf 1761367) (lf 7305649318299359805448) (lf 1761367) (lf 1761367)) (node (lf 3244301) (lf 7305793449980110340134) (lf 3244301) (lf 3244301))) (node (node (lf 2214846491) (lf 9371864809538799108124) (lf 2214846491) (lf 2214846491)) (node (lf 12819325083) (lf 131955623329876) (lf 12819325083) (lf 12819325083)) (node (lf 17114554583) (lf 6051252709085342334988) (lf 17114554583) (lf 17114554583)) (lf 3162431))) (node (node (node (lf 1237127) (lf 9060286475) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 9371927866530652176424) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 963883583311200390) (lf 8412697194487219961932) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16108011688) (lf 5903651740395191353366) (lf 16108011688) (lf 16108011688))) (node (node (lf 5435957261) (lf 16107233392) (lf 5435957261) (lf 5435957261)) (node (lf 1351104630041640972) (lf 98964100153396) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714439) (lf 1080983765390327898) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 7969930273233320935450) (lf 1859763) (lf 1859763))) (node (node (lf 7896026205551422750854) (lf 8043591149838238384156) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12148170915) (lf 1026920778652483638) (lf 12148170915) (lf 12148170915)) (node (lf 16577650887) (lf 7969786148149640167432) (lf 16577650887) (lf 16577650887)) (node (lf 3162395) (lf 8781623050071129653290) (lf 3162395) (lf 3162395))) (node (node (lf 1318945) (lf 8486484144393913319452) (lf 1318945) (lf 1318945)) (node (lf 69823216705591) (lf 14630715482) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401054597152) (lf 7305676342096147333132) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3490121)))) (node (node (node (node (lf 548883) (lf 3375461) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 774711499716657192) (lf 15235063971) (lf 15235063971)) (node (lf 1597507) (lf 16107110512) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 8781541968785162420236) (lf 15772442787) (lf 15772442787))) (node (node (lf 1155085) (lf 92368305455144) (lf 1155085) (lf 1155085)) (node (lf 3288670247) (lf 123156845821996) (lf 3288670247) (lf 3288670247)) (node (lf 99740291233317385855918090) (lf 8634040113371674230868) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826572574823) (lf 7674638250666331865110) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1812111379) (lf 1008922873824018516) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 1026919679140855860) (lf 7449468971) (lf 7449468971)) (node (lf 1080978823360118928) (lf 1144040757646000230) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1144050110474928310) (lf 7969903254934091546656) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 85232590831888008332066826) (lf 8412553052910864777244) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638307581975) (lf 1144016568390189114) (lf 34638307581975) (lf 34638307581975)) (node (lf 123159866687700) (lf 6493920523659648335884) (lf 123159866687700) (lf 123159866687700)) (node (lf 3162411) (lf 8781541996272953114686) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597603) (lf 3285391) (lf 1597603) (lf 1597603)) (node (lf 88255274414894044227608580) (lf 112161460944936) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 55530505183301) (lf 117655797940296) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208364209366475784230) (lf 7305604288900155785236) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 385041) (lf 1008906381418037302) (lf 385041) (lf 385041)) (node (lf 11879653513) (lf 8412697176895033917484) (lf 11879653513) (lf 11879653513)) (node (lf 44535388921925) (lf 1035944470581657684) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773485263) (lf 7674755344256643710998) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10182981046450943836164) (lf 1144034161448697946) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 26941189365801) (lf 128655075131446) (lf 26941189365801) (lf 26941189365801)) (node (lf 1744981) (lf 7231799291609604079624) (lf 1744981) (lf 1744981)) (node (lf 3293443) (lf 7969885242734605287460) (lf 3293443) (lf 3293443))) (node (node (lf 15944730714125) (lf 981870486714122268) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120623145) (lf 125358016593996) (lf 8120623145) (lf 8120623145)) (node (lf 696349) (lf 7674521151578461880332) (lf 696349) (lf 696349)) (node (lf 3473717) (lf 8781587038866296668234) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 8412490009117514285188) (lf 7896125290236420390952) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670172895966150788) (lf 8043735291414593568844) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805726941351) (lf 8781442893991406600212) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695883) (lf 14630871130) (lf 1695883) (lf 1695883)) (node (lf 6862972516324592599178) (lf 119858847760436) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449747535) (lf 9371981935014948159574) (lf 7449747535) (lf 7449747535)) (node (lf 16175194289) (lf 7453250302382673575962) (lf 16175194289) (lf 16175194289))) (node (node (lf 10256632915856606773254) (lf 756690507358601244) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 797232803100295312) (lf 8043744286519220420662) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 103367511405016791359471638) (lf 7010510420318724866056) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211535) (lf 7010555475006696325162) (lf 3211535) (lf 3211535))) (node (node (lf 4228112411) (lf 8412670146501176623132) (lf 4228112411) (lf 4228112411)) (node (lf 105015911211163) (lf 123159664394326) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114521807) (lf 7010483400919983849484) (lf 17114521807) (lf 17114521807)) (lf 3350935))) (node (node (node (lf 9740061023700435124228) (lf 85771235688476) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 100617059377319) (lf 1035920281325846568) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466157489704943750) (lf 9371927886321861476428) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1630363545429098570) (lf 6493974572352735019030) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 3288604689) (lf 1106040) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292621) (lf 8043735278220454035508) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192783) (lf 8634112177562782056544) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523817079) (lf 7231916398394055458848) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805764233) (lf 810733702887145500) (lf 10805764233) (lf 10805764233)) (node (lf 12282388627) (lf 9371999931821271629878) (lf 12282388627) (lf 12282388627)) (node (lf 9076770979996205891734) (lf 7674701293364533772296) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293467) (lf 8781505959779352690736) (lf 3293467) (lf 3293467))) (node (node (lf 1297089471455674384) (lf 8412724189696705167388) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 11732696719070832541742) (lf 128657893703776) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 123709622460577) (lf 7010555458514021908492) (lf 123709622460577) (lf 123709622460577)) (lf 3260747)))) (node (node (node (node (lf 1138821) (lf 3506533) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 8633850937998068514856) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 981896874993221704) (lf 13356277955) (lf 13356277955)) (node (lf 195719848542244) (lf 8781587004781436207116) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 81000834017446539126980612) (lf 11543830572) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26940786647049) (lf 11543707692) (lf 26940786647049) (lf 26940786647049)) (node (lf 129206509478091) (lf 8412697198885266473044) (lf 129206509478091) (lf 129206509478091)) (node (lf 110620845065368920025317422) (lf 7305766419586253045782) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013707411) (lf 1144030862913814612) (lf 12013707411) (lf 12013707411)) (node (lf 11879702699) (lf 1144013269855305780) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 5460866824533992112136) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563640382) (lf 6494001601647080685604) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 120409073885339) (lf 117658213859356) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642742935) (lf 14630469704) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698569883) (lf 7453151215494289850380) (lf 14698569883) (lf 14698569883)) (node (lf 3309867) (lf 7674737355146901635140) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409359877) (lf 3408241) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565667) (lf 123156577386536) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681079912863791333380) (lf 123153356161096) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007367) (lf 6272613642368306118676) (lf 15504007367) (lf 15504007367))) (node (node (lf 385031) (lf 102263910105146) (lf 385031) (lf 385031)) (node (lf 90067113590792198824411146) (lf 1026915281094344748) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082885) (lf 9371999948313946046548) (lf 114912724082885) (lf 114912724082885)) (node (lf 9372026984762366017742) (lf 6051252716781923729434) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117110136283283) (lf 128652189565034) (lf 117110136283283) (lf 117110136283283)) (node (lf 11215841098488869093392) (lf 954863182198407222) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311307530437) (lf 7305604282303086018568) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178761) (lf 7305703377987562766374) (lf 3178761) (lf 3178761))) (node (node (lf 86322065875085) (lf 7896125283639350624284) (lf 86322065875085) (lf 86322065875085)) (node (lf 171531867439144) (lf 13691191372) (lf 171531867439144) (lf 171531867439144)) (node (lf 17114603739) (lf 6125012663782550487052) (lf 17114603739) (lf 17114603739)) (lf 3227961))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 8265096200508301541416) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 8634031101774372962380) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175128805) (lf 7305793440084505690132) (lf 16175128805) (lf 16175128805))) (node (node (lf 1433759) (lf 15301927012) (lf 1433759) (lf 1433759)) (node (lf 8633913991695749628042) (lf 128654940913716) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027448523) (lf 8486511200076538052698) (lf 14027448523) (lf 14027448523)) (node (lf 974947) (lf 7969849208440028119066) (lf 974947) (lf 974947))) (node (node (lf 84023517546408279781031942) (lf 7527046286976412385308) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1080961229026295952) (lf 9371909859828724056118) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14564384967) (lf 7674593206973476683784) (lf 14564384967) (lf 14564384967)) (node (lf 3326223) (lf 7969786166841337839658) (lf 3326223) (lf 3326223))) (node (node (lf 12819112095) (lf 954848890963263516) (lf 12819112095) (lf 12819112095)) (node (lf 1532061) (lf 131955757547606) (lf 1532061) (lf 1532061)) (node (lf 1144037465285902494) (lf 7969714092754625363980) (lf 1144037465285902494) (lf 1144037465285902494)) (lf 3227973))) (node (node (node (lf 9740205152083120300038) (lf 981870490002604060) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 127005338427555) (lf 98967589650476) (lf 127005338427555) (lf 127005338427555)) (node (lf 48933703852103) (lf 1008918474770874444) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411962027) (lf 7674566193072293806102) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10805715085) (lf 112155286896647) (lf 10805715085) (lf 10805715085)) (node (lf 11879686309) (lf 8043744285419708792884) (lf 11879686309) (lf 11879686309)) (node (lf 62128917192777) (lf 8855491120846208843872) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523800679) (lf 7231979448788838760480) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563844233) (lf 7822239228152575868956) (lf 14563844233) (lf 14563844233)) (node (lf 1482805) (lf 116560715481146) (lf 1482805) (lf 1482805)) (node (lf 66526426882133) (lf 7674728314962298044424) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277089) (lf 8781532981377116962864) (lf 3277089) (lf 3277089))) (node (node (lf 10805813393) (lf 1008892086491807772) (lf 10805813393) (lf 10805813393)) (node (lf 105015911309487) (lf 126459138850916) (lf 105015911309487) (lf 105015911309487)) (node (lf 7181475939) (lf 7969786150348663422988) (lf 7181475939) (lf 7181475939)) (lf 3244369))))) (node (node (node (node (node (lf 286725) (lf 3359063) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 1026906485001322524) (lf 1335331) (lf 1335331)) (node (lf 140200551833759) (lf 128658296356966) (lf 140200551833759) (lf 140200551833759)) (node (lf 15772459235) (lf 8781505939988143390732) (lf 15772459235) (lf 15772459235))) (node (node (lf 221195) (lf 1080949681804935196) (lf 221195) (lf 221195)) (node (lf 8486322021408760414342) (lf 100067101294636) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933166948361) (lf 1053954471044661324) (lf 48933166948361) (lf 48933166948361)) (node (lf 130857655943338) (lf 7010510428015306260502) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 14026940553) (lf 9329115208) (lf 14026940553) (lf 14026940553)) (node (lf 1433647) (lf 8855419039062914973748) (lf 1433647) (lf 1433647)) (node (lf 132505178595533) (lf 1144037459111116896) (lf 132505178595533) (lf 132505178595533)) (node (lf 7986667575) (lf 7305793446681575456800) (lf 7986667575) (lf 7986667575))) (node (node (lf 118757323341960) (lf 8486322014807327686684) (lf 118757323341960) (lf 118757323341960)) (node (lf 12148170901) (lf 12483231802) (lf 12148170901) (lf 12148170901)) (node (lf 66526963769429) (lf 7969930263337716285448) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309861) (lf 8781623053369664536624) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335431) (lf 3457383) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 819747495990444072) (lf 55528357437477) (lf 55528357437477)) (node (lf 14161600707) (lf 1008922871206674504) (lf 14161600707) (lf 14161600707)) (node (lf 125909316706469) (lf 7305586274501646270484) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 112711552835717) (lf 12080701492) (lf 112711552835717) (lf 112711552835717)) (node (lf 11342766245) (lf 8043699245025388494892) (lf 11342766245) (lf 11342766245)) (node (lf 129207314800843) (lf 8855446078252865290324) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192090799) (lf 7453367393773962166294) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013756563) (lf 117657073287254) (lf 12013756563) (lf 12013756563)) (node (lf 12819226795) (lf 112162400469046) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 6493884492663606050824) (lf 14295916691) (lf 14295916691)) (node (lf 17114718399) (lf 7010555471708161441828) (lf 17114718399) (lf 17114718399))) (node (node (lf 8043492070650799079562) (lf 128653330300956) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1107989974220161190) (lf 16107044936) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 745557) (lf 5903633720499123699724) (lf 745557) (lf 745557)) (node (lf 3178801) (lf 8781587035567761784900) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630618117) (lf 3391859) (lf 4630618117) (lf 4630618117)) (node (lf 125906229469349) (lf 11275272232) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111747289221) (lf 1080992560946430024) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781959) (lf 7969714097152671875092) (lf 16577781959) (lf 16577781959))) (node (node (lf 1187979) (lf 1138760) (lf 1187979) (lf 1187979)) (node (lf 102815948431523) (lf 819754096281436212) (lf 102815948431523) (lf 102815948431523)) (node (lf 936861435992506508) (lf 981902374564741206) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9372022478413690945710) (lf 7305631313796454940698) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14295408773) (lf 92369446043676) (lf 14295408773) (lf 14295408773)) (node (lf 97318524526761) (lf 8043699250522946633782) (lf 97318524526761) (lf 97318524526761)) (node (lf 972894631594852500) (lf 6125057697579801018376) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3326217) (lf 7305766428382346068006) (lf 3326217) (lf 3326217))) (node (node (lf 10537312397) (lf 8633995046589074866204) (lf 10537312397) (lf 10537312397)) (node (lf 1414162721943142426) (lf 125358553464916) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 17114603727) (lf 7453178237092054122508) (lf 17114603727) (lf 17114603727)) (lf 3440955))) (node (node (node (lf 319495) (lf 3441023) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 963862687287787560) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821735768226848774) (lf 8265105227498765598796) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131956832239784) (lf 7674755343157132083220) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 1140957193) (lf 15436177510) (lf 1140957193) (lf 1140957193)) (node (lf 26941055082509) (lf 954862082686779444) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695947) (lf 1035947769116541018) (lf 1695947) (lf 1695947)) (node (lf 2023635) (lf 7969885237237047148570) (lf 2023635) (lf 2023635))) (node (node (lf 14429708439) (lf 6715425576528734748700) (lf 14429708439) (lf 14429708439)) (node (lf 3959873587) (lf 8412724203990356328502) (lf 3959873587) (lf 3959873587)) (node (lf 14430134471) (lf 7305703361494888349704) (lf 14430134471) (lf 14430134471)) (node (lf 3277079) (lf 8781541985277836836906) (lf 3277079) (lf 3277079))) (node (node (lf 12819095703) (lf 963856090218020892) (lf 12819095703) (lf 12819095703)) (node (lf 1564735) (lf 126458467762266) (lf 1564735) (lf 1564735)) (node (lf 6510288977) (lf 7305658327697637818380) (lf 6510288977) (lf 6510288977)) (lf 3293511)))) (node (node (node (node (lf 286731) (lf 3318163) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 1080949680529866780) (lf 11208532131) (lf 11208532131)) (node (lf 1144019321196232862) (lf 131957099724906) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15504007363) (lf 8781532961585907662860) (lf 15504007363) (lf 15504007363))) (node (node (lf 1269899) (lf 11275395112) (lf 1269899) (lf 1269899)) (node (lf 26940786663461) (lf 116559775957036) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979623499) (lf 8043744303011894837332) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929895) (lf 8781415873493153955862) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7674638256168252833928) (lf 112159515148364) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449485359) (lf 8855446060660679245876) (lf 7449485359) (lf 7449485359)) (node (lf 132505178579089) (lf 1144039658134372452) (lf 132505178579089) (lf 132505178579089)) (node (lf 16577781975) (lf 7674737335355692335136) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738724379) (lf 102265050841116) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309031) (lf 1008908579166224442) (lf 4228309031) (lf 4228309031)) (node (lf 14564384981) (lf 6051198665889813790732) (lf 14564384981) (lf 14564384981)) (node (lf 3260711) (lf 8781532989073698357310) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597579) (lf 3457387) (lf 1597579) (lf 1597579)) (node (lf 88255274414894044227608610) (lf 8633913988392851816488) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8338874188302428700867) (lf 981902372551442504) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808136231) (lf 6272586620770541846548) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7527046286980976582794) (lf 98965375615028) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318121808009) (lf 8265096202707324796972) (lf 97318121808009) (lf 97318121808009)) (node (lf 8634058124478226456714) (lf 1026937271326900308) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 140203773485287) (lf 7674737329858134196246) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 46732801122323) (lf 1035947770391609434) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040583343) (lf 123157516910646) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 5682263782215928414216) (lf 14698569923) (lf 14698569923)) (node (lf 3219847) (lf 7305766427282834440228) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 918820090991411228) (lf 1286173) (lf 1286173)) (node (lf 9076653868811560468630) (lf 117661435084876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794701) (lf 7231799293808627335180) (lf 794701) (lf 794701)) (node (lf 3309873) (lf 7969930297422576746566) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000343173) (lf 3375481) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436549) (lf 1053934678895558696) (lf 125906229436549) (lf 125906229436549)) (node (lf 954875284410613892) (lf 1144046255204073544) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407143526567) (lf 7231916391796985692180) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695889) (lf 14362402902) (lf 1695889) (lf 1695889)) (node (lf 129204361715875) (lf 112162266251316) (lf 129204361715875) (lf 129204361715875)) (node (lf 1695823) (lf 1008923972329013334) (lf 1695823) (lf 1695823)) (node (lf 202317723713584) (lf 7969732114849716273178) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 7822230220957683957892) (lf 8043537106642709839900) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030833321) (lf 8634031089679745056822) (lf 132503030833321) (lf 132503030833321)) (node (lf 48934106488855) (lf 7969732104954111623176) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260685) (lf 7674728331454972461094) (lf 3260685) (lf 3260685))) (node (node (lf 2214846487) (lf 7896161312436369653788) (lf 2214846487) (lf 2214846487)) (node (lf 12550824107) (lf 14228062292) (lf 12550824107) (lf 12550824107)) (node (lf 14698602655) (lf 6125039685380314759180) (lf 14698602655) (lf 14698602655)) (lf 3244351))) (node (node (node (lf 1368199) (lf 819740903416971292) (lf 1368199) (lf 1368199)) (node (lf 96218610196643) (lf 1008898683561574440) (lf 96218610196643) (lf 96218610196643)) (node (lf 1035941177349128326) (lf 8486484170782192386124) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16107995304) (lf 7010456384819777716246) (lf 16107995304) (lf 16107995304))) (node (node (lf 2214731785) (lf 16107044875) (lf 2214731785) (lf 2214731785)) (node (lf 1351106279510409228) (lf 8486421107193269551156) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1958095) (lf 1144034160576233562) (lf 1958095) (lf 1958095)) (node (lf 1728691) (lf 7969741125347505913888) (lf 1728691) (lf 1728691))) (node (node (lf 10805764245) (lf 8264952078723155656732) (lf 10805764245) (lf 10805764245)) (node (lf 12148170899) (lf 1035927977907241014) (lf 12148170899) (lf 12148170899)) (node (lf 14430036119) (lf 8781442887394336833544) (lf 14430036119) (lf 14430036119)) (node (lf 3195163) (lf 7231979457584931782704) (lf 3195163) (lf 3195163))) (node (node (lf 1297054836638056464) (lf 8634058096983858167836) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 69823216705583) (lf 139652607492186) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101272273) (lf 7453250294686092181516) (lf 15101272273) (lf 15101272273)) (lf 3162443)))) (node (node (node (node (lf 548899) (lf 3391845) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 7527046293573482151976) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 139654083887216) (lf 4765294659) (lf 4765294659)) (node (lf 8634112179769926238370) (lf 7674755338759085572108) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 42334217805837) (lf 1035920282600914984) (lf 42334217805837) (lf 42334217805837)) (node (lf 26940786663433) (lf 125355869110316) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385788735498) (lf 963886876543598676) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574799) (lf 7969786155846221561878) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1812127763) (lf 1008922874092453972) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 9371972909123995729972) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069898670224) (lf 1080992561483350122) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 206716307161176) (lf 7969930276531855818784) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 85232590957989897410068490) (lf 10469572636) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015642841255) (lf 13690830920) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 7010429357724455305228) (lf 1794139) (lf 1794139)) (node (lf 3195179) (lf 7969930293024530235454) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7158066364012550996100) (lf 3309935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119098552483) (lf 116559507521576) (lf 95119098552483) (lf 95119098552483)) (node (lf 55531042054213) (lf 1144031961552699464) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400238163494748198) (lf 7969687075554907602964) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 647185) (lf 100064887242806) (lf 647185) (lf 647185)) (node (lf 792726454291169416) (lf 981879284820557868) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535388921869) (lf 9371981933915436531796) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203773485231) (lf 7969930271034297679894) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10537312403) (lf 1026943869671735392) (lf 10537312403) (lf 10537312403)) (node (lf 62125695688749) (lf 131953610063926) (lf 62125695688749) (lf 62125695688749)) (node (lf 5704933445) (lf 7305586267904576503816) (lf 5704933445) (lf 5704933445)) (node (lf 3318163) (lf 8781541981979301953572) (lf 3318163) (lf 3318163))) (node (node (lf 18143888187405) (lf 1080949679992668188) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120606761) (lf 126457528238156) (lf 8120606761) (lf 8120606761)) (node (lf 630813) (lf 7969669056758351577100) (lf 630813) (lf 630813)) (node (lf 3522869) (lf 8781623070961850581072) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074117765) (lf 3473785) (lf 11074117765) (lf 11074117765)) (node (lf 8412526037914533249156) (lf 8265060171711282511912) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026937276964839556) (lf 8265096220299510841420) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 131407143297191) (lf 7231979442191768993812) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302663) (lf 15033491552) (lf 1302663) (lf 1302663)) (node (lf 8633859947400709554314) (lf 123157382692916) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5302214727) (lf 1053959968602800214) (lf 5302214727) (lf 5302214727)) (node (lf 132507191877809) (lf 7969759136447480545306) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10256777031044682629126) (lf 9371702679952213475356) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1080961229026328744) (lf 8265105215404137693238) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12618104419557713690646) (lf 7231871349203642138632) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3244303) (lf 7231916403891613597738) (lf 3244303) (lf 3244303))) (node (node (lf 4228112407) (lf 8486457122796149047324) (lf 4228112407) (lf 4228112407)) (node (lf 855786745484361882) (lf 125358687682646) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 17114521759) (lf 7231844329804901122060) (lf 17114521759) (lf 17114521759)) (lf 3547567))) (node (node (node (lf 9740205138888510980100) (lf 918820095219302428) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 127005338443943) (lf 1053934679835361320) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535120453701) (lf 8412724216084984234060) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630363545429098538) (lf 7010483406417541988374) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 5436088337) (lf 1138808) (lf 5436088337) (lf 5436088337)) (node (lf 11611234469) (lf 8486457135990288580660) (lf 11611234469) (lf 11611234469)) (node (lf 53331750395977) (lf 8855473106447699329120) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147495) (lf 7305703374689027883040) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563942551) (lf 100066027552796) (lf 14563942551) (lf 14563942551)) (node (lf 12550824099) (lf 1144014369366933558) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 7969849198544423469064) (lf 1777753) (lf 1777753)) (node (lf 3178785) (lf 7305793455477668479024) (lf 3178785) (lf 3178785))) (node (node (lf 1297089471455658000) (lf 8486511165991677591580) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 11732696719070832541726) (lf 131956428636256) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 123709555343520) (lf 7231916387398939181068) (lf 123709555343520) (lf 123709555343520)) (lf 3342667)))) (node (node (node (node (lf 1204357) (lf 3539301) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 774711502937882664) (lf 15235113123) (lf 15235113123)) (node (lf 13624713411) (lf 1080976068271767624) (lf 13624713411) (lf 13624713411)) (node (lf 1603336999258325028) (lf 8781623033578455236620) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 112709673787525) (lf 11543863340) (lf 112709673787525) (lf 112709673787525)) (node (lf 2751766537) (lf 139649520484396) (lf 2751766537) (lf 2751766537)) (node (lf 120410282221763) (lf 981901275053113428) (lf 120410282221763) (lf 120410282221763)) (node (lf 110621361578709332299202606) (lf 7674701301061115166742) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14161191059) (lf 981902375839809622) (lf 14161191059) (lf 14161191059)) (node (lf 11879702695) (lf 102266795671606) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 5682227753418909384712) (lf 6107619411) (lf 6107619411)) (node (lf 210015244697662) (lf 7305658340891777351716) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 120407194820755) (lf 119857237147676) (lf 120407194820755) (lf 120407194820755)) (node (lf 135802505322663) (lf 15033172040) (lf 135802505322663) (lf 135802505322663)) (node (lf 14698504347) (lf 7674512144379207122956) (lf 14698504347) (lf 14698504347)) (node (lf 3326251) (lf 7969885260326791331908) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483101701) (lf 3441009) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436579) (lf 125355600674856) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111747289283) (lf 1144037459110920264) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007335) (lf 7010483405318030360596) (lf 15504007335) (lf 15504007335))) (node (node (lf 385055) (lf 1053944576715079738) (lf 385055) (lf 385055)) (node (lf 90068884478223274941366282) (lf 1035922480349102124) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 1080980466855444564) (lf 114912724082829) (lf 114912724082829)) (node (lf 9372026984762366017710) (lf 6125039693076896153626) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10537312389) (lf 131950724448368) (lf 10537312389) (lf 10537312389)) (node (lf 11216124826914795126824) (lf 963870381587365942) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 117112149942421) (lf 7969687068957837836296) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211529) (lf 7453277330577507614758) (lf 3211529) (lf 3211529))) (node (node (lf 10537361557) (lf 8043699236229295472668) (lf 10537361557) (lf 10537361557)) (node (lf 1531963) (lf 139651667968076) (lf 1531963) (lf 1531963)) (node (lf 15101288607) (lf 6272586616372495335436) (lf 15101288607) (lf 15101288607)) (lf 3277113))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (node (lf 56628003282983) (lf 954855488033030184) (lf 56628003282983) (lf 56628003282983)) (node (lf 56630687948871) (lf 8855392030659290234956) (lf 56630687948871) (lf 56630687948871)) (node (lf 15504023721) (lf 8781532965983954173972) (lf 15504023721) (lf 15504023721))) (node (node (lf 1695903) (lf 15301640203) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 131953475846196) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 1008926171352268890) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 8781505947684724785178) (lf 811091) (lf 811091))) (node (node (lf 10671546515) (lf 8043555121041219354652) (lf 10671546515) (lf 10671546515)) (node (lf 1080961228892078224) (lf 8265123229802647207990) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16577667287) (lf 7969741112153366380552) (lf 16577667287) (lf 16577667287)) (node (lf 3227925) (lf 7231979454286396899370) (lf 3227925) (lf 3227925))) (node (node (lf 1319071) (lf 9371900838335818137628) (lf 1319071) (lf 1319071)) (node (lf 1482925) (lf 14362280022) (lf 1482925) (lf 1482925)) (node (lf 1144037465285836958) (lf 8781370831999322030092) (lf 1144037465285836958) (lf 1144037465285836958)) (lf 3162439))) (node (node (node (lf 11342520453) (lf 1008892087766876188) (lf 11342520453) (lf 11342520453)) (node (lf 127005875298467) (lf 7822230229749414133804) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120453641) (lf 1026932873280389196) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411765419) (lf 7969714098252183502870) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11879456909) (lf 112159514787912) (lf 11879456909) (lf 11879456909)) (node (lf 97318390243469) (lf 8265105214304626065460) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553310987325458780586000) (lf 1053965466160939104) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800663) (lf 7305766425083811184672) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563942537) (lf 7896026204447548293148) (lf 14563942537) (lf 14563942537)) (node (lf 3557187621) (lf 119859250413626) (lf 3557187621) (lf 3557187621)) (node (lf 53332287348809) (lf 7969876220142187741192) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293473) (lf 7674737344151785357360) (lf 3293473) (lf 3293473))) (node (node (lf 15100813469) (lf 9371954881531346681884) (lf 15100813469) (lf 15100813469)) (node (lf 105015911309471) (lf 128658162139236) (lf 105015911309471) (lf 105015911309471)) (node (lf 6778806339) (lf 8781442889593360089100) (lf 6778806339) (lf 6778806339)) (lf 3293521))))) (node (node (node (node (node (lf 548869) (lf 3408215) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 8855473069064303984668) (lf 2617548835) (lf 2617548835)) (node (lf 860289795624386718) (lf 131956831289446) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15369789635) (lf 7305793435686459179020) (lf 15369789635) (lf 15369789635))) (node (node (lf 352267) (lf 85771236081692) (lf 352267) (lf 352267)) (node (lf 8486322024707362447494) (lf 102266124582956) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 48933703852041) (lf 1080976068808933452) (lf 48933703852041) (lf 48933703852041)) (node (lf 129207784521898) (lf 7969741119849947774998) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 11879587985) (lf 954875280517398604) (lf 11879587985) (lf 11879587985)) (node (lf 3288719403) (lf 981883682867068980) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353743) (lf 1035953266674679908) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114783975) (lf 7674728328156437577760) (lf 17114783975) (lf 17114783975))) (node (node (lf 118757994446984) (lf 8633895967397272535068) (lf 118757994446984) (lf 118757994446984)) (node (lf 12148056213) (lf 8043735281518988918842) (lf 12148056213) (lf 12148056213)) (node (lf 66526426865737) (lf 5534689831825006821388) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162407) (lf 7305793463174249873470) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597575) (lf 3359083) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 8633895973994342301736) (lf 55528894308389) (lf 55528894308389)) (node (lf 15235342531) (lf 1053958868151468104) (lf 15235342531) (lf 15235342531)) (node (lf 15369543845) (lf 7674521155976508391444) (lf 15369543845) (lf 15369543845))) (node (node (lf 6346382602072256233604) (lf 12080734260) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318121824393) (lf 8412634126500250615852) (lf 97318121824393) (lf 97318121824393)) (node (lf 129207314768067) (lf 1008922872817385556) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203907735783) (lf 7674728322658879438870) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14161240211) (lf 1144031962425442390) (lf 14161240211) (lf 14161240211)) (node (lf 16040452267) (lf 116560447045686) (lf 16040452267) (lf 16040452267)) (node (lf 14698602707) (lf 7231754255613330292744) (lf 14698602707) (lf 14698602707)) (node (lf 140204243271870) (lf 7305703376888051138596) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 8043618172539944263818) (lf 131951865233436) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1107989974220161174) (lf 983112) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 745549) (lf 6051207673089068548108) (lf 745549) (lf 745549)) (node (lf 3211569) (lf 8781623064364780814404) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483200005) (lf 3473779) (lf 2483200005) (lf 2483200005)) (node (lf 125905424130181) (lf 139649252048936) (lf 125905424130181) (lf 125905424130181)) (node (lf 125907840311429) (lf 128650914381896) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577781927) (lf 6494019607249497178132) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187975) (lf 13691347020) (lf 1187975) (lf 1187975)) (node (lf 129204227498147) (lf 102266661453876) (lf 129204227498147) (lf 129204227498147)) (node (lf 114362968260748) (lf 9371927891819419615318) (lf 114362968260748) (lf 114362968260748)) (node (lf 1974385) (lf 7674566195271317061658) (lf 1974385) (lf 1974385))) (node (node (lf 14295670933) (lf 7527028272577902870556) (lf 14295670933) (lf 14295670933)) (node (lf 132503030849709) (lf 8265060179407863906358) (lf 132503030849709) (lf 132503030849709)) (node (lf 117112082825364) (lf 6272631650169745866760) (lf 117112082825364) (lf 117112082825364)) (node (lf 3178765) (lf 7969849215037097885734) (lf 3178765) (lf 3178765))) (node (node (lf 720662262378037388) (lf 8855355975473992138780) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12819325107) (lf 126458065109076) (lf 12819325107) (lf 12819325107)) (node (lf 17114603679) (lf 7674539165976971395084) (lf 17114603679) (lf 17114603679)) (lf 3473723))) (node (node (node (lf 581639) (lf 3473791) (lf 581639) (lf 581639)) (node (lf 88859811120682653817520134) (lf 8265123222106065813544) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768159698950) (lf 8855401037858544992332) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131956832239784) (lf 8781587009179482718228) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 2214731789) (lf 15704580202) (lf 2214731789) (lf 2214731789)) (node (lf 1351106279510458404) (lf 981883680853655604) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040714443) (lf 9371981937213971415130) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 8781541976481743814682) (lf 2023603) (lf 2023603))) (node (node (lf 14429905047) (lf 98966515908636) (lf 14429905047) (lf 14429905047)) (node (lf 12282405043) (lf 8634085132875273601078) (lf 12282405043) (lf 12282405043)) (node (lf 14430134423) (lf 7453277314084833198088) (lf 14430134423) (lf 14430134423)) (node (lf 3293463) (lf 7674755355251759988778) (lf 3293463) (lf 3293463))) (node (node (lf 1302679) (lf 8265123215508996046876) (lf 1302679) (lf 1302679)) (node (lf 34638576148527) (lf 128657491050586) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510223393) (lf 7969741114352389636108) (lf 6510223393) (lf 6510223393)) (lf 3342663)))) (node (node (node (node (lf 548875) (lf 3490145) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 1144000075715772444) (lf 11476967587) (lf 11476967587)) (node (lf 1144019320927797406) (lf 15704457322) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15504007331) (lf 7674737324360576057356) (lf 15504007331) (lf 15504007331))) (node (node (lf 1400971) (lf 11274616843) (lf 1400971) (lf 1400971)) (node (lf 2751782949) (lf 117659287601196) (lf 2751782949) (lf 2751782949)) (node (lf 99739700883462732043010058) (lf 8265105231896812109908) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826572574827) (lf 7231916392896497319958) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1204243) (lf 963886877550231636) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 1008905280631341108) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353681) (lf 1053968764695822438) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577781943) (lf 7969885240535582031904) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738740763) (lf 7822257242551085383708) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309015) (lf 1026922977675739194) (lf 4228309015) (lf 4228309015)) (node (lf 15101272279) (lf 6124985642184786214924) (lf 15101272279) (lf 15101272279)) (node (lf 3309863) (lf 7674737351848366751806) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3162479) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 837761897721184296) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 1008923970718318664) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219142) (lf 7010456383720266088468) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 7527046286980775231620) (lf 12214919222) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879653541) (lf 8412670155297269645356) (lf 11879653541) (lf 11879653541)) (node (lf 8634058124478159274122) (lf 8634112170965712289876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411994831) (lf 7969885235038023893014) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 46732801122309) (lf 119856096542810) (lf 46732801122309) (lf 46732801122309)) (node (lf 8781505959783715651750) (lf 125356540198966) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569875) (lf 5903624711100845686792) (lf 14698569875) (lf 14698569875)) (node (lf 3252619) (lf 7969849213937586257956) (lf 3252619) (lf 3252619))) (node (node (lf 18143888236565) (lf 954848888547246108) (lf 18143888236565) (lf 18143888236565)) (node (lf 3691421737) (lf 119860458373196) (lf 3691421737) (lf 3691421737)) (node (lf 794653) (lf 7305586270103599759372) (lf 794653) (lf 794653)) (node (lf 3391797) (lf 8781587036667273412678) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074084997) (lf 3408249) (lf 11074084997) (lf 11074084997)) (node (lf 6641602578041397330052) (lf 92367030386728) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026932878448541828) (lf 139646433427528) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 127008828350631) (lf 7305703368091958116372) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302667) (lf 14362435670) (lf 1302667) (lf 1302667)) (node (lf 129205167055019) (lf 116560312827956) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436465227) (lf 1026938370838528086) (lf 5436465227) (lf 5436465227)) (node (lf 202317723467824) (lf 7969741122048971030554) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1237015) (lf 8264898035527627112476) (lf 1237015) (lf 1237015)) (node (lf 132503030833297) (lf 954863184614424630) (lf 132503030833297) (lf 132503030833297)) (node (lf 12618104419557713788998) (lf 6272640657369000624136) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3293453) (lf 7674737338654227218470) (lf 3293453) (lf 3293453))) (node (node (lf 4228128799) (lf 8043735265026314502172) (lf 4228128799) (lf 4228128799)) (node (lf 12550758555) (lf 139652204838996) (lf 12550758555) (lf 12550758555)) (node (lf 17114554575) (lf 6272613637970259607564) (lf 17114554575) (lf 17114554575)) (lf 3277119))) (node (node (node (lf 1630343) (lf 10470088732) (lf 1630343) (lf 1630343)) (node (lf 100616656707747) (lf 9371954888128416448552) (lf 100616656707747) (lf 100616656707747)) (node (lf 1035945575395639430) (lf 8855419052257054507084) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 7674539171474529533974) (lf 1925227) (lf 1925227))) (node (node (lf 3288473609) (lf 16107266160) (lf 3288473609) (lf 3288473609)) (node (lf 97318390292645) (lf 918833288083767348) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 8634103170363527299168) (lf 1712209) (lf 1712209)) (node (lf 135255098540210) (lf 6494019613846566944800) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10134659209) (lf 8412526031313100505116) (lf 10134659209) (lf 10134659209)) (node (lf 12550856883) (lf 9371981917422762115126) (lf 12550856883) (lf 12550856883)) (node (lf 16577650839) (lf 7231979435594699227144) (lf 16577650839) (lf 16577650839)) (node (lf 3244315) (lf 7305766433879904206896) (lf 3244315) (lf 3244315))) (node (node (lf 10625756950164884652048) (lf 981870488727535644) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 69823216705567) (lf 125359358771296) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101272225) (lf 7969759128750899150860) (lf 15101272225) (lf 15101272225)) (lf 3195211)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 7822194198753371848744) (lf 12013854883) (lf 12013854883)) (node (lf 5033730115) (lf 17046683768) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 7969903243938975268876) (lf 1876069) (lf 1876069))) (node (node (lf 80999653353768227677749252) (lf 1053934681110429736) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 2751782921) (lf 126455380754476) (lf 2751782921) (lf 2751782921)) (node (lf 113813212455107) (lf 9371909876321398472788) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826438324327) (lf 8781442895090918227990) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10134659219) (lf 1035944471856726100) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 1035926878395613236) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 1144042956669255786) (lf 1728595) (lf 1728595)) (node (lf 2089087) (lf 8781587015776552484896) (lf 2089087) (lf 2089087))) (node (node (lf 120407194837147) (lf 112160655638556) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642841239) (lf 14227767368) (lf 105015642841239) (lf 105015642841239)) (node (lf 6107521051) (lf 7231790286609372577804) (lf 6107521051) (lf 6107521051)) (node (lf 3244331) (lf 8781587032269226901566) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1089541) (lf 3342703) (lf 1089541) (lf 1089541)) (node (lf 99517145063587) (lf 117659019165736) (lf 99517145063587) (lf 99517145063587)) (node (lf 55531042086981) (lf 119854821228616) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208400242012120989734) (lf 6051252713483388846100) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 253963) (lf 12483354682) (lf 253963) (lf 253963)) (node (lf 1400875) (lf 8486511174787770613804) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 8855491114249139077204) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773452495) (lf 8781587010278994346006) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12147925139) (lf 123154631426144) (lf 12147925139) (lf 12147925139)) (node (lf 62125695672361) (lf 12214796342) (lf 62125695672361) (lf 62125695672361)) (node (lf 5704818709) (lf 7674521149379438624776) (lf 5704818709) (lf 5704818709)) (node (lf 3350935) (lf 6494019617145101828134) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397517) (lf 85769960620060) (lf 88521223397517) (lf 88521223397517)) (node (lf 171527438237736) (lf 128656551526476) (lf 171527438237736) (lf 171527438237736)) (node (lf 15101288663) (lf 8781325796003048243212) (lf 15101288663) (lf 15101288663)) (lf 3178809))) (node (node (node (lf 13221601413) (lf 3506553) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 918826691014000680) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 8412670172889455689804) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 7969849205141493235732) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433735) (lf 15033524320) (lf 1433735) (lf 1433735)) (node (lf 8633913991695816810634) (lf 125356405981236) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449731147) (lf 1144031961552978006) (lf 7449731147) (lf 7449731147)) (node (lf 16174948529) (lf 7969786158045244817434) (lf 16174948529) (lf 16174948529))) (node (node (lf 10256777044238822162438) (lf 6641602571436743295004) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8855234388183685070992) (lf 8486466144289054965814) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14564384979) (lf 7305658325498614562824) (lf 14564384979) (lf 14564384979)) (node (lf 3260687) (lf 7305703380186586021930) (lf 3260687) (lf 3260687))) (node (node (lf 10805829787) (lf 8634031075386093895708) (lf 10805829787) (lf 10805829787)) (node (lf 1532085) (lf 126458199326806) (lf 1532085) (lf 1532085)) (node (lf 1144037465285902542) (lf 7305631306099873546252) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3178821))) (node (node (node (lf 79791760605864921497911300) (lf 954848892238331932) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875314855) (lf 1080956277599633448) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933166964805) (lf 8634085144969901506636) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630361895557480490) (lf 7231844335302459260950) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5436219409) (lf 17046757502) (lf 5436219409) (lf 5436219409)) (node (lf 95119232770189) (lf 954862085102796852) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843418185) (lf 1035951067651424352) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147479) (lf 7969786161343779700768) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563860617) (lf 819740898920677404) (lf 14563860617) (lf 14563860617)) (node (lf 12550824083) (lf 12482838586) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348821) (lf 8781505937789120135176) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211553) (lf 7674728336952530599984) (lf 3211553) (lf 3211553))) (node (node (lf 10805829789) (lf 8634085118581622439964) (lf 10805829789) (lf 10805829789)) (node (lf 11732696719070564040734) (lf 15033368672) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1859683) (lf 7305703363693911605260) (lf 1859683) (lf 1859683)) (lf 3178833)))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 98967321215016) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 112158239719496) (lf 14161584323) (lf 14161584323)) (node (lf 195719848296484) (lf 5682272796012252938260) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 112710479126669) (lf 94567328710700) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288670217) (lf 954857684640268332) (lf 3288670217) (lf 3288670217)) (node (lf 129206375243971) (lf 9371927890719907987540) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192090855) (lf 7969849206241004863510) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10403111059) (lf 1008923973335646294) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 8633913996089433210934) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 5903588682303826657288) (lf 14430150867) (lf 14430150867)) (node (lf 17114783983) (lf 7969741127546529169444) (lf 17114783983) (lf 17114783983))) (node (node (lf 120409073901723) (lf 123155772080156) (lf 120409073901723) (lf 120409073901723)) (node (lf 135802505322647) (lf 15301640264) (lf 135802505322647) (lf 135802505322647)) (node (lf 120410684874907) (lf 7969660049559096819724) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391789) (lf 8781541999571487998020) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (node (lf 95119098552453) (lf 126455112319016) (lf 95119098552453) (lf 95119098552453)) (node (lf 125907840311491) (lf 1053968763756265544) (lf 125907840311491) (lf 125907840311491)) (node (lf 16577847527) (lf 7231844334202947633172) (lf 16577847527) (lf 16577847527))) (node (node (lf 647199) (lf 102263910498362) (lf 647199) (lf 647199)) (node (lf 90068884532267569981440010) (lf 1053936878858616876) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713566560397) (lf 9372026969911710318676) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855513644349823500462) (lf 6272613645666841002010) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12147990677) (lf 139647305891960) (lf 12147990677) (lf 12147990677)) (node (lf 91882494582086001678942224) (lf 981884780365283382) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311307415701) (lf 7231844327605877866504) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227913) (lf 7969786164642314584102) (lf 3227913) (lf 3227913))) (node (node (lf 10537361549) (lf 8265060165114212745244) (lf 10537361549) (lf 10537361549)) (node (lf 34638576050203) (lf 117661971955796) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101255887) (lf 7010456379322219577356) (lf 15101255887) (lf 15101255887)) (lf 3309881))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540153895) (lf 9371900844932887904296) (lf 56628540153895) (lf 56628540153895)) (node (lf 98530627489893313900199942) (lf 954875279242330188) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175128745) (lf 7674737328758622568468) (lf 16175128745) (lf 16175128745))) (node (node (lf 1695919) (lf 15301959780) (lf 1695919) (lf 1695919)) (node (lf 26941055131685) (lf 12080578612) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712335) (lf 9371954915616207143002) (lf 1712335) (lf 1712335)) (node (lf 811059) (lf 7305793443383040573466) (lf 811059) (lf 811059))) (node (node (lf 12282159251) (lf 8412490002516081475612) (lf 12282159251) (lf 12282159251)) (node (lf 1466419) (lf 8412697182392592056374) (lf 1466419) (lf 1466419)) (node (lf 14564384919) (lf 8781397851398063046664) (lf 14564384919) (lf 14564384919)) (node (lf 3162391) (lf 8781505956480817807402) (lf 3162391) (lf 3162391))) (node (node (lf 10671579287) (lf 8043744272225569259548) (lf 10671579287) (lf 10671579287)) (node (lf 1482909) (lf 139652339056726) (lf 1482909) (lf 1482909)) (node (lf 1144037465017401502) (lf 7010501415318493364236) (lf 1144037465017401502) (lf 1144037465017401502)) (lf 3211591))) (node (node (node (lf 11342585993) (lf 1026906486276390940) (lf 11342585993) (lf 11342585993)) (node (lf 127005875364007) (lf 8264952087519248678956) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964745) (lf 8855473095452583051340) (lf 48933166964745) (lf 48933166964745)) (node (lf 129207851638955) (lf 6272631657866327261206) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14026940557) (lf 119856096297032) (lf 14026940557) (lf 14026940557)) (node (lf 11879686285) (lf 963869284357554228) (lf 11879686285) (lf 11879686285)) (node (lf 101553901283135817486237712) (lf 9371999954911015813216) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800631) (lf 7674701306558673305632) (lf 8523800631) (lf 8523800631))) (node (node (lf 87970997764232) (lf 8043600157037493141532) (lf 87970997764232) (lf 87970997764232)) (node (lf 3557072917) (lf 125356808634426) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769431) (lf 7674737322161552801800) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178789) (lf 7969885249331675054128) (lf 3178789) (lf 3178789))) (node (node (lf 123705863938193) (lf 8486529180390187106332) (lf 123705863938193) (lf 123705863938193)) (node (lf 140200551866551) (lf 131956697071716) (lf 140200551866551) (lf 140200551866551)) (node (lf 6778806307) (lf 7231979437793722482700) (lf 6778806307) (lf 6778806307)) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p39813 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x447626f80e092e325c404d4763856602023aac061018601843a8875510b2212c39d876300e644740a951218d9213fa88fc5ef0ae54476145838b0501446e04390a4a2331cc439d473580c2022439a90f6a17f01b485f50c1a18207ca877c41921dd445e030829700e60014131506da0da030a88ac30f20a1444e085910ea2231f7c3f7c85b0fdd443e047831b01c112b604884aca21b0e34135510b852e0184061875110b21cec03b800521d544261a780e0a0ef030c83b81548fc3030c3a8875510b2212c39d87e100ea001c22f510781fa4412257c091095d4416036831d01c1440e2f18500a2030e4c3c750ff8726429287ec68d189143ee01c809aa1ef133c030841921ed43e603090f788fa1182879d0f3018543d63fb84fea1e71d5439f80768eb71d6c06150f180c20552877c671092943b63a880c2a1d7414c132484590ba211437050e98dae0d6a873c061052200f403950e5877e0fc2871c73f0f514386076829506121e3a82ec6c706b51e3e0309087101a1e3c1318011000a4172843c0610e861d9c843506da0da09a23e7c8330f9d437e36b8356a0bf030c82f81f2a1bb0b741a9479b901a1e6a86dc1e507491f6e42587da8fcf1f4c3f350d98da60d6a4b8c9710185435e02a82f721ab083c12747538ea6030a869d0a703d94346106824ea19f03241a950cd8e7e1d2a865c11502a50aee1df82ba907f01b441f50c9863e1032863c0870575431643187c390ba1f0a861c06101da07340f68153218341ec3bc50bf8c9211c284cc08b01fa0bf484c5003863a0a0241fc31d107d214642988508eb31d64061480190ba20023c9c79320060cea85ec273074942ee13b83a4a173142436c50b78dfa1c7285ac36507d60f0a835c0fb20d542ce27080e0a16313b42ee478781f21e1a824c0c9019e4122396c0c30e5a1e52857c8590f2542b62f68572a157082c316826aa153212c3c550a78ef21cfe425873e8077019414a803aa14b018c061907702b5428e3d28342a14303dc06147c190c21f0284fc79521060cfa01dc03b00e51d2642d8748a13b413419f509b8c36210e37088431025426602a80a6a117021c032820b21160af43c4907590b61e52836d0750f1527fe032908a92e31d4442c874692c303a4172833e8f0f022c02580a68e6f25844b8822913fd1cd63f380c30e6e1d6a394c7870f1e1ca439a873b0fca41b284bc755018541b68368076a12b030c23087552127212c3f050918f1e20343f2508f8f5a0cfa846c4e50bc1422e1058264a1130454839472f80c603bc14f80c30ea21d54394872f0e761d8c843c0730006054a7f4c04f1fd141c683880c2a10b025c19d87492107216c3d35081812241fe26d80e0a0fb41dc0615073a0e6030a83dc84b0ec541e6079904ea0ef1d8c83ac84b0ea941ce3ab8fff02a541c63ac906f86821eb639a87aca0db001c230506b81160704824475f90b21d7a834c063007a03b4825c0730186412c39d477190661dc27fccff90f0d1fce0e881528fbb21643c3476d90b61db2398c8590fb91cb642d87528013064c3b687710e5a1cc43a987f30186002424750678e521dd40f75065810e0c1c0799060a0c70194149826303da1e1c42c8774a0c307b4061905fa0961dd20d3c08d034d1d963b288330f1941760a9807320b71d7c7fcc8590e75210e430884284b3023c12c422b81223fe2023c37f008e08aa82cc7350f1d415e19483a8a0ab218c414c85d1051414e3c780c30e6a1d6212cc32505ad0946128801f04b141461058262a09f0cec826c0c30f4a412e42c8750a093014c053504780da0ca441fc20d05011ce639c883ea08b1bcc38d90439f921c52820c0210066093a81fc0511fbd102e27784c2835702340d544098816036c204503d8d4e1c9a81dc21704321bba81cc167075140de04f84caa06b027c21784caa0671bd438a47af90ba1eba818c4a1098d40be0848202a05b1c0422d854ea05707a420680df0bbd40a61b88034a04f084401a502580aa094a811c6ff0e39408628f858d203f05042a1501d8a1a1b6280dc1250ddd40660838352900b218440247b190a61ec280bc02f0062185280ac32505a5404e19182d4a023110c261500f8942130a42fc7190d96217c4308838a01b0074018844ca017083c17a82d2a01315b42b281289fc7108c7f150078122138c21184aea00b1e1c801c8590f49400627481e70ada17623e5c8590f953ffe41987649ffb11b4322c63b0c8a1bba109c0d301b200d2108c21104261bba7fdc06f09c611aa7fcc4e5095d3fde27680e09feb04742984ff383ba17627f8c0c701aa080a7f7ca9b07b22e127f6c5f109be14527f5c0db04050ab60348103055a02027f4c069056202027f3c10706b13f9619086c29fc7024427184a89fb7024420e8fda9fc313742edc06f083611b22ebc5db01ba175a7efc069020a02027eec1dd0be2137c2ee4fdb8976136c2544fd989ba11aa7ebc24d047a00d27eac32705ad3f4e10a82d29fa3213c40ac85d10293f3e37686e504ee0ea27e6c6ed0dca077c0f083a69f9719547e04fc9909a3f1e430885e9f8b049c0d24fc38a46149401a4fc1842a0c8c1444fbf8afa13d42444fbd9f7a15fc2c08b9c9f7b2e642c48bd2967b3eec59e858916a93eee2bf858116813ee65ee8bf70afa2e9a7dbc4f709f631ea244c45b0911) (ReplayFast.packedGroup 6 0x425c0068264a3d3022426b8810a3cf022c07d80e08e67209439951e580ae02a21fcc3bf07f1478e25684af23c3107426551938212464a8efc7490fbd477607880e501de37e28edc461223201da0ffc4e903ae15948e4859b03fe17628ecc1dd021244728ebc04100c6039c04b88490e8f1d7c3a34097836a025a8eac30b07e1474e3058680a3a30c2c3ac87d107e1473e01f847908c2473688c80748dab0c8436a84e10d7d472e0ef811f034547262cd8fc4a38f1c2439350df855e437a8e2c38f02a5470e3698358a38304941b481a2a337040c028919aa37f07541c98152a37b189c22751bb82d6157c0c4514781d6011425c809aa13f0b7c104909e8ca3184c8a3464b8c96194437751b98c2a1bba8dbc31f06b146d621384250ddd1cb60438311077e1cb28d9d075057d46c61c990cb0eca098a8d7c297222946b6876844ca357137423651a98a3e15028d3c20721ce3fe413151a589d611b2874c10b21d1468e03581e501c1468600d8080a33f1a84342519d87b610328cdc2b3010146661458080a32f0e3488a513380d644ca8cac0df0a21464e2f88202a32307a4203474d812e1d343bd81eca31f0c7c0f49122a2ef07a48bb518d8d861b048c5c60b0d0d46262f484fca30f1a8c07051858fa61e428c1c11702d546060f7809922ff1d243bb517d809e02028bdd0ed08a1455e2769156a2f3106c2355177865a3fda8b7c4e922dd45d630286868263025c098875d0e9545ce1c887f322e31d94134516f8ada11c28abc72522ad45b631186eea2d70d8c1e051698d8e199a8b3c4b9013145962b6846aa2c7137428851618836156c235515f8066113a8acc8110eb61cec3f39158a2bb121c03d515b8422094a8acc077000e117a87ac81121e9455e19686c2a2ab106c23951538e4a17828a8c21104ad453e39f8076a29b13ac2ed5145882a118284fc307213e0af289cc1c3014d449e392832d081d445e88a87650fe543ee40586e08ed703e40404191822a072c3a5874720f61dac0a98191071643e61de8406a1e31cfc03d50ef81fe13040554793810e0b7c1048792a1db108420f86eea1d701cc82d87f2a1c31cfc03950638612418a836c309051a03a402182e520d942ae82c874300e542460848510a1170a4c13143ab80aa070c8a243a387461b9c1d55085a12211823aac06d0ea9418e0799062801302240044793860e1e4a836c083210925c60418970a0d301948754ffd80ca41b27dcc06f1ff9218607691168e6b135439a472980ce1ca242ec1cd20d10aee04382ba90b70c2c1a14859811243ba429c0672155212e7de8fb89093073489c476380de1d8a423c06f224d21060e690f0906f0734870483589a243e2419c08321f520be187908a80ef018403b407380c201ca03cc06100f101d6030807480f7018403d4191810a0642131c06504c5026e041809a857b021c15e4193810a064a0cac0850329118e033846288c3019c23040978106025a248c0890921117e033845e88cf019c233446580ce1192133c06504cd09ae032826a84cb0194132426980ca09a20adc06302b50556031815482af018c0ab415980c605620a9c06302a5123e044848e8927022424940998106026215fc087057d125604484949047214c411480990a6202240bc853102d1e7e42e879e8f77212c3dd478390961e0a3aec84b0eb9204642c90ec8fdb216441747d590b21fb23e4c7d50f911ed63ea87b48f471f543d1480f9022203a405c8111015200e40888028fd720443f5482d908220b2412c84110491fa642087e89033210440c482790c2209a40fc861103d1f4e3e988368fff1f4c3ff480d901a20d23dfc80d0f7d1e1640687848f7b20cc3de477b90661dea395c85b0e551f6642d87d88f03216c3c046e190921b82399c8470dc1005e39980168e571cac00b50d381da0184869514b877e074c18883f0a22b019488a47f3822a018c3f950bf89ba42fa801c06d2005404e0479012a02b023c80a500b811e402a7ecc06f1fb13fb60848fec8953024425440af811602ba055c08b01553f2e0368fca850301b414044ab812212aa144c06d05110a160368284850701b4141428780da0a1a16dc08f05b50b4e04782d285ab023c16a42d7811e0b5a7e9c08f1fa50b6604782d888db01bc236416b80d605aa054c08b0151029e04580a6815b022c0564fc5811a3f120d2c08d0349068e04681a2835302340d4446f80de11ba238c06f08e111ae037846a9ff7108c7fd5149820a3fa27e0c06d1f811e4e3c982bc807703cc0e5803aa1a7434c03951478c2200d201dc1af21a600ea8a2c0fb01160c0405351438616420e079833a8f2b420c3ca50cb83a601941c990caa283008c018846c88e701bc239513f83ba1782828c29520a144f62ee85df2277149c2d050e58212144a3e8c80d0fa14146077878e8f170c5403281d321ca1e2c8284d678526359a850c3910f1d1e2e3c5884b0f99359e14b8d668feb1f4c3fa476b90b21daa833c4e1098d1d460798089214217a48338750a27304440a951378062114a89ac08d03c6448a040c06901010ab602782aca2670764070513189da4412897c16f0ae544b60af8128a2570834129472d8e5a0afa7eac08f1fa9443619386c48eaf019488640c38eae030a850c4cf214144a60818025003e1d8a893c10b224b137407051238216)) (q (ReplayFast.packedGroup 6 0x11aa487c91f122615fc487491f8b0a15ec48f53018c5a4c029b2c74b0f0608ba8c0c04123014cee103933aa6c717b42ca85d8a6c316740d2535f839a03cc83b535d871648e23a6c0e70e994d6e29886eea6b306d40d78dc8a6af146487d5355862e0c3c7b2535385223c9a9a8c2ff06a54d3e0da80e701311dbe38883ac826701040d981328ebb1d743b7534d81aa008c0dc83cb034546060da91809a831ba42a34d3f9a7e350c23a8d409a6f11d469b534b872620da9a4c2e501354d1e349862ea68b0f6c0d2534381de0a54184881120ee1cec0018072a683082c83449ff861e27fa8d3c291234d4a463889290a67f1e043d3533d8026119a99dc28d26154ce60e681f2a62f1c2c98b53379e0a11f478353358fc6424c7ff909700160552999c6e90dc615ca998c66d0cd6180c314532f8fde1e22996c5f90c314cae18a9100a653362c0e68d86a64f003c2334dc39b863b140d98dd69b8706d40d78dc2a4ff1d7c0a94d398de61c62697c4a10d0134b61c9831520f9347e0e8927e9a3b34746978d1b036234b268ecd1d1a3e06cc69c4d1d836a06bc68e53258452187a991c015000a476a990c5192059473e20a91ce9e773c7414d8f3aa63f0a341488d6aa63b01bc035851f0ae54c6e135876502b54c6606c80d50bbd4c5e036806b07fe0dbc1d6531580da01ac1b383a8a62709541ee8252a1f71c0487d902ca623007c140530f8e821f8c23e845f000e01d28eac1cf23a94c3682d8158a6170c2483447298e520992984c6e90dda087a983c2db07b20b52982c41508ee117a981c20726030c5c132514fa29e1fea97fc021004e00b40198fc30a891f6e3ed87f0a5fb084c23652fb8c161a2297cc0cd01961c9436252f7883a12a297ac5cb082141860e79060a5e7044c0d98192a5e31c2c39352ef8b3606aa976d03b05014bae1ed80a6a5d3074408a815aa5cf14a4972c42b0ddd3f8e2ce8fe2a5c70c3c13552e180b6113a96fc1d502b506f60de922ea5bb139c33c842b09554b6e13e83a4a5b3478c26352d780da0a0c01580e0a5ab147c969c7110ddd4b4621a92cf8bf61862966c4330c314b2e0ed9258a59319cc82a8718a45318148ba92290d014b1e25084c8a58b18141618682a5871a343008672a26f007489b52c18b22488295fc057015d462e048808f23153d063388f40a57b20142a852bb8b4624ba95cc5ab123140f6383903ca56f089430f52b58b4621f2959c4f70d954ac69588db3096636b2958c4b5096e3a9a00bc7bf002d4abe7e3871a9b9f16d42d489089b47373c6df83bf1b451ece40c87b2a55b162c90651e9a3d2428a792ce37036236326d1c08b011a368c6df4df385c60b7c6f94ddf9bbe0b847924e3b8122022c28484c69c5b17ec30d4dcf811e38b46e781b1036638ea6e7ce2d0116023c6c881af1b9d395e048808d1c3f14842d04da39cae0e4c70f8e6b036a368a955c8870b5224ba954c51f253b16342a14ebf807201ca31cc6390ddd395e045808d1d7a38ac0da8dba8f8f20b43e34e2d8116023c0468dbd1d7e06d471648f991620fac47c4dd38122023c8cf4dbf811602346e98dbe9c7b395c0d98e029ba74a7471e81b31ba536fe6df8ec0a54300a4067816b2546234c95085a910e14a9e28a84c6a54b3b6c78081b11c054a8e048808d22754a8647a83df11620ec4453529f8122022c2634e2f8d421b626dfce2f036a36fa94ec1af0362365294dc1b31bb54a66191821505054a5e82d8152a52b0c7410682a105054a4e02b80aa8a9f1b6c36e854ea523059c28f85410ae64a3e27485daa51b086c10e86eea517021c1838758a51308341528282a50f489c1f080a8a223135420c846722221252942c5ef0bbd4a0e26b84190c5a119a940c62d08c949fe08a9076a4fb3bec0d88ed8a4f707841e981a2a4f31bec38d5277820e49d60ed80e0a4e7041c938c1dd01c149be2758470a4db1b5c26e8512a4d70c6c1779269841e0b4a933c5290ad6109c37752658bf61872931c4b50966365a930c6cd24bf1ce442a51cda39a117a92ec10901f636723cec7d30f3937162468dc4a4b719541445259811e0c9407052578d06401a92ac111022a362283bc06320ed494e02e8034a4a31704204524f8c1a493638786eea497033406587250d811e56183833b0f2a431a924c30704120b7c15e524781be0334922c2832487007c04052418d920d0a91fc1df023e05aa91ec55b247713a4238445589c6115283ec1cd20fa056291cc1e107a60c94203523787a640521aec0fd01550d561ae80cb06a948d615c868f1ebd3f267e4871c9d0f0e3c74352338bf2186a918c81f1025426e2fc909aa45f04640d1522d8d1e1c6a915c5210a8148a6193900a88ab108c236444b8896008422a522781fe02aa912c057097e10742265223886a1862910c5210a85487e2908546a43b1b44340520f8de61814250920f0d01486e29092198886151a90bc245071148561b391fea4271c441d352118a3e1512907c68b0e31483628f8542a4171bcc38a520986ce0e22903c4a10b4148162c88540a407110c31452018a1217d28ffc71102ce0e9a8fec6050d0147ee192840c829305242a351098c12181c01a4347868e44228fcc6ab01c147de21784c2a3eb0d8c1e251f3841e0b528f8c851105547be26f850f01c147b62fd8676a3d701943f2909320b2) (q (ReplayFast.packedGroup 6 0x2ec42d38be0a943168c2d68baea93f3f4438a499f933a168c4cf549d86de4b52a4dc27d0cb11ec62d485af17c118763d888170702522c30e52e18a424b82a4ccbf7292f16bc4d454958b5e259aa49cbbd012a2a72a48c1450069523e38686eea91b09c4307821ea5c31504910841d25c1522e217812b0a8d522658785af12e5521ea4389c90b5a27eaa43c5b50b5e31ea63acc750b5a16bc4e05485a90a2ec42da899ea90b16b42d7899698eb31d42da89f2a9071c3c9ba52799056208c31850558a42017402c854695e716a45794c998d2e512482a927893a332642d185a913a1326664c85af139d52062d38c5ea8ff32742d18ca6a8fb0dbc1ea53bba7765122a3dd44920aa51baa3cc5a517d551de2d28c36a8eb146466254738452089c50849e78b66279aa38c5a313d9279e2d285ab13cd51a626d9468a8df1a5c37d8718a88709dca21546d8b4a16ac5f0546b8b4a16ac66f54698a1212b2a33c0fb014d519600f9002a8c716ac4c05461903e2132a2fc855104a18baa2ec6010d2e4f42a2dc5af194d51662d78ca8a8a316cca2854578b66259aa2ac36f28a71c3c1d454518b56267aa27c35106920382a19d43315c1315e2da8c56a89b16c44e0544b89de1a2c36c52e588524b92a20c03300425102a24c6010d2e19caa23c5b30b62265aa22c4e701c1510e387939ca88310ac20e86290cc2093a62ac44d0c5126fe4df8c55137216b44e84c558b5e16d462a49bf8b6216ac2d989bea87f276c2da8c5ea87b2eac2da8998a8772f349ffd3ff159d50e62fd92cd172d50de3d98380a86b26a49e3d3c712cd28ee1da8a3aa8671a5c56c543181fe02a2a17c6f717bd50b62158614a8570ecc50f5429876a28ca9eac4db27a930c62bd85871861509e1b7924ea84b108c27184aaa8473e547c884751f15508621a8994a83f0cb436c541d8852049c10984aea83712ec26d85410a46148425754198e121bba9f4c0cb019a4fa2a0bc0cd095d50560bb82b4a8271b641a68668a8234eec961540f895e136c265540d827244b2a05d3b7180105262228148a81320ac40b92cea80f23cc1d888aea80b07842065403876a28e2a00c3b5148d4ffe1d88b2696570ec459553fd8a5200d29fdc629048219aa9fcc1f701c14fde21584aea7eb161c38a53f38e0e180c32c53f189ce0c9c9f453ef8e160e929f6c7070cb14fae38783a4a7d30b6c01984ae987b16142c38c3c987316142c38c38a7cf1a4c82253e583be047c0d252e7a5ce12ba9f0c6fb0d261c6265bd3e1196d4f8e606869318094f863498cae98831a3c34b8c4099eb1a3c34b8cf499631a3c34b8cb0984315fc2c48c20a7bf3fd437753dd806a0ddc9edc52b0ddd4f6602e8450a7af03dc87a53d589ce1b629c4d389030d32d63468cb4a7a70bc436c53d188b618ba622c68f208530fe61f8c44a79f11ac32c53cd829e15429e5c68f20894f262bc8c46a78f0ec44ba53c5905a219c38d53c3888e4f061258628a77f1a4c93c53bd888e132a83ec06320f94eee8f89032a7730ed452053b787622cba9dac21506460b6a619c0cb01920b6c01781a28aef160c2c28577186521464288714a7670e8c38953b1893a11429d7c1d704054eb6862871aa7570ec4599538f864e1b028dec05d237946ee0f391ba8e5b074c396534788f24e3a8c0c0e723014c3e37d9346a14303c49874df3852e42826efcdf31bbd490607b9240a523163494843f986220fe28d8c3152361414618490508e6b03c439a4133822604ca9a4c04326914a0626c9280a2cf03ac8b3526d821649b293bc31f24ed4a160ee9284a1bf042c86f40978082025a8e2c1d523890aee18882ba90b703cc42d485989aa2162429c31310a520fe151883ea6f701749bd536f899e4dba4a8c1e312a14d860f1936085e703f4179534f80824d3a92dc32b24b5449e0f49126a50f03fc943519383ba464a424c06310911d8e08187629067039441952ef83c64bba9b5c63d26d51dae025876aa393078c8e44fd386463f4a9d4c05504ad4e9e32f846ca74b18b439451f5810a021c8fa53a389da4e8619380e0a2c313a48b0539f84520baa9cec36f07494e6e1f292f0a73308949195397863a0a1a3f0c7e10002003c8e6535181fa4d4289cc0fb22714e561068284a7270e449c15323a646099a9c8c0ef0e514e3e20a803f052e0e4403c873b0e621f7423080c104d142ae8558268a71b416c03a50d18dda0ea241fc04f21a10a86150883ea71710542315389a30606229c3c0ff01594e1627383270cfa1afa394d3230e514e0e103828f04c54b8e10592e2a6b301640a649bd8b4a16cc2d889bc9c7b38f476d529ba6b24a6c76450fd8e021bdc37e8d12988730fc87e8c42987f1a4c3478c3ea5df049c9775381818202fc131937f8eca05629bec207062a098a9bdc2af05de189c9bcc20f04a54dde0f1922ea6eb1bbc87693738c1e00d2821c6f320861c629b8c41b1fb14dbe20b84b3091d4d4e32091a4a02708548094f3b862a0e347fe496f9e760a549a9495781da01ca4a8c4e50b3a17724a1c611093e1a024a0c9411286255c113895e9287088c112896e928325044a8822912854db6048806b07420e6481d86ef085600d235ec1e5081d1aee35d80df0d794dae37186e9055240ec9b4c31d05050bce179936780ae029a48fc299008e4cfc19d49138042) (ReplayFast.packedGroup 6 0x10fcaac559da8020b7487785f509da015c3b5808b2b3a0c9c01280330b22113404f80e103ce05fa2eec62128021774912841d097e50ac16e9293019a03240638057011655dc96a85de8bbb1774a155573aae6288aad0c5ab17ed567e8dd817eab3b0b64ac291fc8bbb1884a0082dd00ae022cacd844308824a4c06380c9019a1772acdca3b2b3216ac5e655998b56323aacbcad12a3b0ed451b4c8f991e2b3a654d51d19513f267e48714ab2b0ea4ac9c1230ddd564606580c908192c6656482b91631563e68b82b9172556362ab855d042150061f08057280203f405584bf06a60c7418d80df01b6035c21f808b0c42189cac5c3df037e5566a159577043e00d4aac95898e224f6aac2c6870d4a0b4a54fcaa30b0a2a7aa00c3e121de015c04586212802489420e84bf2526031c06480cd01f60f7ca15957725aa177cabec5910be950061ef9400aaf30dac1b68034a80355f4abc86270c420f8487780570116561421f942b2a9e55dc36c84ed0d8a5004195821eab0f1bcc90583e51f9155de1b89576aa9f01b406b954eab0b55e41f090ef252640a6abf86d88bbb17742ef913d033240a496a50ef80ae43ba0fbc1f72b07079c0c35559aab21782ac0c16102fd55fe06580cd0d8955f6abc83e100ae0b5c06583270156130436c55798c420f8404591fd0d0e1a2c35186a525320b4c0129579013e0f7c070942b2af745dcaaa55798ed64a4c07d83df038a2b840c4857520862a6aa00c1bb28021b1406e821302be5532a00c0d7065a500401a557786e600d2abac4df0a2155ce1f58a2883770cac14141b7836e06ec0c4534380ca4d0aab8cb8507d62cdaab7c3a9074a0c940f2840ca86750cc56d4a3b94762b52a00c15f07452b865709401182d559e0fb81c6a9eb1c4429583730ddd40b628e902c987b559c61e94f4aadb059c1d1556b8dda0e92a79d4f3169d55a6a788ba7179a160c5fb54f1a9e2161c2c28b9caacf313c66085831a0955965b78714aac713dc24447e180ce1f82aacc52f0b41324eaac8c93208555865bd83eb164d557e0cb85a0aabb046c08e86eeaa731bcca9c53f983f64fe2aadc1db0819556664783b52086161c51855578356071aaaac1e70745554e1da8a42947728ec5fb555184161cb2aa7c06b01aa553620683a299a71bd46694ac395860fac563542ba54e50aaa74c5831f4550aea748adea54f4a9ca15554b8d1e217a649cad10b022b2a555c4c723c6125c1154aa19556161c2bd8aa095572aac2c08a9e986330c46138581192530b65cb8581177d308e61185870af630b2611cc8d0b02308aaa4cbc10b0e2e6a699cea71a6611f47515547a41650bc38a4677856e19daaa2c5070bc1550e37d8cd08cef122c33b42278452089c50e5541883611baa9fc5fb0ce54eae9d58adaaa7b0ffc978553b8a3614645e852618d1e498490553d18d1a4f42a9cc6fd0dfe2d62a9bc0cd0bc15206a9b85a5290154de64e85b118e154d64219232aa67146c28e8c94aa63142c28180e0a04b083c81253b7a76e2b5a932c229286e4992a97c70d0dde4dce3069372aa5b52bc01a552b887a151aa94c05d089e00cc1295527844a340aa92c14f07454af695e884caa4708dc1218034aa432b841d88b38aa3f1c4481c546b8a52493a595cb2b15a55026a049518a55f03dc364830d2139340e38a8fd11c5933e624591ec8dc31c141b086e090734abc41c4ca9a8d632a267accf519f2340aa8ec5ab0b46327aa8dc7eb10354f169e295198bf619d2175c22905d638b43d1881caa2f13942ec551589ce4b942575513806614c2a88c2292465387e0cd8e1e9f4346d423944b588623e8c7d084b51c15543e06685deaa1b0374288550b8a523f5aa84c7070e4d541e29494188817122c2055505866e482c92f86ceaa070cdc36655018a521bba8fbc48b23ed53fe40f883899f31a3467c54fd8d1e1bfc38c54fb89ca12aaa65d4cb24be40ca3b7c1670edd53e600f803308994936301924ca85750ac56154f78c1208e431453bd81464ef2a7acca90b1230aaa79cb690b062d0a66ec5ab0b4a3372a78cbc30b122e5aa77cb4b0b0e2d02a75d2a729d32cdc1d78a44a54f0ed41d88a22991f0ed451a4c2f89ca177a612c08b0122031406992a6984301a403581868aef30942bb8c2129d10b2e012821f05960382612cc25185e53aa612cc8f194e16046124c2f8af6161c61754ed80d601a40c254eb987615e466654e9992a15f46144b6f8de61be437a8b6e895b139425654e78c021a3433a54e58282151aa71c51f2831538606685d886ef0dd41bb8034a9bf182410f540fa81e1322a6ec31b05a9536e06f85d8a9b31bb437283ff074d535e20e84aaa9ab1a3c69c54d386ea1824377508980c64222a68c6f3299f1a4c42f50bb8e1e42eaa66c6090c064bf2a65c6930d9553265fb83b11659531e275846aa98b15fc82154c38422093aa60d233102652fe7e393e0a97b014c053547197e616bca3854bb97e6168c5f34c77a97231dc2da89f6a97316bc4d254b786920ad2a5ac27907f60e8aa59c6011a0d52c6a5885a70b4631eaa58ccdd0b5a31c236fc6df070152be38794ad8c1e1bbaa55c0fd0db152a602980fd014d529ea528cdd0b5227eaa52c5a30b5e27baa4dcce10b4633c2580c6e90dca526a4b6d4a512da16a458054a58b4616bc4b554a3a942)))) (q (q (ReplayFast.packedGroup 6 0xe8c1f29317116e15fc44686f70cc2197c38a88db11c2213c42a884d08b617e43e18825100a155431a83c3222e45aa7f8c5ab119130860778076921f243c7f896350aea3082487c8d52c6a23cc2c286e5121e4084464490f8aea407c487563591e601b403588a5076222bc38596338746561c47b563189b2081c84243c386c60f0ab17c66f0d7d58b631690429e8b0e3c7a250a781da07b485380749d0b01bc036806b1d423a143168e9aac5701b403596298dd61b8c1d45627a4663f44819562587be3fc2b11c70f262951a66a08628a3c751a48f15621a51a4c1a920c65503754146186924087f3074c1fc49e7872241424e8c9e713a14fc633e93f0a69303a49a4409781ce025a696c0651a5941ce0319072a3a3073c8e851c38642470a99ac0632669587e1c6937ca10b18b48429300a39b120c01f8074a1431e343a08073000a0992420d0a108fa3ffc42080130006473268fc0851a3d587604f8aaaac371c1c35c8726ac33016c226561780fe0382b0ac109216547e62c885428d531aa48fc4c39864249ca613cc310b6e30e461385891945584e02b805b038d584606580cd0d81583e3418fd30cb1583604580910991582e04680910b41582622a91ab0985581ea0283a6ac0b05a4ad08572ac0755dcac45601811a0244067913cabff168c59555fd82be0ea2afdc3b1116157e65f285a317e103e637286e7025100ee330803a815703e405555dbabb62f32afbd0d70b415716ae28baf0b622f02afac2b922d557ce2d285b1121157c6a648ad4abdf50141d155ed8dd61b8c1d355eb8c1208e4af4c26f043d579e139840cabcb058c20653578de64d5a3a6c041039e1d32329c6530ddd578e0f4840ca9e7556c0bf41f783ee53ca01dc3e10075577e290852503553f263048fc8abbb0dbca8f55018e225402669c13522592d0687e8cd28077196c1ef8b41007650acaee844309925104a72844309961b9437486ed0a42503c36883db0d064a64ab755dd968200ecaee803b1682577c51d95e18b5a2eeaaefd557147657761ed95d9828207f42c881c725de150aaabc5ad28512d0632d83df007650ac5a085752ad20f6caec8bcd03fa17d428795572bb72e9c2bc8bdcaaaf07f42db81670b86061caab8080abb3323c2c3959b9596489e1da8a3096832b8401d959b07b6576428484c7168207f42fa858f179a489c2509478968314242638c8f0b4a2d042509402abb35754aebcbcd0b622eeaaeacc8f0b6250a6a148accaba7093cae8c20d2a3d500ea018ad2ab9f566451d55cd86ce493aae5c6a52b661b62ae4c6a50d05571e15c82e6985b30b42bd8587173157162d285a71755570e0a092c0ab83116c66b54ef8882148c2a353db8d3e1a0a653c70d27b531ee63d8ca70b5a317a63dc5ab0b6231ea62ac62900b6315286bc09129dd315686b8c54ab7f16ac52f4def9bde3d6c6fd82e31e5137beadf82df05ca37baadfcde305c23c8aadeca8d0b562a4aaddc4df0bbd56e606280d106a556de18d82d6a5a7149c96955b5a88212aaad4c0df2b5156ce18d83210d0556c618d82d2ab5f0ae41e0550d81925432867c0db219d56b6ac895ab863e0d4aaabc01d027a555aad4c0cd06a5459e0229166aaf7083c16c55378a221b62a85c1e1035553be20e8034a1af10743144fc9803e00cc62a471d82aa002c40845dd8ce20af20e2c429095100ee1ef83db0076177438e81c51dbf16442a448098dd218a238ec03b0bba1c7431486e929c91c7601d85dd0282151c37680552856553c5708a3b0076177432d808b0a8e152428b86e50a3e14847e18575041a0ea41d2814f07ca324c9ab871d10ca20242a885a31989324e3798fc896771484a72403b87b600ea0fbd4ef0b122cea0dbd58b2b12542a01dc3df036e0f843b5803b0aea07f42fa8189027a07da01dc5dd0cb650ac01d86290dd6182430295a7244d00ee2ee865b036e070ca15954f07c2022c02a824f21ae07dc0198609041a00ec2fa858f037e02ac261822b09ca1a0cabd85e0837f0324a9b403b80aa093c106803303ee435c570876b037e07141d595a10b6e489c341900f0d161b4c6498bcd17762e9c6048bdd0862116c72d8f051dbe3dd47a5803b1af1489e5708b41179a303c5d38adf170a30249138bdcaa870b7c5445357a1fa550a913c3630c024d5a0fbc509244d06de1ef942b0bba196c0fb86290dd21bac30495a7036e175aad3c1672a3e484cacec329050506de3b581b683ef50acaa7959d07c2022c02a824f2aee00bc304820d03ee569c96985d6ab4f50ac37290390a6107de02a824f041a50ac3b595a704221c440dbc593036e07dc617cc2f0b41569ea1586e50a4e40ac1d255a5865a1b12ad1c80526415686274846cab1f563c560559d87c2177401980210c0e18a41ef824eab170d9c9694f77893a130a6b4cd691eee11e47be55338a5e0664a3ad4fb0b4150cea99947519392d069059043109a50cc7e393b9076a51bc51f45dd87b6177259dcb3b168216145a145dd8cb61772aacc70f2aee1bbaa00d5790ddd43bead08bcc8bbb500416e80570116188431385dd01fa02ac1a984bf087e035c06d80df06360c74ac545dd87be500416e90ef0bba556491284bf252603ecabe5559a8020b7487785dd0db2189c3108057011606fc0e2913909da56748ba957f0d8a02ac06b80db0656) (q (ReplayFast.packedGroup 6 0x5c3c68d817702e6367c6c5847b08ee072c6ce8d97020a452481f84df233649646c6828b0556364c6c882df1b1e0c24079908313fe11643d2570f83ca01c423f847908fa367c6cb8d9d02ea157c26f85ed2376177c2ec801d0062048409187230dde188422784bb0b415c368768034ae170ab4b84c28f1b193e8e316841509b2119a31fc3c907c2405231cc63f0c7136162a1901f245d35f607086a909be1b62635cc6b1afa11f47d14c6b88ea11e46c24a9d8b5231aa2b0cb2f07d62dfa2acc5610ab21bba543ca85150e0fac54e57078aca15ac81d5213aae2305a740c0ed03d9369e6d382e305be36aa6d3cda705c23a02732d577242512de2598e65096e3672259c4b90966366a8a7c0f1229e595a920c4eb248219540198472ae0b07342a68158ae0713442f4847b0a015c06010846cadff044483956fd80a60532b7dc4b32cae19c43fc87ef09215be602d814cacaf12ccb2b56f780a20202b00c41d08a157ce83b93350026117aa47c5ab0b5e252297dce3301c13c9650f9473147938e61e595909bdb112c228841d098d31662d985b518b124a628f948e90eb165449485a710e9241e483889c9b9f373c43d49159abe1ba4b05490790e223a446988c7117222f615c80910116023c04680951bda36f4246818d117921f694d8e3890ef21dc2d985b50b5e241c71d891490ef21dc2d885ab10ea38ec43e49298b5e16a46e78e3b12513aee6e988e89217110cb0649099d76242c2d189089d77169c2d68928922357cc48885a7120d38de37486869c67034cb004e298122023c97d4dcd9e4a38a26e5cdcb1d7606cc71b4dc383663732691cdc31c65348669196f71a420b7c69256f785c20b8c6a456f581a2033c2034935926a168c49551a1818a4682b79c08f011a0ffca3e4d5f8122023c3434d4f9a9e19c46af56f18a3e162c2b941ef836207ba6a3c53f08a1348e6918d4705ca35826a0c4431a82480aa56c70729595bbe37b89faaddb00c4296967facfe16829dfc9a713564efc4d1549f978616bc4cc4b8791aa16bc43749fba93e4b3a4cfc9db0b5627ea4c8c5af0b56274a4c7c9910b5216944c74991932216cc5c345e58bca217a3d8c7b1133d5bae21e849d09915ba6047809122e94f0622493c0adcf182411d9202a19b19647fd868090674334419551daa3a2f72b72c59d1fe55b8e103829104cd12f625e80ff09b6144a421c8430c315b8639d80728faf1cc43eb56df89824792b6ec28905695b6e28782010be9413607b904cadb31c3c1d656d786c60f1615c83c4adab182c34156d38c161ab434156d183d21762976c65925da0e5437756cf844a38b2b66c55b1ff54bb619492ecad9710a42cc84aead93557401a56c787fe510ab62c5210a865b0e9bb85a0a2bf007c8af56c188861502b01d603006930e62768c38ad7f13b427291d2a90755dca414d4381de03cc07b8d42ad7b5a1414d90e2a81b14841b781a128195aee28f96b98e22059c2b947db882e12443ed843a8157012c05556b7a5a2161ca4f56b5a55a162cb59c05b0a815ac61f5836507815abe0b38184ad3713b4b4d56ad86a20a0c9edc60b27b55aae28484c2ad531a7c8e956a7871a5a926ddc1b5035e36eab52c31504d155ae372956aad470a8c106839b06520a029d2c4d927495a8627686bead3f0c9c16d4e4589ba11c26e0cdc1036606bc6ea4dc19b8206d47614e339c663662715ce2b1b1d2a8655088a29c73367c71a81b11c8938ce72081b11c6538ae71581b11c714d966cb8d8f1b321364103841508ee42129a7c671120145fe07381b5269e45fc0fa534980860b949b29348ad0b00f4b42569d807a01d2b4dc32d0d81428614a90a088b3019c22c8810ad3300b42275697822a0552b4ac6b1059a1a0ab49d28d05a55a4627292f6ad1f190c141568d8f5a0ceab45c2e1060e0ceab44c421089d5a1e9469014a1c7438c19d4e6d839e39b2b42c29b00e55a0e3bd81f2ad03048c0b554d789b6535ab3cc01d2cf159fe0f181a2acfb134c26c8e0ea09b0c3482690508f2b082416f8794acf7364c6c687931b2159e6018844eacef00cc018837921d959d64bf85a712f143060e690c102a559ce043830705be413ab38c307068559be10382649e8b0e447a2566d842a0c8c140566b820659a618e835aaccf138c2118472accb47ac2309663801e0054834518988f64622b30c41d29f5597e34a8718acbb0cac143565b964a0ec4566565982ce061ab2bc4cf09fd595602e8256aba30d9cae895a688571ba42d0842b29f5594e27284a8aca310d42c3964fa93e187a399c7330c5d59363459044ac974f543518680ac932094433564780ba435a9c8c309272141fe0eb808d021241fa890c0f7224143ce03090f2ac8b40ec142488b811e022c181888aac8719242ed5641849e0f5c80a563f8546083414051af872246bab1ec4d10a9a4c1288ec10500d207a488e563b811e0c8c070563989aa106422f421d85ae0b4c10e8680ac6f047c9b04747a69e1d1c424538f820a17b4aba53198cfa4e3a88bc6050d0523ae4799319114a233446a806d00d615fc37b83b1115e4c5c1d1962b116e0f94461911711d61c5427d884f10aa1f0c39c916b056e58e4b1b88e6ac7301bc03686cb0d161a349f688e0ac6f1c9434156358d421a0a88bc8d52632229446683b1076a01b403588af1186) (ReplayFast.packedGroup 6 0xa4c831878b2bb706b49b08d88a5ff3f649b892ff185a576a929d0ed24a54da6036968500e6363401b820d007e00d48768d96a30b019c267808901ea461423a847b1b2e367c028919b1b265d5c8c488110eea1e940f984fb06860d04149829905ba363c6c686272e3146260e681771b0d461607a841900ce133c04480692312364cbab970f0fe21fec84b81c9039e07340e58d951b0e36248c297032ea9461604684cf0d8e1b246d09177249619bc24a8595230a4f928c4c0f50832133c03481032336498c9b481cf039a072c6ca8d871b1205dc0468d9f22ee46246d087fb212658e4230854b0c5a48fc1cd8d8ea6d3466c6cb8103056603d420c8067099e02249b4846121261fec84b9657060a41729b4c4ef0916466c262926302060acc3158fe9010229246c6801f051e4da46c7570f899e106484984612c72152c85480692e1e073c0e681cb1b2a361c6c4808d247e0e2c1cd8d8f0c5a0a4c88a8da11b221c948bb83d32b215c3ebab84cf0832424c230862b2c72152c07a8067011220443a987750f4a1fbcb878d8d1fd207cc06580c9019a178c98285d91b1e1654149848f09f20d0ab87d75700ce022426780f510221e94854970f053228c2b87d75705160aacb878d8f1b42587c99d83431b2a18ac3639156aeaf0c141838309061a36446c78da1042a0aacb47575582ee367a99ecd93267a363cb979752a67b5c546c980f7053600f403b87430f5a1cec398933d0c565d3cba9c4ed1b415d460ba8d9eae9f364c14d80f7061a5c5c3649299067e0b7c6c8533da1ee366c27386bd1b41490e92180cd006619242365305841a0a8c141485b85324cf46c7974f10b60c1405980bd01820c1c185830d02b236446ca8da11ffe08543a096851a364c146ce847b2c7211946cd862b0cfa139c14495a507fe4ed2ba7c7e30fce3ffc3a2970502ae05646c58003016201ccba48d1a90b74cf46c7885b1a3603bc23f96850e761d7c0ab8159002602fc22f485b90b6134423d80f708be003c83e97491b15216e0368d9d260a02fc26c84d502b236846cd876706560244b9487d10f5a1efc8ec8d951b160fdc42d83bb0de6217a982d3052703365c155903ea67b0c241c8933d040e4e0c6d093810f1a1e443ee8fff0fce1cec974970502ae05646c48d8b0026000c05881d5011a117c0398d952e2a346c196974da23a3672ba5d7491b1e04040be96f71b3e365c184829307225d2c6c691491b3a58f43f187e51ffe41640ab801104c55d2e1c8820727064e043c887e726095d2619884b31b420404034832b0c860aac94c8283050e4a240be8d9100560dc46c683031b3e05cc16f8d870532153450c917723fd12ceb8881731b0e5d246c9933d1b1e0aacb8881731b0e5d246c9933d1b1e05f46cf84d902025bdc6cb8477260a1f8c8498fff0ff612cc1c5838f1b2a0ca498844b380d2055c0ac9255039207540468d95065244740708d9d09ca12cc890533d861a1364b99862d072209a43c687911ffe1f9c99e8156ae935c4426c919b1b2e05f46cf8477260a1f8c3f290931ffe41643fd97491b1e0c5c316839104d600440ab5749a336365c15981012e920e2ca32574982024ba40ac8d89039202c4046910509ca137cb358d9b1b3a1b1cb2b5747a20a363cb859364ae235c942a69710ae8b04040349270ae8703c403b574186163652b9fc38b02ad5cf61069312ae2b11f423d8d1b2e2305f46cf570fae1e5c5468d570d8cfa5c3235ec47d106a43dcb8886bd1b354c469888080a8cb0a9ca3280808f3b0c4c15e879d0d355cee27296caae73058c1d357379ff63662b86d01307b24ed29a0c0872681166e02e81c9039e07340e58d951b0e362426f85ed0abe01ac046811f0bbe176491f87230b360e5c108970cae6b09a47fe87dd00025b82b99c28d052a363468d9713a00a45246ce500585261b2407b84d9200a5c4cb98c62d09b2424c8548461002a4c02802d72f1a360c5c316847b1b3e05dc6c3839120a24014134572f81ee0c5c14a972d88fa4e92a6bc4bb29ad20be14682df105d5cae0f484df00d2041492c832d0e4a45dc04886d123195ca626a84d11b363674048911cae4f12ec6cb572582e6361ab91c59d200d5c861f09692ae3f0e2c207571d83a616746c447fd901a1ff24f3c9e71b0d44068808d86ac6f07240e681cb2c6d46ce8d98d888fdb12c40e487ed1b2a074c0ea96379b12361c8d9c59d2c6e461608f883187b606aa3f6c4e5016202f40e4872522ae569420686c70cde19f41de84ff1b2246cc3fc46bd89a21af441887ed21261fdc23091210826005420a84b1230a365a35ec30d0d9203dc268869b0d3a19bc38b971d08c2424c3fd85010bc625446c481d303a236546c3832907361af2b8ec1c9082608ac2ce8d8903a607446ca8d8706520e6c207571b8e2e177a8c2c4e501220c3436484d12d2253ec2ce866f1b1246f40e981cb03a236346ca8d8b1b0e5c6c6c7862d051a1a6c8c28264ae3701ac0e486c901ee0ca41cd80e10202346c14f9715213e59b46c85711801e0c3436480f709a2019c3ad90f50ffe5c42b89c7fb2e255c66151912aae2f364cb8ac30d01ee0a2c23e93a51b1e1b2426882a51b1a00f403b87450ffe5c4e89097118b5a1402b87c30d0d920a2c07b82ab0562363c6c6862d260642a43d4834288b302140c581e500d6))) (q (ReplayFast.packedGroup 6 0x96c0be96f7010205cc6cf8d970036008401b8d8701c249dc1c8828f065a364c18182631b420b7c3c4936514261e04235822f242210d450b528b865a4d4c275802d01c1495e6c783912e49064e1df819482ab368436484d301ee18ac18280df0a96064c6c3806303aa4c6c6c783230c9e3644945880d0d3619c46cd815524ad4c6e0ea806307264c6c84b90a521520044135531b8016003498d53d78652311e8028d8e832711a48b24155856e160c2a5856d1b0e18ac2ce8d89241a364c0e892550b2a021c1828c471b3a4d7c0aa8d8b0ec21db40c981ad23254836182831d063e363c6ca820b072630f2623c0f71a3d30f6135876525d1309e36493d68b07368426c84d71b32366c2ad8d9f2daa156c803920d0b6e172c61e8699184e311c67e8583197120be6c381d11b1218ac2a5820b2f06365418f8d93065a368438680df01ae03442b984692f025c8c6cd8671105e36341088035024a3ee2bc1c30503aa0e4c9bf826aaf030adc35896d4acdf18ac6cf830500a2017468d8d8d01e2121cb4e873b0fba5e046c883231b1e0a44b3757819b1a18ac15b96711b1e0c7413a8d9306060b7c14d8a12aeff1b1c36485151b395df60e681cf2ef7361c1cd8d94ab270e6c0b581212b2559c6104830f052209927fccff900ed440e0818d1b007a041c6c5810b1b3a038c06581cd2ce2363c88184cf09a25ab46cd8d9905060a24b33828b0716152c9868072a207038c0818d1b020e362cb388d8f039a00f404380cd0196440c6cc977b05060a24145838b00e6217439d83110ebe36540ac8395073a152c7d05103820e362c0818d1b039a021c030810b1b3a038c06680c908fa2104b4e854b0e761d1439f88110ffe21841898d951b42455c39286c72206177abbdc033019a11b2b56c4cf09a2366c6cc97072ccd59c60e6830f1be543e618382df21f2431a97cc329005e049497c86ef2b121c3414452f9821e00bc046854b065201b4326828305120a2c1c5977b1b22055c3b387ad22ee455c97c80e30d8e5ab4b388d92aef707841ca8329042a0f4c16d867b25a656240d553e98ebe4fa41c5839b02b2361a9f4c6431f8130ce9748d868ea30f4c977806f03d213a492c80e30ea2364c0818d1b1866406e6f98d8e98673f4c1a5966d25321c3c1ca864f0ddd1d461e992ef09d207a492c87511b363fec2ce93e90ad606ac33f901a8ea35dec1e992ef09d207a492c80e3064a018c04484cf0eb61fd43a88d9f22c2156c6cb926308d6105c24880330cde0b6a3a8c06307a6023c3a881ad24f630cc91c801d0062182caac577b80c61154ad0923d1b3600c46cf927b035a1d42bbccd9b1b3a03dc07a8d931b16466c159817d1b2e13149318d9f1493120452453938a960c5cbbc914927263632bbcc78d1ffe0e440ac5709851604148be9708aeef013cb84471d8ff61fdc83d871caeeb0a2c7f480811b1a0084bb9828f1b1d5dce324924708d95dc631586d30d855dbe034810301c10fd638b838b077a0ffc1fa8d94aedb11f423f8d9d2ed717b46cf57699022003413150a7810a02e40008d8907e2429cbb3c3bd2ecb06b40d1576381c6031c03d969d00ea0a5c6c680371b1e083486b576180e2041c0bf80b502ce042c6ce80e3019a5d648bc8d9921ee11f43f3874500f65a7403a828b052e363401b8d8f2eb7189cb9e57598216367407180cd0192365c93191cd09061cec3a287d50ffe4dbc27e85950bc61762b86c1cf06162042985cd93053e07ac038810d0312038c4ab9685006e00146c6859b0c4e4c2c6c7820d054a4c4a88cd11900f51e2e1cd8d9506560e641d080b502be058c035838b0122139c07080e30f16367c0ba8d8b2eb25c346c85759839e021c18880c320c21f3c0d6914b07e236241de81a2ae6f19f4983565787b25a7a430c0870622425a3c5c0e309ce0244038832b0aea06240838d9306160a7c9b487430f5a0d0c3638643270a1afc944866f2cf502d60b1806b071613341cb8d1b016a367cbad878b1b32135426c96571b3636846c78091065603823c5c167099a11c40358167072e02d40c497591b3a346c3208da109ae366c048886123b209fc6c740b5872e346c05a80c1099a059c1c5878b1b3a134426784d31b32366c6d091792cce365c3158655239a363c39d82970fba09a23c5c3971a3602d406084cd02ce058c03590ab1b32135426c8d9b1b4217b43c580910bbe17646c7870b0b320e6419586ef01c24b7433c864d0a1a5a82855c38b22f239142358d970c561c3c8da803f0732363c14b90aa872f05dc1cb486182ce5cdc3c5c071017e030426684ef02ce058c1c5878b1b2a5d846c581890bda177c38b83f70f9a1cfc8548860aec301ac0ba925d2cae367a889c309061e364c8898d90aebf138439285ed0bbd1e2e0b3816300d6133426a84d91b363684048872522ee177c2f6975a872f059c0b9975f1b3a1e2c6ca8397073e5d846cc84d92e520cb46d05761a36a3f62bafc1672eb15d6e0b3975b03120414bac8d9caebb3fec6cd575ba4ba5d6626884cf09a636646cd8da10c82599a3c5c78b2e1f04140c45657816a0304266847f09aa13646cd8da10122038419383211b22364c105829520c7098c7fc807a8f17362c0b3815f02c601ac1c580bf099a367c97f8d9909aa13646cd8da10122038419583270642363c6c88d930416) (q (ReplayFast.packedGroup 6 0x363c1c990cb0eca1a546c780ef1a3645248b840efae4a5c4434a8d8f07260c540e480ef03ae362c0768df281df1a546c7876720b20a5c34a8d8f0726072406d932b26fa44540778d8d1b22364c86fc2ef21bd5d2682d807aadc34a3416d53818e7601ea34ac6952702364c15396e0ae8b03cc077966b9b16076c68d5381acd61a540f48d95054a346c9c087cb039236341f8838f2e214e0639d93812cd6346a841c30705be420ab35c2ab0d294e0634a82a9054a364c6c6924381de5a120ebc1d903ae490a945c1e503c2490e9458d8687e303bc18596bd07e20b7416f8d91077a3f4a83cc4711b311a560f3966b20f24e046d08d870d2a036c921968f8c920a0a9c0d68f0192007c040966aa62300f46c6491381ba03244898080a0f3032406d93108d2b36641c581db1b164e046ce91491b1a41e434a8d94a70303d49c0972583d23652b88c1e71b0d5a3e06d968eadc3079cb35c1dd1b0e48469088d8aa95b1cec3af91c4a703072418c84d903c6362492a92cb810a41ca945c7f31b11495e1778356a48b5624235521183d644a60a7817ea0d345e46cb4735a0d2204400296e082a308546c88087041a36341388d8722520ca40f482050c5601c49088da109b21cd49228d9b02a2367492e810b1b16364c14d885ca48b033413e8215042e0ca40f4860f248a52b420752458d065b2a39acd8d1b0e08140158025003e038426f84e51b3a366c0a8872b8102346a0a8c41900ce00f487b87350fbe054439552118c8608546c8820d1b1a152c019802b004a44c46cc854d1b3e13b48bb872503d2440c942975f021944a610a8d91041a36340158025062636848949176a26313ac2395129862636841838d930c86440a42dd12910b63672894d19b1b2e0e841cc936b0dde076c6c5839b1b2a5df41c580f52252192489884751b3144a6153831d22520a0a898c62b0c92190c6cc8da100ce134420a831908c21f8c84987cf212e0fc404283bd25de362219ec28b09de0aac15482a50c86346c6c98d8d007a44c46cc847d09a25d0c39d8743215e1f2c398875f0faa1eb42768d1b23ba364c19586c30d7e1c5c33792491b223f049c2838b1b361064b1c84950b2a0cf46c3839b1b2a0c2c1f9833b077a0b747e9433d8a96364c036833d0fe6367c6c481e32c7617642f7810ca26300f432184ef09d6176c8988d970cde120cba1873b215e1f549248d91270a366c25b84cf082e1242898c32b09d61afa88ec2ab2ee5099e1fb8d9509a2099c6c783290c5644741559244a23b18ac1338d8f03b6362c07a81cd00ce040c6c996731b223eee155929884cf076c6c5806904ce18b46d091851b3644740818d9306123eec9c1511d812245da133c20704ce3eee7dd878ca18f0acc87450798652468488e4c3d87ee3654145828f053246846c78d930652040ca328081003e0a0c315974d0bcf466c6cb841507160ca4b94810303b6362c8d081cd00d2461423a8d9b08c21f8c7ff815324aa59ac1a981e309ca0d1a1fbc3f71b3a019c0ed8d8b039a134407a8c3d1b1e0e3c7dd907920f61de42f3507983b6362c0e6806702a6002c92a80c3011a078c18583191b26368408191309f77076c6c580f5039a1dec2f3c5e703e530f61c78207051e0c541318a258f1a42a47ff90971447002c0a943f7871e076c6c581cd0d2a363c103828f062a098c8d8878d1b123ffc3e7815907ee152c38b81e30bda56ea34ac6952701287e0f985af03d91a56082838f03b6362c1f28221039a053c2178695241257b4155885b1b260c2c3148d930532287c447822100ce3c9451e8229060641e494c84d90c86368242dc2ab063a43a234ad4651b260a641558a2289670e3c6c3433d8a9a216a0edc1010d2a366425981db1b42365419e8d930566228619090d88d2b040434a8d8f05565dcc01080808d2b04047f48d8d04b630f46ca8315144a0a2c1598d93071a587c3c690a91ffe1ef43d486951b4222849a98d9108460b7c0be833b02e6367cbbc8fbb1b0d1a560808fe91b1a28941458c3d1b2a587c85487a90f1a1ef47ff82b31b260e3412d90511b3a05cc6c386951b3e3eee6ca814f03aa0e8c1dd81590be23eea512cc3d1b2a096c080817d2dee02046cf8d9702e60084bbb8d8707464d4c1c981d51b4228942408d9d27263f6219ed7491b1e0cf4b88921083b712cc6d090c71b1e13b40ed5211ae965c928b8d3831b19431e08090c705560202863c2ab003e0ca414186490c8636642598da09fef45c40ac4c3d89d2076a619c4551b351a560ea830b02fa346c0778df3053e363c84387d10f5a0fdc1f8833b06861c5c1de82dd0d8e3f4c6c880870e5e133434a8da10656195436148a189d60404034808f064e49c219ec1011fd23634145961f21521ea41598d93062a12cc6d0833d1b22023c19388a101ba5d12450c327011e04040348ff6867b04047f48d8d05be0cf419d86c701ee3fb46ce41db82023fa46c6820704b601a40ed92cb1b220c3c908828b0566364c181925705be098c3c4878d20ea3ffc86383bd187a36642598da1065a0384b88808d2dea22846c48167186530f60348101259636447f48d8d24220acc6c9830f040e0a2c12d81db24ae098c3c49075249219bc9458da10ce2366c7fd854b08aa18ac0b98d87187a5c8c6c4521180d204049658d91061e076c7f48d8d040e) (ReplayFast.packedGroup 6 0xddc9b280b90a5e049c295915326df0f6480983d4a6cb363c18a830f1b2a36441e48d8f01720c546ca830f1b220c5c6d0872523f54bfe1e48d94a5eb4e146c852cbae0e00cc23752af8ce23642580c371160252ba945c4d309b2135c6ce8d991b36024442352419b16038c6c981cd07160cac05c829f210e1f441fa924102a63ffc3a096851b1a190c9445241839a043c00192552eca434a8dfc5af03e545c60ea806301e245c48c4873b0e7e1cc43af815902a6152c005801322ba36849208d9909a220d4430862b253236428c4c0f1239a365c876807508fa121c6cc8d9f26d619242ac846ea2e3075403180f10002001c001803d02a636343b4907b252a1f9c31588351b3219546d0915d89a60c6484b510b80ca03c414b838d222a42a443081cf03aa362c6c3817521bf45746cf50c78636437a610c295184142ce07884ef1b3612dc26784fc8ec713ac05c83212ede006c3b14a239b1e366410393010f1a3ffc85484d9062e01940ed8d8b1226367407890b31b3e05dc8c48d87212e0e4451150b381e2363c6cc820726021e443ff81db1b164d94b8186c92336364a851c321216542764308d908e5b1e443ee87e70e76118400380788bbb4bbc97643578626177215ec0f1017218ac8418d1b08fa1cb46c7831d05524a5494c92d705060d5c6c68d9109da139410282dd007a36846cd83130ce20af43cb873f053a01da396d0831a3618ac26880f100ce02e43168da109da0c8435f91570cde365484e910f01c23644046820b0e5a362284ec31500d6361c0ea8df2a10702e40ed82b31b1646848c28d9b09ca4414bb78d8f0642420a3d2c1db1b1646146cd84e5012202e43d28d93020644143698d8f210718b46d047a58c561e947ddcfbb20a70a646c64fbb9fd2032c94482931b1d1e96bab86c703b6362c8c4862b09a203c40338fbb1b1a3fa406581772512361c6c7834307221ea43d290a92ed13eeebab86c70c56076c6c591851b361344078806700d2414c8418d91213a36843168fbb1b1d427606584e50cfa55fcb65871f2c41414e272809109a203c403380b901c2414c6c7862d1b420c9cb398d90a0a702e4b1d832b1b22368404382df255d244e0778d9903b6362c26f81051226367c8c485ed0a2a452436b8d8d1b260a640ed8d8b0dae364c07986d11b420c3426c91491b1a1b1c082806700d202e48298d8f2c763644841c08705be4272829c6d71b261b446d0830d2292363408290529227041426f80ef1b3201a405c91491b1a244c6c982b3233646846cb80e1220a105423b83211b1e3684b849630922745246c6810509be03bc6cc81db1b1603ccbab8913207e0a2c1558d8f20a63684b9586d11b2a14540e7961f0bc65a0c3c6505383b6362c10380f300d202e4980878d21521dec3d4908306863644bbf92590bc636540e781f2922745246c6810509be03bc6cc80690172365c23b89131b360244070829920a636849b282ab1461414e1988d8d064e364418195429a5b4cd422f491381de36646cb84772eae076c6c580f3066245246c6810509be01a405c8299122658ec1558d9106060b7c50949139b321354044806703b6362c6c793651b425cac6ca81cf20a6587a077c1db01de106c21188fb1226060c6cf856d25fd23ee01087631b265d5c0ed8d8b01e6108c6cd80890836365c21280310172367426284b7099e34b46cf85e9090213f447d87f90fee1fbc408970d26de07340e58d950b2a361c6c4916f0ada05aca13950a9a5b5d5c0ed8d8b01e648f48c486410c9236846c786c900ca204414990a2922713249c740efab4203bc3a8c6491b1d0f4605c8305061a34b2077c4e908d615b46c385650a96568431581db1b1601a405c80ef1b3a244c078863b0c823ee46d083171a3e4c6c3a88d891b2a0a2cbbb808d07a2049404095590356032c97a4d2daede364a3a8d5a10c5613a4235854b0ada361c0e686951b2a03c49a08d1f1b221d446c4491381de367426984f08d2b0e4c9bf96a481df13a4235856d01de13c69a98da084c3416497140ef83b6362c6c381cd272502e60e486951b1e03bc6ce80f10172098468d81db1b16079c0f481e31b0e36546c49255062a0e4c042907309e24302130c0b901de36748638d9903bf121c2418d9f22c2365a05cc0ef1b3a02e42678d9b218e36640ef825dad9a367a0efc6951b1e03bc6ce81e91b2a079c6c3839303ba362c0f1925501e217a486040b9ae4a03bc6ce80f104ba098468d97110d2a363c0778d9d01e202e40e48315218e36641c9931b1ffa152c1458912817303bc6ce80f1218e366434a8d8f01ba022404280b91b36362421181df03c2361c6ca931b0a9611aa130c0ef1b3a03c434a8d8f04c20214000800b1b12077c0f08d871b2a4e348df42618d2a363c13083152e4909860778d9d01e2097434a8d8f0392442a078c0f101ea59aa12ec62b04ba346c0ed8d8b218e366434a8d8f01ba11c422a854b1b3602240b28d871a5a5c9212ec62b218e366434a8d8f0392037412e846d08aa106c6cd8d97011200fc14b90f284bb1a546c7831504c209746ca97492515432e14b8728a18f5c440778d9d09a21a546c781c903ba362c07a81e903c636546c49255062a0e4c96541d7855a3632077c0ef1a361a546c790c71b260c240eb50c781b6431a0ebd71103c636240f48d950d2a))))) (q (q (q (ReplayFast.packedGroup 6 0x43ac898866f25ba366c7fe872120121bbc33d840f1b220e2c0b4820b222a1e2485490750fde425c15f818f20b91c8605c81930e4236527fec0b90242048c0c98d9522624b746cd862b0c963ff46cc52dd8cf21c843775131a1d60fe40c98d950246048431c95a49ffb1dc4014802301720fe407080e3032636541538d8f023e362405984d508b2072c6c581db24ba5c543948d1a88b301940428ffd0eb259941c5905908b143ae0c987251b294176337860b092a44c420c8d988ee30fe4091812100621dc47dc8d988ee300a405c83f9054e363c3b88da12e66364cbb786988ee3048409183f9054e363c31c81931b2a1c9436186d30526364a390c721073e103a1fcc2a71b1e0fe42748d990ee25d4a34cc2971a350fe61fc859789d236621fcc4df1b3a0a9c6c7869907f23644ba9820b260218b43c887e70b2e10643d5c4e51b351a6607886988ee35ccc6c982972e16346a1fcc4cd054e363c08f8d8901660fe40e58d8b09da13a426f81db1b4236646ce8d1b0c5a5c5486543f9899a03340c98d95054e363c032811f1b1202140598759212e4164406909309da36841fc84e309b636646ce862d0b2e0054980828b2e66364c3b8866f20ba1a6a3b8c02f07920b6a2cbc4cd08c220d423d97551a350fe608f8d89010a02cc26682a71b1e01942768da1212e424c3ac9059032636546cd84e91b3218b420c846102be11620c9c3f909da0fe409181210c7200a401180b901c21eac3b883f90f32047c6c481d3054e363c0918121021e00c401790090b2e366c96e9307045636442ca81928b2f00c41fc87cf1b321e6408f8d89010a02cc0e982a71b1e019409081230052008c05c80e120121d6c3fa87ab0ee2043c017841921d64c1c6c883bf0b2e0652875c065017219bc24a859526ca1bbc33d90eaa6cb1c7c2b785e0a5bb0194337867d21d755446c8500981721f3c6cc84d11b3a402426a8d9aa0134024286850f29f64b7435086ef0ade177a3e7c56d22611eae1fc8799023e36240e982a71b1e01940428123024202cc06187ab09a2133c6cc8d9b0ada192cb3347ab8062048409183f9023e36240e9808501660a9c6c780650f32030c01480230172133407087ab0f1a00bc6ce9123020a364c68d829506861b1c3e78d9909aa366c804862b13fe5cdc6c850098d7e1b0c33c8b1f8e3e1bba3e7c64b23491e6601180290172038c07880e109c236721fcc023005202e41fc875781c603c4070869989be36721fccda1023e36240e982a71b1e019404280b307f21a643ac909720b2424c3cc854b0ada36643168467002a1d5a3ccc2a71b1e019408f8d89010a02cc0e986990eb24164018846f1b3218b41c68f3b27065ccc14b8d8d1b260ab468d46998242047c26c84d71b32366c804966687f336841538d8f00ca047c018862b0d321c34383870f07f21e6426984d91b3a3f646cc47999b12074c04280b301861decb5f81d3004600a405c80e10bbe178c10081f31b150fe608f8d89054e363c09080b3005e4c1c6c8838d07f11a666d0811f1b12074c1538d8f00ca021409181210166043c018802f0dde182c9838d9104160efc34c82bf0ce2366c3cc80c30ee206542ca822a8f33048408f803109a613646ce8d9920123f6234cc0850166043c3cc90750ee21d4c0ca84d909ae16546cc90071b350fe60e983e500ca021415b83bf25c60f5458f878d21521f3c84b869907f10a9e0af82a68caf0aac68d864f85525c5a153c123024200bc14482a71b320f4632786570ddd0a9e0918121005e0a243268da105020a9c1558d1b09be36741e89716854f00bc140937d0052008c05c80e101c6048c090802f051219346d084d900ce0a04145811f1b12021405982a7209600f4329c2a51b190a9e0148023017203840e58d8b24ba49ccb8b40b3860a0a9c6d0802f26ca02cc321828881670a9c6d093650c860dcc1c582a71b42194c9b280b3060a00bc141828b0552364c183830b1b22365433d839b073a1bbc6c381271b1243ac9bec2ab1a3543ae875803d25ff4a246c642a78ca64d94182802f0d160c346c982a723a6496e1548282854f0c346c99365060a00bc15383d185520a02153c6530626364433f830d1b260c646ca83d11b324d9406080bd01660c14087802f07160dcc1cd839d0dde361c29781271b120a9c315827724b6346c48985e71b39496e8e781531b2e3ffc7ed937b0e8236746c6847d2d390a9e141929505160a9c6c68d1b007a43aa1e8c65326ca4bfc6cd92451b420c641e88d94a48b00c4017925b0caa19e41b9937c87a300a4182802301724bfc6cd84e301c2194c9b28031003a00bc189830d07a236446c9867f24ee491414482810cae0d2c16993dd2b2605fa922d2ff1b36138c32983131b2219fc018837324894bfe329936509164bfc1b9937f1b2a0e6c9c68da1061a364c9b58680a71b361c0188655226214ac97c8128a6ff0dcc329936500620c641888da11b22195433d937dab1244c2892c0230052041489252ff8916194c9b28305005e0a2492d91d28ca74d943298da1062636449da831925fd194e2769365060a008c014802f0172038432982db1b220c1c6c9864322a71afc1a882828ca700a41828023017203849b28031003a00bc1bb91530c9a0a2435f82830d8a0d441ff97411b2519363268652a2a700c40148023003a) (ReplayFast.packedGroup 6 0x4820c9c4e70cfa0b6c0d084ae824347acb31846681870efc6ca8029081e364c090802301720fe407081931b42030c6c7811f02ae36646c38725032a1344b94925d1a36362cb8f8836832b064c6d083bf1b2a1c94014840f1b26048401180b92e8a0fe4070811f1b0e0744042818b00c602cc0878031003a1d4c3b68657071610441de8377032a04a42ca852b037d195e2078d932e8a211a1dfc40f1b26030c6c7811f1b0e0e4c1df440f832636840618d8f023e361c0e880b3005202e4190879907f25dbc6f98d1a87f3064cba943bf82425d140618d8f108e055c6cc811f1b0e008c01480b9099a13440708d9d020a497468d934b1b150486ba281931b42030c6c7811f031603e46c381d102ae366408780310172037c19683271b2a36441c983bf0242211c0ca84d509a216546cd8d9d095e1ad42f090b10a5642b20c9c0c31b1e047c6c381d1010a055c6cc80b30c5a13640c9840f1b265d141fc8f3b1a360e4c3b98d94881f064c06f81571b32030c6c7862d023e361c0e8810f01720c6c18f8d911b2a48341df83930a9615344298f3b1b3e1e24078876d1b3a4d8c0ca41938eae047c6c380c31b1e0e4479d40c3805e064c06197451b260c7492d40c38316064c7dc811f1b0e030c194840f1b29030e0618da1010a047c6c381d10166062c0c98fb902ae3664087802f01720a24141838b06e6195c85281291b3a152c2a6852f1b3e137c7fec5ed0bb1030e042811f1b0e074405980630316064c7dc80c31ffe043c017832b05120e2c0a94fb982ae366408f8d87004600a401780b9099a13642688da11b3a0cacb0a9123051203841b981050252346c297852b248206fa0c9c18b02ae366408f8023005200bc05c819306521d5c7dc828107160dcc094852f0a56211c26684d901c236847f1c725037d3ee67dc8d9303260ca43ab811f1b0e074404281571b32018c05986431b420aac26c82a51a3620446c6873b2d093ee60178fb90552400a7dcc085023e361c0e880b303260ca43ab81571b323ee46ce84d1021e0e2c8394fb983260ca415490e88eaf008c01480b90ead064e08f818b01f200bc0c997451b260aa48018373074d064e6ca86431b42064c79dc1571b321364423c11f1b0e02140e887cf821e02cc839440f83a2021403180b3021e030c7ff819302a5055e0ab811f1b0e103c1534773863e0c946c98d912e8a0a549a0440f8c92103a3b8c11f1b0e008c01480b90ee1103e018840f08d91dc68c7810b1b2a44141c98d8e8ecb1b1c36491571b411d4601f80f1229e13fc6cd84b11fc511661e98d90881f055c1c5811f1b0e00bc06f8289054f0e446c7415789d2047c6c380b30062007405c846b08da152c31582a71b3a055c68d81db224a04146c58081039a0a2c13a8ff71b1d055e2078d932e8a00c4236862b08d602cc0ab8fff21421d42207c2a71b3a00c4236846b004600a405c840f0216428c8878582854f00c4236862b08d602cc078855b1b3e03bc68d845902ae121c6c987671ffe0a9c82c87411b1e01d4002826a88b300c4235855b1b3e02cc0ab87671ffe416424387410e5611646c7472bae8a4734259d6431b2d0a9e014802f0172103c18e9105108e4a2c1538d9c88b30a54610800504c5055e08f8d87021e152c0ab440f823e361c0878031081e0c7418f831b1b1e36546c8846b08da152c31592df0eca4b8a207c11f1b0e02cc0878031004600a405c80e101c6041c6c581cd20e602146c48125024e3ee2153c4cf1b42366c32a924522a5064e08f84b282470a24239838b0a964ba2090c7730fa20e4c8a5411f80620a9c6d08121023e1f3c6cc411f83260a9c6d083211b260cac6c78293065a36541938d91232e064c1538da10656363c032811f1b120cb46ca83271b220efc10583211b265d1420780df010a02cc08780310f1242a483a876d212e0afc0ca84d50cde1162090c2a71b42048c0908638854f064c1538d93063e0c6c18e8d951b22363c39587890ee218ac1c692e28ee31cac3c48193054e364c18e8d8f063e365418d8d910ee236641c688528ee3064c06f91408e57047c6c48193054e364c18f8d95063636441df831d1b1e082c20780df0166043c01890750eda0afc0ca866f0ce211662ca84af1b350a9e1538d8f08b2346c14f811f1b12064c1948d95064636441df872b2e8a1e54329472b823e36240c982a71b1e0ca46ca83231b220efc22c8d1b02420a7c1ea8a2888b3047c6c48193054e363c1948d95064636441df812107aa032c00e91992e8a1e546c682a314510a9e0c980cb003a0a9c14582950e550fe6ba2862d26765c4c6c642a780620fe426984d91b3a0a9c6cc43f980ca5d142078193023e36240428123024202cc018875920b20fe46ca840f023e3624042819301be00c48b28d990c5a3cea1fcc0df064a3644105930107f23662207c19301be032c08f8d89024604840598031004600a405881cb03a6362c6ca917703b649dc1948da11a36364c6c7829507f236649d2847f2ea10fe62b6864508e5064e01883f9032645946cc42a78ada3f620c9c40f1b421dc4014802301720fe407080e3032636541538d8f023e3624059862d09b23ff46c581cb08b13ff607181db24ba1c86b8a93a51a35103e3b88029004602e41fc80e101c6064c6ca82a71b1e019408f8d89010a048c09080b30062)) (q (ReplayFast.packedGroup 6 0x1afc6ca8d870326468a1fcc29306125d141fc440fae8a0c141968327065636546c88d8f071a0a4c88a83f9a1521f743d4873b06760b7c6c691491a3601ec242847f1b2e366420d935284c31b4427083f88187279c68d40798da2138408582610c56244c32186411a36363c6cc85130a2a5dac14b847f0186365c25d8d9b09aa1064230872d0fce27fc3a28d9100f2431c98840c3807e105405c8297268e01e46c3873b00d61cc406180b308c10986270810b0da209841fcc5ed0a290efe15492d684c353b436886d50172030c0c9d6e90cc5055e18e81571b320a0c31580b90c86368494591cf01e2056e8748d9c82af0c74b47411f8c7e49ea087c1ab1b11030e08590a28167008c015801b005a02446cd84d51b32190497e4023817200a40118031023e361c0ab8d990186362409281270166133426c84d509a236846cd8d9d0b3a12bc25486790dde1c7c7ee89511b1654c41958321065a363c6c98d9512264d2c68d40b38186362408f8d870166043c011802901720fe40ad82611b42064c27680e1077e367492e91351b164d7c6c943bf82b609846d081930eae0fe408f8d870166043c1df840f1b150efe208815b0eae055c6cc81db2e2a346c88c81571b320efc6c797150052008c1308da11872364c20881db1a364e44315811f1b0e02cc03183f902b61d5c0c9915909da030c6c480312c72117c6cd80150b3a1fb4254441184c236841df8d8f004600a42088d8b03b630e468d82951b2510460ad82611b42064c3ab83f9023e361c059810f081f073483b426182b61d5c1fc80c31b12055c6cc811f1b0e02cc0878023005202e41308d93226a36742078d8b039a210468d976f09ca366c0449076881f103c145815b0046030c6c482611b2644d46ce83f9077e363c05981571b3218b401481db24e6041cb8a8d1b09ca56a41ad92810522366c36387e51b1a203417792af0d35103e0ad8023018636241308d93226a36740ab8d99077e363c316875707f2047c6c380b3024207346c581db0e4109860ab8d99077e363c316815b0eae0fe408f8d870166008c0149733024207346c581db23b2346cb978d9c82b70fe41df8d8f02ae366408f8d870166103c0ad84111b4218b498d8d95063e0c946c98d912e664f5c4ff8d9d0f221f9c9418fa31b363f6c6cb415b81be0fe41df8d8f02ae366408f8d87021e02c407897451b3a364c3b883210636056c6d08d910ece18b4130441187f20efc6c7811f1b0e02cc087832d064e36546c881d50726446a207c3f9077e363c0618d89023e361c059810f0b3a366c044840f082236841968d9503aa43fa208c40f018636242ce8d9b0b2a0fe41df8d8f02ae366408f8d87016618b498d91111b2a19c41928d90881f037c1fc811f1b0e043c05880f12e8a36746c9877106420c6c0ad8da11b221d843f7840e87f30efc6c781571b32047c6c380b90a9615346cf83f901e25d143ab8d9d1b26037c2f6877106420c6c2ec8da11b2218b4971932f081d0fe60ab8d99023e361c2a68d9f0a960efc6c780c31b1202cc011802907f207340ea8d8b1b2a076c32b8d1b1b4210448ec8d9d2e2a0a5c9d244118bde032c06f8ff303324eba1fcc11f1b0e0efc6c78391023e361c2a580b3021e0fe42088da1032641ca208c3f9023e361c059810f20e6055c6cc83bf1b1e18b434580c31b1200c401180290172021c04488e31b22366c272859d095e03840df867f27d90fe61df8d8f018636240ab8d99006202e406f83f9010e02246c88d9b064e16742578da10bc219fc31693ed11c50fe608f87cf1b0d0efe1fc83231b220cac6d0808701660c746c99745023e361c03183291b2a07543ad87f5081e20443ba80df021e02e41df8d8b20ee07542a585d90bc607ca207c0c31b12055c6cc85950b3a21646cd43bf87f20c8c6c8808701660c746c99745023e361c03183291b2a07543ad87f50656368406f80c31b12055c6cc83bf0a9615346cf85ef091e3fcc6cd859510b10efe1fc831d1b265d1408f8d87065236540ea83231b22021c1df43f9818636240938125023e361c059810f004600a401780b90eae103c1fc8da10c9a064c276828901c20e2c85281d51b2a1c9497c8755037d0fe620783f90eae055c6cc811f1b0e043c01784111a3611f4327862b08ca1f8c3f38fff0e8a1d4cb9f82808ea7055c6cc847d051601ea327c4111a36055c6cc802f0c9d103e2078d1b0823030c6c48127006200740118029005e0aac14082830c7a5562207c1571b32047c6c3854d1b3e152c1fc875701863624059810f005e02e4208840f039a07546c58d950bde195c3a985d70eab068420647539b420fe40618d89024e04940ab8d99005e1c8c377863d0c9f193c141465789da1c94942448f89ca5b92208c1571b3211f40618d89006202e404480011b3601d4272859d09521d142ec84b10ffe178c27e440f80c641cc3ad875507161f9c00382890c5620d21fcc757018636240ab8d99023e361c03180b3021e00c40118029005e02e46ce91d909be362c07081cd020a346c1fc854b0a9a367c2f685d90b2a16746cd808908321d4c3aa87ef007e00f42478d971b1a12c48de43f9818636240ab8d99023e361c059810f20ee1f8404484791b36365c2ce8fda877f02cc08790768327030c6c48031005e021c0448d910326366a0cac62d2e66) (q (ReplayFast.packedGroup 6 0xfdc6cc800f1a364dac23e84e50d0e366c338800f1a364a546c682a9053a29321fcc2a9063a43621fbc31d05090e5eb71803d1ff10d0e81d828283d7564c6ca41db8ada361a0ebc2df067d03be04092472e01004e0f581a2801f076c6c581d71b0e018c0e689131b3a03c4007828b05660aac1588d931b1e3634bab839127061e3485490591ffe1dec3d48153072e0d0c00584f30eb1003e48980ef1b42003c6cc88fb26a5003e4898d9d03b6362c8c28d9b004602e400780851b124d842ce8830801f0fdc6c9975703ae361c03181db1b1607344898d9d01e2134484b907b10221dd4007854b01de36848c28d9b09ce02e40f985e30bb2177c2ce872524aa47146ca400f83b6362c0eb8d871226367407883f71b265d5c26881cd266a003caf9935f20fa11d4009838b1b2e119cb7b862b01960a1c153400f87ee364cbab81d71b0e244c6ce84d103b6362c0e680f1266a099c6cf80ef1b4246146cd84e7010e003c6c88467064e19f431587a50d7d099e26881cd08f61534259800f2be503be1fb8d932eae244c6ce80f103b6362c0eb8d87039a018c26986c901de36641338d9f2e06153438e42679b32244c6ce82671b1e5ccc1fc44b388f612ca1fbc1db1b1646844898d9d01e2075c6c381cd00c6040c1fb8da109a60ab40408d8d0042060c2f38d992ee6363c1c88317144a4e0a2f3c9131b3a075c6c3845704ce30f451143f7922636740ed8d8b01721d8c36a8d99230a366a0ebc1d7122636721cbd74503e5075e1cb81db1b16075c2b68d99230a58dc6cd41d7872e02e41fb8d930566466c08191a10bce1b546d0855f09ca15b46cf974703ad179e1cb81db1b16366c8c28d990ac6179c6cf46d589ce0c84bb74397804602e40b589131b3a076c0778d991b1646146cd86d507ee364c42d8d8f2336365c081809101e20e5c84184e508e65c2cbb7830523d51b566c580b9039646ca2f3cd9b09de0fdc6c982b32336040c6cb84c524c65dd452443f787ee03bc6cc43f787ee11ecbaa43f783b6362c26880670bce5d5c07883f7001e417a2f3c1db1b1617a4baa43f783b6362c8c28d9b0046179c6cb806900a2435c10284d12eae13bc05c86d5212642a422f854b02d60e2c0bb83f72116363a36ac0f10ef207ca2f3c17708ea076c6c591851b361344033975701e2367c2f485e703e6363c3bc877d0eea0a4cb9887ad102259941a18da1010e18ac36392f48cff068c6c445e783b6362c6cf85e9230a366c23a84ef07ed12ce0e6854d1a590fde0ed82ab012201a401183f7053236341068fe9009e00d406584292c7e4db40c143f78bea292a133c1db1b1646146cd845702ee361c1fb909304ce364c2598d9708e618ac7dd83f8896701a4011805121ae083482983f888e7134423a914484cf13448cd8103055a51946cb8d8d071611d420a8c3d04ce11821fbc1771b0e0aac0ed8d8b230a366c0488067017219fc2398d932ede040c1569465248e363431583f70bce3652239c77903b6362c0bb8d87039a134403380f100460c3484b81ed010a576a1fccd99188e076c6c5830d09a2019c07882ab20a21eb40bb8d87039a223c3ac43bf9b32363c8029752850b0aa4965968e824702e42748123063a19e41df4123a47a367c24384e900c2364c1fc84730a9615b4b838d870e561cec3a2873f0ebe1ffc142828b0cfe0a24091838b1b12056405f81d51b2a1d943a884b28cff03c41948323065636546c88da103aa021c8ae4285850a0a0c1c5832902b207546ca43f9a47a367c24380f10066104c20d84231b2e366c26783f905164a640dd8d911b421b24b7d43f98836365c01f84231b3648f46cf848709d203c403b914f0d92368419583f883d70ef48ea40719b26023c137827304ee0a7cba280711b2a0c2c0f582d305ba5af497f41ebaefa0e2cba28023077a0dbc8ea87cd0fa21cfc84393690742361a038c1eb00e20e6c0bf46798cf20aa49cb4679a52a363401e81071b16042c6ce806101c6032cbbe829d00e60aa439f828325325ab46c8886122065dea327c0230172152c2a68d87073605aa326c2952e8a43c2278c41b2e8a140436484f08c7f19046d044119b2e00fc24382950eca453c619440f9b0e075488043f98e8a1ffc39d87d5099e176c6cb9263007e453c20b912109221b1cb178da087eb18143144261807a0c34ba293a500ee363c39d806d215e02e41869249274a3644b1d8d8e83270cac32192d680f301e46c986d109c213bc05c8193018a031c065925d020a362c68d82611b1e0fe42078d870822364431f83f5039e36542af975e87eb0a7cba283f51b2e00fc4ab90d30e821dec8df43f586125d141c591a71b1a083c14f80610046017486b80351b36106c0448d9909aa5cd482787590c560b743e886c307ea0b4a31fcd931b16346c6c7840f1b0e123e01191ba882301e46c984ef032649746c581051a36138436882611b1e103c6c383f9004610441c591ba882301e46c98309053e5d1488a91a70f1a1f746c6877b0e7601cc01f8d970b36287a207c391106d0fe6277819324ba5c3a130cd93053e362c06597450c864a2436186bf1b1a19bcb42967b0e763f043e5838b2efa49041f8977a8327364c36884e1017209846cf840f29da03840478d9107f2363c32181930d7d0fe61498d9f081e1b4427083f913fe4454315838d0722) (ReplayFast.packedGroup 6 0x346a12ac0ed1b3a01c41918d910656368418280df01b25d140078d1b2c8619246cb8455007e120c6cd82610965064e15e815b8e861eb482840378662003c68d97170d92056c01b4077807a0a6c16f90e300ed03b603883231b22021c1948d950656368418280d9001e346c0768d990c9242fc8d58455084e366c26b867103260a949ca838b2a020e646c381d50e5d064e6c89745001e346c6c6829b0f2503b603883231b22021c1948d950656368418280d92e8a003c68d806109b209540768d9b29ae107425d8fdb0cde445c227971d00ba1d646c6879b249103b603883231b220cac6d080d92e8a0cc433880ed05160a94b3d40ed80e20c8c6c8832b1b4219c412a819301b25d1419880ed2cf609ee313866884ab01c41918d91060a03640078d1b1b2e00fc23c825504c35d140078d1b05160a9403b8d8d0e860b7cb464255801e346c6cb847901b20a7c518419380e20cac6d084d906460ca46ca830501be034403680d92e8a003c68d862b0c8e18f413a827f04f6064c6cd81d71b2e00fc20a847901da476a0ebc2ef27b6535a0c9cda109b236440438331001e346c24586710d1203b45138a4d08f2365c0c98d8d06060b7c50d4193ae8a003c68d806100460174313925304aa094c1b482dd145a0fa482740ed801e0a7c68d407180da03640078d1b017201c46ce90811b36064c6cc829f01d9064e0388d9d00da02e426e80e1005a19248d540ed80e2367403680d90172122c26f963b01c2364403c8da10ce203b403c8da109be03640078d1b0a2a5db41308653112503b603c8d912e8a1b1c84f86851b1a0a9444b407181b20cc40078d1b01da3664038862b0c863684b8b830d0d92056c14f8037ae8a003c68d82bd006e001c01f803d106a365c6c687e50c4e08343d6825305ba0cfa0adc00f1a361cec39886bc80e303b46cc80d90662003c68d80b92512363401e829b057a1d0c3d6974f00e25d4c96b407181da366406c8331251236340078d1b053600f415e87430f5a5d3c6d09745067a1b1c0788d9100e23f02078c30703ad01c603680d90662003c68d80b92c7601c499e8d8a81db003c68d8649024503666c980d901da363c18e8649050903b60078d1b052e03b46ce8d9301b201bc0ad800f1a3602e40788d8d057636444ff87890fba41d439d830f0326366c04880e106420c7c6d08d9509a6442a0c9c0f11b1a0aec6c88d9302b627fc3c490750fba1cec187819301da367406c806f001e346c05c848b099e442c6ca831f01c2225431d86410d1236843388896861f082c0c98d9301b2037c27184eb1b36368486e83568577064c0768d9d1b260364037800f1a3602e488785e726f6138c3638d971b3600fc241914e81e303b46ce8d9301b201bc0ad800f1a3602e4078419381da36746c980d900de056c0078d1b01720a2c15782a91b1a363c078c0f10e761f74b3893031b223684275910e81e3003c68d80f121cd03b66c980d900de056c0078d1b017201e436b84dd1b42443c6c8831301da363c105819305160abc1328d8d0fba00f439d89571fda362a0c9c0b901b213740768d8f00de443c6c8820b0dae01e46d0815b06b60d5418f82dd1b2a064c3c4907506ae0aec6cd8d8908aa5b54b914193801e0e5c68d40ed85520c7432492d681b3064c36b80d91b1e0aa4b3440d983261b5c06c8d99001e346c0768d9b05de365c23c8d9901b2064c36b80ed1b360bbc6cb841500f236841fb84b685df12ec28940ed9b32064c03c8da109b21b5c06c815b001e346c20c82ef01da362c18784610fbe12dc83a828b06b60d5418d82dd1b22082c1ab44b789b24214b18820b1b1a431c6c8430f801e346c23f85150be6367a177c19300f2368418b8d9909b21b5c06c815b001e346c1fb87292eda14520c9c0d91b32056c0078d1b01723674078847d09a20c3c6cd90f721261fec0c98d91011e44146c782ef0d8e1b4c27f8da124c60c5c25b937b052236320c9c2b7061e366c6cc800f1a36367423e80d9017213cc6c782a926d6064c8828689269e3682279c15b001e346c87b87e520b20e5e14b89fe861f36646ce84d1001e346c23e80f101b2056c05c8091220a363c27982ef061e3642177c15b001e346c05c831b221e0d641ad806b05de0a2c6c38d8d07220e5a187c30f21951a6643090a925c5179e18d925689e7036405c8091220a363c6ce8d99001e346c3698da1062e0a5c25bc00f1a3603c4b9643f7801e1a6206cc15b1b320364ad482dd02b6036426680df11420d6c6d086c705e20bec6c88d8d04121e7433887aa81b3037c06c80d3001e346c05c828b055e0aa46c68d8f007a13b46d093030fba1cec15e91231b390af623e974282b7056c6c783f71b3218b46d080790da60af46ce43f78c560fdc6ce926d1fc2115426443f789d20fda20bc4ef090612dc8a784172e861a3439d87d509210fde0078d1b09e60abc6c6803d02b6363c145862b0172176c6cb84832e861cec3ee961f1b2a0c7c1fb44f382b6363c31588a11b4218b46cc845509e636749368fe1099113ce279831b05e20d4a279c0f1114236840ad8d8f0c5a366431584551b36003c68d8d9109664a3c6cb44b38ce213bc26b803f090612dc20b87db2df6185c8b443f9845e1e143a143f780de0384016846c82b70aa418e815b0c560aa494c8d9101720fe46d0831d25ae)))) (q (q (ReplayFast.packedGroup 6 0x497439d930b1b1501c601b8d99004602e40b580b50716001c071800f1a36042c6ce847d00e236541cd8d8f052e01ec39d87dd2646001c06680cb0c5a3684392977080e3001c0838d8b0216367401b8d99004602e40b580b50716038c0078d1b00c2073c0388d8f062a469c6c680770c5618b46d086d3055e02cc6cb9759239a366c39f9385213902ce313866680ef001c071800f1a360c548d38d8d020e362c0e78061239e365c9bd86991b2101c600381071b16073c01b8d99001e346c0858d9d08fa008c05c816b016a0e2c07180610cf218ac8e797611b2e366cbb1878b0e761cfc6d087cb214e457201bc023017205ac05a8007019a003c68d803702ea45e4038810d2eb25d72038c023017205ac00380e3019a031c0078d1b021642ac6c98fd91c8a444c185860d0e1e07ac6c74037800e003c01b925d031100de003800f006e01c46c94037806e36840078d1b1b3e121c2778023017205ac05a838b000e038c198810d04020a7c03d87410e8a1ef43ff8077200248841dd857f0b0a2efa03bc4f11b2e1904b3390b2806f367c03b80371b2501de007800700e3041c0c44037801e346c243800701c60a7c0ad807a800f001c6cc84e9000e36640078d1b006e363c05980711b0e07546ca80b900de49646c881550e761f748d7407181da01dc6ce8071000e366403780d9006e363c184800f1a360a5401180b902d60e2c0aa873b0fba445413182691b220014315808f2cce45540708d9b1b2e0c9c20b8da082ab03b403b8d9d000e36640078d1b01b200dc6c7829500f241a2076c0771b3a001c6cc806f001e346c06c80371b1e0a54ba280b901da365492c8d9102aa18ac4ff87dd0e7606542b190de832b003c68d80d9006e363c14a80771b3a02e40038d9900de03b46ca92591b22055431589ff0fba1cec03c8d970166361c0e88d89011a15942ad80e12cde20ba0aac0ed1b2a01dc6ce80071b32003c68d80d9006e363c2ad8d9f0bb61042087c56d1b3103b605980071b3207540ed40b380ee367403880071b3201bc06c80371b1e0c240078d1b052a5d1405c80b31b2203b46cb803f090601e4879873b011200343ee8d9b04c6138c92c838d1b2903b60038d99083602cc6c8808f00ee36740038d9900de036405c80ed08da4964070846b1b2a0c9c0aa40ed800e165a059c0771b3a01c40038d9901b200dc6c78309001e346c14a974500c2021c9a090970c561cfc03c8d97083646948268da080f300fc241974280ef01e40038d99001e346c06c80371b1e0a54ba2810f0c563f846cb803f00ee43843f84077800e366426e810f0c5611b42098e4500ee366c6d080b900de03b405992591b2219c403884910962458c2b685f12651064e0e68d8a821f01dc6cd8da1000e366426e80b900de03b405992591b2219c401b8d8f041601c406c8309001e346c14a802313fe1e243c890750fde1f4c15f869b077a1b1c28984b1092616540c7810e81db01dc6cd808901da036401b8d8f06125d1403b8d9b0112003c68d806100e2001c6cc82950c563f846cb803f209503b603880d9006e363c184800f1a360a54ba280610e6902ce6ca84dd017207540e78d871b1645bc2b68fed0be240f42ef4077800e366422a862b006e001c6cc80d900ee36540388d8f06125d147fd854b2636076a03bc0071b321374037800f1a36036401b8d8f052a02e492c8d9108aa18ac0eb89ff1b2e1f7401f873b1842121412e4071800e366403b80711b42135c61940718172001c6cc806f00ee368426b8d9b099a036401b8d8f06125d140078d1b052a01c42078d9524b2160c7fd407781b200dc6c783092e8a003c68d829500e2103c6ca80071b3201bc059917680e3001c6cc8023017202d42b6816a800f008c05c8007017e01dc076854b016a05aa003c0371b1e01c46ce80c301b20c240078d1b052a5d1401180b90e5211fc6cf80070716064c6c3855f02d5064e0038037054d001e01b8d8f00e23674061800f1a36036414a830904d21f7439d87910fa61f9c0c9974500f2368439484791b2e11fc6cf91a700e63634003859b08ce362c2a584df1fda4a1436387170d39064e01b8d8f00e2367406180d90612003c68d82952e8a008c05c807701da152c0b5838b2e69030e31680c281db064c26a80ed1b35064e0388d9d01b200dc6c783092e8a065406140ed80e2367426f800f1a3603b423c976d2e4e1442076c0711b3a036401b8d8f0612003c68d82952e8a4e94061c0791b4101de06c80371b1e003c061407188ae036401b8d8f0612003c68d82952e8a02e4b9783bf08fa13446d080711b22023c19380e100d6361c076886b00ed03b60ea81931b2901c601b8d8f001e346c06c829506121344ba2847d0e5218acb978da108ae0efc10580711b2a0cb407681931b0e468c04680911b12366c20c87252b4a193433787970fe20afc0c7849483270cb405c81d1039a36246c5808d269a0382076c0371b1e021c268800f1a3611f406c8309052a5d1403bc06100ed01c601b8d8f041601c203bc811270101c60078d1b08fa036401b8d8f06120a54ba29063006e0e346c7403781b2003c68d8071060a0cac6d080ed1b3a09546cc80770c560a7c01b4077801e346c06c974500e20c141958da1064636440768d9d04aa366423e80771b1a0cc4b8b827b1b2e00fc14f800f0326) (q (ReplayFast.packedGroup 6 0x484200ad01b002a36640078d1b09a6368432a8122802b00346c38007001e134492e92108007001c065820d05160a0c38780c7018a003c68d8023072a494c14f8d9702ae364a000c007018e03140078d1b0046000401b8d8f00060a2c0098395073a0a7c14e8d931b1a083405981571b2d004e145800d1b0e001c07180cb001e346c1408287208e363414d8d930216041c3248d9d1b1636640a88840800700346c380030326000c03b87430f5a1cec39890af001a361c0e88d89000200dc6c780710026364c003802324ba00541ca839d00c2366403c8d8d00f600fc6c8407b800e038c92480f10cde1b1c364924b1b4101e6003925d001a361c06580c7018a003c68d8023041a02cc6cb848308e61054b1e862b08be367c141854b2e2e195c6d04061800e49740068d8703a236240078d1b024607fc1e84015800e000c03b873b215e00346c381d11b12000401b8d8f00e2004c6c980cb017248e46c880151b1a0a948234015841243e2001c001006e363c038800d1b0e001c071800f1a3601848258003007a41cc6c6838b002901c60118087010a36446c4803f842a047a01bc00d1b0e0fdc01b8d8d040e00fc39d87dd0722098a01fc0371b1a003c68d803d07ee001c0718072806f00dc6c983f7000200346c380070196003c68d80b9007e01c40e881cd1b12362c92e80770e761d143ee87ff00f23664b978da1224e1c941c5840d222a116203cc007001a361c0e68d8b24ba07446c483f70002033406380c5001e346c01181ff00f201ec6cb87510d9218fc3b2407b80ba106c01a8205042209942b5862b22a901e6003800d1b0e07346c5925d001e077c68d4077800e00346c381cd1b1601d692e80e3001e346c8e6807b1b2e5c542438d9922c2367a038c0371b260fdc0068d87000e038c066800f1a360184408909720964d0c39d90a9000a152c03d826508b618ac83c403f801a361c00380e3001e346c0438085016e36446c4935d0f1d00de0068d87000e038c0078d1b020e362c0e68df2802700346c38007020e362c0e6810b1b3a038c066800f1a360184408904b0e76000c01f807b20ee365c23e854b22f23662000c00d1b0e001c07180cd001e346c0308d9503aa00046c9810b1b3a004c6c78393234e00dc6c64013801a361c0078d1b000e00046c981071b16004c6ca80e30542363401e807110ba01cc00594ac80e3003c68d82a11b1a00f40038679001a361c0858d9d03aa038c030828b200659b410b8d910c8e218439f91888003004c0078d1b00020a6c14a80771b1a08346c74001800e038c0078d1b001a361c6ca81d500024cac6c740018026003c68d8001007a363400ac20d000e032c0384001801a361c6ca81d5001e346c030800701c6412c0098d95001a361c04380010016364400a8d8d041e01dca56807480ef001c065800f1a360a2c14a82811b1d01d600380e3001e01cc68d40159b2a003c68d800b001a361c0ea800701c60e3c03c40139b2a00546c780770026365c01180871b2208540448d9b000e031cb238d8d00160e2c0068d8703aa038c0078d1b00ea364c03cc15320b65a1203ac00d000e003c083817e802701dc0058001071600346c381d5000e038c0078d1b0026364c0858d9d09064a5c03a401380ee02146c4800b071600346c381d5000e003c68d8023017201e492e8d8b02a6430c3b381ad0fa2004a03cc38b001a361c93f800f1a361cec14f807880ef0e2c0068d8703aa001c071800f1a36018440890970eea41ec03b800d1b0e075400380e3001e346c03080230172367492e810b1b16364c3f991d11b125d9c7404077801a361c0ea800f1a360e2c03b872f1b2502ce106925280ef001c071800f1a3601840068d8703aa425c83d838b004602e408386791b161c3c13b87f322e236241b7976520c100de01b8811212e41cc39d90a9000600448e6807504d6365c23e862b0bb6366201bc007021636740068d8701c6003c68d8087001636440a9937b1ffe365c3a091cc802b003412d83a2801b00340b38007002a041c007848e802b00340878d93006e363c184800f1a360a54006854b00ee1cec39887dd016602d40618265002a118a05ac00d0a9601dc39d87310166364c01b8d8f0612003c68d800701c60a549d28da10fba3674268845f002a098c1c5838d224e3652059c00d001e346c23f855f1b3d01de0078d1b1b2600dc6c78295001a001c071855f1b3e11fc03d4037801a001c0658167006e36642b48571207619241444037801a059c6c9800701c6032c0078d1b006e1cecb428d8d041a01c61528280806f1cc40068167001a152c00380cb001e008c2b3856f237640ec92e9715051213443158464801b001c07180cb018e03140078d1b004602e40b580b5006e36640388d93001a363c1cd83a107323654185829f26d21cec3a187cb0f5a0cec03b8d8d041a494c6cb91cf0c564a2203bc2dd06160e2c00380cd0196003c68d80b905be0fc46c8977d042a0b4c6c583bd04025c6c1f9400d80e2364c01b8d99004602e40b580b50716001c07180cd001e346c030825b052a0c2403b862d018636846ce810d08fa08040fd807b0c9a1cec3ee82630bbe0034392870b212e36549ce81d30cfd01de0388d930612003c68d8295006e366401180b902d602d41c5800701c6473c39482692e6a365c23e87dd016e) (ReplayFast.packedGroup 6 0xf742d687b28f97165438883dd0f9616aca1d47cb87ba165438895f08b2b1f2c1f087db0fe20f841ee94950fe2149c2e683d907c2172cb0583b1076a16bc4378975128a163495481670a82099409c81450b2a1eaa3f8c5270fe2173489d83d907c2172cb0583dd11aa1f6c2c692a90a8204e40a2841d2be200d42ca81670e621eaa3f8c3d907c24ddc1f087db0b1a48823e5c3e1290e1f2c03047efa3f60c0a3f6c5ad0b6a27e234ac1d50d291f86a2c89dc8b930f74a1d85c928551f6ea28949e8fab2f1c34b8bc8885718a41fa842a8fa30ec47f747cfa16a431481147a5a3f64ed41d1479da21a0c0a2e4c5c907c20f643c285272c160f742c6879d0a8216dc01282350f491f2e2e483e107b21e14293960b07ba1f2ca15858d25521e7411a85410b6e0a8401287a5897e172c2e687a506060854160961705691f2e2e483e107b21e141ee87cb0f391f3615493b506051f2e293873108da1d723ded6792cfd1eceb2d8bba8f570ea41d395e709211e961a2834b25f51e76293960b0b1a4aa42db878d121e4c723cdd1e506051e667e082890656445a2b0c56118051e5e2c684e908d51e4e1f590b68f231be43798b5a8f1f54e43828b748f1b04e4a48478b82be520a0f7c1cb03dd099e07a82668f1303d4b814785893a5bb23bec0e92d151dce269912082ab178c0aa433d87360cf23b8c2f720491db602797188ecb1c94b4d47638116441a3b0c60f2d291d762c696ba8eb30c7caad475789ce4c623aac06d2c750a1638b93568383070414247538a3e5ad23a8c0ff2dbd0b2e1ba82ca8e8b0dccaca47418de62d0239ac60729991cc61b894ae8b3f167ca0e4425883610942a3472f9ff64dc426344eb8d021a1c27593a08e5b2cac5f54133a5e61d74099411f8b3a047a395c059204d07be07381ee8e530c74939472183a25a5a38ec3db07c256c236fc59d04551b5637290d081db03b4635847f08f611dc6bd40ed81da1b5424284811afd1b567cd84871af103b60768f9c8d7b1b8c375827a8d37051c954469982be05fa344d51b1f7d12de34984b68cff062c2d046798a2e4f3408346758fce11ca333c27d043d195e2fb86188cab5a048c185428ca74af438a464f8b22407a326c3a5074e191e9f2936e8c7f3fec261463b80ae44e22f3c5f92445176e2fc862e8b37028455540ed81da3eb22cbc52120aa456a2cac6ed06de0dc40d195f68b0717d481f81808aff112c2b8c45100ae131a2b6c61b0f66124a2b2cc0f27722b6a2b1cadd166a0ec4609455f8abe344434b8d148abf1a3c3498d0e8ab7548460b454f9a2634643468d1689e7127421f84c889e3173c07044e38d5a474a26ed657060513363438681064e1b0a25bc8390d9512ce02d8d46873b0e746d38da8892b0b4410f449386c60e02248c3a707520ca41a1448f86520a220dbc367036d11be0b3904103ae55dcae9446386ca2112230c229102a1ebc36f861a88bf01d4374920688b315fc68140098226002222bc42f2ddd105e0e383db2bbd10463288686881f148425096c30a8d0fde25096c280e3181403a83f5258e083c02a82f700e10fce321965c87e31c042a7863482af13940ab43bfa5623a921cec0931b4e39fc1728e88872f46d4235435b865246421abc05b22f50cfe02b917a867b0794194840686770fac5d4432389b612a218dc0c5019e080a18ac2b929cd047608e93fc861f160422d945f20650bbe0a385430dda148c292952307110b5633a87c707810afe1b395cd2a590aeeabb82a78b1a5aec28f83d12a3d0a869bb913a834b04640d2428780a650c2142c0fb00a602a213dd1b508dd09a6297852d1fad09963868277207255b40b395dd0dda1bac2b9959109d207a423480e12ab20c7c03e81d70569098635091c684bb00cc16982d9064e250a12ac7070cd1085e250919e8417184c03a41ff805e007412941fb8d421c9a0f5c6a5230d077e222854683b70d9c0a1838882ab055437b86f50df21bcc378893119be331c5b18ce71266076c58481670b1e0ed453582771f9e15cca8f83a30b7e11a4abb807d03ae061c93b82b483b71bcc37a8ce70df22d8c37b8cc7032a09fc1b391ff07ae170c20641d780b2013c0c241ab87ae10320cac3672a3d064e0c986f317d9064e0aa8be082b70c0c1ec93f1098d055e20e84ae82ab170437b8bd082a30244036832b2889048e04884e524e1047e0f19516821f078c0d541078dca1bb41d340f1a892180493c40ed98d6120c6c040d98c16181433140c3a3fa5a2434040bf8b8a5b6c07040b380da02ca05cc42f13f502de28f96c0816b1a34365407b85725ac203cd2c7087a01de01a861305a201d6250868680e3029c06580ff201e0b52030c99f0b66516a01fc0351f8654aa01bccdd28fd008e26180158992004e07f80a6801f1bac37183a4801b0cb493a40078d761b0c2738686800712fc9494001801a361c007912900020304003800f1a36041c6c983090616363c6ca801500260a6c0018d8c802b000400381071b260c2c6ca83071b220c346d083091b1e02f400a8d9900461cec9f4854b0c9e195c6cf402380ea001a00ac001061636541838d91061a36841848d8f017a001c07180cd018a003c68d80230caa3f2c1ca839d1f42152c9b493e90e7500060068d87000e038c0078d1b000202fc01b801524b900de0068d87001e))) (q (ReplayFast.packedGroup 6 0xecc51b4a2580ce136484a4a238e1e287a2a2c78d0a89287e1b383a6943714745e049ff835a4d8222cc6f708b127be377852f8a5e14b401a49e7965e30041d98a3c822725144ba83b31351010607480410225272621495cc877f4ac41df8db109723aca4e3c1cd02a5267e39385e0899f134426984cf1f55140626986c90a01255e0da906083bb07742fa49518c0a0c4426649338a7a3fd2498d3592df218a248fc65d0c0a4fea489c07f0402043247dc50f0db118b622d8d22824318b426c812091c7184c163868283a7074c0e881cd03aa3b020e9c8e30396074c73a48e39cda39aa450d34507a9225e67a8cfa912b3f4c12c83a48fdb1fb44e385af18f1224e297812881df0aac88e8649006603bc0658282911f023c9d148718c22184c3c6486ba06647c4a7345858b0e161455142818102032c140486180d20134b64485d8db20414aba485b8b6a16c44d74135826a071a42cd43f0b6616c44e4485389a6309a098c04101d20b84089c113036604c2423c10b0a29153e2af854e810f021c0418dea90834bbc9bb85429073131c9b384c2906f1b4c88b48358b4a27ba3fac7f5139120be2fc92cc8fff0b1c30995e88feb169c4f747f180fe0ad23f7c2c7043d1fae1cb86588fa35b0437492028f9f0f844d447cb8afa147487d47ab88b61c04409881b103e1fac2ed944b09111ea61b9912c8f4f0f84a4347a5858e184c10f477d85f20c0431492250d0d1dbe28f87310eb3147c954858d0eba1e3420d85408eab04048be475180365a62150c5a51339012e1f0804b05421ec239fc72907451cae04583028e53103418f941e8ad70cb4206442793de16944ed42bb9b7e221a0f7c3d921921fba07bc03100420532025c04b0aea0f741ec82dd03de1d4c8d482bb0ad622dc45c842701ed15ae15d83d907c20a84025857503de1cac2b582bb009615d40f791a90b821d4c15083e107b2553c21388710b52234a2b5c56b07620f741f082a10e511cae8d485c10ea626a45f588f5182e23cc0c68427166e55c43e74427a5aa109cabb42bb8ad60f641ee83e10542012c2ba81ef23521bac3718421263a0aec4d4864b8b522faa15dc5c10c960ec439485c10ea6147c2e1816705761eaa394c72d0d2b16a44ba464b819e034447a840d23fe57ea2cad5a1266515ae1ee83e105422b4c275c5a912cd109e20d875c88472ce41d98a4686231ac48e941ef80960a840f7954917d507be1f085a90b4a266208dc9a900e716cc5e6404b87b2163c2e185c100e6012c0b3871100da01bc06b8573081a1bb43b7404b8b86163c08d85f50b8216fc100807307b20c440f781670e2206142b5804b0ae602a608383290da9012e068816707b20f8402580210846106c21384eb098602043d280a9068a0ac4181404b82ce0f6418581d70096568413f83a30eb21fba2b5c1670e22080420680e1020e55b4016911d223d0c460b387110b1e1d4c8d4931d0eba106c185840d2c8655b2185c0d12aee15aa0f7c3d92a9e0f841ee81ef0eb210348fd83292a3e0dccb7e9359060507be0b383e107ba57b4ab694f50eaa0534b7e935900361ca4181407385420f841ee83d905ba1cb403980f7031a50d207bcb1d0fa22b1a075c1ef131901ce1ee858f28560a2c1ec85c3023617d415083e1034e0b74775807306020bec17a823f0482372476b8ed501d61df43d487a70e7e1d2475f91471a7a3b840bc92ad1bd901ce2c783d90b86494415083e1034e3b6c08d8eeb07ba50ac2fa82010b7e0b7476680731daa0bc43aa8ed7056a3b3c07b830b02f2081c48f8e3480e7163c1ec82a107c2170c0d38ecd24a23b6c08d8eeb0bea0b74188820900e6372417f8ed701ee247cb5e8e3502f234f2039c58f07b2170c92882a107c2069c76d8ecd07ba046c775942b05161cb42fa854b01d6010c2d2943b255a05e40b68d3d1ce201cc1c781d52619135611a823f006907be32589aa823717c42df85c303de163c15083e107ba13540c1818700d20134082814d005200c408d80e10ad60f741e8456b8e22415c73244d587ba0a840b383d1a876169439641ef8b1e0a841f083dd07b20b7428f92ad235204e42e1875103de01ac0b3856f254259dc3c6872b251a0c0c8918345285507be2c791a90ea23f6c2f892ad26ee170c09c85c10a3e152c0c3903f051607bc7388ec91dd237240e680e709aa15ac7f0862b07a23b3c34a83911db61fc47fb44d58112152c3ae8ee50812156c26a8edb071e41f41f68b1c83df163c8d492ad0b8217c47ed8187207e0a2c08287510b7e170c09c851f0a9607bc6ed8db51c2e1c843b387690f5a1f9c2ca875d1c2210242ad84d50832119c701957122860e3cb168dfb116244146f345958516152c2b58fe10c560f446f3869522e61fc470141ef8b1e46a481f828b255a01a47ed85f10b8604e42e0851f0bc6152c2ca856b1fc218ac1e881ef0f960e8c13287f381a210320f7c7210ece41ec82c877903de3bb4b5391731e021fc6182840c87a340ec1e8827706f116562c791a9207e17c42e0851f0bc6152cb78875d0dce10243e587210ed241ec3f3877903de3c4c7808f0f0b2a1064233855b2ae258b41558eec8f97102474f8e7d0ab606c44c6864b87d625d22e4c0e51d7d165626a84d71e1e3c643258fe0854316dc3e5853307b20f842ca871107ba57c495482a10b92) (q (ReplayFast.packedGroup 6 0x73404181110e8e41cc2698a6a8113021404b82a3009e020410682810716041415687550ed63df47078fad1e1a05ec72f91d705ba0b841898f60810b0a8c027808101964c14062820d05021dac3aa80e3020a0e2c387863d01765d6c04b813102a618ac0608e091bb2386c0008415039a13640888849010a41cc86087691b8e02242f187e71c2a119c2a5811e81830a8c027808101964c14062820d05021dac3aa80e3020a0e2c387863d01765d6c04b813102a6020c0608e431e2e044426c907303a22c742098ec68183020c151820d009e0a041c58081020a038c15681cd01823e0c72884d92dfd0306041814f05461d540c1820d009e0a041c58081020a038c062876b00d207b426c80c105ba0b841898f6883db0734031907d1022152c3ba93390bc629242c9415380c605ec7da8f151c322184aae84d9039a020c40880850eea3bac0f681ad26c247242164131812e02ec02782a30102032c982820d050218ac07182ad0eaa1dac09883bf063211d423987e30fca424c7ff877b101a1fec0a9817b1c3a376c3b981cd0b6a07b20a9c62b07164c4c000865b022221240a98ddd03aa1b2434e8c9318950c661df820d05461dac02782810eaa0ab404080e301964c1431580bb012e04c41c580cd0192382c7068dd5063205ec364865b11da0cca1dfc20d05461dac02782810eaa0ab404080e301964c1431580bb012e04c426880c50c7a1c3c1c580cd0192020c0e283bf02f60ccc71f811120e607440ea8ec31df6104e97683cb25dd0cce2688063039a41f4408875b20e6152c3ba87d302220ccc72e43bf89a2053c03180690ae63e9c78481cd10221d6c3ba87d306671a7438b85df0bc64ce218cc2a3009e5cf20e2c473038a1f7c30b874922560b748a34131809e04c40bd8f851dee37ec7bc81cd010611d451b413187164c4c30b8131000237446fa8675109104c62688083038a3bcc72681cd2dfd025e02782a30102032c982820d0c56041415687550ed6025c5a081311ce636ac7498e9502f64c4c7108627036a3a3c8b391df08e504c602782a30102032c982820d012e2d0431581050ed64c4c30b862702623adc6db8eab038b12e40228475082a11cc3eb843a826301a402782a30102032c98280c5041a0a0405d8097026205ec98986271682019c31e870f020a038c06687550ed6136418c8e7b1b66389c04181b520c23a741ca92ed13de28b47e185930bc6132c8bf81c5077d0c6604b84d90546013c04080cb260a083405d813102f64c4c313865b1682019c07187550ed61b2418c8ba508ea36b40418e771b5a3a644ab8e22863301a402782a30102032c98280c5041a0a0498986270cb62d0431e870f020a03343b5839525da27bc7e184cb038a0efc62e85a518dd04c65a080670546013c04080cb260a18f410682810e1e041407180c50eaa1dac6da8eb91d6a39f404184d90d92060c4308131072a064487684c5077e3aa423a8b948263288c74f824f039e0b748384097855a025c74881771efd025e151804f0102032c9828069018a0834140863d0e1e1dac04b82dd107e0c4c1bd836707be27bc18c816f02ee4f947308e111ec604c477243199b5e0b84745409781760a8c0278081020a038c3aa876b06323abc7588e791b5e3ab40bd86c91c4a025c837874e86330a8c3aa876b2d4605bc0bb8e611c223e4478781b50e9902ee15680bb165e0bd41894191841a013c15182810102032c982870f0eaa5a8c1ca8429030502f606680c9018a0dbc4f78a2d037e0ffc4cf40bb81761db405e8313222e104c0c84313907e0f5c7e94191855a0c645ad8177184d02f6034804f041a0a8c04080cb260a0314140863d0e1e02ec41f836713de0f7c3b686270cb6041406482ad0eaa1dac0a78a2325da06dc7e18fc51842445c20980bd06260c347688de91eb23bbc7aa81b10322459a05ec0bd07161dac5f08c2702f6164c2f183331bfa3e0c77c8f7b1ca612e48c0433386660cd45214c279f0a0c1c7b54c218546013c106964081770bd405d46758cea1da2060cfb51e2e386c0bd91d71ccd02ee16e80c1017a02ec151804f0102032c982820d05020e2c06482ad0eaa1dacb6a841317c20c645ad816f02ee057c1ec8e6907c23c647c28f6b03464a6c8324be197c20c4c1868eef1bd23d6c8eb817b1c8d2f865f083071ed637c4778817b23ae392a5f0cf851bfa3be40bd91d71ca52d6e156831916b5104e151804f0102032c982863d041a0a04387862b020a033406282ad00d2104c18c8b4116b73a341838e9696830a8c027808101964c1431e820d05021c3c06680c9018a01a420cd6a30732059c4f7899e86330ab418c8313061a3a24b518f528827030405e838b0a9a05643b487e708ce1194209841908f655dc4f784af1f660c4c7b34b2f965e3e041898f56965f0c1c1868f64963b07340ea8efe810b0214844442981221bbc214886096131bbc563c59909ca0712551c88514d6099c7d384b91c3929ae7cf84b91c25221678584b91bb906960468fcd13de069207ac4d300c602140e8811510a641cc07a8ef481e7045407990c09107220c442868f111106ae06781aa8ffb14043fe869d89a60c34364869c949b3ebc9c58fa48ae71c442b993330dda28b2525cfad0d923dfa3c8c6f70f2129267e18546946f10545124a2daa02580a513cb2917ba) (ReplayFast.packedGroup 6 0x111c16883cd13dd01de00c844f240e068403b41918dde054e00c8650827f10dc5cb4131803208dca91861113dd047e3089652822315c480740f5887a1502077c71524be4aca06bc4791e99035630093d0818f1b3c92f87148163105421c406f83ea02c40f8406d88f23c32035cfd1265901a63768546804b4a1c0e3401980322294461806d00d623cca0383a30daa0f940128069119a1bdc2c08715109e1f0c0379317116e0f0c2dd88d1031a21bc327811e80df23cc4618019114a501c0128069119a1604035806d2c6501a603695dd0b82553a012c019114a501c03788d511d61d747f84019803200944468069115e0ecc4794069ac4619aa013c2931a910096012824511b608840358069004e05fca7696251186163c2c888cd11e6232437b9650804f051c09f88c90b6621ba012c01901ae031c0368069056a0f741ac401981ae0354037806b00d2230c07a88e1022222bca0388a507ae22dc203802511ee0fac00c8d311d363a14368847d1d39006647988c301ea23840889407114a22bc1d9888d07ae22dc01288f707d6035406b840700de01b4034802700323d141c8845b1aa62334330847f08f23d1c7a1858d08a1009608888af01ea2384a0388a507ae22dc1b280d501ae101c077806d00d6009439381fb0d16239c16d860107ba226c15c82d5071e0e34741411181ea238407788c311e6035c06a806d00d601a41d483a30daa4c54b15835f06de229420683b5111a044447396352d0e0d3417a82b4822301bc30081110b961d74468811f8b4a2322088c8cd11d6160487d85bb0a3a234207ac0ef01ae0354037806d00d603d445783a328aa58ac20686a70cb103d607a88f281df23cc07788e10e1e22bc07ac3b30cbe2232077c0ef121e0f7c5c340ef918623cc063806f00d601a400c80ef119a1c4445794070766229444683dd0b1e0f7ca768187014e051c8c980ed0cc237b2077c8c311e61b8c036806b0b0203bc38583a311ee553c1f290450d161a5c47383c90d0503be461845b11e61604037806d115e501c45283df10de03d40778f5081eb23cc461845b0b0201bc03583911d5e03be2c885b31191030614d8d5c817b1a0434383272d2502ee219964e813304040be96f70a91025e1ff81fa8113264465085b313e5021e6e68dcb036a06bc6dc40859062071a033cd010b4633aa005c0ef009e0a8c04080cb260a190c0054063959628c41da8ba6808b30b45ee85791799002e106804f05460a0404080cb260a1c3c315810501c6033406480c5055a1d543b580690c7a02ecbad80850aea2d042b9800b00ce018c23d84d1008a021c0448e8f1cee36b436485e901061e243fe87f70e2e5c342f08e99072a27ba044c47b08e607148498dab1b4a1fec2f48500810f36dc0e28eaa808b134423d82670a9a119484987fb008a13f4442850109fa3bcc25c8dd080c71c3c31580e300c639ec7838dd91e2e153420a8477010613645128d1f163a3b1c97680bd25dd018e387862b0716038c05e80630a9a5c143b487e7010e1364993907c810f3e9423b8a4c80c718ac75b8db31d4e020c23b8a37039e072c74e85dd1cdd01162f185750089002e034804f041a0a8c1408081018a02142ba8b410ae65d6c06680c90016178c022c5d9245615da005c2a3009e0204082800b1f5e1d54786806901964c14062820d050202145a08ead0aea15cc31e870f0716038c06680c9008a135c7d48191133e167486081151dc5011602782a301022d04082800b1d5a1d5478681cd0ed6383c04180630176038c043400b809e0a8c040820d050202145a0876b055a5d6c05d838b020a038c3aa80451b5e375c7098df71c0e018c0e685e92cfa120428087fb0fee41ec408800b138d011602782a3010202145a082ad2eb602ec0828755008a3a8c24084b91cf23ac404480830bd2025c36488530db2240a04bce911eea05bc25c91811c9d0226022804f05460834156808101964c14989865b012e073c04486c91d225a8c7b740978546013c04080cb260a01a4062820d050218f438780cd01921d5420c8e7881130114042804f05461dac040975b020a073c0448ea32d463e1a044c4810972132c60e4045810602142ba804f0546083414082ad0102032c982870f00d218f4bad80bb0716038c3aa8063029e02247888ef51e0a134c36484810972011427f90f501ea1fe40ea8ec50e923bf404c839525da06b40d281828113018c04180850aea013c151876b041a0a0404080cb260a1c3c31e975b01760e2c0718755039a17a4060808915463e7c73180452aba430499c81150eee1dd47738749102202644ff84ce81130a8c027808101c602ec04285e9039a018c04184d3010f20443ba9338810b02ec151804f0102041407182ad0eaa1dac04b8063010a0224043817b1c223dfc7878fb10106073452584d320e20b7417083131ec5021e0448085012e013c151876b041a0a04156808101760e2c08280e30eaa047c6eb8e131bee00040e6967d0d92044442490730ece021c3d6831305ba0d0208fc089010a025c05d82a3009e02040659305041a0a0431e870f0716038c3aa8083023e3904788811109a641cc0e881d51d8a104c77e411f8112021404b8063009e0a8c3b5820d05020ab4040975b01760e2c07181cd0182398c72d8e4f09a612e4022897105ba0b841898e488183)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16d44d04a5b9afe523c52d4b578dee1be45ab4d878a4a11926c0c44106d6052a5bfc58d0a3e03d43b692a8968b16d42d48b44968f16d45a34a95952a2ff415c8b7e938327a42d389c096cb260c2d78b649aff16cc2d5894e9afb16cc0894d7b8762259a4fec5b30b5627f26bcc5ab2be1354e2d994629a9314bc0ce85a09a8f16cc4d04d3d978a161c5cf4d3187622b5a566cad50b5a2b32696c20d0505347e06d94da9a371aac2e38591017d2e1e3128b869a2b1014b9c4d11a22e45d435984a8875b1c2c408872706560eb25f0c52b17c11aae20186ab25e131e62208c789a1f14946734cfb883615ca673c247047200d266fc189207e17d2528ca510b6a252266ec5b1128d331e30386090295328646a846498f3180c22489c698df10a4635c76d23f131762d485b518d9311e0b18c3d83f205fa61cc50f0a0e468a619d29903761a0a613c6a325ed05a60b4849087fb058c1fe83a29843556c1d14c19aaba06125f0c7112c092e662d78bf0970f14ec3774b77aa1a40ba5adc05103092d060c2875503052cfe58e84ca965f163405b45958c0e165258ec50d0a0a0382574c0cd01ba080a573c3db00492b962d889c295c7405ca7a4aa3944a20e2535c0330042094a526c4e51459292e0b683a2949308743424a438306061c0268fde946f05fcb7b8546945b1484b614a258192543a4ffc5210ddd27be4818034938f10a432849b382ea0ea24d8c40301c1239e1fd83fd01c1052e0a588e6935f26444d6c5430a8210f43b649918a4610a43b684450a91255e307895692e3177c0f185a092af1ba4306876d0a850cfe261833f098d04f6280813d02fd243e2da85a7139d23ce0fc81868ea71d4c4794903ad66150a47bd0190be923ce22791a891db1cc43f3c1410fcd234629088d083532fbc2d789a0823304640d448eb84020032473c13b00692386387827711aa22dc15f48db8b6616944f448d586e657f2449c19911251ade35c86b701c1234682a9150919b14bc15f48c997fa48b460148c382be00d245bc24303b5226e59183b31461216e4ca85b5172914a6294874c90932b942d28ae683ab075442489b28833106442d8c18907f2e9c44d883f0fc6226c59183b3118a28c417789950b662e5a177c59105dd22be2c591a8914b0ae49e2489b87be1f8a447c14725811e2e3c589ae911b1abc35880e086772c8c19d8b76910b4a3416c48718d42047a33fc48b0cfd0a6e35087070c160a6cb54486f89d20e5a1cac5c5072907c63648388823f07ec0f8811e90c31ab430584e30e0e0a6a408d6a10e4d1fde40988272a31099e1338995102216ec3fb4853a412090c11b84290a8521262d389ac907f20444ca4831828e4822408c5af1739203615c91ec8ffb077c01a47fb92ee16a459f47f9868a0d2c07047f7932a16a45cd47eb81963faa3f1c7eb174d1f7e2c8820284cf0f6c13347d78942387a3d6c4032c35099e46283df0f5a099c5cf87d704ce14843d687e28faf40840a0901f0aea2e9c2a3842f0fae0524a9587eb0e16136437785f70c32206442a87de8fd72c8c1d88aca8fcf052401f47e589b20ea23f1cb9d0b462e6a3efc7150dee2e623ebcb950b5a2e723e9cae90b5a2b8a3d6c02504cd1e3637486ed0fd50096aec864f028216440fe85490bea015c26092ef00491e2e4db857b13611e2607e80ac80330064524477b8032223a2b9c0190ae5069600c81a48eef00644f7452f803214ba3bac0191459151600c85448ee70064438475980321d623b7c0190edd135600c84d48edb00643c6430b80320c2a3b4c0190f1511be00c846e8eb70064a27441180321042177c01905dd09a600c826882470064091411d803204723a7c01926e51d3600c952e84cb006413247478032500215fc019057d02fe00c80be83d700640f546c98032494a354c0192c8d003600c800c807f006401f469d8032399233ac0191af9194600c95588c57006488445e980324bea2eec01927b9166e00c907e8ae30064354450180324fe227fc01921ad06de00c81b689fb0064abc44f1803254c226cc0192aed135e00c952286ef00641bb44d380324dd2268c019221d133e00c9258868f00641a344b98032479a239c01923dd119e00c917688cb00647eb40e18032038201ac019006910a600c8fc285930b2408f42c3855e1b6210bc0190d42374c10b8429087617441618347203a13c221dc6a10942085c697821d0dc610e619281fa886f4e1ca5580ac8853006406f80cd01ba13c220cc5b30b6226b220ac5f90e0254d2209c53708c10d062d989b684cf099c1a08b9684cf16ec13343d38b622e521dfc367072d0e5600c8e3b0a12171c1a386d90d42166c354438f8dce1bac1b5835f83f64054b1a43418b562e72199c2db2d3e0c94393431987c22652189c8390626029a07dc5090bea2aac07d913910720c4e010822a8547182cb07429b9ff6583a133c267172d0a068fb953e84cf16945cd41f584420e220f8c325043a2b1cb43411fa33e047cb1a41ed805e544a0eac5b50b52306a038c1d50dca01c20eac4a10c0a1a1c1e7920683a310f42228076839f006490381a109420f4c208868522ee143404ec09d098d01e600c8079088a4b1a0e6c0af257e01541fa41cbab66071607e8358836b06bc1e99206835f128403a86850c16455a038c01907b65ba4302807100ea) (ReplayFast.packedGroup 6 0x150c2a48517085e22e41b28b5511be0bbc4f348b987ae28a445c82ee9b3b0f5c4834d8d8df236341d88d3128765adc5654d8d9a620ec456880b912ce2d442c88d878fc6275c217922b0b522caa67fc5910a8606240c2852503f205aa5aac5fb10852d4605c87db19fe02e40a38d8719fe02e441f814703522d544eb842f16a1361e3d8921b2909361622189891406361c2a34cff81720ec4a4a95f0967341248358787271102e61ef80b88a672dcc5e5886b178d02e61d88cff0df250ac5688acb0b0202e469886610e2a2154412865d167102e62c096b7287605042c880b90a910f4e2998d8525a20f4a69ecd3d178933fe67f8d0f9a1e16ac1ef943a9b0b2f142d88bb29a7b50e45d54cff9f7a33fc687c3df2be133fe1d886f902821c544278cff29de0f7ca1588a7159a110c6a08d0f29c933fe40a814119fe0f7caff4cffa43e10bc96783df1a61330e290947493c327842d48cc299df10fc7bb4cc7928a32ae2d98a34994b110427e4ca3a8e63c941128a7a992f25d42da8b24991b16dc5a24c598b5e25d261aca8d17962f1c18a8b7a985713ec05a4b7396f60ae45464b6387be0f5c4c64b5f933616d45d64b45968a59d25aac99b0b5e2f4a5a8d21f0f612d2621482c526112ce65688ad901aa2b724c4d2031216331c6a04985931225f406a898496671bb465245958c0616521cac5bb07291e3e37b878e955b14242654933883e24ca54fc31f1fcd293601895329407148ca9540f18d2e03c2165c02b059501e672b807893d3577c6c249d78b025bba4bdcb31181123e61b395a681ab1c0406a4585953e16142c48aac91df1b943c648e1945a2934255402587ba197401248c18dde43b429e9618804b197c01248b3889e152243dd2b510f5229637685250a46135c1c44889935616d45de40a38146017a22bc58108ad00960128889179616cc452487990f22f2a444c88911de0bba444c889114b0f7c4d348898b5e2fd243cc57b17b51d9665585b3140518362d58bca898b1834a834025804a13141b3870f04ee0e941d481e50eca0f5c90490c90f2305bc15a4765916e1c3c13b88d506ce0e940d5874f0752079426b91b507ae1d920d5c0d103551d962b586588e9b21e461a857b185514d695185270e991316012883f098a14d22b0cca30b5e275a29ac3d70a6a0a2c44485610f221c544268fc70eca2cca444c58119de3ef229ac3d70a6921e62c08587192d14d63c8887918062294444853516a25adc5b948898812051c1778591011a022c1ef8889118223e471e48a5967214d40a38b5f243e10bc4fd8c1090f316042c38fbd124e0bbc64b479599fe16ac65d476597b21e4c5c044c5907e00941458d8d07ae2a744528879098a15841ef8b4c8ac3482c42788290de64f2c34792610ac22a1ca8c83391a060ae43ca44c5a416213c54e8765098a2f242d285b717cd21e654e83d7180622cc29a8878914b2a741eb858711662f24379868f1a7a2dec5469561114922ce54e8bce90f316942db8b628ecb482c4268fc70de622ca29ac6f90e2a213c60884c58f8620549688c52804b099c383853506ce09dc1d283ff10f213142e288b7004a45ec3b2802d011616eca0789108ecb09dc1b383a511c21d943c648518b02161c2dd89cd0b523232012c277111e051c177859123f2022c04885490f1a1d4434584c709de1b2c012883d0dee160442844c58a6a0d9c3838277074a0ffc12c83df116e23544bd917b13a226fc3c285cf13d2022c04880c50a2a13124f4c8b704ee238426b9309006925ee29a897b1cae263e612890892f7051c9048237116e10a447048798a6a0d9c13b951e8a6b0f5c29a48458b4616bc4f445359b3a2d542e288791b4a14d42dd83df108a16cc2d2897e908b2d242d4897a8a6b16ec1ef86f91192263c1b28c590e2a213c2fd89fb0a6a21126d2c88f028e0bbc2c8854901164a843a881830be24b6243cc2670b0233ba012c2ef004a21e42d4891c99df30b446782ee96ab36746778cc91f7a051c5af921f085e0f7c5b28b672dde2d542d7897c9b430e246cfc6ed2a563292677cfbd0e0e332437c8715109e20540a38b5f243e10bc1ef85211cae52143c28ca513fe17dc30c81a8940328046774b5f87be1ec24c1c9830b522d7a6cec5c11b1b1a6c664c3df0fb532961b5814b03be13f25b3cb670b5e261a62dcbbf0b66266a5a6c9870b662d3262cc9a50b662f2229ac5351437286c5df48c99a8e2f12459c561119121b643685af11652e2e1388c5893c733242d789e2940316bc5004993932616bc5c54af58e0e1dda576caed0b622bd254ec14725590d7617e835c938327042da8a9c98b30b1410f4c539b1a2f3a572c5a918a527e64bd857b12f927564ea8c5915c927164fc89d70b6227124fcc5b30b6a316a4ecc9f913b216bc65249f98b5616cc4fc4d9b833e16826ccc095031a37126cbce2b1b76370c75e4d8f8b562f1262bcd8f18ad2d5e37a8b5698af315c4e949d598b22752598cb3107622b626cacbf90b562f3a5a3cd79287525e64bc85af168d318663089dd0b62272a630c5b30b6a31826c9d447287936464ba8d538b662c9a5a5cd53169616bc4bd49478b5e16b44a34d8f8b6651326c6ca8d16f601ec5e44a29876628a26c5c57503b936262da896692f325e42d6898099bb075c12b4a5194a216cc66e4d7f9766)) (q (ReplayFast.packedGroup 6 0x2b9614f829d052e3c6a552cd5b1aaa11d46ab46719ace35b43388d60953b0a5c06bc0d7090611f47a540d781ae3d3a54ccd271a5611d46944a679e6e3d0479e4a559ac611d46b249cb9886272a520cd4f1ab128a624184791d5927e627b84fb18c927d6375842c93bb295c2468a689397310462648358b6620d227ac4f5190d1afe19086be938710d428c8842937748f42164999987e31220eac1d5133227d44e189bb13ba51742d489ca9377318c2d489ba937326e46a049f58b4e16d44f889df28ba27aa4e1cc5d1385274e444885b13a616d44cd945d134521d668d88751b9d27766398c1b28ba31b24e9cbbd175a2e54a2e8bb49373242c22194ef281e015400c96e7014e033407f84af2021243e4878ae5137126764ee85a9193d25762e38e3b0d5602fa4adc95b0b6a169c4ae495b92b616a455249998dee05542d489978b4e26ea4b5c99d175e16a44cb4969933225ac2d28968933316cc5794949929a16944a44987933216a45e04985935616cc5e74281902a20a414092ce91b7236c495cc9b0b52274a43fce5710fe16a449549838a122aaa4bec521198610742d0494f94aa16d44a7497793ea16a466d4975929e16a453347fb86de1e1426c47e3a49e1be63a7865083eb1bd437b8bd681731f8c05c81f508ae261c37c8b4d0b52223c5b047e3817207d422b8b668df307d49d5445783ea0f7c9d541f581721fec6c883df03ea115c3fd8a9888af1fec05c87e308ae25d437c897d0b6627e408989770e2a009442a8825130925f63fd80b9164d115e3f187fb08ae02e433083df1aa6044a4bac3df0fc71fec22b80b928562ca4a1d86f70af61f8c38a88550cc220942b180d50cba2cc23fdc45703ea02e457387fb131a223c5a247fb8172115c0fa8ae70ff62cbc64647fb83ea115c5738591017228a44ba85b50f65115e05c81f508ae1fec6c883df08ad1fee2c8888f153a051c2a4842f07be260c3fd89d716a616a44be4457a76e07d405c845714822a66a1d85a519bd29068108d3d12e9115e0fa80b916521bdc67f859108ae361c4ba4981a0d6029c28585f491730cac39344578b2240840a08b290a92115c3f141f5817229040fa88b91a1e2d2a45cc98d0886242c0fb95f12856091c11c85af085253944ba486d930216a45ae41f7921635049018139028a18aa0fac0b9153207d445c81f683eb2a6405c81f507be2d2a0faca99148202e434d81470df2280c1ef8b6510da340c59981f4953302e45a395f1276e16bc2d18975165640840a087e31652115c90f424b849651a2520c0b912f20f7c4fbd5f10b5a596a45cc69b16791be637b8a27004a2d5a034c069071102e637c88b913ee263405c8bc90b660f7c4d249f798a602e45db85a70b6a16c45f389a52b862f222b0c5610b5616cc4fb498d9216051c6c246f981722ff45a888b915321be46298a41179226342d989a49a8f48cc6024a4191d2051c34d859105de2f642a48a41174610bc1128cab8b02593a629c0b917e62634a5c4bb1a55a2d8a5a8c3dd117126361ef88b981724eaa3e3cd4108865b9c125c24b003102e605c88b90d362ec46558d4716a21f6c1d987c71afa02e445c869b176232ac6a38b510fb60ecc3e380250b66269c4ac898d1346265415c858710d52d466558bb101722d4445c869b06261f6a3e3ca350b82009462987c71869351e1eb88b899570f7c45c42a18b660a8245ccb51017222e465583b112ce34f62d48cdf8b6e2caa655ccdf165e1f6a45cc8b901721be48108d3d0b82158ca1d855b19564fd43f14d3d817240845a34cff99fe50ea698c58d235133feb5b87e2917322e45d88b51017233fc66f83138b1e480428485b704020c4c5554cdf968e1be42c6851f0a8210bc66f4cff96a202e48108a7f168d337eaf88d310fc616244fd4a7f8b1e29fa5a8c0b916a2337c1ef8a9d1b25337e69e8b510172408466c4a33876628ca66cc5b72b8932ae4268fc729f904fe219813e9763012c05c499d8b6a169c4ce4b5196a2521259ccb39175616b45e14b5187be02e481093ff167316ac2d88bb095eb180c57a49099cae24224f9ccd90b5227ca514ccff0fa25b046d28ae7088641042908a290a911e2e4e685810f1529fe0fe920094fb29f42d58a7e94532ce4a0745338eb61b621e9c42f243d02e605c8b5107a6351c6ce83b30a6632ac08945338df202e45a883d31452351c6ce83d7185a009438a885507ba209462d85330b66337c4ca4da7818a03441ac4d9d8b22223c0a383dd0a8653bc2a486ed0a4a110c6ce84650711351e05c8d470762515ca1d4d479a8e4a9a6d2c90b2dce2644b604d8d8d1e4aca6a3c0b916a20f4c2c88cff1a7b0ec46c4965a99ff242c67cc4432d8253dc4c84cdf934e03544d14a2994520f4c33080b90766331a514ca2907a62d4405c8591111e051c1ee8549088636741778b638b22152467f809919bd28a61e988b98cc250aa1e9c3d311722f1405c8d4687a722e46c680b90df20f4c5148b6296e716cc4c64b638bf60ecc37c8bbf179628d40128bc70d1a0c3c5cb43d39172363405c86f907a628a65b185fb1452316a1e9c8b90df22d8c5a88d8d11720f741e94b63909e30b438a43d38bf620544148619085e0f5c1e98b7319f25aaa514c6f90a32118c2d98b6287a720541e98d3c943754ec50d48b99b1a2d4437c8591028e) (q (ReplayFast.packedGroup 6 0x13605c80d101a61b02022c79307ae0da405c83df0cba278c022804d04e2112c1ef83d7113e12f63c28834809b107444f8451003a0144acf81f9009a05ac2f78184809b16dc115404593c60f5c1b480b907be0114026827187121bb41b680f3acfe20d2026c04513c60da405c83dd07be01340a1801309922162026c4c310b101164f1836901720f741ef8091097a1e1c0228389009a136c082851300fa310c27e404d8172132c42c404587be12f404889e30f260f5c1b480b92426178c204838502de01340bc8b6b02f6136c08281370a264ddc29a88350f0a00d413882b3008a03ca5b5c17b0be912f6048879313c60f5c1b480b9242610241ef8b6b071230f425e805f09fa1c34621c49d106930f654e8baba00e16dc7fd4b6b8122278c1eb836901720f741ef8385026e050c3a7870d106a1e1401a8271043e56dc15a470d8172216229ac70d0a6a4b9a5b3d4a90995278e3c9814707121bb48fc4993828e01a2294c8a50a8d09d613a800b01c205760ae8c3c86d30f5c3c9865d13c60da41c182372316090c29483dd13260f7c1c38761132612841504485890a11dc6b84761907e03ac7fd8409089632ec26d851321ca04142f6818886d30f5c3c9860b23160f743b083890dda1b9c1b680bd16d60da424d807d2b3e07e4100888d01c22d9c15147618cba278c1eb8793107e182c8c585e308120f741ef80eb16d6097444f8137028600d43b0827118860ad43c3816f02f205ec96384cb023213c407985c300892dae4f18a6787be364a520c433086a2eaa4f1c79323160bba4c9c60b062249a43434793948202e41ef806107ba299c1228a4107ae08dc05c8ceb184a090c1c3822107be00642178b7f1aa61f143e4881710d2187c4c989e316d61e4c6864d53817226a42d78ab9171a34145b4807b19f9353e05c94a695772e3c15c8aba9a931144371825c9a834b1c4e84a4194ce33ac5208d3d848a198a551c4a11a9256ec5514a418706090c11b83d707ba29043058cf30942175a675cceb01720f7ca434ceb87ba299c12283df048608dc1c383d719d634d44df8d3799aa151a69ac44f2cf213fc3088d2899d709141218237070e0f5c1ef918b0c1626fc00c967909fe1a1c188900a94cf34d41c48a67184a367c67580b907be0182675c3df07ba299c6128d350712367c1eb86e70dda1bac67580bc96cf56cc5b34d3587be33d60a387da99d712844e84c9d81720182621d4a906b2042c2654481a84612047c4847b1f0d120623b84811f1d19ee0a9867b011e0a52533c3df18e2310c1c4836d06d61bac37386ed07ae0f741ef80bd193a32dc4df86631ff60a8c358854709fe01445338fe718ca05ac0bf4cb78cba0fd43cc8cdb18820144658d5b3056932761ef8c4307121bb494e89be98870f7c0a389be93eb037c06688ff06b2085415a46c18d8227d2296ccbd0b4a33aa0cdc19b0a5a129c2d049f5811e102449d88a3117e24fc49e9213246911f67c98f9708fa35da44bc5f90c5e48c430d4795846616ac44b8cf518861e52119cc9d196232da116c6ed13e900161168005046534ce12283f49a57184412ec25d17ad34a626680df1881306e06580cd0d8519ee35d81530cf6034460d4d1d8c22323266fc32106b132fe288909100fe062265dc2b1153932d615880ec993b32fc65a8cba98bf01fc1c6c201030d03ce76d8f011d3e3dc41c680f2930f317c66f8cac81d703ac2d98d1c906b20d464e85a913b50a8615089869a4f484c2c38d1daac22f3a687c6e3191933fe297967e99e71a1c45d868099bf10c421a8c7c98bf10cc21a8c5e89f33edc27c4cdb87ea13fc05e42bb86360aea629c0db0192314a66ac6e91abe10a2661cd5f03d60a52653cf2f1c063d1c7b892a520d926ee7ca8d7508fa3e42256c4ad1375327e9708a2c98e302e4a4349278b5231c21b4c36909fa09744934c9b88da469422a80df14913236ac2868098e713fcac280c298db00c461f4c6581b603241ac4c639aea11e47c84c5d81b6032416993db0d060a248e182b498a70d64b6e4c4d8d063f4c15a49278dd62f5c27e491b923615ec4934c498f0a38cc01a4c438d2633ca620c2d311fd30fe253967e986354fca598672896f1bec25b4c1b8c220a5410986c297af127c3434baf8112340c2b045eb89f617aa3a9c58b115e106c3a94a41a31614a2338c67114812d9e32482b496cb347414b8d9696a715743774087810e347254ecb53153a11e42418f8e96a73e246b7847d1f0d14a630585288003348c68e84791b8200045a981b11c6114a6653852900692d8697b84cc96bb120c23e8f7496a738fc23c8e409253182c4944b51865e03825a6c09f0a2913e66258c1f09f230ea5a5c0cd10710a4634f82a2810f021c1488d96953b35c423a8d7294cf190c15a4a299a6628a469b8d349397035c1498a9d1aca35a423a8d629333272c4cc490187ea13fc8ba48ff800e1a0a47ecffb0c8247f245dc32705a50a5634186850122054a060c0c1263e353414a8f2881833cfc0608f1e913f016c2284873920223f445d889f10e622f447f40e781ce417a338c293052e19c2520ca41053e299a5a2cb4505260a5c6b54b459aba0a7c79f438d968a0e441c68e9e968b3a1c7a3442da4de10b2552cc3119aa4f2465c40d781ae2a9259eca0b0b6632e2579c6010d1a1cca4cfc0df133d) (ReplayFast.packedGroup 6 0x13a44c283b713464efc3db94c10bf21a4c1f687dd270618c23a1c9fd0fc11c361b483670e16198c13b80250d5a547c33dc60b219902be4ce85b3015d166e2d98bc48a6b30d45e444e996e62dea241d215032a120613995e2835f128411b8cf3116e0d9c098852f02be57b4b4381ae86d30f7c05c836908ee0da415085bb008111de1778147011e024471b91f886d30f7c1b444559fa65b4a1b4c7db07be02e41eb8041290a0da43568e2910c224a44a18b3286d352140a3869b097a280c6128b571f7a10bc59981a907120884b2742a39ff60a8a08fc6a10e12172c08f4307856e062c22f42e5a5c25b1215dd57f11f50acead092672475074e0a989fe80db34fc99b848300d90586302821f120104860cc8152815f16944f8406988aa45343404045acc21ef2020c0450cc201140b083df07ba01a4057878700fa01fc02080478a12132cb008838808302bc15982ab05620f741ef878700820f5c022806902c203ac41f86c708120a2c22581210172261c15d8dff1e563d0c7b68e55040e0c241728047267e2582090c069089602bc15982b100fe01f41ee83df008a058429a80410e260f5c075883f0ab2048436881d307121bac1b5836d1abe0c163408035094e0a820e9c385026e0a54047815316121a02090c4090db21204352817b07121bb4375836d2d26330c2de82a0815f01140b0853500821c4c1eb83df07ba01a4075883f081202bc28481d306d2048436c957f10724f5420e86c508a20cac12194b6824301a402281610a6a010438983d7081220fc1ef83dd01d602bc1b481210a120abc1a48351071220e41b681232b3d074e1ee83d70ab22a7409086c104860e0c0794121870a0d5a057c3df00d21c341ef83d708120f74022806902c203ac41f85350896156406c85ed153901061ef83d708120f7402281610b860c1c03480eb0a6a163c057878700fa112c41f828b05620aac1598041017216dc4c38dff1e563db417289630b522ad2020c7870896163c41f840906f6156424086d102420e248e085b72326329c23b8dff1e563db476c8e5505ca0102090c44b107e163c20484810f0e152c09b85b702de05e4917829503a6329c0478473060a11dc6ff8f431eda3e1c7c680e9024111de41f8409130e11dc2c38e011e5a3dbc49582e5027e2a2a183c58f062638ec28485f501cb08042df81eb0a6502be41f86c70516112c05780d90ab213a405c93a7130e00cc0168dff1ade0b643ad85c901ca3d747b68743060e0b8484742bb82f605e4900898708964ddc6ff8f8b24fa27942bc89da82c301a41ef8c9d07ae0f7c1ee804500d20aec33080eb107e19ec204865f0ab21b0411b8243070603ccb068cbb0026132424f8035056203642c981610a56560409487eb0b351b061c486ed0dce1bac1b5836d04ba357c05e8035093601f462e875b056a3f04ae482888577011433083df00d2327403483d705760f741ef878702860e1433d80f31a810aee02286610a6a0f5c1ef83dd008a01a41c380eb028604dc1c2867b081220fc64e855901e60364b0682bb0b2519ee03483df137d156622a8c9b0066347215dc1530ab22a7436886d7189901a60228069057618e671d82ee857701a40a383d707be18e415d82b107110aee20486eb1b3e357c05c9213057518e602281470cc201a425e844514064aa41ee83df0a6a1c4c31c88a51b3e0e24377823709ae185455185d68c734a8418d817e8a6b197c02244bdac1a14a2034c045028e198495483dd07be0f5c034875122be59e445282ef0a8631c432f871303e21bac1c18c7309b6014425e817e89b72ba494244bd98ba05aa034c1470a5201a42a480c5019e4a843ef8485856205fa1b4c5092d56115454e40af8f124e1c05786d9153a00848d243598d5234a4309867a836356cc1ac415d9fce0ad2022c045107d036606c848518c503ce8bd8d4908950116022824506d103667c38d6f08fe3e2a026d58327110116022879307ae10241ee83df02ba036405c804d0d76153c909866303620e2437686e706d60db44428f5f08da03cc3c38051056613f427f8ddf087e59fc4ad40f38d76153c25e80f288db112465241b18d76153c1ee83df07ae016c177846d0f0e05e47028f0326ee3b740d889a888fb05e4a6b8b6a88db1aec2a78d77097a11b47f08f9308fe17b47cc446d88fa106c2368b4b089912f622a94d708f903661ee83d706d2181406c83890dda1b9c1b5836d196d03661b48605008a03648fe847989da133206cc05b070a0da406c80450f260f741eb841d089a12ec24d84a108f205e45b544798c0a11e425e8683042a0b3415a8c6509a23f9c2fa858f037d12f63ab800704da087a23cc6050f3232c46204369808a198a06cc04501b2198c6af82758892110427e8271828e0e220aec04507ae10241ef899302ba02e435d854f24263e3433186290dd6181c1c482711f26582442c427188f211dc6bb817b1f3105760228d330cc5011641f836901720f7c1eb8045048a090c138870d02ba12f4228415d87be0f741b4804504e21c341218023008a1e4c1eb83690172484c20485352292011411b83d707ba1e4c1b4804d04860f7c12282710d8214bc20480b9242614d426d957b07060e1c2db87610f0a142c26b8275055e18e4197815d09e11b0605c88348a6b2eac65d427187ae0f743c9836905de)))) (q (q (ReplayFast.packedGroup 6 0x171c2dd821d017e00b430a93de843b1c2c0b883a70bda1c9412e41298b2603b43688b7725e20e6c0c340f98da21b02079c0f3048608dc10e802501620f7c094878907ae051c25e81d3054a1f7c35280f90fc21aa46af40f982be2354af780f88fbf0b0c7ed8c8d0d0a405400747898252087405880f3004a0f5c1218237054a0e1c29546a98356003a295c83f0fc2057c46a80f907461b8c71c81e1246e114e0f58682825302c410e812901e6090c11b802508a60f5c0a38d37089e59e427f8d1c82530d9c90a819502ce1f7c13981370a5604a41eb940488a708741ef80f3048608dc01283d70f12114c2ac82b10d161b4420c80ed0c6315d43184453a26e114c3548d1c8f1302c40798243054a1e2414a86830dc623523c4c0b101e6090c1eb82a507be087411b808f24d2405406d80df0746057c3c485e090ff1e1c26347d986ce0ea486d87d890d71b4c34146c181da106212ec2a90db103ce058920906ce0f7c1eb821d004a22dc0a3813706461f7c360883f02a61f8412e826f043e03cc28489d081e703cc9f88451098503ce36c94a901e6132a41fc02d08a258323f0c15304ba00d23efc8b706ce48540ca81ab04de054c3ba46c1843a0f5c01280b106ce48241ef88b7026e0c8c360802b006609bc30996530d021ef635187908d8308741eb802501620d9c90483df116e051c09b8369052a0c8c3604791837e178423395548d831a8c34586d1137e17846c58631a08631821b4cfd3202a56c43c883a2864724540a987650dca5b0c25384a5006a09bc10f82cd2bc60e8c0b781630eb60ad2182c035094e104210ec02501620d9c1eb870b0d561a846e981fb080a087411b8243058604ec2398b1d07be59e41c38019137d087601280b10297482438581fb1ba61a8435583d706ce22dc0a38137052a04ec7e99687043a00cca8f83050a61030e350832310e21b6437195b12c6902c601280410172374c350814b01620f5c0a388a5071e0f7c1c482430586151c1b485291fb6030a1b4c2431ba610ecb3c87888297009402080b91ba61a8438485d30b9617541eb875b10e21b641ef89432326052c15884d7070e56020a5c0410d42471c2ea8407064a58d430986e90ba6172c38488711286374c3ad93a706b60ad4360814b225d02c6058802501720f5c1afc0410d420b0c11b83df06be0da429488710dc658d493480db0562464c9c445298a12141425996350dc65b440fd44b3a4d2036c2ec4369846e10ec1b484a71a390da62dd86a10586374c26b81370b9e32fa1afc6a105860d7c1b4887106461b8c68e9635094649a406d8ffc86d314242c9432390e20c8c687435f8b76164a058c025008202e435083d707be0d7c058801f005e00cc1b58613052a0e243408fd3059a0c14b2980f313a2260455643059ba612942e8875b0fe20382058c3df07ae01046e986a101620e240a1813702a60c121afc3df07ae1a840a5801f005e00cc1b58613052a0e243408fd302f60ad4a5486d70b2612cc26585bb2ca5052e1eb86a101620e240a1817b026e0a547e994b705a502c637386eb06bd00961b48367004a052c05841318c2a4b52058c369004a0f7c058857506ce22dc0a38389044208dc34d85490a8610bc37286e90a4a229427f808f0d0e04c40d583a504b621fc3a085752442187c4098529103e17e431888830b5226642c0891c8263099c2c088ce804b02c41b48663004a09dc387860b0e8a0d9c1d2945303ca22dca8f87bd03561f6426b8131236a19647f1888c8fb30d9c1d2920907ae432427447bd8c1609dc38786ad27da46d423585c50aed1ee63c2861525a51e4e63295b72192003c10f476186ce04dc3b0838888071c2c20190bc8f1308dc2978c3f09ad1d963bb826f2ade087a3b0c15f11aa002c0c2470d922e15ec49144e98f220ea209dc153006a4b9434086870d6a0b4a058c36906ce02c409d814b8e1e009430586ef028e462c452413b87ae02c409d84e9029608841ef869b0e821c54427881509020bbc3d8448190fe48cc294435999aa0f7c1b381471a6e0d640af912d034e036c0f095ed1881052e274823704420da405883df06ce052c38686f10e2a213c40a8147111e487c217861f14022ffc5fd8a9510d5052e05885211cae13a4121823702760da41ef836718da052c3b084a1240e33cc8e586e3075212041d347619a6a34da0e9ce570a4231b401a869b08ee2a8cb3c413b87ae0da4058813b09d208dc12181d283e3229400c86ef202e07c2386c52113fe1d5ca1696c283a708841ef870b06ce051c3ab870d03a51d5e72b89ff243e405c364470d90fe589c294c8810b5224b209dc13b09d2090c11b836901620f7c1b3814708ee263c0e9c70b08520064364815f225a0e9c20281a6827713a41b4870b0162395c1b3824303a604ec29483df0a4231b40d7844e89d30da441880b083a7395c0e940b187be02c2241c7151a06213c40a923319c6169465743ed911a1a0a1dfc5f719e502c61eb836906ce1c34058870f04ee4faca2980252a3e06acac881e50c162234206865901be0efa058c70d06d20e2c145837b09061d0438a884f102a02c43b28bcb0b66281c9968435136902c646487410e2a2154412884f102a0fb42d985b5130a0edc62d8bc70f7253042fc8693265a1f64024930f061e02c21f6c7410e2a21347e38855104a) (q (ReplayFast.packedGroup 6 0x45c0ed862a807301a40128245008e262401c800506ce0f7c1eb920900b610fc09b80e30cc210fc02d82a101361ba4b05862a81c7059c18584188137016c15080e30aee1d3443c809b0dca1d9494f870d09de5342071c12b085e0a843a0805b0e2a213c40087db0136145c372853911961d9204dc05b2c165b0c01a847d04de1e4c15a4069804a09140238005241201a431494f72c1a181c45b81370069014ea0780530026029c26180cd27ed01a60128661004a091400292090072011c1eb83670e16225409b843f00b6262403486210e161bbc29885bb184a57a401a4069848a482409b819504de00d42e08c24808f00e40128005048a0d9c1ef83d72412011c03486610c5253dc37486e30c0e22dc09b80350fb21cd410980c50356582c1558513074e21cc0b880ec80d30094122800507ae48241b383df028e04dc02d91ad29f21b9427f967f009b26f4487404780720094122800524120d9c1eb870b0806011c3308629102210140de842b116e051c09b89110c55011e002870b004a0914904836700b643b40a3844c80730094122800524120d9c1ef83d72dd234cc302866100b600e44c4843f00861c2c38881370fc209bc10f804702de0e8c0f491fa808f0b3413789f5056a1b0c0d88d2f037d010e02d86ef2aba1f84137951f09d2087c29881b105e6042c8184039848a4824699805b07ae051c09b94f906d22402002c3d707be009405c96e91a66011c21f844709fa09144c4860500820dec90b81370fc201342e594190ba604642ab85c1000a01fc15581610baa0b3407040058172111cb7487e1040a12c430280690cde185c145811d1f8209b4154911722ea12ec25f800502da05940868150800b152c0c3812301c604a40028043007235346908584808755a46f14005800a1dfc3c18781215e1d2c39e924902ba0b8c021809a82bb37e46928df7007a0af2094c1292ad23c8a094c0050efe1e043af873d02524d242e48d60825336f43908da8823b19840b082cd0ace04a201cd1dd0072172439d873d0ebe1d2404d839d05c21c8476540058462001401e8d20809b02e40128d33008e111cb74843f09fa485c09b87e1048a26243028661008204740ae86830d0234bc7e082cd097609d40b6816f009909d609481790bea27420aec0b90c0a0574250871f0161057635986b50cc25ba48ba8fc102ba032403f816b0251057641c80e10b8e1452094c15d030d04760128047048a2624020859301f316ec150404787ae011a058d0ed26b5011e01280b90c0a091469996e90082011c38480b101f2360429e941881f3016c30296e929f2403408e8cda81631c241c486ed0b9602f42e992f6808f009412280b91a665ba413a8025048a02e4699804129f24034023838900b6240427f82d30d6a47f2023c0b9004a091469994f90f32403433086050dda1b9c66d805b00a2314c15a816b2b663f9c0bf4025804a197c1eb80470d360f7c05840f3803620fa058c04701620654139841901620d9c07980f9008e065413787b9116e1c4401285d30baa4b9c8bd883f04e62c742614047804a03e40588047025218e42ba83df06ce051c904854310a61b9418d818900160e940d582670b0216244904129804a03e402386390162011c1ef80f901e600940a39209044204a43a0839f1cae1c54427881509010e7e0a39209046e280c45b83df06ce10a426b815f225a112c286839e88970b0cabf839fa75e1212094c147140603cc0589209046e185425e88b707be0d9c38581f10dde1d5c046808b063614ec43e887a808f009407c80b1025215d42bb920103fa080445b80a7008d0aee2e385708253009407c80f301620d9c1ef88b70252055412ec1d5008e08761a882ba83ab029c07e82ba82ab142438585c522f6130c97285bb095d04a605883df116e03e40798367004a04a43a08715175e213c2b089d10112088441485fb241204dc624826f0fb21b9437196c30cee087a094c593116e0f7c1b3870b0ec204a4427881510ee15844e880891c5a1e142e78221006a482413784e907520e940f2875a82531c5481986f7199616ac64840f981f21a6c09480b101f215d445b81470a86148c459412982521d0405880f9028e482411080f307be1c54427881502aa223c24082ee82ab31d46818c76825302c407c83df01e60d9c0a392090e1608dc3ab802510ea02c407c80f306ce051c904870b046e22dc48481f081f302c412e83df02aa03cc094957b048608dc0588025054a0abc1588387137e075422583670906122c048942d284a4f543bb821d0aea06240c280f904020e7c19791328907120c372967f0b7a057c1d1817f030a17cc394448386ce0e9446a81ab19fd0556058815504bb0d9c09482a52a3d05561ef826702aa21442bb415581e604a412e8221137e120c37b86f502aa169464844838906236a12ec5bb137d04a609480b104ba1c443ec82730833578c90a425d81e604a41ef89bf04ba07560ea8c230832161c2d4878a83ab1d044e281d528c21c5212ec3df04ba10642c38581139a16d4628425d804a02c49048137116e04a41b383df01e60874245967f0dca1ba443b8764843b27144ea93bb18c104a61ef81290b8226fa094c02501620d9c079920907be1c2c13d8267089604a41d484e902e205bc36b80ec82531c2c13d826708961aac13782ab0252) (ReplayFast.packedGroup 6 0x108623b8421294d11de002866d002a1c1c2e2860308ee54241ad865908d6051ca774477802a16ec2e283f70842001435c8591131a051c2e385490caa160c100815d01c110ae15c818d1da1108605c83f7802a1c1c151836927b50a8e00a86ad0e0e0a8c1c7c0050cd90a8e15191fc870b251c4a7401587ba00521b5c51b0a32277a085c10b16b21c045b6410b8e061c146684015802a0e141b5810b0dda353c3c2960b16663272085c5bb06d602e441a801506d602e41c281470dce1bb42a185ef02150e161618c7106d700541b58005071e19921b5c015070a0e0c1b5439fa43626e21b5c36d06d61bac37680050c52111c21f84ff09fa084c335808d019e38ec2d085d8870b00541c182c3002a0e1464e80b90dd618a42368e5702b90e16002838f0cd5005600a83850fb500560a38014870b00542dd814705410d662d1894c864729844a58a6314a636645154295929216a42d98a58802b005412141f1800a07c2012c76b2272062200ac389002a030c1918c9d0d4218140128d2f05290c8e1c4898d12d6189c90f42ef8b5a321a00ac2430712001412680c305860bbc19185bb002a08aa191c031083a2ab43b591392b3d0bbe31396aa858716ec4b540158c0a005215ec6a1233e1a043718368852b1a84302911723fa0a5425280cb0a22572a14ad2691f920b4a13dca6d0b5e254a12ec0db05a5090e0028668846f29a42d28a5c83e354a490f41d3894248a20d7c84513e5010636c909924d6132c02e8294804b1a8411e8605222e010401284b2829753bc53540c3800a19aa020c0c3002b14a4b1a95cb24d100161ef80052932005402083670e1e09dc1d2814b116e23542dd87d9035608dc29787e28297052c00283df106901061ef8041000a052c0b2c5bb1069052e00288f505dd04a66b48b5d14a900561eb8014808713c4263401587be06bc0b2814b0086005400281d300c20f74094814304b9074e3308042835f05940a581290086005402083dd000a4824330824304ba01820b2c165070e05940a58043002a01041b38005026e050c191883482cb052c0948043002a01041ee92090cc208dc12182a50a55052e0a58043002a01040948639073e395c23e414b828e04a40a5801500820f7490484bd046e090c0e9800508ee529a098d5c1189d010e09883870cc6005402081650262001402183dd06ce04a40d78785026e050c0f88035048b221c2d9891883e309bc3048793043e0ad412c82bc835f120c0b2c1470261052e1228988826300540208d3d2411010e33180150262051c094804106ce0f7400282451a661814b74843f00861b941fb88348263005402083dd0252482411b8131094233cc37486e32c1606ba098c483002a01049048243048a08dc09483dd097a074c00a8041241208dc12183dd06b100561ee8014822f1a846e98b1d0a650056098811706ce1c2c09484a3028e00543c285cf070e121409b814300a620fc3ad803504de13a200ac4a3022e1c2c09881290296051c1b38895090a04dc0a183870029014e3858d14802b1c2c1b3883f22f6014c01a92e5002a0cfa029c03304de014c10f414b86ce100c38581fb080a09ec0a54131822e0d9c201870b0252128c9048661046e090c0f881650baa09ec5718421005a04c441f427b8d42374c58e82c283e310ec3c287570c2a20fc3bb4165822e482412184a30cc21c2c1b38129007205940f883850b2645ec133827b196a004ca0792e509910e161b38155025107c6330870b06ce0014133827b070a07c40458925110e24e418d862c82cb1a840b243858c7204a208bc005022e1704030869b022d042e1b5810b1b3d045e1c2811708550e1609484a3131a051c1c2843b1cae367c1c482372af61d5c29e850d0a0a174458e85710eb61c8c152832e8a7b1c7c1614385800a045ca5341658a520b0a08bc129094616ec71d866105de142408b83850b8e17143ad86d90d421c7ca8a833e822f38ec1778165022e5aac5568787045600c401094672b3d045e71d866105de142408b8031083a131c3c3863b2b3d045e115857e8217042c08b44218eea00d43f0942d0842008a26bc0b10c51128e2428662891f051c1c486ed1b3e47e46124485825200144c684850b760182242c129131a120e0028834890313c4555447d800a529a225c6eb09fa10e62238628885700140304369813610e40de435f9562169455a412987be0f5c09442f3a9f65b0a171c45b112d0af60b783a2850f3254659845b185109d660f85b5136d07c61b39209046e091412181f0846309bc1398c4083831b9437186292d8653e427f41bda32207ea094c0050252051c42c41b18b8e17143ad80e10a1e244a0d3cabb1a1104a60028129034e06c442c80458a42011490f41b1848a485c37686eb06da18a4b30967e834f001442c812907ba00140ae82ef290d04a6094800510b105961ee838f06be0e22094c4770251058634386810d6a49a20aec93b110e22fc451890d117a24ba094c005290d0476688841d22e9046606494e0822f4a84b7a8887117e368c45a410b8512123c45c40e383820a1c2fa409b9faa096439340698042007c35a86b305a612a434340478d061a1430884a88073078c0d3400587ba0012012c4a30d661a02002c0250cba0094122800506ce48241eb804700d200e4314960d0dc61f6413995e3074e))) (q (ReplayFast.packedGroup 6 0x9c44c240c182aa48240ed8137008a086400286290cd6013419e95cb03820c8c0608195242a4a641f2964d222d030600286290cd60cf418d82710b262744250887f01810c8e022800506b6578c0b8904307461a2c94c9116838305540028045043219ac314920903b604dc026833d2b9609c402281c106b61d0a0e0c04502e24ddcaf18107240e02ba026c15504e20d9c46081c1009902b6056957f086d030669780750da64a64060431b82aa011418d86290433182430380052412076c09b845504321aa218dc3d701860c6c2178155008a09c4191920903b610642ba8427087e10ac2bb850924020e5c0ee816d0a221cfa215c1db000a059c90a830b2b22556cb7b8186884f09c40028a50883304ac002920b109e20045288a5b062628d42d985390a32252a18dc00504e219ac19183d70c0a09c40aa80050636111c19e92092b960e5c905884d052a3f1c9074397808a15d41ad84190aed0d6e90089810402048c263433d89761b448fe4323808a001452f85b312a90c6e0aa860504e253e46468c5524110a468fe822b0db256a497b427190620552115c6d11fb647f20aac155131204ea0aed6e90171055601c88590072026c4479486821356c441b40399b2604243768005028e47e401c414b9ff60a4209dc005022616cc05f410984e2364a076d11723fa0b4c06f92f6817f28d41d98b26809f0d6c522404587be0f5c00a814b008a013c1ee819504fa0d9c262865b0b82174c0b3869b000a02fc895863d03ae155cac540bf8d4e196c002920903b60c6c22a405d8a1a0cfa027c005002a011434d836702ce1c2c248404587ba052c09d86a70cb60054355836700a61c2c002815514d601142e785bb0856099c9ec846b0b262c04129801b0286013c0708189021203b2022c00502960054355836700a6123c0a5813b000a196c0aa8a6b002a1aac93493db04560d9c02981ff03461a9c38585c502ba14c425e801b0286013c02a805d01c20cf4556820128a602fc32282670002053c2ba8427008a0014191415d8d560d9c029800502b905560a5813b0d4e196c00a870b06ce001490481db028e04dc0aa85cf0b760e5c58088cd06370314adc883f2a6d05560a5813b0cb600541b3870b000a0c6c904814703b6014c355848f02aa013218dc60b05221924259413b87ba04ea0aecd1b028e006c240413b848600540a586ab0e160d9c002815d1a5a0e9446a813b091a12b41c3801506ce1c2c126823d09fa0c6c00295b90296189cb0681890e4a2172256c0150e160d9c1d481710b262e1c90f448d827600541b3814b000a1aac029848e890b1b44076413b82ba0e1c00a83670296057438586ab00a6121409d80bf0b7612e48b6413b8b7600543858367000a052c355815d1a5a0ea40bb89b30aea12142e2814f047a093446a8053034604ec274848d2b724264232862b23c61324256851710b20c8e251852716ca0c8c50c4527932e277a251c6f70ca5123638583670b8a0e940298ffd094512160ae846d8b22189c2a4415d82ba005467a920882bb00540ae85bb0a51057600a836700a64824917814703b6052c355870b000a0ea40b8816d02de02fc2dd895d01c617d404780911ba656e48d6815d0da221cc2468aa1154a1604338832282970e3c00a83670186052c2e0869b249a149c4e8414b87ba001433680150e16030c242814b085616ec1b3924d04d230944df442b800a051c2cb846d243d052e1ee84850296002c00a80c30c860e1c19ed2f1067a06140bf85ef0855052e0a583870909052e24280c3002a0d9c002814b0a5600ac00d84b9249a4c4a295c0050cda030c00a83670e160e9446a848508ca46d439293f28297001424280c3029600ac00d918b26262634483414b800a0054242814b0e1632843364485802a0d9c06181db2412051c09b83dd071e1c2c926860309ae18a424291ad0b762254612866715e9124624885270b822742294d209028e1c2c0028529067a1c9c0dd81ed207514a61b38005143e12440f6959c8a23034413c84548433086431580d1050513f6315877689d31894058413badd204ea240d31300563b7c2c89529004a1202271cfd505ae096406d899e897b00148ad42fd85fa028433a44b9805200b429844b589e2010c25c85f489671a9c43793ec89471c9436c448f823217641a980d30ce912360608def1116285450b8a1308e612d2242c59909c50a364b78d57051a359200ac3d70029120e35087070cf50d6e1ad8c1288fb31f4670848d1a1111de24d80e088ab04dc0a1803488631fdc716442b95d23fca210c43108b6381a1fbcbbb181e12345f54211842246e21e2c6b50d6603821aec36507890a8e02a835c802b0f7c00a85cb05450dae4d485b517750d6e19b8a9a85471ec42e0801587ba005204dc7f50b6a249a022c36b139a14744e7403992f20ecc1c24015808a0054383803906d24f6c05c80610e0e0da49ed80b902c900e602280390546327201cc005002a16ec383835b013602e41aa8039148a304c54d833713522e14607842b17d50d6e383860b0d5a115433688fd0cb101161fb8421002a40f4b7a865b03d21c1c002840701be0d6c2ec8597028e3684022435b802a108481e81e9080e037c1ad86a70e0e051c3c691f888430fdc00a8707000a10840a3921f08da165c247804488db395c301846d13fd) (q (ReplayFast.packedGroup 6 0x1514a5140ef83ea1c5442a8825109e20a40778232823b10bc24a832300d2038c81081f501da0f6c573871510aa21343f48fc7023a03bc5da8bb927c21202077c1f50b5a2fe45fa8bf101de2e72266c5ad0fa62c2c586956315f904760a094ef08925ba426c86050e16100c37784e904de047224ac06901c60134573955714750c8e026806901c605040768ae7007651a438584cd0a8a1984a508a3a80d30c8c03480ed185a149ca78432381c60f8459c856100d203b4293821300d20fd42ab81f50e2a2154412884f105215fc119c1f5092a0c8a034c0e307c201a407180ed0ac22ce41198c2d03fa15a2119c21303fa15a40fa81fd0ad208ca2bfc5b10a6908ce2bf85b10466410c5e7457f8e2a21544128323177a31145db4569a9f2163c0b3965903060144b0c802d19f5158659c80e30076084e2dd95c480d32ce42ab806901da038c2b085570c0a084a2b0c4cd0075155e1ed80e28a8b11042248e5709b2293431589fe8a63006c280961289d31c2c27483a4899b181438586ab086e1a840fd868107fe2b1cb904495976e2de4545831517690c8e6338c8919063074a2e8c7e81df1a4c07742319772169c5f442138cd653e480682311882037cad982130999038e071948484f31c2c1b783ff2de64e741d383230c8d038e6c9859104f2038c2984327947e0ed456c40e384f2038c07684950b8e16ec193449581da364c948849510b616045af449581c603b413c8d93252207d438a8855104a22244e993e3208509e66c996e907ea11042248c6f01da1364071866b009a181424a82c707c5038ea428d93009a164413c80e30a6312344b543ad914e0ed444840e381c60f8a13cc0ed1b2615144b58449088214c472b85bb04f10c8e1b78322864f1c2c1b783ff25e20eb4408815f064e22821c6c8090a810c8e290940d13fe534c27e8607089214ca13cc44908820e3463794fb0c56198419182788a8b18a437492048a671db490f438d834225f213cc36f0b2214844be89ff0b72366c1e7821f04f20e841c692d688af163422b45298a3e16342a244818902305224ac26f0fdd0b1e137849481c70fd422084492dd231bc2c882c70a5214cc07192c08a6718143438c27222d14c6b748c6f0b220b4488b86d1084e17d2295d55315b914a688b86d30605149e14886288a23059c2c78184823b1814b7482d30eee0472274d157097113161da8a7a89732b1c34044b3991e15ecacb44adabba163c15596ae851b25bc1468d4a892355ac2a0448dad8a4884915841d11c1115e28f875d2b420e5e220854085b3180c63c821b04b10b5e2ab85f484b30dc4333421b8e1e096480982d905ae3f54442821b01be2c04b6c85690f190c8e81f832286f3100c408429182ce163c2ca40ed81da0f841cb80ed08ae0a44076804d254e2b9c1ed837900d316ec034448198162ef45d4956317bd0de61fa83db0c0a19741bc900d29f2310406f95b312a2084e10984fe852303b41f0845707ea00ec2dd8290886f1a8488b43798c0a3f043cc826d11fd084e02882b481db0134a1580b90cba19841fa82130886181402680ed07a20cf625084791a5d03b605c860507ea084c21f80ed2786110cb74804d07a204962508d2f00ea0b1c01a852f0b42049458f433b90661722109c0ed0096084c616833a84270134a1580b907ea110430280ed27820cec2ba833d2dd20134330865d0e26084c5b0922113fe55741bc42138aea037c47f82c70852084caae854286f314841ec83792cfe0b1c47184a518363f943cd433b809a50ac026833d0cc2197419d442b8ba21fe219ec04d067a16ec4fb433d809a0cf4b2d40ed809a03b432e942a884f07e410081ea81db03b4330804d254d106636b95b311ed0a4633086a1052107660c4818503b205aa18dd6f70202060a076c0ed009a02e41fa96e9063610fc22382708637364c076804d01720fd4b748441089209c61bb83e281db02e4302827101da0c6c1ad82a08637364c076c27116de03b402680b907ea18149018b310ac6156c349841906361794af84419acb61c4c4ff833d8b4e1cb218dc5b70b7e2d82138c27101da55a42e08c2c84e303b402680b907ea181490184410892538c7de96e90b760c6c1f140ed817218140268271067a0f44076835b894234bc2668c1b09c220e219ec27101721814026835b083219ac1e8833d094234bc03a84c70d663f0442387f10a2910661ad8397809a27da1adc271009a16ec1e8433d87ea18143c381cb097e0ad47e0917481db09c46c9406987ea1814a7c900d01da1ad403482d3120109c602680b90c0a480c138833baaca215439c8b310ac6596c2ad86932566216a103c207269109c605c8605240601344fb827101720fd422484410c0a480cb7485bb063734441688c6e84e30f8c026c3dd00990866693833a82ab09f424a404d87be0114002815506ce09c4026870f0c06196c1aa920903b60f5c314924d21da46b40e084552dd206ac94f9215144613bc0b88219123621e455286f32a950866045808f1bde22720e0c27d0cce514cab580c182c647ea026c3d704e2055402282190c5201342ba8c2d06ce5404215404d800a01140aa82190c5219ac904813703b609c41b3804d0182070418d92d30626274218dc42f02560c6a191d19b20525bda18dd20b109e200482187d50a72146462d41c1808a) (ReplayFast.packedGroup 6 0x18ec2c883d91a3617d427688eb052a44fc36292c104e6292a10bc6570c2e198c00281f51f7a085c1918493085a0a94155827304de017c1b984db12d910b6002834d085a0ad403f807d0b062b6c4fd842f12da48ac0bd921e885b001411082b11a062b6c17b83d909790c8e002834d0e161aac1ec8493085a1a5415282ab0646017c050867500a61fec4b644939cae22ac2d188a8885b0d34355870b0d2a19bc33b88d50cea2c7411a823f060200d406696eb25b1085e32b86170cc61ec472b8217092610b4155827304de017c1b984db87b209bc15585211cae1e141918c490eda02840af87a9275e05fa216c5211cae07d47de8715109a0d3415a807f00fa160c34f89fb085e48ac0bd8546842f1ec42908e570cae185c331834d0e161aac1ec8667042e5b843c28677060609bc05286150ff61bba1b9c05f07b20dca02fc0a5028a111402f4373885226b40c886e3074208b43b684db02fd08b621e8943093e10b20c8c42903220dcc0af81392c0e1ea20c8c429006a064421e8943093e49bc116458387b2160c1b887a48b0710a44d6817b02ee280c1d19629006a160ca0287a889273ef40fa8715109a2014354884f0f5e195c1108d0309251aa672b88c5119e239481688d289270ac415283d909251a7e4028fc71f7a07d45d18c1117b2301485b845b07ca54942aa4493844212f450182f70256124c5c044bd846a13543b6815f02fe0e8c3f5955a85ef12f421e849f05ee132234ace2f03f607a458e46778d560ad4337807f0ce919be20295548ccf185c33186570e1607d47de8221054a0c0417a8d0311aa3aec26a84bd17e6168cb758be68caf185ca42859107b21956172896a820f10340834653ac1616e4070453187fe4e721b4c08f0e55048637286e906d102f61ed891509421484aaf80bd024230ba046c08d005a034406985312c1919362de888c8337066c69545318a6211420ccc6e902a60664903447988f21a0231ecbc10b462f0a316c5210fae12840a492070332054c697871f017918ae06f849b1492138624d84e1098515ee15c82ea8277250c34182d1006901e64be922a802b01e42118045027657c42bd83b10b5e00522bdc0790846011409d8c592be104ee03c8423008a04ec1d885bb165616a400a413b80f2108c02285bb027513aeae5812286d30da4b1a4423884600142ad41d189425b1203cc07903a2001408984eb076616a451c44eb80f218b40e8840f00f20a82207c0050d36051c5b140e58a1248040ee80e4852b38ec900842707c6197c31d41d180f22cac0e883b109d5074603c813b8d2a2caa075c969076a0a5203cc62b0c2e03ac05c840f0276395c29083d9240e01dc0e881a1028a004c03c440f87ae4a9a09dc005287635e4002943b01d616dc2ca83d90af6482c42785b31af618f454240eb8c5602e425080eb081e5b1421785752416410c427868b102a195c69740eb82761c5ca1d85ab2be216dc2ca857b01d6324a322d1cb030918f640a85b312ca104c99240779406148490f81df00ed18ee28494128823142434f93d327b5067671d85090942403c263805701420bfc17c86d908be10440ce81ea836b374c35082171a5e1ba437181b503f5074629081d1201d0a063458280877f1484250840f2cfe10bc01783bf0c31044625081108c5b21b42d7862c86b325d42d783588c5b168c4bf462b8c5a18ac002863994662c92316c62b000a16d4089462bacb616d49e34625a2be5952307c6e90971113e137951e807301a401c8d7e80d7012c1f140399b2625ac30794850b2248ac2178521120600e42db806905ca113ca138bad172a2ed42c0806b2065183ea42860f0b6a25ac2dd89aa8c23171c1e292f10b8a26c2307c0390c1e20c46c9460f8c1e0f646c9896b0b6a16442db896b245610bc379896712b2266c42d82291955183e0348d930afe25aa2f2c7530eb917265d08acb2a222a222c2c70b0d5a09dc33d40978e16025a241d3db2cda120a00ac967002a26aa01cc58500724a9a2c2c585000a36243d9459595a20ec459445858762325a2c1c0db064a114a2bfc591193e4b022b4c693061d144e0828512839f183c0e7456180622f822abc00511f1151600295d084b3183c12c45278cc2247a274c54b0f1d12f63088bd681eb148c07a41a58dda069209ec01b0279125625e9150890318143be41cf86ea2e2a0dac1cf03690fd6a148bba813305e404c4323854a1f32078c6fb01e10c3e37b830e85b31ab4a8441558b5a28ea076c36f29b24932034c04d00d203bc32e942901da05541f0896a82ab013432e86030c5205549e08441023905562d88c8e81df01a402680ef0cba50a40aa85ad14762b9c161423186de0ffc1ed89ff0c99055602680ed00d203bc32e9429075a196cacd81550462159419185890b0228ecacb82d9115d0c8e570959b241621542d385ad0e7228ec6c6859104662fa2118c60307ea11242208c7909b20704328415581da01a4077865d009a2b8432d9429075a566c387860306de52744ff95970b02482c42a873902aa15946c6823082ab0dbc30183f502aa31e2119ce570a4248ac3988c78823b395c290865081df01a4026865d2ba9038e06696110f1901a607183e100d2038c0a080ef243e2b9ca5140ef80d2038c81080ef15ce3ef2077c32300d2038c81080ed023a2b9c1ed80ef0e16))))) (q (q (q (ReplayFast.packedGroup 6 0x519c1f68aaa843716440b685f481c71cc4137837128a61c3c10f813f04365b1c07191b7056a05cc2fa42a7838a06e4055870f04ee235412cc7b1038f148414a81c7284e1cc43b641c78a420a540ef836f0fc506e604c861703722b9c7de81c72b2e1bdc0f88d030aca052e334870f07b6052cb5441c783722b9c7de814101320e2c145865f03ea1c544278815038e48cc30f8bf1085e487c2d18be4838f3ef40fa871510aa209442788150b92071c56c8ad1076e17e422d830f0f6e18d418b87dd2705071e1148a970bf24cb41e981c6837306e41fe41f18c2e328a0dccae71f7a2b9c0dc41c784520df454b8a8f15261f2c54841b98156050450181b9038e187c716861b246610bc2fb94e5243e52ecafc86ed0dca09dc7e790bb0b0a07860b184912339071e0558099044205f60be81c58c2e198a0dcc0ab0132185c40c88552a8e1c5438586f703ea05f44688bd30b462f420bec14114061c3c0e28277088a235401f874f09b2096485d83a902c604fc1ed821a827f096419282c70b0a1032055c0ab14ce02ac6c980ab2b8a026459c8c2d027e06e40be82210c3e206442a85bb2a8d06e609f8c2d03ea1c54427881510020a9c996861915da02ee36e80ba82fb02acae28b390b7602ac09f8c2d2baa0264aa3884f10aa205440087390c3e4b3c30c86dd01762b6c13b870f07b619ec32f868b0d5e1ac4af183a302c6038403f82b506621b3456e40bb84520dfc29c8a8c8157026430b80ab0b2202ec0028831028e54a42a44155aa8a17d205dc0ab15ce164430b809900721894915896a8157026430b80ab07be20c40a381f10f6102ae055948503ea3ef404c81410e2a02ec1e994a28177213c40a932d0c3e2ed42d68ab704522c2a055c1550cbe055404c948502820f6c266870f0176185c13b88d5038a457c0dc807f015601f43a780350852109480f865902fa05dc0e383a303c20cb419f41b98132521405d8141099a071421782771f7a185c15a833103721b6c37b861917b6206440a88551076551c36789f904cd06e604c94850176050426681c504ee0ad426d853b0c2e457c38e8331085e1c3c46a8fbd0e2a27ec4278855109a2054a518739100a18642fb86dd037200843cb86590d16337c19086cd019a2f6c09e814f094506e627f85a10d0e06e45ec93cd02fd071613b870f028253942a486e90dda148c7e7956b1366058c0bb8491082e071415a44cd9f7a07d438a884f10aa20543f494a3243e10bc9968bb5099a16b49928a9281773ef404c8617044202ec38788d1294502ee0fa80ba89b7050480f8189153e55aa05dc715109e205405d84da8ca70114234433b853a0cea2c1c70f09b20e941d3827d118515ae2aa852984b6549226ec76b22fa0414265431b8636061226dd2331741124e18084ca8143142c050834b1225107e2028b1c882316b41fa42a7a4662ed42d88bc681771c544278815246602ec5da405f80fa017a0ddc1bb252a1b6204cc04b07ba0262052c9c92d51026615380a52b2e1bdc04c8c8f0926107cacd96b70aca104425ec5b107e9026605295970dee0eb415386170b22124c4ab866d1a362b9c1ec959b0b02551c4268805097a00e428480f52402077404c872900be19e432844bd8442340c2b282f527b50a9e1ee82a688d31bcca1742a7814a0eb430b84bd2b9e059c2c6875d0cd20a9c234837109b214a43b68b5a897b0294ae780a5083e0eb4249870f02aa12f4acd95971f7a2b8437b871520862134649868b100a0f9433c84db0aca275c21785470a8205140b883a707c21fec2eb44db8c16238c4a189c70eda077a25ec6ab0d4e40f40f48b1d0db20d1c17f84e5098d05560aa83f48927185c0528668883f02941fec6170cd90cfe35b840c86471c3ca2983a50cb2058c2b540a580960292132c2770b1e55b4aee85c30b821fcc13240a587c20292161c21d0cc504fe520813f172908fe61c85f4842f3ef4aa3869f1099029630b8217014a1c3c13b83231b2603cc10e82a1047e0b0c3c283fb28850b0e1a282770e1e235426a82b500fa1d3c3fd8491217508fe150823f0c2e03cc0c384f1019a0b0c1b78499067d0b0e206956b092508fe06d83fd02c6578c1d1421d84ee19bc2e287ad030f13c407087f90142244a057c3fd02c60e8caad8186814b085c61686170cc608fc07982c3064618ec345842d054a09cc13780a5033a410c05740a58c2e18ec1a6821d096a13740a880a52d56114420f84938ca60a82216c509069a10b425a83d90e520e8c0af8493056a05dc0b99200896b036c06e86c48927135418091e1098d10b60ce87bc8647085c3ed42c3872a1f6a11fcd93042f085c387865f04ee08fc19182c30b2203d40e7808f0122033c06880d307b24634206846b001e19620e7c59101ea09dc38788d512ae13541b98491085a0dbc0e789910ddd10b6206955b02c610b2248c0df065a4f3a216c27728a6061c03e84d886e709dc85d956b06e231aa161c70f11aa30941ec82c2864709dc30b82670cde161419185910b7617143d680f5095e12d4b06842f11d2275c4674323ad8e09dc38788d5184a0b0e3d882958a421e14398876d0ff908fe13b8617052a52142c8823f019e03441ec8751081a124211fc039047e08d413b870f11aa185c26a8429284e195214ac2c32909085e00286170cc6195c10b8e3b0a12) (q (ReplayFast.packedGroup 6 0x1c2c810842f010a145c374842904de4c24ab584e3027e062c2d18b8d161e33340a98cf683172e245838cc519ca054e1b18229082902160a08a0301461364002901f0dde17dc30c8813103a1f043d1818b0fce054c1379629136605dc04282b501260cc417482ed04522c620c5c15f19a60e9c0c583e5058e168c5c683c3161d0b1e5c483c3160d05f60a08a030146136420180530e16487c29085cf0c5a27fc18b84d301c2185403f826f056a0d44331403f804a2a6c01f817c85674ea4a07421f8dda1ba437282771f9e42ec24895e4840b34142d18cec832f168c5f540a3828201f422280a2818309bc984956b01821b520bed0210bad00fe0a080f314064084002828b004a185c910921f0a420f6c2ba842f088a13640be865f05660c5c01f820504de02f4107820b04422344163861f0de202ec409880710c61f04607819728de30220cbcb9319ae344cac781312dae45ac79c91b10aa902f60a0921f088a280c26c8317007e09bc810865f0a42488405e86e3032e40ac10f83a32b6e505218bc15f11250b1e58d8adb162e2c6416341979a5e481c35186a5032e28942f440bd8282487c22285212442280c81080bd0dde185413783a50752578c0bb94b682fb03cc002861702fa2344387866282fb40840be42538ba21c2c355865f0b9e0384280875b00fe05fc15a8399073643b437781fb0c2903ce01295e117ed026668285ad19150096012801b0056026430b831704a60eb41ef883101e600e218bc6170132009400d802b000a095c18b83231196185c07985b1118d0c8e191826525210c8e0458591113a023c57380391c76369c6f788cf0b02231218bc02511ae0c5c190c5ab11950c5e0128e570f6240847de9021119e1bdc72b87151212213cb068815085e186496785f71abe52ea189c27728a50c3e1ac83b512d90b1e34b94088397072c1da95bf14dd0a9e287961c81772054230948b2649009601280bb008a48540ca832907ae10342e18617013202ec01280ab199102ee05d82a7004a16dc30b80990156323c2d29402854f185c04c8025015602ecae74193898a284205dc617013200940558193017616dc15040e58b1e03941894193804a064c30b80bb04b3099453f86628177009430b8099015653c405d8d950437172c0ebd46d0c7902ee04c920b109e205440080bb04ee561cab641cb962216ac57c4193804a026430b80ab19b2026430b802501562ce207fc371089d02ae055929116fe0dc413e951e8157147c2c6902102ce1c4401c81d7092901061eb850907be00144188591111e07fc90080fb084e0102012c0ab0326009432983df185a00146638715109e205404c82a101fe16cc4ac9421256d03fe38a884f102a001404c8617151a4e64a9392b7178e2f24217860b258e403c0e580ff297a48220f8d08d1071072e963877100e906e63f1874f038100960c98367008a001405580990c2e20c41eb8147037216448fc89af0a921ba400f820d004a1cbc1918668837302ac0c98147013220c411083d70ca60f7c0dc81cb0e2a340c42787b1102a0efc6a341cb8aea48843d841b9832602ac1ef8099000a185c41881ff04b1064e0dc81932b2e12cc04c8c8f0dee1c54427881503e2187c21a959a801f0ad407e81cb236e003a0c9c1b9013230b40c981f50e2a213c40a88010177172405d830f15b102ee16384350175064e10d85e3037230b405580990c2e0a9c2e385bb04ce5b1c3d685c501c213c44308321062e213c38a86f7032616945df4317902a200418b80bb086a2f22190c5e315b60c5c42787150dee064c2d28af0862f2054967903505410a9e13b809908d20c5c5658acf2d6e16942d98adb15a6259c30582a6862f02646169547109e200440a80bb062e10d42098a88862f11a46169547109a3f1c3878099179e2a341148d03179219ec3458d38817702ec30f42a78e1e19ec0cd84a107b6531c67983710645086e0dc80ab0132086c153430f8bce2b3a153cc2d03ea1c5442788150b920a9c40a82c7086a4c94ade42c7978e5444546421b8cbe09dc16387db185a551c4268fc701321c3c10d8a1b19520c3c5df85a517a10c3e85b83e52a4a128a163c099185a185c13396c710c20b1c5df85ab17a50b1e37b95bd058e10d45678bc3179208a422c42c78e2a213c40a89fb264a2b6a10dcc2d2a8e213c40a8469058e340c30f842f04362f242d58bf2858f56f411482a795aa16ac56740bb8176186210dc67b201e4b1c2708b4c8373026430b82a70156086c0dc82c70b22346c28489af2402077400f802f28ce19a40e389832d7e1782163c2a72b2e1bdcacd85810e2a06e404c82c7064e28ec42788150c2e48cc2d78940858f02640dc80ab0f62071ca0683e2854f086c0dc80ab01320a9c091c5911a3614244d7920103ba080441c84e50246178496083e302da52d2153c2a703ea3ef438a809903720b1c21787b11f7a0a9c0fa821b037202ac04c86172456487c0a281710ff60c5c18783a90442095c3858d03041e082c10b43178a4209cc13785331eee1e1424e8d9b16390b1e4278815058e187a187d22b243e05ec15a86d716cd0b1e42788150c2e4cb45cc8736854f197c10dc3fd013206e40558617054e062633180e38b2226bc1378371005e007c07a870f06e6255c0e394530922058c27880e3041e0ac410d81890402) (ReplayFast.packedGroup 6 0x4be01289a9004a04cc02185bb0c95010e02183e1044d010e012800f025e28845758b1b0266185c5418225029619b45738af7086a187c2d885a5102a2bbc5838a7f07b614242de8aff0e521464021412f844e0f84012800f044e04cc5738bcd097a04cc0078ae1044e07f4012833115ce2f3454d861714fe0f6c90085092a3a15d428c85a517d616f4394804308c214dc097404383fa16f42dc86fd240215d42848ae7100e218c2a88719029e1a2c1d186d9063a44140818763008640dc09e93b0844f00944d4807302960cc40998025001e26a430b859107b2089c172864a844f164428489af03ba0dc439486690e1e4b6a0a5c025135201cc1988025001e185c12889a90266052c0bbc5b507e9052e2c88509240226bc0ee8201003e00bc1b88669014e1d3c0e381b902ee2aaa099c341004a2b7c19f83db066204cc007833f004a2a6c11386170296159417583590b9600da175d02106b1052e0078025148a0dcc5c24133867e0f6c0078ae114760cfc0128a9b044e052c2b285ab0b4604cca8e902121dd04ce71688130f823f1c2fd90b7170a0ae42b696d707de04cc175414b804a43bc198800f067e185c810814a86e75b3c15c881308621f04345939b22d50d6614d866886830f8419fc00f14760094a4b43318c2e003c336432d94da16ac52e43298d1e4b2214ec3e10fb50a661f28528851f30bc4e84027851e2b940138d44851f0a64147829d1aa10c8ea1b9232862703840f593d51491087e1b8821e86231fec3bb42ef9a0a16ac66042e999fa16b464242e3819a126c2818838859f33dc2d68c80858f0bbc68042c384520b8a062c3e10c5902162e387ad09e21714070809f25b1005e2198689105d003e00b800f004a0212046c58f02ce4bf42e081072d71021630b8085123216cc2d88887011a2432042ce5715ce4aaa00bc025001e005c062800f004a24e40028905124a24dc45680d3019e0214b7985de810b17e445f83630f960212062c937005a00a400d802b25fa1d7495c4085925e395c95c40178cbe24dc13b80d1019e005caee956d081a172c95d4017927a24dc06980c5005a006c30b89050a2a168c4978e57123211442c984350109003e012800f002e2f342d983db135109ce1f08858802f00940078017179a00940cdc5b30f9d04be40a88010c3e0dfc29c412d8b4a2c1a00bc273002e00940078bcd004a16942dd8bea802f00140128adf004a09cc30b800f05160e2c0968bcd002e16dca4082591069005e60b8b85050a2e9c5ee851906c610d42bc88430bfa17fc2fc8017157904b6012827304ca2f74012800f179a0a2c1c58c17170a04b41a083630dfa146421a8579108616cc2fe85ff002e258a096c025174e0d8c012800f04e6146460b86fd0516185c1c584350af22d5442185b10b4a17f42ff801715222afc55484a103360c4408885bd09e1005e28c93251026206c3e0880323ea14e4097812d077623c400b415582aa30aa159c3e11411004e02a801284e7003c01290ee82df16bc3e74155a9fe0352042c4fb29d101fe3858530801f003c2c88005010a2b9c68d807f135e480400f826f01fe048c1a6823501820ad40bc91f880ff003c0128ae70b22185c03f83d905ca026a08ec50709da1b6203fc025001e01fc04240e38b7a026a03fc07f04de185c57385910566051409c876d0852150427f8272815f058c479407f8c2e179468d82b300fe164429086d502c605b40aa407f8c2e0acc03f8d1b15ce1644057854080ff179468d8ae70b2201fc0bc816f0bea0e8c0f48507023a1782057c617000a189415a94b706a202bc07085b901350216007861701c602141618591135e03fc30b81cf0cc507160bc85130be9021600780e3010a00942dd83e101350216012800f01c602140e24273813609cc2c8854105ca366c1b785b921da03841d08c5e823b0b942dc88e6810b185c1f0859112ae02140a2811c810b09948fc83d90109038e00782c70c2e2b9c3318591135e03fc07142c7804a003c0e282c7028a04e43a78ae70c2e164408ec09b0a420474a1382e4858f4ab4573861703120ace9608ae7013508c627c8d0109ea312a060c23504de2d24060421f846a1ffa02fc70f04ee235426a83d900be021437c41df8e16001432f83e306de0ffc0fd939d074e08c413789af0c2a05c450141918272071c331418b9406148490f81df0ff6198c3b4831282ef114c0f582cf08ee1a020b0d4bd099104fe290877301e5003e012800f293103ce6978075240e28940f1877a807f14840ef8a0309b24884948800511a227fc01f826f04e600d430a940d032100fe1d283a902c605dc01f94b707965012051c1311a250216291821e807f1484617400f87c20014012861701e600fc385800f1572168c55a805391a205f2007c3db007e185c0a080f30e16009400780850dda100c029800511a2280c051813f0a920acc13789b3082e024c0b085a317ed05865c48b070af633a209fc0250c2e001446885250dda088421780b30c3e55ac40983e50f8204fc2d18b8d161e57d45f9413f97122c1cafa8ce8814749a4374814102c21a0c24d83c50a02027c20b408583be1252007c3db0c2e05f40a08a030146136420180530e16408404294e50a92006413793090daa26cc2718177082e18ac08b800e810b185c0be81411406028c26c8053000a))) (q (ReplayFast.packedGroup 6 0x215441286f50d561c2cacb845b01e6159430085ab0c6a323c12d85ad0cde0fd413c848e81e71c2c35081fb086e47f420283ff2d0e13942cc85d880c3014c01b800f0179014e0308661001e00fc38585ab0b4616bc2d68bc517c626840298bb2807f03cc01f8037040a5662079c0f30cc200fc0c580ff0b5604fc8108bca827f062c01f87ed16fe2762079c03f006e16ac055403f806e16240be803f01e6196c3a0871510aa21344128fc7100a2b84acb8327216e116c1f2856b07e103ce007803f006e02f651e83b515ad00fe0be866102fa197c0078d8f001e00fc2d68bb2807f003c01b817d0b121d0438a884d1f8e072c6018bfb0a4200fc2d789a107b60524a3780bd04ae09bc10b403f8a4204fc01f80f28397003c0cbc5a317c505f60c580370a5601860c5860d031600dc14f8060820755042614061801e2ffa01bc0370316340451d800f0cc233c201bcadf00c2065c2e580370316018412981970516304c35585cf0cb611c454d884b2a3a3024111845b0206164c799928900fe2e1493484371ec60ae42b241038e160a2c290821b06860a4c78e866f1e4e0a5c07081031a95019e37e806680c30184129803b2931019ea37964928b901860cb80370316003c68585ab058e075c65e40378b46018401b8a2114d2072c1964037801e062c2d580670cc20184007818b0b56019c01b817d195900de007949b006e52c2033ca77045a019a030c18b001e018453b8a71007609ea030c00f0316077c2d5822d04a600eca43819100c1094e0078c00845b342c16381911979077e03394a50076526a0e5c18b14ee003c538865b0d561c2c2e7852104360d0c03f969325222874517818b14ee003c538843714ea0ae432d8a7314ca11c422d8f2106fe39240a083e282fb1984290870b11a2072c0a094e502fa457c12941918a42110ca7b921f29ca14cc0a28190807f1b8c01f41cb801e077c2d68c7c8033197459780188317062c1458a3b031608b41da828b001e168c2d5940303961c2c6478ad7159a09e610d81f6839716bc2c484fb076a003c13c81cb0a422b34170896683970ed41458a7d2a0a072a13ccb152a0a2a02116c18b051608b451d41d7851607dc0eb870f043508b62d58bcd031616b40cb8521045a52641708bba845b0a2c363866c8437148410d41d7851619aa0c5c18b03ae28ea102c76f2521075e0c586c7001e08b41028bef0cba4a44a7881d71672172c6ca90430d1609443ca4205845a062c0078bef040a19745f88fbd03ea1c5442688051f7a2f4c9908bc2840b0b3c385800f031608b45f782e90cba081400c8278859f003c0c5822d17de3ef4aa3829f1b2a19745f894bf10990a7e14f80ef290a091c0a094ef19ce13640af8893294508161028cf9088607dc00c857529ee091c38a842910aa539441289e112ee0354a38422d83162fda00cc605088607dca7b824708520064116876c840b1bdc37a8cca8317003c0c585a30b5e16ac2d68205191e0fd451e844314722cec4a2421ba0aa530a102ca7104f60cb453482eb14ad062e27d85ab040a16240c580ab059e086c3888b2f05d303bca428239048e0bba167c2cf179e532c32e8bc6859f2cbc81094848157003c0558bc4831708140c582cf0e160ba407794850472091c59c82ef828210a4a7780190a8613645c342e9831608142c485af0b460ba432e87db0b1216ac27d86c703ea1c54427885510521ce4365868b03ae0f6c128853485d3110ca7b81f7048e10a400c94e50eda008c245849f093a19744f6941113d50b3e0c582050b1216b427d86c72a8e215439c86cb0cba0b3c5da94cb17790b3e345829f0f2a09440eb429f888653dc0fb824708520064a72876d0f62064624e8022831708142d685ab0b5e168c363800f053e2f8c5e28bb30e1623440be819103150a7e007858909f6551c42a884d10ae1ce47e3880f0d961b3c18682cf0e1e09dc46a82e9053e2aba174c5890672300c46c88dd17aa11a4b2f90b720c217aa167c58909f62feca658c02840b003c2d785ab040a0b3c1748b2f21dd0ba663d9021290d0b3e5029021195908162d685ab0b5e0814177865d0b5e16ac2d6820505de0c5c1988359059e0ba40aa8c6886b309e401b4331992a32e40aa8cb284f3110c29094f729ca14cc13c8784862f08142d185af0b5a0c5a01bc037294a110c0fb814129ee091c00c4317935243bc5f5862d17750bbe385800f29362814656805318f908162d78317040a1974198420585de026410282eb141d0c5e2d685ab0b5e13ec007949b1a1a28146568c7d199e148437e94e50292533c0a0843d09b2341c18b87e286830dbc1ff8378866316ac2d785a309f60a14a678ce514120b3c65982eb8a420b8622194e4853f2acc4af8aa70a4223b2149c293053e3c746a592990ed63c841708de084a318146974227801e2e7a106c20d186507b614181ed0685010e21f844709b10096044800f804a23d402183dd04a2089c021800f004a0cc4175433f8e1e1242198c3fd0c2e01141ef8387066254a476f885886630e1c1eb8041063b142453593d90996137402a8c470e52160a175c04307be00941288367008a0f5c904883103b604dc0dc88cd1069094600786170cd1089e012804302670f7ca4c412f84fe0e6ca794043804a23d4021812f02660094112cae7029716ec09ed4791799) (q (ReplayFast.packedGroup 6 0x4b2006c04f006e003c02980bd00de0034042803b15ce084a042c053009e003401b800f017a03bca1485b1191e25ac2c886272455003601b806f001e013c02980bd001a00ec57385bb0b8e1aac2e280b1054e0382006c06f001e013c02980bd0cb600dc006870b027d0036027805300de003c05e865b064e565c0318581006e1424570800d241655f442695a3191d01be0278053032614acacb86f7006e018c2c0871510aa1ce4037942909ee16c43678c8f066e2b9c2da894480df013c029852b2b2e1bdc03185810e2a2154412800f017a00dc0378ae7015e02c42dd8565010a035419340afab2e323c29586f700c6160438a884d1f8e003c05e8ae10b4a500c9078c450ac901be007804f00a602f401b806f01da19aa037c04f00a614acacb86f700c6160438a8193001e02f401b8ae100de323c07581d70c0602bc345868f1a5e1592057c8550e72540c663406f8b22110c0fb89af2d8219ac26e827d015e55ac1f1818307f613c2029c0530cc200dc0078b9f00de2ecc0c4809f801e35fa037c053006e01bc2e386ab0b8a346c0d880e1013e03e2037c04f001e014c01b865f17f62f542c09547109a20140378ae726422f12037c00f00a600dc4d081230b35014e01b806f0b7605f401b805315ce5712037c06f009e05f4077803700a62b9c6169547109a3f1cae2865d032207b42d88bb5177a51bc5db41ed8472091c297860508f2129c2ce8ce709b2334a0bec04f006e01bc0298ae7185a19740fa817d0b7602c41ed81ed03e22b6c38a88550b4a21244128b0515f6035458141f183ea54ec0f88bdb174a301c6068b830c020d8c87d41f18e2a213c2d2882915222f9c5f2831516f907b60fa8c2d0e2a213c414853482fb01bc32e8053009e00dc5738191185a07b40be954710aa20940f88c0b182a2f7c5d480d5182107c6027806f0cba014c01b8ae7032230b40f6817d2a8e21347e38855104a07d40f88bdb174a301ca2e8c0c83e34f846228c0483db16945f68be92a762f945e881511735014e037804f006e014c01c8247047207866c981df8b2231bc214839680a701bc02780370cba0444029819103af30b4aa38855104a16cc1508061134e26540e5c9a318b603544d2419197962f3c5e38b97177e15a436e81508223164467c406f806e003c5ff806f02222ecc0c4cae7027b16c45e24111806e013c007813d178a04442dd81778b4a2f8a088c00f17aa2f1428c8b9f180616940a88bfb0e1e09dc1ed8bd50dee2e7c2c0871510aa1ce40888c4517f9044633d8d2b0d161b2c277811117c5054637b85810e2a21344028855104a116c9f386930aa60a6431b413d95ce00da037c00f134201bc2da8bb280df003c4d0859b031200da027c037009e0894027803700de16dc810813c80df013c01b806f15ce575a037c06f006e094c027803b0cd605442858c1315c2024c5e68bdd09de16945f581770aca1bf4aa541778c9a09420a8c03700de094c0278093179a00ec33586030e1e4ef42d28beb19de1364328877704fa1b540f083a4812705042218ede809f00dc02785c1006e013c385825300de024c32d813f8d56346c2dd81ed027d024e01b804f04a6024c076c5bb07c60dbc1ff807f01da0b64323409380de19aa027c25300de00dc4d48151009e163c237817700e7196c0b39331088e010ca8f827d0c9215ca027c15104a6196c03789a902ee01bc01b82531536304c027835502a2180c4d4806300e64cc4110904109ba072c27785030a161b3c41d879f0b660bb41738bcd01260adc2c88233099202bc0c841cb8c7e04a2039c44300e5060e2c8823303050716b7c831a82a301bc01b81510cd626a40bb89a924021644039415180de00dc4d4866b02a214240bb4151806e01bc335800d07ea16d44d4400d840207e441c800d2b5256ac88284d1038a0e8a006c201107207e436c93d5001a054421383a3221a07160af83e326c251f20c8c3ed095d060e0df81f080df094c32e82530cc201ba09ac2910ac201f2037c03704a601bc07f858f02ce0a442b0812d00fa03ce0fe9659030616fc0e2407d8eb2059c2c789310a2201f401a8573083603ca096c0ff0eb2163c09396af2cb207f4498412780fa00d421f80f3856218a205bc58b016d01be129866104a619740798037024e2bdc03785bb0259049e079803700de049c2dd852c824f01bc079803704a60644aeb85bb179a049c2d28ce4824f02c41ed85bb286651dc09385a51989049e380845b0b4a2e24674836315e502c60fe85bb07b61c2c30886051a56027c28593bd206e136405886ef024e04d20c8c06f01e600dc12980538e160f8c1b783ff0b7601fc02983a70c0a057c15284d680df03cc01b8253182630245ee95d70bc6046c0fe8103035a0a2c1c58ba7179a0eec60b845b0f761a4c3bc85a500de2fac788817d0d75062e2d989a882fb181419e4103acce3914081413f80fe0f8a079c03704a6164467c8ae706d50186302835a807f153c58d8cd71a2633045c98d17014643f428c83630c021cca01bc03f006e018a01fc03f006e2e7201fc061007e00dc2d5829f172d018601b8226807f00dc01f8c3a80a71c2c1a0403f84a600dc2d685a30b56307c61b8191185100de01b8a3b006e062c0078bef0cc22fd201bc037031600fc02980610a56196c19380f308ae5662079c5892066) (ReplayFast.packedGroup 6 0x17c0068387001a0104037804d10622162037c00d008201344c4811a80c72f3c6058bdf13562ea4a4984211779017e00683670082011402f806300de0e2411e824d03c101be1b38389049a08f41eb83dd000a14240dd86270a122ab40ea909903a60b8c3c886d880c7030c006405f80c60034020804500be0d9c1c483d7000a2d040b191cb00de1b94147406f801a0d9c1c480051682057c126804500be08f427e89d080c7003402080450b26017e1b38389049a08f41eb8005085253bc2a1809f02be1192020c00f1192017c00680051062051c1ee8063008254a476f4063801e06a202fc00d000a1992000c9a100022e7a01bca05171e338423e81a7031a3b4a006c00d07c2017c03c85c1006e017c03c800d001e01bc031807307ea017c01b85b700f901ce0b3858f0c061c3c05b93c300e608ec5a080f70bba0c2caf1869c80f3003c01b806f00c6196c03c407d8b4e035203cc03700be018c03c80e500fa16ec2d280d480fb00341ec803700c601e407285b107ea01f4007806f0c0600349e180a1001e00dc03780630c06003403c80e50b620fd49e1870f010a169418880d48143180c313843f0086160c3289591038214bc7fa80810d3200d203ec03700be0804007806f00c6180c00693c3010207e4387807d0162028c0429331006a0c0405084f3092e1782051c6030e1e189c02181b9018101f60fc81750be6013c926804309264cc203cc00f00be00dc037800d0b2208cc6d280d50b4e0fd2031c00f00be00dc03780630b1e059c14892910ac224c418d80a880c702ac01b805f00f203940068063072a12f2031c03701d601e40578ae100c603942bc93211016215c905818a80f3003c02f803700de00342c88da50cd6346c1ec807d2afa141c3688a431082079c23985e1258a01e203ec66b015e48ec2c881f91b4a018c075845b00fa16440fc89e9040248acb62897d0be21884275407d95c2178408e86d305f60bc488b806909ca15941fb86971f5501be05e8c0080bf00341f0800d00961f6c02f806f0cb600dc02f8a3b00fa1c2c051860906e227fc2d180d4814700dc037800d00fa1aac02f8a3b050619bc2088443014501f601b805f1476003403e96e7082103aeacb8bdc814707dc17e8b3e813f028c04f407d80be00dc51d80af001a1044570807d00c607dc221824b0eda0bdc2b2869700ce410c5ee406f801a017c03787db04765b9c034948681cb323c5e640d5a8062faa060c43f006a057caae831a80df01bc3ed40b182be306203ec06314763ef42be8bdc80df02ac01b8a3b0822017c006807d006e110c2a383d902720a5403740af864e3022055c0370cd502a65a0862881471fac0ba82831841028618084c8813f05fc51b800b2b220e8a044c6e90c0e1c4426c816900690216304823b0c5101f637493c1085101be18794a680bf00dc00780bd04a500de006804b006d013e0548106806f00dc330800d006e017c027800f17aa01bc5d9807d1806346c09e407d97662e7c2c0920b109a20142d88bc50b222b9c1ec82e517c640b432f8bfa80df013c007803717aa003402f8b9f0b021bdc32f80a10c762fec34582bb08b6300c9058855104a18dc12d842c80bf00dc330800d001e2fbc2d783e11341013e01b8661009e00dc006800f00be31f42d885b5195a2b9c502405f869a003c1f08509140a16cc2d48cad19c2164408e957d258226bc0ee818702f209bc11a94b6809f00dc330800d001e05bc6784037801a00dc120865d009e01bc03481f503ee30b403e8715109a3f1c0448085013e017ca6a8bd8813f003401b806f048201a40fb8bcb0b660f844d3408987c203e2042c00d006e0904037806903ee0f844c2405f801a00dc32e806f03ea090403481f7185a1c5442a882500fa017c5e38ba10b660f840e5405f80be14642d98151063101f60068037048201bc03481f7009e028432e86050c220f8419e82a080df003402780370cba09040378085011232542d9807c8113028c04f80891a25028e1f0816481131c04660854f0d762c6c0518d170a32180491d80890e65027e38b855f0d7602bc04f8cb30b660aca04fc45b013e02ac314409f850a1af404f40ab850a550405540af833630a2055c45b013f3cd456f8c0f179a0df430085190e65026e56d8363172102261be8f34810b01bc027800d006e1974042861107c2028442c408584e618141f0833d106901f61f089e480df0034027803704821644088806f071a112422081df09b209bcaf582c5058201f4060864f23f20bcc04d407d8e160e941d482f10b8a1fc48d1406f843e18149e081de809f013c14e800c80bf2e5c06a8bc880a718149e18124809f003401b824103ee01a43d34037801a00dc1f0809e806f013c01b800f119100de00680370cc608740e7404f87c2003201bc00d07c2003c044800f17de00dc601870b0cc609dc46a81c7032d00de007800d0e2e198c02f83d90f0a06ba006c00f006e013c006858f02ce014c05e846f052201a403987d10ac219ac2e0862900760712029c00d006e16dc2c7804f001e099402985c10ac201bc01d8177015501be07f81670b1e039401c806f19b9014e01b800d02ce163c02980f300a600dc00681670b1e013c01c80ff19ba099409a406f852201f2029c037001a03fc3ac82650b6e163c007856100a6096446d40538522)))) (q (q (ReplayFast.packedGroup 6 0xb4267409b8fb60f7c072403f89420fac01f868b0d0a0adc81190c52d61013e15c868f07820b543e486db10d248b2024c0012876001405f403f8dfe0fac38d88630f865ac418390b4807311940264007800e181412081f7007218842fb83e10cc21974002803f0d161f3c059804b181203340618701009e18ba01fc3d9000e181412081f70cba00e460485f70cc2001402580b3007e0004a1d8563018615e428c868d013643ea01fc0070c0e1974371803f2b420f643028609066609040fb8039000a0f8460486210bee198414582dd0c2e012c3e780b3019a3e7c79a8f6500920824117877f0fba013c31786330e064d54131404f9042208c414883d0b662cf40278cbc819b010c604403f87b209040fb8039000a197460480070c0a17dc330854f009602cc01f8285019a1c6c4328823008618ba066c001242500e6003860500e5001e1209203000e12040398241240600143e780010b6650ea003c0390002001c330865d04820c0c7e083d906d2480c14584b10c2e033402085bb01721aec20492130a9e3cc47b98e05040e3d22066c00507a1010e22d80c2800f000412092030c5200e402585930aee0c0c003865d2a8219847e082b50086041428a4043800a158c4bd80b3018657c422d84fb1f59001e120803907b2012c90183e1000a037c06680dd000e0c0c02182db005e068c498800101721f3c06a82030aee164c43e40d581ba037c1b484f10b722aaa021c49b20ce47f2003c043048218a4260803905f2480c24080dd019a037c32e804b2a820f641b4843f27860f84330800501aa0aac07580b9080e3024076820302e6171400340ed8bea303c5fb8bdd182605545d340078172001c909854f1d423e4c7cc854d018503ae06e80df09b257ac093874502be1c2caa640d5848219740258005056a000406f8289005e24c40ec40438482480c02580050b2616e400083d080730bfc021803909be131a01cc24124060f8432e80d50ff2012c01c824481ab0904901800501aa03960008b4681ab010c120862923360f8417f84c7232617b4ac1404386960aa4120862923360d1421f92032786198432e800501220bc4021804111fe1a0c1e283d1080a13649f740438cc2197402184e70d7d010e120862900961974021807d0122055c272842a8087090417883d901220d14330865d0086204427281e90ff1010e31484bf012210fc9e1804303de10240f287e4808718a425f8091278612c416e80d5008602e42a792131e62381419d8d7681ab012c04886290dde537c1d2852f0b3e02e4499854f24261f3c72c8edd03663812069c1a1060901ee37f807a816f00044f3400f937602dc00740d18c860cac69640cf8002226a065c0012875032600093b681870004060c59517b902f62ce9652816f121c23f8f8e816702cc565800116460ec45d340b38002001444d8ba681630924026407b80f60fac9d640af9596198491380ab80022d0c52783af15d502a600092a6814b0004a1540a386ee0f52050c2690e8d027e330809f0c5240fc8cd86d8813f452415686d8811b1984045c00101130114a15408594ea29cc4ee947a80fb0004389407980020762039c001017101be000897a80bf083c12b800526f1014e28482810db1013e365840b0ce50106293843f0cba1814029833c806f18743e2402d81960324203402b8c8249ba012d573148d003e6b8847b1ae5003608c95748017032c8ca4001800200340059215008a06aa005c001001a01140d5800f11be23d44678367004a002c6168a23249a053c28b84a28053024404788990ce224ea012c00d0002003c01288df1062051c2364025801a011400080d3019e177a006c037001a0004012826501a2033c0168029003600ac04692fd07b61d740a684ac801b000400788df004a1974000800d005a56843ae40378002009400788df0cba002e0058037000223d401cc091011630b40fa88c5119e232c38a88550fd216c4463929f099213bc217848911c900de000800f11be395c4858ae712d500961d688f48017002c000800d8642235a005c0010016242c48480008017000472b800f12690006000800d06ce0094a359215032a09f422a83d7008a002c1c4402580021c442a5800d06ce00141bd838b004a0f7401b83df0aae151490a81950d36059c304821507ae0134969903b008a0d7c02795ad039241241ce81590ece1efc1dc403786ce00141c4823d049a02243ba402584860032000c0410002196c02f400b801604ba000c05f008200341ef870f06ce00040a18137028e00943a78357006e00cc13e9453074a05c40b6833f047d00de00680050082017c09b8143057e1d3c0a383df004a1c3c1b384550eee069405289c92d5600dc1ee8a6a806f0d9c00783d700720f7444a80368003017c020800d001e00141ef80450e1e0d9c1eb838907ba07fc535806f28a60e940b191cb0e5210347ec86d12292037c19f8b0111de1d3c36480550a8e00043f5831d18ad01be007800d000a010402f83dd06ce0e240ff870f07ae01141ef827f2e7a002c0598055025e288c0b18b3f18ae165c4e0405f801a0114020800d06ce017c926806f0c060d9c11e83d7038101be00680410e1e01bc1b3845521da0e1c002933080df0104387805f001a0d9c1c486030dde09a4126823d08520f7c150405f871e0032020c00d07be) (q (ReplayFast.packedGroup 6 0x572c3309018803b198400e860500221424ae59351003a004428486052b96009c1a980358c0a0bc443540278022142426384a1155a009c04581be804f00741a78011087e111c30285092dd2170402f803b020a09c200ec0110a1217d42c780110a121b6400e8035098e12840ad867d0c0a18a421f8447240638bc01d86612c965ba40df85e12dee119c0f180a307c6013411b802700020fca01ac0110c0a0074314843f24061424717803b0db217d432d923d0cc2572cb74876b097e12043438839253200d40df8013117600bc028803918122e9c522828d00ab116c5ee40518022181400e920309021424717803b0c5212fc41c95cb0bea1a1c01a81bf00261b6445d802f0cc21dac49880012b3d00d602f82d70aba0f34b49401d80221424717803b0cc217d430296e90c4e403c55696ab06020154053849f037e017cac68105049d0046008801d048e0934052401d80fe5ba400e86d9084e016403f865b0c0a592c23880110cc201a400f8c33181218a4028801d1c5e00ec050805700b60084b74810d017a00d200ec0110c0a18a402b805b00a201fc32d80691812007c3308c3301aa007402c964b08e21b4411591170be2018c2dd803a80c7028401a83cf04ba068a01ac087006a348a008c07f0c0a19840088fdf0102027c7178101007655f4031868b0c6217d2031c07f0022198404081011fbe55f4717803b10b10046031801107be019633080cf04e9018e0578011812215d433085ed0bde036400882490149004603f865b00b21814b2584710c4e04a4330820d01ae0c240328d4300da38bc01d86d90d165ba42f181cd021a119c0f58a9d0392078c0f38a2926960e4c54c80832afa039c0f990c100c61de40088115208642a41358d3b08ba2f7206cc07f012217b4717803b0db217bcb74806901aa073408680e303d5035633080d387ba0292050c95301da0a32048c09100fe5ba42f8809d884e1b62048c07f0cb619842fa86d1222e47f428780590c0a592cb74808d0122129c2de80e1258a0b3404e81df0899027630296e90c52435403e80a081231b448fe91170c0a08ac25485e10c52036c17a900b07ae510203fc07100fe007c1eb83dd021101fe1eb86d3222e001403f860524d618a420e844d07ba164420c407f8da647f202cc05900e31984052405f85ae2d4c2fa405980b200142c7805f22921d542fa405f8b8200141eb865b00b2092430296e9036e156420486270b1e017c01280d91461017e2e0800507ae016412486052dd206dc32d820d0ab2189c11e81090b1e22bc2048b45043203640678ba680b3163c302862900b216dc11540598c0a0f5cb7495cb000a0f742fa81dd0832080418940359812299422d8a4e80270f5c1ed80130149006e28486270cb6132c02a81d4802700d41eb83d900361284048807100be03ac82a8012803700d41eb83d90cc203ac00d84990dbe5cec32f82a505624e9c04e85d10b9616ec03f80d30422047402f91f3003a016482a87eb02d60462069c2670dce0dd41e388d10e4e59542c98484813b0f6401a83d70cc2034c1ba809d2752595455640d387b200d41eb866101d6006c36f82af0cbe5cec24c8211023a0f24091409d87b20f5c01a86e711a2026a00dc3d90cc2006c01a83d701d6197c15782a50026148482a88d11b36168402f83cb013a1b441978b1c813b14f4047401380264f642614013a7b2004c2644035806a017633080e4806b0174048803501c90246250891508be082c34280d3033e1a940f58b1d0139006e00d8e57107d023e26380cd107100d632f808f07b2024426384c300ae00d497580cd81fa40a201ac0350b76026a01ac08f0122130c2e884c700ae4a7c1ec8e1f0a42173c21e87870b421d6c0d086d9006a1c7c81d82b48123023c02e83d90a12143436b86d107b602442e585d10406046c72b852101de2c742d08401034248fc19782ab04da03340bf853f02c1033607a89ee8123142436886d70136142471985050a42366c2d080cd163a0f2c197826d16fd023e02e8091093212742ce811d011e007c1ba948d014603540f4875b0db2142425d8b1d080256ec698809a823b024437383d503d21c8c3ad865f01aa1b6428481252b75023e32f942d2e76127424c809109160f6c377836f06ee023c2db8b7f0135023e04784450a65023e05c810b1812026c28485bb0b7a1d6c36c868b167a1804618882b105a208c433862f0e3204c202ec05d09421274b9d83cd01ca197c04786ef251a1852047c3d900ba128424c973b0792039408e865f2026127404786e3024616ec2e8871f0db2143425d82cb0a66026a091c4990942443436c8509024604962ae941b0135048e80995bb2aaa1c4a08ec65f2026023ca6e875b251a17440f385cd276501761e785a10a420174263811b8a12026a02ec3d907b60f3c1e4805d014e20e400f85090a0a1b442d086e90dca34bc393930701b644f202ec3cf0b42148437283cd00b904662c98180820f16d42d98bbb131a2f32082c36d08ca112a07fc001158a000408280ff000216cc2078b4e820b00045b485af01ff0f7c4c540f9a81e029ca0b802281ef00042b140f3833234ba077c6ab0db2107c97840ed93ca116c4db40eb8066008412b40e587ae029206fc01513cd03762b39680817b078c05e81eb23f9035627687252b4903364b885d6817f) (ReplayFast.packedGroup 6 0x35600a8bf681a7005460940d1802a2eea067c015190d033600a89528193005450640c7802a258a062c01515bd02fe00a8ac8817b005456240b9802a2bda05bc015181d02c600a8b36815f005454d40ad802a2da2055c0151a3102a600a8b20814f005458d40a3802a26a2050c015145d027e00a8a0e813b005452b408f802a2a0a041c01512e501be00a89e480db00544c54069802a2c6c04f80f680c712ec90e405f8a4200a202ace3b00a900ee046803a802b000400a40359abe309437491f880570f84012c37b000201341ed8ae70056032c01a805d153608a45c28b3706c61bfc01280b300be197c037405f95ce032c2fc909b1386146c06185b7005100961bd805d00022cdc5c28363153603dc0128c0f00b716c400e85a5007e00a201ac37b15ce032c2dd803480ab17042e386ab0b8a0274070401f8b22007a026c0b7000a0152024c063018500662dd8028802b016c00a86610172016c00a96e90c0a0064026806900be01b42d8804880bf08e404781de809b006402d801500e2005400c805b00be1814026405f814e00a2026c65d0105006604d80152dd2016c00c804d004216b4036405b81520136002804d00920f7c2d9805e809b00140398015009a08f4126815d07be26340ef8384806b169401440158142016c00a80a32b86028402d80a30b7602cc00a80910b0e10d403980352416213c40a83db192655cc0028ac3264a0f84543406d803a001403640a38052028c053c5a50121028e050805b15ce0052050c0c9000a02da013c02727c1027e3478ada803f007c4d74029813e00a200fc3d901f64804213801e813f00140398a38803f184c017801f11c604ec1f1406b808a07ec0de831f064a38bc8cf800b094201ac68f408f848e023a04ec6ab0b8e16ec1538097022e0a6c04340798b821a8428490b90b8e01e41a88483010d025604a8059813616ec02280590296026a04ac045019501662d2805881271644b488540812301cc51a80050195023e21c8068810f19a4008866a80e7021c145808f028e024403983b3026502460008bb0811f01cc1d98087179a01cc1d983df031501ce0398001164501ce039808785160292039c08705160dec07f83df000222c4039804d049a08f40ef8d90811300d460b40878516021c07f808f0e2e000402d8089166a02dc596803b0b5e017a047c28b010e03fc052804500690226044828b000200ac05280ff008a00d405886f3165a2a1427d8589066e031a044c28b005602dc02d80fe810f0a2c01540858e020b0a03ac60b00e9020e2dd833c80a328b402840818d42174c2e582610baa011c16480be80b702040228021000202e400a85ab0196168c2d6802900b6395c06240818136000400a83df0002005481080350172008406194c50d1602042d6805b0292168c0148e3301e5020629085a3005101560648055162501fea9c84e919ad01f66d2809300f9018e002806280fb03d41cf8443028a48ac07c40798ae20384393831f0db101ce00080de80e3242c088406d800218e2032c0130875018e0008a2680bf0004089405d8002156a02dc0012cb501660008b2a80af0004a6440558002502a01cc6f50071014648587c6806b0004211403196ae042a015c00129d500a6000872c804f17e4349886310ca219c40a88230e724cb498784750d9500961f5804e80430004af8401b8cba0292008c0250b76196c3308011006200a42db8024802300942db80210056006c42c8011004e008433080aa804f223c01240118042196c60480550cc2009c00883dd15c100460088021004e006c645866114f200ac32d8c0900a248ec0568ac1012a379412f8034804f004400d80210056196c60480512476198402b8c8514ea01640568abf012a379412f802680b300ac012801b00220f642c8848c80af196c0108c090072180434b862f104a219ca374051941626dc507806713c900c60128521004200ac00d8858805700ec2dd8024805300043899644804b198401080a5008a0004a75801b0022196c604805701fd008600880728037023401d801b004a480432d923d0a12004401480cd0056029c3c3808f0042111c27284af0b7a004c018804d03b61ca49098a9d174d00c6008865b0a1200ac0478029019a1394053802100a212ba015c00701a500a600d865b0a1238ec00884c7155613942de8029068e1e7436c4029955a14240088aab0b6e131c3108013088e1074b9d8e3b0cb60f8c03e87468037006c3138aac80370044180801a804b0164313802507562ab2012c66100b21d5432d8011004a141c28786d70da20004a158089272a02e40fc824907ae00a4abd840916a10096330808b0cc20294018805b0cb61b6400884b507ae1ca4330805901a21d54313838300562a744e580010049016e01d8064805700ac93393528063198404580310bde198402c87550cb60becad490cf0c4600ec2f0805d07c60e0c1c38545030a03742b786ee806317bc018866100b21d5417d95b90b7600ec07283e304d20e1c32285a08063198402c80110eaa0a8c17d95a9095656d48f18031070e16dc2f7807880b301c4002804d000207f4083811280af015c0428a7880af305c12f8c0f07ee03c2028c01307c500e637d870119ad00d60008b74804f00045b8401d80021eca008d6e90022142400e809d006a007400886050a12))) (q (ReplayFast.packedGroup 6 0x406980570152005c2d183810d9e1b2c02f80d701620cd419c8691001e56bc40683e9001100460158030801b001400580c2800b001c00083db000a0dec0658011000a035c00683e1015203841bd80d301620224057804f00b602da006c00506f601640654005801a0f6c00280be801b0f7c1de8011017202f42d2809b0032007c053808f00b60032008c029018a026c008802a80670004070401d806616b400e4033808a0154010401d808a0072017c3db000d00b611480c4801740840034005800a002a015c015000d00a61ef8006801b01a4006402788b602ca012c49d0051007e1f08006802f13ec0594013800e026c2d1862d0051003605b80bf014e01ec006400f8bf608a4b6b8363006d003600080bc800f001c05185b5003a001c05185b50055001e00980b7001a005c0598025000e039c2c8807d01ea01342fd802f0052395c29085bb0b72223c960922b2d8a009c398846b0976122c03f800f02f2480402e832901ed004e006801701ce16440e88032801b001c00b80e7001a462c01382d100ea00ca006c01701ce00340098e3b003d00361eb8017005a0034026402d816e039c05185a9005216ec00b8025005a029c06c80690dfa00e42178591245500e62fd861910263f1c38c402d87b2039c05185a90052000400b80b70b224b04915812b085e02bc93283610161009e2c889ae804b00e40734007800e039c0138011004a19ac002801c804b001c0738027002200b405980f3004a1a4c37d84f710bd009e013803c80570014015403d800e005c4b5857f01cd009e1eb80270b6a028a013c01d000f039c013800707c600140434027802e00340738027007316dc019c029005f16a40514027809a02cc00380f301ce009c02285bb005216a4063806f010614741148085082a1a2c1b0953d00d9009e05980f3004e02dc01780130cc500be01485a9013e019c0374027809a03cc019802f005216a406f80170166039c01380c9003f0f5c00f402f802e395c0174033802e036c04f85a9005200be00980770ee60cf2003c3d9000d00b606485b5019d0096073896b0b762222003c00707ba028c2da801c800f001c0498028800f035c07980e70b7616dc01c80b3000e0674012845b0091001e07385bb002e000407080f3000e00b405b86631932122c028402d807e02c2003c0e70b7602ac0038662804b02dc07980110c76013434586d30bb6014c4104017812216cc051400f88120384007400781ce003415085bb0c2e1b1c0798025051600b401780b70d76180400b85b7020600e43178821104620a441e94e7258602d4366848b09de131c26186271e6a00cc6c180070f0d00ce01e924305be08241fc40178542039c2db801701e500beb74804100c100b6345825101c50096363866a802f03c42d980ec801b039c0068071010d003622180e70cba01cc06685910b5248ac014400b80e60282001c00100160f6c001400b8002000c0058013004a03542d680d0801700943d84003804a022c04b8017016e374c006800300ca002c37181fb0b9e17443ad8e2f005a55d2005c065004a58d401795b105a6002c717402f8d421a04252963500ca374c0468025041e12e404d85d10eb6457c04e4003801a005c05b86a10006047c43886e32c6a1a0401780332ca500be0128d1f05a5000e0068017016e022c3508dd3004a011415e849b008e1b641a883490eb606f4371809b2c6a0b4c1f1802f0086043c00181412acd011e0068017016e0af40228fdb07c6010e0068017016e0484a728094801b005c05b8097011600941a68e2f008600341f0806b0dca1b8c04d963500c60bd404e400d804a02040064043802e02dc0da8078802f02c406b8031011a005c02380f301160a2c01286c7015e037404d804d0452180402180290096205c919404b84520ae41b187a10f8a20ac9cf95c706ba56bca8c880d01d2063c1f391e8808708a41b185210c3a1f14415835d0cfe2032018c0450189005e059804b008a011c0798043008e00c40458661008a025c01280e50186035c00b85af0159005e1f08045004a03bc02380f30c02011401280170dc2118c40588210c6a00841c8857d0aa5005e026804701e618041b289c307c201141a680250a2e14740148021019615f400b80d10f0a0304b05809d046a14ca060c42f0f56186204ec5410a8e05ec15a4097804a025c04e80e481530d8c1b080a8813b01142d78020812f01140128021004a011404d85a300520f8c2e5852101161984026804701e602cc01885f904b60114a72842f265a204c40f863508b60302049c5a901c901e601283e12909011e32f808a804b011401285bb008e015404e80290b4a164405c40258b76011c02a809d00f2004401285910541011e0238079872a015607d80d0808f1a842dd809500aa01e42e281fb10e20f2402340798b76183c37180930d01015635080110a12015403c86e304aa1a04ae5849b0b8e045a03ccdd30b8a01e202ac045012e01541f140fb8b76169c014409da402260c1ca81c301f500ae039809c802b00540154025802a009203fc01500fd03e600a82c681db005407640f3802a3022078c015050d026600a809881df0054a4440eb802a08c2073c0152931039600a87ce81c700542a740e1802a484a06fc015110d037600a88f081b7005449f40d9802a2bfa06bc0151709) (q (ReplayFast.packedGroup 3 0x2600d8000800b0014004805f0002110ca728001000a002402f92191216110c05281f70272051467380250045002600385a3000a2b9c01040018002001a001cae70009000600683db002a00241f0837b000600140058001018602bc01080e1001d00261bd8008801f013400290b70b46218c02f80ba801b0f7c062400980ba000e00f802f01ae000c02280f700620024079804d008a003405783630e02001400e8027000608a40a98323112e145c095868d23f202dc02b80350025002600383e1000e06b40178005009a002c4308031016e00440578045000a00742588003005a38b4409881d102a1f0441387b51076) (ReplayFast.packedGroup 1 0x3e00a40038005003a000401d83db000603ac00480f301f200cc00e84b70131)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39813 : (runProg 6 (evenMask 217) (s39813,get4 s39813 0) p39813).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h64 h76 h94 h96 h100 h111 h116 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have good : Claims4 f s39813 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z802 76),Z5043,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1594,(R (R (R Z5641 u32 32) u96 96) u124 124),Z1594,Z1594⟩,⟨(R u57 Z2518 57),Z7002,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R Z190 u100 100),Z4104,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z964,Z5202,Z964,Z964⟩,⟨Z1829,(R Z5745 u124 124),Z1829,Z1829⟩,⟨(R (R Z2766 u118 118) u125 125),Z7204,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4500 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u94 Z1119 94),Z5390,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2055,(R Z5850 u124 124),Z2055,Z2055⟩,⟨(R u57 Z3032 57),Z7457,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z594 76),Z4959,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5517 u32 32) u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2250,Z6865,Z2250,Z2250⟩,⟨Z3489,Z7717,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3786,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,(R Z5086 u124 124),Z864,Z864⟩,⟨(R u65 Z1695 65),(R Z5663 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2589 116),Z7042,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z289,Z4220,Z289,Z289⟩,⟨Z997,(R Z5249 u100 100),Z997,Z997⟩,⟨Z1905,Z5768,Z1905,Z1905⟩,⟨Z2853,Z7264,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z427 65),Z4596,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1165 71),(R Z5429 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),Z6717,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3255,Z7505,Z3255,Z3255⟩⟩,⟨⟨Z644,(R (R Z4985 u32 32) u96 96),Z644,Z644⟩,⟨Z1387,(R (R (R Z5593 u32 32) u96 96) u100 100),Z1387,Z1387⟩,⟨(R (R Z2346 u110 110) u125 125),Z6900,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3530,Z7804,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z903,(R (R Z5123 u32 32) u96 96),Z903,Z903⟩,⟨Z1746,(R Z5699 u100 100),Z1746,Z1746⟩,⟨(R u116 Z2645 116),Z7075,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4420,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1050,(R Z5312 u124 124),Z1050,Z1050⟩,⟨Z1963,(R Z5788 u124 124),Z1963,Z1963⟩,⟨Z2875,Z7298,Z2875,Z2875⟩⟩,⟨⟨(R u76 Z479 76),Z4904,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1206 u32 32),(R Z5447 u100 100),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6786,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3355,Z7587,Z3355,Z3355⟩⟩,⟨⟨Z689,Z5006,Z689,Z689⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5609 u32 32) u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u111 Z2433 111),Z6924,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3881,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,Z5157,Z935,Z935⟩,⟨Z1788,Z5716,Z1788,Z1788⟩,⟨(R u116 Z2705 116),Z7154,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4450 u32 32) u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1079,(R (R Z5351 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u71 Z2013 71),(R Z5826 u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7373,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z523 76),Z4932,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u57 Z1239 57),Z5484,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2223,Z6818,Z2223,Z2223⟩,⟨Z3424,Z7668,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z745 71),Z5022,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R Z5625 u32 32) u96 96),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u111 Z2453 111),Z6952,(R u111 Z2453 111),(R u111 Z2453 111)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3719,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z817 1),(R Z5049 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1601 u96 96),(R (R (R Z5645 u32 32) u96 96) u124 124),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u121 Z2542 121),Z7011,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4120,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z969,(R (R (R Z5235 u32 32) u96 96) u100 100),Z969,Z969⟩,⟨(R Z1839 u52 52),Z5751,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2771 u125 125),Z7227,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z369 71),Z4524,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1135 7),Z5396,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2070,(R Z5858 u124 124),Z2070,Z2070⟩,⟨(R u121 Z3056 121),Z7464,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4963,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5564 u124 124),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2259,Z6885,Z2259,Z2259⟩,⟨Z3500,Z7771,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3803,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z882,(R (R Z5102 u32 32) u96 96),Z882,Z882⟩,⟨(R u65 Z1703 65),(R (R Z5670 u100 100) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7054,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z295,Z4284,Z295,Z295⟩,⟨(R u116 Z1003 116),(R Z5266 u124 124),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z1919,Z5773,Z1919,Z1919⟩,⟨Z2859,Z7268,Z2859,Z2859⟩⟩,⟨⟨Z436,Z4624,Z436,Z436⟩,⟨(R u71 Z1172 71),(R (R Z5434 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2123 121),Z6724,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3318,Z7518,Z3318,Z3318⟩⟩,⟨⟨Z650,(R (R (R Z4989 u32 32) u96 96) u124 124),Z650,Z650⟩,⟨(R Z1391 u92 92),(R (R (R Z5597 u32 32) u96 96) u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6905,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3547,Z7818,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3840,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z908,(R Z5127 u100 100),Z908,Z908⟩,⟨Z1758,(R Z5704 u100 100),Z1758,Z1758⟩,⟨(R u116 Z2649 116),Z7111,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4430 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1058,(R Z5338 u124 124),Z1058,Z1058⟩,⟨(R (R Z1975 u110 110) u118 118),Z5796,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2888,Z7303,Z2888,Z2888⟩⟩,⟨⟨Z484,Z4911,Z484,Z484⟩,⟨Z1215,Z5465,Z1215,Z1215⟩,⟨(R (R Z2188 u110 110) u122 122),Z6795,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3373,Z7604,Z3373,Z3373⟩⟩,⟨⟨Z705,(R Z5010 u124 124),Z705,Z705⟩,⟨(R u94 Z1475 94),(R (R Z5613 u32 32) u96 96),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u111 Z2438 111),Z6928,(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3886,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z942,(R Z5170 u124 124),Z942,Z942⟩,⟨Z1805,(R Z5723 u124 124),Z1805,Z1805⟩,⟨(R (R u116 (R Z2716 u100 100) 116) u124 124),Z7169,(R (R u116 (R Z2716 u100 100) 116) u124 124),(R (R u116 (R Z2716 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4456 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5356 u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5833 u124 124),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u121 Z2961 121),Z7384,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z535,Z4942,Z535,Z535⟩,⟨(R u121 Z1268 121),(R Z5492 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2230,Z6834,Z2230,Z2230⟩,⟨Z3430,Z7681,Z3430,Z3430⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z5030,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1565,(R (R Z5629 u32 32) u96 96),Z1565,Z1565⟩,⟨Z2472,Z6971,Z2472,Z2472⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R (R Z5060 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1605,(R (R Z5649 u32 32) u96 96),Z1605,Z1605⟩,⟨(R u121 Z2550 121),Z7018,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4140 u32 32) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z973,(R (R Z5239 u32 32) u96 96),Z973,Z973⟩,⟨Z1894,Z5756,Z1894,Z1894⟩,⟨Z2828,Z7241,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z389 1),Z4560,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1143 7),Z5402,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2078 u100 100),(R Z5866 u124 124),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z3060 121),Z7473,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z620,Z4971,Z620,Z620⟩,⟨(R u28 Z1349 28),(R Z5582 u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u76 Z2281 76),Z6889,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3506,Z7778,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3821,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z888,(R (R (R Z5115 u32 32) u96 96) u100 100),Z888,Z888⟩,⟨Z1723,(R Z5676 u100 100),Z1723,Z1723⟩,⟨(R Z2635 u52 52),Z7060,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4320 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u116 Z1012 116),(R Z5275 u124 124),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1924,Z5780,Z1924,Z1924⟩,⟨Z2864,Z7277,Z2864,Z2864⟩⟩,⟨⟨(R Z461 u12 12),Z4646,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1182,(R (R Z5438 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2131,Z6755,Z2131,Z2131⟩,⟨Z3324,Z7538,Z3324,Z3324⟩⟩,⟨⟨Z654,(R Z4993 u100 100),Z654,Z654⟩,⟨(R u28 Z1398 28),(R (R Z5601 u32 32) u96 96),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6911,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3566,Z7829,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z912,Z5138,Z912,Z912⟩,⟨(R Z1762 u100 100),Z5708,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2656,Z7123,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4438 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1067,(R (R Z5343 u32 32) u96 96),Z1067,Z1067⟩,⟨(R u7 Z1984 7),(R Z5809 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 Z2910 116),Z7332,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z506,Z4915,Z506,Z506⟩,⟨Z1227,Z5472,Z1227,Z1227⟩,⟨(R Z2212 u47 47),Z6807,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3382,Z7614,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z716 7),Z5014,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1485,(R (R Z5617 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u111 Z2443 111),Z6935,(R u111 Z2443 111),(R u111 Z2443 111)⟩,Z3611⟩⟩,⟨⟨⟨Z141,(R (R Z4072 u32 32) u96 96),Z141,Z141⟩,⟨Z947,(R Z5181 u124 124),Z947,Z947⟩,⟨(R Z1816 u100 100),(R Z5730 u124 124),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2735,Z7184,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4461 u32 32) u96 96) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u94 Z1104 94),Z5373,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2035,(R Z5841 u124 124),Z2035,Z2035⟩,⟨Z3018,Z7433,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z576 76),Z4947,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u121 Z1276 121),(R Z5504 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2235,Z6849,Z2235,Z2235⟩,⟨Z3446,Z7701,Z3446,Z3446⟩⟩,⟨⟨(R (R Z781 u12 12) u32 32),Z5035,(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨(R Z1574 u32 32),(R (R Z5633 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u111 Z2489 111),Z6981,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3780,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),Z5064,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1672 1),(R Z5653 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7027,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z269,(R Z4184 u124 124),Z269,Z269⟩,⟨(R u28 Z981 28),(R (R Z5243 u32 32) u96 96),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1899,Z5761,Z1899,Z1899⟩,⟨Z2839,Z7257,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z418 65),(R Z4584 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1149 7),(R Z5413 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),(R Z5872 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7485,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z632,(R (R Z4981 u32 32) u96 96),Z632,Z632⟩,⟨Z1381,(R (R (R Z5589 u32 32) u96 96) u100 100),Z1381,Z1381⟩,⟨(R u111 Z2332 111),Z6894,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3522,Z7793,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3826,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z894,(R (R Z5119 u32 32) u96 96),Z894,Z894⟩,⟨Z1734,(R Z5689 u100 100),Z1734,Z1734⟩,⟨(R u116 Z2640 116),Z7069,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4372 u32 32) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1032,(R Z5296 u124 124),Z1032,Z1032⟩,⟨Z1937,(R Z5784 u124 124),Z1937,Z1937⟩,⟨Z2869,Z7289,Z2869,Z2869⟩⟩,⟨⟨(R u76 Z470 76),(R Z4704 u124 124),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1198,(R (R Z5442 u32 32) u96 96),Z1198,Z1198⟩,⟨(R Z2160 u58 58),Z6764,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3335,Z7571,Z3335,Z3335⟩⟩,⟨⟨(R u94 Z681 94),Z5002,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R Z5605 u32 32) u96 96),(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R u28 (R Z1417 u12 12) 28) u32 32)⟩,⟨(R u111 Z2429 111),Z6918,(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z916,Z5149,Z916,Z916⟩,⟨Z1771,Z5712,Z1771,Z1771⟩,⟨Z2665,Z7144,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4445 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1074,(R (R Z5347 u32 32) u96 96),Z1074,Z1074⟩,⟨(R u7 Z1996 7),Z5817,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7362,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4924 u32 32) u96 96),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1232 u96 96),(R Z5479 u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2217,Z6812,Z2217,Z2217⟩,⟨Z3388,Z7638,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z736 71),Z5018,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z5621 u32 32) u96 96),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u111 Z2449 111),Z6941,(R u111 Z2449 111),(R u111 Z2449 111)⟩,Z3633⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4088,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z954,(R Z5192 u124 124),Z954,Z954⟩,⟨Z1822,Z5735,Z1822,Z1822⟩,⟨Z2757,Z7195,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4468 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u94 Z1110 94),Z5381,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2044,Z5846,Z2044,Z2044⟩,⟨(R u57 Z3022 57),Z7443,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z583 76),Z4955,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1282,(R (R Z5510 u32 32) u96 96),Z1282,Z1282⟩,⟨Z2244,Z6856,Z2244,Z2244⟩,⟨Z3471,Z7708,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z791 76),Z5039,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1579,(R (R Z5637 u32 32) u96 96),Z1579,Z1579⟩,⟨(R u57 Z2509 57),Z6987,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z808 u96 96),Z5044,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1597,(R (R Z5642 u32 32) u96 96),Z1597,Z1597⟩,⟨(R u121 Z2535 121),Z7005,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4108,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z966,(R Z5206 u124 124),Z966,Z966⟩,⟨Z1831,Z5747,Z1831,Z1831⟩,⟨(R (R Z2767 u118 118) u125 125),Z7215,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4501 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1125 u118 118),Z5392,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2058,Z5851,Z2058,Z2058⟩,⟨(R u57 Z3033 57),Z7460,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4960,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u94 Z1319 94),(R (R Z5518 u32 32) u96 96),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2253,Z6868,Z2253,Z2253⟩,⟨Z3491,Z7726,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3787,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z875,(R (R Z5089 u32 32) u96 96),Z875,Z875⟩,⟨(R u65 Z1698 65),(R Z5664 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2590 116),Z7045,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z291,(R Z4248 u124 124),Z291,Z291⟩,⟨Z999,(R Z5251 u100 100),Z999,Z999⟩,⟨Z1909,Z5770,Z1909,Z1909⟩,⟨Z2854,Z7265,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z428 65),Z4604,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1167 71),(R (R (R Z5431 u32 32) u96 96) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),Z6719,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u111 Z3256 111),Z7508,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z646,(R (R Z4986 u32 32) u96 96),Z646,Z646⟩,⟨(R Z1388 u92 92),(R (R (R Z5594 u32 32) u96 96) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6901,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3534,Z7808,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3833,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z904,(R (R Z5124 u32 32) u96 96),Z904,Z904⟩,⟨Z1755,(R Z5701 u100 100),Z1755,Z1755⟩,⟨(R u116 Z2646 116),Z7077,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4422 u32 32) u96 96) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1053,(R (R Z5314 u32 32) u96 96),Z1053,Z1053⟩,⟨(R (R Z1971 u110 110) u118 118),Z5789,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2876,Z7299,Z2876,Z2876⟩⟩,⟨⟨(R u76 Z480 76),Z4905,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1207 u32 32),(R (R Z5452 u100 100) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6788,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3357,Z7597,Z3357,Z3357⟩⟩,⟨⟨(R u94 Z692 94),Z5007,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5610 u32 32) u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u111 Z2434 111),Z6925,(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3882,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z938,Z5161,Z938,Z938⟩,⟨Z1789,Z5717,Z1789,Z1789⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u124 124),Z7157,(R (R u116 (R Z2713 u100 100) 116) u124 124),(R (R u116 (R Z2713 u100 100) 116) u124 124)⟩⟩,⟨⟨Z334,(R (R Z4451 u32 32) u96 96),Z334,Z334⟩,⟨Z1082,(R Z5352 u100 100),Z1082,Z1082⟩,⟨(R u71 Z2016 71),Z5828,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),Z7378,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4935 u124 124),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u57 Z1242 57),Z5487,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,Z6831,Z2224,Z2224⟩,⟨Z3425,Z7669,Z3425,Z3425⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z5023,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R (R u94 Z1547 94) u96 96),(R (R Z5626 u32 32) u96 96),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2454,Z6955,Z2454,Z2454⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3722,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R Z5052 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1602 u96 96),(R (R Z5646 u32 32) u96 96),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u121 Z2544 121),Z7012,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4124,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z970,(R (R Z5236 u32 32) u96 96),Z970,Z970⟩,⟨Z1871,(R Z5752 u124 124),Z1871,Z1871⟩,⟨Z2825,Z7231,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z370 71),Z4528,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1137 7),Z5398,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2071,(R Z5860 u124 124),Z2071,Z2071⟩,⟨(R u121 Z3057 121),Z7467,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z599,(R Z4964 u124 124),Z599,Z599⟩,⟨Z1341,Z5566,Z1341,Z1341⟩,⟨Z2269,Z6886,Z2269,Z2269⟩,⟨Z3501,Z7772,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3805,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z885,Z5106,Z885,Z885⟩,⟨(R u65 Z1704 65),(R Z5671 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z7055,Z2613,Z2613⟩⟩,⟨⟨Z296,Z4288,Z296,Z296⟩,⟨(R u116 Z1006 116),Z5268,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1920,Z5776,Z1920,Z1920⟩,⟨Z2860,Z7271,Z2860,Z2860⟩⟩,⟨⟨Z440,Z4628,Z440,Z440⟩,⟨(R u71 Z1174 71),(R (R Z5435 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2125 121),Z6726,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3319,Z7531,Z3319,Z3319⟩⟩,⟨⟨Z651,(R (R Z4990 u32 32) u96 96),Z651,Z651⟩,⟨(R Z1392 u92 92),(R (R Z5598 u32 32) u96 96),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6906,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3548,Z7822,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z909,(R Z5131 u100 100),Z909,Z909⟩,⟨(R Z1759 u100 100),(R (R Z5705 u100 100) u124 124),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2651,Z7117,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4432 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1060,(R (R (R Z5340 u32 32) u96 96) u100 100),Z1060,Z1060⟩,⟨(R (R Z1976 u110 110) u118 118),Z5797,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7309,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z486,Z4912,Z486,Z486⟩,⟨Z1220,Z5466,Z1220,Z1220⟩,⟨Z2189,Z6799,Z2189,Z2189⟩,⟨Z3375,Z7605,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z707 7),Z5011,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u94 Z1476 94),(R (R Z5614 u32 32) u96 96),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u111 Z2439 111),Z6932,(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3606⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3927 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,Z5171,Z943,Z943⟩,⟨(R Z1813 u100 100),Z5726,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R u116 (R Z2717 u100 100) 116) u124 124),Z7173,(R (R u116 (R Z2717 u100 100) 116) u124 124),(R (R u116 (R Z2717 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4458 u32 32) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5361 u100 100) u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),(R Z5835 u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),Z7388,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z545,Z4944,Z545,Z545⟩,⟨(R u121 Z1270 121),(R Z5497 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u111 Z2232 111),Z6835,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3441,Z7684,Z3441,Z3441⟩⟩,⟨⟨Z758,Z5031,Z758,Z758⟩,⟨Z1566,(R (R (R Z5630 u32 32) u96 96) u124 124),Z1566,Z1566⟩,⟨(R (R Z2479 u47 47) u64 64),Z6975,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R Z5061 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1659,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1659,Z1659⟩,⟨(R u121 Z2551 121),Z7021,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z247,(R Z4144 u100 100),Z247,Z247⟩,⟨(R u28 Z975 28),(R (R Z5240 u32 32) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1895,Z5757,Z1895,Z1895⟩,⟨Z2830,Z7243,Z2830,Z2830⟩⟩,⟨⟨(R u1 Z392 1),Z4562,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1145 7),(R Z5406 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2079 u100 100),(R Z5868 u124 124),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R Z3069 u124 124),Z7475,(R Z3069 u124 124),(R Z3069 u124 124)⟩⟩,⟨⟨Z621,Z4973,Z621,Z621⟩,⟨Z1358,(R Z5586 u124 124),Z1358,Z1358⟩,⟨(R (R Z2289 u100 100) u124 124),Z6890,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3517,Z7781,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z890,(R (R Z5116 u32 32) u96 96),Z890,Z890⟩,⟨Z1724,(R (R Z5678 u100 100) u124 124),Z1724,Z1724⟩,⟨(R Z2636 u52 52),Z7061,(R Z2636 u52 52),(R Z2636 u52 52)⟩⟩,⟨⟨(R u7 Z305 7),Z4344,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u116 Z1015 116),Z5286,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z1925,(R Z5781 u124 124),Z1925,Z1925⟩,⟨Z2865,Z7278,Z2865,Z2865⟩⟩,⟨⟨(R Z462 u12 12),Z4648,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1183,(R (R Z5439 u32 32) u96 96),Z1183,Z1183⟩,⟨Z2136,Z6756,Z2136,Z2136⟩,⟨Z3325,Z7548,Z3325,Z3325⟩⟩,⟨⟨Z657,(R Z4994 u100 100),Z657,Z657⟩,⟨(R u28 Z1403 28),(R (R Z5602 u32 32) u96 96),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6912,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3568,Z7836,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z913,Z5139,Z913,Z913⟩,⟨Z1763,Z5709,Z1763,Z1763⟩,⟨Z2657,Z7127,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4440 u32 32) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1070,(R (R Z5344 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u7 Z1987 7),Z5810,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 Z2911 116),Z7337,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4919 u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1229 u96 96),Z5473,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2213,Z6809,Z2213,Z2213⟩,⟨Z3384,Z7634,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z719 7),Z5015,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1487,(R (R Z5618 u32 32) u96 96),Z1487,Z1487⟩,⟨(R u111 Z2444 111),Z6937,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3613⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4076 u100 100),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z948,(R Z5185 u124 124),Z948,Z948⟩,⟨Z1817,Z5731,Z1817,Z1817⟩,⟨(R (R Z2740 u54 54) u61 61),Z7191,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4462 u32 32) u96 96) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1105,Z5374,Z1105,Z1105⟩,⟨Z2038,Z5843,Z2038,Z2038⟩,⟨(R u57 Z3019 57),Z7436,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4950 u124 124),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z1277 121),Z5505,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2239,Z6851,Z2239,Z2239⟩,⟨Z3447,Z7704,Z3447,Z3447⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z5036,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R Z1575 u32 32),(R (R Z5634 u32 32) u96 96),(R Z1575 u32 32),(R Z1575 u32 32)⟩,⟨Z2498,Z6983,Z2498,Z2498⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3782,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),Z5069,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),(R Z5655 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7030,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z270,(R (R Z4202 u32 32) u96 96),Z270,Z270⟩,⟨Z982,(R (R (R Z5245 u32 32) u96 96) u124 124),Z982,Z982⟩,⟨Z1900,Z5762,Z1900,Z1900⟩,⟨Z2848,Z7258,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z421 65),Z4588,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1158 71),(R Z5417 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),Z6713,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7490,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z635,(R (R Z4982 u32 32) u96 96),Z635,Z635⟩,⟨Z1384,(R (R (R Z5590 u32 32) u96 96) u100 100),Z1384,Z1384⟩,⟨(R u111 Z2334 111),Z6895,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3524,Z7798,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z897,(R (R Z5120 u32 32) u96 96),Z897,Z897⟩,⟨Z1735,(R (R Z5691 u100 100) u124 124),Z1735,Z1735⟩,⟨(R u116 Z2642 116),Z7070,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4376 u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1044,(R Z5301 u124 124),Z1044,Z1044⟩,⟨Z1951,Z5785,Z1951,Z1951⟩,⟨Z2872,Z7293,Z2872,Z2872⟩⟩,⟨⟨Z476,(R Z4716 u124 124),Z476,Z476⟩,⟨(R Z1203 u32 32),(R Z5444 u100 100),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2164,Z6772,Z2164,Z2164⟩,⟨Z3351,Z7581,Z3351,Z3351⟩⟩,⟨⟨Z683,Z5003,Z683,Z683⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R (R Z5606 u32 32) u96 96) u124 124),(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,⟨(R u111 Z2430 111),Z6919,(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,Z5150,Z917,Z917⟩,⟨Z1773,Z5713,Z1773,Z1773⟩,⟨(R u116 Z2693 116),Z7145,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4446 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1075,(R (R Z5348 u32 32) u96 96),Z1075,Z1075⟩,⟨(R u71 Z2007 71),Z5818,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2939 57),Z7366,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z519,Z4926,Z519,Z519⟩,⟨(R Z1233 u96 96),Z5480,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u111 Z2220 111),Z6813,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3390,Z7639,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z739 71),(R Z5019 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R Z5622 u32 32) u96 96),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u111 Z2450 111),Z6942,(R u111 Z2450 111),(R u111 Z2450 111)⟩,Z3635⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4092,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z956,(R (R Z5195 u32 32) u96 96),Z956,Z956⟩,⟨Z1823,(R Z5736 u124 124),Z1823,Z1823⟩,⟨Z2758,Z7197,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z362 71),(R Z4469 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u94 Z1113 94),Z5382,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2047,Z5847,Z2047,Z2047⟩,⟨(R u57 Z3029 57),Z7453,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z587 76),Z4956,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1288,(R (R Z5511 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2245,Z6858,Z2245,Z2245⟩,⟨Z3472,Z7711,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z795 76),(R Z5040 u124 124),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1590,(R (R Z5638 u32 32) u96 96),Z1590,Z1590⟩,⟨(R u57 Z2512 57),Z6988,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3716,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,(R Z5045 u124 124),Z811,Z811⟩,⟨Z1598,(R (R Z5643 u32 32) u96 96),Z1598,Z1598⟩,⟨(R u121 Z2538 121),Z7008,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4112,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z967,(R (R Z5209 u32 32) u96 96),Z967,Z967⟩,⟨Z1833,(R Z5748 u124 124),Z1833,Z1833⟩,⟨(R (R Z2769 u118 118) u125 125),Z7218,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4508 u100 100) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1129,Z5394,Z1129,Z1129⟩,⟨Z2059,(R Z5852 u124 124),Z2059,Z2059⟩,⟨(R u57 Z3034 57),Z7461,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4961,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u94 Z1320 94),(R (R (R Z5519 u32 32) u96 96) u124 124),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2254,Z6874,Z2254,Z2254⟩,⟨Z3495,Z7729,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3789,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z877,(R Z5090 u100 100),Z877,Z877⟩,⟨(R u65 Z1700 65),(R Z5665 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2596,Z7046,Z2596,Z2596⟩⟩,⟨⟨Z292,(R (R Z4262 u32 32) u96 96),Z292,Z292⟩,⟨(R u116 Z1000 116),Z5260,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1911,Z5771,Z1911,Z1911⟩,⟨Z2855,Z7266,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z430 65),(R Z4616 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1169 71),(R (R Z5432 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),Z6720,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u111 Z3257 111),Z7513,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z647,(R (R Z4987 u32 32) u96 96),Z647,Z647⟩,⟨(R Z1389 u92 92),(R (R (R Z5595 u32 32) u96 96) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6902,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3545,Z7811,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3835,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z905,(R (R (R Z5125 u32 32) u96 96) u124 124),Z905,Z905⟩,⟨Z1756,(R Z5702 u100 100),Z1756,Z1756⟩,⟨(R u116 Z2647 116),Z7078,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4424 u32 32) u96 96) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1054,(R Z5325 u124 124),Z1054,Z1054⟩,⟨(R Z1973 u118 118),(R Z5794 u124 124),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2877,Z7300,Z2877,Z2877⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4908 u32 32) u96 96),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1209,Z5456,Z1209,Z1209⟩,⟨(R Z2186 u122 122),Z6793,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3359,Z7598,Z3359,Z3359⟩⟩,⟨⟨(R u94 Z695 94),Z5008,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5611 u32 32) u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u111 Z2435 111),Z6926,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3883,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z940,(R Z5163 u124 124),Z940,Z940⟩,⟨Z1790,Z5718,Z1790,Z1790⟩,⟨(R (R u116 Z2714 116) u124 124),Z7158,(R (R u116 Z2714 116) u124 124),(R (R u116 Z2714 116) u124 124)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4452 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1088,(R Z5353 u100 100),Z1088,Z1088⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z5830 u124 124),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u121 Z2956 121),Z7379,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z526 76),Z4937,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u57 Z1248 57),Z5488,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2226 111),Z6832,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3427,Z7672,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z748 71),(R Z5027 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1553,(R (R Z5627 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u46 Z2465 46),Z6964,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z5054 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1603 u96 96),(R (R Z5647 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 Z2547 121),Z7015,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4138 u32 32) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z971,(R (R Z5237 u32 32) u96 96),Z971,Z971⟩,⟨Z1879,Z5753,Z1879,Z1879⟩,⟨Z2826,Z7237,Z2826,Z2826⟩⟩,⟨⟨Z386,(R Z4548 u124 124),Z386,Z386⟩,⟨(R u7 Z1139 7),Z5400,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2072,(R Z5862 u124 124),Z2072,Z2072⟩,⟨(R u121 Z3058 121),Z7469,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z609,(R (R Z4966 u32 32) u96 96),Z609,Z609⟩,⟨(R u28 Z1346 28),(R Z5570 u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u76 Z2272 76),Z6887,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3503,Z7775,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3806,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z886,Z5111,Z886,Z886⟩,⟨Z1706,(R Z5672 u100 100),Z1706,Z1706⟩,⟨Z2632,Z7056,Z2632,Z2632⟩⟩,⟨⟨Z297,(R Z4308 u124 124),Z297,Z297⟩,⟨Z1008,Z5270,Z1008,Z1008⟩,⟨Z1921,(R Z5777 u124 124),Z1921,Z1921⟩,⟨Z2862,Z7273,Z2862,Z2862⟩⟩,⟨⟨Z450,Z4632,Z450,Z450⟩,⟨(R u71 Z1175 71),(R (R Z5436 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),Z6732,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3320,Z7532,Z3320,Z3320⟩⟩,⟨⟨Z652,(R Z4991 u100 100),Z652,Z652⟩,⟨Z1393,(R (R Z5599 u32 32) u96 96),Z1393,Z1393⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6909,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3550,Z7823,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z910,(R Z5134 u100 100),Z910,Z910⟩,⟨(R Z1760 u100 100),(R Z5706 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2652,Z7120,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4434 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1062,(R (R Z5341 u32 32) u96 96),Z1062,Z1062⟩,⟨Z1977,(R Z5800 u124 124),Z1977,Z1977⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7316,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z491,Z4913,Z491,Z491⟩,⟨Z1221,Z5469,Z1221,Z1221⟩,⟨Z2198,Z6802,Z2198,Z2198⟩,⟨Z3376,Z7607,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z710 7),Z5012,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u94 Z1478 94),(R (R (R Z5615 u32 32) u96 96) u124 124),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u111 Z2440 111),Z6933,(R u111 Z2440 111),(R u111 Z2440 111)⟩,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4064,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z944,(R Z5176 u124 124),Z944,Z944⟩,⟨(R Z1814 u100 100),Z5727,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R u116 (R Z2718 u100 100) 116) u124 124),Z7179,(R (R u116 (R Z2718 u100 100) 116) u124 124),(R (R u116 (R Z2718 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4459 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5368,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z5837 u124 124),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u121 Z2963 121),Z7419,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4945,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u121 Z1271 121),(R Z5501 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u111 Z2233 111),Z6838,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3443,Z7697,Z3443,Z3443⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5032,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1568,(R (R Z5631 u32 32) u96 96),Z1568,Z1568⟩,⟨(R u111 Z2485 111),Z6976,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),Z5062,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),(R (R Z5651 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2556,Z7022,Z2556,Z2556⟩⟩,⟨⟨Z267,Z4172,Z267,Z267⟩,⟨Z976,(R (R Z5241 u32 32) u96 96),Z976,Z976⟩,⟨Z1897,(R Z5759 u124 124),Z1897,Z1897⟩,⟨Z2833,Z7244,Z2833,Z2833⟩⟩,⟨⟨(R u1 Z398 1),Z4564,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1146 7),Z5407,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2081 u100 100),(R Z5869 u124 124),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7479,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z625,(R (R (R Z4979 u32 32) u96 96) u100 100),Z625,Z625⟩,⟨Z1378,(R (R (R Z5587 u32 32) u96 96) u100 100),Z1378,Z1378⟩,⟨Z2295,Z6892,Z2295,Z2295⟩,⟨Z3519,Z7787,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3824,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z891,(R (R Z5117 u32 32) u96 96),Z891,Z891⟩,⟨Z1726,(R Z5679 u100 100),Z1726,Z1726⟩,⟨(R Z2637 u52 52),Z7064,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4364 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1017 u92 92),(R Z5290 u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1928,Z5782,Z1928,Z1928⟩,⟨Z2866,Z7283,Z2866,Z2866⟩⟩,⟨⟨(R u76 Z467 76),Z4652,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1186,(R (R Z5440 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u46 Z2141 46),Z6757,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3326,Z7551,Z3326,Z3326⟩⟩,⟨⟨Z663,(R Z4999 u100 100),Z663,Z663⟩,⟨(R u28 Z1409 28),(R (R Z5603 u32 32) u96 96),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6913,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3570,Z7845,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3862,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z914,Z5141,Z914,Z914⟩,⟨(R Z1764 u100 100),Z5710,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2658,Z7137,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4442 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1072,(R (R Z5345 u32 32) u96 96),Z1072,Z1072⟩,⟨(R u7 Z1990 7),(R Z5812 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2914,Z7339,Z2914,Z2914⟩⟩,⟨⟨(R Z515 u12 12),Z4920,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1230 u96 96),Z5474,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2214 u47 47),Z6810,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3385,Z7635,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z722 7),Z5016,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1499 u125 125),(R (R Z5619 u32 32) u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u111 Z2446 111),Z6938,(R u111 Z2446 111),(R u111 Z2446 111)⟩,Z3620⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4080,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z950,(R Z5188 u124 124),Z950,Z950⟩,⟨Z1819,Z5732,Z1819,Z1819⟩,⟨(R (R Z2741 u54 54) u61 61),Z7193,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4464 u32 32) u96 96) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u94 Z1107 94),Z5377,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2041,Z5844,Z2041,Z2041⟩,⟨(R u57 Z3020 57),Z7437,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4953 u32 32) u96 96),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u121 Z1279 121),(R Z5508 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,Z6852,Z2242,Z2242⟩,⟨Z3469,Z7705,Z3469,Z3469⟩⟩,⟨⟨(R (R Z784 u12 12) u32 32),Z5037,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨(R Z1576 u32 32),(R (R Z5635 u32 32) u96 96),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6984,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3783,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R Z5071 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1692 65),(R Z5660 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7033,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z286,(R (R Z4204 u32 32) u96 96),Z286,Z286⟩,⟨(R u28 Z984 28),(R (R Z5246 u32 32) u96 96),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1902,(R Z5766 u124 124),Z1902,Z1902⟩,⟨Z2850,Z7260,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z422 65),Z4592,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1161 71),(R (R Z5418 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),Z6715,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z7494,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z638,(R (R Z4983 u32 32) u96 96),Z638,Z638⟩,⟨Z1385,(R (R (R Z5591 u32 32) u96 96) u100 100),Z1385,Z1385⟩,⟨(R u111 Z2336 111),Z6896,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3525,Z7799,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3828,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z899,(R (R Z5121 u32 32) u96 96),Z899,Z899⟩,⟨Z1743,(R Z5692 u100 100),Z1743,Z1743⟩,⟨(R u116 Z2643 116),Z7073,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4408,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1046,(R Z5305 u124 124),Z1046,Z1046⟩,⟨Z1954,(R Z5786 u124 124),Z1954,Z1954⟩,⟨Z2873,Z7294,Z2873,Z2873⟩⟩,⟨⟨(R u76 Z477 76),(R Z4724 u124 124),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1204 u32 32),(R Z5445 u100 100),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2171,Z6775,Z2171,Z2171⟩,⟨Z3352,Z7582,Z3352,Z3352⟩⟩,⟨⟨(R u94 Z684 94),Z5004,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1447,(R (R Z5607 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u111 Z2431 111),Z6920,(R u111 Z2431 111),(R u111 Z2431 111)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z924,(R Z5155 u124 124),Z924,Z924⟩,⟨Z1782,Z5714,Z1782,Z1782⟩,⟨(R u116 Z2696 116),Z7151,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4447 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1076,(R (R Z5349 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u71 Z2010 71),(R Z5821 u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),Z7369,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z520 76),Z4929,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1234 u96 96),Z5481,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u111 Z2221 111),Z6814,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3415,Z7652,Z3415,Z3415⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),Z5020,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R (R (R Z5623 u32 32) u96 96) u124 124),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u111 Z2451 111),Z6945,(R u111 Z2451 111),(R u111 Z2451 111)⟩,Z3642⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4096,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z958,Z5198,Z958,Z958⟩,⟨Z1825,(R Z5741 u124 124),Z1825,Z1825⟩,⟨Z2761,Z7198,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z363 71),(R Z4472 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1114,Z5383,Z1114,Z1114⟩,⟨Z2052,(R Z5848 u124 124),Z2052,Z2052⟩,⟨(R u57 Z3030 57),Z7454,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z590 76),Z4957,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u28 Z1290 28),(R (R Z5513 u32 32) u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2247,Z6859,Z2247,Z2247⟩,⟨Z3473,Z7713,Z3473,Z3473⟩⟩,⟨⟨(R u76 Z797 76),Z5041,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1591,(R (R Z5639 u32 32) u96 96),Z1591,Z1591⟩,⟨(R u57 Z2515 57),Z6991,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3718,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),Z5048,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1600 u96 96),(R (R Z5644 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z2541 121),Z7009,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4116 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z968,(R (R Z5222 u32 32) u96 96),Z968,Z968⟩,⟨Z1836,(R Z5750 u124 124),Z1836,Z1836⟩,⟨(R (R Z2770 u118 118) u125 125),Z7223,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z4516,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1132 7),(R Z5395 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2064,(R Z5855 u124 124),Z2064,Z2064⟩,⟨(R u121 Z3055 121),Z7463,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4962,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u94 Z1331 94),Z5543,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2256,Z6884,Z2256,Z2256⟩,⟨Z3498,Z7769,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3801,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z879,Z5098,Z879,Z879⟩,⟨(R u65 Z1701 65),(R Z5668 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2602 116),Z7048,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z294,(R (R Z4264 u32 32) u96 96),Z294,Z294⟩,⟨Z1002,Z5262,Z1002,Z1002⟩,⟨Z1914,(R Z5772 u124 124),Z1914,Z1914⟩,⟨Z2856,Z7267,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z431 65),Z4620,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1171 71),(R (R Z5433 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2121 121),Z6723,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7515,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z649,(R (R Z4988 u32 32) u96 96),Z649,Z649⟩,⟨(R Z1390 u92 92),(R (R (R (R Z5596 u32 32) u96 96) u100 100) u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6903,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3546,Z7814,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3839,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z906,(R (R Z5126 u32 32) u96 96),Z906,Z906⟩,⟨Z1757,(R (R Z5703 u100 100) u124 124),Z1757,Z1757⟩,⟨(R u116 Z2648 116),Z7107,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4428 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1056,(R (R Z5327 u32 32) u96 96),Z1056,Z1056⟩,⟨(R (R Z1974 u110 110) u118 118),Z5795,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2878,Z7302,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z482 76),Z4910,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1212,Z5457,Z1212,Z1212⟩,⟨(R (R Z2187 u110 110) u122 122),Z6794,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3372,Z7601,Z3372,Z3372⟩⟩,⟨⟨(R Z700 u110 110),Z5009,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u94 Z1474 94),(R (R Z5612 u32 32) u96 96),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R u111 Z2437 111),Z6927,(R u111 Z2437 111),(R u111 Z2437 111)⟩,Z3594⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3884,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z941,Z5165,Z941,Z941⟩,⟨Z1791,Z5722,Z1791,Z1791⟩,⟨(R u116 (R Z2715 u100 100) 116),Z7166,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4454 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5355 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),Z5831,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),Z7382,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4939 u32 32) u96 96),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u121 Z1265 121),Z5490,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u111 Z2228 111),Z6833,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3428,Z7673,Z3428,Z3428⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z5029,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1564,(R (R Z5628 u32 32) u96 96),Z1564,Z1564⟩,⟨(R u46 Z2469 46),Z6967,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3762,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R Z5056 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1604 u96 96),(R (R (R Z5648 u32 32) u96 96) u124 124),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u121 Z2548 121),Z7017,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4139 u32 32) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z972 28),(R (R Z5238 u32 32) u96 96),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1893,Z5754,Z1893,Z1893⟩,⟨Z2827,Z7240,Z2827,Z2827⟩⟩,⟨⟨Z387,Z4554,Z387,Z387⟩,⟨(R u7 Z1141 7),(R Z5401 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2076,(R Z5864 u124 124),Z2076,Z2076⟩,⟨(R u121 Z3059 121),Z7470,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z615,Z4969,Z615,Z615⟩,⟨(R u28 Z1347 28),(R Z5575 u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u76 Z2275 76),Z6888,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3505,Z7777,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3818,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z887,(R Z5113 u124 124),Z887,Z887⟩,⟨Z1712,(R Z5673 u100 100),Z1712,Z1712⟩,⟨(R Z2634 u52 52),Z7059,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z298,(R (R Z4318 u32 32) u96 96),Z298,Z298⟩,⟨(R u116 Z1009 116),Z5271,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z1923,Z5779,Z1923,Z1923⟩,⟨Z2863,Z7274,Z2863,Z2863⟩⟩,⟨⟨Z460,(R Z4644 u124 124),Z460,Z460⟩,⟨Z1177,(R (R Z5437 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u121 Z2128 121),Z6733,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3322,Z7535,Z3322,Z3322⟩⟩,⟨⟨Z653,(R Z4992 u100 100),Z653,Z653⟩,⟨(R u28 Z1396 28),(R (R Z5600 u32 32) u96 96),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6910,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3564,Z7826,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z911,(R (R Z5136 u100 100) u124 124),Z911,Z911⟩,⟨(R Z1761 u100 100),(R (R Z5707 u100 100) u124 124),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2655,Z7121,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4436 u32 32) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1064,(R (R Z5342 u32 32) u96 96),Z1064,Z1064⟩,⟨(R u7 Z1981 7),(R Z5805 u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7328,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z493,Z4914,Z493,Z493⟩,⟨Z1224,(R Z5471 u124 124),Z1224,Z1224⟩,⟨(R Z2210 u47 47),Z6806,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3378,Z7613,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z713 7),Z5013,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u94 Z1481 94),(R (R Z5616 u32 32) u96 96),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u111 Z2441 111),Z6934,(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4070 u32 32) u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z945,Z5177,Z945,Z945⟩,⟨(R Z1815 u100 100),Z5729,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2719,Z7183,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4460 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1103,(R Z5371 u124 124),Z1103,Z1103⟩,⟨Z2030,Z5839,Z2030,Z2030⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7423,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u76 Z574 76),Z4946,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u121 Z1274 121),Z5502,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u111 Z2234 111),Z6848,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3445,Z7698,Z3445,Z3445⟩⟩,⟨⟨(R Z780 u12 12),(R Z5034 u124 124),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1569,(R (R Z5632 u32 32) u96 96),Z1569,Z1569⟩,⟨(R u111 Z2487 111),Z6978,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),Z5063,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1666 1),(R (R (R Z5652 u32 32) u96 96) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z7023,Z2560,Z2560⟩⟩,⟨⟨Z268,Z4176,Z268,Z268⟩,⟨(R u28 Z978 28),(R (R Z5242 u32 32) u96 96),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1898,Z5760,Z1898,Z1898⟩,⟨Z2836,Z7247,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z415 65),Z4572,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1148 7),(R Z5410 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R Z5871 u124 124),Z2083,Z2083⟩,⟨Z3211,Z7482,Z3211,Z3211⟩⟩,⟨⟨Z629,(R (R Z4980 u32 32) u96 96),Z629,Z629⟩,⟨Z1379,(R (R (R Z5588 u32 32) u96 96) u100 100),Z1379,Z1379⟩,⟨(R u46 Z2304 46),Z6893,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3521,Z7790,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z35,Z3825,Z35,Z35⟩,⟨Z892,(R (R Z5118 u32 32) u96 96),Z892,Z892⟩,⟨Z1729,(R (R Z5685 u100 100) u124 124),Z1729,Z1729⟩,⟨(R Z2638 u52 52),Z7068,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4370 u32 32) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1023,Z5293,Z1023,Z1023⟩,⟨Z1931,Z5783,Z1931,Z1931⟩,⟨Z2868,Z7286,Z2868,Z2868⟩⟩,⟨⟨(R u76 Z469 76),(R Z4668 u124 124),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1195,(R (R (R Z5441 u32 32) u96 96) u124 124),Z1195,Z1195⟩,⟨(R u46 Z2154 46),Z6759,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3328,Z7567,Z3328,Z3328⟩⟩,⟨⟨Z680,(R (R Z5000 u100 100) u124 124),Z680,Z680⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R Z5604 u32 32) u96 96),(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨(R u111 Z2428 111),Z6916,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z915,(R Z5146 u124 124),Z915,Z915⟩,⟨Z1765,Z5711,Z1765,Z1765⟩,⟨Z2659,Z7141,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4444 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1073,(R (R Z5346 u32 32) u96 96),Z1073,Z1073⟩,⟨(R u7 Z1993 7),(R Z5816 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z2923 116),Z7349,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R Z517 u12 12),Z4921,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1231,Z5476,Z1231,Z1231⟩,⟨(R u111 Z2216 111),Z6811,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3386,Z7636,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z733 71),Z5017,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5620 u32 32) u96 96),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u111 Z2448 111),Z6939,(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3632⟩⟩,⟨⟨⟨Z164,Z4084,Z164,Z164⟩,⟨Z952,(R Z5190 u124 124),Z952,Z952⟩,⟨Z1820,Z5734,Z1820,Z1820⟩,⟨(R (R Z2744 u54 54) u61 61),Z7194,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4466 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1108,(R Z5380 u124 124),Z1108,Z1108⟩,⟨Z2042,(R Z5845 u124 124),Z2042,Z2042⟩,⟨(R u57 Z3021 57),Z7440,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4954 u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u121 Z1280 121),(R (R (R Z5509 u32 32) u96 96) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2243,Z6855,Z2243,Z2243⟩,⟨Z3470,Z7707,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z785 76),Z5038,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1578 u32 32),(R (R (R Z5636 u32 32) u96 96) u124 124),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2507,Z6985,Z2507,Z2507⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,(R (R Z5075 u32 32) u96 96),Z859,Z859⟩,⟨(R u65 Z1694 65),(R (R Z5661 u100 100) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7037,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z288,(R Z4208 u100 100),Z288,Z288⟩,⟨(R u28 Z987 28),(R Z5248 u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1903,Z5767,Z1903,Z1903⟩,⟨Z2852,Z7261,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z424 65),Z4594,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1163 71),Z5427,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2112 121),Z6716,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u111 Z3254 111),Z7497,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z641,(R (R Z4984 u32 32) u96 96),Z641,Z641⟩,⟨Z1386,(R (R (R Z5592 u32 32) u96 96) u100 100),Z1386,Z1386⟩,⟨Z2339,Z6897,Z2339,Z2339⟩,⟨Z3528,Z7802,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z902,(R (R Z5122 u32 32) u96 96),Z902,Z902⟩,⟨Z1744,(R Z5698 u100 100),Z1744,Z1744⟩,⟨(R u116 Z2644 116),Z7074,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4416 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1049,(R Z5308 u124 124),Z1049,Z1049⟩,⟨Z1957,Z5787,Z1957,Z1957⟩,⟨Z2874,Z7295,Z2874,Z2874⟩⟩,⟨⟨(R u76 Z478 76),(R Z4732 u124 124),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1205,(R Z5446 u100 100),Z1205,Z1205⟩,⟨Z2177,Z6785,Z2177,Z2177⟩,⟨Z3353,Z7584,Z3353,Z3353⟩⟩,⟨⟨(R u94 Z686 94),Z5005,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1461,(R (R Z5608 u32 32) u96 96),Z1461,Z1461⟩,⟨(R u111 Z2432 111),Z6923,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3586⟩⟩,⟨⟨⟨Z87,Z3880,Z87,Z87⟩,⟨Z926,Z5156,Z926,Z926⟩,⟨Z1787,(R Z5715 u124 124),Z1787,Z1787⟩,⟨(R u116 Z2699 116),Z7153,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4448 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1077,(R (R (R Z5350 u32 32) u96 96) u124 124),Z1077,Z1077⟩,⟨(R u111 (R u71 Z2012 71) 111),Z5822,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u57 Z2946 57),Z7370,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z522 76),Z4931,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1235,Z5482,Z1235,Z1235⟩,⟨(R u111 Z2222 111),Z6817,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3422,Z7659,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z742 71),Z5021,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R (R Z5624 u32 32) u96 96),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u111 Z2452 111),Z6950,(R u111 Z2452 111),(R u111 Z2452 111)⟩,Z3644⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4100,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z961,Z5201,Z961,Z961⟩,⟨Z1827,Z5744,Z1827,Z1827⟩,⟨Z2764,Z7203,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z364 71),(R Z4484 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u94 Z1116 94),(R Z5388 u124 124),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2053,Z5849,Z2053,Z2053⟩,⟨(R u57 Z3031 57),Z7456,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4958,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u28 Z1302 28),(R (R Z5515 u32 32) u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2248,Z6864,Z2248,Z2248⟩,⟨Z3488,Z7714,Z3488,Z3488⟩⟩,⟨⟨Z799,Z5042,Z799,Z799⟩,⟨Z1592,(R (R Z5640 u32 32) u96 96),Z1592,Z1592⟩,⟨(R u57 Z2516 57),Z7001,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39813 ok39813)
