import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s39061 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195179) (lf 90117) (lf 90117)) (node (lf 8191210140627843104918) (lf 8855392004271011168284) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11732696719070832541742) (lf 128657491050586) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 122610245099679) (lf 7674566191972782178324) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1138699) (lf 3424599) (lf 1138699) (lf 1138699)) (node (lf 10846928735012479320070) (lf 8412535047308448284716) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663051) (lf 8855464092651374805076) (lf 1663051) (lf 1663051)) (node (lf 16577847495) (lf 972891878788300822) (lf 16577847495) (lf 16577847495))) (node (node (lf 11879456909) (lf 3441023) (lf 11879456909) (lf 11879456909)) (node (lf 11879686315) (lf 918833288083767348) (lf 11879686315) (lf 11879686315)) (node (lf 16040845519) (lf 118760007491646) (lf 16040845519) (lf 16040845519)) (node (lf 62129856716849) (lf 7231979452087373643814) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14563942551) (lf 983047) (lf 14563942551) (lf 14563942551)) (node (lf 12550824099) (lf 12483231802) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 7453160222693544607756) (lf 119311441748119) (lf 119311441748119)) (lf 140204243271870))) (node (node (node (lf 1204359) (lf 3522869) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 8633850937998068514856) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 16107110512) (lf 1597507) (lf 1597507)) (node (lf 193520556703776) (lf 7674737328758622568468) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 112709673787525) (lf 3490145) (lf 112709673787525) (lf 112709673787525)) (node (lf 2751782921) (lf 131952938975276) (lf 2751782921) (lf 2751782921)) (node (lf 129207314800843) (lf 8855491115348650704982) (lf 129207314800843) (lf 129207314800843)) (node (lf 109412288176133265261609002) (lf 7231979445490303877146) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 14161191059) (lf 837764098019508268) (lf 14161191059) (lf 14161191059)) (node (lf 7449468971) (lf 1080962874669400116) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353743) (lf 6124994647185017716744) (lf 132506252353743) (lf 132506252353743)) (node (lf 974899) (lf 8781505956480817807402) (lf 974899) (lf 974899))) (node (node (lf 85232590831888008332066826) (lf 116557561659476) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638307581975) (lf 8634058113476532584506) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076770979996205891734) (lf 7305631306099873546252) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227913))) (node (node (node (lf 2483200005) (lf 3178821) (lf 2483200005) (lf 2483200005)) (node (lf 55528894275619) (lf 117659019165736) (lf 55528894275619) (lf 55528894275619)) (node (lf 55530505183301) (lf 123153356161096) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789635) (lf 7674566193072293806102) (lf 15369789635) (lf 15369789635))) (node (node (lf 385055) (lf 3285391) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 1008900882584829996) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531386380) (lf 1053965466160939104) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584194637) (lf 8781442900588476366880) (lf 7584194637) (lf 7584194637))) (node (node (lf 10537312403) (lf 12214919222) (lf 10537312403) (lf 10537312403)) (node (lf 26941189365801) (lf 12214796342) (lf 26941189365801) (lf 26941189365801)) (node (lf 6107619411) (lf 7231979435594699227144) (lf 6107619411) (lf 6107619411)) (node (lf 958565) (lf 972888581998198832) (lf 958565) (lf 958565))) (node (node (lf 15944730714125) (lf 756690507358601244) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120623145) (lf 14630469704) (lf 8120623145) (lf 8120623145)) (node (lf 122610245066907) (lf 972874285930905612) (lf 122610245066907) (lf 122610245066907)) (lf 3162391))) (node (node (node (lf 319495) (lf 3293515) (lf 319495) (lf 319495)) (node (lf 125906229469349) (lf 8634040089182418419752) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 8412724216084984234060) (lf 1630279) (lf 1630279)) (node (lf 15369789605) (lf 8781442895090918227990) (lf 15369789605) (lf 15369789605))) (node (node (lf 1695903) (lf 3424633) (lf 1695903) (lf 1695903)) (node (lf 8633859947400709554314) (lf 837768494790950964) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449747535) (lf 936825696562053132) (lf 7449747535) (lf 7449747535)) (node (lf 132507192090831) (lf 7010510435711887654948) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10256777044238822162438) (lf 14227767307) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1080961229026328744) (lf 1026920778652483638) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1531287650685304852) (lf 6272559594774731063308) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 206716307161204) (lf 1071975471321563198) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 2080595991) (lf 112160655638556) (lf 2080595991) (lf 2080595991)) (node (lf 105015911211163) (lf 119860995244116) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909938719) (lf 999917873928060940) (lf 52232909938719) (lf 52232909938719)) (lf 3178785)))) (node (node (node (node (lf 155659) (lf 3326251) (lf 155659) (lf 155659)) (node (lf 1297054836638056464) (lf 963856090218020892) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 105015911309471) (lf 125359358771296) (lf 105015911309471) (lf 105015911309471)) (node (lf 140202699579551) (lf 7305676346494193844244) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 614411) (lf 3440987) (lf 614411) (lf 614411)) (node (lf 11745435815) (lf 102266124582956) (lf 11745435815) (lf 11745435815)) (node (lf 99739700883462732043010058) (lf 1053958869091172436) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108016365385072806) (lf 6125039693076896153626) (lf 1108016365385072806) (lf 1108016365385072806))) (node (node (lf 14026940553) (lf 9060286475) (lf 14026940553) (lf 14026940553)) (node (lf 11879686309) (lf 963869284357554228) (lf 11879686309) (lf 11879686309)) (node (lf 62127843434569) (lf 936859781019861066) (lf 62127843434569) (lf 62127843434569)) (node (lf 1657386792527724592) (lf 972888581327110182) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 14563844233) (lf 17046757502) (lf 14563844233) (lf 14563844233)) (node (lf 3557072917) (lf 102262635036730) (lf 3557072917) (lf 3557072917)) (node (lf 135804250415303) (lf 6125012663782550487052) (lf 135804250415303) (lf 135804250415303)) (lf 3162371))) (node (node (node (lf 1597579) (lf 3309881) (lf 1597579) (lf 1597579)) (node (lf 11208532131) (lf 810740299956912168) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 1053954470104891464) (lf 13356277955) (lf 13356277955)) (node (lf 123709622460577) (lf 8781587009179482718228) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 112711552835717) (lf 3424613) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288670217) (lf 1053936877918814252) (lf 3288670217) (lf 3288670217)) (node (lf 8634058124478226456714) (lf 1144031961552978006) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411765419) (lf 972886381498515482) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12013756563) (lf 963864887586111532) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 8043618185729653817398) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353681) (lf 5903651732698609958920) (lf 132506252353681) (lf 132506252353681)) (node (lf 811091) (lf 8781587021274110623786) (lf 811091) (lf 811091))) (node (node (lf 120409073885339) (lf 1080983766665396314) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642742935) (lf 8634103149472806371386) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384981) (lf 7010501415318493364236) (lf 14564384981) (lf 14564384981)) (lf 3178765))) (node (node (node (lf 10000343173) (lf 3211591) (lf 10000343173) (lf 10000343173)) (node (lf 55528894341157) (lf 128654135607336) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289283) (lf 128650914381896) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859747) (lf 972867689532129302) (lf 1859747) (lf 1859747))) (node (node (lf 1187979) (lf 3408241) (lf 1187979) (lf 1187979)) (node (lf 90068884478223274941366282) (lf 9371972904725949218860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 8855491123045232099428) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315497005) (lf 972881983854592032) (lf 7315497005) (lf 7315497005))) (node (node (lf 12147990677) (lf 1026920779927552054) (lf 12147990677) (lf 12147990677)) (node (lf 11215841098488869093392) (lf 8412634131997808754742) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698586323) (lf 8191210127429340741640) (lf 14698586323) (lf 14698586323)) (node (lf 8523817079) (lf 1071975470382039088) (lf 8523817079) (lf 8523817079))) (node (node (lf 1279038238836817932) (lf 98966515908636) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 171531867439144) (lf 16107044936) (lf 171531867439144) (lf 171531867439144)) (node (lf 122060489179290) (lf 8191210129628363997196) (lf 122060489179290) (lf 122060489179290)) (lf 3293463))) (node (node (node (lf 1368199) (lf 3490125) (lf 1368199) (lf 1368199)) (node (lf 125906229436549) (lf 1080956277599633448) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027664488512367419398) (lf 1026932873280389196) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1958115) (lf 8191210135125922136086) (lf 1958115) (lf 1958115))) (node (node (lf 1140957193) (lf 3187075) (lf 1140957193) (lf 1140957193)) (node (lf 1417261) (lf 117659824472116) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 936833392740794394) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735759) (lf 972870989006585892) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12282159251) (lf 14362435670) (lf 12282159251) (lf 12282159251)) (node (lf 1080961228892078224) (lf 9371999931821271629878) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 117112149942421) (lf 7305577262904345001996) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007675) (lf 999917877686157380) (lf 1007675) (lf 1007675))) (node (node (lf 6375596055) (lf 125354795368476) (lf 6375596055) (lf 6375596055)) (node (lf 1532061) (lf 131955623329876) (lf 1532061) (lf 1532061)) (node (lf 105785658223678075989245982) (lf 7305586274501646270484) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3293473)))) (node (node (node (node (lf 548883) (lf 3178801) (lf 548883) (lf 548883)) (node (lf 10805829789) (lf 8855491083462813499420) (lf 10805829789) (lf 10805829789)) (node (lf 140200551833775) (lf 139653010145376) (lf 140200551833775) (lf 140200551833775)) (node (lf 9371954918371161129118) (lf 7674638249566820237332) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1663115) (lf 3211615) (lf 1663115) (lf 1663115)) (node (lf 12282355879) (lf 11543314476) (lf 12282355879) (lf 12282355879)) (node (lf 113813212455107) (lf 8855419057754612645974) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175112361) (lf 7674566195271317061658) (lf 16175112361) (lf 16175112361))) (node (node (lf 7674638256168252833928) (lf 1080949681804935196) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 792728653582860428) (lf 1008905280631341108) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192781) (lf 1071971068376105040) (lf 62128917192781) (lf 62128917192781)) (node (lf 16174948529) (lf 7010555475006696325162) (lf 16174948529) (lf 16174948529))) (node (node (lf 118757994446996) (lf 1080976069815566412) (lf 118757994446996) (lf 118757994446996)) (node (lf 99517816152213) (lf 9371864826031473524794) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211661586583) (lf 7305604284502109274124) (lf 118211661586583) (lf 118211661586583)) (lf 3260675))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 102265856147496) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 981901273039798344) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976446263456) (lf 7010456384819777716246) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 7527046286980976582794) (lf 3359083) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318121824393) (lf 8855355984270085161004) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388921925) (lf 1026940569861783642) (lf 44535388921925) (lf 44535388921925)) (node (lf 130857655943338) (lf 1071975468905644058) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 29139004465171) (lf 1080958477897957420) (lf 29139004465171) (lf 29139004465171)) (node (lf 11745452199) (lf 112162400469046) (lf 11745452199) (lf 11745452199)) (node (lf 8855446076609906966672) (lf 7010510420318724866056) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023651) (lf 972881984928333872) (lf 2023651) (lf 2023651))) (node (node (lf 6862900449933387776138) (lf 1080992562758418538) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855784546461073558) (lf 1053944575440011322) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1794139) (lf 6494019602851450667020) (lf 1794139) (lf 1794139)) (lf 3293453))) (node (node (node (lf 11074117765) (lf 3342663) (lf 11074117765) (lf 11074117765)) (node (lf 95119098552483) (lf 963862685005971496) (lf 95119098552483) (lf 95119098552483)) (node (lf 117111747289221) (lf 8855392030659290234956) (lf 117111747289221) (lf 117111747289221)) (node (lf 59930162520133) (lf 6494019608349008805910) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1695889) (lf 3506545) (lf 1695889) (lf 1695889)) (node (lf 129204361732267) (lf 9372026947921477763116) (lf 129204361732267) (lf 129204361732267)) (node (lf 936861435992506508) (lf 1080992561483350122) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826572574799) (lf 972886381901168672) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14295670933) (lf 981886982677020730) (lf 14295670933) (lf 14295670933)) (node (lf 97318524526761) (lf 8412670160794827784246) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134467) (lf 972888579313844232) (lf 14430134467) (lf 14430134467)) (node (lf 8523800631) (lf 972885284402790462) (lf 8523800631) (lf 8523800631))) (node (node (lf 88521223348365) (lf 810733702887145500) (lf 88521223348365) (lf 88521223348365)) (node (lf 32439015923739) (lf 117661435084876) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690034775) (lf 7674737324360576057356) (lf 53332690034775) (lf 53332690034775)) (lf 3244315))) (node (node (node (lf 9740061023700435124228) (lf 3375445) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8412526037914533249156) (lf 8855247897879028072492) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 963883583311200390) (lf 1080976068808933452) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1958087) (lf 8191237156723686408214) (lf 1958087) (lf 1958087))) (node (node (lf 2214731785) (lf 3416479) (lf 2214731785) (lf 2214731785)) (node (lf 24741897609229) (lf 128654940913716) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 936839990213214246) (lf 14027448519) (lf 14027448519)) (node (lf 16040943791) (lf 7231979450987862016036) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615985488019) (lf 15033524320) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959873587) (lf 12482838586) (lf 3959873587) (lf 3959873587)) (node (lf 117112082825364) (lf 8191020978444014092300) (lf 117112082825364) (lf 117112082825364)) (node (lf 14093884496544902529118) (lf 1071975471858434118) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12819112095) (lf 139648446742556) (lf 12819112095) (lf 12819112095)) (node (lf 102266662387868) (lf 123159664394326) (lf 102266662387868) (lf 102266662387868)) (node (lf 123710025195679) (lf 7010456383720266088468) (lf 123710025195679) (lf 123710025195679)) (lf 3309861)))) (node (node (node (node (lf 1138821) (lf 3309873) (lf 1138821) (lf 1138821)) (node (lf 15100813469) (lf 1144000075715772444) (lf 15100813469) (lf 15100813469)) (node (lf 1144019321196298398) (lf 139653278580836) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 53332689952801) (lf 8191210134026410508308) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 80999653353768227677749252) (lf 3342687) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 2751782949) (lf 119858310889516) (lf 2751782949) (lf 2751782949)) (node (lf 129206375243971) (lf 1008923972329013334) (lf 129206375243971) (lf 129206375243971)) (node (lf 59930564976683) (lf 6494019610548032061466) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1812127763) (lf 11274616843) (lf 1812127763) (lf 1812127763)) (node (lf 4228259887) (lf 9371972909123995729972) (lf 4228259887) (lf 4228259887)) (node (lf 101553901350691461298487312) (lf 5903588682303826657288) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 958547) (lf 972874287944171562) (lf 958547) (lf 958547))) (node (node (lf 1269787) (lf 963886877818667092) (lf 1269787) (lf 1269787)) (node (lf 4228309031) (lf 8412679170193105797178) (lf 4228309031) (lf 4228309031)) (node (lf 135804116066455) (lf 6125039685380314759180) (lf 135804116066455) (lf 135804116066455)) (lf 3482023))) (node (node (node (lf 4630585349) (lf 3277119) (lf 4630585349) (lf 4630585349)) (node (lf 15235113123) (lf 9371783751342576058408) (lf 15235113123) (lf 15235113123)) (node (lf 15235375299) (lf 1026938369496236104) (lf 15235375299) (lf 15235375299)) (node (lf 6778806339) (lf 6493974572352735019030) (lf 6778806339) (lf 6778806339))) (node (node (lf 647185) (lf 3162479) (lf 647185) (lf 647185)) (node (lf 11879653541) (lf 8412679162496524402732) (lf 11879653541) (lf 11879653541)) (node (lf 59928551710733) (lf 9372026973210245202010) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742821) (lf 972870988738150432) (lf 7315742821) (lf 7315742821))) (node (node (lf 46732801187861) (lf 12080021515) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452263) (lf 123157516910646) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 7231916385199915925512) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 8781532981377116962864) (lf 1859763) (lf 1859763))) (node (node (lf 8043618172539877081226) (lf 139647305891960) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1107989974220062870) (lf 1144016568390189114) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12765696389844703002650) (lf 8781415867995595816972) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3260687))) (node (node (node (lf 13221798021) (lf 3162443) (lf 13221798021) (lf 13221798021)) (node (lf 125906229436579) (lf 8855355982071061905448) (lf 125906229436579) (lf 125906229436579)) (node (lf 954875284410613892) (lf 8855401037858544992332) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13134604253569890156580) (lf 7231916392896497319958) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1302663) (lf 3506547) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 819754096281436212) (lf 129204361715875) (lf 129204361715875)) (node (lf 1695823) (lf 666609718919331852) (lf 1695823) (lf 1695823)) (node (lf 13503584177088541343790) (lf 972891879459389472) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 1237015) (lf 1138760) (lf 1237015) (lf 1237015)) (node (lf 132503030833321) (lf 9371909859828724056118) (lf 132503030833321) (lf 132503030833321)) (node (lf 8043744303020015894674) (lf 5682263784414951669772) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114783927) (lf 972888582937722942) (lf 17114783927) (lf 17114783927))) (node (node (lf 2214846491) (lf 8412535038512355262492) (lf 2214846491) (lf 2214846491)) (node (lf 12819325099) (lf 131955086458956) (lf 12819325099) (lf 12819325099)) (node (lf 53332690001951) (lf 972888579582279692) (lf 53332690001951) (lf 53332690001951)) (lf 3391773))) (node (node (node (lf 92918464454789) (lf 3490133) (lf 92918464454789) (lf 92918464454789)) (node (lf 88858040197222780681601030) (lf 7527091331768779194412) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120437257) (lf 981901275053113428) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630375) (lf 8191246163922941165590) (lf 1630375) (lf 1630375))) (node (node (lf 5436088337) (lf 3539325) (lf 5436088337) (lf 5436088337)) (node (lf 11068532859376786292748) (lf 963869282075738164) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14966972619) (lf 118759067918384) (lf 14966972619) (lf 14966972619)) (node (lf 17114718383) (lf 8191291207615796346916) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805764245) (lf 15704342539) (lf 10805764245) (lf 10805764245)) (node (lf 12148170899) (lf 119859250413626) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248672326) (lf 6272568601973985820684) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140204310388959) (lf 1071975472529522768) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14966579355) (lf 7896125283639350624284) (lf 14966579355) (lf 14966579355)) (node (lf 69823216705591) (lf 14362280022) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862863) (lf 6125039689778361270292) (lf 140202833862863) (lf 140202833862863)) (lf 3260711))))) (node (node (node (node (node (lf 155653) (lf 3244331) (lf 155653) (lf 155653)) (node (lf 1318945) (lf 954848890963263516) (lf 1318945) (lf 1318945)) (node (lf 11732696719070832541726) (lf 131956025983066) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 140202699612367) (lf 972865490374623252) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 106507) (lf 3490135) (lf 106507) (lf 106507)) (node (lf 100616656707747) (lf 8633895976193365557292) (lf 100616656707747) (lf 100616656707747)) (node (lf 58829174317131) (lf 1026937271326900308) (lf 58829174317131) (lf 58829174317131)) (node (lf 16577847463) (lf 8781587010278994346006) (lf 16577847463) (lf 16577847463))) (node (node (lf 14026940557) (lf 3473791) (lf 14026940557) (lf 14026940557)) (node (lf 11611234469) (lf 8855392017465150701620) (lf 11611234469) (lf 11611234469)) (node (lf 1712209) (lf 999903578733396030) (lf 1712209) (lf 1712209)) (node (lf 1657386792662171728) (lf 972881984257245222) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 14563860617) (lf 1106040) (lf 14563860617) (lf 14563860617)) (node (lf 12550824083) (lf 139650460008506) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 7674521151578461880332) (lf 122610110881991) (lf 122610110881991)) (lf 140204243140798))) (node (node (node (lf 1335431) (lf 3178809) (lf 1335431) (lf 1335431)) (node (lf 2617548835) (lf 8855211866882985787432) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 139654083887216) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179345) (lf 972886381095862292) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 112710479126669) (lf 3514795) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288670245) (lf 11543707692) (lf 3288670245) (lf 3288670245)) (node (lf 129207314768067) (lf 1053959968602800214) (lf 129207314768067) (lf 129207314768067)) (node (lf 109412288176133265261412394) (lf 972881983451938842) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10403111059) (lf 11543863340) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 1144013269855305780) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353741) (lf 6493929528659879837704) (lf 132506252353741) (lf 132506252353741)) (node (lf 1007715) (lf 7674737340853250474026) (lf 1007715) (lf 1007715))) (node (node (lf 85232590957989897410068490) (lf 117656804851798) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015642841255) (lf 981886981401952314) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002144061472918) (lf 7674566187574735667212) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260681))) (node (node (node (lf 4630683653) (lf 3195205) (lf 4630683653) (lf 4630683653)) (node (lf 29140078370853) (lf 119858042454056) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042054213) (lf 1053967664244621384) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789603) (lf 972865490508840982) (lf 15369789603) (lf 15369789603))) (node (node (lf 647199) (lf 3309935) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 8634103141776224976940) (lf 58827831877675) (lf 58827831877675)) (node (lf 12249124496039062568972) (lf 1080987063925211232) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584194605) (lf 7231979448788838760480) (lf 7584194605) (lf 7584194605))) (node (node (lf 12147925139) (lf 12214255627) (lf 12147925139) (lf 12147925139)) (node (lf 62125695688749) (lf 139650191573046) (lf 62125695688749) (lf 62125695688749)) (node (lf 5839151123) (lf 7305766411889671651336) (lf 5839151123) (lf 5839151123)) (node (lf 958549) (lf 972891880533131312) (lf 958549) (lf 958549))) (node (node (lf 18143888187405) (lf 6715389547731715719196) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120606761) (lf 15033172040) (lf 8120606761) (lf 8120606761)) (node (lf 122610245001371) (lf 8781442889593360089100) (lf 122610245001371) (lf 122610245001371)) (lf 3211543))) (node (node (node (lf 581639) (lf 3342667) (lf 581639) (lf 581639)) (node (lf 125905424130181) (lf 963862687287787560) (lf 125905424130181) (lf 125905424130181)) (node (lf 47833655337027) (lf 1008918474770874444) (lf 47833655337027) (lf 47833655337027)) (node (lf 125909316706469) (lf 7231979443291280621590) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695919) (lf 3449251) (lf 1695919) (lf 1695919)) (node (lf 8633913991695816810634) (lf 12080185396) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5302214727) (lf 118756651999244) (lf 5302214727) (lf 5302214727)) (node (lf 132507192090799) (lf 972868789983297572) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10256777044239291965446) (lf 14228217940) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8855234388183685070992) (lf 9371972910223507357750) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12544308434414017740820) (lf 6493920523659648335884) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1040507) (lf 972886384317087812) (lf 1040507) (lf 1040507))) (node (node (lf 4228112411) (lf 116558702215196) (lf 4228112411) (lf 4228112411)) (node (lf 855786745484361882) (lf 123159530176596) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825364451407) (lf 1071975467966119948) (lf 69825364451407) (lf 69825364451407)) (lf 3211553)))) (node (node (node (node (lf 286731) (lf 3391789) (lf 286731) (lf 286731)) (node (lf 10625756950164884652048) (lf 981870488727535644) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 140200551866551) (lf 128657893703776) (lf 140200551866551) (lf 140200551866551)) (node (lf 9371954918371161194702) (lf 8781415872393642328084) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 1155211) (lf 3473755) (lf 1155211) (lf 1155211)) (node (lf 12282306727) (lf 8043618180232095678508) (lf 12282306727) (lf 12282306727)) (node (lf 99740291179273090748661770) (lf 1080980466855444564) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974501) (lf 7010483408616565243930) (lf 1974501) (lf 1974501))) (node (node (lf 11879587985) (lf 10470088732) (lf 11879587985) (lf 11879587985)) (node (lf 97318390243469) (lf 8412697181293080428596) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192783) (lf 118761215402064) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194321) (lf 972891879862042662) (lf 16175194321) (lf 16175194321))) (node (node (lf 14563942537) (lf 17046790270) (lf 14563942537) (lf 14563942537)) (node (lf 11363716796102272647188) (lf 7822338323837052616762) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 119311441649815) (lf 6272586616372495335436) (lf 119311441649815) (lf 119311441649815)) (lf 3187075))) (node (node (node (lf 1335443) (lf 3359035) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 100066832859176) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 1080976068271767624) (lf 13624713411) (lf 13624713411)) (node (lf 123709958062288) (lf 999917874464931860) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 6346382602072256233604) (lf 3457381) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318121824421) (lf 94566053642284) (lf 97318121824421) (lf 97318121824421)) (node (lf 8634058123378647646346) (lf 8412724223781565628506) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 129207851638955) (lf 972888580521803802) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14161240211) (lf 981879286095626284) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 8633913996089433210934) (lf 11879702695) (lf 11879702695)) (node (lf 1080987069898670284) (lf 972862191034384392) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 811059) (lf 999917875941326890) (lf 811059) (lf 811059))) (node (node (lf 120407194820755) (lf 119856096542810) (lf 120407194820755) (lf 120407194820755)) (node (lf 135802505322663) (lf 1026922977675739194) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272279) (lf 7305649320498383061004) (lf 15101272279) (lf 15101272279)) (lf 3195149))) (node (node (node (lf 11074084997) (lf 3227975) (lf 11074084997) (lf 11074084997)) (node (lf 55528894275589) (lf 131952670539816) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907840311491) (lf 131949449314376) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772442819) (lf 6494001593950499291158) (lf 15772442819) (lf 15772442819))) (node (node (lf 1187975) (lf 3441009) (lf 1187975) (lf 1187975)) (node (lf 90068884532267570048622602) (lf 8855491092258906521644) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713566560397) (lf 1053967665184194660) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 972885282389524512) (lf 1957999) (lf 1957999))) (node (node (lf 14295474325) (lf 100064618807350) (lf 14295474325) (lf 14295474325)) (node (lf 91882494582086001678942224) (lf 918834387595395126) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14295916739) (lf 972885280778911752) (lf 14295916739) (lf 14295916739)) (node (lf 8121147479) (lf 7305793463174249873470) (lf 8121147479) (lf 8121147479))) (node (node (lf 1279039888305586188) (lf 810733699665920028) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 171531867422760) (lf 983112) (lf 171531867422760) (lf 171531867422760)) (node (lf 120410617757850) (lf 7674728317161321299980) (lf 120410617757850) (lf 120410617757850)) (lf 3326231))) (node (node (node (lf 1630343) (lf 3178833) (lf 1630343) (lf 1630343)) (node (lf 6641602578041397330052) (lf 98967589650476) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027664488512300269574) (lf 9371972922318135263308) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1859783) (lf 7453367393773962166294) (lf 1859783) (lf 1859783))) (node (node (lf 2214731789) (lf 3219847) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131685) (lf 119858847760436) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 118757591523354) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735727) (lf 7010555471708161441828) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14429642899) (lf 14630838362) (lf 14429642899) (lf 14429642899)) (node (lf 1466419) (lf 1080963974181027894) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 7453151215494289850380) (lf 119311307415701) (lf 119311307415701)) (node (lf 208915397509228) (lf 1071975471724216388) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 6375858207) (lf 128653330300956) (lf 6375858207) (lf 6375858207)) (node (lf 1482925) (lf 14228062292) (lf 1482925) (lf 1482925)) (node (lf 123710025195735) (lf 7674521155976508391444) (lf 123710025195735) (lf 123710025195735)) (lf 3178789)))) (node (node (node (node (lf 548899) (lf 3211569) (lf 548899) (lf 548899)) (node (lf 123705863954589) (lf 1053928082765594652) (lf 123705863954589) (lf 123705863954589)) (node (lf 140200551833759) (lf 128658162139236) (lf 140200551833759) (lf 140200551833759)) (node (lf 9371954918370892693662) (lf 972874286467776532) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 1155085) (lf 3244383) (lf 1155085) (lf 1155085)) (node (lf 6715398561535624495238) (lf 112161729380396) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120410416455883) (lf 981902374564741206) (lf 120410416455883) (lf 120410416455883)) (node (lf 16107995304) (lf 972865490777276442) (lf 16107995304) (lf 16107995304))) (node (node (lf 1204243) (lf 85771236081692) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 8634103146174271488052) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 1071978764957499486) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507124760752) (lf 7231916403891613597738) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 118757323341960) (lf 1080976068271767563) (lf 118757323341960) (lf 118757323341960)) (node (lf 12148056213) (lf 8412670162993851039802) (lf 12148056213) (lf 12148056213)) (node (lf 135804653068487) (lf 7453178237092054122508) (lf 135804653068487) (lf 135804653068487)) (lf 3293443))) (node (node (node (lf 1089541) (lf 3522875) (lf 1089541) (lf 1089541)) (node (lf 12013854883) (lf 7896044225443127574568) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 1026937269984591944) (lf 14161600707) (lf 14161600707)) (node (lf 123709555343520) (lf 7453178242589612261398) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 7527046286980775231620) (lf 3391851) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879653543) (lf 918828890037256236) (lf 11879653543) (lf 11879653543)) (node (lf 44535388921869) (lf 8855491117547673960538) (lf 44535388921869) (lf 44535388921869)) (node (lf 129207784521898) (lf 972867690203217952) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 46732801122323) (lf 94567329103916) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226795) (lf 116560447045686) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069898670224) (lf 972868788104249352) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023635) (lf 7305793455477668479024) (lf 2023635) (lf 2023635))) (node (node (lf 8043492070650799079562) (lf 128652189565034) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1107989974220161190) (lf 9371999934020294885434) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52232909905995) (lf 7305676342096147333132) (lf 52232909905995) (lf 52232909905995)) (lf 3162383))) (node (node (node (lf 13221601413) (lf 3408201) (lf 13221601413) (lf 13221601413)) (node (lf 99517145063587) (lf 1053934678895558696) (lf 99517145063587) (lf 99517145063587)) (node (lf 125907840311429) (lf 954875279242330188) (lf 125907840311429) (lf 125907840311429)) (node (lf 59930162274341) (lf 7305676347593705472022) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1302667) (lf 3359091) (lf 1302667) (lf 1302667)) (node (lf 102815948431523) (lf 1144008871808794668) (lf 102815948431523) (lf 102815948431523)) (node (lf 114362968260748) (lf 1144042956669255786) (lf 114362968260748) (lf 114362968260748)) (node (lf 69826572574767) (lf 8191246169420499304480) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117108525670533) (lf 1053944576715079738) (lf 117108525670533) (lf 117108525670533)) (node (lf 132503030849709) (lf 8855392018564662329398) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134419) (lf 972891877848776712) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 7674737351848366751806) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805813389) (lf 9371756723147742019612) (lf 10805813389) (lf 10805813389)) (node (lf 11585104751532957909034) (lf 119860458373196) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825498701915) (lf 972886380558991372) (lf 69825498701915) (lf 69825498701915)) (lf 3277083))) (node (node (node (lf 9740205138888510980100) (lf 3391829) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8412526040113556504708) (lf 810742498980167724) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 8265105231896812109908) (lf 44535120453701) (lf 44535120453701)) (node (lf 1958055) (lf 8781532967083465801750) (lf 1958055) (lf 1958055))) (node (node (lf 3288473609) (lf 3441021) (lf 3288473609) (lf 3288473609)) (node (lf 59926403964965) (lf 131953475846196) (lf 59926403964965) (lf 59926403964965)) (node (lf 14966989007) (lf 855777395541000234) (lf 14966989007) (lf 14966989007)) (node (lf 140203773485263) (lf 972881984123027492) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 118209782145171) (lf 15301927012) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282405043) (lf 112162668904506) (lf 12282405043) (lf 12282405043)) (node (lf 118761551593620) (lf 8781316788803793485836) (lf 118761551593620) (lf 118761551593620)) (node (lf 14093884496544902529086) (lf 972891882277961802) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14966595743) (lf 1026906483658915868) (lf 14966595743) (lf 14966595743)) (node (lf 1564735) (lf 125358687682646) (lf 1564735) (lf 1564735)) (node (lf 123710025162959) (lf 7231817312605183361044) (lf 123710025162959) (lf 123710025162959)) (lf 3162407)))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 123705863938193) (lf 94569274638376) (lf 123705863938193) (lf 123705863938193)) (node (lf 1144019321196232862) (lf 131957099724906) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 193520556818512) (lf 7305793440084505690132) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 81000833945388945089052676) (lf 3375457) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 22542605918217) (lf 123156845821996) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314784459) (lf 8634103164865969160278) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076801099) (lf 7453250302382673575962) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 10134659219) (lf 11275427880) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 8855491096656953032756) (lf 7449485359) (lf 7449485359)) (node (lf 101553901350691461298454544) (lf 972854494452875272) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1007735) (lf 7231979454286396899370) (lf 1007735) (lf 1007735))) (node (node (lf 50031738724379) (lf 981901276328181844) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309015) (lf 8855401027962940342330) (lf 4228309015) (lf 4228309015)) (node (lf 9076798002144061571270) (lf 6493974566855176880140) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3514795))) (node (node (node (lf 1409392645) (lf 3309887) (lf 1409392645) (lf 1409392645)) (node (lf 8338730055520019054755) (lf 11274879016) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 117655797940296) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6778806307) (lf 7010483406417541988374) (lf 6778806307) (lf 6778806307))) (node (node (lf 253963) (lf 3211631) (lf 253963) (lf 253963)) (node (lf 11342749833) (lf 8855401020266358947884) (lf 11342749833) (lf 11342749833)) (node (lf 44535388872717) (lf 1144034160576233562) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742797) (lf 8781415878990712094752) (lf 7315742797) (lf 7315742797))) (node (node (lf 46732801122309) (lf 12080734260) (lf 46732801122309) (lf 46732801122309)) (node (lf 16040583343) (lf 125356540198966) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 7305703361494888349704) (lf 6107603027) (lf 6107603027)) (node (lf 1728691) (lf 7674737344151785357360) (lf 1728691) (lf 1728691))) (node (node (lf 1286173) (lf 6862945485923151052828) (lf 1286173) (lf 1286173)) (node (lf 9076653868811560468630) (lf 13690830920) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765696389844702937114) (lf 7010555458514021908492) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3293455))) (node (node (node (lf 7231862348606289805445) (lf 3195211) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119098552453) (lf 918826691014000680) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026932878448541828) (lf 963882478497087564) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076771388835266596) (lf 7305703369191469744150) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1433735) (lf 3252619) (lf 1433735) (lf 1433735)) (node (lf 129205167055019) (lf 102266661453876) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436465227) (lf 792710508083281932) (lf 5436465227) (lf 5436465227)) (node (lf 13503584176538449985582) (lf 8191291205416773091360) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 47830836371475) (lf 13691347020) (lf 47830836371475) (lf 47830836371475)) (node (lf 132503030833297) (lf 981884782378696758) (lf 132503030833297) (lf 132503030833297)) (node (lf 1744981) (lf 5903624713299868942348) (lf 1744981) (lf 1744981)) (node (lf 2023639) (lf 972891881472655422) (lf 2023639) (lf 2023639))) (node (node (lf 2214846487) (lf 102265050841116) (lf 2214846487) (lf 2214846487)) (node (lf 12819325083) (lf 13691191372) (lf 12819325083) (lf 12819325083)) (node (lf 69825498701903) (lf 972891878117212172) (lf 69825498701903) (lf 69825498701903)) (lf 3473693))) (node (node (node (lf 11342520453) (lf 3539285) (lf 11342520453) (lf 11342520453)) (node (lf 10846892702916925472774) (lf 7822239236948668891180) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1477224663142154308) (lf 8412724220483030745172) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16040878279) (lf 8781541974282720559126) (lf 16040878279) (lf 16040878279))) (node (node (lf 5436219409) (lf 3359103) (lf 5436219409) (lf 5436219409)) (node (lf 11068532857727317475340) (lf 1080962874132201524) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040714443) (lf 118759067967536) (lf 16040714443) (lf 16040714443)) (node (lf 9372026984762365821102) (lf 999917875538673700) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10134659209) (lf 15704612970) (lf 10134659209) (lf 10134659209)) (node (lf 12550856883) (lf 125356808634426) (lf 12550856883) (lf 12550856883)) (node (lf 12618104422856248672278) (lf 6493929530858903093260) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204310257855) (lf 1071978771601277022) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12819095703) (lf 918820093944234012) (lf 12819095703) (lf 12819095703)) (node (lf 69823216705583) (lf 139652339056726) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202833862815) (lf 7010483405318030360596) (lf 140202833862815) (lf 140202833862815)) (lf 3309863))))) (node (node (node (node (node (lf 286725) (lf 3260715) (lf 286725) (lf 286725)) (node (lf 53328528793629) (lf 8043744272225569259548) (lf 53328528793629) (lf 53328528793629)) (node (lf 11732696719070564040734) (lf 14630715482) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 140202699612319) (lf 8781397857995132813332) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 221195) (lf 3359067) (lf 221195) (lf 221195)) (node (lf 11342766243) (lf 8855256905078282829868) (lf 11342766243) (lf 11342766243)) (node (lf 58829979623499) (lf 9371972926716181774420) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040648871) (lf 999917874599149590) (lf 16040648871) (lf 16040648871))) (node (node (lf 10805715081) (lf 3506559) (lf 10805715081) (lf 10805715081)) (node (lf 95119232770189) (lf 954862085102796852) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412365) (lf 936856482887630916) (lf 53331750412365) (lf 53331750412365)) (node (lf 1657386792662171696) (lf 972886382303821862) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10805747849) (lf 983051) (lf 10805747849) (lf 10805747849)) (node (lf 6863008549520194945170) (lf 918836583665827898) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804653084887) (lf 972859992279531532) (lf 135804653084887) (lf 135804653084887)) (lf 140203706269886))) (node (node (node (lf 1204363) (lf 3227961) (lf 1204363) (lf 1204363)) (node (lf 2885984291) (lf 774711502937882664) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 17046683768) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179297) (lf 8781541973183208931348) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 112711552868493) (lf 3375461) (lf 112711552868493) (lf 112711552868493)) (node (lf 26940786647049) (lf 139649520484396) (lf 26940786647049) (lf 26940786647049)) (node (lf 8043708269824413548682) (lf 1080981566367072342) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 109412288167125515646877738) (lf 8191210137324945391642) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 12013723795) (lf 918828891312324652) (lf 12013723795) (lf 12013723795)) (node (lf 7449468967) (lf 102266795671606) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 972859992011096072) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007699) (lf 972886382572257322) (lf 1007699) (lf 1007699))) (node (node (lf 120407194837147) (lf 117657073287254) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642841239) (lf 9371927876426256826426) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798001593970114710) (lf 972865489837752332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293449))) (node (node (node (lf 4630814725) (lf 3227973) (lf 4630814725) (lf 4630814725)) (node (lf 55528357437477) (lf 123156577386536) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042086981) (lf 125352379449416) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925347) (lf 6272631657866327261206) (lf 1925347) (lf 1925347))) (node (node (lf 647215) (lf 3342703) (lf 647215) (lf 647215)) (node (lf 58827831861283) (lf 8855464070661142249516) (lf 58827831861283) (lf 58827831861283)) (node (lf 12249124497688531337228) (lf 9372026976508780085344) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315693645) (lf 7305766425083811184672) (lf 7315693645) (lf 7315693645))) (node (node (lf 14295408787) (lf 12214951990) (lf 14295408787) (lf 14295408787)) (node (lf 62125695672361) (lf 963870381587365942) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107586627) (lf 7674701293364533772296) (lf 6107586627) (lf 6107586627)) (node (lf 958517) (lf 8781587024572645507120) (lf 958517) (lf 958517))) (node (node (lf 1279039888305635348) (lf 94568469331996) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 171527438237736) (lf 15301640264) (lf 171527438237736) (lf 171527438237736)) (node (lf 122060489244874) (lf 7231979437793722482700) (lf 122060489244874) (lf 122060489244874)) (lf 3227927))) (node (node (node (lf 1122439) (lf 3391821) (lf 1122439) (lf 1122439)) (node (lf 125906229502117) (lf 981877085797302312) (lf 125906229502117) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 8634103159368411021388) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369543845) (lf 7674701301061115166742) (lf 15369543845) (lf 15369543845))) (node (node (lf 7600842271574581133446) (lf 3473785) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8633913990596238000266) (lf 112162266251316) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6375989323) (lf 118756652048396) (lf 6375989323) (lf 6375989323)) (node (lf 17114734831) (lf 7010528450110397169700) (lf 17114734831) (lf 17114734831))) (node (node (lf 84023517546408279781031942) (lf 14362001415) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1080961229026328720) (lf 8855491097756464660534) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1531287650685190164) (lf 7010429357724455305228) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 1007723) (lf 8781541999571487998020) (lf 1007723) (lf 1007723))) (node (node (lf 6375596059) (lf 117658213859356) (lf 6375596059) (lf 6375596059)) (node (lf 1532085) (lf 125358553464916) (lf 1532085) (lf 1532085)) (node (lf 105784551419033653416149022) (lf 6493929535256949604372) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244321)))) (node (node (node (node (lf 548875) (lf 3457325) (lf 548875) (lf 548875)) (node (lf 1297089471455674384) (lf 1008892086491807772) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 140200551866543) (lf 131956428636256) (lf 140200551866543) (lf 140200551866543)) (node (lf 8265145767599913156766) (lf 7231916391796985692180) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1269899) (lf 3490139) (lf 1269899) (lf 1269899)) (node (lf 11745419427) (lf 837764096744439852) (lf 11745419427) (lf 11745419427)) (node (lf 99740291233317385855918090) (lf 1144030862041350228) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1876137) (lf 7231844337501482516506) (lf 1876137) (lf 1876137))) (node (node (lf 14027071633) (lf 10470121500) (lf 14027071633) (lf 14027071633)) (node (lf 11879686285) (lf 8855419039062914973748) (lf 11879686285) (lf 11879686285)) (node (lf 53331750395977) (lf 118761215451216) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194289) (lf 999917875672891430) (lf 16175194289) (lf 16175194289))) (node (node (lf 87970997764232) (lf 128652189450312) (lf 87970997764232) (lf 87970997764232)) (node (lf 12148170917) (lf 8855355991966666555450) (lf 12148170917) (lf 12148170917)) (node (lf 135804250415255) (lf 7010456379322219577356) (lf 135804250415255) (lf 135804250415255)) (lf 3195139))) (node (node (node (lf 1597587) (lf 3391803) (lf 1597587) (lf 1597587)) (node (lf 12013838499) (lf 8633895973994342301736) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 112158239719496) (lf 14161584323) (lf 14161584323)) (node (lf 123709958062240) (lf 1071975468502990868) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 7526974222789667537028) (lf 3506533) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 92919941079177) (lf 8412634126500250615852) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634058124478159274122) (lf 8855446081551400173658) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 130857656139978) (lf 972891879056736282) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 7748434236364146507923) (lf 1026915282369413164) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819243183) (lf 837769594302578742) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322190992) (lf 972865489569316872) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 679987) (lf 1071975469979385898) (lf 679987) (lf 679987))) (node (node (lf 120409073901723) (lf 125353654681700) (lf 120409073901723) (lf 120409073901723)) (node (lf 135802505322647) (lf 9371972912422530613306) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101272277) (lf 972867688861040652) (lf 15101272277) (lf 15101272277)) (lf 3244301))) (node (node (node (lf 13221568645) (lf 3260743) (lf 13221568645) (lf 13221568645)) (node (lf 88253503491431971867082756) (lf 11275272232) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377182403) (lf 139646433427528) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442787) (lf 972868789043773462) (lf 15772442787) (lf 15772442787))) (node (node (lf 1302673) (lf 3457393) (lf 1302673) (lf 1302673)) (node (lf 90068884532267569981440010) (lf 1053936878858616876) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724033677) (lf 1080989262948466788) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574827) (lf 8191237162221244547104) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12147925125) (lf 12483354682) (lf 12147925125) (lf 12147925125)) (node (lf 11216124826914795126800) (lf 7896161326730020814902) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916691) (lf 8191237149027105013768) (lf 14295916691) (lf 14295916691)) (node (lf 8121147447) (lf 7453367415764194721854) (lf 8121147447) (lf 8121147447))) (node (node (lf 88521223397525) (lf 8412526031313100505116) (lf 88521223397525) (lf 88521223397525)) (node (lf 1531963) (lf 17046683720) (lf 1531963) (lf 1531963)) (node (lf 999919527894007962) (lf 972885281047347212) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162395))) (node (node (node (lf 1122313) (lf 3244369) (lf 1122313) (lf 1122313)) (node (lf 8412526040113757855906) (lf 7527082324569524437036) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13893165251) (lf 8855491109851092566092) (lf 13893165251) (lf 13893165251)) (node (lf 1859751) (lf 7674728322658879438870) (lf 1859751) (lf 1859751))) (node (node (lf 3288473613) (lf 3375485) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131661) (lf 123157382692916) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 118757591572506) (lf 7449862223) (lf 7449862223)) (node (lf 17114718443) (lf 7305703376888051138596) (lf 17114718443) (lf 17114718443))) (node (node (lf 12282224791) (lf 14630871130) (lf 12282224791) (lf 12282224791)) (node (lf 3691421747) (lf 9372026953419035902006) (lf 3691421747) (lf 3691421747)) (node (lf 118761551708356) (lf 7674512144379207122956) (lf 118761551708356) (lf 118761551708356)) (node (lf 2089087) (lf 972891882009526342) (lf 2089087) (lf 2089087))) (node (node (lf 10805829787) (lf 131951865233436) (lf 10805829787) (lf 10805829787)) (node (lf 1482909) (lf 139652204838996) (lf 1482909) (lf 1482909)) (node (lf 123710025195727) (lf 972859992816402452) (lf 123710025195727) (lf 123710025195727)) (lf 3195173)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813471) (lf 1080949680529866780) (lf 15100813471) (lf 15100813471)) (node (lf 860289795624386718) (lf 131956697071716) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9371950412022486253726) (lf 8781442893991406600212) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 42333143965709) (lf 3277151) (lf 42333143965709) (lf 42333143965709)) (node (lf 1384489) (lf 116559775957036) (lf 1384489) (lf 1384489)) (node (lf 129206509478091) (lf 8412724221582542372950) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925227) (lf 972867689800564762) (lf 1925227) (lf 1925227))) (node (node (lf 1543675923) (lf 11274616839) (lf 1543675923) (lf 1543675923)) (node (lf 3288719403) (lf 8855464075059188760628) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 5460866824533992112136) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974965) (lf 7305703380186586021930) (lf 974965) (lf 974965))) (node (node (lf 118757994446984) (lf 1080976070084001868) (lf 118757994446984) (lf 118757994446984)) (node (lf 99517749035156) (lf 8634031091878768312378) (lf 99517749035156) (lf 99517749035156)) (node (lf 122609976533143) (lf 7674539165976971395084) (lf 122609976533143) (lf 122609976533143)) (lf 3318163))) (node (node (node (lf 872488965) (lf 3162431) (lf 872488965) (lf 872488965)) (node (lf 15235080355) (lf 8633913988392851816488) (lf 15235080355) (lf 15235080355)) (node (lf 15235342531) (lf 116556286296136) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 972862191973908502) (lf 1859683) (lf 1859683))) (node (node (lf 253969) (lf 3441003) (lf 253969) (lf 253969)) (node (lf 11342766217) (lf 8412670155297269645356) (lf 11342766217) (lf 11342766217)) (node (lf 59928551710789) (lf 1053962167626055770) (lf 59928551710789) (lf 59928551710789)) (node (lf 1071985919098699946) (lf 972868789714862112) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 29139004465157) (lf 819754097556504628) (lf 29139004465157) (lf 29139004465157)) (node (lf 16040452267) (lf 117659958689846) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069898653840) (lf 972870987127537672) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2023603) (lf 7674728336952530599984) (lf 2023603) (lf 2023603))) (node (node (lf 8043618172539944263818) (lf 131950724448368) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1107989974220161174) (lf 1080966173204283450) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 52232909840411) (lf 7453250294686092181516) (lf 52232909840411) (lf 52232909840411)) (lf 3211535))) (node (node (node (lf 11074183301) (lf 3424585) (lf 11074183301) (lf 11074183301)) (node (lf 125905424130211) (lf 92367030386728) (lf 125905424130211) (lf 125905424130211)) (node (lf 125908377182341) (lf 9371900864724097204300) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134604257418382426180) (lf 972870988067061782) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1433739) (lf 3391859) (lf 1433739) (lf 1433739)) (node (lf 129204227498147) (lf 100067638165556) (lf 129204227498147) (lf 129204227498147)) (node (lf 112713499443340) (lf 1144046255204139120) (lf 112713499443340) (lf 112713499443340)) (node (lf 69826438324303) (lf 8781541979780278698016) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117110136283269) (lf 102263910498362) (lf 117110136283269) (lf 117110136283269)) (node (lf 132503030849705) (lf 9371900852629469298742) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698569923) (lf 999917873659625480) (lf 14698569923) (lf 14698569923)) (node (lf 2089207) (lf 972886383914434622) (lf 2089207) (lf 2089207))) (node (node (lf 720662262378037388) (lf 100066027552796) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11585104751532957909018) (lf 125358016593996) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690001999) (lf 8781541968785162420236) (lf 53332690001999) (lf 53332690001999)) (lf 3293467))) (node (node (node (lf 79791760605864921497911300) (lf 3424597) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8412526040113757855876) (lf 100067101294636) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 40136939708425) (lf 8634040113371674230868) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023623) (lf 7674737329858134196246) (lf 2023623) (lf 2023623))) (node (node (lf 5435957257) (lf 3473789) (lf 5435957257) (lf 5435957257)) (node (lf 26941055082509) (lf 12080578612) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 936845487368699952) (lf 16040730831) (lf 16040730831)) (node (lf 140203773485231) (lf 972888581192892452) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118209782210711) (lf 15301959780) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550840499) (lf 116560715481146) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 5682272791614206427148) (lf 1761367) (lf 1761367)) (node (lf 14093884496544902398014) (lf 999917878088810570) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10671579287) (lf 85769960620060) (lf 10671579287) (lf 10671579287)) (node (lf 34638576148527) (lf 128657222615126) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202833862871) (lf 7305604288900155785236) (lf 140202833862871) (lf 140202833862871)) (lf 3211559)))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 1335429) (lf 1335429)) (node (lf 15100813457) (lf 7527046293573482151976) (lf 15100813457) (lf 15100813457)) (node (lf 1144019320927797406) (lf 15704457322) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 193520556818464) (lf 8191237155624174780436) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 81000834017446539126980612) (lf 3408225) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288670247) (lf 125355869110316) (lf 3288670247) (lf 3288670247)) (node (lf 120410416439491) (lf 1026938370838528086) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076604459) (lf 972870988335497242) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10403094675) (lf 92368305455144) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 1053941276905127988) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 5682263782215928414216) (lf 123709085573325) (lf 123709085573325)) (node (lf 974947) (lf 7674701312056231444522) (lf 974947) (lf 974947))) (node (node (lf 50031738740763) (lf 1080980468130512980) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691307031) (lf 963872582892437562) (lf 3691307031) (lf 3691307031)) (node (lf 8191327264458147414166) (lf 7010483400919983849484) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3178761))) (node (node (node (lf 2483134469) (lf 3350935) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 112161460944936) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 1026940568519524424) (lf 1613893) (lf 1613893)) (node (lf 1876195) (lf 7231844335302459260950) (lf 1876195) (lf 1876195))) (node (node (lf 385035) (lf 3244399) (lf 385035) (lf 385035)) (node (lf 11879653513) (lf 963864886311043116) (lf 11879653513) (lf 11879653513)) (node (lf 59928820162573) (lf 1026943868396666976) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742765) (lf 7231916398394055458848) (lf 7315742765) (lf 7315742765))) (node (node (lf 10182836931262867980292) (lf 981883684142137396) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8781505959783715651750) (lf 128655075131446) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5704933443) (lf 7674638242969750470664) (lf 5704933443) (lf 5704933443)) (node (lf 135255098540210) (lf 972886382974910512) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 18143888236565) (lf 92369446043676) (lf 18143888236565) (lf 18143888236565)) (node (lf 3691421737) (lf 14227767368) (lf 3691421737) (lf 3691421737)) (node (lf 12765696388194831515674) (lf 7231916387398939181068) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3326223))) (node (node (node (lf 73735) (lf 3244363) (lf 73735) (lf 73735)) (node (lf 125905692598437) (lf 954855488033030184) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026937276495052932) (lf 8855419052257054507084) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13134604257418382180388) (lf 7674638250666331865110) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 1695879) (lf 3375481) (lf 1695879) (lf 1695879)) (node (lf 129205167022243) (lf 8043618184630142189620) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465223) (lf 855760903269236748) (lf 5436465223) (lf 5436465223)) (node (lf 16175194347) (lf 8781587015776552484896) (lf 16175194347) (lf 16175194347))) (node (node (lf 10256632915856606773254) (lf 14227767303) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 132503030800529) (lf 8412724203990356328502) (lf 132503030800529) (lf 132503030800529)) (node (lf 46734814781461) (lf 6051198665889813790732) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023607) (lf 8191291221909447508030) (lf 2023607) (lf 2023607))) (node (node (lf 4228128799) (lf 9371783744745506291740) (lf 4228128799) (lf 4228128799)) (node (lf 105015911276715) (lf 139651667968076) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909938767) (lf 8191291194421656813580) (lf 52232909938767) (lf 52232909938767)) (lf 3490077))) (node (node (node (lf 11342585993) (lf 3359063) (lf 11342585993) (lf 11342585993)) (node (lf 10846928731713944436742) (lf 8043600165833586163756) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1477220814650114056) (lf 1008922872817385556) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16040878247) (lf 7674755344256643710998) (lf 16040878247) (lf 16040878247))) (node (node (lf 9731940489) (lf 3383707) (lf 9731940489) (lf 9731940489)) (node (lf 11068532859376786243596) (lf 98964100153396) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14966972615) (lf 999895882152001584) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 7010555472807673069606) (lf 1974385) (lf 1974385))) (node (node (lf 14563860629) (lf 16107233392) (lf 14563860629) (lf 14563860629)) (node (lf 12282388643) (lf 128655343566906) (lf 12282388643) (lf 12282388643)) (node (lf 122610110882003) (lf 7231799293808627335180) (lf 122610110882003) (lf 122610110882003)) (lf 140203773386943)) (node (node (lf 14966579351) (lf 7896161312436369653788) (lf 14966579351) (lf 14966579351)) (node (lf 69823216705567) (lf 123159932829786) (lf 69823216705567) (lf 69823216705567)) (node (lf 122610245099727) (lf 7231844334202947633172) (lf 122610245099727) (lf 122610245099727)) (lf 3326247))))) (node (node (node (node (node (lf 548869) (lf 3309867) (lf 548869) (lf 548869)) (node (lf 53328528777233) (lf 8634040082585348653084) (lf 53328528777233) (lf 53328528777233)) (node (lf 96114251522628260181950494) (lf 139652607492186) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202699579599) (lf 6494019607249497178132) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 352267) (lf 3391835) (lf 352267) (lf 352267)) (node (lf 100617059377319) (lf 819749698234925100) (lf 100617059377319) (lf 100617059377319)) (node (lf 58829979639883) (lf 8855491114249139077204) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577519783) (lf 1071975468637208598) (lf 16577519783) (lf 16577519783))) (node (node (lf 11879456905) (lf 3539327) (lf 11879456905) (lf 11879456905)) (node (lf 11611234445) (lf 9371900851529957670964) (lf 11611234445) (lf 11611234445)) (node (lf 53331750412361) (lf 936857581996605510) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488510795824) (lf 8191246172719034187814) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14563942549) (lf 1138808) (lf 14563942549) (lf 14563942549)) (node (lf 1482805) (lf 1080966172667084858) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 8781325796003048243212) (lf 122610110881943) (lf 122610110881943)) (lf 1148553160883421374))) (node (node (node (lf 1335435) (lf 3277113) (lf 1335435) (lf 1335435)) (node (lf 2886000675) (lf 98967321215016) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 981896874993221704) (lf 5033746499) (lf 5033746499)) (node (lf 123710025113761) (lf 972891878654083092) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 112710479093893) (lf 3391845) (lf 112710479093893) (lf 112710479093893)) (node (lf 2751766537) (lf 1026915279751938092) (lf 2751766537) (lf 2751766537)) (node (lf 8634004080183119200394) (lf 9372026971011221946454) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411962059) (lf 972885281986871322) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14161207443) (lf 954857688331354156) (lf 14161207443) (lf 14161207443)) (node (lf 7449600047) (lf 7822257256844736544822) (lf 7449600047) (lf 7449600047)) (node (lf 132505178579089) (lf 8191029983444245594120) (lf 132505178579089) (lf 132505178579089)) (node (lf 1007667) (lf 972888581595545642) (lf 1007667) (lf 1007667))) (node (node (lf 120407060603027) (lf 1080983766396960858) (lf 120407060603027) (lf 120407060603027)) (node (lf 100617327796375) (lf 1008908579166224442) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509781) (lf 8781370831999322030092) (lf 123709622509781) (lf 123709622509781)) (lf 3326217))) (node (node (node (lf 9463472261) (lf 3162439) (lf 9463472261) (lf 9463472261)) (node (lf 55528894308389) (lf 125355600674856) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681079912863791333380) (lf 1080992560946430024) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859779) (lf 6493992586751244533782) (lf 1859779) (lf 1859779))) (node (node (lf 81605370723245044590002182) (lf 3375473) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90067113590792198824411146) (lf 1026915281094344748) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082885) (lf 1144037459111116896) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693613) (lf 7674701306558673305632) (lf 7315693613) (lf 7315693613))) (node (node (lf 117110136283283) (lf 963870385144250422) (lf 117110136283283) (lf 117110136283283)) (node (lf 62125695672337) (lf 7822338321638029361206) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430150867) (lf 972881982243979272) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 999917876343980080) (lf 2023543) (lf 2023543))) (node (node (lf 1279039888305635340) (lf 774704905868115996) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 171531867439156) (lf 15704342600) (lf 171531867439156) (lf 171531867439156)) (node (lf 122060489244826) (lf 972881982512414732) (lf 122060489244826) (lf 122060489244826)) (lf 3277079))) (node (node (node (lf 1237127) (lf 3457357) (lf 1237127) (lf 1237127)) (node (lf 125905692565637) (lf 1008898683561574440) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027628456416746422278) (lf 8855464088253328293964) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 125909249589412) (lf 972881983183503382) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1187857) (lf 3506553) (lf 1187857) (lf 1187857)) (node (lf 8633913991695749628042) (lf 116560312827956) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449731147) (lf 936831193717538838) (lf 7449731147) (lf 7449731147)) (node (lf 16175194287) (lf 7305676355290286866468) (lf 16175194287) (lf 16175194287))) (node (node (lf 10671546515) (lf 14362402902) (lf 10671546515) (lf 10671546515)) (node (lf 1080961229026295952) (lf 1053942376416755766) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 119311307530437) (lf 7231790286609372577804) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007707) (lf 972891881875308612) (lf 1007707) (lf 1007707))) (node (node (lf 4228112407) (lf 119857237147676) (lf 4228112407) (lf 4228112407)) (node (lf 1532077) (lf 128657088397396) (lf 1532077) (lf 1532077)) (node (lf 105785658228184424664121374) (lf 7231799298206673846292) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3277089)))) (node (node (node (node (lf 286739) (lf 3522861) (lf 286739) (lf 286739)) (node (lf 1297089471455658000) (lf 1026906485001322524) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 140200551866527) (lf 15033368672) (lf 140200551866527) (lf 140200551866527)) (node (lf 9371954918371161194654) (lf 7305703368091958116372) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 1400971) (lf 3539291) (lf 1400971) (lf 1400971)) (node (lf 12282290339) (lf 9371783753541599313964) (lf 12282290339) (lf 12282290339)) (node (lf 99740291233317385788735498) (lf 8412697199984778100822) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974441) (lf 7305631313796454940698) (lf 1974441) (lf 1974441))) (node (node (lf 14027202705) (lf 1053928084040663068) (lf 14027202705) (lf 14027202705)) (node (lf 11611185293) (lf 981883682867068980) (lf 11611185293) (lf 11611185293)) (node (lf 62127843418185) (lf 999913474338046032) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507191877809) (lf 1071975469710950438) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 972865490509791368) (lf 9060679752) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12148170901) (lf 918836586618650682) (lf 12148170901) (lf 12148170901)) (node (lf 122609976631495) (lf 7231817308207136849932) (lf 122609976631495) (lf 122609976631495)) (lf 3227907))) (node (node (node (lf 1597603) (lf 3440955) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 819747499211669544) (lf 15235063971) (lf 15235063971)) (node (lf 15235326147) (lf 963886874261880904) (lf 15235326147) (lf 15235326147)) (node (lf 123709957996704) (lf 5903651740395191353366) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 7527046280383705464964) (lf 3539301) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11342766245) (lf 8633995055385167888428) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 1008926171352268890) (lf 1679437) (lf 1679437)) (node (lf 130857656139946) (lf 999917874867585050) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1220629) (lf 1053936880133685292) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 12214403126) (lf 16040468655) (lf 16040468655)) (node (lf 1080978823360118928) (lf 972867688592605192) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 111830139851395718072385586) (lf 7231979457584931782704) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120409073868947) (lf 1080992562489983082) (lf 120409073868947) (lf 120409073868947)) (node (lf 135801968320663) (lf 8855491099955487916090) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866687700) (lf 972868788372684812) (lf 123159866687700) (lf 123159866687700)) (lf 3260685))) (node (node (node (lf 10000375941) (lf 3293511) (lf 10000375941) (lf 10000375941)) (node (lf 88255274378863047984037892) (lf 139649252048936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377247941) (lf 8043735291414593568844) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 8191102048734865047574) (lf 1876069) (lf 1876069))) (node (node (lf 1433745) (lf 3482023) (lf 1433745) (lf 1433745)) (node (lf 96218878664867) (lf 1080958476622889004) (lf 96218878664867) (lf 96218878664867)) (node (lf 114362968260804) (lf 1144039658134372452) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129856929871) (lf 7674737335355692335136) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14295408773) (lf 12483387450) (lf 14295408773) (lf 14295408773)) (node (lf 11216124826914795094032) (lf 8043735279319965663286) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698602707) (lf 972886380290555912) (lf 14698602707) (lf 14698602707)) (node (lf 8523800663) (lf 7674728344649111994430) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805813403) (lf 8633886960198017777692) (lf 10805813403) (lf 10805813403)) (node (lf 34638576050203) (lf 116561923440716) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 8781532961585907662860) (lf 1826911) (lf 1826911)) (lf 3195163))) (node (node (node (lf 40134926016521) (lf 3342673) (lf 40134926016521) (lf 40134926016521)) (node (lf 8412490009117514285188) (lf 8633886968994110799916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14430036163) (lf 1053954471044661324) (lf 14430036163) (lf 14430036163)) (node (lf 2023663) (lf 972885281718435862) (lf 2023663) (lf 2023663))) (node (node (lf 5435957261) (lf 3391869) (lf 5435957261) (lf 5435957261)) (node (lf 59926672416811) (lf 125356405981236) (lf 59926672416811) (lf 59926672416811)) (node (lf 14027448523) (lf 936836691275677728) (lf 14027448523) (lf 14027448523)) (node (lf 16040943823) (lf 972874287541518372) (lf 16040943823) (lf 16040943823))) (node (node (lf 14429905047) (lf 15033491552) (lf 14429905047) (lf 14429905047)) (node (lf 3959857203) (lf 1144014369366933558) (lf 3959857203) (lf 3959857203)) (node (lf 118761551708308) (lf 972858892767887372) (lf 118761551708308) (lf 118761551708308)) (node (lf 69826438225983) (lf 999917877820375110) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805829783) (lf 10469965852) (lf 10805829783) (lf 10805829783)) (node (lf 1417373) (lf 119861129461846) (lf 1417373) (lf 1417373)) (node (lf 140202833862875) (lf 6125012668180596998164) (lf 140202833862875) (lf 140202833862875)) (lf 3227941)))) (node (node (node (node (lf 1106053) (lf 3260721) (lf 1106053) (lf 1106053)) (node (lf 10805813393) (lf 9372026939125384740892) (lf 10805813393) (lf 10805813393)) (node (lf 1144019321196298414) (lf 15301804132) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1843297) (lf 972881983049285652) (lf 1843297) (lf 1843297))) (node (node (lf 42334217805837) (lf 3318163) (lf 42334217805837) (lf 42334217805837)) (node (lf 26940786663461) (lf 117659287601196) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410282221763) (lf 8855446079352376918102) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030211084331) (lf 972868789312208922) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1812111379) (lf 11275395112) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 1026919679140855860) (lf 3288719399) (lf 3288719399)) (node (lf 101553901283135817486237712) (lf 5682227753418909384712) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958563) (lf 7674638261661448142890) (lf 958563) (lf 958563))) (node (node (lf 118757994430600) (lf 112159515148364) (lf 118757994430600) (lf 118757994430600)) (node (lf 1499191) (lf 954865383637680186) (lf 1499191) (lf 1499191)) (node (lf 135804653068439) (lf 972862191302819852) (lf 135804653068439) (lf 135804653068439)) (lf 3350935))) (node (node (node (lf 2483101701) (lf 3244351) (lf 2483101701) (lf 2483101701)) (node (lf 12013887651) (lf 837761897721184296) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 1144030862041055304) (lf 14161633475) (lf 14161633475)) (node (lf 7181475939) (lf 8191048005539336503318) (lf 7181475939) (lf 7181475939))) (node (node (lf 385041) (lf 3457387) (lf 385041) (lf 385041)) (node (lf 97318121808009) (lf 954857687056285740) (lf 97318121808009) (lf 97318121808009)) (node (lf 42336231399437) (lf 1080983765390327898) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194667) (lf 6494019613846566944800) (lf 7584194667) (lf 7584194667))) (node (node (lf 46731190509573) (lf 12080701492) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819226791) (lf 119858981978166) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 7010555456314998652936) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 972885283463266352) (lf 1859795) (lf 1859795))) (node (node (lf 8043618171440365453450) (lf 139647037456504) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1107986125593821334) (lf 9372026955618059157562) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12765696389844703002698) (lf 972870987395973132) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3244303))) (node (node (node (lf 13221666949) (lf 3457353) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565667) (lf 7896125290236420390952) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276964839618) (lf 8265105227498765598796) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13134604257418382426148) (lf 8781415873493153955862) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1695883) (lf 3424627) (lf 1695883) (lf 1695883)) (node (lf 129205167038635) (lf 7896026217641687826484) (lf 129205167038635) (lf 129205167038635)) (node (lf 114362968211596) (lf 666609718516678668) (lf 114362968211596) (lf 114362968211596)) (node (lf 13503521126143666798638) (lf 972888580924456992) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 7822230220957683957892) (lf 1105992) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318390276241) (lf 963870383869182006) (lf 97318390276241) (lf 97318390276241)) (node (lf 14698569875) (lf 5534689831825006821388) (lf 14698569875) (lf 14698569875)) (node (lf 17114783959) (lf 8191246185913173721150) (lf 17114783959) (lf 17114783959))) (node (node (lf 1302559) (lf 7822239228152575868956) (lf 1302559) (lf 1302559)) (node (lf 11585104749883086422042) (lf 128656551526476) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825498701911) (lf 7674755338759085572108) (lf 69825498701911) (lf 69825498701911)) (lf 3375389))) (node (node (node (lf 9740205152083120300038) (lf 3473749) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1368103) (lf 819749695013699628) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 963886876543598676) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023591) (lf 972886381230080022) (lf 2023591) (lf 2023591))) (node (node (lf 3288604689) (lf 3506557) (lf 3288604689) (lf 3288604689)) (node (lf 11068532859376786292772) (lf 139650057355316) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13893198023) (lf 936845487771353136) (lf 13893198023) (lf 13893198023)) (node (lf 17114718415) (lf 972891879727824932) (lf 17114718415) (lf 17114718415))) (node (node (lf 7896026205551422750854) (lf 15704580202) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12148170915) (lf 117660227125306) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 6051207673089068548108) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544365527102) (lf 999917878491463760) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12819095707) (lf 7822338307344378200092) (lf 12819095707) (lf 12819095707)) (node (lf 34638576148511) (lf 131955757547606) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025162911) (lf 972862191839690772) (lf 123710025162911) (lf 123710025162911)) (lf 3227943)))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 1597573) (lf 1597573)) (node (lf 1008894837821505680) (lf 7895981175048344272936) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 9371806279240076607646) (lf 139653681234026) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1585320401457250336) (lf 8781532965983954173972) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 81000834017453136398098442) (lf 3440993) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26940786663433) (lf 128654404042796) (lf 26940786663433) (lf 26940786663433)) (node (lf 129206509461699) (lf 9371972927815693402198) (lf 129206509461699) (lf 129206509461699)) (node (lf 109412288176133265261609034) (lf 972874286870429722) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 12013707411) (lf 1053934681110429736) (lf 12013707411) (lf 12013707411)) (node (lf 4228243499) (lf 9371999930721760002100) (lf 4228243499) (lf 4228243499)) (node (lf 132505178595533) (lf 5903624711100845686792) (lf 132505178595533) (lf 132505178595533)) (node (lf 974931) (lf 972881984525680682) (lf 974931) (lf 974931))) (node (node (lf 85231410240267290920763402) (lf 116557293224020) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7986405415) (lf 8412697184591615311930) (lf 7986405415) (lf 7986405415)) (node (lf 9076798002144061571222) (lf 7231844329804901122060) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211529))) (node (node (node (lf 4630618117) (lf 3547567) (lf 4630618117) (lf 4630618117)) (node (lf 29139809902627) (lf 116559507521576) (lf 29139809902627) (lf 29139809902627)) (node (lf 46734412161093) (lf 119854821228616) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772459235) (lf 7305631311597431685142) (lf 15772459235) (lf 15772459235))) (node (node (lf 385031) (lf 3260783) (lf 385031) (lf 385031)) (node (lf 792726454291169416) (lf 981879284820557868) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12249124497688531386436) (lf 9371972933313251541088) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584194661) (lf 972874287273082912) (lf 7584194661) (lf 7584194661))) (node (node (lf 10182981046450943836164) (lf 12214255623) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1450033) (lf 131953610063926) (lf 1450033) (lf 1450033)) (node (lf 5704933395) (lf 972874285662470152) (lf 5704933395) (lf 5704933395)) (node (lf 991349) (lf 8191246178216592326704) (lf 991349) (lf 991349))) (node (node (lf 18143888236557) (lf 7895963154052764991516) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120623157) (lf 14362001480) (lf 8120623157) (lf 8120623157)) (node (lf 122610245066955) (lf 7305703363693911605260) (lf 122610245066955) (lf 122610245066955)) (lf 3227925))) (node (node (node (lf 188423) (lf 3260747) (lf 188423) (lf 188423)) (node (lf 99517145063557) (lf 8043744278822639026216) (lf 99517145063557) (lf 99517145063557)) (node (lf 1026937276964839556) (lf 981896877006602316) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15369789637) (lf 972874286601994262) (lf 15369789637) (lf 15369789637))) (node (node (lf 1433759) (lf 3408249) (lf 1433759) (lf 1433759)) (node (lf 6862972516324592599178) (lf 8412553066105004310580) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6376005711) (lf 936825696159399948) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735787) (lf 1071975469308297248) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10256777031044682629126) (lf 14228185172) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 797232803100295312) (lf 8634103147273783115830) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1531287650685304900) (lf 6124985642184786214924) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16577650871) (lf 999917877283504190) (lf 16577650871) (lf 16577650871))) (node (node (lf 6375612447) (lf 10469572636) (lf 6375612447) (lf 6375612447)) (node (lf 105015911276699) (lf 117661971955796) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451415) (lf 8781587004781436207116) (lf 69825364451415) (lf 69825364451415)) (lf 3522845))) (node (node (node (lf 756683911430455428) (lf 3408215) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10846928735012546469894) (lf 8264961094718503436332) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1477224663142137864) (lf 8634103163766457532500) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 15235342503) (lf 972888580253368342) (lf 15235342503) (lf 15235342503))) (node (node (lf 10805715085) (lf 3408255) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292645) (lf 8855355988668131672116) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 936853183950094398) (lf 16040714439) (lf 16040714439)) (node (lf 62129856946257) (lf 972874287675736102) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10805764233) (lf 16107044875) (lf 10805764233) (lf 10805764233)) (node (lf 12282388627) (lf 131953878499386) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748167) (lf 7305586270103599759372) (lf 119311441748167) (lf 119311441748167)) (lf 140204243271902)) (node (node (lf 14966841503) (lf 8043735265026314502172) (lf 14966841503) (lf 14966841503)) (node (lf 11732412989545260630046) (lf 125358956118106) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 140202699612375) (lf 7305631310497920057364) (lf 140202699612375) (lf 140202699612375)) (lf 3162411))))))
set_option maxRecDepth 524288 in
private def p39061 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e723cbc05d01121e5c86d50df80ba437a852d0a5041943e621390d2a1ef01741508071000a09e282ad055018d43d618e9024a1e7043c87750f19092216e475885aa1df023c19480e48953024425450ed80ba031c3d988e90f3a01d4002902686b70d6c07250eb8ede17a282bc0c720ae057a425c0c70f661edc47488db0f3a212c039800708c912b604884aca1d301a419580e4a1c7078c04290e2a1cf13cc30a50e587421fea871c11921c30e84842469b8d36234a86fc29f069e3f4481250db89b6017421390daa1bb017486dc47708cd435e86b80c6a1b321ac28b50d78f6e1e8403a47bd8f7a031a86ac05d02bd434e34e848ea1a31ecc0635027a04e09ea46ac8f111aa1cba867c71106cd433602e829b006e01c2865c3cf07fd43263d08814a18f03c414f83170ff5431630c851aa187033406f876f0db240e637e83668ff7017483288970ff609e400780052071419602e87a50f92419282ad05504fd43063b784049073230441c50bf8e220d8a81dc0c72076083285ec2e906bd410600a80c720821e32403c897100d42ee0fd83b2908b236c4224851907a214285cc70d06cd413682680c68f6b1ed406350b7845209aa85ac0cd06bd42ce3d087aca16304640ae42c7879e0b1a857c5410ba216e280dc069203542b6196841aa157021c16350a991fe20b6478882ca14f017407881db04120574852d05b0fc9428e40388970f6141e609c8be68617022c080830b20f11e563ca886ea1430cac149509f8ed6237c47888ee8f371e6c43c501b8656406a84ec8ff110f23c444348e191c623823ddc7bb018d21ce4788872a1370a1c1d9509985160eca84bc5230e251dd63a785d70ee942560fb841ea1270dc41fc83d491f723f447d9002a12313d4072508f8a0218423f9c0fd0fe51ffe47487fea11b188c2d0508b844e0a02844c8db0fed421e3f287a191b61e82842c05f018e415c0b2508390220d3a415c8fd10554086400906106951eae47587aa9f2f40841a548d38e5e1dac7cb88d2a10341f43ba507f8e7e400c83ec76b1f2e23ea83dcf87114940ce3979033114941e602880aaa0d7021c030822720d60b243fa907791d6200282ad0550fed41d6030906aa09b1ecc47487a88fe7022c02380aa8f2f21443cac0c70f2e1ef23c5c7f30ff61e2c3ca879d109e4132839c7b7018d41368268074a0e3031c23387b720df236c425506d8ff6225c427506b844e09ea834c4270aee11aa833c11920a54196038800302b93ea60258fa8a0a34144063506381320d243d5906191d6204a82fc09109de039282ed057018d414e82980c6a0b7236c3e2505981ee408a82bc7c520ab236c3db50538f723f2c0ae50518f76413e1a688198f2a2062826c00708cd412e02f8389078a057441187c191d21f02824c05f006e03c480fc071018e407c3ce47d391821f4a81ad0350fe5411e0f0815ca08b23a43f947cf91d61f3a423c8e9108d410e06387cf208323ac3da503f810e0c5407b903d8412031c81dd01f0fc106d604681b48f8f1f1c46087f8a073057403890378f8240d6474879ca06723f44694275811e09d27dfc0911f7d40c6112902f87120104126502d8f2a1fea815c41b20530cdc1db48b391e222ca813c7fb018e1e543dd427586660b8a136c26d003a09d2812c22704f1408e1a49021818e204480fc8e90f6540760348337203708a414948cd8e0a1e663cc88cca0331d243b990179f121d8280ac01f005e09aa809c04d1f49106628184ce837302340dc44178832037c20b50118dca1e02807c5131fbd08d611982350e794036289861a8f371e6c473500b82de0eda804c0a309ad401e21e84d6a00b066c0e250038e9220727f5cfeb1055206e478881aa003038c3094ffb8ed6187c7fd88ee9fff08b40184ffd8ea21dd27fdc8f111393fe62a385a91fef052c2b7481d8ec61dd2117c76b045e207246bc8d70e5d3fd6293871290eb238c43a4ff382521cf27f8c88d114620c27f7c871110b23f44424fed910a3fae47e88dc9fd3042c1af487d91fa21f27f3c8e310393f9619982de9fc70cc41704fe18936133a463c7630ee21c0c47d88fd118d3f7e3b08fdd8c3614d647088e3113d14ae29580d10a693f6e3a185390abd3f6600d802d08b13f5e115830305bd3f562ca858f0259168e21885a29fa7024427b843109593f463f988e9102120d647488349f9f01ac3ad84709f9b21347e5c8c10f8d3f2633586758cea1cf27e3c0d701ba00c27e2c7410cba3f0e3b588a9045f238c479422d845a08bc39e4fc180d613dc2384fbf89f212b27dec50101c93eee09085589f731cc439b859e9f6f07cc3064fb587ce2e727d9c0cb01b2087a7d8caa31f5f0f9c5c04fad8c4e13cc2994fab81be087a15bc065020e0adc03f4fa980ca0aec03f4fa782160d922d1c09109ee12922cec5a30e6616727d1c75b0b3d183e048842b1f45182e30780e10c153e96032810900fd3e8e26384ef09493e8627884709f3f09a412c80309f3b1d9c24286bb1f3716dc7ccc76b110a3e5e47e88ec9f2b0cd41714f9384620b7a351c7670d7612143514f9191be229e47888a69f1f1dac40688cf11e93e3639d873305160eda7c5c767090a16f27c4c8dd1f0f23f447d4f85825606ca7c1c54b0a9a00c27c0c7670ba215042db4f7f8d8212fa3b0c73f0ec13df6287851318c5) (ReplayFast.packedGroup 6 0x17d431551a3886a10cc39e51a190a211928cfc3a121621f1c13c519d854243d28cdd0eb08b146662a3856ca32f1ba43bf51958a7616da8c9c223219a40d413c50cf821e433a8c8c06703f603928c7c7570bea1e0a8c6c6f30efd462e1ce815ca313006403f51878dbe1ac2897c3e90835201e18e8227010e018483987bb2112201c8975185857a01fa8c1c29500fd4436033910ca30316c40d1517f8c4e087a8bec1ff0829067e1e781e3033d1ebe04c87af22f71f9c1044fbd865a07fc87f47ef83fe3ef2127c22505921fbc12751798df645de32286b28dc31b840725175907a1ff28b9c11b02ed44a60fd8067225145c6105809b22df1eac3f1516d809601fa8b5d0eb08b945a68a783d2a2cf10a423843ad875a45961d2873c9f7b0cec7de51638c7e1aca09ec099027a1efc3d65161873a411c8afc7c704fd4576843820aa2b713f42385159873a411a8abc36f07a5455625d809aa2a7165423851519f961e428a7c82b11d94536214858308e1452e017845aa29308b413751478aee059286cc8a321b144fe89f8414a25f09e489782cca28b08b413951438f4201d28a0c417082a1d5c89fc33b0efd44f62118466a2771d5c3bf5021862a408416451398d7e22e289bc2eb11b5074e0e980aaa26b1df419d841ca2673f0c32d513181fa01fa3e6c11903b21eb43d4905b0f9a05740cf912f872e44961e68414a22f1e8403b51078852116a87cc66521ef10a422e50eb885e10b439e50e380e240dc82350df8eae17d43bf47ef8fde200a86ed07d0ee1435647990d39142186a868c10d0a59431e43488f2a18b1e74861d04504fd0ee602881d322490ec61d88735077141b683684668f6701a43d9509389da430a831c08320c51f1604187c4a04f0184813505580c24152840c7632101422e07890f68f2f138c3cb507f862e437a3c5c0630f1541260ed9048858f021c163506b89be4312834c319069d406604490d29ffb022487c4f7f89da43aa47ec32321c523e6031908a91ef139483448f58ec641fa478c1db222d1ede03587b691df01ac88348eb83b64352474c1db218d238e26e90dc91b70c7483548d78ed2424a467c763203123163b18ffc80eb017403a407180ba01c2039c05d00e501de02e80768d4b1d9435246a18eca1a8234fc7650d3d16ee3b385ba8b6f1d9c2db46598e82196232dc7410cb5067e042819e84f3018413c409d81060272164c0870591068604281a0834702140d1446780c6119a04cc0830131122e044848a88cb018c232446b80c611aa234c06308d109f6030827c85030184140427b80c209ea13fc06104fd059602f816482bf017c0af416180be05820b1c05f02c5057602f815c89130224244448d8112123204dc0830135027e041809e918714447bf438b8e8a0e2a2b2c7430ac9158e3a185628ac31d0c2b042cd810e0b32247c089091d1dc63b1877087a71da41e945bd8ece16f22dcc7670b710f5e3b483d687ab1da41ea455f8e86157a3b9c7630ee51dde3b187768597021c165465d8e82197232ac7410ca9195e3a086569183238c46b488191c6220242ac8e310a922a647188a8917323c4477486591e22192405c8f110151f6647887d88f1f236c3c7482591b620923f7c8db0fdd1efe46d87be914723a4868478991d21e2242cc8e9117120fe4748858906720fc4194821907e2082407c83f101d1f7e41f87de9143228c450488d91462232441c8a3110521e6451887890d3228c43447dd91461f7245bc8cf116d219e467886690af233c42b48ab919e22aa458c8fd116120f641e88c4913320f444c486f907a21ba44bc897118520a644b88288fe3225c3f8489591822252413c8c1104d1f9e46087e68f1b23ac3c6484391d6210a3f6c8eb0fd91dae47c876a91e723dc3b548ef91de1daa476c8ed0ed5236647a876a8f2723cc3b5472f91b21cba00ac79300291e463c880148f1f1e3c00a478d8f1a00523c4c789002944b61e781e3063e0ffa87ac06121e9411e08c805f208d428603490a0a15f1d9c85747758ec61dd27f1c08f1fc53f960478fe49faf023c7eb4fa180d63e827d6c10d1f59129604884a48167022c05940af811602ba149c0690525129e04884a68957024425542e7811e0b9a16fc08f05bd0b8604782e085c7023c1714f93811e3e4a172c08f05c905de0338176815b022c05640ab811602aa058c08b01613e160468f84836702340d941b1811a06c20dbc08d036d11c603584709f8310c47e0512b82123ea2894c33b2121449e3258030901b233c406512581fe022c18780aaa2470c64830c0f706911fde1cc87f69003418440050b183c601841d090b0a04b0a7c8125121a0b620da88fc6110c2644762a785ca8f0b1b7c3c250cb821a14ba41dc8971075409607987fa8fef0c8c03081e321961fdc812511b83c244661ce87fa8fef1fdc46d883690c720f443147cd91d21f3288bc11502b9445604681f921fd444e016801b08b9412e08a904aa223041c03fc06500fd443e08e8030856f012c15b510d83de0392885c50121d144260b4812c9f2b08a413747b9811e3e52063c7b9018d441e087910589e2039287fc10f209b13cc07247c5a09a02723dbc2bd00fd1ece02e80c700ba1ecc3db88e911b61e743e2807121fe0572881c7010a2d440631285a0a1ff0a541cb8292a1fb021c84250fb908e)) (q (ReplayFast.packedGroup 6 0x4922984c053016545de048808f22ed4c1e438930590fa15ea808c75520214c0e3a1837107f2385a352c6bb0d494c062878702a5ff024404685c89cdb39b46c184b11af939b625984b71cd94bf628890d4a5f7173c2e440159052005297cd2770c394bde2a385f50eae167a977c091011e458c045802900324bba397c72f25eb21e42af52f38d961dca978c19b07a94bbe22e84d4a5db169c91a52eb85e20bac6dd4da99b520bb477552e98122022c29184d2a5cf18dc32b52e5812202342f785c8a5c712142db52e18a76158296ec091011a4b7296ac3f925a91a9631b82c3090a1a9296fc82110f54b762a485caa5b7151c96cc5a90add4b5e01a80708cd319a439e52d58b9e2312040c081130d4b4e28192d191b21e6438148cd919a2362967c8b70d414b1683e8772a5872364383c7990e0d4aee2d592b6a56302440479186a3d347a44d886c3125d47a635b86bd1261385e3b491689b1b022c046858d9b3a3632040d2c5129e034c06a808b011a02040be81811c2e10542c6890d033636322c6c945129e034c01281770102035420a858d0b0e0fe43c1898a9c2f00940698177258e25b2040c0d3004a05dc963808112d937ee70b81c11b8d36769588dfb03823672040c0d325764b144a780d5082a2514486808f011a066c9618e9d1d4605fc18f83f7010136366c68e8a810302440458081011a37dc7558d971a560f041cc803b00ba03a40388e970f3a47a44518eb109c61a1475452c3811602346fb8e930386365a95dc091011e4aec96183eb12461af4363897b22c625d2966c53309a54aee95d815125854aee069802502ee4b1c4b6812f129e1cfc3b492bb12c54b2e2e985b8a5933a8c76481bf1b8d4b1e048808d22394b164c383ed258725141df893aa5831e6c2b052bf8122022c26952bd8f32236295dc53b24514ae6913855ea56f17d431652b58dbe1c4a959c73f0ec2237c6f8c8a711721c8c32b4d8d9be2070c6c652b1837a06fc6b252af83823692956d03702b94aae38e87290af145a635e82c322d14aa611b82390e794a9e443889d0c394a9604383150f75493e92783ef01594a8e30980cd0a6143c6271842708d643c424752a18c4a184a94fc4e7253b109c235529b8232415a750cec3037e3a8294cc08909ca228a94bc29b0446093294acf690c323b2a949c1f707c206c2948c10b251f07c4072528d82164a2e0f980e4a5130ca417f928784560b7a93cc1f124f123ee47d88dca4ff019c93f52858c6e196a941c4b30962359a940c79911c947368e68464a13b42742dc527f80d6167293ec10d01fe35b287dc4dd08ee43ec2344e05862e0c6c702527b8b0619ec3bf4809907a20226c9c4851b2549e61968414a16742cc04c5277914223ca93ac08f06660392939c6af1fa549c608a81191ab1415e02f9056a4df0164018526d8bea105a935c64724d31d7439e526781a2033c3be86fa90030c541a488012155499618a822505d60b22931c01d00fd4986380834ea4bf07d40918176a0bb076c82e81628fb707dc1f0833308290da63ed81c886c30da406783609e430b0c3668f209f133e2440e525d8736393292dc5390ac1496629c87750ac221d448052578a9e171a92ac11d0361494e2a4856c916b0cd47eb445f8caa22a445a445788ae007c22f525191b21e64384524f820602ba926c053099610ac22c524b8ba61872924c5490add47d635c91f4a48f21cc45386550e52157a922c5490ae1490e2278570a48305bc91fc75f0b4948f61b9922aa4771d7c1da52399f1e0bea91bc8d9116e1a9291ac5470add48ce1b98394a463126c2e5522f889e199a916c5230c6548ae3af816f076948a62b0922790f223ca912c63f0d59488e24d85c4a44321cc2eb921f913a186a90ec43d0ad9486e3af816f0b52167a90cc1a90b8d485e2e985baa42b14ec909c88910ea1582908c3330835483e28886c10981054e0a98570a41b190c3208030a41715242e2520986a60d6a903c2130c5d481637586e901ca084c294862e84371bac07242138436084c0725203840618ba900c43d099d0b5e16b86aea3ff22342dd51fd91da0dbc41583d6a3f7427c3b051f990ce222a8fbc36f07ad47ce044808323e547d6044808723dd47ce28884c0a3e313cc29480e4a3df18dc35251ed8a7616f284ac33307c242523edc8670fb547ae030884f20de40b4839800b04f547a604484e71145479e04580ff01c9479602980ac880f0f3c2034e69895212b421584d69c6f38dc0f08e689c6f38dc71881e91d4938de0f381e303d638da8bfc10d22fd39a60f281e31cd1478e3d58848a3c3119c87dd0fb00e9477e27e81ed0b1e47042e0821b0c1947760f9810d2099476e02f857711ee3f340b251d98076017c07591d711e21ea63e087a8a3af070c04c51d586320ffa8e9c6450d59474618c87bb10760ffa8e7c03908ea119c8e6d0fb00e5472e79e84751e6d472602380aca38f17f48e2c54f0b89470e0fa8123036147062e08f84a37f1d5c3c050bf857242fa8dec39b02b946ee04c916f041546e6094837503614616083804d230946de0f383a102b946d6332845aa367153c2f585c4a36305dc2c38196a35f04740f681cd036146b6077803f097602728d5c1b1036a04ac2e2502185d6089481051278c9a449a340c67b0d021cf28d4c3a12259469e1968364a34b) (q (ReplayFast.packedGroup 6 0x26e01d809aa50b1ae4942513583fe44d2927c103249d45fe0f9917e91e3017c47847b7820e1eda803c1f9200d4e3e199938ea263011c89851c183f247027c9c3311f254fbe0288272895312a42538549085615c29f6c1a90b914fae042808723ed4fa628093e7866a03928a6c4fd22994f96288861aa7c71d143b488d8a7c3092417d53df86f60eca9eec3f322c9212e4258001001a47329bfc32b02024dfa0e9c0ff03a54f6e1ce93c6a7b31afc32a53d78762252a9abd35704f94f56079878aa7a709fc81a8070a7a340dc03953cf8e760eda85bc04b216d406e155901aa79b45cc0cb53cb820602c29e4c2eb22451e2e9ab878aa78f088c14c8278934f089c4d353c58eae153c2ff859aa78717fc92b53c180aa055a9c2d38527821b0435f8c64a7834e1466486c518d94e1635b86bb0d72319a6fdcdfb1d454abe9c292af1d254efe087810b0c614ef609c9258a16700d485950078256401a9ddc7c702c54ee6111832304f1472607e91c8a76f0ae417f8665045609ba9dac5490b8d4ece0fc9254a7631cf487593af8c9200c280bc749202e1dc29d6c4291f414eae21284b109113f8e1188fe2a7530c8c1cc9054a16703a48598070a74f03c403853a589f2170c30853a38c96126435644398122019c1d783a7046a1cf421c8030a74307ec20e539f80a602aa9b7c2a3205e4dbc1a4539d803e11c29cdc6c50ca94e6629d855ea2e300ec8b8536d84464db29cbc7f504f549de93b8620a72b188c9c9c5b10c194e462e181b2a71f0f647eb538d83b603dc82b538b872e1f6a3d7c0eb0f5d4e267e6846aa70f156439e5385838606f46cb538383d24e062bb815ea6ff0c341af409b8386026a9bec087044e1e3204dc0eb01351f463af83ba827f00ec0e0813e8f7f1efc3e841cf81b200840e783db036145c60e19170a6f71cdc2b853798a8e15c29bbc0db01960c041b25375874223a28aed15d00e11e562f288990f9514663ca85188f371e6c3b0537381e60a7c18b88a320ae1e740018070a6e3089c8135075863a41d28c9c29b23254dbe3f68812a6db0a5c99c485790ae11fa9a3c759268d4dae46f88730ac94da6426906f1f9641cc004815ea6cf18dc35c8656a6cb1cdc39885a0a6c71a4c31e8666a6c3216c3fa50e5864643929afc035203d4d76006846a9b23364474781c11b4136460e181bd1b214a6e39687210af1490e3e0815c9a53151c9214d1f8e921dc268ec49b0d5934660f0929a9a2f345c68f8d15037e347268bcd171a3207046944d17838606f468b535b84921b1c32e5359871219629abc013000a4782421c03900e6111c421879ea39f108c8e7535181ba036403580670c264d44308535580d6019c2a385a0a6a701946aa53518a9e16829a7c2810f8e05929a6c3b1076e0dec20d534b8d72234a783c06b00d2019c73c839d1e0d4d2640e90d3a1a624129a3c06900ce102c1bd83baa68b01a40338373076d4d0e13883eb04dd4d0600e8292a67f1e8c426847708ca4cf60038072a3ab07748ea533ba06e058a99cc317204d1e2e3c5827aa66f1cdc39d823aa66b0b9c1f382e0a667088c996c32504f5450e8a1886c908b211442e52f18c8a1ad28e3c42b094946ce2ff841ea07b077481e5169822e07040d051658eb21e02803c5c1037132ce11a829290c3122c36b889710c1321e2da81a296cb078408c81649423017c0f487ba936315444d7c4390e7926a62e185a2934f0c74140499d80ae116a4cac1e702c9264624991c69263115402a8666922324445bf932d0e9a463c2058b3e92234cb48c7874d21be24445b28413200e0fcc390871f0e361cfc37b86ed196624c4508819b07aa20bc418883310ea22343b585bd0902463c86f833b135e26c407285f50e3e4bdc643899118da149431791e709a5264625a855e9263463c86f833b0dee1bb44d789b101ca17d438f871b04264bdc3178c870a4a0fbc6238c6d159610fc36492b892231d3459f932d21be17d448884f5236524463a3932d25ee463c390873f0e360fcc8b48695200e437c36585f50e3e45944c8808b126226a44ce9333132a135421e855f07de21c4488882b25e12646996918f0bea437c19d900708264cd44c893370c552646996918f21be0cec39f86cb132203942fa810d266e18b24c8c9912666269a99bc5ab26594cd68d9852512fa03928d9c5ab0c5545962568fd30c8e15448b285a4a00f0f34996918f21be0cec1f985f50e421c7c38d873f258e495c8d992f7033207dc27d83d5105e20cc43a876b266e45a435d8415266a25f45f48aa117b203942af80a5200d4cde996933721bd2d963768b64a66f1bb460d5335a65a1d1c972854f0bea495c86f91b309f6463c0fb833b266a169403584310dda039429284a6a66b4cb486f84fb231e0cec3a383a52322149439e84fb0d4e10e425352f78b4e4bb495b817925ed4cce38d871d090a1aec998c8d9116e1a7a997c831111a16e2996c74b17ed222e45b888aa6570a3c1d953299cd2134a993c8df114e1952992c6e526471d543bf53218a8e4c7e3af873ca6331b1498c531d88864c6e31b8654a633110432a531783e249d298ac7490ec14c4e22192468abb1ca42ae865a916b18fc8b188b50d594c4624d84d4a61f1b2404b930d91b2219c262445f8d7e1b3431b845f0d3d431e2e985b69187431c461530b8b5a) (ReplayFast.packedGroup 6 0x544e366869f0e3a1dcaa68c76729a113062888097098131b666886c315992b2e1248fc4955f2abc63686c91595332621584aa955f1b043618aae9587332436186bf15852da63a4874d16d1332666486c7159554463b391faa9fb0924a7e4c8f8ba6323aa87cfc3263554363ae950b8c921cf2a84c04f020202aaa83c5df0ba63262a82c6b90eca47eaa7fc7370e6653faa81c50d0c3554067c88760a9ff0a3c34451fb8e7e47ea64ac5df192953f63c98fe711520e2ca77865aa9eb1524a7a540f8e7e503aa7dc3e714d553e61f38a92a9ef1d6c39e54c18d725302a7ac56d249253ce215899ca9e316b431554ef887a04bc2b84c9d8b523272a76c75d276153ae2a4805900aa15c27eecfdd262953a61bd83e2a9cf1b1c45c54e588864c7497ad2f51159538e29d94e18a72324aa6fc249048e286aa6ec21f0b5e4f32a6dc4452865521ea438760a9b3086431754d78d8e2a7aa6ac6c5088a273aa69c4430abd534629d89cea96f0a2ca5b54cf88862f2aa66c7931fce22a432bc38b0e56195aa65c0ff0155530635e8a9ca95352a445654bf803a4282207c5d70ee106b60d6840f0b8e274e3998782939b4c944e683e717d62fb45f38a950e7e274aa48c745297d50e6450888310f21d3c29c85d728714ae61bd8a6f8eba0eda4e6c68b1399274e35e940e939f1d0c95c49cd939a29bc1f389d307d2273c35c87650e8627244e2824911b222aca48928493a70fa450949cd94de27341f489ea939b273453783e707d2273c3a194bf1389273e1f489e8939b29bc4e78a6f139a1ae41f494c713a527361f489cc94df0f9c5378c1d18262a7c36394c7183d2c6e2a78a778ebe05bc2cf4a6f87ce29bc53b87650e862c6c60b4b1f8886158a589c19907e60f8a53bc76507ce29bc3a18b1327f61ae43c988a9077e4c74a608a7696270f9c53787650e862c6c1bd83e7162629ba58dc6b90f2622a498e94c115212c4e3b281390e862a7435e8793078621d4523925b298a2fca537cb1b14de2c4c3638b1d163e531e3a1940e96372c6ca638aeea993148c315435586ba0d5407254c78d721d0c3c988a9263a2b8aa62c16f05161d7c1db54c380a202ca4d7c437135d53063a194bf8492523aa5ac6b9296952f6222939aa977043c1af54b989f60392a5bc75d27bd319663286c70d8a2aba632cac30d923192a5ac6bd0d762ab24e7c3e9139d52ce04b84c391e621a426154b188b2199aa35cbeb28d62b9aa56c8ad115e208443c94ad071550664f79419139152be1e18a44a95b1cb42b154ab820602b2a54c8790ac92fee3a58bfaa94f491ca0654a58782289aa51c19924ad52861e18a3ca85313bca14549f89de129aa4ec23d1f89489e9138564a93711147ed549986f649aaa4bc5d725f1525621884f7094d524e7ad8f5508e63d42a48c9e90886277aa47c7650c6e1ae4a46cfc30cad522e19d8712a6631d9431b86b9266152263ab873ca90f237c4438f80a8a7033c0689452a90b1d6c344548389de18aaa40c761262a1d2c3a68b58a8ff1d3c2ef9080a8fb12b427784d6a8f7051488445358a6a1d82887c0910ada15bc215910e991f175c647415388a2054aa3cc73f0e822c5aa3bd1af0c5951d64c183bf128151ce7f883d6a8e307dc20d521f910e487aa37c3c3148551b61e18a4ea3df22dc8f7546b877e2ccaa34c3bf166d519e2a88030a8cb15942af83890ab947be35c91ee8423084407254638e3a1d82a2fc40b28bd51869048712a8bf1d643c3545d8eaa18f4344545b8ac6516643c88aca8af1d5434454558eba0ecaa29c2e7005e12b2a28c5ab0b35513e39b87310b3506ce0fa81230365513621e8666a8973e047f7925aa89304342995447936212b2a22c51324ed510e459944191921c0aa1fc10f06cd50f620483b4a8770c8c88c4fed9fda4c52a1cc55f0af211cc30d543780620e0ca1ac5530e7950ce29d91ed1fde157aa18c443248e237aa17c05908b950b61e08a48a8571ae4604542989f61c4a9e6d3cd0329509e1808712a8031adca00542588863f6aa11c8792843239c98a541f88e21a22a0ec5030e25506e0ac857aa8330efc4ea541788a650561338666a8271cfc3a18b04a823114c26b505d80be417291bc765246d503e3b188b9281b237c98a540b8e3622e2a04c6b71999501e52383c3182d50161e18a48a807237c3b053f58e824fd2a00c51324a14ffe3b19250a7fb305c9fdc3bf16754fe6118833105cd4fde0f6821ea7eb1d9435c8637246d47f63b491fca7e70efc59e533f99a21afc6654b1b8ec61d9458f4b1596362c4c35b8b1496371afc35c8b1aa2bb03c48ae486189ce218293dc58924f546d602c91b4a37703ac8dd51b183fa46c288dc2a12235418e0769062a2e303ac8b852eb81ea4cfa88cc2a1223136a69758da8a4c303ec93052a389e64a8a87dc0f521f5476e0f491da880f0c7c203519f8646467a812c31720491e5e07a8796a0ff03cc83f413f822e04fa9bec06126f9321e0f28c86a63b1ae498e5297806e4a5a9f8c4eb08d145560779154a5230cb494852a183e64a8285fc10f217d475e01d91d6a37b079c8de51f38d8247ca163c31f058d41ae07c906aa0d303dc834501989ce40627fec4e31ff93dfe0f58f7e91f30c8447c48f780c623da85bc2ad216d4ede02c93b6a757136c9d553a583f24e929c8c1f92721)))) (q (q (ReplayFast.packedGroup 6 0x16b42b7421b8dd2086ab3bc32f251959d62f7862eace759cc66886c118dd59ce35b86bb18e123ee47d9314ace3174c462566f819e034437d566d81be038437d566b8d5e3e4c34456698116024426a55fb811a02442e552ffabe257ea88fc08d0122034c88f92feaccf05a41db566582de29dc39d923a81fb1ccc39a812c815f03f405756639dd2172ab30d51915d9597e39c8731076959760b6841a8f5f00ec0ee87ae8d071a0c39e565b83fe106ab2cd5db031932be2a4854d0371324ea838c93195d595e0f881d4a963190ca58565586f6565aab0c75f2ac1594e0a09108aca3175c86a564f829608642d6862d03aa401c2b7564d95c60f0c51d564ba9422b92b24c26b0452565aa37d46f15d5591e1b9926aac8b0b0c17b56438bd6495aad1c5472b4550a6b169428ac83052c9854bb38ed21d945d94ba58ece1da45d2563f889a152c2b8563d8dba1abab11c72107a950d63ad94349dd30244b114dad9b5a3c646e082f11ddd36b66d682eb05ea36da6d6cdad05da3ba2b1dd5f1263d58e62798612ac6f032406a835eabab069caea563586520b8a98fc54f263d58b6071962cac670ca419786aeac630ca416f562f85860f4a85ac0df216958b6068835ea2ab00fc8aa562b84560b92b14c52d0e25589e31f870d0d5d58960fb81b8ac4710ac01854b1803a00bca5856218d3a0b22b0fc437094958762d68572ac37585cab6d5fb2ad956c606695b0a8271d14a095537aa6e172ab0cc5771a31585e1b9931e9e6b125c2674d3d9a7a3cd423a8f3aab5b555c2e554e1ab5a538463c5615834a171ab09c75d2be21cf2b08d5f50e79583eaf68a2aac1b46c40c6560b86de385ab04cae92c0f0f0c5205605aa722b9ab01cf311de60bac78f5601876e57fe093873cabfb033c066841aa44f1d0c9134b1d95c20b0c58e55fb8ebe50d2afcc6b30dc60b7aafbc5ad0c6557d61bb837900613e263a4931507e63e22af8c37d2be157ce03480db2bad57c61bf8030abdf13cc29655ed87f228c29b9c06126e557ae5c083f9168157a628686209927175c64954afa95e2bb2a36caf728da3092af3c75f0aa60dfc39e55e582de0ec2af1c73b076547f63a291fc9097018c42555e196ea0fe459955df980a174c60755dd823e048439e55b38e9256ca10bc1f30c25084610b8210abb707c420d55d98786292aa57d4af181d54f6286953c99eb33d492855d780ce036420d83b0abab155c2e355d395aa0fe456d553ba94a54eaa9ec43f1ecd54eea9e8af4a94b54eca5255d18aaa129aae7c443189539a62698e6909223efaae6c4432a1d572e29d955eab9318dc98c55c7a62a2fec3b055c58e921d2c6534b6d8e921d345b655c38492091c51255c1a7e62bc2adfc74b23f556f629d853917dd56be22295aeab7717d499255b98b56086495b52198bde4862adbc2451f8956d656782491641557eaaf88ecab671d3c3a88b56a13b1d3c2ef8541213a1dc2ad8c0d10c2956be2218c2c984f11142218c26a40b48143bf55ad8a76150463b4f8b8a4a1474072488b91163e2a64fc74b193d4fee9fd8aeea9fb1d04a7e55ab8eb61cf49d7c647275d56a6a868030ab4f11242b855a580b2116c017826eab471d6c9d855a18e5a16e2acfc12f2b3d4c1698288dcab3f10f42b94f918d723e42acec25304be00c2acdcaf7077e2d0aaccc36d0ea22302acbc75f20154b9e36692e6aa631544935548f8d8e1ae45665469a8d22baa973c6c70e8222e4476948f119222c438282eb2b0510662e89531083255727c8c7611f224b9a8fcd1f9097d565606388950bc9564e28184d2ab231d3c2a085df213a2072ac7c8870b7156362e79080ab171c7c2dc55898a2249da561cac30d6e1af435c8ac48eef0fcc3bb4c918ba6175c6485587997242bc65355858d9a1d3c86e551d8ba65472ac1c6370d410bee12482fb2b064b9aa87c7652a1d560e40788aea59f236431b92ce8927180c24985c8ab0313e4306557f805e1562aaed55d2a9955f624284bea96b14e45df4c65a96a3192abdc741291d55e622293992aef516432e55758b3e168427e8610aae7143c25f55718ea615eaab7c0d10c25106621e8418aadb15447cf556b91a2186aab4c7550f01559e2a89488aacb120420c521fa43e16daab1c3450e0955862a8873ca4031204900555f910a16e2910d2211fb5557644488752731234645088d0aab710fc4e755598ec61d94669555789f2129a3cdc74b0f363f6aaaac43f1fb5554e28185cf0c3555462e79324aa9f1f4c3c8554d8a7616e23e8c16f0fa1552e38f89cea4d318f493452cb8a764b2aa52d4a515a9552636191faaa8f3f4c2cd5411814e5042aa2c513068a4942aa1c34505ed55060bc8fa2aa7f54eca9ecb41077a2932a9dc3c3077e28aaa9cc3c3147d54de27c8612a59b022c04880c901ae4b32a9ac539139d54ce0338065032554c685785d1243d2b5e3a6874b15ad54be0a58570aa5b151ca44552b81a218321c1c381070600c2a94c74d0e962cd2a93c3f30f0530063b38765180151f6a3e84d4aa4b038c30655238e761ccc20583b4aa4310ac2534aaf955e1aec35e86b71561419e02f906698db31b435e86b7159d547ea8f86bb0d7a2acaa8fcacd0d9231ba542c6bd0d6e2a12a8ec5d717dd42663ae9098aa3713d42995519981e0efc59c55178bae405aa8ac22d04d5) (ReplayFast.packedGroup 6 0x4dec91757698eca1aec45c550b8eaa542abb3c74b2a015d9601685552ec7172cb6985c4aa03540498d445f89ae134c21e848108bd5d86047809122c5505622a9414aebf190c12b922eaebb17fc89d575b8d123f043565759888a4c6ababc39d21495d5635f91faaea712543565607ac0e2fe2ba8c5c31f6d4326864834eae9f04540b0574d84460a6c13e574b8992040c277852ea06740cc32a57498f3a01c2420c84710815d1e26691e4ae8b08542fb862caa1f1ae4a875743857a064a303c607232d5d06294821d0c650eee3ae83baae7f0dbc16183d6ae7b1d443b183f925895cee32286aeae73191437686aeae6f143c92857318d125cc41d1873cae6b09149b357338b063f02b98c33719655cbe21b85bf09595cb6aee8030ae57102ca5b57298a9215bcb93c5cb2e4b4ecc2e25403a48e500ab91c6cb25a1452e00e914aae43013c059571f889e15b297fd2ff006159de2809676a7db126c9f6571d8eae18243c154a7887e1b14a53571b8a0213e48e954edabe253b2b8cc7830b9e4032b8bc05d01e60c540635715adbe0a94b71547b8a920dec0d7947aae27151c3af816f0b413f7e3a585d11fbd2116212848b108a111a057c047015d486e2a3921aae23540498e570fa5da169cb86c0570ad95c2e1fc837107a54b8e2a092e2ac7b1914b1e57098a46133ab83c6dd23a55c161cc9700ae07023c19a96789b13070c0de8d88ae030c8c13f55e38e66578ab7fc2ad04520ea419b8292aa2713ac3c5507d83ba03e43de4903866a0b9a34fc7650d6e240c45b869f2a261c5c83e49039206236438a8772ab17174c7c388852b161dc2b7ec5c709495bee315810d0c5945be3a188b89b1f363c0e081bd1b3d363e6c781c31d1937be6f78d68931b26346af4df99ade37dc0df8e029beb37cc0df8dfc9bdf37fc0df8df4931b37bc0df8df8841f1a744c6409b81d6070c04d916f041d5b7e01b96deadf300dc03956f78fce205ab7ac29f23995bce014845a82bf04640af56f18de20b6435756efa5520b7ab76c1f707c246aab75c4f9238d5ba6176831506915b9e9548fe4adcb01c4b71d0c906915b8682d91bc9c63077471856df854a01c2b6ec0cd01c214bab6dc12702ed54862779520adb312042e255859896561462656d783625b3e00d96ceadab0dc41ea56d383f206c2b68c4e109d63742400c22505d620029bec31d26f95b3e016845aad9b00bc016838521d542960ed90a502b95b2e043831505d6408ab64c1090a6644c429584ef09a95b1e118833105255b1608396c386560d9ab60c10f056201fab5fd1eb08ce5af60068013204d5aee2159556ad7313b4270861aa72f13b436d537da6fa4e5aa41c5ef0b8d17b62f694830b895ade59883bf15c95ad60b78194ad67136c28b56b180b209cab57c53928461582b56c6bf2d571d04959871d0e365232b54c7570efe17fcb53c4f909495a9639d87350b3d5a8e22196a1aa021972aebc7632589551e26b8533092a1352a21d4430d3d4f5e7df9546a7ab016477451c58bfe4712967c741259d4d4e18b93d4a69b07b40d8510381f6440a3c8c425008a1e4286bc05d21ad496613583e51fc946761148292a28f0e748ce504d821201940ff904c9e0f023c19880e49c9f138c213846484730b8c16f82390d5935360f491468f53026c3d488f09347042431195ee933f040c27784c9015a007c25249778c7e1aba0e6c983039a24dc4b38f8912de01a4033874b077e25049a383b12d160edc4a683f30e76255c4d1897d0ec2144c46f88e5105a221c3cc969522ae06641608d4d133e25da6a6c06b00d21adc38186cb28ad267e35786b30efa12047c0899e936f1b7c35749a3926e0f0c4c7499f8b8e25aa4c7c68f122d252e0798074839b07347c4893701b601a403383bf12825a84aeb42d78c8a0b5a0e6c967039a037406c86131f1225bc06d806900ce268c9a9898f269a252a4c7c9b70e9e04bc0328f0724b2267c2b5898f1c9e4d2423b84731a9949664db8e4f24b14d4e9a9896e9347037406c861312de01a40338065031a080c4db89a30c3a226c7c3877507e6393c9eb56a186f60eda9a9c5d7131107360338065039a064a461c6c1118507364c480dd01b2184c4b78021002e5a840ab89670bae4d4c0338e8500d23c34032819505420e740e681d11d5e3784074803521c55a8606c80cb00ce01940a5821f03293e264c189371f1225bcb5089670bae26243ac9474ad431d7ca3a4f8980d2019c49b83bf12821d641d88f8913115a7e35782c123ed5a76275822320d95a6e24086acad3306c42e35697833642bab4ac36f07a95a4e0788209210e01ca4d1c9b70bae268ab48c82d07a5393e034806707360e64727568f82ae064ab46c1390ac95a2e03480672d131ce439883b6ad0f0fb47d952c1a5821d829a2c75d2689498618d9260880f078c2035025873a4092ac1c6b92b054c6e35c931aa3af03ac8eb4ba58ec62e925d9c763176551e63a29478a1270c9c849505380be414a8e8c1dd23a14da602f9368ad0b0c0c7eb962b04e60cd4912506da0da4cb2975c479007201ca8e6c7f90f4601c4002827a91d74bac23b8fcb11d6004400191cc9a33021468c54e78e82539a6f8c7411be15a0e2fa862ead031d5437c8780acff015c22c567d80fa0392b3dc5fb0c5d59e60869090ab1f237c0cd958e8dd3)) (q (ReplayFast.packedGroup 6 0x13640b7816d27a635a427484e309d635c46b58d730c46422c309860d1abe1d642df83a70cfa1cf29e9c39722ce11c46b3875d234600e41d38d5f05424f4a845c06d0186031426c816f02da0e5cc058d652fe2356c0cb86230c261db420288370f42422484552998752357c0b7816d00ce06040c1980d1ab634546b8929909d21394c0852999ae2077c15080f109ea43cc1cb9299302635aa879c317063a358c8798d60a53302240ef80f100c24a643dd879d205a422ac09c4f506760e5c04880e5021e358c18b9748b01b13d43be86230c25602e0b7816d00ce136427184e909d635ac6b88d7301221df43f786130c4660340cb8109301635b2c08cd69301f3f046b5580da4fa602e26e84e1301335a4c03c6711ae560169c88d58a4df43ac937580380d25b7c0388d5d006608a401c803121d6359a258c06309b6022407c84b108e6359c6b7804d230a358cbfe97ff11461f84408820d0a260d3c1a6829d05460ba46af8d5d0cca5f22bffc1db0306355a258c0f900c6136c04484b11ac65ff4bff980120e512c6258980183b6393a258d1851ace041c15e80f9084e018c26d808908ce41bc436907309620c4c81c57f5afea35c2bffc4db084e41bc23357f7811211cc6b391851ac65ff4bf08d5b01f2137403181df11465fdabfec3170636357cbfdc6731ae55fdebf08d5b0c32077c07c97f6aff30c5c26e806301f6140427d8d711ad60224a5f8d5b03be186481d57f78fc20832bfac5771c9f5efc6ab451bafc2018c6b180fb054a00dc03a879d108e411428d8d5f062e088cbe682791ae60e5c28084fb1ae235ac94c8e4f03d207942ba8d5724be356228dd7e11ac603ec152803700ea1e9c437879d108e146abf9cd572fe306046b7451b89b203ec86d8d6b09f635cc38084c38986146abf7c10524fa3454bf082a5006e5f92bf6c1771aad5bae27496eb1ae15fae6b382b520255fa61e6841eafcf0af46b157e581ea01d2bf1c22926855f8623b97d99a2a52fe0c58d6e90d71aa4bec44c388ee13ac47190db08d2130c6b585d910d635c29a0d34100fd0ac615894bf00fd202619082c910121b5abefc4f92e5d5f760b683b4afb70c0485a57d99fc60f9c9fc57bb884a5e546b35371810e4dc22e0c05903ae077c0ee81db03b235c46b28d571ab213cc311858700ce023409186130c1a497c3bd85c1074a08b4bdd57d7a39a1f9c88c82091aae06ecba483991aca5f5404380851ac235640919292afab228c813879d000a4e9abe9c087011235846b584ef24e95d2613f9055208a0004ba44297852e0a7c6ae8d152fa33f448958d6c9fa30a747e857cf902a49827e8d7cd1a2a0c946b781831aae0e749308fd104fd5f3607d8325053e5f2e23b9512aa43131ca905137852e44dab75c4e309ba35ac6b6809120994e862638d66a71f170c7e95175872e1072864c317204e4db41138d5d271e3582812d0251aad22f61f481b890d713748ba88bd10b241bc4358467220610840098423095e43246b3517586361c0407d84dd0dae1b6434a876d22ea119c837886d0a36185c9d28d5903c607846b28d57066e0ea49d0517583ae10847df85c31ab2078c0f08d651aae0cdc1d4841ca1b31db430950c989f2024418d870109ba5bacaab85c30d2a35648da81e303b207846ae8d651ab6355c8648d5f052e1b5c8ba827aa193019c0eb870101f60cdc1d480e5020a345415490c920425b1c6b044c3801a0c6c38080fb09ba018c3de90d9107a1b5c213842319ae336435d84c2af930ab47ca57c79ac6432618d80fb052a11dca898d5f0e020abc6ae8037219201d2be2c5871add5f0e0cc97bd2f833454bdfc1831add5ef60fd806d08ea11dc6b78d671ada06042c384f30c4646c4309860d003600b409281270ef61cf432f845b098e172abddd0eb00615ee615b97b785323572bdac4712f67162c6b757b1884613ac235510187b20fbc7f2466fa2021692334c66f0cd15ebe8099362af5b15bc7fb9254af57039410d919709e61c4a6a5d7ab1a9611dc7b357ab88e611d46a94ba18eca2e822c4cb3b07f22dea2bfc5890afe1cf2bd4ca7515120fe455257a7abd63092723c0f1041135de6bb82f105d635ea6bbcd7705da391abd2cbeb13de04e457a57a3abe248ea0bac1750ebe167a5d0c7670ed22e828a1c0f5228612c23c8cfcb0f215e867d0801f2d815e7e08a9052af3b17e48cb579b8f8641dc163579982de16ba4e6c4ed114512ae2539557095603844e69698af2f013c0ab56b380ae055a258c4b12d655e56026807eaf2713b48245791ac3e1294bb5873caf1f085431652138a76484c2db46118c22447c072578d825206c2bc5c24915495e2651394df148d5e1e362874111715e1636288b8af07115c22e842b09a553de2a394f6ad1f0064b474db59b6a248abc0c0d30192087a4a9c7690eca254abbfc5110c415df614595e49b6b24344bd896d12b6253c6c5c2c30122022c047808d012e36d46c584850336254a6fcd2af1bf15dee227966892a31d9c3b48950a23f035c88f577987d60d7a998c74126614bc6048808f25e15dde11e8310aeeb45e43584def8a8216e26ccc1c11b3136466c88deeaee703540698414a31303248c454e9811e023420594e8aee3024404786b2aedf151c2d385a0841706fc105576d8dbe509c4db576b805e00b41c2537b889e) (q (ReplayFast.packedGroup 6 0x58abedcd1501be0a4c114982882c760dc6ad406f9ad215dc6b981d7072e058c3e58851307211ac037800d0022414c18d83211ac65f6c6b04fcd9f9a058ac1dc4eb09da139c6b48d712e6635aa849d0931ac560e62bb84688f2f1e743e091bc883b0e5c06680df05265b1c1148d611aba021c19098390f2e107468a583987363592c1bc2951a2a60c4c14583383ae0c9c27598330aee35c40fc8d5924e260d60429052b0674da49ae905cb063345407882290cf235a43398d7309d6473c6b380590cca4d0ac17d0471ab15e4e17f8362ae5f080c0ac818caa17046404281d70736414a931d1671acd1e5e0f881ff1ab65e4c6b8441d850a498a0adc2311ac2021c1148d5d050a355cc1783370aee35c40ff82210ce635cc2758797083a35ac0ad8d6d24fa043c6ad8d63054a412220ec0d1051e08c4119833703fe1924b97950b08395cbe357972e8f2f35746ab85771ae208840138023003a039427984f91ada35ac0ad878d80fe34520adc42700c600dc86d87971092056c3c6582f846260b66b0982b86425feac14c2a71ab95b16085910ca7130acc6b1519f844609f4c1487f8a2170af48674829866e52fc6ad81db2312404c8268d671ae2108c414507d878a3594a5f8d5b03b60a5414c82a32312357c6b19185066e041c1588d672dd60e5c21184031ada41346b888298aee4e240b14403a30a359c2118397066e5bac08394bf1ab646240ed8065096211cc6b58467109a3f2c0b1815d0aee49c4b62835f1ae207e427c9208878b52fc6ad81db00c60e6c8cf8d6d09ba03e4c128d5f078a0a8c6b191851ace108c239867308ce35cc4268851064e3f2cb1c907c878b018ca5f8d5b03b6137407c98251abe0e6cc14910b0f92416c41d88290fca430c1e483c5041a082430c8403010a031c3ebc3272ff5100e0e487d71f0e20ac8fb83ff08060c9c68f510ba97e356c0ed806302c605742bb800924e235c4063808d03f20c641938d631ae6041c8855829a97e356c07c81db1f961f9c0b1815d041215dc0899271037635c49c89827896235aac12c39b04460a64191827930471fe48448fcb20e658e6004815ca33f0e6ca5f8d5b03b65fac6af822305320c8c13c919f0ff235647e5883902c610142ba85770eda35c40fc86232c715faebf58109073652fc6ad83f3047a076c0ac843d304648ccb2f82b5304a358c18c86671ac60a8c513891900c6291c124905909d65feac12c2b50656433ac11c2b11ac60a8c15a8a2ab0430e6c6ab50b9865e42e2bdad3c71ab9457e8af8162a54b35cc38084e101f60c4c07185752f6a355c02f81e70502357c1988d61254a225c36c876f302d0a060f3805f07424d3c8399085001f42240078280a69f0024005934eb03f0cdcc0ecfd11abd5ed623797b4a673021c113936d2672357414a829f22da3452c0dc31306560cb46af8d65044e0e845b2c2810f8e2d92c0ccd7309d613b46b498179ae260562c18d6eb0271bf438085331ad960460ed81dd1aae0ea46b255ff875205dc09295fea24b089418e829b04f540d681a8074a1570c54175912521555fb62ba85772fd9602e2e586149fe701ac7f95453a232357a7f9c3e1200e13f40ff9275301635ac7e085c328a6164c0dc86ab1fe5602e1f084fd03fe49d4073833300be022426d87bd10c635bc8a685831ace4a0c2388425091600bcbdbc69505cd4f6e2ba83252f6e44ac9ed8d5caf6f1fe47e5839d02c5445e02597b6a10f019408380e4a0d711dc6b68e058c4635ba466c0e71ae235bc0c08d5b03be233423a84771c0a359c6b686170b5a043c29284571ac619946ae820d210e5b7a466cd711ade06046ad81df208a422c1cb805d01ce445c6b283a91abe0a8403b87a710de2334451800b04f1233607380d1019a032c66b8cd9062e43cc1928d6d0c3241ac28a86c11199445e0ef8835211605bc0b4839700ba039c06696933016228c6b18323064e043c6af8d731ada21ac30c8d6b041a20fc3f29811222d5a4e04280bd000235641ff969324bf0f340dd81b09c0b35bc0c08d5b208a422c02e80e708ea11dc6b38d6d021e358c92f82a91ad638142638d650a56602c3478918b0230a541538d5d00b24a62bdec0e7019601dcb7c8073054235740198d5f04523ba29d5c06d02160634845816f021e35b407380d1107e459c6b490db08ee21443d380772df201cc14a82a11aba00cc6af92998cca5f8a41fc10f1ada042c6ad80e701a203346b3928325d611e43ce87a7107e21bc9d585150b62185c30c860d1ae1497e101806d032e039c06880cd1ac6497c6b4858b08e200b4219817724d64f4c1d383171abd497e101806d0222140c6b182a9032e017404480e719ae33642718427239e359c896879d0f46211c822883f0fce11ac233857530163594702925f1ab25ef40ec8d71041a174424784890d764c32702c39707524a646af8e0504fd602e0ee8319114544b66b182a9040601b4088819701ce4e9cb6f8033000a35742e086652672357c11482af268521ae1d48d650672422c0b4816d00ce0e5c04884fb01ca039c6b781811ab644b44358d60a25b0774043831f018e40f441c81bb225a0ffc6ac83cd0361430e043831f20e5422e6b797bf1a2a02e406284d902de0e5c8458d6d09ba13846b48d7322ce359c34292eb1abe1e7415090c2a1175efc68a80b9018a) (ReplayFast.packedGroup 6 0x7bc68a827d03ee23f46b2427d80de357c0f78d1507fe0c5c6b182b71aba088c6ac839d22b20a643e4902d04f90ffe6ac808524e20bcc6b684df01ea01bc6af81d7073a414a0f7c0bd05e635b407a88111ad201bc6af80e108f235bc6b39167229a19c42ba858b1ae235cc6ab9069064a0a0468c8d6503ee356205ec2f31ada02f426d8d6b09be35c44088d692e6635ba05ec2f31ada03d40f78d5b017a35940fd8d5703fe35c430c81f724e201bcbab8d5e817b0bcc6b680f507fe345405e81ef1ab601bc6af806103ae0c8c06387e711fa355c0fe8d710c32083247ec06f1abe0bcc6b680f5017a075c19188111ad20e8414090550aea0a549a040bd85e635b407a88111ad201bc6af80e10112021405e8d6b1ab210c40fa81f71aae3594140857508e10ffe1798d6d01ea01bc6af83ff010a00040048d5903ea07dc6ab8d6527a246da1ffc8111ad2601c1798d6d01ea20446b4806f1abe01840eb80e1064a41cc87687a105364bac0398d5d1ace00cc00184290cca11c487b8575246a415c2c58d5683df0bcc6b680f500de357c0eb94bf03de07c468a8d572876359207ac0f501f20ffa408c06f1abe20446ab81fb1aca0c8c1798d6d03de356c07c88fd1a2a11dc26e8e4f85421e2a47ece4f10230bcc6b684dd00de357c0eb88111ab603e447e85771ae207fc0fc8d651ab249c419183a1306923f61798d6d1022356c07c84dd11fa35940fb8d591a3201bc6af83171ac60bcc6b688111ab6137407c88eb1a2a01bc6af82b71aba0a641ce919e91fb0bcc6b688111ab6137407c88eb1a2a35bc0668fa9078a3572408c2f31ada13740378d5f297e07b40f981f11a2a35646b88d6501ea15dc47e42f385e63454a5f8d5b00de357c8588d63062e03dc40850b181be442a408c06f1abe42c46b89069230202140048d5903ea07dc6ab8d6510220e848c550b1a16207f46ab50b183f235640ff8d6500de357c1d090b123171f1c0378d5f05e6345489597b4a3030bcc68a912b1aba01bc6af806103ae031c3dd8fcb205a462c8c08d56a31701bc6af81fb1aca0e649e3518185e634548958d5d00de357c03081d7102249c40fb98251ac920460378d5f03ae462a179c06f1abe0bcc6b281fb03ee355c6ac88111f964562408c2f31aca07fc6b881f703e2356c07888111ad247346ac808500de357c03081d70f4643346ae9181018d47362769806a30301bc6af80df063a0c5c8c0481185e635940fb8d59010a07c46ad80f103fe35c40fd8d5724e201bc6af81d701be13a42bb938326e658647e58d63063a1e8c6b090cd217e3572179c06f1abe075c07080cd06460bcc6ab81f503fa07bc6ac8d711ab6021407888111ac61c448e687e1041a185c29951cd80de357c03081d7114641a627684e9301127363388d6890230bcc6ab81ef1ab603c40fa8d59010a07f46b8806f1abe075c07080cd053e473410686170a6601bc6af832300c2075c37e870b20d235cc4e68810a39b0bcc6ab81ef1ab603c40378d5f06461f9c8e642f380de357c1d0832303ae4e041798d5b01e244629c0c06f1abe1f2481682a100de357c1d081d701be43949dc90f501e635748c0cd611ac642fe17f90bea1274aa4173416385ce12b41e6918080df058c037938893770384066853280df01bc42cc0f701e60ffebec8d5a80df058c03788150f420ffc414c2b51a2901be03781cb8cf235a2037c1cb10521f040b1806f1376359418c8349055e0ba418c8d151052216441a81d701be35740b882eb073635846ab823105c207f433986951ae235cc3b793969377075c0fd81f703fe355c93893811ae120a63ce83ff0396345220ec31505d641821ffc16305660abc6b18d5d06c703ccb6f42f383de07b4c178d5682e303cc18c971507fe0ba4175817083970ad40b141719ac20f347c9416382c605c468a816d105105c60b8816303de356c078805d03fa35c40fa8d5903f6359403781d7019a037c038879d0f4a1e843ff881903960a4cb638221045235846ae93c921860b1c6b184ed09be0ba41b18d730e1e35b20e5c16d02c505c60b180df01b2034c01b80391aba359c11482930eba0e9c0b8926e82c7072c41486731ae6355c33c81628397355c68a81cb1aae10746b741cb9ab607c46b281f31ae207b46ac80df03960a4c33983971ae6411c27683270f92542c44b80f32125072e6ad81f11aca07b49388d5900de038406f80d901a6335c66c8221046608a41188d5d1ac20f8c1e782111376072c3ef876b05e60b1cb708802883b5fec68a983b083a00dcc188d5c883b01bc20e80f103ae4e74038800925594e7602e806f03ae03c420e90e3203e356419381f71ac94d0607080cd273a01fa414c0cd01be4d02037c2951052355cbdf806e90530a54bed882900dd5f6e14a80df05260074066807f00dd20a614a86730cf235cc0b1cd6909d60334bca8d67072e52fc6ad81631ada44ac6ae88292fd635920b1c4eb084603e4239983308ce359442681f703fe3f2c9388d4d1ae101be68a805d03ae033406f86730cf219dc6b98d6909d601bc6ab81fb03ea07f40f78d651ab235c46ad83270ede021407891cf0f6a1eec6b39077112e1b6437e816305265b1c1108d61058e0ba41a283631ac5058e06c80d3051e0a9c1d3817124de3572037c6731ae619e46b484eb1a2a5f6c0378d7103e6))))) (q (q (q (ReplayFast.packedGroup 6 0x35c42138bad89f235aa595c8bf08ce358426c86831abe048c6ac80b709e635c40f29370917f22fc68a80f1102122fe07a8d6d297e356c07b885f9fe6358a414c2971ac60a84bdc8d1488cf13643418d5f0246356405b846703ca07646b88d5b09fa13cca5f8d691ada3454bf08e4e88cf136406880b91aca1a0c6af80610246356404280b7018e1eec83987bd0fa640b444b906f10c620a46b9846709ee13bc6b48d6d0916004c9968295052e358c42f869520721b5a42fc02b07b20b9a245c8e32f81119e0918d59010a02dc26c86831abe018406387d30f7a218c414907320de02e46b28113005635ac24582e7079a321c6b884fd1ad2109c23381692f85122e6b58d7309b2021405b80610f7a218c839906f0f76225c34a922510be16d46b884fd09e635a46b684270dae119c287848a90bf1364016801b091e123421284af08b6359a414c4d9022600ac27f850109f635a46b88d6b0b6a321c213933c817302e4343c127024a19a22f3c5c70959101e010802500de039c07a80e509ea35b205cc1231ab2078c05b811300420094015806f1ae6101c07380f501ca35b427884f309de35a46b88d6b0ede16d46b780b9117e217c9cb8ffd0d2a4cd46b040b981ea35b42798d7109de35ac2da80b90fa622540d085e7040e06046ad44079ae61a0c6af8061024600b4343875b0eaa1d74203882909c213ac6b68fa11ad120a634a8d731ab2078c04280b70f76031c44b87e70db61dbc6b8971b03c60084012806f01ca184c30b821d041a356a203c1231ab21a0c6af8125016e00ac99a8d610732101a343cd73024635640f183f30d06357c0308085024e049405b8113005a006c015873d0c8a18f499a8d6107c6089c1e78687058e0b34174869d1ad6201406393710fa60a540d1826f0b6235747df82451ae21e1c3b78bac900b0494091802d09da13842758d711ada35a47ea8fa08d0f021405b8113100a41dc3e987b5034613ac27385b11ad23f4c6b5440783c60fcc030808505820f3c4d383e316561fe4844883920e61b54203468382d2049c09286831ad219fe33f86870e791a0e0938125005619f46b982930246356405b8683056a34549a0882903ca35c42798d6d239a5f1a9a0c0f327114cf6247918b879a5eda414c67d056a34546b984eb00c60a54042918a8d0700ac1498829004a008403780e501ce049c092802b0cfa35cc275806305260a540918d59010a02dc341918ba03e00dc8c0c2af1ab91a0e012802100de03940f281d91ae2356c93e928d2f8d02de05b86831ae502de8c086cb23a60c6c6b1918b062600ac05b91cd85660a4a05bd18106423584355831b1ac60c9c6b291cd1ad2462c06280c1016e044c1cb837f07520eac39e8d570aae0a2c99e8d151fe6100c6b6533da39e05746b38fcb0c1e4edc3d18d6d1aba11dcb7c51cd8cf2462a8dbc6851ae544160108025021244128c0d18b0d0635cc1908d6127f20c9c8c051b388ee5fdc68a46838ce6462a33ec67d0d05467e1f38fe307c5462e6af8323063a35946b083d91abe01bc18983231aca0c746b083251ae600ac17386ed242146061ec8d64a2b31a746b0511786fa53fca864b65864a15dc5b2510b89c213ac2738d6d1ad235ac04888eea1ef079c02f80f50f3a002445183230ce6357a858c1e700be03d485f90ed0f3a1e8442387c102ba002400890b0a1db03d40398477039542fe0f3805f01ea0004003800302ba1f2c82d88512163238c6b486851ae64246270832720e523f603080f505420e6487a9089218607740f388fca1070ca485f494b853e252a3dbc4ff00de0cbc84380190f6d40ee6af82231ad24cb43fe9089205a214481d97f51abe35a4111932d0ff23f2c84484eb064a0184a5f8d5b04fa35b407a8d6f03065ffc6ab9073073a58e281dc4eb064a0184a5f8d5b2f6211ac6b3800d009a40ec6b8827d1ada03d4c0087baa07752fc6ad81df20e6039c07b97e700fd3fce15e912b0e225eba7cbc32f2121107620e89a383d2077c47ecd5710235fc46ad441d89d60c84043806301ea1ef442888a30f3a11dc99e88e287ff0c84b1042f38546357213ec1d71ad252fc6ad84f3021235bcbff86230a6644ac3888d5d1ac60a8ca5f8d5b0e22358c07b870b1ae60c6c275912b1aba1bf4084806300ca01bc13e8d5f1e0e358404382eb1f2d09f63888d630e1635cc18d912b1aba0424a5f8d5b044603dc032806f265a1fe484487e7102a10741a78d61302649d430b8d6503ba08320ebc1d7085210c4179827d1add0bce00f87b71ac610c46b580891ada136c6b797fd297e356c07b97ff0ce219e46b98d5f0e020184451829d210509f626a89a283af075c0fac6791abd075e27e84710b2a355c2c78575297e356c032806f03ae35b40fa80f50cd619c47e48d73064a3464140827d1ab2359414a9117011a0f7c094807f2c2606e406791b284fb13f423885750b2a355c0ed81ef1aca03d49b88d191ac23fcc6ac41f583ae35b4270980683df0e849dd970083af13f42388595300e02f6a5f8d5b1aae076c9ed406f83ae01bc6af82f31ada03d405e81ef1a2a52fc6ad81f51ae207f40ff81f91aae35946ac927106460e8404290530a0e42920fac2f31ada07bc68a94bf1ab6186426f80f500de357c03081d704fa355c0fd81f51aca35641918085207509f61798d6d09be) (ReplayFast.packedGroup 6 0x357c0098d5713520e744a549a98026355c4148d5f073a20424a5c1631ad2004c6ab81130042009403780e701ea03946b684f309de35c48ed8d6a905306640b18d6900260084012802b00de20a419b894b13520a4c1cb837f025a155c2a9880709b213ac27480e51ae635c43be95b0935326a46b18829066e252c0098d5703c202140b18d6900be02dc3398d73056a13ac1578d15114635743ce96de935300ac4d482b3214126a604280131aae078405b8829066e252c0b18d69135235b426e8113072e414a4d4c829066e0acc867494b82c635a40098d5702260084012802b00de039c07a885901ca35b46b184f309de0acc8508d711ad60e5c8ed48298026066407e802b105221646b182b321420dfc1da48299aca19cc6b981251023058c6b484eb100f004c6ab808503c2201608980b720a51f56009839d1aad058e0b180131aae19e433a47d3865a0ccc6b18d610f8f216414f93708f1b0a846af46db8026355c010802500de3ef40878d6521d20e846af4687807203d48a185171ad612bc4d4468387c2358233ac39d1abd058e0b184fd1ae2004c6ab84d903d213c46b680f5022602dc27b8d6b0112414a0b1c0131aae02dc016801b00de11c42ba86751ada058c68a94bf220a04246ad807f03b60a54144915f1abd058e0b18d63005a11c42a985750026355c08986830b0635c40f481651f9621640098d57016e5bd46af867f0d0a04a46b98d5909da3462341c02d08e2154c7e78013302a167a0b1c6751ada00b42388021004a01bc0b1810f1f2e606233ac02d08e2605c07a802d08e2154c2ba80131aae02dc08981e909be4214042934f1ab2357c094867e800b001403a43e3853e252c002c00504f1058e0098d57022600b40b1832b065a0ca46af8d651ac211c42ba899502e71f1c4d341638026355c05b81130042009403780e501ce042c6ad81db20a602146ac812902563f22092c0133041048e3ea883b2351004e00986871ae5004e00981251ac60cb4194832b1aca35846af81230fea0e644d341238246356400981251ac60cb46b283291ac20f3c1958d5f044e058c07180b7022600b483b87cf059a068c34a869d0b6212b46b5412582e6357c33a8d150552048c6ac8013066e35941988d61079e049442c8801230104960918d59002605cc6af83371aca0cc46b083cf0cea345409282a907c628c233ac1231ab2004c0b98d5f066e35941988d61079e04941f180cf0036460c42c88011aba0ab451841738026033c00d8173052a0a7c3c6417382c6004c0918d59010a02dc0b98d7109da21649b88d6106664ea46b2448b90b24db4be88d5c88cf001480f4173805a119c27084eb1ada05cc6b4446780c221640b180130246356404280b70f7640b42338d6502c6048c6ac80852751119e1998d61044e4cb20b1c123017335640ec88108027048c6ac802d08ce004c6b480b903ca454c6b840b9804a0084037846701ca058c6ad927d0d0e35ccb628d6309c2122c07380b91aca1a0c6af81231ab2021486441638d0e35cc402816282e716547d04163824635640ec81731ad61a1c6b9848b004a0084037846701ca039c3418d5f00c2021405b8113005a00ac06387bb0fa6225c33a93710db6358434a81628ceb048c6ac81d90eda1a0c6af80610246356404280b7004a0084037846701ca039c06387d3002635a40b98d6b091602e46b28127024a044c016905526e20e5c6b0841f079a068c2d884ad0d5619d2009c1731ad61a1c6b9848b004a0084037846701ca039c05c8d650d06357c03081231ab2021409380b7022600b42758fd51ab6076406387bb105241548f590270fa6225c6b885e7072e004c34a846b0db6177c3b697e9034505ce3438d7309160094010806f08ce039407380b91aca1a0c6af80610246356404280b7022600ac27381730eda201c6b48fd51ab6076406387bb10524dc43e988971ae23584643918b0db53f5607394bf24fa22febf095131a29201e233802d08e205cc3b686871ae6139c012802100de119c07280e70d06357c03081231ab2021409280b70aea3f546b881e50b6a031c44a85e882e71a1c6b984e7004a0084037846701ca039c05c8d650d06357c03081231ab2021409280b7022622fc6b4880702e63f5420f8d71079a07948218c86900f1a1c6b984e70902122c012802100de119c07280e7017235943418d5f0246356409380b70226201cc058d70917f122c012802100de119c07280e7017235943418d5f0246356405b811309c6201c6b8882903b2356ca5f927d2fc21e2c68a4829810a4154b5f83972f85201e030808503ca415406383970fa6107c1e68c868917049c092848b1f9235a2245c02500de119c3418d5f0d0e35cc14b8d63210e2caa233c0b91aca1a0c6af80610246356404280b7004a034426c88bf100e119c6b488291ae644a428084fb1ada35c46b581e5084e41cc837848a88cf201c14a86831abe22fc2338d6109b2034403081231ab2021405b84fd09ee13fc6b88d6b1ae607942da87bd10c64064bdd8b2b85423452403c6831abe22fc2338d6109b202e46b281231ab201bc5958d6909fa13dc27f8d711ad635cc0f2869d100d2cae5958d6d0d06357c45f84671ac2089c26c81231ab2021405b90391ae614046b881e5204d40e611384d90246356405b932d0ffa4dc442881e50916)) (q (ReplayFast.packedGroup 6 0x58c6b481611abe04946b88165034606bc0098d57016e008401282970246076c6ad94bf23ba3454be68d6c82cb06bc0b08d5f02c635a40098d57016e101c0b2848b1ae60a046b2832d0666358c6b08297303e41d46b687fd10a24a7cbd88d6b0c1e359a0b2c0e3035e05846af81251ae2004c6ab8113016a03d442c8d6d1ac61b6c194816502e63582245c1af02c2357c0098d57016e044c19d83351aca35840f383a121f9101e0d781611abe04946b880fd1ab2004c6ab80b70226170c6b58089080e122c6b9833b1aca079c870448b880e03f46ac81251ae2170c6b585b1035e05846af81631ad2004c6ab80b7050243c46b2869d06663582203c0e3035e04946b880131aae044c05a80f510b235b46b186db065e0ca40b28d731ac21f0c42d8406835f05846af81251ae201bc2ba8d6f035e03d442c81a31ada358c07186230db60cbc194860d1ae635844d39361080d06be0b18d690026355c6b7857502c2357c0928d7101fa356405b8021004a06bc0ed81e71ab63594a5f87b51a2a35cc24591dd1ada5f8415095128917189406780e31f6e069c9fb41af8026355c0b08d5f073a004c6ab8575016e044c0d7848b1ae60b9c829448b835e004c6ab80b70226414c0b181610d9604946b880fd1ab200b4010802500de021c0448d611ad613e42e184ad01ca122cad841af82c204946b880fd1ab2058c016806f01c606bc04380891ac235ac19a85c3095a1854245c6ab28ad06be00988051aad05860928d7102c20cc46b083391ae6021c05b832b1ac621640098d5700be0cdc6b281e70f7a218c20388a30fc2038c089806f035e356c82b81e70aea183430b820c880f03f46ac81631ad216c42e18ffd1ad506be0b083311ac2021c05b832b1ac621640098d5700be0cdc6b281e70f7a218c19c8d7301c604946b880fd1ab2058c6b481af0aea35bc31287b31f6e35ac2d88ffc835f05841958d6310b2004c6ab83371aca079c1988d61010e1f4a0b0c1af080e04946b881a302c635a40098d57022600ac2458d1508ee11a442688511f961e9c3bd8293072e05823bdc1631ad211dc28ac29500ed06be0d78d15091703f46ac812b005a006c010802500560ad4149866d2c2506be0b18d690026355c6b78575080e04946b881a301fa356405b8113005601bc28a848b03b6079c6ad8d650c4a1dec30581af08351dee0928d7101fa356409581290ef619b439e47b58a021df495047b389f25d4228ac1631ad211dc0928d7101fa3564016806f011200046b5807309f2170c25287a70c1a12bc43786170a29122e02f87bd0f66214400388e2880f04946b881a301fa35640b18d690026355c02f80b7022600b40108025005601bc6b691dd09e6356c07281db0212345420385751ade188c30685b10b8635ac04484270f6a1ecc42d8039006e12246b38d5d095e46d2203c1251ae203f46ac81631ad2004c6ab80b70226415c425808908ea35ac6b385c30c1d068e010802500de039c07a80e509e635b2092c02b0346357c0928337080e0e5c149848b10b24e22245c0fd1ab2173c0928407072e068c6af812b025219f42458d61010e004c6ab81e902c635a42bb87d3816e044c82b448ba6464252203c1a31abe049419b80131aae07a40b18d690aee02dc0898d4d0f9621444a58406824b068c6af8d65024a122c42c8d630656252a245cd6502c635a408980131aae04946a687cb10a207a42bb80b7080f4d7484241a38faa068c6b181631ad2101c0098d5703d215dc05b811312964d3c842440782c635a40098d5702260ca41968d611aca0e840b98d4c85cf03f46ac802d0056021c0448d6105ce35aa0d1c0131aae07a40b18d690aee02dc089885903463454a5f8d5b091635cc82b802b010e02246b08d6b080e1aa63548902891721640098d5703d2058c6b48577016e107e14b8122880f03f46ac81631ad2004c6ab8113079a0f846b283a11a9a44848ea41a390b2068a173c4fb0d520b9c0d784ac8347004c6ab80b703d24462091d1eb2d7a11aa07ec1631ad2004c6ab80b7010a101c6b1885901fa35c4274961881fb048c6b28025080e358c07e802100de21643e980e5091635cc4148d5f0026058c6b48d570efa068c26e96eb24fa34546ad917511d1068e2458d73024635943be8025080e358c07e802100de21643e980e50026355c0f080850332017c05b8113005a006c3da87cf100e0e5c20f83cd0706068c09685b10aa656c2403c4071ac621644034123880e358c4148d5f0026355c1d08122880f122c6b988291abe004c6ab81e1016e0094037832f080e1f4c84391191a291f4e2458d730026355c0f0808502c635a402f80b709b213ec28084f50f7a35ac6b88d6d10a2109c2bb91b308c9048e07e88591052357c40381631ad2004c6ab8021004a01bc26c84dd01ca35b4084927d1a2a4dd46ad40fd90b2122c6b988291abe004c0cc80fd1aae07840b18d69022600b403780e306760cd46b28d6107420f3c0918807034613a427184dd0b6235c46b58d6d095a1bd430a908f0aa64232245c8291abe004c6ab81e1010a058c6b480b709d626a447c8d6310b2122c4088d1507421f4c6b248f99352038c0b18d691052357c0098d5703c2044c0378329065a35846b2822730360f3c1d08b650aea23e44088d711ade1fd407a87cf1ada4e540d149a99052) (q (ReplayFast.packedGroup 6 0xe7413e44d9863a393a258d0c32112269a20ec3292f25101e06e806f012243a46af8d6d1ad2004468a870d1ae60c9415083c58022345407a97ca856b004459540dd9ad20374b1682e901ba136407180111a2a42e486783671ae635b437e8301061235846ae8225083a20246b8869d1759037607180dd01ae004468a806f052a0ae41598d5d1abe00dc15a8d7326661ff482288510f3a4e9c6ad82f31ada43fc2778d711ad623dcbf942f388ee5f9215ac0111a2a00dc009806f02ca14046b68d7101ea43ec23b97ed072e09f214bc7f10f4909f6ba680372069075eaff8d64835f0bac1a540bd835e06c2008d4bf1ab65efc6ab805f03b602f46b680f500220a5415e82b50576358c6af8d5d2ffa0e749e387f9211240b47e587e7102a057436d834f0012142c3dd401183ae35cc4e680bd1ada52fc6ad84b11ad65efc6ab801300de00442bb8d7104fa02146ac93910b8622f213ec27d1ac65ff4bdf8d5700be52fc6ad81db017a35b407a84dd20e6416c45187e1002215dc6b8857503ae35cc2588d6b09f601bc10686170c1a184c2e1877d24e246f46b24011a97e356cbdf8d57017a35b407a827d1ac65ff426e81db26d20a5c9c6801108d50a5e13e8d632ffa5efc6ab80bd1ada1374a5f8d5b03b603d49b4935c83af09f46b181d71ade35a405e8d6d05e6357c14b840683af02f46b684e104fa358cbfe80f5297e356cbdf8d5703b6017c0eb8d710c321b6c3f487e11032228c930808700120a746b090a51abe0e5cb63427da97e356c8c480bd1ada03d4bdf8d5703b6017c13e8d7309c20adc6ae8191078a35a433c8d5f073a0c94c1193c6878b02f46b697bf1aae1184179907d207509f605e8d6d297e356c03787b7078a609c6b440bd90be05946b997bf1aae52fc6ad810904fa35c4276912b1aba076c02f806500de2164bfe86ab017a0ad46af839d278e60948448d652fa641ca05ec1651ae65efc084807f003e3e8433c80bc8d575ff442c81651ae65efc6ab94bf1ab609f46b884ed03b635a43558577009a4da46b3842308d51b6e42c820c8d5705946b9912b1aba042403f8295056a40ea28dd7c51ae11196bd98d68878b13ec197908685e752fc6ad84b11ad611841e2906f08ca358c179848b8806359a179c06500260134774822905e6101a201c4dd0805119626e91851ace100e239913c878b060c6ab82b5297e356c2588d6b08ca358c08382b7056235741e284031ac911963f294bf1ab6060c6ab81db09ba018c07a80130636083483982090c3202140dd98051ae1101e6b4981d297e356c18d84dd00c603d415a92611032060c6ab81db12321eea002cd691abe00146ae8223080e35cc99690892f9d001618b806301ea1364068801300de3f446b984fb0a0235ac6b88089084e46cc4d187bb114641cc816879d20de1194bf68397000a3ea468a4407862e0cfc27d8d6b0a0235c48d9808901ea1364bfc8d15006e146c86b82e783be356a0d7c3cd23a902f605e8d5e82e718fc3334075806e0c6c42c951300ea357c3ce80690ffe01bc18d92652a2635847838d5e82cb05946b1850300de05cc06480cb24fa04246ad8d150ce6357c6b781af1aae0b9c6b082ef080e077c0ee8d711aca161cc064407862e0aa442c86cb19ae33642038d6700724e9c3d2881906920d3c36192d0880f0c5c42c83972326357411582a90026016477480311ad610a46b484e32e910bbe6b18d5b1a2a357c0d78d57062e0aa402e885900260bba173c1651ac6140c0b9927d1ab6042468a86731abe06bc6ab83170552017442c801305ce0e5c177d1b11ae241a40ef97d685cf05946b1831705522164365850319ae336487a907f211220541a482ef25a106be1ce88e882e735bc38584f50a66358c31186291ae2356c83481df0ce605cc6af41a3a04a34520b9c85900de018418b829d26725f5c6b08d15011e0cd403280e482cb1c2c27a806f021e3fcc33986711a2a357c6b4805d0a5e14cc1508d6f0c4618a46b88d5b20d2077c07891cf1ace131c6b581650112355cbea806721e5059603780f1223243cc18e93771ac1058e19586791ad201bc3398d732216473c07a90cf1ad905868809292824b06e46ac40fd821e3e5a05bd72f1ab5004e01681631ad203f46ac81290256004c26c84eb09d2138c26e8d731ae235ac6b685c3095a1a9c39e87791c0a4e92009c0fd1ab2004c6ab80b702260084012806f024a35c40d7816502e635cc173850101ca05846b6927d222a356c9c68d6282c305940928d7102e635cc17381a3035e004c6ab80b7022605842038d5a82c3058c6b481611abe5f84012802102e635cc0928d712cee358c24594bf26a63452245c1731ae605846af81251ae20084012848b1ab652fcb3b8d15053e358a245c16502e635cc17381251ae2068c0d780131aae02dc089840783b6415a0b9c1251ae205940d181af01fa35640b18d690026355c05b81130042009403781731ac644546b684071ab6076c4758d15210e13e46b5808920ad101e203829502ca04946b8802101fa35640b98d63222a35b40d781611abe02dc0b18d69004a52fc946810b2fc2345427c962d06ce4fc414d8d6b0dfa213c6ae889705fe456436b440782ca04946b8802101fa35640b98d63222a35b40b18d6902c2357c0d181af0026355c05b812303b6356ca5f88be82e7) (ReplayFast.packedGroup 6 0x73c6b3803908f2059486b879d0112002c8228d6b04f213dc93a83991ac9073e0028d69085206bc6b0808f024a35b40028d6900d6037403781cf24ea03942388d65066a4a920e7c0051ad213dc10741af8172037403a8d5f062e00443e38d1482cb00e423c97e4824b0594092419d83b6356a092c1af1ad635cc0028d6909e201bc0358271039e49d46b0869d00ea357c11380b901ba0c5c0088d15053e004c83a87f50ffa41dc42d883d059a1b5c1e686fd0a5e12bc24685b1033a0492138c1af041f35ac04480b901ba01d46af83170022345414f885903eb01742339026839f3594278806f03ce07ac0ee8d571ae2356c2ca8fad0c4e404430941af835e35940028d691f8202e406e885900ea357c18b857505025ecc6ab41af800a35a421884f1017201ac06e80751abe216403792751ac23e8499c8d6f0b165ccc6ab81e91ae102e66b7983b1ae62734002c01300de001406180b9035e15d48458176800b004c0378d6f039e00141cb81f51aae05dc2c3818105ce35c20fac00500ea19d2002c0751abe00146b680111a2a037414f831704fe41143ce87fd107a21440e7885902ca35cc3c584751ace35bc8c980711aba001c2e0846b1ab615d40c08d5703d235c42798fad25421bf43b686d8839f01d46af80dd062e004468a829f10b2004c03780b9035e15d40bb83972e9106be0e784e309d235ac0d78d70839f00146b680dd00ea357c18b8859083e068a0d7c0051ada13cc0088d15035e11d483593a10a5906be0028d6d01ba01d46af83170022345414f88592a26068e0b28d728173037403a8d5f0022068a002c46101ba01d46af83170022345414f885900de5f34002847709ba35cc05c8d61011e0cd407280671aae06bc48481f4835f079c0e78d64817301d46af80111a2a037414f97cd1ae6118400281af1aca0cec10781cf1aae464404680b8839f0cec03781e103b635646ad808d039e0392107c0751abe021c26e80111a2a11dc06e8317053e21640fac05d03e906be03a8d5f044e06ba0fac8a303e906be0088d1508ee037403a8d5f062e0a7c42c81af04f241140fac79d00ed06be03a83991abd01d606e80111a2a01d418983391ae6083c6b686791ad20aa419f80111a2a5f1c38081af03e9083e0e58075067235cc2758331066e359418980e301aa01a406e88590022345433b866d05120a4414682711ad609f46b38039084611d410791e084fb0c94b1e952084e335cc2758d61010e0cfc0088d1509021a7435a820f145a294c23a8d6704e2357418882eb144109c642c80111a2a017400980590cca49bc138826f06ea0ba451a83f72045083e00882a91a2901d603480dd00223454037820f1ada417c6b586791ad20aa41078d6d00d20374037848104fa35c42798f0701ca35840b28d730d3a0a6c0b28d7309e603740088d150a6641ac03a918112390a6e0b28d6110b21bf481086b11aba0abc48f427d841e35b406e81651ade35cc13e81df03d2356c0c08d5684fb0c6c21384e3011221640088d1500ba004c03790730f7641bc41d88f708d6355cbf683a9072e43046b2420f81ba0cfc0088d150cf235a43398d732f8e0c6c38081af055207d642c80111a2a0bcc0198007007200dc4718d671aba213c3328229103209bc174834a835f1c0426e80111a2a11dc42c879d0f4e211c43784c281eb0c540d740dd9ac603740fa80111a2a0a841078d6d1ac6037403580111a2a01bc07a8d5d0536358483a87f520ee0ca413e8d6b01220394197832d1ae6359427088fc84fb03d46ae829b1ac2358c83a87f520ee0ca413e820f1ada037403580111a2a01bc24084db11fa359419680e50cd619c435a8d730d3a247a194c22704fa358c06e80e309ee13fc6b58d73217a0ffa14dc27d041e35b46b180dd00d6004468a806f21de10749db84f70dfa359c6b5803908f2450a07ac20f1ada358c06e806b0022345403780f484fb083c6b68d6301ba01ac0088d1500de0a5415c82b31aba357c07ac0f50f3a411489293331ac235cc27f90ee81eb004468a80f52199083e6b180dd00d6004468a806f02ca1c442788d7321de14cc6b083210cf2357c113820f052a0ae413d8d5d208a00dc3ce93a70536356a107c06f01ba13c433c8d5f00d643bc6b082270e2205946b9836706c20cb41748d65041e1fd43fc9077112a0ffc1638d6b1ab23f042ba8d730cd65cec939938f0b623dfc6b8420f8022101c68a40dd841e1c4406e8d5f05665b0a06ec20f0e2203746b480111a2a09f46b583251ace11d46b480dd041e1c4413e8d6b064a359c21181651ae60ad41944325898e14ba13ec20f0e2203740088d1504fa03c41928d5a865313ac836969d044e35748418d60864b14cc14dc6291add09f6044820f02ca35cc1928d6909d61c4406e80111a2a004c03782b50f1614cc6b7906b0c5235c46ad81df20aa048c1cb97ec841f03746b480111a2a01bc6b680f508ee13741948d6b21b641bc436820f1ac2023c8748d5f04fa1bf438685171ae64a0c19283c5276e0a6c6ae420f85820ca46b58d69002234546b6847701ba01bc26c8d5f0cda19cc87486b5041e35ca26cc0111a2a436c427902d080f0a8483a43299ad235b426e80111a2a11dc07a80dd00de02448748d5f080e09f426c8d6084fb004468a806f065243bc1b2836700ce0bfc14a8d571aba)))) (q (q (ReplayFast.packedGroup 6 0xc01b90531aba0e5c00740738026021c0428d611ab2003611881608017001c6ab82b500163574111800d0f3a41141ce8278801b002c6ae80111a2a00dc15a800501ce01c2005c00b1ac60ad400080071aae001406780111a2a01bc006807303c207a40ed8d591ae2356c93e80bb0f3a1e9c822886f017235a4be68d73226a1df41cb841b21ea1a0a05cc005000e355c0ed8d5b24fa07a46b881e11ab20ad406580c90022345400980b9017a359c3438701300d02f602c84290062088413d40b9800a001c6ab81db1ab649f40f48d710022345423c80b91acd02ee00280071aae076c6ad927d03d235c407380111a2a4bac03b8d672fc235a405cd14d1add01ce15a800501ce00440fa8d14801b001c6ab800501ce004468a8087010a02ec6b08d5927161fea005c0071aae001407380111a2a042c6ad81db223100260038d57000a042c6ad81db021e35b407380d10022345402e88a3203e1e74001803900ee415c6b384770aea459c6b44001800e355c00280e70022345402e8d6503ce00046b180091abe0e848c9800d1ab900260038d570022345400280011ac6042c6ad800b1aca039c80d8d5d006e01cc824807100121e5a039c0111a2a406c6ae8037000a001c6ab810f1ada079c073805d052a5b1c6b090c30f4243b2000c00b0022345400082a5053e02e46ae82291abd000600280e7002234540038d571aca079c00090e51abd000600580111a2a000401b8d5d001f08a400280cf01b900060038d571aca079c0088d1500ba0014073901f001635940038d57010e00040048d61001e357411580b90f2e01ca05cc005019e004468a8295053e0a4c6af4073800a039c00880711a29003e6b280111a2a00240038d5703ce0014073839b0179002e0038d571aca079c00280e70196004468a8013072e002c6af800f010e02240048d611ad608c40398d6727aa357405c8d6d021e02f46b140b98026021c6b08231011235ac00280cb27aa35740428d5900120e5c0038d5701a2004428180b91ac604446b781230f3a1f044ca857522ce35a46a68d710c4a1eca091c0052fde072a05ec15d206e5b7a05cc007000a0044085818c80e7003c0048001072e001c6ab81e7000a039c0088d150172358c0878d6d08f24ab403940b9801e02146ac8009072e001c6ab81e7000a004468a801300de02e493e8d5b02ba429c3e481bb107602f205cc397000e355c92180111a2a1e741548164801f0e5c0038d5703ce001407380111a2a017445190730fc2416c00780071aae079c00280e70022345402e801300de35b493e810f1ab6358c82391d11ab2497c7234075845249ba007c0111a2a001c6ab8397216100360069073001e414a006c005021e35b40038d5701ce004468a8087001235840ae93b71f96359c3d192ea8017001c13b83b0800f0014003810b0016004405c800d108e0014003810f1ada002c2ba80111a2a11dc03a40b9832e162c6b4400d800a001c0878d6d0016039c0088d150f3a00346af875b1ade162c2c08d69046a11dc05c8515214102e60028007021e35b40858d5b001635bc2c38d710c3200346af87e101ce6044106400d8f3a004468a82a1000a001c0878d6d0016039c0088d151ade162c6b4847700ed001e00584651ade001c3ce8d630172357c18b800b0aea161c0068d70800f004468a8d630172357c14f800501ce001c03b847724fa0bba003cd630172357c0058575072e146c18b80111a2a0a7c00284e90246077c6ad927d2fc20bcc1f1800723421ff2091c00501ce048a05cc1cb001605bc6b1800501ce033c0088d1501721e74b6f8d5d0452037615782928173211c005816f1ac615d405c8d71001a0c6cbfd400d89d2211c00280e70022345402e846908d611dc006927d05ce228a05cc00b0aea00140088013236249f4bf0807589ba11a2005c00501ce032c06480111a2a004c03781772116002c6b480751ac602e46af83a9075e0e9c6b283190552600c3ce87a5106a233440c834901ba3574114926f239e359a06ec2e906320e5c00280d1019e004468a806f05d605c46b0981104620b7c6ad83cd043a436420040b980ea358c18b80111a2a0a7c0058d69002601bc0bb908b072e001407391cf0f1609fcba48d6708ee411405d927d0f3a44b46ad4075801635a4009806f02ee422c1cb800501ce004468a810f1ada11dc03a8d650752357c15080770f3a41149ab4075801635a4009806f02ee422c1cb80751abe001407380111a2a0c8c8c98d5d0216356c0ee805d239e359c9db84b11ac101d6002810b1ab607740058d69002234540878d6d08ee004c037817721160e5c073805d239e4eac6b38d6b2f7a21ac3ce87a11ae620d4b4990908017004c03781772116001406880111a2a35bc0c091670016044441f980e8017004c0378177000a039c06880cb0022345408793d31ac63e8487983190c8e1d740eb8d5e800b00146b4800b00ea13f44d18d7080eb00146b480111a2a01d46af800b0172355c0f38d6500de01ac93a8d61024a1e748229146817302e406e80751abe0c5c0088d15053e004c0378177072e4314092c0b9024a35b40028d690022345406e80751abe0a7c0b292628173002c0028d690172355c0f4981681730014232400b824a35b405c80051ad201ac06e80751abe0c5c0088d15053e216403781af1ac2) (q (ReplayFast.packedGroup 6 0x6324d1c52b1a1d26562eb9348929723b441596d4917f175c45f491f8d8e47ea48ec603232d24268fd87610e464c9a47ec5372836048a47cc6c125f923de428840291d71b1cadb427f8d8209fa474c28f0475238e3a19228919b5b6c8b9856e917f0fe4840486fa60a1d82435c5ad1fed217e1d983b510b306cc8cf484b8336557a423cfc1099d20fe31e922e8f1b16b43c6483ba4a6548490548358d861e4a414c4f500111e3697685470f1903d607a8f6c90231524a75914890131b0caa14807adf614bc31548058e760dec1be81b12cc5071609c81c4831f18cc809818e9003115c3ffc45d00a6134a3feccb90336285a3fdcc1d280a2bc23fccaf30feb2cfc1df8c208fe3566c61247db892e112c26a47d781060174074935e8fab1d6c2d042b189e20424032832b2d825e8415880190eb64a448ee81230b3d1f4e35c94d68f8f2fb409c89f08f8327a435f89ec8f7718142e485c503ee1ccc3c347b781ca180c37985c90b8a46ac399873728be1e1c3ed86b48f6b025c7c782fc8f671bb48e947a78e821d0c619479789ee0a8c14e8ee08a2b14546bb8d788f1b5504316478b85ba08ea3bdc36f0715089e113937c8ef30dccb0d47118bfe2c6a386c16f202a07d4af8964883970fcc0e546e38ed20dc446a46e18bfe1b6e2a792228caf1b1c12488a71036195a355c44328c91a1e31a871d25e61aba341c0730e6e48c233bc1d507d232ba33ac5d121a919ae35c95cc8be31d94a0045c1a82e58ea283c5070bb63f72037c63f00e605cc988822b00a20c1403745818eaa17e437b877e8a6b400c296c8ff105a221cad083d48a3706c40db81f90b89145e7368e6a8a2b024c6bb8e4505ea394227bceeb054e34da26cd1a308e1130e19b917c8963076c8ae448d80ae45aa245c49b1a3a3f84269873908d3014c8b54467a0f64c6a232c7691171107e274857708d510763aa8782880f44fc3c1440183f60cdc20a43ff87f22f321fbc3cf1001067e04282252a9e067a1f1c4f70b22165439e86450bcd0f161e285950b163d1a1e2cf3d0b0e3cfa1d7c7930e461952090c12128cd0eae0a8856f0e76152c2a6959d07290e861b996472b510d2eaf883318b525c4c2a383298cfe565a192d72522390c8e1328666863b013ca5542ff81fe013c05642f38aae15547cf42ef8eb60a2c80595e502de595439d87390b3e1684afe84fd03fe11bc0729613065a01ec0fa82be85cf1b7c8df42e18d120b363659016856b174c95385b8855f324c66342ab8be25852152c6bf2d450a7e01782df05ca0cd49d1429b8936461a146c02b003609ba140c60b03fe404213fc5110e0509f635c92ce84f71b7c3c0427982da0deca1e42778dc61b82138c4510ae108861b9814d0729072e16083d28347072c0d1874b21be2fba107c71f0e3648a20fac0550096064a0ebc3e50835073e1b995968347068c0e5c749180d068e0d18bfc835f1b04aad41a38dee1be43a681a3166e463c2fa841312da25ac07285ab2df5068e3a58bee833b487c30d871f0a6905c65678ac10a222aca0b2c09100d20ce4a5c4163812213e494541618ba2329a0adccad192232e2092c1f92b01048e399873b076903d66a584791a9d037635d848523f24b8a061d79d2e82039203ac06900e902f62a3971e81771b24a5940b98d92025c91c40b783fe184a039c49b0d6501be05580cf02063f84170403380623e0cad34013899e1354008c1030155003e3b387432b950036649877080171ce439883b280130cec947400783ee595a002c32f0e1e0d92001c49523a5000600183970012357c00080053056358415996c6800b00440058001000e0012001c011001600040028003000f358c088831b0345000e0048d5f000260b40068d650012357c00180071aae004468a800501ce004c11881611ab2438c01980371aba0aac17f9258801b00140878d6d0012357c00180071aae004468a8001018a03040738327217e35cc038879d21ee490a004c003000e355c0088d150002030400280e7062e0c8c18e8d631aca35841ce9065205a00246ac83e125125d346ae4009800e355c1ce8001063a358400283171ac6000c0088d1501ce438c01c80371ace4edc6ae4003802234543c6800100061f5c6b24003800203140088d150012000cc14400b8002001408597fd1ac500060038d57000a039c0088d150002030c006800b24f900360038d57002202da005d453001635a427091b68017001c6ab80050022137493e80b68007001411482950eba032c06480111a2a004c1d1926f0552359c0b18d628003001406580c90022345400980010016357c001829500120e8c1d582a9054e358c6ae807502c6359a004c295000e355c00280e7019e004468a8293203a35741528d63021e042c33c8d6d1ab635a40ad88ea8007001c6ab8003033a000c05d87a510321e7442387ff000e355c0f48d7103c23564000800b1abe01cc0048d63000a004c93e800f07460eac0378d690172357405e800d1ac102f600280e724ca03d434a86fd0e02499c6b940b9800a49f406580c9002601d4245406f800a001c6ab81e91ae207846ac91df0cfd003e002800301761e743ff80071aae07846ac80010016357c03980091ac6033c03787db1ac2003c6ae82af2039003e11290aa800700040058d5f00e6001c6ab800501ce004468a805d203e) (ReplayFast.packedGroup 6 0x160c1f383ef0b0e0714330875f0956153cafd83eb0fde0b8432295e72ec6126cb2542e187ce153cafd81c50ebe0fbc330867b0b0e160c2f587ef1f2e18042fe85cf07d62644a57946d0ff657cc35c8c1524120b8439c902b2cbd0b8617086731ec51fbe14595f307620edcafe87ef0e721a227cbc67b07ce0fbc30081c50cc212ac2a795fb07d657cc93487392f1a44747ea842b0b822b943468f969fab1ce40e284ab0a9e57ec1f58667061e097413395f10fb63e8e5728f97a9422f6a33dc1c50a9e0fbc1f39257238648fc33d867907612ce6a038aee93231afc35b8c128cf707141f783e724ae470c330875f28e207dc19b978d076d19862a785ff27863e5c33d91c324f648fa0e2c3e713220fac0e28af507d6071456a8af705d20f9c7e883f90cc2173c47d4661a4ae0664308c8d7105a50322c2cc190d72307a245d42b181507161f383eb07de18440e285ab091630945a097a517d62f2caf58c0f0ea216142e788c5269223fc289887318421594a9d84430d22305a2c2c3eb09562f6c2a79223183a1ae435b8c170cc23082245c1c50b5612ac2a783bf16620f0c515848b24463e8c7ea448b96861d242558b31165e184459c81c50b9e16148078b3f0d22405c7ee8fd50d96140c2454fd1964a3f4456d41c587d607147e7c68d2a753e8e59e86910d6e2cfa25ec5eb09793e262f594c8838b07147d18f8907ce0fac2a78aef15aa2b6c35c8fcf24622bc20e2cf890a9e07149188fd527fa1ae41df8c1c9fab2cec35c8b3c838b3e8c7c483ef07ce0fac2558611038a3f5459d86b9167a3fce24d97069fab0ba47e78fd1877e3ec27e7c3ef07ce06641fc88d71066241c46285cf09793e8e1f783e707d619ec3f84f8987d612ac7224c2391ae173ca5141c598461afc35b8f8917aa153c5f287c118262dec59d8aef093648c419281992386071446b4f89983219ee33d975c98473e24611467b9f2e19ec9e24c2398462f643708f7e9f13153c5bf8bd9167e3dfc1fc9231244606642e788d7215223127bfcc150d72306a723c67f076d1f5690893f90761184630887d4932317fc9e187570cbf1e0c118c1f7080d008e4c883ef07ce35a42a795fb07d616a496d865f0ada391c25e802304a2132c118461193220fbc1f38d690a9e57ec1f58f7f2a7616a496d865f04a215b472383250046132c25e82318bfe1804308831104620b3cb3e82be9eff0fbc1f38d6907d63dfc32f42b385664fe41884f7f8a9e329a727c54f2bf617f43008f7e8fab0f9c1f787d51c9d3dfe90486110d253baeb6797629c9f153c7274e45ad6e2f6a3eac54f2bf60fbc1f583e71dd61154226844f1c8a16a496d865f1c8e0c94011864304ae12f4aab963b0bfa18043ea859702f608d4a9d8611057d1f5616a89770ce21f52775c5a924a518461a883570c21197e2a795fb0b524b6c7238d6d1f124d52255c4ab25b612ac2d4854f07ce0fbc1f58eeb095612bc72286c12bf615b472384550cbe113425e8e6b2c76215e3fc86618d2254ea25ec54f24ae470c7d144ab8d8212ac5f484ab0d8230842558f7f1dd61b0435d83ef07ce576412e8c1b0c7e3e5c333843d13da5a3443c9421184512ae7bf8eeb0d760fbc1f583e7095612f442b86911fa219847cb83c3147610fc7e74fd182e61fea42bc3eb0d22581225ecbeb05d23ec42558f7f1dd61aec1f783eb2f4a2f2c4f78c1d087e5a340b9887b047a20843bd44ab9efe3bac257854f07de0fac1f382e9087a3f64bb196b3085649342558e050d223f3c5f58fb1097a5e942b292df0ef512f67bf83eb07de3f3c5f597a5179629342b2800110ee12f415388569f9f58141e189bd149e508cb464fad878628c27d4d2df07153e5e2a785ff27861d5c3c194891f1f07dcbc64f7f9dd60fac360868b15e53d8ea0e8fdc9e7f590c2f5934d0c5d3c1e4f4813917c93bae36283eb15de1b143608c15182e3b861e1868f148d161e2c391c324ad16262c48c189cd73e249a841c590621f740e282030321393e2d4924929ea0c92723d6430bd651da722c54f0bfe5d749e187572416470c2d286ed2929381636f975c9af31cd439d90929aef1ce40358ee9046e19c43574129825206da6b9c5410bbe15e25b7c3f911892d663a6874916b11d4ead9875316dd35c62e8850d01b935be6498cba9adb05140a780309ad705a4a76420b83b2082a414c10d105113a62749838881f1d3c2074d69892e5d926b3c0ed2dd1359635e96449ac7021cb8b4d6189c2440a656c7631959068e30b81a288030ea42004d5f80965f22002c10f0009357632496f09ab716a4b894d59865a576a17fc0691e0d07460e882fe8c0f1d5c3034d578a8e5c3a6a7c1032e8d353636394fc9a970dccab6472f8e861cba68ac37f2c0133663b192e685f71b1c17d4cd784565a1265cc6c52af132b63a295988c0b1b1c9f041ad8c0a06b2653c37d2a19321e21484330ae11efe7e093ad09a513fe35686b309fe4f9a07fc0ff23c9170ea348c04827f45a43df813e824b170c092405580aa3ffa619c1db0419082e075820a975b0cac946415f83c2057a5b2c0530856132c22d4b2b8e664f3a07acd4b01ea3d8a58dc4452805294e0a892da946b1cfc3c991fb11521c7498c4a2daa06227444f88a711c2518c98c4a219156239ca318658942f552c8fd49cd8c3655942db49a982d2))) (q (ReplayFast.packedGroup 6 0x10602a85ab0c2e15d41f583e705d217dc2fa85f30c4e027c02281d90082044c6e080f7041a1f943f4905b1032057c6c2816f082e54ec6e382952245044e1f583e705d20c040878db7215a371c1e7811315b60f0c7d84113879e1fdc4a785c0808316ac02a8627013e01140ec85f30bea17dc2e7861700460fbc1f583e705d2022c4cf8307061e0c346a78103064a0194072831322620a540899797032205bc20b83291c260f147988f191dde3cdc08b8041037a018c211819e82270c4c0ec8575022605ac1948e5f00be0712194c0f706925bdc1064045810a008c2ba83ef07d60ba46d2899f060e0c3c1868d4f1dae3ae47598ebf1d9608941518045084a0c94194979702f6044c721805f22a2057a194c0850322380c2ca8117205e3b443f580630f110c960ca819702d65e5a0e2c0851e323bbc7a08f371cbe08943c8815e823f0c944f8409f8c4e17cc2fa85f70b9e01542d58617004615d41f783eb07ce07140c8819500ca01240848157004a00b408f80e504160ca40af87c910320f9c18983eb28262e94174946b2a76170c14a8351013e3afc076834884171d7c81497a2838b0faca09809300460f9c5d2819907de0ba40b7816b010251aca9d85c30a76027c0e281c11bf2484c91496b3090212e426a8e44838b0a5403382e9216634b40bd81091c06039401d831306a2418c75f409f8a7606fc0ec80eb041646ec3f1803b24521eac90984b9013d01562d5802307de0fac1f3854725da1e348cc81450bee353c0e2806702de165c04096cd1ada0154954831121fe07be1a8953a838b16ac8cc8d4f0c1e1e3431392ed276617dc0a292f70a8e15d40ca9013052a071471a8e931d56365c0ed80eb09c6164c29e8e9703de0e74751857f22bd138e04485751ab63aa420b87f109c63a8c1cd905d07f62c920e2c5ab23324bb43c692f70c4e183c0ca90131a9e17dc0a285470aea07146c28dd902be1f2c42885831ba6138c94e45c1a1d236ba2c1c2950aea164c29e8daf03de45842bf8dc6838b16ac8cc9013052a4bb4032860f0f1a189c2fb814525ee151c30b8575038a164c29e858306520ec4177858581aa106a2c1c15f0f92416c81687e504163ad4b8291611d9215fe189841a8a7b08d433f828b070907162d5878d0c4e4bdc2a386170aea5dbc6ad87350652057c3e5905b10a21f941058ed71da2071494e4329882e399c72187f1037e276c192c3f913a908fe07492d6838b138c2738ed10d023b7a0d5c829256d008e01185ab07ce008c1f784bc804707142ad83e707de08c40d5875f082e153c1f587f12cc254ec3b185a925b615b4192814f085612040118e45047e1cfca3c95eb0d222f2c295850d19fd08fe1f58e45087a54ec46187f90d22116a0e2c1ab0ebe1d1c1f383ef046207141f582e928261fc43b188ed105608fc84085cf24ae0664194853d0a7f2b6c46b8ad48a7b0efcb4a8b24865323b441585c12d2a3ec211fc3eb07ce1fc43b191fb2bd506ae1f383ef046207141f5823f03563094a09823115ee2e0c3b48bed0f8e083c8fd41ab87ce0fac1f781ab223a153c2e3823f046216a4735853d0fe108fe2a781ab0b8e44741f381c507d617f4194823e8a7b49242a7856d00ae10acafd963b028a4eba194c5a915ea1d143b188b911fe260c2e7854f2bf649242b6842b00ae0ca44628b411ab657c42ca8e4686530fcc19495ea847f153c2e385cf07de07141f582e91f62504c3b1879310ea3f9c45c88ff113a303c4f78af5130a2604bd28beb25f2186c10392290ef6083c2b282050a7e14f48408771008a0fe41fd90912d724104412823f07910ca66ad85952f4506ae0e28329281e0fbc1f3823117060ca439f83e707de06ac300978d2386066411881c507d61da4476882b15ee5a541f983bf076a2d0a194c3ef07ce08c461283e707de06ac300978d238606640e283eb05d23ec43b18af50e8a23b441588d72d2a2d041f983b483db4844188409d81d602720d5c54f03560fbc1f391c30b4a470c33c8fc91f1e0ec20d5c54f0b8a0fbc1f391c30b4a167c11881c507d60ca406681ab03da5254322857f070a0074954822d015a35dcb1e973b02e60c443659479067e1fc472296610ff21d8c28892c283db0f9c1f782310a9e488c5d98329035607b406685c5238616940cc81c507d63f241c2822d0b0a160ca3c85c107ce0fbc11883eb0fe217f60e2940e8b832b645918ae10b0f453c46b458387ce0fbc1188bb30b0516161f783eb0d1a1a2c9b1975f2f2a5acc0c6458387d651e40e2802327fa236447988ab10f21aac255cbcb09170efc59741ef83ce07ba011c3eb28d6008ca9d43298a9e0f9c1f7978d23863f242d242318bfe4f0c3ab87830cc208c2170d16f113a1d0c21f850d244e18840e1930c85931a5c16441c58cf617f42f585cf07ce0fbc0e286610ebe153cafd83eb05c239ac0b785a10956447421883290e7219c42c384a70b82160c727868f0e26140c7ea85851fba122a2c3c1c50ebe153c170816f0b420f9c1f7867b0ce219e430086612e764844af2458393223dfa194c54f065112ae300854f2f1a3f22170c67b07ce0fbc2c3858305c219ec1f383ef038a19843af854f2bf61fba170c4ab05c23e5c33d860107ce0fbc0e283eb1ec63f563fd86b9182d3d8e2a7864524625e3498f44ab85c212ac5ed42e18cf6) (q (ReplayFast.packedGroup 6 0xfac2d5953b052a0f9c02280350c66008c1f781b505d23ab4007830f06120c0c12d825d1b2e3a7c74e80ef1ace205440987a10f564b5c8d68d2b1d4e06149769782801f16ac1f3804500ba008c1f781b51d4600d475683eb2a7618cc10e862b0be60ba474a800f1d3a0c0417f8e9f057e3a5c07d8319030a088c9b78df6801f16ac1f3802307de01140da8e9500ba3a8c01a8ead0c660ba418f8225001e365c1868e9f01f64dbcb8a8df7030a34aa007c5ab07ce011402e802307de06d4751831f05823a541f580351d5a54ec14a85c30c56173c319857505d2024c077803d06220d643fc809f001e51ac976818502f234ac71a80710736079c99d403587ce008c1f78045036a16ac1f582e900aa01046758ced006a0c0418683091d3a365c74a803d01020174a9d85c328d6463c751829506b214ec3f8831f0ff2027c91488ed071220ac29f409f8d7e1adc12740818b5605bc04092bb032a0644856804924760dfc0ab408182de45fc93f859d2d4a3ee4b3284f12b2e579c94882b12d1d00d6020805507ce008c1f78045036a16ac30b8e9f006a02041898319062a0c5c18d8ea31d3a3a5c758841b011e01a40d5408182de38d41cb857507de0fac17480811a5603f404f80b501da03dc6cb8e93061e061474a904b1bed027e04f834881fb0a8c8958e94813f205440b905b0fce5d3c6198df7030a3a4a040c16f00da03ccb8a96b503263a548bf93c10aa629da01ac5ab07ce0114020861700ba463c1f3802307de06d474f8ea306320fac01a953b0b861fc414a8ea307de0ba40408e9322fe05fc0c28eaf1c6e38d46fb85e3013e0e6c6cb904b061e3a5204fc08301da0d2440c8a1081030774194405da4da450201ac3eb07ce008c1f781b52a760a5474f82e91a5603cc01a831300ba0c3c6cb96e325ad01761898e9f1a5603ccb8a8e94806b0f9c1f781b51d3e34ac07982e9006a10541878ea31d2a0c64b8a40458b565d1201ac1b5082a3a7c6cb8d2b1d460aa4076803506325b92020c5ab00460fbc1f580412df618b493f978f008a06848c7805d02de05fc04f80811e8e3cc47a08d3f03d6267c82f953b0b861fc46e08313052a0712040c5ab008201740b7978f24fe5bec180811320be020204fc5ab008201740b7804500460fac240809f0602020204fc16b1e8d02062d580410c5a01740b783e701025e3c93f96fb061a0c2407e86b1013e513c089910d0a4250fc159948482270fac0f7409f87d607bc477405d834201142d580412f1e49fcb7d80550c2e008c2ba83ef07d60ba42ce8fb909e2044c02e8301061a0c240f2831306a20d4c0af809f20261354403415f833e3d6204fc1991c6e059427182250596057c7428d851a4a03a404f42cb8f861f2c83b8899058e0f8c7af41e58b561674278927f01ca006401281572e86433a0d0c0450b560104bc7927f0c5a5bec30b80230aea0f9c0f291410b3a3ee453b811300ba356419690df0e1e3e34a1f405d9e8e3d0402e8e5e808b16ac020978f24fe18b4b7d80550c2e008c2ba83e7008a07942ce8fb9034213c40898e7f262e057c79387c9205a45041cb82cb08360cdc4d38f08859719c486f41e582de020489490df082d068693f80230aea0facb52859d09e24c5c0b281a11d0a07942da84e507c6224444a87cf1ac634940c28ded064a45a4acb8d85066e479a0d0c57524fe1674278931702ca0c547dc84810d66008c1f783eb05d207840af87c30f963f2c83b87ed11320f8c0d082cb1a32358c0768d551bc20614023807f061e38ac14a903109c50b2e27384871ef60b2c414819b121d06860af87c30f9e078408c81a107ee139c7bd8829003200944cd893d02ae04e471543f782be1f0c42d8fcb03c20c5468c8d6301da35546f091c91a9e12bc7b48425091105967958e5500bb079425c40458b5601043168617004615d41f783eb05d201144cf8307061e05940f1805d033e138c1fb8f2b09723952271cefb1c9212e62da84e50f2a057a1fbc575044a0b1c401905b02be3a142da96650b85067e7938ef51cfe0894bcd815e80bb15d40b7817902fe01746a88f271dea0aa407983f680bb0c640f1819f00ba03cc25c8e2b1e563bec112936e897302142da84e52b2905967af8f591e3e07942da84e50bca224c44a905b1ac6057c6a3817f1ccd01162d580412f1e49fc31696fb0332185c011857505d201147af81e502ca399c2ce8fb902be044c3e58f5911320f8e2da84e50bc905966e3817902fe37ec6a382a9216501168c785ab00825e3c31696fb004615d41f582e9008a03b4b32816507c60c940bc817f033e170c15485b52166070471543e38632057c3e488192a760a541a4432582d63a120cfcd5502d716d42e141658b5603b418c81e3067e0104bc7927f0c5a5bec01183eb07ce05940b5808102fe0c940cf84ef20be1d6c2d5927f00460faca28873b0aa2511c16883112a760f16128825b0061067e2d580410c5a05fc0b581990b3216440cf8739086a0f8a192cf751aa21fc42e182a9038b178c3eb419f87d60f9c39e83852a7608d411682be82cb16ac020978f24fe5bec011857507d616747dc81131cfe1fc42e18d190bc63dd2089d05f1fa60b4437886ae813f02142da84e52b2a346402e8d24808b378493f96652a761fc42e182950ede16d46f18dd92e0605946db87f71b5d) (ReplayFast.packedGroup 6 0x110ca7288712aba292441585d3039508ce1198041002e047c1e18a470d16292c48b891b06de1da439f83eb2a760acc14780212a7214ec9709229258221c435b8749105629240e5c1cb28d90ace0b78b2b2bca329c1f980212d2a04d4a9c42338082005c08f868d12e625d49fe816f05163e341d88ca707e60084b4a813517c9088e5ff868d1485082e08f80170082003c01183eb17fa066c5fe897112de5464a57828b02de2cacaf28ca707e60084b4a8be3026b20bc43a92e0808f005c1df8047026907be2888708808f151c4ac8957008e2cba09ac017078604d401183ef023e1da4020873f177a2f144ef8bc1147614ec970819b245221c443d86bf10561f7c4108bc923ee07243bd83590582024cbbb4135802e0f0c3468a3a823f047c01183e7002e010439f8b7916ea1d9c29d92291f5a1a345bd86bf0d1e2dfa08fc3e7002e0efc59285a9129a253c2a392350ada015c21e811f0c7a19145bd820b16f900862a392db0b52356c6b684290ad9005e00783eb07de005c49d8134802f005c010806500ce3ecc0c681950b52055a09ac3eb07ce2b6c09a800f00460fac02082232cc2170c0cd823328d64b84438888503de4b2c3ab87f0846704d41f580230446170c0cd92db028a16a40a785470ada10f41f3802307de06dc1f5953b052a0ba43ad95a30d1a0e1411992a915de082c74b88db1d39088e040802307d62bac007875f026a01040cd81ef87d62bb457392e110e221e4442882b11ce553496585cf15ee1e0c1f996230ec104d61f583ef139102062a38047a5b6053c6ad85a90ada10a41a5404187de0fac02089c90102070c0de8203008e04d4007802307d60fbc020812f07ce2bb45758ae702de088c0c681ef15ee3fb496541ef8e7e0fac57181ef15de110ca87943315e2093e24087b283df0fac5718aed0d1a1a2c8988af30a26365480996c8810301041f5802315d6003c5768081033604d4573853b056a2bdc49b824f008e1da439f8ae305661d8439082cb15e64c9480886070d160b14304841101ca149c0f742cb8ed20fac28992770c421adc44e8af1105a072a162c6e5264a404430387130c1210441ad42b391be239c3ec88871142071c8f695e90c42024c240959315c90ac6082916c849f01041f5893a849b1fb41264223825206d40fb922a808f011c1f5804115a9082e39f950e83df2b8c572813115dd04d609792da82631b1451a40c780325bca020c12f25b6011c0f78b330ebe02040118be107de278c0cd896312be010406385370e3e04c45f3863f0562082c39e842b2be2505cb5385a3248104c6040800f00460fbc02081ef17c62f844f181350262031c15985450e3e011c599875f05d2093c0cd8131026a25744b0836f0ed21cfcb4a83d707e60c7c16282230f1e16ec4018837111a221c7cc82c9120a227468f861d040a1012159c5450e3e0fbc4f1819b12ba25841b787690e7e12042d982b117ce121c127969507ae1a6416292f90f1e081410390c28563458c16091f7049f3fac3b040c787de07bc0238b3302de1d7c040802317c2278c0cd800f17c601043b4873f07ce18f4af3820b036e093c44e88df05621db40638831106622343b585b90b9e1dfc15986ed17cd0ace35b868b17d1031e0cd895d12c20dbcb4a83d707e60c7c111861b0c3a03e410281c3080a20dc41c905b018e23c428284db1aea2f3c2658e3285634c545f6424f905a221cb4a85b907e6088e2e785d30f062fb2105c3eb0cce0974b0241ef87de010409c83c30d1a26f2020c02307de01042ad81391e0e279c29d81390712277ca69844310ee21e45104041825e4b6c02041eb87125ab2020c00f0046011c0978be317c2257c4b18be516661d7c0b783892a725ab4abd8be917ce0d640208bed05ce1b7c20884130efe1c4cbd5810d209a0632020c5d31fba140c02041cb8dda45940e5973a81030f9c1f783eb0101011e1f383eb07de011c040c12f13b62b6c09c92db16e9011e1f583ef001e07ac02380230e9a0e5cb3085c3077e2724571900f0ec2174c3f8875711ce228446f882d02722bb45758ae303365b541f99718808f003c01183ef07d607ac023839702722bb45758af30a7602043f883f903db174c01a4081833640441f99551010107ae1cb812f07d64b6ca3541e58eae17d43c192b7038b07c420341758bee05d20d5c41b065a522a0d0c33b0835067e6c6891282d70b04b9d41658d9a1adc968415f805a007c0ab411fa64257c42148d5a82272d0c1e08a4e81fb1bc48e94081a65e5b52023c3bf139100d60cd8534801f0f9c2d58045006a46940078081008d02d62d1961f0b4102060b7875f00d201ac06d85a108361cec3e84047808a16ac01a862b0c6646942f9821d001e0f9c05a808102de1d7c0c980fd008e1684056c123066e2caa023c0d502de0f9c1f78047003e10c4214843509fe133c03f87d5015a0d4415d8310808f05bc1f3809f03ea011c14883b11ab207b207ec16f0ebe106c09195e50cf219ba05ac16f0ebe16ac6ab919926aa356c214809f083619e4af2409f81aa57c4105408187ce57cc1f783eb0102356420d9211066e565c1bf979727820c42040c16f07de0facb2f95e52bce0bfc0ab9797278200645d6831080e3016487c400f80460fbc1f583e705d2170c0078fd10336506202ac11f13b501061668712801f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec18a80630cda1d7408480e701a244c41d19731099613fc29b8f830b5e185c26b961f086a31c46158c5118ba264c28c8c590e9611cc9cc85e1260d030618a8063055a012c03f866d04520b343ae810901ce032415891311b0a3a1c7408e43010613ac3808191059609ac1d180c121d6134421a8e6f08e62eea135c4e31cce09ac0ee82e920a10c5603182ad009601fc3368229059a1d7408480e701a2033406482b7056244c403296ff02f6060c1d3816f2686132c332868b084a18c418a85970b42137c6ed83411bc516863188e2d0682389a2cbc6311db20d0476f44df8106018c0e185971ef63d847bc84df2079165e318806309d60d0481e8f5a86831c045e48c0d08e64a5218acf491d7e37047a18f311c26138404183f680770adc01d8e5b03063cf201dc2ad009601fc03280c904520b34336875d22620c5417490b706420e1c1b983ed09960d040bd81830366388c6e98f2500763aa21a0cd7f05da394a18ac0bf055a012c03f810901ce0ac489883151cee39ec71f8d7f1cea06243808de923ae413c3d84315855a0ac489896ff02f6060c7118dd31eaa3b440e187ae818308a402582ad059a1d7415896ff0746165c0c840bf817e030418a8321a16e0f947c94315856e16842d9818306290306032804b04520ab403f80cf01920b34336875d017e42dc1b984cb07da357c332868b0212033415b82b12262056427197310ef23e0c7c285c101820c8418d8e991b623c5c75b8f13037e1f348aa40c181820e5c89885b5062a06242d786170682370c7a28ec11e72385425d917086830d041a18a4a862b3d2418a8f2c8b830ab4025822924b102fe18180be8b7723dc3e540c59ef23b746ef818923b238a205fc2e9018a030405f82ad009601fc11482cd072e033415b82b1226216d42d085b302f6060c0b483e71c5a0fbc76f8f491e5a06c4957903e8b6b16d4190831b1d6e36c478c91d90312381a2dac5b5062a3cb46dc8ebb0312476470545b59e92370c760818923b238522d9c2b70b42395c18a8e608b430adc193832106363944b7f8f1089d307a42bb8fcd09d116660ed81e71d8d021604290668b2f024439e8437059516562df84f92c3d164e7b284bb1ba9046608c80f72149160e0cd959083af034c0eb457f8d9a1a7a2a9c4e106361c0436c45458ebe16849b2873b09fd14f67b687011e7914d624294da8a2f1d043a18c828a0f1d2c5ac40ef81de03e46d245059f0615c2272c42309c913feab092fe89e33d7c2bb8f5489cf2cd45fc83c11481139603184eb20e1138e3ae83730769136e2a08be089971cf425cc5570aaa00c2244cb3b182e0f045234487937a27541e089ee88ff10dcb2344359cda145c6c084bb1cf910963c08614880b0f0459f43f7838640f21f1c2a7274d07ce31981f30c550f7e3c1862d105218aa1eed3c12d66199a1adc07d02230874088434b8ec61da45dc43498c9a0b5435741e383c607840ed81e71d15078e1a481d903c638ea1a4ce311c5d0ca67c98275076504b62ab812c864b022c1888928863f023c9f4431983ee0f7cbc64313992a32fa184c64b0c9a35b205ac0b52d4e05bc32589b10d5e0f74bc842ff9fc2554c91142cd80fe033c14942cb80ca0124b9642c98e261dfc08495ee827b05040ea40ed8a9e167a01dc03b01da0bb408b81c10279021e043831520e50b1604380831b650ad6269939f099d0ace1598c690d922b1a159c6c70d8a2aca125d48f158e1af46654241ae361832119c6c111d9082e3ac85ef0f05072e24d91d2826b1364344411f85aa193411d409d8ece1da456e40478e821afc232402395d627240cd8ada802f1d04a87400f802e0fac57a800f002e0fbc01180470eb60fac1748fb1180a0dbc0cd809d2f4a2fac09a83d507e6047c90a954c823f173caef87831849027600b82e91f62011c0118c050336003c607809d184a072c08f8c1d04161b7461086bf0d82305c5ed82238b5202f2105d73b23a60b0424091f71fe2485a0e5c2e91f621da43a291fd11e623b4160888d2b16485c365869d2e76307204ec01705d23ec40238023180a066c1b78769001e303c3a2875b013a23b441583d507e640443c08c210d962f2c28992d0813b02741f996951062047c60e86ed0efe474c2e7848123fd047e35c86b7182e1a2c610409da0221e0461086ed0d6e3072023c01700830fbc4f7401780460fbc00b80470082242c48689e7078626f434689e9077e27540b78f8d194e00844f1844329a21a3c3e040418046005c08f80470082066c1f5946902de0f0c521896d12d61da41118f8d194e00845f08443142e1afc3478c028083005c020811f008e008c1e183eb013a51a44b5896d148605bc111828b1f1a579465383f300425a545f0882f088621d42b2409d8082005c08f820b008e0fac1748233039609043b4813107861cfc15982b507e65a54417883110663f9c47088550fba22343b5877b0ec240140e4865304961c7c04e85b90f5a18643d093a708fd0ad63ad87690e7e10743c085cf0dda0ad435c884b0e3e47ea15ad77d27e509063a485d30a0e4c54a0788fb202e403c46f86b907f61b5c40d882d11761dec8fb907704820b22159c7f11316262414582ef2bca16a41f98bed026a5a520e5c2330082005c08f804704160f0c1b783eb1236245ca9d82b3051e0084a9c853b25c2) (ReplayFast.packedGroup 6 0x4c2402785708aa702cc984805102e514f6b19851982020d921f0c51907c248c228cc64500e5142691193ed0e6e13fa1a6c34d0ec62f3227fc49b00e65bb42e4434d8eca0d345e344f1986a56bc622434d8eaa1bb41a6878089d317bc39b87310b8a1a9c21a44e58e7a137e0329126897701942a485ef0b5a5beca4184a10bda15b4905862b221e1cc441d84c70a5e0b744db44a180ca17bc97283df086911ae2d49248888f0874b3a42d78dda0b5a21ac5ef0efd0d361a6840b08472cbc5e583bf07ca2b8a20fc4451779100e25087b687ef192cb53434d8ed22dc21a0c6ed26450c863ff8fe0862b218c24742cd8ece3e6a165c4490ad90b1e01e82f1044a026485182c6858b1d8494080c0856f1c6c39292c0854b14e447141cd8d8a01a206dd45927b103662d884a481971cec2b8406ba49e0752034c7670f25019e3628b1a80cb032c49b806900ce01944c1947507622cac1f980d900d6259c3a5876111be20b443980db268e2534b4a8199290625ac0cd890b043221ac0c6895f025e4b8206dc0cb126e51d40338069257257ca035c06700d22cac0359655248217d4af940d9819624dca3a968b00ce01a459583b100d60734b2a92412be61df4a4240cb8196245c9a289410782260a065c0cb04c225cc11e806700ca036c0c695332d0e255c06c897d0b5616b44b3898312be1d2c15240db81b2032c4be826112e61afc4ab823d025e05444af844329521972065c0d901b6032c0348065057e0fac1b240d9858a036c06c806b00d2019c15b894107624ae4b45841b0dca1a2215bc2b713050b164c1875d12820ade1e0898e855b1914376945684d7347439b922283d313c473341e78c064ed20edc6ad0d660cd4b77415dae0e12047c04125824a2e142888b86824b14342898b8c822b1b3c2848702818b04140c597950ae503063609300817f104cb8e409b881609ea043d51d28d9020e45e81d4807719e4339803a80bf300c60685d117ed00fe5718a3b07862f2a01dc0bf055a012c03f810901ce0adc15891310076017c043809b007e06246e98f3d1da23dc404181db0a7a138482882e905da0c84792403f8136021c01d804b055a44c411482cd056e01fc05f83970212039c158803f1b4237546df800103b65b44380811511e2414c3e482c510320c84174834c807f026c043803b017e0ab4025807f04520b34336875d072e039c1588083007e37fc76a811509c2414c0f081e703d23a3c76283f71da500fe04d80870076017c02582ad226208a416682b700fe4a6405f839701ce076c0608e251c36383c27084bb007e1f1417482ed06423822060c1db010604543d4905309c2164a04dc08700760ab4025807f04520b341cb8109056e0ac48988f3b1ba23db476781891c42476417482ed06423c8a043c2ad009601fc0648229059a44c415880e702120e5c3ae866d017e4a6401d8087013603046e58da31bbe000421181db09d60454478808520a642943e58d950112185c4288dd708d6107c2ba81251bb90306156804b00fe032411482cd22620ac40738109072e1d7433680bf253200ec043809b010603047008edd022a13ac82981e103d2166474883f71db5030604182ad0452012c166839700fe042407382b703b603047a28e1109d65e7a060c08302b20ab415881910452012c166839700fe042407380c92262019406084eb018a0ba417683211e5103060ed805f20ba228c2ba87e11866185c28285ae8137017c0c48f791db2376c16595dd09d6076c04188a3010a41743f08ead0aee08247bb81bb2722470421d408789ba00ec02f80bf00960ab403f8229059a0e5c07382b7056244c411e809b018209ac239840309d22134427906f1f961f9c40c889710da05740c48de31b4a338c67287011ac2076c104834d010e02e20aec39726860004345811511e205746d381e70e02154c47d8c4a84d7030411482ad2262012c16682b1056e01fc07380bf0076026c1cb80d1019a37346e78d9f04d60624380868b12fe0c52060c229055a44c402582cd05620adc03f80e7017e00ec04d84dd019219b43ae839701a2033404180c10682062418a8dfd022a414c0f081e703d23a347618ecd07ef5cc41ed9006862b137402f81db20ba228c3de90530aea15dc3f0883d022a387418a8e1e868313740ac805f072e01942a28f6b1d96076c82e88a30f7a15dc3f0883d1ed20c562a9876d0c26185c619426b855a012cbf140c188060304424864f0f563e5417491ac8137012c04d81891e923afc6e08f3703b6020c23984e481370e5c9a1864f013600046cd8dbd0b7623c204dc4dd0106030475e8e0d03b65e7a01dc0bf00960ab403f822902120adc158913100760c5404d8e391af6397472f81892686379433281c31cb245548f184028137012c156807f045202fc01d8315021244c49a1864f0cca026c7418d871ce6030625d803f08e6108c2018841088d026e032804b055a01fc0648229059a02fc01d80c103124d0c332831500c619b43ae810901ce0344158913109d609ac7208d831bd6020c0e1903d1cca0e8cb9884cb09fe3e0c2d7861709ae026cb0f843484d700ec27582ad009601fc11480bf018206249a186650d160c5403180e7056244c4380826b179211cc6be80831c7a35f473183f71bcd09ae032804b055a01fc0648229059a4d0c332868b017e)) (q (ReplayFast.packedGroup 6 0xefc59783c314761fdc5e087110a091fde0cd96972d2a2efc1f9977c8fdf1d041a686bf11e622340a8924917825a5c5298bbe8fc72f145e486bf0e822dc42d989df0fa204dc1a692f70fbe2efc5e085410336212c47685cf10561f8c57187c52d2a1d64a9347ed8a8e1e323f5d233047a15cc3f4c43d1f891f962e783de8fc705442b785730e7610f4a4e839487bf0f7c3bf47df8a924924a4185ef28ed1f5e3aa878f0e791f4609b834d0b522f145e48bcb0fa22efa3eac15124651f4635f95be8f9f09c401847cd83fe549420a47cb86a20d5c07247c9adba18ba3e3c0cf1f551f163d38bca8f871d5437687868f6f137c35a41b9ac4a06e43d8c5fb0f050d9e1b383108f5f17447fd47ad88225a023d3cb2f077e2b8a2fbc153006516ce5e281371ff20fbc5e5834d0a0a2a44a7388de8a0b1d843a58bbe899b56fc5df44038f7209d43c34007880e001c3c141358e6e1cec09a406bac9e21ac0a585ad043215cc319862d00a61334803806a826f04dc5de40b1820202c209bcbc50b6604dc3d3834d179617dc571840313be04e41df8b2f0eb20dec205922b04f62efc5e385390d7248a2032c0650a090c7e032831e8a8b01942a244cb80ca132a25cc06509710f7e03283de86130194184402180ca0082040c06501010f1603283c48f5301946b6409f80ca027a3d0c0651ad51c36032870c8f2b0194402435580ca0d521d5c06507550bce03282f282c701940b1412180ca04823c8c065240d1e3e03293ae8f1b0194ad542ef80ca0bba3c4c0652c210e8603283a081870194061427780ca09da3c2c06520bd1de6032926e80130194004403380ca00ca3b8c0652f451dbe03297aa8e5f0194b09470f80ca4832380c065286d1b8e03296788437019410d421180ca084236cc0651dd11b5e0328d4a8d9f019490246ab80ca57d2353c0651f151a7e03295f08d3b0194ace438380ca0e0a34cc06527611a5e03292748d030194904467f80ca479a109c065042519ee0328fbc8cdf01947cf40e580ca0392018c065006119860328f828b672ef409b87a7069a2f145e48bcb0d7e47ec38f83e515c61afc2d9465186f6102c915461d8d721afc62346018bde488a2fbc3e5026d100e1f4813683d717bca4195d10b9104de09b81eb0ca204dc0f586010bee0a6c5e28bcb178e1ae4313429b80ca1b7c958849b0536100c30e87bb05a248247fa87b68bef04dc30081eb07de18745e28651179617dc313cbbf069a56fa30ec6df09360a6c68e82390e621866199827a8c032ef409b87a70c322f1430082310c3a189a300c13703d62f1470286010cc21b145dd4661869a52d44e7440380ca038c06880e1080519462ff93248c3b1b1435c8c288c3304dc30e8bc507de0fb430c854f0eae194230cc7a70c021862328c5ff238a5854a4a9241080d189e1a6879310ea2eeca4d8bbe8c3b04dc0f587a71c0a2f141f6860107de186654886c7069a1e4c4e79227115214e42ae824915f118062228bba8bfb46ac2e441eb83d62f2a2eec74b0a7247ec3b088df10e61b8c3288fda83d72f245e286bf026e1e9c1a685dd0bfe07acadf8c2e83d717fc35f834d2d5a47ec11e871f0e9a1d2c9148b45025e07ac9198af88bbb04dc3d38b710bba2f122f2c49b0f6517765de85dd0e3e1d1c390874d0e961e0c1f985e50d7e0d3447696ad245220ac11e812f03d60f54919819927862be22f2c783080e2d140fb93c28bbb1afc1a691fa8b330dcc26c4067888a019c38e871f25ea4e6a29ac3eb152110661f99694834718dc9a54137977a2f0429a8599034604dc3d3853b069a2f145488bc30d8e534447688f3087a221445095511399068e09b8b710a6a0fac1f78bc1001e2b8c5e189df177e04e40cd84190902512a09bcb710b3214d43d385e50bba04dc5e283f103462f022dcc2b50bfa02aa0d1c5f7069a14ec29189cf087a133c24082cd0b9e536209bc5dd069a0fb409b85f70b7230fc0d191fa8bfb007c7df45f78d8e1ae455445dd8a461b7c9d190df0e2617742fc84710eaa17ce322966a8bbb1b7c31787850efe1d6493c45b98a760d344e7843d2e12120499285cf059904de61e8c45154e27cc0cd853b095e0d342f986bd18861b7c86f8c390e961d8446f8873110e4b849cc85b90b7a04dc2ee88448be714ec47689cf110a10f42de84812e11179629a85990a462dc43d383eb178a0fbc2f68bc70d7217945e045ed8a461914bb645e58a7617944ef819b02724b84438887b110a1f7c2dc90050b9e480a2f2c53b069a272caa8884a8bc73f04b3545b383d648a22cccbbd17822f2c5b887a70b322f1429d834d17922f1c35f86370f2616cc59785e315c60dbca4888c115221d2c0078bbe8bc71afc2f1459997822f142cc86bf179116663d385988bc70d341b9853b24525ab4097823d0729178640084ce8b3314ec3d986ed0902166416645c180ca5e748f894608b2b0ccc11c85952dcd0fde8c383f7136d14d629a8bba8b77404437287550c8a16ecb8345b386e21d3446045358b6630f46188c3f0d8a309c1a68a1687a318dc242853b088a14d4a4d872f10ee0f448f745b38b662ef22ddc5a30b2a1a3cb9845b38b662f122dad3991fde16da2d9c4450d8a53422d0c6cb0b33173c9914597805655fa2cac7332c3e16548c645938c8a1bb435a457788aa24c42b8404f8166) (q (ReplayFast.packedGroup 6 0x22c425380e124aa22f2063c3eb018d262e39d898b290522ee07088ba818f1a340634ab98e7a43ac2b4967e954f162436397a89483110c5a3497d888611045c540a7814e016a390d5e117d9031e34780c7154e2b0c520972b12fa0dcc3ae828b07660fccacb873f11da20ac8fd87210e962aec5cd962f19412aa62d581e4954f031c1f2897d158647ec3a68b3e8be3191cab340c7818e17c4520c3730eba0a2c1d983b703f629041f29233215a29260bd82be94831fdc3ae828b10720dcc1d981d70f1e0edc0fd869d23460f9452041d781aa075a520c1a10d11272e23786888cf74b1c2a7878c8be317c406383e51586141c5d991fa8be3108c0638ac307ca294c5d9940f23f61c7c3a68b6916aa53945b140c795861d54520837305160ecc2058aa70be2160406383730766102c1f983b7026e1cfc5548a49047a47ec3c992330e3e1d2c43a812f02fa05e40bd85610c6618b415f89990cf5031e145873f02a20eac2d689cb0dd2022c0488573026a031c36592d309a517c65538a4106e61d5414583b308160fcc1db813715862ae439f8a49155247ec3c9823d0e3e1d2c43a9233025e05ec2b082bf18e631d419f85f0957329041b9875505160ecc2058aa715860fcc0a89233047a2aa639f96ad102a47ec390874b17322ae470b8c9a954f2904541c373298929061f28a40928f251c1d58b4c95030e54525c73b2b4e28ea520ca411586292a53bc5490bde197ca414a4b92ae28d2520c3e51586294c09b8a4114931da438d8765102a1d84a188b94948347ec38f874d16762cf4a728b3294770ddc41d82710d5528d6a9491fa89b7136c5ef41c58bde59d40e2878293972ecc3ef8ba08a6314c44e549e3850a278a510c6cd081d28463aa84ca93e7054497647918bde160499186f90f21279e2a085df109510162028a4a93c70b4c11d49df8eaa12824edc7650549273609c925a939713d437d4313991e0c4a304c6092275263604b819b1b2514fe4c68d891b323a22011c0230a7d26de4db8a810d722a0a4dbc6bd0d8e2d7a4d8c7d32982304a4d3c3c11461266e394865a93273f0c942498f8a9a19ba1ebc3710586066c1eb41c9833207224c5c5ef13151ff63fe8bb693170c643c149898b52151c16589838f524b6a4bfd69111fd06e631990e70c5906960dc81a50bde101a4bec7690eca2eba4b9c7250abd14161b8850492df10fc633496d877e2bba4b5c3e5082d259e37587590f6216b4061496188265f724afc127076925764e7960492b326f4518819b1485255e3b4876516f91bae20886eb22c924a6226892884c73e1c207425584c60954018494f8cc2245a4a6c5cf2db125060cb90130c6519063208643107524de1f680aa8a63033c0718530926320e433749298c7a115444949178f521ba2488c50129e1243e10a818c921b18fcaf3440982da10241d8490babba064a482c19305620642293c4d70a3f149c28f80e491ef0344070821e8f631d6420987b080d70fa403548f58a725352478c13911c523be017801f04dd20563b4881486270c4c65548bda76a13e4458423984721ac245dd2452dae4ed2458c5492e4d2266330873c912f0334ab748958a921cf2449c6610e5d222e0c083b690f705b41d8486d882203921e8c74b07a120ee0aa883a90d7216c2b7856d08921ea242dc54b0cc21ea422885728d0b192434248518c2607e42e546858e6e191c3d4856e88d3133c23484d28b3b1a142ce484f842a0652417cd57105d2136b86856e905f116c8cc45f7829617da0dbc549105d047608e81b690932444ae248458ed2539a420c21d001120f62fa83de8f6b1b243da483b828e00c21d0c75d051620e43fb83a090730dfcb3348378d8201a2096c1a7025920c637c86f701c920bea75914490531b04ac4482589720e8240ac765175120160b48030900314e409c8fa90ac11fde12f82208fc72cbc1e08a3a8aa315443c6442388461842296c3f92ce2174c0cd852c8c2314d45e545dd8d8e2b2a29ac8010e7e04dc1a683ff0f8a2f145e68611165e2dc44ef8bc303da2f0429a87f707d623b43638a908a6b277c5b88bc303da2f0439f834d177a17745df85350e7e23b43f188f48c2304dc5e68bc50f8a200459783c116e2256451d83ab100a18421d5c5ad0755204e2d594c8900f169c8cc40ed8bd603b2402c1990e7e0d344ef8bbd03362f042ee9643177d200e25186ac8fef0fe47c3882b118a173c3fb96d490030fb43e247ff8ba642023fbc1992769161e0cd85868fdf054498547e39056308a3e8c6bf281d1f3637786f101c90ffe59783ff16e1141616185048c4f4aa417245eda64a1f3480845e38dbe1d5432285e32e0d14162428541033651cc2de4137979604dc28283e50f8a102c80844cd89fa1362140c5fb2f1d04de28281370fa22f1414086c70d721b145488bc717760fbc00785ed05360902140c28107e23fe43134281869a003c2664241a64a0a0412047d1978a1f4429ac6c70a691f4609b834d14a61332352c7790729165644586a487ef09ec3bf859507ed1c4637686450f661d542f145b3914a22c4ac14505978a2f2c5e486bf0e8216cc1a6871115c60efc45c8b2f11be0dec205922b0a0912ee985814f09751c461f285b397922f1435f874116e216cc4ef87d1026e0d345e587e31786011c47988ed11be223441587ef15c6) (ReplayFast.packedGroup 6 0x31ee2218bce98eb3d6c6a384771ea9311e5d28a348f6f5b7429780e305be1eda1bac3750d560a7c6234c738e825232633d5f90d5931060168c4098c3037c066836498bb19cc3574c5981be0b7c1b28c5797c21aba628d4e311c5312e3b387691745311e39c8c3d0d552e7e3b38769173d311666085d71945310e668957b199931062519762987b12643594ac5aa6e171a558c51124a12ab655886c30d821afc5564ab195622b143648c6695631b143638ab0987330bc6674c378d861b1c6664ad1892210ea157cc93055e35bc2e88ca895932b445648047151d2dae5678cd1176a2dac645930319a925be4b78c80986731ec21f8c60905f169c4038429105d30c68bb8c2a985f283c6588bab0b0e2d82616c679057d2f1e5e38b668a7f345c150853e88f33df4638850d19850b1e279852e81df34ac6a38d531a3634d46978d2d01de06fc1634473985a11cc23a84791ea530b67a78d4108ee3d2a615c645185130366c88d1708ea363c0008c0d037e37ca614d4350aa200c2611c47908ee3cca606cdfd08ea37fa601c64529ed2a165428acc97fb312c616851118812f8e36e85f28f6b09143da44739a8611cc6a24be18ce60afa18ac3150f792f26b63867312ed2f1e5d08cd31996284c5d88cb50e82161a3dbc52f09ea1e1406b87b697873df46388c8b2a7a330a14bc297252d2f067e08671244929065208b48977f0cd416f4bbd8d5e1ac404884de80af015c22e4bb7976e0a741508d3e976f34cc1548efe975b2eb41ce83991ccd2eb692e8f029753322421f8c6e96d3145c3088b6911e6328c6448cc12872334a5b4cb6923f52a1655b8a85158d2e4e0718424970f468c7e384d896ab34e42398d3a96a7144c50b4b3d994a32dc2ef8cd482c319b4b98415b82c2056a597c50f0a26315a55acb9305862ad2542c44329524c7253cc2c3156d1406b3685010c25056e64b8cc50bbe056a0b0cc9102c2056a50bd56b0e1127ce27e84711ad218324dbc7410cd525b62219577284925263a188d91156110c32a8729139d03b63af85ab02de03b24a3c70f0d3e4c82318d5b10c6125063d88759041617bc21a85fd09f6129c0f5802d0361082e205820a90af1d6421a44478f6216043d686a7088e03923efc5231cd253223e2c549170e10ac2e546bd86f635a434f45b9a4d616863c7872e84ff083c8fd41e592da2cf44b685b904fe16842d586bd03ca0fac54287c48b731a2c2dc47c5a81e25222d0c6bd0eca25b42d087c5165e47ea3e2c3eb0d7912ee2d684bb0fbd1af67e785b992da2cec13f89410b561f1435e896d0e7e0fb41f2885703ca0fac2dc89470cd614d24a4c0c70225251e53d8b5519b22d4a42bc73f0d721d9446c88ab0d7a25b442b49418f8a2eb43e285a12a0907961f281e48f8b4fec35e946b0e7e1f1242bcb312eb22cca35ec27f12da156c2d68a7913e605442b9843d12820eac4a39767129109fe13f8857136e0fac4b687650e7e29d435e88d9142e203421e863d018e1a2c1f2866714561014592823d068a359213fc27f10ae26dc4b6898f166526de42b896d0eca1cfc5db89b70f2622a45d683e517524c7429a4ba9975225b45994bb787d6215a5d4c85712da1d9439f8a530b421d841f588df136e22e242bcfcf10ad2cbe35e8a7490af215c39f93fb28d61f1633587c490af09fc4b6876514f2088c59a874b23f61adc42b4a79a7f61ae44b68765002e47ec21e874b17362cd213fc27f12da2cc45998a79087e2cba53cc76516622ccc35d8a1684ff25b45d4827f07d629e43b291fb14a616863a580c709cd09fe3b296612d6e1aec39f88d90f32503c3f8868b0ff209fc2d092fc975b031c2444ba992da2eb41f28ba88197032c1ca4ba98eca1cfc5d488d911562cc459d95c90a692eb64b68ba90eca1cfc46c88ab2d6e4fecae487c497531ae435d8b48931f5dec4c7496d976e2eb44b68ba90e9a2a7c1f2895723f61b0c60d86912859263e0a8898e976f2eb44d88bb717510ebe46f88e1114e0eba5dbc74d07ca255c8fd4bafa5da25025d6c3eb175325b4ae04b9b8b5246622dcc5ab245a148c7c494c9043a16e47344b958b562e5241ec5ab107928f61e08a3c883f110420f4b998d021c4a508c63d14212e5610c922c86ab0d543894b8d819203541b24b63aef65d7c42d971e928316b42b98b63018a250226dd5bd09b52e2e2f7932296c716b42b781970326153410a8176968f1d9431b903292db1d344b683c116c61d943b088df07d62d1c8fd869116e92d8e3b283eb16c5263e22786411096263c2b8496d8e9a54eca82868d12d92e1e2a495ad27692e1621e80169707112c79a4b478eca1cfc5a38a1a96ff11343554b7da9be5e241228a6a96eb1af435b8aa096e31aec5ec4b63936247ea5acc137186d29e635e86bb14f12d3633082d3266d2d1e35e88b88c8348bcbbd864126f528ee39d8a3a8f234b943c84b458e8a5da241ec75710790c9604783248ea71d2c3a94b3f8e9e35ca4c5c73513152c6e29184d687c700dc1f145178e7e145a425c54b2b4d1e561a695848e2b1da442543af8e820eba33ac7670ce90dfe1bf8794841f1c541074af98d6e510a36bc7370dad09f63b2827c95bb32bcbd644c18d921302565cbe724b62fd255dc7330269272e3a4874d16da1afc5b148bd8152015ca3e48b18eb61ce44e586aa81c3)))) (q (q (ReplayFast.packedGroup 6 0x5541428f511de200f414a818702fa06247618e631a820afc2588c6124aa3a820aac0b30c8a45dc6158031151e05547c986b30d5e127cb0f867c82ab1a5414a8f010b160b7cb1880cf01fa0afc3db8fc102a9162e37d88db1e3515461f683e5082e0fac3468611025e272c0a680b313ba2ab428b8cd90f26238464284bd290112762208c7a862711044be8443148227dc62a8587189d083e0298125a2ee0eaa085c64501fa4a1c359405387d6014c130812515860f9412982e51766079411e84170c225e9c0858ab5197e23640cf88ab26ce3492085c3eb00a6098409283e504a6042c966825f072608f40328661087a15bc0f297a70c2226240cf8ccd199e32f464e95b30a2626520cfcac317663f120adcbab05862b1a0a3cbb313260dc2092c05302160e3412f826104a60f9420b83eb186219143088ceb09362e9430581250b5e1e1466e8f5f0a0e051c62341258c163f041f282610c224b341c6825f04a60e4c11e841707d60194330843d098e15bc39e8747024a056c15781471929056e15d8476828f0abc0ad87610d7e1b0c46f8313159104962c48aa72d425e9a085c3ed07d6014c130810b0726094c12f838d29860fac1f282e503ca2ab420b83ed0c225e9c4da819f0cc20194254845b2d9e146c24e8551192d042e02983eb04c22ab41c6825f04a60e4c1f2841722ee30c43228611041e191c03296cf0db21acc07e8fd680a7014c0a3839506d604949668a4b07ca2ecc0f283eb0d1a184428b8c6d197e5e9c03cc9491901014e1f683eb024a4b340a3839506ea01e452583e50e6a1cec39c81db093604a45d283770d1a105c308878500a6042a03cc7f3009a01e4aa3405389362e943088785259a105c4cf805317fa065c0c6858b0be61b2c5f0833f0b1a2ea44f4851711722324382894914012ff63e382df1f4e315a5d4c58d0f81267e24d849500b602844cf8c5908e603945b4d63318591e162c48721154e25220a3c12f024a0f9420b83eb07da1a34308814702a216bc28b89cb1a021e140f28c6d197e2da43358c8d19211e1620b868d0c2204bc4e5864502161fcc03e9547053e015a085c5af175253749e6810b021a1e125d4c9bb18c21e166168c74828f0f943468611071e04941f583ed028e1e140f28bb318da32fc4a48bea8f0b1d6c346848d029a30c46ae828516d60afc3f9807d09ae13544dd878496d754241b288bb821e135a0a3c38f1806051a0aac189292504961f2841707d60fb40aa83950e761cd41bc812503ca547c31397a70d1a18444da857125b24c2425497630a36325a254ccc92d7622ec25449b597522daa092c155072a0de41bb87390e6a1cec1f2841707d6076c092868d155a1844107864707ff3f042f986f107fd191e2d789b487ff15c436c804d17c23e9c63081770319083ebd3850707fe2ab42c4876123f60ebc3b4844116e505c603d82be824b0f941f58155072a1ce439a873b03b61204295841707da1a345568611024a4b6422b8517041e0d2c66c8f4f1efa05c450a80bb18e1083e34683e507da0fac2958155072a1cec3088aad024a4b6422b8417041e01ec02d8473016230b2107c51707ca0fac39c87350e76076c0488377082e0fb405986ab13ba2a3c64d8c2e824b184429597a70b124b6422b8721281e326c2218c110ed204946824155841e1a340aa8c3288f311e45fe415587ca0794bd3852b082e0fac3468611028e115c5b58cd91efa3d3a0a3c1e5071e0fac1f294f702aa051c324878f0c8e3f1c06a8554841f083c3468c33825e0f9420b83eb155a18440a885af139626d622b8c3319b23d42107c9b5071e04bc1f2841707d61d6c34686451806184439e854f174a083c65749b5871e04bc1f283ff0d1a300c4e546fb9e363bc41788dc48aab1bec4da44a399a62ee470b8ad2835306a42aa84a30b9526e6ac38cc4936b023c20b89b3126625544dc89b52f4e3c8269cc44314f3322453c8b969a4b110c6444cc18a263302647cc8f19c6333265fcbab199e2d845638cbf1905157646c9227139e22ac2ae4d1f8c960a7e14f8c3c9a373f1460b432f865e0d9268cc2bb08e52ad63a08ab49a2f0aec07a4d0380fa08740ca4cf38ec64372676d36b0ec111de6a48f5708ee3d72646cc8b0d9a323208ccea31d92399c7988bad023130e65d28ccb199a1adc61c4ce38d7e1b146384cdd8b5e182c1578f5e93971624bd387210886159443b88791156239c3b0871d13961952657c4570c2214ac6578cd999b2338c6414caf88f23d3a648cc91191931fe36386c515250dc60f297a706e112f62d584bc985f3064a078c2e972318440f2955919b2005c47a4ab58e8633cc55a8c7e91eb322463788f519450dc65d58b6119960dc46574a8f805a128c25c976293bb1d8c3b48cdd13ba2e4404b8a8e9753115c2958f7d1e9e3c745d48cd919c62ad2619cd010a56115c7a88f5b193625bc2898c3299d71acc5df86ac96db5ab45b692b299c710fc2218c6899b311042218c52997f4c0c6654caf9756385c5634c8199022ada655cf7d17f932860b986d903b532165d2820f8e7e2ab445c88df19361d84a07820f1909326e0988949281e315264bc2af0c16340c7528e191b9207045048a1928fe282a24ec84b18825d8c24e84a8833f5e040cf4c958b52311a648d5b32589323e36086bf18d132066448e17172d) (q (ReplayFast.packedGroup 6 0x1984032877902d244241da841303690ee638e8c7286331f3435740c787ca0c641b983b90eba0a2ca2a8a6f018e565c0eb95fd03f619143e6841b0d12038c2cc43b986320dcc3ac828b018e1bb4acb838f8c8a5d6a18cc3e5063200b41ba81e4871b252430843758eaa1bb432293232ad20dc486f85fb0d1210547e083330b250c661f6831903ca0f9401686ed0c220dd4142873f11da22140f2864523f61c7c3a6838d23a63474240838f12922cea1c7cb4f164e275c0cd85bc871b47ec3a6838d169227645ae82e116a10e368fd874d0e3a1cfc3c988a90262290432a4375805a0794376864507ca0c6439187690e361d8446f88a7067a34745bd8b73083e4e6a1b8cf932e710c660f283e5005a0c6437692f10e22300c9d18a3a86330f9418c8aad14a628d419ec7670ed22de218cc3ed03ca0f940168231058f152462092dd005a1d54322889506ee0de441d97630d3a0ffa162c3190f850ae67e085f2853f1b7c1fb42898bde13a430084ff13a50a1614286c30d8e3052142caa10d7e2a72130c2c103321a0a12fd4f52e5109363b18767197508fe2b6884d220d083e2e786cb04d5067e222945b297905de32489e282cf39c469384751cf1055661b8acf0d7e2b1a0a3cbc319b23d9a093c4a91dd50476126879e805b1a3c0164119821a443203ccfa7057d014e22a8b7e807b05441ca402d87ca00b43468610805b00f40f283eb18da0fb41f28079047a098412f81270a2e014c016843d08ba35a40a38bc6805b0f941f683eb007a01e411e8261024e014c12f802d0025014e28b81e519b2067c1b8402d80f2014c1f2803d03ca5e9c20b8155225601e412983e507d6014c01e811904be0fb411e8261024e120408e84b9082e0794bd3815509de58ac1c68393097a00b46b485250d3a0a2415c8669067a059c353411d8a2e07946368bc71872047469c93f482ab3464a4a8fd31f82135c2f583b90c5d049e1f28053007a0fac08c83aa823b0794bd3819f199633342bf8cce8233079406a80d70aa901e602983e5007a0794bd383eb18da105c1f6868d023a145c03c843d023205541ca873b06f25d8c093415588ae10f428b83eb18da0fb41f280571ad2049e5e380171871046622b851718da54842158b6500ae11741ca801b009a1cec1b5873502aa08549a681191f8205dc0c9862508ee171c59e8bc71872117c25141198b563cfc9eb40798d1a047428b83e5007a0794bd383eb18da0fb403c8119072a1cec1b583792ec6127a08cc0790d1a014c08e83e5007a0794bd383eb082e0fb408c87f3030a135466c8f4d1b8a2f6c2598f4f03120424163862c82331a341f583e507da0e1c14a8119029a004426a8cd91a82371411f87a3104e0f2a08cc12f0d1a133c2398cd9185a5424b1a86fb150901e61f283eb007a0794636868d023a04641ca836b0a2e0794bd38bb300f20dc208cc3eb07da049c0488481023a1a3402983e5007a0794bd38617082e04bc1c7817b0092061414f818909de042431681430a5e4ecc10782c51ad200c414282bd02310a7e0c48632824f02443468053023a145c1f2803d03ca5e9c1f58c6d082e0fb409383950e760dac39a837906ea5d2c02d86ab0862127414f8497093f2f1c61c866b190112762d5945122fe065a1bac4731fa63cfc7e041278122120408e868d07ca00f40f297a7082e0fac1f6812f071e049c2778143029a1e3c107829f058a35a40188285047658d415f42c58a2e31b45d98bc718724fd44798a7910f2538c58f429f8a2e2e441b8420f8eb619eca23412788e65254616950909ad04760298151072a1cec374403d80a60f9420b83eb07da45dc322868d0c22083c01e823d0726094c12f838d021630ac7e0811d005a0a7c24a869d08ba3464292812705130a2401d80e502cf059c4874127807a0aec1f2841700a61a34308820f007a0e34129917704be30ac1f5810b1f820fb411e811d0c8a0e4c016829f08ba3464008869d092a0b143998127026a063448786f10dc50b16085849b174a08f408e8645082e1cf433487470d5e3f5c06f81b5058a0dd48fd8a0f1292280a1bac4170f820b1660686291bf500b6308823d023a3f0420b84571a325b74277852f219604240c68197238605dcb6d8623005a5bf208ec589154e2db4bd3403d8d1a083c1f280530c2219148bb841707d60fb401e83950e761cd41bb837903b604741ba849509362e9403d8785133e183c0aa8215043a1f340728b690be50556b06862e823b0f941f58645007a0e5439d873503b60ddc346820f00a618448bb8695082e0fb414a8aad08ae154418982c51e0204740aa8bbf2eb50b161f283eb0c222ab42a88517058a3362189c645093d0b1622b83e507d6191439d873503b6105c189975b0a0e1b2c24e896f058a233c635431387d62ab41f683e5008a16ac8dc9643174a168c1899485292625bc36592d28aa3162439097a70f0a110c258c71b1211127e7c98c5c823b0de41bb8f01023a007c0aa82df019e038c2978f3f094905567788f1b0b1644dc0588f2e823b3c041bb80b311621aa42c5403d8d1a083c1f280530c2219148bb8617082e0fac1f6812f139600f414f8057028605340188d5d050a2dac15f87f302f606140c49311023a046201ec3ed07ca014c3468611041e04bc4e5838f0c2e105c1f584570286053405985511b8a) (ReplayFast.packedGroup 6 0x8c41b883330c1210521b8c46f0dda4bc432287570f86163ca44878904d2164a15cc6ed2d8e5cea118c46f0dda5aa20e2c2c10902458a093c3eb024d063e25389fd0a8227fa093c1270eaa063c2c5963d0d1607945f581e5182e092c283838c831f049c00281c5031e0ae4610800504622a8c1a284e718da141c1b085af19f223cc928869310f2140c6558beb1fb60a9421e936309ae04bc13487f32996065a0c7c755031e07920e2c0050eaa0dc42a892e50bde071432f841d080e07dca4185c9098e1a4c39b82f30ccd15463aa837109de07941b084a9149a3084261caa3068a27bc5c08c1d0b7a30121b8c755031f191437683710d262f0434441278aa2063c80897730d164c940ff8755000a105407184c30c1a20440a88a81024d130e0c79325202207fc20a80e309861b943aa8151026a1ba20c7c5510eaa00140c78151248a0c7440885a3024d0c7696e863d00a622520c7c18f0aa2165463685e1063a305c61081370a0e2a8c3a088d911560d14122925126ce330218ec98f063917860028a4c831f001434987550b0218f40c793232ad2130c344847102a258fa0c7c75514ee16042a88595000a1be42d6898f02a20a042b988cd031e087428280e48b7b0b0c0cd8e988b2b07942a8c7550572162cb1e42b98dda1d5415c84db800a1a4a15cc2b92449129e29d85391409123659a969716490ffebb0805302e5017602e8a230d9229621e5ca5f137e298452b898d14650e868bf8fe90e250486002812083a744c40e98196858f1b0c3608a9284a750a4253423183ca29320a3d28729620b7a092c7670ed22a2a090d5a52489031e0908ab30d822b3a02ec6c30d822872016d63f11dd00161f2800515060fb4016800504620fac063868f00ba049463681511896136a092c143029a00b400286450dda0dc4978945711621e342c7932280bb031c62583eb0d1a1a3c0aa83cb25b60012008d18f2c8607dc02e400584a61a3c16383ed000a04941d0801107260dcc145868d083e0fac3aa80c707fe051c2468b6a80230a2c3aa88390d1a0044919445f8dda117a1d0c54925ba0e82163c3eb0d1e031c163871118da141c26dc68d0797305c1c68bea858f0fb40928151248a10f406383eb25ba1a341638507024e092c5258395047a346a163c1250d1e0b1a092c12504a700b41b9875d051629bca2a816d03ae106c1d080e3067604d2092c0c7189600143aa812507d60dcc1458a6f07da5154346883907960eac28b824b0d1e094c3c988ed025e21d444286010be616f2129c12524660a2c3aa883907961a340028011818e051c12987f707da0dcc1f587550b5e04dc8b58b87259a345c1d08031002210dc26a43cb824a1fdc1f6837307d60014063815124661a3c12983cb22ee4b342824125800a17b41f680c7000a04943468c4b183a308435b8c170e8223b44428b8113de2fe46078431ad2e3012092c3eb0e21001600283730eba0a2c1d9812507da1fdc41c81fb0862075c12984b90b7107ee9728857088e1bb44a04125800a1d741b9828b076629bc0fd87f71072049421881d708361a743c7833b23461a22092c00505160dcc537875d0766049441c83ab0b02107c3fb83ed0d1a0fac0638aa313de305c4c38b81180a307426d819b0aa216545ed455183f64644353821d0c66178431743ab8c8a1bb41d6945708661562092c7ef000a1a3406383eb189604941d585ad02a2092c3f589ac87af10f4a4e400587da1b8c01683eb018e1a343aa855107ae277c4c581c525ca10d42f78d69000a107420381f72906155c34e839503122f821ebc5170e22141c34781550ed620cc55189ef16822e0460283d718391546063898707550b46376973b068255a416885508dc70fac01683750cbe0fb4371465f8b021d5432f46e3818e00b41ba831c8cbf17bc32f81ea8db3144c33a45e18c4645ac2f089af099d17867df86230bc11aae69e86a998462d5233ec6a709a519ee99f86b9281117ce62885f286ab1b7c958851f06a919ae3ac89608cd31b0c5514647934a0a944d04619893a199a307c443026d1806501925b141117ce63b8c792d2e31f22decb9724b62e722d1c151072a1cec52586e9259916663538e688b271ce435584530ccd162e277861908ad13c666c84f08b13576cb2d87c9083515fe3a0913285c327bc5ed8c0f17d60b845e544a3a44e2faa22bc6df094609ea0adc15b1995049e2a48127248902c602d80b1057d051e22b81370b5e14ac0a345558d661ab437a92868a0b26cc48989551266265c6c589aa8003363c6fa8000863b2a8c4f78b4117b62fe45c08c050a0a30720e8c1d1063a18ca2a8c5fb0829141e3b48765176113fe5668017158d13be3dc82750f0113a60f88782897b0b7c7f280df01c61bd4212878689671abc358864b094912a60da81f703f21e0a090c6c90d8631c2063c3eb018d046e01881210236167a251d17d0efd031e34680c6893f014ca96449da1d64e1a063c68f018d125e00c845c87a34ba429187590dd61ec4bce916b099e03944d7821d2cea12b2192cba11b5a0c944938925125a24bc49083d1125511de1d48194815757f4055443186e60edc85d843088bb00a422e966888e751c4b2d85c688bf2ef404784df100600c2218c373076648cc1f290ad07fd107e3ac841121350ffe52483b687ef36b449143cb8eb2))) (q (ReplayFast.packedGroup 6 0xf40f28173087a347c2c98641005a001408980b3072a1d240978cec80a75d840f2403d807a030c0168053000a122452980b318fe531a061c0c30ec61cfc01e800503ca05cc21e80c70196121c1e08b3114ea025c36480bb0ed612044079163058202e415182f881970794b0788cf11f61b2c2e7897702e652c40a3810d1fb2037c2a79698818f294c01e40c3805a014e0028112807b00f406181d300a6031c01697a70a2e0accad9834b06d61cec002876b210220cc2e784e728fe2e041ea81990b8e3012063c05303a6030c01e83790e7600b4bd382b32b660d2c00284870912139c3a0815121021ba40658c930bae10f4bb18c631582120405d40538186014c016834b007a0de41bb87390e6a1cec00284172f4e139c5f58743018e199c21e9534818f00b41a580052a3e031c3338ca118ce2f2421e804d09020c743cb96312c4d0c764e08a5b01762892029c03d0e72014c33341d3818600b461240c3818600b400281d284633f045f141d38912044c0dacc7f281d030e01e80c3005a00140f28173087a139c08980b3031f508c7ed40c387fe079201ec02d000a0e5401e80c30696063c28b82b30f2621d424484e717d65094308418f805a5e9c20b9721000a1a2c1b0804b1b762f6c24380971545030e01e80c3072904364bb922505be038c8e340c3825e00b400284e702265abc059ca3f07822cca02ccca914122e742968b5680970e44526402d87da0f94008802d00960fac0e7828f06e617c434595bb264a181c0b78a53000a01647ca866d03ea15f4b0b40598dca1a2c00292330442030c22b404b87d600b4372868b00221bac1b9866b0eb2001405988ef00b224740fd8231026e50bc23885af222e09bc00c814d009603940cb810d01e90166002802d264a004437583730cd61d642a8802d264a001434580b311de004437592872c7a3efc1b9866b051a06c411e85cf0dca1d642c081d30ab2178400c814d0096014402c80e5036a2c6c10e8a6f1f9204dc6068159031e282c5018a0f197227ea0c7c18f000a0c720e9c6eb06e619ac0028322816700b4372868b00221d641b98005246608840a88143016624740fd84d9222e2094061c0c92c6e1174b1440b380221d641b9802d000a0e34194868b0cd648cc0a88221264a1bac2a883d10166074c0619637064a14120e9c02d0d1600441b98759000a0e349198151044219ac37593250aa20f446328ba1025e05f41db866d0e7a14dc0e984f10952314400b8c8283a731945d081d2871b19145f1867909990c8e4b381510032166218ec73f05620c7429f83cb143d0c765028a071f3a27e2158c74b10dd00b61f584db00220dcc01681cf1f265ce40b782e114a649a415885370a9e00ec36b8ba123d25e040c6812f11c6258a170d0df0bea16ac2ce42b18c7a073c14783730be2294c3ac92330442115c339866721be4b348cd402d87d6001434980110eb2130c016823103f60dcc002926904b209a429b82f30aae117c2d780c923d2254cbc0807f032e04bc3004231800a0544408831d248900b61f5802c83a7238c2d1402d898600b401d80110ce60e4c0dac75922ca1dfc2008193031a1894191402d805a0e4c261402d898600441b98005005a06d401380190b7e49a49a141b5800a1a4c008837314de1d641d98839005a0eac2618411000a0d8433581b50cde09a42f6847f2346517437b82310b5e074c26a82b1071a0b8461042b18a562abc5d0836123f61d2c2f982b11bf227922f9cbb701ea2942118c77d0d96210431785030d4e2abc5d085f3046230822f9c73f0be500b600284c3005a009c00c9177268618264c78db4805b001400884c3005a1d6449886928c03191c47191fb0e9626622d1c5a323f517ce2f991fa898700441b98221246605440a183eb09b61d64934863d0c32199c261919b03f60ca496688e9142117ce96888488bdb198c24e4599a686009c3ac961d0b5a56941ef81d30b3108c611894408b6716cc39e4367811e022c06480d506cd100e3dc82e304ea100c06f8b928bc300148a445bf804a00a42ac45bd8d4e19f433f8632899b1b9499284cd28ad16ce11d86608b471d2c5ef45958dda25da2c7c6230d4e162e20887828aa313bc306835f01ae1dba277c0cd2a55130e1a085bf0f6500461f28010895323d466544a78dbe1d541c743918722308224fcc6919621214665438d818e296c52e8a6914ca299c1c687430ece4bf222bc143029a00c21c6ca6514c6174453343718b664d9a191c8f71f6d0b6e16d80e485cf5ce4b7387c285c314ac65583911e850ae637a86f301c908c645988b90e861c5c6448a790d4100461f68010824f1d0c9284011824e1d5c00885ff0f06101c0fb9256802300440938231174207943458a53182e18441f58beb04962522118c011024e1d5c22b82e7066658f2008c01106e23082008c0050d260dc409380050462141c5268c1d0d6e00441c68bcb17d61d0c5548c0f0a2649441f5839080230dc41188c1d0d6e141c00882e100220dc44c382310c7a049c24f8323000a293415c8391868a2a8a008c00506e2293411881270eae00441f584a909de0d84261438d8c7a48bc694839129ed0ae600283612ce6141c2958cab19e908c631e81270eae001437682b912ee4894118868886e3049c3ab800503ca191437682b90d121a4c4bb92250463) (q (ReplayFast.packedGroup 6 0x233c10788fa8a5b2bdc56d8aed0a5a2baa16dc49b1fc24c44b34850302061c0c365826b0f761ac430182da891b2cdc24689d48dc72bb45738aeb0dc62722011c02315ed1bde29186dd284e58f21f0c6df0536347439b873107c209ea092c741117237c404e824902490c8624d83208deb270c53f8a7b14fa1b8e97092cb037a492a33ecb0d0d422c0a098c64f0cfa04c400286d7947a2cc2350c443273104c609896b6833b10f49bc4131833a04c233ec6c5007a12d611e96aa8847452cb58419d8ec61b1401e823d08463f1201ec05d007a2f5402e803d033a12d4016827fa81e30620cec4b5033a00f402e867d04fe27a45f98aef18121d2cadf940f0ec21d9c3b487651832237c4738bff16f6304c3ac886510e62284205827b139a0f9c60a8be5153a4f942a4894d09811a7658c8b0b04162b7a33ec27f033a017401e8bf30e9612d4a078c1923f61d9c3b48bff04162dea25ac4b50d9200f402e83eb153912d6360803d00ba30547708aee84ff017401e93fa833b0674002827f007a01743ea8488833b09fc02e803d15de06740f28c132436173c3208c09168a2274a818bc4858b0a0cacb419d80ba00f413f873f27f6356c90d84610b9e19046048bc50a1a540c7ee889f114230644708855058a1d8423d8bff0e36067425a88f284ff017401e867d005a30643b1800517ca122491983eb025e2a74364827e8cfb017401e867d0d3a0f9c54e469d97ca1b242a88bc48cfb017401e8aef13d22f9409c8b7b0ed20f0c523827f0d82198e3478c148c63003c1f841b58dbe437a01ec03d0c620fac01681b517b900f6318803d2c961cfc5728bd10e961d8446f86632d56119412494f916e500f601e86310cfa486c34e85ff0b9e592c39f89e117a61d9c35091fb0e3e1c54b958b728d43003c63f469d8b52256c177964a8cfb18c4b25805d0cfa04dc5e784430cc6032a33ec63113c22f3c5728bbb17ba04e4221936b2629198e35f868f17b1197e5e78bd10c1a2eea329d5bf15d118c6318805d0263194c09881368ca704c45e645578d8a155cb02464b8f621d6415c877f22ca17e44364649888a158a323c1312c9919064178d5a8c631b14a0745c18eb21bb4145838e858b17fc9e182c51805122e3ac809a85af1d643d886df25621bac2e0877e807b122c14a94a507820f944a2803c85a30b5c1684627ac7a5b1c2534011939200444f8448b891652941f2891b007b0fac01e448b800a3914098848b000a39140988ae28c4b2ba41df8b348c471d8c3c941318d8a04c2258c2492d5504c609884410961186622280ca84ef503c13b80cb075e2d643b0871b02611846329877a8c1b110c3cd46058a821c52300c3450f6917ce37690de870b452c1c245f18ec64c3a211c441084514be084852e84ef193c13b417784a205da2f6c5491881078632481e085cb192417245e18aea1d4a2d2c64b18790b2e2a582ca816b13e405a4087810e52ba2c3c7690b0d16763b3955e8afb1d04819455b8e9e22fa22ec5e1228907861c089e2810b078404241158d6e0452062c18501890e463a7899486cf0b0430243318dda55a213bc44508822d6209fd76b135d017602982770c7a1a2c3ae80210d1a199c1b3843d2c9a592c2be859d0ab65054226805d072224a434f872f0ff6117414783310cd62ae429b856714de582456e81590e960ac43b085cf11be0f7c432852b295e14346b885d9098a3ab409f8e268b3b014c010868d0c7a199c21e96050f36003cb04459986f6548c934457d80a61a2c010868d06ce18f4333827728da1d242be805d08ba13622bec02100a61a3431e8667087a003c0c740ff81fe47946a78630877756c49df43918c7a199c226941506ee0e4202ec63d282a11342c881d31251008613b875d0d1618f4029857d0d1a0174261859907761fec3b2859d04ea0b9401085a3ab7e58222cec37b08160fa444a885e8b33014c346868b00ba13321ddd76102e60eec37689291782445a2c9d2dd0a92494c65389288b234b742a4872e8afb1a2c029868d00ba5814b258557ac9a154621f80ca826b0344b3781348a7f104414395e48a2f4b942f786ce8a0b0304ab986cb2d3513668fd940f0eca307a266d40f28d9130e49d83c312350eeebb08173121a0eea254c7a924891296141878a88bf5764579445d88ba2dc460d445d8d821adc5eb40cb8e7e032c46f87610e36552a065c87301951156365945e880347ec3b0876511be2bc443989eb20f22b2a1ffcc0123f50fde0be965e87ab0f0c53543d18f8e01e20c7d6052c12063ca3643cb8ffa26e21ddc455089a251a070d7292492494c21580e0875711342b642d58a920b5444a439185ca24a21c6d5dd07b90de60cb979903190dde1698892864b18bc2be863285cb0df447442e3985200c439d846f0b4909d63ae82751fc60b9417187b90c4e08dc07191170776164409a431d8a8e16a43af816f2ae9017618e83c300b90c8e3b3876916510c7618e8a710d922bfa18ec6c10d8629b216ad78d158909de0298fce83a70b541a491630dde12920b1c1f901c9051e10a821d04ed0416bca8105032104360b1867c819725cc45c40c789021b2c912405387d60fb4016800500a60dcc3ae863d0d160d8491983e50cce49a487580c308ae075c271817d0116023c1fb40c3851e23a453795e302da4842029c3e500a6) (ReplayFast.packedGroup 6 0x17c0738167ac9a582430696048253017c20440e780be155c26187410eba16140ff964d2c1252bca36874b0ec21d8c2eb901711be237447d86cb116621f41f9832711fa167c3fd86372ece47d436a843d0ae215b40a7817d030e06241fb83b507620dac34f82910cf2235421d854309220fbc1bd83970d7a04a430581e302ce080482980e701c9167e32283492746224c3d4827083ff1bac99286e5202207fc28f87130d020c3427c84d28b0b1614b268fa32c1252bca3685d7145916163278137264a3e8ca5785cf1459155e02f84d98c9e1a4a249c831083506863ae8a6f07661a240b681a08813155c7d1405f801e017a0bac28b0ebe16ac0b795e52caa3e342cf81750bea1614177405f87de017a16dc2ff106107c606f816d1af20eda08ad1770f9a0e3a02fc0050c9e017c3ae868f051607c408a8497091a0b6c1ad95c711be21cc3a0840928161362204c6b90ba618721adc38f0de21bbc1ad42dbab8e237c439874101be10240b683b1165611cc14488b90d7e0b6c33e8afa891b0a2c17f85810f5a0d6e35380e50f9602941ad43cb881205b41d895db032907c634783e1259a12340f883e7079507c602f868f000a0f84966848d0b5e0a2c3ae838f0de21bbc249860f057e1f2c204816d03e20ec40af85bc8c1f0a2c3ae8839000a01f403d87cd02ae07c2249c00500be1a3c1f0828b0eba0e3c37786f1259a16bc41c82bb27820f141bc81f10932512433f84d2891b0a2c17f875d10725cac0d8800500be1a3c1f085c1091a183c15f83570f96087c249837902be22f40ab460f80fa01ec3c7883128ae27cc991460382da243a0f8c16d032207c41d845d397ea50945f34115807a08f432f86c52d55017e3ae868f05160f8408a805f0b5a0b2c0f0808f0122034c06a80d707ce45e420d847100161a220f0c5ad05960a2c3ae88390d0a0f1427a85350b7a0dec0f0885b0e7916f620d95db02da14b229ac0e30676507a296c28b14de065403d869e89eb0a2c84c95e306fa245a02fc3e700be0f2e4ab87412b8e13d484f405fa59a1d7441c838f09521b2c14487412b8e237c44388b90d7e017c80b83ca822b0a2c17f85c1022a16b40fd85810f5a0b2c25685bd2cd210f44bd976712d10456b9580050b82255c32792cd022a2c5432944a98a9235a465387a90f9d045627a972b12ae193c09b874111b25aac8fd88ab022a1c742a48d690caa329c21e84a889eb193c35f8f7e822b255c14a88d907fe1e6438f874b17e22fd45fb89e512ca2ddc5f78513288a04540cd871524a2077c10396cb23f9123611e957b2d5a306a1f0c03d05a308f416896aa815302a40a7845100b50c162d2844909320c1426a43238dbe4ad413d877f03fe147a17fc41310f5048e20d8122856f47ecb558389056d0bee20593de85b727b45fb89cd17d10b4635f86c517b10a263b18767180d06a60d48d1e834f1cdc26f81a7246108d624c8030828f038c24a8239092a13d4267413185860bea023c1092011008e9d186af05ba00c2008c28907ce008c089802d028e598411a874d0ec2237c44383bf00220794098863115b6189402396970ff20f84a3442898046044c01681472cc208d43a6876111ce22841df88df051207940988a6b0d8e539c4848767087a51a42a482fe846b04c414480230226051c327823507ce00b4b3081e50c6218943a5876111be221c24685490536488c3fc85350b9e403a11ac023022600b40988a750d8e0b4419187f905120794b55823d049224d411a862515ae56fc3b089090ece239421e82da846b151c2d492db13121d5c426830905ba0e0411a85b2864700b434794a485a3008c089802d14ea1b1c144813103ca14b419191fb2b7e1d1c31291772e72151c95489888513008c089802d28d60a241f385d28513008c089802d05121d343b088df077e51ac3278a6b0d8e4c4c09b42898046044c016946b05a20f9c011828902250b6ea34879905b50b460118113005a51ac16885d38046044c016864f001e14d4306862485a3008c089802d28d60a263278a750d8e183c06541478046044c0168131028e0efc0f2828928d21d34168876707ce00b448f8a6a828f008c089802d0262079414494690ece174c97b85ad0c4a051cadf45d3826207940118113051200b4168946925de20f4312874b07ce174a168c023022600b41f8802302260b440f245d38ece247c53a4113822600143f8458785725d4a296c5e5026100d622180ca804704c43a086030046001424383e50a5a0f044d395ed148625642c3803503da564435f85cf148a139c40984048a5b008c3b1931511be539c1f58a748047180c3b680230ba60efc4e4852d0ec64c5439c88de8ba7193c09886030046598430885d30ec64c5446f83e729ce29d22e9d4690ba607943a4876d0ec64c5480b88fb23f6237c3658aa7110e0d244a2898909191846301802328d64c5437a83e70c21051ea52813103ca1afc36387f914ea148c9748359245a051c38940238c061db43b1931511be20b439883bf00461ce6a7394fa8e63503c09881e50d7e1b1c3fc86f714e91bd647388a111be221c439876329ce1bd2390c19b25951bee1b7824902720e2a301c6030e921d8c37d80052eaa101237dc6030fa21fe2308c7490ec647ec98a88df103621cc56a8b2513aa04e4308968c8c0707947f98130841f))))) (q (q (q (ReplayFast.packedGroup 6 0x147fc80cb0811034e01e814b000a00d492280cb87d210f400b80af1ff21702057c50703e900f601a80af007a2a8a057cff9000a1d04327823d015e0abc1268df118e63f1443f871d0e5210f402f952e815f052c211924480bf1cec7c6909902b20fcc2bd9081195100f601a868f1ff2001401e82af049a539c44e805f16422c449f28b0080bf3fe42ee843d081100f60a59245087a0fa41a585dd15e900d601a8019004e017c32780af04de130c1f687d5007903163b181ec807b125c01e40af806a017c49186c70c9e017c01a8019004e001413980af018a258c32784970c32256a062c08b0b5a248c047806b007a4ba45c68dac815f00d400280c512c6019c4ad80d3015e25c44b1806712b6024404580cb087a134428189690e963f7c15b8401262224f2069c035000a03144b1806712b6193c092823b12d2034c3288951129204da069c0d301aa44bcbbe423b8e961d8446f9247087a59a2092c091011e023488e868312d20fa44ab95be818b00d432780d301924b7411d821f018a214c46f92dd01a61d843a589691736356c2d4831d2d6a10f4230813700da11f2062c05f006a1d0406294e9024908ee7fc89690e964b741f4895123f508c61458a6e83eb177457841ed849202720aec2491f8a567c04e4101892a08e204ec74129990116453865729de4d6a01ac09d006a00b491e81cf066e0f9420d804500be00d404e81cf005a48f419b83e52cb651c492b83f307da04040ae86c7138a2a6c5528a8903da2a620aec02d281e5aac1228aa48203001408086c7143504060e7923d066e00b40b784b507ca48cc110965b02861d7c3c7828f05c500d602f803504ee040405fc3d5143502be02f864f015e14fc09b82310ca20cf40ae8289017e1f4a0aec94903e902be0ae86c7152229ac54a8aa508864c5405788de817f181c05f835484631d7c9e1828b2e5620e417f81b0806b017c01a868f051102be45388730abe15943949358806b0274327805f015e057409b803503eb2b9c2588a9482bb503cb55978b281e2c1c01a8bcc82170df416240af815e26241be828f2b2d02be2a385a91ff205bc3af803d03ea117204ec09d02520fb401680af00be193c085815d0d8e1f4c1428a95152e2a944e28ff307ca14e454c8a890ec2177cac7415d813a042c094815c82cf16e43c780c282bb1d8446f805f02ba059c12296aa82cf2a549898a9082bb00b400291fb281e1da41f28a388217027405783ed00be0f94002864f0faa0a34094802d0eba0b445d291fb0fa60a14118810a813b02740ae816682031b1cb55400b857e040429e91a70015057604e868f00be0a240ae95c7281e0ebc5f684431799057602f82890c9e04dcb95871112ae56fc4a48bde813b017c057809d04da05742d689670a4621ac91694c903e6007401594cb05a21f7cb8d861482bb08eca5796090e961d8446f8887013a017c13680af0e8210ec1ff86b90d8e1fec0ae8a9887ff1d8446f80c504820ffa21dc2d128f60fc211dc68f013b027402f828904ee5aaa09ac5ad10d60a0c1be802b003a0b2c3ae84f50d0a0b44537853502da1a9c09a822b057608ec0cb821d29960c64734862a847716b40bc8632826b329c141837d14de1d7411d812104ea5cac09a91a7057e05fc31942898c9e0a1204ec05f04da02bc327875d051620e41688285051212c404e865285132a5c54c87672b7d0276144972b01390f86145875d109615c42b987371f1a578c0c18535057e0d9408088ba85a3152425482d12932329c3d442d18a9212a4138837b0b7109b602f826d05a258243a582771f221fec3ae83e9066708c4b8342d18d1e09b613684d884ef193c5be426d80be02bc3278033047a0a14b5541d58e761ccc1458f8d213217040dcc16d0a6a44ba019c14b10961d74204828b08a220e4019878f0d3e0b9484c83b702da04841f4827482430b9419984a50b82106a057c0af00be31fc32782770cbd02be02f864f015e16b409080050faa0544ad28572824302bc02f806b07e20dec327803d04da08f463f85ad0eba0a2c537972b036e09e41448fc5087a15cc0bc81b8815f017c32780af005a04a43ea83e502a204845d28c7f23f502be0ea868f015e07563238fa2815f017c1f0814b07d21d74168864f051620e4204914b087601f4057807b0f1e00c43308c871fee1a240c5818303aa0ec40fb833b092510ee02f83e105a2102421e828b0c9e2ab415f833f08761c743a5865517ee22ac45388e51192571c3848b2f026d10ee02f83e105a21024327843d155a2422204c28b0eba052ca9785730e6e1cec2a58f8d2bc6222c0b681830a6a19dc28c82be825300b409443f78eba1a7c1d983b5051e2012100d13122da042426b4105820a064a0ffc30f09ad078e3d887590b1d039e12d80a8818b0a2445c40a980f602a202fc00f07d6039c02f96090e960314b0285572c9a5c443fd82d70dee51b4a538fa2818b017cb04874b0986039c32785ad0d0a1a4c4b3806b07ce571c46e887d03c600f429182cb299248b40f985cf018a06ac05488fd0e5d078e11e8f910ff60c0cb1e40e787d6039a094c74917f5039e02f85570986039c040812903c65934b02946d08861d2498a950111be239c3fd88a710e6221c45086450dba3474a6985650e5219641c483ef0dc5078e05f86eb0c0e1b9428f8b9881cf) (ReplayFast.packedGroup 6 0x1d0412688ed10562364455828b0eba001421e8ab9238e0f9c1b586b306020b0466b82bf0caa05ec38e83b119e60fcc1e98bb880031a3c000405b98b6318c4fd8b8f18be17443024001806a016c01e864f0002212c96d85c10cf60196073869f0eb200143a0828b2e56426441c850707e60f14018878f05ca0b04476882b00ca18dc00b827d246e10f4365848128ae3e84267406595e2455c5d840018152016c01a8ce30016193c09b87590e820a2cb9582ff1072141c0d888d900ca22ac3cc814726f20484220865d047a049403e91c9043e0002054c05b0eb2001414585c10dda474caf2846b243616a405a405b8d1e00f402d884b25b6029e3ae828b10720f141f380a90162168202dc03d006a1d043ae828b014e20e467180cb049a2364455879901a6051c02d810f0ae1016e145825b00f6016c18682be828f00d4671800b0eba0a2c41c803d0c9e10f48a5865d047a049403d91c908b61e3c330949908521a2415e89030621049667182bf067e005c6378c0b03de3342069c0cb006a338c3ae828b014e1d041c786cb01a5043e2a5823b078a2d32069c2af184a33cc3a78bf8819700d4671800b0516029c01e8741248a10f402f955911e6228400b8c6f024a302ca818c4880bf15243ae8645071e0f9c16a86f108e621ea01ec68f00be00f400580350196193c0698145029e04bc0aa8759000a1d04145972b02621e3c3888c4b080623643cc8083021e1cec2d9812d847a55ec04e8af0821f0a2c0a781550eb211742b6817d03120ec415f8411067e54241b2810f09a23f0434486cb0e0a3082041c14f089215a434f808281a7051416840cb806a002c01e805f0196193c06992db1096055409b87590e820a2cb9582751072051c34f878f025a16ca0a3c035001600f402f80cb0c9e034c96d8155026e1d0422883e1025b08f4621957b1816328c36c8cb48197034c96d87590196102c13c878322ca13bc15c40d39096152492282710d7a020e3d0823080bf00f4005803500bd01ce9118d1d00e648c444b81f9063d017e347875d051620e4168800500be04bc3278155049a2a8c0f68af480bf193c0aa875d051620e416880a7055e093400280cb296e4ae4041864f02aa029c02f83e0819700141f8403d801600d401e80d3028a053c3c781310d1e5cac00280cb025904c60858d5b08de1ea2096c64f026e0acc0028741024211042e080af802e193c05784fe8197053c065409b8eb2026c14f40d38d1e0a2cb95875910720bfc0d880650c9e0acc3a080d3025a4de4090412d800a5cac145875910720bfc0d8806518961d0432782b311b222ac09b844115464d6c57a412198b631c46318c5f195619d2069c0052e560a2c3ac883905fe06c40328c4b0e82193c15988d9115610f421186550c6a034c090807b00fa116c214803282430f440cb40d3887a005c2b38aa3015e0ab48a682e680cb11ac92287c503ce459c156403d8d1e002c01a803d028a053c097864f056600143a080a70f1e032c12682af00ca08f4139837d21320fcc639809d0e3a420459140658c9e0014145878f01961d74159806506f652dc1ec85b2819715242c8949907e100f601a864f0566001401e8423248a4de4157805f847a1d04922824d0f2622049bc85710a6e0ee402f40b18a9608ea01ec035001600f2000c001002e284a053c5a905dd01963a0824d11da2214157860b0a562a8c57a82491df232ac50a8cc3194a2ed4b4b8cb6807b4b6c145875d0c9e0acc00283f1296e4ae413c83d907b60b9401e82af049a020c2b98065030602c2041c74111b222ac1f9843d0caa18d438e83ad2102159c591815d15a500f62a48ac480170fbc00540338eb20a2c16d86888017002c32780350d1e0552005c005006a1d04327803d00661d6409b800b1582020c55f81b70195020e7fc8abd0cea144c3478ace80170fa4019864f029600f43ac80350016020c39d841f0cd614dc00281b7047a212c7fc8c4b014e034c2b9826d05062cac44581590cee024c0908c0f2af62bc43a08793292231cc4408ca30e3a17442bd412197462c3c0988cb481a700d43278005036e312c1eb40a7a50e1cdc0a585550d5e125415c8211014619da041c27108b9002e1f480cb0296212c053869f083e19ac3ac8ff9010654bc2b9806505064cdc595888b0806060c33b814706aa002a041c0cb0296212c053869f0cd61d647fc843d01061cdc3308283266e578c09084028107052c42580a70d3e3fe40028ff70e7a18d432a88a5115e2214415880f01a617dc26f82832d12222c0c18083057e024c19f82f905fa092458e40d382d2594c1da819907e6034c09690af16125a545ce412d974e5a5458840d397465a5458740cb8296212c053869f0eb249142a480d30d3100ce1f48035007a032c019812d174a001411e814b10963fe43a0864f055e07540fa826d0506578c595816d0836038c25684cf0a064354abd8c0a84db4fbca3e423b8e761cdc399828b1f1a426429a965c83eb2e941eb41d58e6e052c4258ff903a904b65d2823d02961fa42b840a7829601ec22880a680671a3c01940cb8d1e032a092cc4519a5034e0b4812c8197052c01a803d07d20d2c922843d293a00ce7fc8032807b00d45518035007a034c06580050c9e108c09b952f0e76107c11e957b2e56312c9438fc52e72110463740cb8d1e)) (q (ReplayFast.packedGroup 6 0x381462585dd11e631cc0f6843d111a1ca409785b7031a31e40238c2681a33fe42f140c1800200d452680c1170102be000946d01a21d8c01a8aa3015e1772068c00128da52bc00680351546570c7fc814b2c0e175c3a787630d8e1d046f885dd210221fc21e83f311fa15c2060d735058622941b8882b0d964f748ab400d806a000455195c301ce55ec3fd83f1001a122ca36400da95e1b1c6f888ff2af61fec3a08763018217744798c7301a204bc21e888d0c6a1c7439480ff248a003436586ad0902431c6024115827207b2087c36f100103fe04e8fc5025e067207ec1990831039e32780010d250346bd2809c818b1d74199407b8d8a01ea060c6c7018901ee222807a81631da451840a983365a52041c6bd099501f606884950a3a0ad203cc6cd19e5019636684670ee500563d887ad0d4e160407280a3265100060008035130d000600a972b002a0f9c3478015296e01e40ba8001006a193c0aa8beb01520fcc3a0806500fa110c6268c3b15561d3ca3f9491210230fc62485cf0a1101f63a0807b0ec602c456940658c9e13c43a0807b0e461c940328082802b1a3c145807902ea005400080350e82193c07387b1091a04dc2c087ad09e2338c3e580e500fa0afc11e865d115a229c45488791192030467187410f2650943b48fb48183322c6298837018231e4365885681cf00d45e5803500022fac1a5800501ce036c59040e7806a00045f58443069601ec35f8c20802b1a3c00a40e18a72539200ac64f002a04dc03c803502aa0004002817501c22c145708b0908861da429c94d529a22c042238b0e81c301e40ba864f002a04dc01a815500022fac01a8b810ed2110c01a80e10bba2af2070c443006a14e4a6a94d1180a111c5ed4015800a00d400a8af48153001457a4015806a01e40ba8bf9006a00040548beb0696193c0aa8005052a1d041cb80e7170203f400a822f01c100561b7874f0a72110c2be88f10c7218ec00a89c681fb00d45e5836f006a000403c81750a72039c3a7834b052a1d04327839708862d1c2be94d529a218e431d801515322b34559849b035203f4190823b05561a9a00ac53926b62294456882b10f24fac2b1813b02660f244c0801481cf0d2c06d8c4c81532fac3278155000a1d0405495b50105038657e8b8915561bec4fa40db8d7e2522069c53911e1032e4688702816b1d8cb2840b18492020a03cc68f00f2000401a80afa99e2faa054d5cf1915029e7e087bf09a9020e2ae87230e4a4bd432d407980f2000401a8beb0d7e1d0404188d91156273c39493d881071c8c392834d01b6534a03cc0351986000464580051642193c03c807b02aa19ec007828b0eba32942e0838f1fb63354365826310e101ee3a092270712157203cc7630ed23354b958bb480cb09241c48ab7033e2aca02dc75905f500ce29089110e2500063478000801705b442740018002002c019848d0b5a21ac08581e0806700cc00087590b5a0f7c2fc87b10016193c01e814f00b60a0c14387a90cc203942b68d03085e0e9c55c405f830a14bc319405b8c9e00040058033007a053c01a87590b5a12843d883df0bf21f2c67187ad2e560394625807d057e08f412886610fd215b201ec7b10eb216b41ef85f90f961ba42a6828b00b500ce01a80010016338c2d6864f0eba05d4145868510720fbc019805b029e032c01e834b016215b411f843d01fe1a247e2823d057e0c440bd83350b120ec202dc5ad0dd215cc2a583c502e2116a019c64f0b5a1a1414581750eba338c3a0833f06a20d5c019814f01960d2c05888d90ada08fc4558799087a1a248c286cb26360f2c382811519a100ce0ba86e907ce02c2005c001001601ac2d6886b021604d2005c00100d6002c002972b07e1002e01a80010066053c0a2878f051605d4097806b000a193c0aa85ad007a093402d805f001605ec7c692b90ada10f4057405f8c9e16b40ba828b0066053c0a2878f00d600f402d824d0eba04bc0aa805f07e601940c2817b1f1a4ae4296856d0856076a032c0050e8223b47c3828b0c9e0afc11e8273045631cc04e86871645017e145875d0762578c0bd845d057d016e3ae83bb234e0cbcaf1823f0d1100f62a485912932097a019d2ed00d604d432786e90a961cdc39985ad0ae64bb414584f5000a116c211853500f601e40cb400b8516001409682be80031a3c01a8001028a016c01e814f0f1e04c4145864f00be19ec00580650596062460e8033057e08f4abd403385160bfc1ab87cb08da00ca005c035001600040a2805b05a200f40a7878f0196312c09887410c9e017c33d88ed1f0e0a2c0538c1d059605f405a8c2507621b341f98cc30eea329202fc1310b82020c05384990b4a0c1c26a405b8d1e002c01a803d0002053c0a2878f019604c414587410c9e338c02f850711b222ac3cc80a9026e0bfc069805b0882197411e8125031201f40c2817b006614b41d8846d10d9034e0a282ff03621d742a480e12ec64ed40be8fc107621df434440cb8eba0dec0bb8898815300d467187412ab22364455828b0eba02c40548c1d055e016c31b93190f2a30ea054c0e105aa05f406f84730761017e6718131029e05143c7828b0eba1d041c785c10d961bbc02f82af01520f9c09885c10516017c12688ed1f0e1d741c786cb016215b405ac2af02fa30943bb83b08153) (q (ReplayFast.packedGroup 6 0x52049c00b026204b4058809302422a8c34585ab01da05bc38682191ff23084b5a8c050322504c5f586c3009214ec09781410e1e23cc43c944d0ac5024e0058131025a02c43458aa328da2fe461087630d86024c0358fa328262fac47988792aaa00fa049c12d016204c4005868b027a012c610946d0ec62a8c36180932826140c928413d816204b45fc81310016024c5f5868b0c7a1d74a098aa318421b0ca369411027a30145c1869f0e5e132c1478b2b03720eca09ec5390bbe534490082cc8127052c227961c801702c4005813103f6016e1f8837b0816016c2cc833110b1002e098812d01622a8ca3689ef0ec6002c2d5870d0d1600fc1b0804b184204ac0498fa282571a2c0b7936308a600d4acb828f0cf21512005c1310d1604b4a36876313de2a8c1b0804b1842002c7d1803f0127025c361850f02ba4f2c66d9736801704b4058813115463084361804b06c22fe431e946d0ec600fc09e9363047a4054100819d0a06147429287091192202c8b782fd05ee2fac04982c10b5a164c26a800b0255067642386aa827b10f4227953517d504ae18c84ac817b169c05e40a38432060c1f487590c9618fc68f80a30a4a5044804869f093a1cf4095813c83071d6425081e32ce905c63b3876902e105deac6862c82e32eac1058cb081ff25fc3b940c58ece174447c40b1818a02c401f40c58d1a03fc058c0c5016205c40bb868b08bd05de0b880c50002042a0b8c68d000202c433141618d16042a0a3c49b2ec5042e52383c315dd0316062868b0261034609c92150e41031661080b181620a54a5780c50a2602c439f8295017e1b0c1a28709119623843b0871b2a8903160588295295e031405880d10cd2042c2899413052a1bf41b0804b02ba4944295876519f61fec37085ae821719a42899413052a1bf402593ff28d9034628980c5282602c414a86690dfa012c9288767180903160588295295e02c414a86fd0a2603441b0804b15461b0c3ae815d0a5620fc08585490189042e11186c30e12232440581470215057667b8cf4828f1b0c14a844f107e08f480a880905fa0b04049859528f9042e12682af0c1633f492840d1852a1bf434940b1816252bc05880010d1a3022062d4eb2a2902c6062810b028e582450d86c3281e51b432880b10d861cfc289925101a24b448fd944506860d1c5138919122a173c276871f03be228c90d87e12c0a23c410441478e7e144c3a5900f0ec2173c2eb88df11ca51b43cc8a1b0d86119438184551461042e52680c5825a057408581610dfa0a14062890d028e0b1a0b0c6fd0b820312085c68d02ba1cfc00081610ca214fc0b7810b05be0a2c11895e506d60fccb9c8a9d1826385c5bd416180025cac2e089572b7e2fca0aec6fd02ba1a34142415d80021a3413f41478ca2042c68f803104aa114c0b941338a262fe433a8c048263000460b412d80021a3460b41258e8a2bd2090c34b049a55641bd863f263d04561788f14821f18fc68e40ff80022f12073c6c3257a558a070c6fd050903463618a1721aa0d143a28a26818b2dd454f86c3183503062a4863f112a17b42bb869e806b112c229869e800300d44c38000815f1d7429a400d8a4623bca1784d70402014430181ab07ed000600683eb001a00b4000864f015e23bc060923d039e08a401d845707ca0272060c0af047a0034073957b07ca1d7401a8333183902be00680352466050c01683e50442039c1b98001149a2a8c122957b0eba059c2dc8c1d08ae10cc5f1409d85220ea4b2c400d806a261c006809d000200d405780c1107a2c241f7864f026e28a4539806b0d8e09144b68b04818302bc1f7809d015e003441e80012c0e193c09b80352b862a8c03586c712da2faa057c03515ea193c04e8137001a1ec43ac8001006a27bc05780e712ce5e7416b86eb17d61fec072821d0a525a0c0709606815f00d4000800d013a193c09b95c3154613644b38beb0272110ca56935a813b00d457a809d07de00d4000809d001a01ac5f5946d0ec602bc03d8fa2815f003404e80e7172a0fa401a80011546524406287fa813b027401a800128da1d8c00680e7015e2fac03d8fa301a255ec06040d18ec601ec7d1824714aa26dc060c6f70ff502be04e80e7001a00d400089ef28da1d8c3a0864f0b5a0f9c0578fa30c82097c3629607180a279c5c040af8b5a148c43581f306fa06ac3ae932a813b00d40008aa30d8e27bca368763013a00d40008aa30d8e51b43b1800d0b5a057204ec11517d5011e4838774801b00d457a800d07de0004073800d013a02bc3fd8035008d02be375875904f6104c05786071c0a1a0419185ba815f1d6413d84130dbe0f9c120829b123a1a0495a82c921a2129c05785af08ed02be2a485ed08e20584156409d801a0fbc00683e7000200d404e87fb008f011cabd409d806a00044f7800d008e0274057800f2c0d02be5c0810f17d5027601a800101ce011c4f7946d295e02743628fa30c6200d400089ef0e82581c5c080af1fe63012057c36f0e9e1d8c0cd8541213a5a5c3658889111e230441986352d3d02763b1874111e63f1407f809d111a10f4b03812f248a10c45c04047848e2932006c03515ea00341f480e7015e1bac3ac8001001a00d455186c72b861d0406087fb0dbe09ec3bf82390826173c27c84810422039406885e302de) (ReplayFast.packedGroup 6 0x3e8a018c00b07ce008401f811100ba017c07a853928da1d8c0d78fa3007a000459c863d0016505c0188001003e008459c863d001600fc088805f01ea14e4a368763035e3e8ca0b94130eba02fc9b1830f0402042c18184d70902149401a808301a500d629c8001003e008459c863d0bbe0b3490986b7025e1fec3018318806318f4332844b006a0fdc39795fd018612e47dd807f135200c201ec021003e08740008b390c7a002ca0b807f042a51b401f805d0222017c3ae803d010e0f749a6819300de02fc9b18031061e042c18184210fb6124421b80d30c2a10e42ef804280df18f43ae8665006a059c060403d842a0604314803d24d200d40ff936280bf000400f8021167218f43ae800b0b5a164ca0a8b6301a6028c7d1802f04ae0df405f828f05ca074c2878377076610f40f887fb24221f9406e401f80160fbc056868b003d0176b048bf8803f002c007800b015a007c05f843d06fa095c015801d00421d7414782e5023e0edc1d982d3059e4a4c08887fb02da106c3b286b70fae14dc02e895d00bd017601f94af04ae5d7c295805d0231007e005800f003d01362e788f8803f02b431e875d0042002c05380b1295e00fc03780cb1f4614ac026801f2a7a03d6b028bea803f057c00f852b0eba3e8ca578111007e144c8cd842b020a1ecc7b9816d0ff612141bf80d3a8de3012065c75d0c7a505c06093630eba032c17f883902ae08041bc87c711ee19fca2484d11f8203d2065c75d052219e401d80f5010e055c482811706f10306225803102d25774082406f804200fca57806f1f460444360812128d901be01080ad0162029c037408782d2242a037d46d0ec652bc088803f0a26504c060843d26c601bc0b287fa80df10f45e0806f0c16021c7b78f7708ea44ac6aa40c1a8da063c5fc922117d502c62d780a7815a002c01094af007e044428980a70b262d8c7d1852b0d82343468585a30265029e01080ad001602c4088803f295e18f4a0a875d0196224c9349499014e3e8c29586c101a60bfcbc681190e7e582406295bf28de03044ab411997f204642e785d1276a301208cc1110a262d4c092876919e20a7451b40d3822204b42e781250ed21c6c8078fae814f002c05680b10c7a5054010803f0196224ca4c926902324d8ca5781110a2615c418280d31ad205f43fd8ba10d6e04942e7812d05fe0ec420880e5014a1354053848128ba1b2c968871715f104b63ae867307461e1a092c51321aa048e39f812481970084a5781110a2651b40658fa30d8204860888513281e2fe409280b4823318f42268892819702b400580b1004251b4a57883f089e15c41f381450f5212a418280870ff6186c35b86cd0195045e47b81188223117c610410b861e1352026c0ad071a14ac00580210216099c9b1805d009a11e47138ef71aa60e241538a28821700c422c8169120a4d8a021ce2b1d5e35547b48f2b1e1a010c08b82a1044d034e2368ad0817f190c12b866681631cdca0a8660815b0084000810b0261026e3b195bf2a2e1bfc7ee40218016003c010405faf4a128a01ec0ad02450086347868d0002026c010803d016230640008bf317ca14e45e2805f17aa10fc3cd405f82e231a4647955a807b0004010800b182a51e404d85ad016230643ac87b1097600f41ef83ef029e17e40e8805f0f960a2c3d686852e56170415f80e5173e4e141288d03022219841d685032e464592058c09b000230543b6876328f204c4ae38bd511be1b0445c405b8ece1eba010c00101362f1460a8bf31812008460c972b0b8220549c2805a813702c4000800b01362fcc05f848d18321d8c09080d313d22f94b57940f02722c52069cb17141e320c33d80d2824300040058bf3091a30643a7875d051620e41f3835b071e05b43658f8d0762051c1f9877311fe240443988e10ec22c5c5078c8329c204e42b040bf8016026c24681e081630fbc005409b80022f146048bf3182a008460c972b0b8220544c8805bab7e305a010c74f0bae403c098401592be1cf2005c0010162002c00a85ab0042042c386812b00b9008600a81750161005600a80010016026c0b040158016026c05f845f0d8658243a58001021602c401f876111be23944398799002a592c010850f2aaa1c24b02834500d616b4a6189bd012e33948fd40158016026c000810b0162016c10c806b002a048202dc0010016026c08580b1025a111c02d412d8016026c090c45f017e1b0c266409b8d1e026a051c5ad129e19841d5409b8d1a002c0588001182a2a743618bc50136028c5ea806b0aa22f92051c0b10432002c0008bf30e962a7436180a3030654445ff40a380022a74361827e813700040058c1517e61d2c5e2876111c22a74361873f0162026c5ea855100d22f9413f84bb17fd026e000800b13d22fcc3a58a9d182a1b0c39f80b10ec2237c439809b17ca45bc4e68465281e1d9c34e409b826a02c2049d40f193e47ea005c0b1025a002c04987590f6220f40358bf917d6028c7d181210d9e145c04d803f0b9e30143fd95551fde4b8a090c12d01622a8c0518fa30d92002c049806b17d620f45fc82190096308409088572cea1b2c281803f2aaa1c1c43b4121825a02c460287670016024c0358beb01463e8c55186c9107a2fe47d185392ab600fa051c0b10016024c41e806b043204c400ac1830146)))) (q (q (ReplayFast.packedGroup 6 0x1a3c028405580022d02029c74f0bae14e43b18743292e0a9405a88f319e642040ee80f911061384193979f0af5012600087f88077069c68e40398e821b1c16640378d7e02b41f580e0801b0524029807507ca00ec006803700aa351a01bc053006e01d41f2803b001a3c0c03080491e620c5c07980cf1d9228ac5278919137a2eb41cf815123863a8c96481d900721e743d187a511461f9c40c820d069e176c2859348807301b49d3807707c600e47798f511a9e01c463a40498076014c01b80ef02f20122077c06d00a600dc03a83e50076003478183871d9203bc243819523864b22077c30b2a123bcc174829707c5033e079831702f246bc733911b1d450156029803702f601265d68a2a8077014c01b803b176e01240678179175a0fb40a1814d00a903361f5836080ab25145a081e50022137c244963301263fa2024c03700a600ec06683e500ea05241018bb700aa012469982a71dc60c2c0ca8daf238606fc74b404985320e641508b251a5e4a2469a83cf1a56470c0ca403b80924444029803702f62eb44a18075168624fc1f28b250092061409783871f4a03bc1fd83fd01ea3bfc7858eb51c9a03ec0a88b3301e21374270803b1e0903d64a1893f025e0e1c14e8ebf1cbe3d0c07c8151166603c426e84e11e7a00ee338803a81e3417445196af10460f1a077cf03053a3cc2067ceb5054234b2066cf030542351a029c075082e01461f2808080773c3c14e8f48806f54ec1f5807500765b1ca9d896b07ca003401b901b1e6246740678f1f14360bb46e38051126d00de03a803b2d8e54ec4b583e5001a54fc1f68053090e03bc6a3803721420cac01583eb26fe42d47f480cd259100de01b8f1f044a3cc4b01811d06c503bea9d807500765b1c4b583e5001a03bcb0183eb143503be19581072ef100eeb6380752a7625ac1f2803b20364284195805300560a9c1f5937f216a0d7ca5d8fe9019a041c077403b80ea54ec4b583e501ea042c151803b00a754ec03a8ef3021e5e9c029848880775b1c03a953b12d60f948ce803b067203c46a3410f87da3bcc00897a6821701d4a9d896b07ca34fc798803b2f4e0fb402981058022122207ad6c700ea54ec4b583e505523cc433980f1af4e5cec0f240e981d2084a076c58b080d03a62f7843506761e0a06ec8510c15034e2d884ac819b0fb41f281b08197126c1fc80cb0d9609ac35885cf05822314854970a81670004a3580050165032e3a883f90ee623fc416970b04c2235a061c697063e1092060c75107f21ffa05fc7630e82180205ec001091102c63a28464815f0004a3540ad80024fea055c5d721a6103a053c0010c4a2fe2052c5b10c15027604e80a395c60004255409f9dfa0a8469b409d800200143f18bca812709940294087866e14d2041c00129490206000953a80ef03c403b407f800201d6016953a80df09dcbc48aef04862a7202fc3130559017625e97388087000434783ed294900fe00081e4807b14e40d74035821e2d9a018c249048a2b640028a2e8043033c0668414803f165c116400dac1e293a005c9af293d0006005800d000248f401681d68003002c006802d03ae00044ba898712d20dcc048808d003e138c93481590a6e16fc97d82b0803f0034005800112ea0facbb083ed07ca4b74304400d80160034000868d12e900563a2960a801b130c4c3400b801a002c1b99531247a073c147845707ca00b41ca803b01390036006868b00290036005802d001a04bc0a88030801b00540058001000a0fb4016875d06e60f941ca83eb06662ecc194828d11de00d453783b302da470c0d5841b1f421c2c89580e3015e445c55d878f0ef201442b880210f8e45fc00685e70b8e319400f40358002002c002801507d60dcc1ca88ef051a1d741f28333065200b41f682912fc619b401d86730cf201d4028873d013a138c0b691c30a4e094c01a85590bfa00f41d08196807b470c0c08020806b31945d98811003f024c00f4015801600b40058373007e49a400a863d06e609641f280c2802b002c3ae801506e6115c8758393000a4d8a00ac00b005a002c1b9803f072a09a412c83e50c7a1d7400a8d15170e068200ac75d007e002c1b983950c7a1cf417983e5174a09a412c866107d60fb4000803b013a138c00a866f0d4a2e1c210847f116a010c55794c3007a00141b080350096370469f8f371e8212dc8e580e9108500f600281b307ca2e941b08181006a01740258c0d0d52001401a804b007a049c50a405d87ca2e9401a8bca80870dcc1ca826907ca0fb431e83eb0eba1994189804308fe004a021c373072a1cf4179826907ca0fb41f5866f28fa02ac00a403f89b6002a01ecc35181a280a01ac12923f500c60008c1718322fccb578be4804327a46068bc4803f283c5d58cb1093e056c0cd8e9a8017002c1f7801f006216ac0b780210bea0b84b529596804300040108b390d16008400f80310016000459c80351f4651b401f81110a1e1b0400f802101da034c3b38001167218f4040941301ea23cc96888b9087e21a436688c90a0a1fea01ac16f0b5618f43ae80bd282e04ac12b890502be046c380809f2cb61dc2018c00100422ce43458021003e017401f800b0222017c07a853900621ec43d681fb0b02034c0728767043a00d435380a50c5e134c26b85cf090210f42da4035835e) (q (ReplayFast.packedGroup 6 0x19a43b5411b81b600345d64077852a01da01ac00d01b600d41ce839b1a620aa477e400d81f2046c14a800102fa003208dc29500fe036c1e0800101f20f94bd383ed07d6470c4f7809f02fe1fcc2c6403f852a00040a88baf01b60f0408b8295181e0274349851307d6263c1b08aa3009614ac01f409f852a045c1b0807f01b60f0400097a70096027a08bc68b01b60f0460b80f9052a045c0a8812514a600b406d83c1181e0f945c080012f4e309414a811b0eea23fc1f58845154504960008bae822f1a2c06d83c1182e2f2c07c8beb088600b406d83c1184a1d8c1f588eb15450416016896a81b7036c07cc2950101036e06d8763052a01543a483ed000204143458093023a552453a40db852a0154040802d021d00f63b1803c818f0a54085403b8076455a051c2ed05ea3b9a033c4f302c5014628886c102e610f446180c725a1011e58089d1012e29ca021c9850002010c4a189390782001448c4043930a00041df8942807720cc023400b8c9e002c0168083052a03a4000801101b604dc01d80af1ff2029c02180510091010e0008043002101463a5876111ce22844728799000200440dd86bf201e144c2ec87090e06188418d906101ee45ec40b403b8c9e04dc01680830002079403384430c1a045c05386e102124e6443b88791156239c3b0871d0d1e4f64024400b801600ec05780f90c1a029c000803b01f207940878749001602bc051804901b6019c98a811711be21cc3508109041e003c02897a881f300043d340a38d7e1d84a18809c807700041f680108017000400883ed000200447fc810f03ca1a5407480a70bae545c98a86cb11ce228400580a32a06045c0a980f90212447c01d40f9a62a239c45085d72a06237443e951711f60c9c3a48b3f024a403c231886080174c5447388a111ba21f446f88872a2e175c47d83270e9214dc2a4800b056215e408484eb215e3f7c07c924a81b7000400883ed01b61b1ca07811881b70444016864f00020794008812700921d543768645025217948e9810909021d9c09280a71ff202bc06d813682530004008864f022e019c28880af02963fe40538fdf0212491444a96cf07d20e12093c02d0d1e020a088c02d01d10246047809101aa035cbba40ef8852267205bc0ad02222c5a055c25d0101026e0488234812b56cc2f08ca8804b0094b674089843a1494afb4085800a046a039c5fb09d259ea031c21b01ca1e041968712806b00d414e82a11a4500d669082a91c95006e2eb8763003623e400d84af0d82144403986d30da2185c2ba874f0bae00d437e876d0136182c95185b1012a081c1028063016e184c67f81f903fa0fe4674808519cd018e27c84fd1a12341c0448063084e0c5204ac5750eda185c04d860b0b62006c25786fd25461c64360851100e61b4c368874f0bae00d430f8cef113a227c44d82170fb221944408f8709f213f48f9881d16de342468383fd00c6109c247885d10c6416c3de8095208e15ea04dc01b095e144430b85d70dfa268a039c5d70e9e231a01ac6fd0eda1a543668cf3006a4a8c2808d10806b344c2988d0e8037006c039803501361bf433d812711fe28846658cb50e82041a00dc0730252026c0dd83cd0bae1d3c3b686171ad2447c05587410d7e4204679855b07e61b340778b6705a2006c1fb40ef80e602ac35f87410ab6175c3a78cf30d9a25e40298be6815701cc01a8bc50a2603bc1c883f900022d7a039c129006a1db42ba86170c8a04b424d81cb00e61b2c399873b0a9211a428180aa825b026c2eb8127113a23fc5b7812d0e821afc083900d187d04b60008b60824f026c3b18887024e5a5c65840358252026c2eb812d07f2000404e851301de02ac30d86cb113a221cb4b803516b504b61c8812b8a260272094c09b0dfa185c23c839107f200045a5409b8bae026a012c02b004a21ac88941278e8244e207cc0f90109025604a8207038d04160008104824b1d2ca43412180021b5a08fc0010c490476000840482370004273411980021fc208bc0012d6d044e0009468822300049fe410f8002044a085c0012a7d000e3778002821300042e141078ece279a07dc6bb2af903d63608ab081e3120446140e98002598201fc6c302b9002e158839b11f5001e4ef85ad0bde0d0401f8007005a504c5c586cb0bde0d0420e8581264a4b9400583e70a0e21040fd96750a061fe4a9d868d0cf64b42005c0e917161be42f7841d0b024b9407881ad0d4e002a078c007005a0fc2074c5810bde0d040f5841d0eaa001c4a080f080172104b3a400781ea2e2c37c85ef083a16043aa92e52baa1e4407483e9000e1ceca4182ab034a03941d280fa800f03d43aa92e507d21e444ef85ef020e002c0f184c9000d002e08387910bde0d043aa800a820f1d541f485ef2baa041c2e440f581ea1a3403f40f5800217bc20e875501ea1724078c1f701e103d64ef81872cea16b497285ef068200040168b8b0df21d5499280f50a6e1cec00586a7035a0794283867b025e238c05740f5805a2e2c37c85ef068210744ef875525ca520c0fb84070d4e486407a41078002069207dc109031903d6a4f80f38b5a057a078c3db080d03be36680aa806300c454340e18c6e15fa067c52b19c101de1f6808080eb1a34040407180023912036c69107d60202030c691010100c60188b6080a3) (ReplayFast.packedGroup 6 0x17c408e4037801e00dc52981510b522e6c0128547109a00a495f8047006205445cd843d0106027c0c2816f02a2020c7e2806f8d1e01ba023c03702a2294c5cd843d0106005c0a392bf1312027c2d480250a8e21340148741050a00c40b780490eb64b4495480f880630e0c3f6402b8106005c0a3874102de00ac3b588b91f8a20cc47f8031008e59c408d81310152048204fc151173610f42a380830eae005c0a392bf13124aa4b9c40478062020cbd48249013e0fe4090403797360544041843d006e001400783e50d261d6c00b8147008e2f8a071c151001e05b201bc43d1ff216a40a880830a8e003c00b9309028e1d6c023859b006e038c0be92db29e65c1c0bc8188808f054407792da806f05b404187671f8a1d9c0b680830e82054c01b930d1152011c9ad813682a316a491a815100e906260388049018e06ac2958189261a047404b813683630e1c02441af80a603342af41ad91b20144433823d0982071405c41ab80921b040384117822e01c20d4c0cd29a1069e07485d1014d06960028186834305647c0801e833f14ec025419d826632b40a1419b890a051a0cbc0630105058e346808282bb0b0407c973c80b301640ae412d89e64e4a094c16302521744096402b831e33ac0c980bd00565b4a0cac4812e0d04fe08580bc81b316043d9813f01b1027623d809c8167171c05941938b9602ca0c8c5cd0165063e24d80b281c717ac05940c38a9e02ca046c6c5018500de3a081cc805f038c01b4029805200ba02bc42d00ad019e0468066806b003401a40ed81be03b2011d7710045062e3b4894a83131d140238cde82f705cc21e9226822b16b443540a382f6028c6d982eb1b7d028e0518114822f001408b4187801a043a0c2c6c7026d060e00b814683030524a48813682ff00b40a4412586de0db4092417d8bfe02ca0bdcee71b560bb477641558d1e01fa0a9c153049205520bcc763023105de97180a6805f00bc4c4400b91fe2072003c00b000d00f6005803c80b3002c02c409f8016027a023c00b008d025600580948063002c0184055801601520bac00b08f105c600584f082df002c1a5416d80160aca020c00b008105a600597a682cf002cbd24165801655620b1c00b2a0d0586005898082bf002c4c3415d801632620adc00b170105660058c0e82af002c610415580162aca0a9c00b160105360058bda8297002c506414980162bd20a3c00b1839050e0058b408283002c55b413d80162b0209bc00b154504d60058ad28267002c612413180162ee2096c00b195104a60058cc6824f002c546412580162cb2090c00b1645047e0058a86823b002c4f7411b8016286208bc00b14b5044e0058abc821f002c526410b8a9202ca084c6f72c7a1b74b189096820b1b7429190971fd20c92065c6db0165002e000800a817b17140594065a76a02ca003c3ef04320fa408580070d1e0e1c08c800116821d440418aa30d8e5e9c3a08177070e020c0aa803d0091001e1c3806b015e042c1f48083000e02cc04e8443020a092ca68403d80025e9c1c381190b5a16ac05780a7012a027401e844300e20194a688b4101662e040658c1c816f1d8c166869b19e502b69e180b281274354042c50d0139020e05e8005016d015e2b48056803f02140534011800e02ca005c00b0d1a020c005868b000a0474016800d021e1d243b088e10ec6002c049873f106a286a005c0ad0016004400f9641015a002c00f8007013a00440f280530886003408794a7262a237c453810907d2083cb0780052ba64d6c1f797a8821301c40028120803f027405680b30212007c02986a110f2239c98a810e821302b4005806b002102b60568005017904161ba85f30b810406220809c81f31b2cb9d40c78a1e0272059c0b30211030e222899b0c9102ce002800d14850076326802b003a0d2401183f080e716b4435864d0056007414080890b0e0ae406380e480c7110c04e405d873655c200fc01f001603e201bc6f30201007e08283ef000e00b408981052b72007c03180da803f02cc061876723f600040f28037018601cc00387550ec2237c4399399087a05cc00f805c818700b43a5811e80e70fa40824063820a1d54000979d000e07940da86df04f64ac4031877f096617ec06183e90041018e0da86df0a46425c039806306ba189a082c001002203e601680750159036e0168048819b10fc04e40c785b22ef204fcbab04922b8203bd7df0efd014e0068a3f000a02ba025c02d015d010e0218052807f010c811403580864162006c29500020034b6380f9006a25ac1f2811701b60f041f5803f0e761cd40258cb2807f03e41f5829500020034b63803512d60f9408b80db078200fc149804b86725cec6108c252f4e2e045518f21183900fe07c8001001a00d41f280db078208a41ca97a7001a08a403b80f907d600d4000829512d600fc08b80db0782012c27b407781f20fac1f680350002003414a896b007e5b1c06d83c10fe605ec5518515073636a401f829500020034b638f1105463b9201fc0f9022e0a540664035852a01fa006c00d0002041407c400d81b60f040638af501b600345d6803503160f941f5809e806b045c14a80770102046c01f80cd006900fe06d83c113de0a5403f8081022e308401f8beb0e8630943b18001226206241f297a717023674b6a883307d6))) (q (ReplayFast.packedGroup 6 0x43c02d8745009a056c3b4876b10421dec09780110c7e057c479887911da20ac4428755001205cc21e94d11fb600a400f4009805e155415d8481031e46542e787830efe03b4010919100120632030c3ef026e0034087949102c5010e3a8876911da575c41586cb0d9a010cb85405d831e19148e986b30d960b0407f404382d6051a00ec0430d16020c0d2814900c2056c0aa81330ec6014c02e9413009a22e447688ff105600040b480810286455c3a882c12bae1b2c036857f0d0e0072036c68b010605540998763049204dc1ac909700f60532021c055009a0694a09805302aa04cc030815b02b2010c00f8763117223fc1fc80c103162dbc06181990b9e02ca030c15502661d8c029805d009a0f9c0129535003d01760d2805300c2065a028c00102d1010e2ad8042809f09140aa80bb032a0072026c04d009e0034028815700da020c362811680a3003409b86c9022d013e0488149011a01fc02e83cd00ea00040b48051009e020c35c814701d202bc1f78063023a5a3406893bd10e2050c0538f8725aa032a048c3eb00fd023603a813280a301740288075009e020c363808d028204d404183cd0d72051c36380910eb61a3cb1e81091aba0414b7740918106018c1e681131fb621c441583332c7a1d74160970b023d023602780830d72051c37b805080bb014402780830d72051c02e86f700ff013c0c2808280bb01d402780830d8e01bc0a08135024e04f40318025022614e47ed85d710e200047c3887d023e01743ba4075809a024202dc3ed029101460268156809f01340ab8691030d01363618137009a0fac0a4404d870e1afc03a808280971d143aa801102aa00d40a3895702b600a4419876b0d6e055a014c17d005202b201ac17d019500a607e8782802b146c0c94011805a05240088091011a00a43b4874501ea012c016802900221da4046874511da20ac9f18867002a005c0488001014e031441488f90216173c2ec85d502c2050c05e806509020664907969523fa0bb41fa8034802b00b40a48029005a504c02580110c2e1db4048815502ea00540a38071015e1da4476882b0f2621d446c88670352033441488f9244e5a3446184c51fb6273c0ef80eb0b9e04ec24084830bd214dc44881910f560664b9f8098802b00b4038802d282600440488029079a1da400a863f00a202bc05580cd01e2155200ac011005a00a43b49413012205c412788c2802305540168049002a01340888147009e020c0169479005202340088485005a1da41199331110a1b2c86f93230b9e05da027c02d00e200440168029028e012c04f863d0ed2236405588670cce10f406380fa802b013401680e9026e05fc0a3801100520b0c025802d27c6005445b83f3009e1a8c038404f8d9655a2026c111002200b40008029079a1d5406c4029805a013c00880e9012200a4027801102b6012c016806f07d2027c479887910d21f74046802502aa04dc053811d012e1304240805b021601340e4819280b702bc0b3925a809b23cc450804c809f013c08e83e902b5013e000806f02b60094014804b00fe027c0bf8091015204dc479888d10d2053400f804f00b642bc04181bd03d902a6288814c813f00b4091407f805a052401680e9011a01bc03f815b004a02a42d68281119a340c0af809e815300a43a2804b11e621e40cf81ae813f1d542c0883101ca10343c0404f835a066c260402982b600b40a48767002200b407483e9023a01bc09b806f011a0fa404f8083012e1d9c008872702aa055c01485110216013c067409f811a025c3b3801107d201bc3b2814702aa154c0ab8511019d0136026977e8123055406d404d91e621a4097810b0ae210f40ba930d097e070c240814b009a02f2046c02d00e101be1f3815a8097055401681aa808f1d04aeb871f00c6158a007c00f004b0fa4012402b8e5615fa014c387026e059c0298249088a0e2ca56881f10f20232012c025070e005c0b3802b02aa00941c381190ec604dc040802500560004348808304920614014402b805606c401240378e8a1e4c7f3838b047a05ea015c001026e00ac0128387023200940a180318d861d141c386231fce005c1b683bd02ce00dc087402b828604dc012836d023a005c02586c3005600c43b3819f11e100c61c386c301d2020400b804b02721d14061817d015a02f40cc8481006201c406581470eca1e4c7f38037871609240b14031812e0da4260402b82be20f2014c7450f263f9c1c5836d028500961f28148803b051c0b280e0802f294c0a88083003a011c00b8147001e0a1401292f702f2020c7e28149049204da012c151003a0a142d48ff9006e140c000854702ea2e6c014809f246a05644268025257e0c24018802a808f10f45cd401d8a8e16a490e815514a6003c02381510106007407181791f8900765298ff902a2020c01b8503001e011cabd81471736112495f89830dba0072023c15100dd00de529803702a2020c2a380471ff203bc5cd843d098e005c054814725ee024432289890d661d6c95440ef808e00dc0a88083173610f426380172e0e051a054c00f259a26240ac8b9b087a4b6c0a880830002151c1428017028e0c2435982dd046e54b4015404782a200dc054852b001e05540418ff900e2040402340a9829205440078807087a4bdc0418007008f1d040388119026e) (q (ReplayFast.packedGroup 6 0x534362801102661d8c3a088ed110a002400b801f0e76042ca3f85df005a2c4c6f740038d8a002400b801f0e8200540ac40018006004404187410012005c0078001003e04cc09b86c700550006000801107ce001c0d281490012005c00c800f025202943b3800301061d0404a802f02d2105c09285411eae006c7e097070346051a007c013001e0f94011400f8012004400983e70216006400380171362063c00e8193112e003c03382b48047004408c80830e821d8c45c887f0032052407487630012004c1f3810b0006020c00b8137003e175c955929b1a99004e0128387003200440418009002e000408c815b012a05a4009401b803200441c38009002e010408c80a701d2056c00d81568033001c004801700320f9c0138025004604fc7e0800a8047008c003801907ce020c0d886bf0059009e003801907ce002400b802722b6002e005815a805b004404187410012005c00f811d0266041c0ad402780120b2c42583eb01e5008e00c80090a4616b404495f7299207cc0118523001216b40f9808925d200cc84b86e701c9008e9748353061a043200cc1a50012000c00b85ad059604dc0118027011e006404580c901aa035c974827306ca11c40514023810604dc00485ad0596001c0088017022a000408c80a7012a0524011807d0c9a11c4005815b05ba1acc240818f0a82177c01c402384921d8c36380090e8200a40a38009002e029c2d6810b0bbe01e4024852329920224bef82b4804301ac004400780b60fa4003802307de0e1c0088009002e0004053813701d205a4010402b80d2220459f4023870e008a010c0830d8e1d3c00487410eea1ffc47f810b0089005604280b48007000c02d800900060fa4008800102d2005c04a816f01060e1c09280070232029c0ad80e90eea00ec47f978700e200843a086c705861ffc02e81468007002400881a501061184005815b07ce04dc3638149002a042c12481190ec6005c0538741005203a42eb802b1a9a18dc0a38003012601c2015c0830e8200440d281190ec61184005815b07ce04dc363800102921e4c395872d033900a63a087931fce16b4374856d025e10f4015838a802b002400b8011034a029c08c85df0a821184005815b07ce04dc0008095010604740a1836d04921b1c3b1874111b21e4c01c8cf30b3a02dc469880d1fce120436581470c6a0e2c35a81c106cd002e004801700220694053811900020f340b4800b0b060472005c00100220f3420b81690012005c0d280a70232025404180130b5a002c2e78065238607a2005c009000200440b481a50232005c04a800b0012042c3748145002a00440d281190ec6020c3a088a700525e1403840298012042c2d6856d087a063c98d814680271d8c0048017014e03a43ba88ff105a5e1c0a480712d2a0664009402380220462009c00902161d0403281930b9e063c84086b9028d004601180130012005c0088711006100460aa808300221afc0ab4011810600b4009801102920ba40aa874102c2055c0ad81590ed202c4095800d113a232430d870925a249dc2ec85d501ee00a2008c011001202242d682cb006a051c01b8b852cd100de2c085ad05021d5400b88310d0a03940439568806b45dc039401387ce004a011c02d0012005c05340138eaa05541428083001200d4085854b002616b42b38023006e05540048011007e133c0858155002e26ec096877e807f133c26a81032a35008e39b801102aa008c01f848109aa1ab426780a10de614ca01fc00902161d040168537002e069c1664023802200242a687370dda008a009c009006a042c3b3873702aa0a1400880830e82005c009977100e621ac16e88ed0d66221424081a080270024041814700262e142b94013801200d400883e9029e015c2a5810b002600de06984fb00ed00d60088009010600d42b782cb0ada21340a2843d030645dc1c184e4806b055400883e9001216b401892cd006a212c13883830c8a1cf201ac56b028a053c27280130702026a018c02d010606040a34029863600fa001c003005100be004801700b100a600b810b031e037400ec18f027d003e06f9000801300740ab800100120134007802500a60e1c0b38029005e04cc3b1813702860a94018801e805f04dc3a2800102860db401788351fce0e2c1248037010500be0088767031e1eca014c0290ed201ba014c0250002050c1c380810012059c0298745001e01343b588f3106621e401783e7005100be09983e702b60574b854025834a0522007c025028e00bc016804d0012059c0298035001e007a01ac9db028d00be0169413009a1d9400488f310f2059c0298081005300a42b1868d032d00a6016814900a614e429d804b003d00960a38765001201340298133023a1b34017814900520144004876502ce01341f38025054a007a017c14702661b3402987430eca0134002810f005e0f9c0738136805f1b340ad973d00a900a609c83870e8623cc43c80810d1a011c041400980020fa4026801d00b6056c00481690e8a055c0a180430265002602d801d0fea016c1c380af001200861f781368013013402d815b00c2051c3a287691172214c17480090106001c02f815902561184031809c8013056c02d804d00c2051c3b4874511e621e40088009047a05cc21e94d11fb600d400f400980b601840a382e9001a) (ReplayFast.packedGroup 3 0x20034346810e8003000400880830e82002400b801f02660534362800307ce001c00a8159000a055c01681a50292002c01e810b047d001600180830e82002400b801f002204cc000814d0d8a001c1f3801502b20694040800b0b5a0d6411f80330a9611c2001c0830002053436280110266002400b801f0e82000c1f4815b000a05642ad8054800b0084001c137010600040a686c5002204cc3b18741023a000c002810f017e055c080804e8007020c00881330002053400181370292020c1248009023a00040a686c5002204cc3b1874101720b0401480830002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39061 : (runProg 6 (evenMask 217) (s39061,get4 s39061 0) p39061).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 43] [57] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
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
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h44 h46 h64 h76 h94 h96 h100 h115 h116 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u51 := (R u115 Z2613 115)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s39061 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3519,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z754,Z5018,Z754,Z754⟩,⟨(R Z1575 u32 32),(R (R Z5628 u32 32) u96 96),(R Z1575 u32 32),(R Z1575 u32 32)⟩,⟨Z2440,Z7077,Z2440,Z2440⟩⟩,⟨⟨Z194,Z3719,Z194,Z194⟩,⟨(R Z943 u51 51),Z5216,(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z1871,Z5776,Z1871,Z1871⟩,⟨(R u115 Z2656 115),(R Z7283 u44 44),(R u115 Z2656 115),(R u115 Z2656 115)⟩⟩,⟨⟨(R u71 Z363 71),Z3883,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u94 Z1104 94),(R Z5371 u124 124),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u71 Z2023 71),(R Z6587 u44 44),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2888,Z7597,Z2888,Z2888⟩⟩,⟨⟨(R u76 Z579 76),(R (R (R Z4461 u32 32) u96 96) u124 124),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u121 Z1279 121),(R (R (R Z5519 u32 32) u96 96) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,Z6911,Z2219,Z2219⟩,(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3570,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,Z5069,Z811,Z811⟩,⟨Z1659,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1659,Z1659⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7153,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z286,Z3762,Z286,Z286⟩,⟨(R u28 Z978 28),(R (R Z5244 u32 32) u96 96),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1911,Z5811,Z1911,Z1911⟩,⟨Z2741,Z7362,Z2741,Z2741⟩⟩,⟨⟨(R u65 Z422 65),Z4200,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1145 7),(R Z5415 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2064,Z6751,Z2064,Z2064⟩,⟨(R u57 Z2941 57),Z7659,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z621,(R Z4584 u124 124),Z621,Z621⟩,⟨Z1358,Z5562,Z1358,Z1358⟩,⟨Z2239,Z6939,Z2239,Z2239⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z873,(R (R Z5118 u32 32) u96 96),Z873,Z873⟩,⟨Z1724,(R (R Z5691 u100 100) u124 124),Z1724,Z1724⟩,⟨(R u121 Z2541 121),Z7197,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3823,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1023,(R Z5296 u124 124),Z1023,Z1023⟩,⟨(R Z1948 u46 46),(R Z5848 u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 Z2786 62),Z7443,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4318 u32 32) u96 96),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1183,(R (R (R Z5441 u32 32) u96 96) u124 124),Z1183,Z1183⟩,⟨(R u57 Z2095 57),Z6848,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7719 u44 44),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z657,(R Z4919 u124 124),Z657,Z657⟩,⟨(R u28 Z1403 28),(R (R (R Z5590 u32 32) u96 96) u100 100),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2334,(R Z6988 u44 44),Z2334,Z2334⟩,Z3422⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3668,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z905,Z5161,Z905,Z905⟩,⟨Z1765,Z5732,Z1765,Z1765⟩,⟨(R u116 Z2590 116),Z7247,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u71 Z331 71),Z3860,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1072,(R Z5338 u124 124),Z1072,Z1072⟩,⟨(R u7 Z1987 7),Z6083,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2854,Z7492,Z2854,Z2854⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4431 u32 32) u96 96),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1230 u96 96),(R Z5497 u124 124),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6889,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z7793 u44 44),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4980 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1487,(R (R Z5609 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2414,(R Z7031 u44 44),Z2414,Z2414⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3525,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z779 u12 12) u32 32),(R Z5027 u124 124),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1591,(R (R Z5632 u32 32) u96 96),Z1591,Z1591⟩,⟨Z2446,Z7111,Z2446,Z2446⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3737,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u115 Z950 115),(R (R Z5222 u32 32) u96 96),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨Z1893,(R Z5784 u124 124),Z1893,Z1893⟩,⟨(R u115 Z2665 115),Z7294,(R u115 Z2665 115),(R u115 Z2665 115)⟩⟩,⟨⟨(R u71 Z367 71),(R Z3927 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u94 Z1113 94),(R Z5388 u124 124),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2036,Z6653,Z2036,Z2036⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z7619 u44 44),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4466 u32 32) u96 96),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 Z1302 28),(R (R Z5530 u100 100) u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2223,Z6919,Z2223,Z2223⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3586,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),(R Z5086 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),(R Z5659 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2498,Z7166,Z2498,Z2498⟩⟩,⟨⟨Z292,Z3778,Z292,Z292⟩,⟨(R u28 Z987 28),(R Z5254 u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1921,(R Z5816 u124 124),Z1921,Z1921⟩,⟨Z2761,(R Z7379 u44 44),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z430 65),Z4220,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1158 71),Z5423,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2076,Z6764,Z2076,Z2076⟩,⟨(R u57 Z2945 57),Z7681,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z635,Z4640,Z635,Z635⟩,⟨Z1384,Z5573,Z1384,Z1384⟩,⟨(R u76 Z2272 76),Z6950,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z882,(R (R Z5123 u32 32) u96 96),Z882,Z882⟩,⟨Z1743,(R (R Z5703 u100 100) u124 124),Z1743,Z1743⟩,⟨(R u121 (R u115 Z2548 115) 121),(R Z7211 u44 44),(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3827,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1046,Z5302,Z1046,Z1046⟩,⟨Z1954,Z5857,Z1954,Z1954⟩,⟨(R u62 Z2792 62),(R Z7457 u44 44),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u76 Z478 76),Z4348,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1203 u32 32),Z5458,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2115 121),Z6853,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3019 57),(R Z7729 u44 44),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4939 u32 32) u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R (R Z5595 u32 32) u96 96) u100 100),(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7006,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3428⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3677,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z910,(R Z5190 u124 124),Z910,Z910⟩,⟨(R Z1790 u51 51),(R Z5741 u124 124),(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨(R u116 (R u115 Z2640 115) 116),Z7262,(R u116 (R u115 Z2640 115) 116),(R u116 (R u115 Z2640 115) 116)⟩⟩,⟨⟨(R u7 Z335 7),Z3866,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1076,(R (R Z5343 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z6273,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2859,(R Z7508 u44 44),Z2859,Z2859⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4436 u32 32) u96 96),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1234 u96 96),Z5505,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2171,Z6894,Z2171,Z2171⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7812 u44 44),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4985 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R Z5614 u32 32) u96 96),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2427,Z7046,Z2427,Z2427⟩,Z3473⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3545,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z785 76),Z5051,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1597,(R (R Z5637 u32 32) u96 96),Z1597,Z1597⟩,⟨Z2451,Z7123,Z2451,Z2451⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3752,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u115 Z961 115),(R (R (R Z5235 u32 32) u96 96) u100 100),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨Z1898,Z5793,Z1898,Z1898⟩,⟨(R u116 Z2705 116),Z7302,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨Z386,Z4112,Z386,Z386⟩,⟨(R Z1125 u118 118),(R Z5401 u124 124),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2044,Z6685,Z2044,Z2044⟩,⟨(R u116 Z2923 116),Z7634,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4542,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1322,Z5541,Z1322,Z1322⟩,⟨Z2230,Z6925,Z2230,Z2230⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),(R (R Z5102 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),(R Z5664 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2505 u128 128),Z7179,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z297,Z3801,Z297,Z297⟩,⟨Z1002,Z5265,Z1002,Z1002⟩,⟨Z1925,(R Z5826 u124 124),Z1925,Z1925⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7394 u44 44),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z446,Z4244,Z446,Z446⟩,⟨(R u71 Z1167 71),(R (R Z5432 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2080,Z6809,Z2080,Z2080⟩,⟨(R u121 Z2955 121),(R Z7701 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z646,Z4712,Z646,Z646⟩,⟨(R Z1388 u92 92),(R Z5582 u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2295,Z6971,Z2295,Z2295⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z891,(R Z5129 u100 100),Z891,Z891⟩,⟨Z1756,Z5714,Z1756,Z1756⟩,⟨Z2566,Z7227,Z2566,Z2566⟩⟩,⟨⟨(R u71 Z322 71),Z3831,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1053,Z5311,Z1053,Z1053⟩,⟨(R Z1973 u118 118),(R Z5869 u124 124),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2833,(R Z7470 u44 44),Z2833,Z2833⟩⟩,⟨⟨(R u76 Z482 76),Z4392,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1209,Z5467,Z1209,Z1209⟩,⟨(R u121 Z2123 121),(R Z6870 u44 44),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3031 57),(R Z7772 u44 44),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z689,(R Z4950 u124 124),Z689,Z689⟩,⟨Z1464,(R (R Z5599 u32 32) u96 96),Z1464,Z1464⟩,⟨Z2402,Z7017,Z2402,Z2402⟩,Z3445⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3707,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z914,Z5205,Z914,Z914⟩,⟨(R Z1813 u100 100),(R Z5750 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 (R u115 Z2645 115) 116),Z7269,(R u116 (R u115 Z2645 115) 116),(R u116 (R u115 Z2645 115) 116)⟩⟩,⟨⟨(R u7 Z339 7),Z3875,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1082,(R (R Z5348 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u71 Z2010 71),Z6431,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u115 Z2864 115),Z7531,(R u115 Z2864 115),(R u115 Z2864 115)⟩⟩,⟨⟨Z531,(R (R Z4444 u32 32) u96 96),Z531,Z531⟩,⟨(R u57 Z1248 57),(R (R (R Z5509 u32 32) u96 96) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6898,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R Z3232 u64 64),(R Z7829 u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4990 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R u94 Z1547 94) u96 96),(R (R Z5618 u32 32) u96 96),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2431,Z7059,Z2431,Z2431⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3550,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z797 76),(R Z5056 u124 124),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1602 u96 96),(R (R Z5642 u32 32) u96 96),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2463,Z7142,Z2463,Z2463⟩⟩,⟨⟨Z268,Z3757,Z268,Z268⟩,⟨(R u28 Z972 28),(R (R Z5239 u32 32) u96 96),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1903,(R Z5800 u124 124),Z1903,Z1903⟩,⟨Z2729,Z7332,Z2729,Z2729⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4139 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1137 7),Z5407,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2054,Z6716,Z2054,Z2054⟩,⟨(R u57 Z2936 57),(R Z7639 u44 44),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z599,Z4556,Z599,Z599⟩,⟨(R u28 Z1346 28),Z5553,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2235,Z6933,Z2235,Z2235⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3610,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z856 65),Z5114,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1704 65),(R Z5674 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2515 57),Z7191,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z306 7),Z3818,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u116 Z1009 116),Z5279,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z1934,Z5836,Z1934,Z1934⟩,⟨(R u62 Z2777 62),(R Z7430 u44 44),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z459,(R (R Z4263 u32 32) u96 96),Z459,Z459⟩,⟨(R u71 Z1174 71),(R (R Z5436 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),Z6831,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2962 121),Z7711,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z651,(R Z4732 u124 124),Z651,Z651⟩,⟨(R Z1392 u92 92),(R Z5586 u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2318 u46 46),Z6981,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z899,Z5145,Z899,Z899⟩,⟨(R Z1760 u100 100),Z5722,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2584 u52 52),Z7240,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u71 Z327 71),Z3840,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1062,(R Z5325 u124 124),Z1062,Z1062⟩,⟨Z1977,Z6031,Z1977,Z1977⟩,⟨(R Z2850 u51 51),(R Z7479 u44 44),(R Z2850 u51 51),(R Z2850 u51 51)⟩⟩,⟨⟨Z493,(R (R (R Z4424 u32 32) u96 96) u100 100),Z493,Z493⟩,⟨Z1221,Z5480,Z1221,Z1221⟩,⟨Z2131,Z6885,Z2131,Z2131⟩,⟨(R u121 Z3057 121),(R Z7783 u44 44),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4960,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u94 Z1475 94),(R (R Z5605 u32 32) u96 96),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2408,(R Z7023 u44 44),Z2408,Z2408⟩,Z3452⟩⟩,⟨⟨⟨Z179,Z3713,Z179,Z179⟩,⟨Z938,Z5211,Z938,Z938⟩,⟨Z1831,(R Z5766 u124 124),Z1831,Z1831⟩,⟨(R u116 (R u115 Z2649 115) 116),Z7275,(R u116 (R u115 Z2649 115) 116),(R u116 (R u115 Z2649 115) 116)⟩⟩,⟨⟨(R u7 Z343 7),Z3879,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1100 u30 30),(R Z5354 u100 100),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2018 71),(R Z6517 u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u115 Z2869 115),Z7558,(R u115 Z2869 115),(R u115 Z2869 115)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4455 u32 32) u96 96),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u121 Z1271 121),(R (R Z5513 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2210 u44 44),Z6905,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3254,(R Z7845 u44 44),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z746 71),Z5003,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1566,(R (R (R Z5623 u32 32) u96 96) u124 124),Z1566,Z1566⟩,⟨Z2435,Z7069,Z2435,Z2435⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3521,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z758,(R Z5019 u124 124),Z758,Z758⟩,⟨(R Z1576 u32 32),(R (R Z5629 u32 32) u96 96),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2441,(R Z7078 u44 44),Z2441,Z2441⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3722,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z945,Z5218,Z945,Z945⟩,⟨Z1874,(R Z5777 u124 124),Z1874,Z1874⟩,⟨(R u115 Z2657 115),Z7286,(R u115 Z2657 115),(R u115 Z2657 115)⟩⟩,⟨⟨(R u71 Z364 71),Z3884,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u94 Z1107 94),Z5379,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2030,Z6589,Z2030,Z2030⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z7601 u44 44),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z581 76),(R (R (R Z4462 u32 32) u96 96) u124 124),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u121 Z1280 121),(R (R Z5520 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,Z6912,Z2220,Z2220⟩,(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3581,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),Z5070,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R (R Z5651 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2485,(R Z7154 u44 44),Z2485,Z2485⟩⟩,⟨⟨Z288,Z3763,Z288,Z288⟩,⟨(R u28 Z981 28),(R (R (R Z5245 u32 32) u96 96) u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1914,(R Z5812 u124 124),Z1914,Z1914⟩,⟨Z2743,(R Z7366 u44 44),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4204 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1146 7),(R Z5417 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2070,Z6753,Z2070,Z2070⟩,⟨(R u57 Z2942 57),Z7668,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z625,(R Z4614 u124 124),Z625,Z625⟩,⟨Z1378,(R Z5564 u124 124),Z1378,Z1378⟩,⟨Z2240,Z6941,Z2240,Z2240⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z875,(R (R Z5119 u32 32) u96 96),Z875,Z875⟩,⟨Z1726,(R Z5694 u100 100),Z1726,Z1726⟩,⟨(R u121 Z2542 121),(R Z7198 u44 44),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3824,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1032,Z5299,Z1032,Z1032⟩,⟨(R Z1949 u46 46),(R Z5850 u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 Z2787 62),Z7453,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z4319 u32 32) u96 96),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1186,(R (R Z5442 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u57 Z2099 57),Z6849,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7723 u44 44),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z663,Z4922,Z663,Z663⟩,⟨(R u28 Z1409 28),(R (R (R Z5591 u32 32) u96 96) u100 100),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2336,Z6991,Z2336,Z2336⟩,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3670,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z906,(R Z5163 u124 124),Z906,Z906⟩,⟨Z1767,(R Z5736 u124 124),Z1767,Z1767⟩,⟨Z2596,Z7257,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z332 71),Z3861,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1073,(R (R (R Z5340 u32 32) u96 96) u100 100),Z1073,Z1073⟩,⟨(R u7 Z1990 7),(R Z6085 u44 44),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2855,(R Z7497 u44 44),Z2855,Z2855⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4432 u32 32) u96 96),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1231,Z5498,Z1231,Z1231⟩,⟨(R Z2161 u46 46),Z6890,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7799 u44 44),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4981 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1499 u125 125),(R (R Z5610 u32 32) u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2415,(R Z7033 u44 44),Z2415,Z2415⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3528,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z780 u12 12),(R Z5034 u124 124),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1592,(R (R Z5634 u32 32) u96 96),Z1592,Z1592⟩,⟨Z2448,Z7117,Z2448,Z2448⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3738,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u115 Z952 115),Z5227,(R u115 Z952 115),(R u115 Z952 115)⟩,⟨Z1894,(R Z5786 u124 124),Z1894,Z1894⟩,⟨(R u116 (R u115 Z2693 115) 116),Z7298,(R u116 (R u115 Z2693 115) 116),(R u116 (R u115 Z2693 115) 116)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4070 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1114,Z5391,Z1114,Z1114⟩,⟨Z2038,(R Z6673 u44 44),Z2038,Z2038⟩,⟨(R u116 Z2910 116),(R Z7623 u44 44),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4468 u32 32) u96 96),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1313 u30 30),Z5532,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2224,Z6920,Z2224,Z2224⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R (R Z5089 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R Z5660 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z7167 u44 44),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨Z294,Z3780,Z294,Z294⟩,⟨Z997,(R (R Z5256 u100 100) u124 124),Z997,Z997⟩,⟨Z1922,Z5817,Z1922,Z1922⟩,⟨Z2764,(R Z7384 u44 44),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z431 65),Z4224,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1161 71),Z5427,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2077 u100 100),(R Z6775 u44 44),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z2946 57),(R Z7682 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z638,(R Z4644 u124 124),Z638,Z638⟩,⟨Z1385,(R Z5575 u124 124),Z1385,Z1385⟩,⟨(R u76 Z2275 76),Z6952,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3645,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z884,(R (R Z5124 u32 32) u96 96),Z884,Z884⟩,⟨Z1744,(R (R Z5705 u100 100) u124 124),Z1744,Z1744⟩,⟨(R u121 Z2550 121),Z7216,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3828,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1047,Z5307,Z1047,Z1047⟩,⟨Z1957,(R Z5858 u124 124),Z1957,Z1957⟩,⟨Z2825,(R Z7464 u44 44),Z2825,Z2825⟩⟩,⟨⟨(R u76 Z479 76),(R Z4362 u124 124),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1205,(R Z5462 u124 124),Z1205,Z1205⟩,⟨(R u121 Z2117 121),(R Z6859 u44 44),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3021 57),Z7769,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4940 u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R u28 (R Z1420 u12 12) 28) u32 32),(R (R (R (R Z5596 u32 32) u96 96) u100 100) u124 124),(R (R u28 (R Z1420 u12 12) 28) u32 32),(R (R u28 (R Z1420 u12 12) 28) u32 32)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7011,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3430⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3689,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z911,(R (R Z5195 u32 32) u96 96),Z911,Z911⟩,⟨(R Z1791 u51 51),Z5742,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u116 (R u115 Z2642 115) 116),Z7266,(R u116 (R u115 Z2642 115) 116),(R u116 (R u115 Z2642 115) 116)⟩⟩,⟨⟨(R u7 Z336 7),Z3868,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1077,(R (R Z5344 u32 32) u96 96),Z1077,Z1077⟩,⟨(R u7 Z1996 7),(R Z6277 u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2860,Z7513,Z2860,Z2860⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4438 u32 32) u96 96),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1235,(R Z5506 u124 124),Z1235,Z1235⟩,⟨Z2177,Z6895,Z2177,Z2177⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7814 u44 44),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4987 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R (R (R Z5615 u32 32) u96 96) u124 124),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2428,Z7048,Z2428,Z2428⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3546,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z788,(R Z5052 u124 124),Z788,Z788⟩,⟨Z1598,(R (R Z5639 u32 32) u96 96),Z1598,Z1598⟩,⟨Z2452,(R Z7124 u44 44),Z2452,Z2452⟩⟩,⟨⟨Z247,Z3753,Z247,Z247⟩,⟨Z964,(R (R Z5236 u32 32) u96 96),Z964,Z964⟩,⟨Z1899,(R Z5794 u124 124),Z1899,Z1899⟩,⟨(R (R u116 (R Z2718 u100 100) 116) u124 124),(R Z7303 u44 44),(R (R u116 (R Z2718 u100 100) 116) u124 124),(R (R u116 (R Z2718 u100 100) 116) u124 124)⟩⟩,⟨⟨Z387,(R Z4116 u124 124),Z387,Z387⟩,⟨Z1129,Z5404,Z1129,Z1129⟩,⟨Z2047,Z6705,Z2047,Z2047⟩,⟨(R (R Z2928 u118 118) u128 128),Z7635,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4543,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u94 Z1331 94),Z5545,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2232,Z6926,Z2232,Z2232⟩,Z3325⟩⟩,⟨⟨⟨Z35,Z3596,Z35,Z35⟩,⟨(R u65 Z851 65),Z5106,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),(R Z5666 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7182,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨Z298,Z3803,Z298,Z298⟩,⟨(R u116 Z1003 116),(R Z5266 u124 124),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z1928,Z5832,Z1928,Z1928⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7407 u44 44),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z450,(R Z4248 u124 124),Z450,Z450⟩,⟨(R u71 Z1169 71),(R (R Z5433 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2081 u100 100),(R Z6814 u44 44),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2956 121),Z7705,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z647,(R Z4716 u124 124),Z647,Z647⟩,⟨(R Z1389 u92 92),Z5583,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2306,Z6975,Z2306,Z2306⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3653,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z892,(R Z5134 u100 100),Z892,Z892⟩,⟨Z1757,(R Z5715 u124 124),Z1757,Z1757⟩,⟨Z2579,Z7231,Z2579,Z2579⟩⟩,⟨⟨(R u71 Z324 71),Z3833,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1054,(R Z5312 u124 124),Z1054,Z1054⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5871 u124 124),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2834,Z7471,Z2834,Z2834⟩⟩,⟨⟨Z484,Z4408,Z484,Z484⟩,⟨Z1212,Z5470,Z1212,Z1212⟩,⟨(R u121 Z2125 121),(R Z6874 u44 44),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3034 57),Z7777,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u94 Z692 94),Z4951,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R Z1469 u30 30),(R (R Z5600 u32 32) u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2404,(R Z7018 u44 44),Z2404,Z2404⟩,Z3446⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3708,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z915,(R Z5206 u124 124),Z915,Z915⟩,⟨Z1819,Z5754,Z1819,Z1819⟩,⟨(R u116 (R u115 Z2646 115) 116),Z7271,(R u116 (R u115 Z2646 115) 116),(R u116 (R u115 Z2646 115) 116)⟩⟩,⟨⟨(R u7 Z340 7),Z3876,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1083,(R (R Z5349 u32 32) u96 96),Z1083,Z1083⟩,⟨(R u71 Z2012 71),Z6457,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2865,(R Z7535 u44 44),Z2865,Z2865⟩⟩,⟨⟨Z535,(R (R Z4446 u32 32) u96 96),Z535,Z535⟩,⟨(R u121 Z1265 121),(R (R Z5510 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6900,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R Z3233 u64 64),(R Z7833 u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4996 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1553,(R (R Z5619 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2432,Z7060,Z2432,Z2432⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z799,(R (R Z5060 u32 32) u96 96),Z799,Z799⟩,⟨(R Z1603 u96 96),(R (R Z5647 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7145,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z269,Z3758,Z269,Z269⟩,⟨Z973,(R (R Z5240 u32 32) u96 96),Z973,Z973⟩,⟨Z1905,Z5803,Z1905,Z1905⟩,⟨Z2731,Z7337,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4140 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1139 7),Z5412,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2055,(R Z6727 u44 44),Z2055,Z2055⟩,⟨(R u57 Z2938 57),Z7652,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z609,Z4560,Z609,Z609⟩,⟨(R u28 Z1347 28),Z5556,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2236,Z6935,Z2236,Z2236⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3611,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z859,(R (R (R Z5115 u32 32) u96 96) u100 100),Z859,Z859⟩,⟨Z1706,(R (R Z5678 u100 100) u124 124),Z1706,Z1706⟩,⟨(R u57 Z2516 57),Z7193,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z308 7),Z3820,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u116 Z1012 116),Z5282,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1937,(R Z5837 u124 124),Z1937,Z1937⟩,⟨(R u62 Z2780 62),Z7433,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z460,(R (R Z4264 u32 32) u96 96),Z460,Z460⟩,⟨(R u71 Z1175 71),(R (R Z5437 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),Z6832,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2963 121),Z7713,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z652,Z4907,Z652,Z652⟩,⟨Z1393,(R (R (R Z5587 u32 32) u96 96) u100 100),Z1393,Z1393⟩,⟨(R Z2319 u46 46),Z6983,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3388⟩⟩,⟨⟨⟨Z87,Z3663,Z87,Z87⟩,⟨Z902,(R Z5146 u124 124),Z902,Z902⟩,⟨(R Z1761 u100 100),(R Z5723 u124 124),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2585,Z7241,Z2585,Z2585⟩⟩,⟨⟨(R u71 Z328 71),Z3854,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1064,(R (R Z5327 u32 32) u96 96),Z1064,Z1064⟩,⟨(R u7 Z1981 7),Z6057,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2851 u51 51),Z7480,(R Z2851 u51 51),(R Z2851 u51 51)⟩⟩,⟨⟨Z506,(R (R Z4428 u32 32) u96 96),Z506,Z506⟩,⟨Z1224,(R Z5486 u124 124),Z1224,Z1224⟩,⟨Z2136,Z6886,Z2136,Z2136⟩,⟨(R u121 (R u115 Z3058 115) 121),(R Z7787 u44 44),(R u121 (R u115 Z3058 115) 121),(R u121 (R u115 Z3058 115) 121)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4966 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u94 Z1476 94),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2409,(R Z7027 u44 44),Z2409,Z2409⟩,Z3455⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3715,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z940 u51 51),Z5212,(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5768,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u115 Z2651 115),Z7277,(R u115 Z2651 115),(R u115 Z2651 115)⟩⟩,⟨⟨(R u7 Z344 7),Z3880,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1101 u30 30),(R Z5360 u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2019 71),(R Z6519 u44 44),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2875,(R Z7561 u44 44),Z2875,Z2875⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4456 u32 32) u96 96),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u121 Z1274 121),(R (R Z5515 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2212 u44 44),Z6906,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3256,(R Z7850 u44 44),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z748 71),(R Z5010 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1568,(R (R Z5624 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2437,Z7073,Z2437,Z2437⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3522,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z762,Z5021,Z762,Z762⟩,⟨(R Z1578 u32 32),(R (R (R Z5630 u32 32) u96 96) u124 124),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2443,Z7106,Z2443,Z2443⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3733,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u115 Z947 115),Z5219,(R u115 Z947 115),(R u115 Z947 115)⟩,⟨Z1879,Z5778,Z1879,Z1879⟩,⟨(R u115 Z2658 115),(R Z7287 u44 44),(R u115 Z2658 115),(R u115 Z2658 115)⟩⟩,⟨⟨(R u71 Z365 71),Z3885,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1108,(R Z5380 u124 124),Z1108,Z1108⟩,⟨Z2032,Z6611,Z2032,Z2032⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7614 u44 44),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z583 76),(R (R (R Z4463 u32 32) u96 96) u124 124),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1282,(R Z5521 u100 100),Z1282,Z1282⟩,⟨Z2221,(R Z6913 u44 44),Z2221,Z2221⟩,(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3583,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z817 1),(R Z5071 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),(R (R (R Z5652 u32 32) u96 96) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2487,Z7157,Z2487,Z2487⟩⟩,⟨⟨Z289,Z3775,Z289,Z289⟩,⟨Z982,(R (R Z5246 u32 32) u96 96),Z982,Z982⟩,⟨Z1919,(R Z5814 u124 124),Z1919,Z1919⟩,⟨Z2744,Z7367,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z427 65),Z4212,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1148 7),(R (R Z5418 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,(R Z6760 u44 44),Z2071,Z2071⟩,⟨(R u57 Z2943 57),(R Z7669 u44 44),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z629,(R Z4616 u124 124),Z629,Z629⟩,⟨Z1379,Z5565,Z1379,Z1379⟩,⟨Z2241,(R Z6942 u44 44),Z2241,Z2241⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z877,(R (R Z5120 u32 32) u96 96),Z877,Z877⟩,⟨Z1729,(R (R Z5696 u100 100) u124 124),Z1729,Z1729⟩,⟨(R u121 (R u115 Z2544 115) 121),Z7203,(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3825,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1041,Z5300,Z1041,Z1041⟩,⟨(R Z1950 u46 46),Z5851,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 Z2789 62),Z7454,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4320 u32 32) u96 96),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1195,(R Z5445 u100 100),Z1195,Z1195⟩,⟨(R u57 Z2100 57),Z6851,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7726,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4924 u32 32) u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R (R Z5592 u32 32) u96 96) u100 100),(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7001,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3672,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z908,(R Z5170 u124 124),Z908,Z908⟩,⟨Z1787,Z5739,Z1787,Z1787⟩,⟨(R u116 Z2602 116),Z7260,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z333 71),Z3862,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1074,(R (R Z5341 u32 32) u96 96),Z1074,Z1074⟩,⟨(R u7 Z1992 7),(R Z6087 u44 44),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u115 Z2856 115),Z7503,(R u115 Z2856 115),(R u115 Z2856 115)⟩⟩,⟨⟨Z519,(R (R Z4433 u32 32) u96 96),Z519,Z519⟩,⟨(R Z1232 u96 96),Z5503,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6892,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7802,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4982 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5611 u32 32) u96 96),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2423,Z7042,Z2423,Z2423⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3531,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z783 u12 12) u32 32),(R Z5040 u124 124),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1594,(R (R Z5635 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2449,Z7120,Z2449,Z2449⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3739,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u115 Z956 115),(R Z5233 u124 124),(R u115 Z956 115),(R u115 Z956 115)⟩,⟨Z1895,(R Z5788 u124 124),Z1895,Z1895⟩,⟨(R u116 (R u115 Z2696 115) 116),Z7299,(R u116 (R u115 Z2696 115) 116),(R u116 (R u115 Z2696 115) 116)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4072 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u94 Z1116 94),Z5394,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2041,(R Z6675 u44 44),Z2041,Z2041⟩,⟨(R u116 Z2911 116),(R Z7627 u44 44),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z4500 u100 100),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u94 Z1319 94),Z5539,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2225,Z6923,Z2225,Z2225⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),Z5098,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R (R Z5661 u100 100) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7169 u44 44),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨Z295,Z3782,Z295,Z295⟩,⟨Z999,Z5262,Z999,Z999⟩,⟨Z1923,Z5820,Z1923,Z1923⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7388 u44 44),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z436,Z4232,Z436,Z436⟩,⟨(R u71 Z1163 71),(R Z5429 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2078 u100 100),(R Z6789 u44 44),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2947 57),(R Z7684 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z641,(R Z4688 u124 124),Z641,Z641⟩,⟨Z1386,Z5576,Z1386,Z1386⟩,⟨(R u76 Z2281 76),(R Z6955 u44 44),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3647,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z885,(R (R (R Z5125 u32 32) u96 96) u124 124),Z885,Z885⟩,⟨Z1746,(R (R Z5707 u100 100) u124 124),Z1746,Z1746⟩,⟨(R u121 Z2551 121),(R Z7223 u44 44),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3829,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1049,(R Z5308 u124 124),Z1049,Z1049⟩,⟨Z1963,(R Z5860 u124 124),Z1963,Z1963⟩,⟨Z2827,Z7465,Z2827,Z2827⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z4370 u32 32) u96 96),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1206 u32 32),Z5464,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2119 121),Z6860,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3022 57),Z7770,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z679,Z4946,Z679,Z679⟩,⟨Z1447,(R (R (R Z5597 u32 32) u96 96) u100 100),Z1447,Z1447⟩,⟨(R Z2347 u125 125),(R Z7012 u44 44),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3441⟩⟩,⟨⟨⟨Z141,Z3691,Z141,Z141⟩,⟨Z912,Z5197,Z912,Z912⟩,⟨(R u115 Z1803 115),Z5747,(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨(R u116 (R u115 Z2643 115) 116),Z7267,(R u116 (R u115 Z2643 115) 116),(R u116 (R u115 Z2643 115) 116)⟩⟩,⟨⟨(R u7 Z337 7),Z3873,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1079,(R (R Z5345 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R Z6279 u44 44),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u115 Z2862 115),Z7515,(R u115 Z2862 115),(R u115 Z2862 115)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4440 u32 32) u96 96),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u57 Z1239 57),Z5507,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6896,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3211,(R Z7823 u44 44),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4988 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R (R Z5616 u32 32) u96 96),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2429,(R Z7049 u44 44),Z2429,Z2429⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z791 76),(R Z5054 u124 124),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1600 u96 96),(R (R Z5640 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2453,Z7127,Z2453,Z2453⟩⟩,⟨⟨Z262,Z3754,Z262,Z262⟩,⟨Z970,(R (R Z5237 u32 32) u96 96),Z970,Z970⟩,⟨Z1900,Z5796,Z1900,Z1900⟩,⟨Z2719,(R Z7316 u44 44),Z2719,Z2719⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4137 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1132 7),Z5405,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,Z6713,Z2052,Z2052⟩,⟨(R u57 Z2933 57),Z7636,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4544,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R Z1338 u92 92) u122 122),Z5547,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2233,Z6927,Z2233,Z2233⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3606,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),Z5111,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1701 65),(R (R Z5670 u100 100) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,(R Z7184 u44 44),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z304 7),Z3805,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u116 Z1006 116),Z5271,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1930,(R Z5833 u124 124),Z1930,Z1930⟩,⟨(R Z2771 u125 125),(R Z7419 u44 44),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z457,Z4256,Z457,Z457⟩,⟨(R u71 Z1171 71),(R (R Z5434 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2082 u100 100),(R Z6825 u44 44),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z2957 121),Z7707,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z649,(R Z4724 u124 124),Z649,Z649⟩,⟨(R Z1390 u92 92),(R Z5584 u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2310,Z6976,Z2310,Z2310⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3654,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z894,(R (R Z5136 u100 100) u124 124),Z894,Z894⟩,⟨Z1758,Z5716,Z1758,Z1758⟩,⟨(R Z2581 u52 52),(R Z7234 u44 44),(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u71 Z325 71),Z3835,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1056,(R (R Z5314 u32 32) u96 96),Z1056,Z1056⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5872 u124 124),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2839,Z7473,Z2839,Z2839⟩⟩,⟨⟨Z486,(R Z4416 u124 124),Z486,Z486⟩,⟨Z1215,Z5472,Z1215,Z1215⟩,⟨(R u121 Z2126 121),(R Z6878 u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u115 Z3055 115) 121),(R Z7778 u44 44),(R u121 (R u115 Z3055 115) 121),(R u121 (R u115 Z3055 115) 121)⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4953 u32 32) u96 96),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1470 u30 30),(R (R Z5602 u32 32) u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2406,Z7021,Z2406,Z2406⟩,Z3447⟩⟩,⟨⟨⟨Z164,Z3710,Z164,Z164⟩,⟨Z916,(R (R Z5209 u32 32) u96 96),Z916,Z916⟩,⟨Z1822,Z5757,Z1822,Z1822⟩,⟨(R u116 (R u115 Z2647 115) 116),Z7273,(R u116 (R u115 Z2647 115) 116),(R u116 (R u115 Z2647 115) 116)⟩⟩,⟨⟨(R u7 Z341 7),Z3877,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1088,(R (R (R Z5350 u32 32) u96 96) u124 124),Z1088,Z1088⟩,⟨(R u71 Z2013 71),Z6513,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2866,(R Z7553 u44 44),Z2866,Z2866⟩⟩,⟨⟨Z538,(R (R Z4448 u32 32) u96 96),Z538,Z538⟩,⟨(R u121 Z1268 121),(R (R Z5511 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,Z6901,Z2189,Z2189⟩,⟨(R Z3234 u64 64),(R Z7837 u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5000 u100 100) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1564,(R (R Z5621 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2433,Z7061,Z2433,Z2433⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z802 76),Z5062,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1604 u96 96),(R (R (R Z5648 u32 32) u96 96) u124 124),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7149,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z270,Z3759,Z270,Z270⟩,⟨(R u28 Z975 28),(R (R Z5241 u32 32) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1908,(R Z5805 u124 124),Z1908,Z1908⟩,⟨Z2735,(R Z7339 u44 44),Z2735,Z2735⟩⟩,⟨⟨(R u65 Z418 65),(R Z4144 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1141 7),(R Z5413 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,Z6732,Z2058,Z2058⟩,⟨(R u57 Z2939 57),Z7655,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z615,Z4580,Z615,Z615⟩,⟨(R u28 Z1349 28),(R Z5557 u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2237,Z6937,Z2237,Z2237⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z864,(R (R Z5116 u32 32) u96 96),Z864,Z864⟩,⟨Z1712,(R Z5681 u100 100),Z1712,Z1712⟩,⟨(R u121 (R u115 Z2535 115) 121),Z7194,(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3821,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u116 Z1015 116),(R Z5283 u124 124),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z1940,(R Z5841 u124 124),Z1940,Z1940⟩,⟨(R u62 Z2781 62),Z7436,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z461 u12 12),Z4284,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1177,(R (R Z5439 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u57 Z2091 57),Z6834,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7714 u44 44),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z653,(R (R Z4908 u32 32) u96 96),Z653,Z653⟩,⟨(R u28 Z1396 28),(R (R (R Z5588 u32 32) u96 96) u100 100),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R Z2320 u46 46),Z6984,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3665,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z903,(R Z5155 u124 124),Z903,Z903⟩,⟨(R Z1762 u100 100),Z5729,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2586 u52 52),Z7243,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u71 Z329 71),Z3858,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1067,Z5332,Z1067,Z1067⟩,⟨(R u7 Z1984 7),Z6067,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u115 Z2852 115),Z7482,(R u115 Z2852 115),(R u115 Z2852 115)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4429 u32 32) u96 96),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1227,Z5488,Z1227,Z1227⟩,⟨Z2145,Z6887,Z2145,Z2145⟩,⟨(R u121 (R u115 Z3059 115) 121),Z7788,(R u121 (R u115 Z3059 115) 121),(R u121 (R u115 Z3059 115) 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4978,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1484,(R (R Z5607 u32 32) u96 96),Z1484,Z1484⟩,⟨Z2412,Z7028,Z2412,Z2412⟩,Z3456⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3716,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z941 u51 51),Z5214,(R Z941 u51 51),(R Z941 u51 51)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5772 u124 124),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u115 Z2652 115),Z7278,(R u115 Z2652 115),(R u115 Z2652 115)⟩⟩,⟨⟨(R u71 Z361 71),Z3881,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1102 u30 30),(R (R Z5361 u100 100) u124 124),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2021 71),Z6521,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2878,Z7579,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4458 u32 32) u96 96),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u121 Z1276 121),(R (R Z5517 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2216,Z6909,Z2216,Z2216⟩,Z3257⟩,⟨⟨(R u71 Z749 71),Z5012,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1569,(R (R Z5625 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2438,Z7074,Z2438,Z2438⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3524,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z773,Z5025,Z773,Z773⟩,⟨Z1579,(R (R Z5631 u32 32) u96 96),Z1579,Z1579⟩,⟨Z2444,Z7107,Z2444,Z2444⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3735,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z948,(R Z5220 u124 124),Z948,Z948⟩,⟨Z1885,Z5783,Z1885,Z1885⟩,⟨(R u115 Z2659 115),(R Z7289 u44 44),(R u115 Z2659 115),(R u115 Z2659 115)⟩⟩,⟨⟨(R u71 Z366 71),Z3886,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u94 Z1110 94),Z5381,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2035,Z6633,Z2035,Z2035⟩,⟨(R Z2902 u64 64),Z7615,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u76 Z585 76),(R (R (R Z4464 u32 32) u96 96) u124 124),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1288,(R Z5529 u100 100),Z1288,Z1288⟩,⟨Z2222,Z6916,Z2222,Z2222⟩,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3585,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z823 1),(R (R Z5075 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),(R Z5655 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2489,(R Z7163 u44 44),Z2489,Z2489⟩⟩,⟨⟨Z291,Z3776,Z291,Z291⟩,⟨(R u28 Z984 28),(R Z5252 u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1920,Z5815,Z1920,Z1920⟩,⟨Z2757,(R Z7373 u44 44),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z428 65),Z4216,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1149 7),Z5421,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2072,Z6761,Z2072,Z2072⟩,⟨(R u57 Z2944 57),(R Z7674 u44 44),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z632,Z4638,Z632,Z632⟩,⟨Z1381,(R Z5570 u124 124),Z1381,Z1381⟩,⟨Z2269,Z6945,Z2269,Z2269⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z879,(R (R Z5121 u32 32) u96 96),Z879,Z879⟩,⟨Z1735,(R Z5702 u100 100),Z1735,Z1735⟩,⟨(R u121 (R u115 Z2547 115) 121),Z7204,(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3826,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1044,(R Z5301 u124 124),Z1044,Z1044⟩,⟨Z1951,(R Z5852 u124 124),Z1951,Z1951⟩,⟨(R u62 Z2790 62),Z7456,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z476,Z4336,Z476,Z476⟩,⟨Z1198,Z5454,Z1198,Z1198⟩,⟨(R u121 Z2112 121),(R Z6852 u44 44),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3018,(R Z7727 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4935 u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R (R Z5594 u32 32) u96 96) u100 100),(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R u28 (R Z1417 u12 12) 28) u32 32)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7005 u44 44),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3675,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z909,(R Z5176 u124 124),Z909,Z909⟩,⟨(R Z1788 u51 51),Z5740,(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7261 u44 44),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z334,Z3863,Z334,Z334⟩,⟨Z1075,(R (R Z5342 u32 32) u96 96),Z1075,Z1075⟩,⟨(R u7 Z1993 7),Z6213,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u115 Z2858 115),Z7505,(R u115 Z2858 115),(R u115 Z2858 115)⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4434 u32 32) u96 96),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1233 u96 96),(R Z5504 u124 124),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2164,Z6893,Z2164,Z2164⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7808 u44 44),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4983 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z5613 u32 32) u96 96),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2425,Z7045,Z2425,Z2425⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3534,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z784 u12 12) u32 32),(R Z5045 u124 124),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1595,(R (R (R Z5636 u32 32) u96 96) u124 124),Z1595,Z1595⟩,⟨Z2450,Z7121,Z2450,Z2450⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3741,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u115 Z958 115),Z5234,(R u115 Z958 115),(R u115 Z958 115)⟩,⟨Z1897,Z5790,Z1897,Z1897⟩,⟨(R u116 (R u115 Z2699 115) 116),Z7300,(R u116 (R u115 Z2699 115) 116),(R u116 (R u115 Z2699 115) 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4108,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u94 Z1119 94),(R Z5395 u124 124),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2042,Z6677,Z2042,Z2042⟩,⟨Z2914,(R Z7629 u44 44),Z2914,Z2914⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4506 u100 100) u124 124),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u94 Z1320 94),(R Z5540 u124 124),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2226,Z6924,Z2226,Z2226⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3593,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),(R Z5100 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),(R Z5663 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7173,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨Z296,Z3783,Z296,Z296⟩,⟨(R u116 Z1000 116),Z5264,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1924,(R Z5821 u124 124),Z1924,Z1924⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7392 u44 44),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z440,Z4240,Z440,Z440⟩,⟨(R u71 Z1165 71),(R (R (R Z5431 u32 32) u96 96) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2079 u100 100),(R Z6802 u44 44),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z2948 57),Z7697,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z644,Z4710,Z644,Z644⟩,⟨Z1387,Z5581,Z1387,Z1387⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z6967 u44 44),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z887,(R (R Z5126 u32 32) u96 96),Z887,Z887⟩,⟨Z1755,Z5709,Z1755,Z1755⟩,⟨Z2560,Z7224,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z321 71),Z3830,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1050,(R Z5310 u124 124),Z1050,Z1050⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5862 u124 124),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2828,Z7469,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4372 u32 32) u96 96),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1207 u32 32),Z5465,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2121 121),(R Z6865 u44 44),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3030 57),Z7771,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u94 Z681 94),Z4948,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1461,(R (R Z5598 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2401,Z7015,Z2401,Z2401⟩,Z3443⟩⟩,⟨⟨⟨Z160,Z3696,Z160,Z160⟩,⟨Z913,Z5204,Z913,Z913⟩,⟨(R u115 Z1805 115),(R Z5748 u124 124),(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨(R u116 (R u115 Z2644 115) 116),(R Z7268 u44 44),(R u116 (R u115 Z2644 115) 116),(R u116 (R u115 Z2644 115) 116)⟩⟩,⟨⟨(R u7 Z338 7),Z3874,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1080,(R (R Z5346 u32 32) u96 96),Z1080,Z1080⟩,⟨(R u71 Z2007 71),Z6329,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u115 Z2863 115),(R Z7518 u44 44),(R u115 Z2863 115),(R u115 Z2863 115)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4442 u32 32) u96 96),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u57 Z1242 57),(R Z5508 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6897 u44 44),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3231,(R Z7827 u44 44),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4989 u32 32) u96 96) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R Z5617 u32 32) u96 96),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2430,Z7055,Z2430,Z2430⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3548,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z795 76),Z5055,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1601 u96 96),(R (R (R Z5641 u32 32) u96 96) u124 124),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2454,(R Z7141 u44 44),Z2454,Z2454⟩⟩,⟨⟨Z267,Z3756,Z267,Z267⟩,⟨Z971,(R (R Z5238 u32 32) u96 96),Z971,Z971⟩,⟨Z1902,Z5799,Z1902,Z1902⟩,⟨Z2723,(R Z7328 u44 44),Z2723,Z2723⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4138 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1135 7),(R Z5406 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2053,Z6715,Z2053,Z2053⟩,⟨(R u57 Z2935 57),Z7638,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z4548 u124 124),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1341,(R Z5549 u124 124),Z1341,Z1341⟩,⟨Z2234,(R Z6928 u44 44),Z2234,Z2234⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3609,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z854 65),(R Z5113 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),(R Z5671 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2512 57),Z7185,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z305 7),Z3806,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1008,(R Z5275 u124 124),Z1008,Z1008⟩,⟨Z1931,(R Z5835 u124 124),Z1931,Z1931⟩,⟨(R u62 Z2774 62),Z7423,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z458,(R (R Z4262 u32 32) u96 96),Z458,Z458⟩,⟨(R u71 Z1172 71),(R (R Z5435 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,Z6830,Z2083,Z2083⟩,⟨(R u121 Z2961 121),(R Z7708 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z650,(R Z4730 u124 124),Z650,Z650⟩,⟨(R Z1391 u92 92),Z5585,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2316 u46 46),(R Z6978 u44 44),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z897,Z5139,Z897,Z897⟩,⟨(R Z1759 u100 100),Z5718,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2582 u52 52),Z7237,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u71 Z326 71),Z3837,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1058,Z5318,Z1058,Z1058⟩,⟨(R (R Z1976 u110 110) u118 118),Z6029,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R Z2848 u51 51),(R Z7475 u44 44),(R Z2848 u51 51),(R Z2848 u51 51)⟩⟩,⟨⟨Z491,(R (R (R Z4422 u32 32) u96 96) u100 100),Z491,Z491⟩,⟨Z1220,(R Z5479 u124 124),Z1220,Z1220⟩,⟨(R u121 Z2128 121),Z6884,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3056 121),Z7779,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z705,Z4956,Z705,Z705⟩,⟨(R Z1472 u30 30),(R (R Z5604 u32 32) u96 96),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2407,Z7022,Z2407,Z2407⟩,Z3451⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3712,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z917,(R Z5210 u100 100),Z917,Z917⟩,⟨Z1825,(R Z5759 u124 124),Z1825,Z1825⟩,⟨(R u116 (R u115 Z2648 115) 116),(R Z7274 u44 44),(R u116 (R u115 Z2648 115) 116),(R u116 (R u115 Z2648 115) 116)⟩⟩,⟨⟨(R u7 Z342 7),Z3878,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1098 u30 30),(R (R Z5351 u32 32) u96 96),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2016 71),Z6515,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u115 Z2868 115),(R Z7557 u44 44),(R u115 Z2868 115),(R u115 Z2868 115)⟩⟩,⟨⟨Z545,(R (R Z4454 u32 32) u96 96),Z545,Z545⟩,⟨(R u121 Z1270 121),(R (R Z5512 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,Z6903,Z2207,Z2207⟩,⟨(R Z3235 u64 64),(R Z7843 u44 44),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z745 71),Z5002,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1565,(R (R Z5622 u32 32) u96 96),Z1565,Z1565⟩,⟨Z2434,(R Z7064 u44 44),Z2434,Z2434⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z808 u96 96),Z5064,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1605,(R (R Z5649 u32 32) u96 96),Z1605,Z1605⟩,⟨(R (R Z2478 u46 46) u64 64),Z7151,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z271,Z3760,Z271,Z271⟩,⟨Z976,(R (R Z5243 u32 32) u96 96),Z976,Z976⟩,⟨Z1909,Z5806,Z1909,Z1909⟩,⟨Z2740,(R Z7349 u44 44),Z2740,Z2740⟩⟩,⟨⟨(R u65 Z421 65),Z4176,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1143 7),Z5414,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2059,Z6733,Z2059,Z2059⟩,⟨(R u57 Z2940 57),(R Z7656 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z620,(R Z4582 u124 124),Z620,Z620⟩,⟨(R u28 Z1350 28),Z5560,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2238,Z6938,Z2238,Z2238⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z866,(R (R Z5117 u32 32) u96 96),Z866,Z866⟩,⟨Z1723,(R (R Z5685 u100 100) u124 124),Z1723,Z1723⟩,⟨(R u121 Z2538 121),Z7195,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z312 7),Z3822,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1017 u92 92),(R Z5290 u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z1945 u46 46),Z5842,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 Z2783 62),(R Z7440 u44 44),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4317 u32 32) u96 96),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1182,(R (R Z5440 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u57 Z2093 57),(R Z6835 u44 44),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7715,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z654,Z4912,Z654,Z654⟩,⟨(R u28 Z1398 28),(R (R (R Z5589 u32 32) u96 96) u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2332,Z6985,Z2332,Z2332⟩,Z3415⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3666,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z904,Z5157,Z904,Z904⟩,⟨(R Z1764 u100 100),(R Z5730 u124 124),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2589 116),(R Z7244 u44 44),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 Z330 71),Z3859,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1070,Z5334,Z1070,Z1070⟩,⟨(R u7 Z1986 7),Z6081,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2853,(R Z7485 u44 44),Z2853,Z2853⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4430 u32 32) u96 96),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1229 u96 96),Z5495,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6888,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u121 Z3060 121),(R Z7791 u44 44),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4979 u32 32) u96 96) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1485,(R (R Z5608 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2413,Z7030,Z2413,Z2413⟩,Z3458⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3718,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z942 u51 51),Z5215,(R Z942 u51 51),(R Z942 u51 51)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5775,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u115 Z2655 115),(R Z7279 u44 44),(R u115 Z2655 115),(R u115 Z2655 115)⟩⟩,⟨⟨(R u71 Z362 71),Z3882,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1103,Z5370,Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z6581,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2881,(R Z7584 u44 44),Z2881,Z2881⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4459 u32 32) u96 96),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z1277 121),(R (R Z5518 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2217,Z6910,Z2217,Z2217⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 Z751 71),Z5013,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1574 u32 32),(R (R Z5626 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2439,Z7075,Z2439,Z2439⟩,Z3517⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39061 ok39061)
