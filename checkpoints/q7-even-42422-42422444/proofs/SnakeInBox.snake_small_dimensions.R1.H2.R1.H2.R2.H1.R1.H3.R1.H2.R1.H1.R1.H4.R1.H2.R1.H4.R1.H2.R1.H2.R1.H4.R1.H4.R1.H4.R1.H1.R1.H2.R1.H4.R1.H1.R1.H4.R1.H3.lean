import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s29825 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260675) (lf 155653) (lf 155653)) (node (lf 1318945) (lf 136355146424426) (lf 1318945) (lf 1318945)) (node (lf 13893165251) (lf 1117019166055645274) (lf 13893165251) (lf 13893165251)) (node (lf 122610245099727) (lf 8560036935707285307424) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1663115) (lf 3195211) (lf 1663115) (lf 1663115)) (node (lf 3288653833) (lf 1080983767537811546) (lf 3288653833) (lf 3288653833)) (node (lf 130305886871693) (lf 7453160220494521352200) (lf 130305886871693) (lf 130305886871693)) (node (lf 61029942616135) (lf 8560262118987189125158) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (node (lf 3154468903) (lf 8855355984270085161004) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 7453160222693544607756) (lf 14295916691) (lf 14295916691)) (lf 7315693613)) (node (node (lf 50029725442067) (lf 128654941184106) (lf 50029725442067) (lf 50029725442067)) (node (lf 104466155389082) (lf 8412724206189379584058) (lf 104466155389082) (lf 104466155389082)) (node (lf 16711950553) (lf 7231862349700968775702) (lf 16711950553) (lf 16711950553)) (lf 1007699))) (node (node (node (lf 1335435) (lf 3490067) (lf 1335435) (lf 1335435)) (node (lf 123705863938193) (lf 963864888458526764) (lf 123705863938193) (lf 123705863938193)) (node (lf 14564335813) (lf 1103492968507588616) (lf 14564335813) (lf 14564335813)) (node (lf 12986944727638820388896) (lf 7674593222366639472676) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 7527046286980976582794) (lf 3490135) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 58827831877675) (lf 7822194192156302082076) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 8560009900915381501960) (lf 7449747535) (lf 7449747535)) (node (lf 9076843046387410583718) (lf 7453340386469849055280) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 99516071190675) (lf 12080840839) (lf 99516071190675) (lf 99516071190675)) (node (lf 7583703087) (lf 1117015864433705004) (lf 7583703087) (lf 7583703087)) (node (lf 119311307415701) (lf 6125057699778824273932) (lf 119311307415701) (lf 119311307415701)) (lf 62129856897071)) (node (node (lf 8043618172539944263818) (lf 1080966174479351866) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12752126112) (lf 8265105227498765598796) (lf 12752126112) (lf 12752126112)) (node (lf 122610379350171) (lf 7453277321781414592534) (lf 122610379350171) (lf 122610379350171)) (lf 2007157))) (node (node (node (lf 9463472261) (lf 3522845) (lf 9463472261) (lf 9463472261)) (node (lf 12013887651) (lf 918836588766134330) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 1044926380867649574) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7181475939) (lf 8781559996377811468324) (lf 7181475939) (lf 7181475939))) (node (node (lf 1433735) (lf 3375461) (lf 1433735) (lf 1433735)) (node (lf 8633913991695816810634) (lf 8043735265026314502172) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 53331750412365) (lf 7969741112153366380552) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712016101) (lf 8560262136579375169606) (lf 16712016101) (lf 16712016101))) (node (node (lf 7822122132367603810436) (lf 125354527219812) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12148170915) (lf 981901279079645268) (lf 12148170915) (lf 12148170915)) (node (lf 122610110882003) (lf 7453376395475658784780) (lf 122610110882003) (lf 122610110882003)) (lf 8855513644349823500462)) (node (node (lf 88521223397525) (lf 136353670062164) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161633475) (lf 1117019165116121164) (lf 14161633475) (lf 14161633475)) (node (lf 6241869853) (lf 7305631313796454940698) (lf 6241869853) (lf 6241869853)) (lf 16577781975))) (node (node (node (lf 1237127) (lf 3359035) (lf 1237127) (lf 1237127)) (node (lf 1026919682161262724) (lf 963886878691082324) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8634058124478159274122) (lf 6493884492663606050824) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 107598678076773038304280644) (lf 8191210143922015158310) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 9731940489) (lf 3506539) (lf 9731940489) (lf 9731940489)) (node (lf 90673421238059478307602444) (lf 1117015863359963164) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 132505178579089) (lf 8191264170624869285896) (lf 132505178579089) (lf 132505178579089)) (lf 131407411962027)) (node (node (lf 84122774184073) (lf 136349911965724) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228177943) (lf 136355146793066) (lf 4228177943) (lf 4228177943)) (node (lf 1777753) (lf 7453205263087864905748) (lf 1777753) (lf 1777753)) (lf 132507057856689)) (node (node (lf 2080595991) (lf 1053965467436007520) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311491) (lf 1117018066141347924) (lf 125907840311491) (lf 125907840311491)) (node (lf 14832738461) (lf 7305703371390492999706) (lf 14832738461) (lf 14832738461)) (lf 2007277)))) (node (node (node (node (lf 548883) (lf 3211529) (lf 548883) (lf 548883)) (node (lf 10625756950164884652048) (lf 774704908015599644) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15503843527) (lf 1117019166458298464) (lf 15503843527) (lf 15503843527)) (node (lf 14967070879) (lf 7453367399271520305184) (lf 14967070879) (lf 14967070879))) (node (node (lf 81000833945388945089052676) (lf 3490125) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7046750217) (lf 1053965468308422752) (lf 7046750217) (lf 7046750217)) (node (lf 121509793800333) (lf 8559964864919107715080) (lf 121509793800333) (lf 121509793800333)) (node (lf 61029808136231) (lf 7453277332776530870314) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10403111059) (lf 3416479) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 8412670155297269645356) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 6125012663782550487052) (lf 14698569923) (lf 14698569923)) (lf 15906726093)) (node (node (lf 85232590831888008332066826) (lf 16644472843) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094009373) (lf 1117015865373229114) (lf 4094009373) (lf 4094009373)) (node (lf 9150593986187843240088) (lf 6494001593950499291158) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 111830139851395718072385586))) (node (node (node (lf 1597603) (lf 3277077) (lf 1597603) (lf 1597603)) (node (lf 15100813465) (lf 136350985814060) (lf 15100813465) (lf 15100813465)) (node (lf 15638143185) (lf 747682208390889498) (lf 15638143185) (lf 15638143185)) (node (lf 123710025179345) (lf 7305676355290286866468) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 647185) (lf 3473755) (lf 647185) (lf 647185)) (node (lf 90068884532266470469812234) (lf 954862087518715932) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7449731143) (lf 7231862342004387381256) (lf 7449731143) (lf 7449731143)) (node (lf 62129454243941) (lf 7969903263730184568880) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 117110136283283) (lf 102264782405643) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030849709) (lf 1117019162968637484) (lf 132503030849709) (lf 132503030849709)) (node (lf 9002984002601856041108) (lf 6272640659568023879692) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16175194347)) (node (node (lf 18143888236565) (lf 981896878281670732) (lf 18143888236565) (lf 18143888236565)) (node (lf 1441952) (lf 8855419052257054507084) (lf 1441952) (lf 1441952)) (node (lf 122610245066907) (lf 8191210135125922136086) (lf 122610245066907) (lf 122610245066907)) (lf 2007269))) (node (node (node (lf 10000375941) (lf 3277089) (lf 10000375941) (lf 10000375941)) (node (lf 6778363941) (lf 1008908581313708090) (lf 6778363941) (lf 6778363941)) (node (lf 129206509478091) (lf 909820591069544490) (lf 129206509478091) (lf 129206509478091)) (node (lf 15504023779) (lf 7453250308979743342630) (lf 15504023779) (lf 15504023779))) (node (node (lf 1695919) (lf 3506533) (lf 1695919) (lf 1695919)) (node (lf 26941055131685) (lf 8634031075386093895708) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502292496) (lf 6494019600652427411464) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 59930565173291) (lf 8191327257303536304202) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 7822230220957885309060) (lf 126454038577163) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 837768498751226002) (lf 1080980470881976404) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804250415255) (lf 8560262104693537964044) (lf 135804250415255) (lf 135804250415255)) (lf 62129722499121)) (node (node (lf 121506840682645) (lf 1035945568885194763) (lf 121506840682645) (lf 121506840682645)) (node (lf 46734412128323) (lf 1117010369559838804) (lf 46734412128323) (lf 46734412128323)) (node (lf 6241820749) (lf 6125057707475405668378) (lf 6241820749) (lf 6241820749)) (lf 1121531563521933528))) (node (node (node (lf 1188959098322862084) (lf 3506491) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 843815) (lf 1035944472729141332) (lf 843815) (lf 843815)) (node (lf 42336231399437) (lf 5903624711100845686792) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108474425509) (lf 7453376409769309945894) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 10805715081) (lf 3441009) (lf 10805715081) (lf 10805715081)) (node (lf 95119232770189) (lf 1117024659453116444) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353681) (lf 8560226073697495678984) (lf 132506252353681) (lf 132506252353681)) (lf 1071986469458493610)) (node (node (lf 119307280507017) (lf 981879286095626284) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638576050203) (lf 1117004870256787514) (lf 34638576050203) (lf 34638576050203)) (node (lf 136903762043093) (lf 8560036929110215540756) (lf 136903762043093) (lf 136903762043093)) (lf 1085498367919587504)) (node (node (lf 6375596055) (lf 1053967666459263076) (lf 6375596055) (lf 6375596055)) (node (lf 13758931077) (lf 1117024663211212884) (lf 13758931077) (lf 13758931077)) (node (lf 53332690034767) (lf 7453340374375221149722) (lf 53332690034767) (lf 53332690034767)) (lf 16577847519)))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 1204357) (lf 1204357)) (node (lf 10805829789) (lf 963856092365504540) (lf 10805829789) (lf 10805829789)) (node (lf 14564253893) (lf 8855491123045232099428) (lf 14564253893) (lf 14564253893)) (node (lf 1843297) (lf 8191264183819008819232) (lf 1843297) (lf 1843297))) (node (node (lf 112710479126669) (lf 3375445) (lf 112710479126669) (lf 112710479126669)) (node (lf 303113) (lf 1080989265095950436) (lf 303113) (lf 303113)) (node (lf 8707800064226900869260) (lf 6493947543058389352456) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 108203214782563297027211302) (lf 7453376411968333201450) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 14161240211) (lf 3539325) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 1117009267363840044) (lf 16040468655) (lf 16040468655)) (node (lf 48933972369477) (lf 7453178237092054122508) (lf 48933972369477) (lf 48933972369477)) (lf 16175177901)) (node (node (lf 120407194837147) (lf 963872584167505978) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325103) (lf 1117024661466382394) (lf 12819325103) (lf 12819325103)) (node (lf 52232909840411) (lf 7453232285785140805654) (lf 52232909840411) (lf 52232909840411)) (lf 2007219))) (node (node (node (lf 1409359877) (lf 3277079) (lf 1409359877) (lf 1409359877)) (node (lf 2886000675) (lf 117659825012822) (lf 2886000675) (lf 2886000675)) (node (lf 1044953874766020804) (lf 909811795379175450) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 123709890961569) (lf 8560081973902582349860) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1187975) (lf 3342687) (lf 1187975) (lf 1187975)) (node (lf 102815948431523) (lf 1080962877085319196) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040730831) (lf 8191093033839028895752) (lf 16040730831) (lf 16040730831)) (node (lf 132506789404901) (lf 7453367415764194721854) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 99516071190661) (lf 116558434197588) (lf 99516071190661) (lf 99516071190661)) (node (lf 132503030833297) (lf 954865387664212026) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775721031) (lf 8560036924712169029644) (lf 52232775721031) (lf 52232775721031)) (lf 132507192058063)) (node (node (lf 33537051025429) (lf 1080976070084001868) (lf 33537051025429) (lf 33537051025429)) (node (lf 5033746499) (lf 8634085144969901506636) (lf 5033746499) (lf 5033746499)) (node (lf 999920078253867162) (lf 7453376400973216923670) (lf 999920078253867162) (lf 999920078253867162)) (lf 7986798679))) (node (node (node (lf 13221666949) (lf 3260715) (lf 13221666949) (lf 13221666949)) (node (lf 125906229436579) (lf 1080966175351767098) (lf 125906229436579) (lf 125906229436579)) (node (lf 120410416439491) (lf 1103503968053215306) (lf 120410416439491) (lf 120410416439491)) (node (lf 15772475619) (lf 7453277330577507614758) (lf 15772475619) (lf 15772475619))) (node (node (lf 2214731789) (lf 3424615) (lf 2214731789) (lf 2214731789)) (node (lf 24741897609229) (lf 8265123215508996046876) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178595533) (lf 7969786148149640167432) (lf 132505178595533) (lf 132505178595533)) (node (lf 109412288176133265261609034) (lf 8560289168072744091736) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 10256777031044682629126) (lf 131951597019248) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1098977826827436180) (lf 1053962171652587610) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122609976533143) (lf 7010456383720266088468) (lf 122609976533143) (lf 122609976533143)) (lf 13577312605488242360368)) (node (node (lf 990879889489084564) (lf 136353804279894) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 46734412128261) (lf 8855419056655101018196) (lf 46734412128261) (lf 46734412128261)) (node (lf 14832853205) (lf 7010510430214329516058) (lf 14832853205) (lf 14832853205)) (lf 1007675))) (node (node (node (lf 1138699) (lf 3547567) (lf 1138699) (lf 1138699)) (node (lf 126455045701766) (lf 981902376712224854) (lf 126455045701766) (lf 126455045701766)) (node (lf 100344827939107644646129676) (lf 5682272789415183171592) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307497435301) (lf 7969903258232626429990) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14027071633) (lf 3359091) (lf 14027071633) (lf 14027071633)) (node (lf 130303739076749) (lf 136351522848812) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107603027) (lf 8781695088973470040072) (lf 6107603027) (lf 6107603027)) (lf 7584194667)) (node (node (lf 119307817394313) (lf 1080958477897957420) (lf 119307817394313) (lf 119307817394313)) (node (lf 94905178124558541550600218) (lf 8486457139288823463994) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709622509721) (lf 6125012669280108625942) (lf 123709622509721) (lf 123709622509721)) (lf 974965)) (node (node (lf 14966595743) (lf 136354743484427) (lf 14966595743) (lf 14966595743)) (node (lf 117111747289221) (lf 1117019165787209814) (lf 117111747289221) (lf 117111747289221)) (node (lf 105784551419033653416149022) (lf 7969903251635556663322) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 16510730462)))) (node (node (node (node (lf 1204359) (lf 3162383) (lf 1204359) (lf 1204359)) (node (lf 15100813471) (lf 136349912072220) (lf 15100813471) (lf 15100813471)) (node (lf 15638077639) (lf 1117024664419172454) (lf 15638077639) (lf 15638077639)) (node (lf 53332287299617) (lf 6494001601647080685604) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 112711552966797) (lf 3490133) (lf 112711552966797) (lf 112711552966797)) (node (lf 860209) (lf 136354878128230) (lf 860209) (lf 860209)) (node (lf 1695823) (lf 6051252706886319079432) (lf 1695823) (lf 1695823)) (node (lf 135805189808295) (lf 8560199070791429079082) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1243008891726479364) (lf 16644136967) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12819226791) (lf 8412724198492798189612) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400632852) (lf 6125039685380314759180) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8855504637150434525356)) (node (node (lf 120409073901723) (lf 1035930175722176523) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564831) (lf 8486457149184428113996) (lf 1564831) (lf 1564831)) (node (lf 104576584816600607743361050) (lf 8560036930209727168534) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1859795))) (node (node (node (lf 4630618117) (lf 3244315) (lf 4630618117) (lf 4630618117)) (node (lf 15235063971) (lf 126455918035046) (lf 15235063971) (lf 15235063971)) (node (lf 1044953874766020744) (lf 882796794684669990) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1013431976446263456) (lf 8560181053094384680996) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1302667) (lf 3473761) (lf 1302667) (lf 1302667)) (node (lf 129205167055019) (lf 8265060165114212745244) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966972615) (lf 6494001586253917896712) (lf 14966972615) (lf 14966972615)) (node (lf 16175145191) (lf 8191264203610218119236) (lf 16175145191) (lf 16175145191))) (node (node (lf 117108525670533) (lf 119856969080922) (lf 117108525670533) (lf 117108525670533)) (node (lf 483379) (lf 1008918478797406284) (lf 483379) (lf 483379)) (node (lf 47834326425623) (lf 7453277316283856453644) (lf 47834326425623) (lf 47834326425623)) (lf 16040943823)) (node (node (lf 51129237020685) (lf 1035944469373550603) (lf 51129237020685) (lf 51129237020685)) (node (lf 15235326147) (lf 8634103159368411021388) (lf 15235326147) (lf 15235326147)) (node (lf 1810525) (lf 6051252716781923729434) (lf 1810525) (lf 1810525)) (lf 16712130791))) (node (node (node (lf 188423) (lf 3522861) (lf 188423) (lf 188423)) (node (lf 125906229436549) (lf 1026932875427872844) (lf 125906229436549) (lf 125906229436549)) (node (lf 8043708269824413548682) (lf 5903588682303826657288) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15772442787) (lf 8560081975002093977638) (lf 15772442787) (lf 15772442787))) (node (node (lf 5435957257) (lf 3359083) (lf 5435957257) (lf 5435957257)) (node (lf 26941055082509) (lf 8412724189696705167388) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174948557) (lf 8560145008904202862600) (lf 16174948557) (lf 16174948557)) (lf 131407546245323)) (node (node (lf 963853893275631750) (lf 837755301926486044) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 516135) (lf 1080987067951743072) (lf 516135) (lf 516135)) (node (lf 9076798002144061571222) (lf 6051252713483388846100) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 132507192107185)) (node (node (lf 2214846491) (lf 1080983766665396314) (lf 2214846491) (lf 2214846491)) (node (lf 13758931139) (lf 8634085149367948017748) (lf 13758931139) (lf 13758931139)) (node (lf 15101305037) (lf 7969741122048971030554) (lf 15101305037) (lf 15101305037)) (lf 893021))) (node (node (node (lf 614411) (lf 3211591) (lf 614411) (lf 614411)) (node (lf 319525) (lf 1080981568514555990) (lf 319525) (lf 319525)) (node (lf 114912724082829) (lf 6272568599774962565128) (lf 114912724082829) (lf 114912724082829)) (node (lf 9003074083391570215076) (lf 8191291208715307974694) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1812127763) (lf 3506547) (lf 1812127763) (lf 1812127763)) (node (lf 1062944631225090188) (lf 7822338316140471222316) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107586579) (lf 7305577262904345001996) (lf 6107586579) (lf 6107586579)) (lf 7584194661)) (node (node (lf 972861642219094152) (lf 136350985707564) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015911276699) (lf 1117010367815008314) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272277) (lf 6125039690877872898070) (lf 15101272277) (lf 15101272277)) (lf 974947)) (node (node (lf 12819095703) (lf 1080990363735162982) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 8634085152666482901082) (lf 1630279) (lf 1630279)) (node (lf 123710025195679) (lf 6125057710773940551712) (lf 123710025195679) (lf 123710025195679)) (lf 135255903944894))))) (node (node (node (node (node (lf 286725) (lf 3326211) (lf 286725) (lf 286725)) (node (lf 53328528793629) (lf 136355146457194) (lf 53328528793629) (lf 53328528793629)) (node (lf 14430036163) (lf 1117021365078933594) (lf 14430036163) (lf 14430036163)) (node (lf 14967070935) (lf 7453250305681208459296) (lf 14967070935) (lf 14967070935))) (node (node (lf 1155085) (lf 3244363) (lf 1155085) (lf 1155085)) (node (lf 7046832167) (lf 136354072821850) (lf 7046832167) (lf 7046832167)) (node (lf 114912724033677) (lf 7674521149379438624776) (lf 114912724033677) (lf 114912724033677)) (node (lf 61029942616103) (lf 8560289140584953397286) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (node (lf 4228243499) (lf 1117004869317263404) (lf 4228243499) (lf 4228243499)) (node (lf 14698602707) (lf 7674521151578461880332) (lf 14698602707) (lf 14698602707)) (lf 7315497005)) (node (node (lf 50031738724379) (lf 131953476067440) (lf 50031738724379) (lf 50031738724379)) (node (lf 102816283967642) (lf 8486511182484352008250) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101272217) (lf 7453223278585886048278) (lf 15101272217) (lf 15101272217)) (lf 811091))) (node (node (node (lf 1597579) (lf 3178773) (lf 1597579) (lf 1597579)) (node (lf 15100813469) (lf 1026915283241828396) (lf 15100813469) (lf 15100813469)) (node (lf 15638143173) (lf 909801899774525448) (lf 15638143173) (lf 15638143173)) (node (lf 123710025212121) (lf 8191102056431446442020) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 7527046286980775231620) (lf 3359067) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 58827831894059) (lf 8264916049926136627228) (lf 58827831894059) (lf 58827831894059)) (node (lf 5302214727) (lf 6125057697579801018376) (lf 5302214727) (lf 5302214727)) (node (lf 9076870068535266164902) (lf 8560145030894435418160) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117108257235091) (lf 12080840843) (lf 117108257235091) (lf 117108257235091)) (node (lf 7583703085) (lf 8634103141776224976940) (lf 7583703085) (lf 7583703085)) (node (lf 121510330671253) (lf 7453223273088327909388) (lf 121510330671253) (lf 121510330671253)) (lf 61030076833871)) (node (node (lf 8043618171440365453450) (lf 136351924568071) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1556656) (lf 1117010369022967884) (lf 1556656) (lf 1556656)) (node (lf 121510733439179) (lf 8560081966206000955414) (lf 121510733439179) (lf 121510733439179)) (lf 958565))) (node (node (node (lf 10000343173) (lf 3178785) (lf 10000343173) (lf 10000343173)) (node (lf 15235113123) (lf 954865385785163834) (lf 15235113123) (lf 15235113123)) (node (lf 99740291179273090748661770) (lf 1103509463195516966) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7181492323) (lf 8560262117887677497380) (lf 7181492323) (lf 7181492323))) (node (node (lf 1695879) (lf 3391845) (lf 1695879) (lf 1695879)) (node (lf 8633913990596238000266) (lf 8265096193911231774748) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62128917192783) (lf 8191102041038283653128) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712081641) (lf 7969930299621600002122) (lf 16712081641) (lf 16712081641))) (node (node (lf 7822230220957885309074) (lf 125354526933003) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12148170899) (lf 1008922876843917396) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 7674755338759085572108) (lf 122610110881991) (lf 122610110881991)) (lf 1974385)) (node (node (lf 88521223397517) (lf 981902375839809622) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235375299) (lf 8855491109851092566092) (lf 15235375299) (lf 15235375299)) (node (lf 6510321749) (lf 7453205266386399789082) (lf 6510321749) (lf 6510321749)) (lf 1121531563521933528))) (node (node (node (lf 1368199) (lf 3391803) (lf 1368199) (lf 1368199)) (node (lf 1026919682631049348) (lf 981901277200597076) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1679437) (lf 7453115184498247565320) (lf 1679437) (lf 1679437)) (node (lf 107598678076773038304280612) (lf 8560145025396877279270) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10805715085) (lf 3539307) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292645) (lf 1117018062383251484) (lf 97318390292645) (lf 97318390292645)) (node (lf 16175079633) (lf 8560199052099731406856) (lf 16175079633) (lf 16175079633)) (lf 131407411765419)) (node (node (lf 119307280507029) (lf 837764098019508268) (lf 119307280507029) (lf 119307280507029)) (node (lf 11437512784544167936022) (lf 136355549446256) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 53332287348821) (lf 7453223277486374420500) (lf 53332287348821) (lf 53332287348821)) (lf 132507057660081)) (node (node (lf 4228112411) (lf 136354475335776) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182403) (lf 8634112170965712289876) (lf 125908377182403) (lf 125908377182403)) (node (lf 8265136760400524181660) (lf 7453277323980437848090) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 2007261)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227913) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1297089471455674396) (lf 98966516727836) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 15503909063) (lf 1117021365481586784) (lf 15503909063) (lf 15503909063)) (node (lf 14967038159) (lf 7453376406470775062560) (lf 14967038159) (lf 14967038159))) (node (node (lf 81000834017446539126980612) (lf 3539277) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 401445) (lf 1080987066072694880) (lf 401445) (lf 401445)) (node (lf 130305886822541) (lf 8781325793804024987656) (lf 130305886822541) (lf 130305886822541)) (node (lf 108203214782563847118798886) (lf 8560081977201117233194) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 12013723795) (lf 3441021) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 8486457131592242069548) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 6272586616372495335436) (lf 14698569875) (lf 14698569875)) (lf 15906726061)) (node (node (lf 85232590957989897477251082) (lf 16644472971) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564735) (lf 1117018064396517434) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 7010510428015306260502) (lf 1794139) (lf 1794139)) (lf 2023669))) (node (node (node (lf 7158066364012550996100) (lf 3162391) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15100813457) (lf 102266662223930) (lf 15100813457) (lf 15100813457)) (node (lf 14564335753) (lf 765696606900404250) (lf 14564335753) (lf 14564335753)) (node (lf 123710025179297) (lf 7453250307880231714852) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 647215) (lf 3490139) (lf 647215) (lf 647215)) (node (lf 90068884532267569981440010) (lf 1008905283047260188) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448523) (lf 7305649318299359805448) (lf 14027448523) (lf 14027448523)) (node (lf 7047274597) (lf 8560199074089963962416) (lf 7047274597) (lf 7047274597))) (node (node (lf 86321931657349) (lf 102264783069242) (lf 86321931657349) (lf 86321931657349)) (node (lf 16174686383) (lf 8855491092258906521644) (lf 16174686383) (lf 16174686383)) (node (lf 9003002017000365523092) (lf 6494001588452941152268) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 132507192090831)) (node (node (lf 18143888236557) (lf 1026932874555457612) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 1117012568046256204) (lf 4765294659) (lf 4765294659)) (node (lf 122610245001371) (lf 8560145016600784257046) (lf 122610245001371) (lf 122610245001371)) (lf 2007253))) (node (node (node (lf 11074117765) (lf 3162411) (lf 11074117765) (lf 11074117765)) (node (lf 6778298373) (lf 1026922979823222842) (lf 6778298373) (lf 6778298373)) (node (lf 120410282221763) (lf 1103492970789290026) (lf 120410282221763) (lf 120410282221763)) (node (lf 15772459235) (lf 7674611237864660615206) (lf 15772459235) (lf 15772459235))) (node (node (lf 7600842271574581133446) (lf 3539301) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 33538393350187) (lf 8855392004271011168284) (lf 33538393350187) (lf 33538393350187)) (node (lf 12396716465226540220432) (lf 7453250292487068925960) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 59930564976683) (lf 8560262138778398425162) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1237015) (lf 126454038880358) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 136353670398036) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976631495) (lf 7453160227091591118868) (lf 122609976631495) (lf 122609976631495)) (lf 13577312605488510992464)) (node (node (lf 121506840682637) (lf 1035945571368353878) (lf 121506840682637) (lf 121506840682637)) (node (lf 55530505150531) (lf 8265123246295321624660) (lf 55530505150531) (lf 55530505150531)) (node (lf 6241820701) (lf 7453223280784909303834) (lf 6241820701) (lf 6241820701)) (lf 136905574121688))) (node (node (node (lf 10268778629) (lf 3522875) (lf 10268778629) (lf 10268778629)) (node (lf 6912598055) (lf 1053958871238656084) (lf 6912598055) (lf 6912598055)) (node (lf 44535388872717) (lf 6124985639985762959368) (lf 44535388872717) (lf 44535388872717)) (node (lf 125909316706469) (lf 7674737338654227218470) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 11879456905) (lf 3457393) (lf 11879456905) (lf 11879456905)) (node (lf 97318390243469) (lf 837768498280611884) (lf 97318390243469) (lf 97318390243469)) (node (lf 8855446076609906966672) (lf 8781587002582412951560) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1062978719843958954)) (node (node (lf 88520954912905) (lf 1008900883859898412) (lf 88520954912905) (lf 88520954912905)) (node (lf 32439015923739) (lf 8043735281518988918842) (lf 32439015923739) (lf 32439015923739)) (node (lf 119311441764505) (lf 7453250299084138692628) (lf 119311441764505) (lf 119311441764505)) (lf 1085498367919390896)) (node (node (lf 10805829787) (lf 1080989264223535204) (lf 10805829787) (lf 10805829787)) (node (lf 15369674949) (lf 1117012568717344854) (lf 15369674949) (lf 15369674949)) (node (lf 53332690034719) (lf 7453367395972985421850) (lf 53332690034719) (lf 53332690034719)) (lf 16577847487)))) (node (node (node (node (lf 1335429) (lf 3260685) (lf 1335429) (lf 1335429)) (node (lf 123705863954589) (lf 1026906487148806172) (lf 123705863954589) (lf 123705863954589)) (node (lf 15637995717) (lf 1117021365750022244) (lf 15637995717) (lf 15637995717)) (node (lf 53332690018385) (lf 8560199065293870940192) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 112711552868493) (lf 3391829) (lf 112711552868493) (lf 112711552868493)) (node (lf 860197) (lf 136354743910500) (lf 860197) (lf 860197)) (node (lf 8707854109071898132620) (lf 7010456377123196321800) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407277777123) (lf 7674755355251759988778) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 1117010366875484204) (lf 11745452199) (lf 11745452199)) (node (lf 51132995625029) (lf 7674539165976971395084) (lf 51132995625029) (lf 51132995625029)) (lf 15906676941)) (node (node (lf 102814874558611) (lf 981886982677020730) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325087) (lf 8043735291414593568844) (lf 12819325087) (lf 12819325087)) (node (lf 104576584825608357357961290) (lf 7674593214670058078230) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 2023651))) (node (node (node (lf 4630585349) (lf 3326231) (lf 4630585349) (lf 4630585349)) (node (lf 11208532131) (lf 119858848268378) (lf 11208532131) (lf 11208532131)) (node (lf 972891882010476680) (lf 1103492970118201376) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1013431976714764496) (lf 8781442902787499622436) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1302673) (lf 3375457) (lf 1302673) (lf 1302673)) (node (lf 129204227498147) (lf 136351522717724) (lf 129204227498147) (lf 129204227498147)) (node (lf 13893198023) (lf 8560027915313891016712) (lf 13893198023) (lf 13893198023)) (node (lf 136904835916005) (lf 7674755366246876266558) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 117108257235077) (lf 116558434230356) (lf 117108257235077) (lf 117108257235077)) (node (lf 16174686353) (lf 1053944579466543162) (lf 16174686353) (lf 16174686353)) (node (lf 52232775720983) (lf 7231889365801174908940) (lf 52232775720983) (lf 52232775720983)) (lf 16175194319)) (node (node (lf 33537051025421) (lf 136353133158476) (lf 33537051025421) (lf 33537051025421)) (node (lf 13356277955) (lf 8855446073854818779212) (lf 13356277955) (lf 13356277955)) (node (lf 999920078253801626) (lf 7674755344256643710998) (lf 999920078253801626) (lf 999920078253801626)) (lf 974951))) (node (node (node (lf 13221798021) (lf 3309867) (lf 13221798021) (lf 13221798021)) (node (lf 99517413499013) (lf 136351925338170) (lf 99517413499013) (lf 99517413499013)) (node (lf 129206509461699) (lf 1103509465611436106) (lf 129206509461699) (lf 129206509461699)) (node (lf 15504007363) (lf 7674638259462424887334) (lf 15504007363) (lf 15504007363))) (node (node (lf 3288473613) (lf 3457383) (lf 3288473613) (lf 3288473613)) (node (lf 33538124898317) (lf 8412697168098940895260) (lf 33538124898317) (lf 33538124898317)) (node (lf 15101206735) (lf 8560081958509419560968) (lf 15101206735) (lf 15101206735)) (node (lf 109412288176133265261609002) (lf 8781695132953935151192) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 118207768879251) (lf 16644243591) (lf 118207768879251) (lf 118207768879251)) (node (lf 134152566636692) (lf 1080983769416859738) (lf 134152566636692) (lf 134152566636692)) (node (lf 135804653068439) (lf 7305604288900155785236) (lf 135804653068439) (lf 135804653068439)) (lf 13577312604388730732592)) (node (node (lf 990879889489084556) (lf 1008926172627337306) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55531042021381) (lf 1117012568583127124) (lf 55531042021381) (lf 55531042021381)) (node (lf 14832853197) (lf 7305658335394219212826) (lf 14832853197) (lf 14832853197)) (lf 1007709))) (node (node (node (lf 106507) (lf 3178821) (lf 106507) (lf 106507)) (node (lf 126455515504774) (lf 1008923974476496982) (lf 126455515504774) (lf 126455515504774)) (node (lf 114912724082885) (lf 5903633718300100444168) (lf 114912724082885) (lf 114912724082885)) (node (lf 9003074085041039229124) (lf 8191264187117543702566) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 14027202705) (lf 3391859) (lf 14027202705) (lf 14027202705)) (node (lf 792728653582860428) (lf 7822257251347178405932) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107619411) (lf 6051198665889813790732) (lf 6107619411) (lf 6107619411)) (lf 7315742821)) (node (node (lf 720660063086346376) (lf 136350984929287) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 94905178115550791936065562) (lf 8634031091878768312378) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16711885015) (lf 6493947550754970746902) (lf 16711885015) (lf 16711885015)) (lf 958563)) (node (node (lf 10671579287) (lf 136354743804004) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311429) (lf 1117021364810498134) (lf 125907840311429) (lf 125907840311429)) (node (lf 123710025195735) (lf 8560199061995336056858) (lf 123710025195735) (lf 123710025195735)) (lf 16510730430)))) (node (node (node (node (lf 1335431) (lf 3211535) (lf 1335431) (lf 1335431)) (node (lf 88521223381137) (lf 98967590469676) (lf 88521223381137) (lf 88521223381137)) (node (lf 14027382921) (lf 1117024664687607914) (lf 14027382921) (lf 14027382921)) (node (lf 12986944728738600517712) (lf 7010510435711887654948) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 6346382602072256233604) (lf 3359063) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7046832137) (lf 136355146563690) (lf 7046832137) (lf 7046832137)) (node (lf 5436465227) (lf 6125039683181291503624) (lf 5436465227) (lf 5436465227)) (node (lf 9076870068535266394310) (lf 8781559999676346351658) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10182981046450943836164) (lf 85772108619804) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16040452263) (lf 8486511174787770613804) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726246480931749908) (lf 7010483400919983849484) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1957999)) (node (node (lf 120409073868947) (lf 1035930178205564986) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325103) (lf 8634031101774372962380) (lf 12819325103) (lf 12819325103)) (node (lf 104576584825607806998102042) (lf 8781397859094644441110) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1859763))) (node (node (node (lf 2483200005) (lf 3277083) (lf 2483200005) (lf 2483200005)) (node (lf 11476983971) (lf 128654941290602) (lf 11476983971) (lf 11476983971)) (node (lf 1044953874766004360) (lf 1103492970520854566) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1013430876934635680) (lf 7674755351953225105444) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1433739) (lf 3490145) (lf 1433739) (lf 1433739)) (node (lf 129205167022243) (lf 8412634117704157593628) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040714439) (lf 7010510420318724866056) (lf 16040714439) (lf 16040714439)) (node (lf 16712016103) (lf 7969903275824812474438) (lf 16712016103) (lf 16712016103))) (node (node (lf 117110136348821) (lf 119856969113690) (lf 117110136348821) (lf 117110136348821)) (node (lf 417827) (lf 1053954475071193164) (lf 417827) (lf 417827)) (node (lf 52232641372183) (lf 8560081960708442816524) (lf 52232641372183) (lf 52232641372183)) (lf 16040943791)) (node (node (lf 85837127663781805736280084) (lf 1080980468130512980) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13624729795) (lf 8855464088253328293964) (lf 13624729795) (lf 13624729795)) (node (lf 6510321755) (lf 6125039693076896153626) (lf 6510321755) (lf 6510321755)) (lf 16712130775))) (node (node (node (lf 319495) (lf 3359031) (lf 319495) (lf 319495)) (node (lf 810742502000967812) (lf 1035940074682630220) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8634004080183119200394) (lf 6051162634893771505672) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8634112179769926238370) (lf 8781442903887011250214) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 3288604689) (lf 3391851) (lf 3288604689) (lf 3288604689)) (node (lf 90673421238059478307651620) (lf 8486511165991677591580) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027432081) (lf 7453376393276635529224) (lf 14027432081) (lf 14027432081)) (lf 131407546245291)) (node (node (lf 963857191877664902) (lf 1035913683047514123) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 516119) (lf 136354475704416) (lf 516119) (lf 516119)) (node (lf 9076770979996205891734) (lf 6125039689778361270292) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 132507192074417)) (node (node (lf 2214846487) (lf 136354072682586) (lf 2214846487) (lf 2214846487)) (node (lf 14295802051) (lf 8855446078252865290324) (lf 14295802051) (lf 14295802051)) (node (lf 15101304989) (lf 8560036932408750424090) (lf 15101304989) (lf 15101304989)) (lf 892989))) (node (node (node (lf 1155211) (lf 3227975) (lf 1155211) (lf 1155211)) (node (lf 2617548809) (lf 136353804386390) (lf 2617548809) (lf 2617548809)) (node (lf 121509793849541) (lf 6493929528659879837704) (lf 121509793849541) (lf 121509793849541)) (node (lf 9003074085041038983332) (lf 8560226090190170095654) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5570224147) (lf 3539315) (lf 5570224147) (lf 5570224147)) (node (lf 1062946280693858444) (lf 8265060173910305767468) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430150867) (lf 7453151215494289850380) (lf 14430150867) (lf 14430150867)) (lf 7584194637)) (node (node (lf 972865490711134344) (lf 102266662117434) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105015911211163) (lf 8265123232001670463546) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885013) (lf 7453205264187376533526) (lf 16711885013) (lf 16711885013)) (lf 974931)) (node (node (lf 14966579351) (lf 136354877718539) (lf 14966579351) (lf 14966579351)) (node (lf 12027664488512300269574) (lf 8855446081551400173658) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15101321431) (lf 7453223284083444187168) (lf 15101321431) (lf 15101321431)) (lf 3162371))))) (node (node (node (node (node (lf 155659) (lf 3482023) (lf 155659) (lf 155659)) (node (lf 53328528777233) (lf 136355549077616) (lf 53328528777233) (lf 53328528777233)) (node (lf 15503777987) (lf 1117024663613866074) (lf 15503777987) (lf 15503777987)) (node (lf 122610245099679) (lf 7453277327278972731424) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 42334217805837) (lf 3342667) (lf 42334217805837) (lf 42334217805837)) (node (lf 319497) (lf 1026943870544150624) (lf 319497) (lf 319497)) (node (lf 121510062301325) (lf 7969669054559328321544) (lf 121510062301325) (lf 121510062301325)) (node (lf 57731273252903) (lf 8781695105466144456742) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12013707411) (lf 3375485) (lf 12013707411) (lf 12013707411)) (node (lf 7449468971) (lf 8043735273822407524396) (lf 7449468971) (lf 7449468971)) (node (lf 14430134467) (lf 8191029985643268849676) (lf 14430134467) (lf 14430134467)) (lf 16175177963)) (node (node (lf 50031738740763) (lf 16644472839) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124077) (lf 8634085135074296856634) (lf 4094124077) (lf 4094124077)) (node (lf 136904298930329) (lf 8560027923010472411158) (lf 136904298930329) (lf 136904298930329)) (lf 811059))) (node (node (node (lf 1335443) (lf 3195157) (lf 1335443) (lf 1335443)) (node (lf 10805780625) (lf 1035922482496585772) (lf 10805780625) (lf 10805780625)) (node (lf 14564237449) (lf 693631316280950796) (lf 14564237449) (lf 14564237449)) (node (lf 123710025212113) (lf 8560036937906308562980) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 253969) (lf 3391835) (lf 253969) (lf 253969)) (node (lf 90067113590792198824411146) (lf 1116987276057215004) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 6272631650169745866760) (lf 6375989323) (lf 6375989323)) (node (lf 9076870067985174806694) (lf 7453376415266868084784) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 99516339626131) (lf 102264782405639) (lf 99516339626131) (lf 99516339626131)) (node (lf 7583703057) (lf 8855464070661142249516) (lf 7583703057) (lf 7583703057)) (node (lf 9003002018649834406084) (lf 7969732107153134878732) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 61030076833839)) (node (node (lf 8043618172539877081226) (lf 136351925198906) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1556640) (lf 8265123241897275113548) (lf 1556640) (lf 1556640)) (node (lf 121510733373595) (lf 7453340372176197894166) (lf 121510733373595) (lf 121510733373595)) (lf 958549))) (node (node (node (lf 11074084997) (lf 3211553) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 963872585039921210) (lf 1351717) (lf 1351717)) (node (lf 113813212455107) (lf 1044926381270302758) (lf 113813212455107) (lf 113813212455107)) (node (lf 6913024067) (lf 8781695104366632828964) (lf 6913024067) (lf 6913024067))) (node (node (lf 1433759) (lf 3424613) (lf 1433759) (lf 1433759)) (node (lf 8633913991695749628042) (lf 8412670146501176623132) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192781) (lf 8560036922513145774088) (lf 62128917192781) (lf 62128917192781)) (node (lf 1117024664621465828) (lf 8191291228506517274698) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 7822230218758660702340) (lf 125354527252580) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550824099) (lf 1026937275353432148) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 8191264172823892541452) (lf 122610110881943) (lf 122610110881943)) (lf 62129856946225)) (node (node (lf 121506840682651) (lf 1008923973604081750) (lf 121506840682651) (lf 121506840682651)) (node (lf 8338874188302428700867) (lf 1117021364139409484) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510321741) (lf 7969714100451206758426) (lf 6510321741) (lf 6510321741)) (lf 136905708437736))) (node (node (node (lf 1630343) (lf 3440955) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 1008922874964869204) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 8559919828922833928200) (lf 44535388921925) (lf 44535388921925)) (node (lf 107598678076771388835266596) (lf 7453367402570055188518) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11879456909) (lf 3285391) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292621) (lf 1117019161894895644) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206673) (lf 8781559980984648679432) (lf 15101206673) (lf 15101206673)) (lf 1071986469458690250)) (node (node (lf 88520954929289) (lf 918828891312324652) (lf 88520954929289) (lf 88520954929289)) (node (lf 1531963) (lf 7822338323837052616762) (lf 1531963) (lf 1531963)) (node (lf 123709622509781) (lf 6494001592850987663380) (lf 123709622509781) (lf 123709622509781)) (lf 132506789224625)) (node (node (lf 6375596059) (lf 136354475368544) (lf 6375596059) (lf 6375596059)) (node (lf 14295867589) (lf 1117019165652992084) (lf 14295867589) (lf 14295867589)) (node (lf 1826911) (lf 7969786158045244817434) (lf 1826911) (lf 1826911)) (lf 1941725)))) (node (node (node (node (lf 1106053) (lf 3178765) (lf 1106053) (lf 1106053)) (node (lf 1297089471455674384) (lf 837755302798901276) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 8486466157489704943750) (lf 1117024664016519264) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 14967038111) (lf 7674755349754201849888) (lf 14967038111) (lf 14967038111))) (node (node (lf 95117487743109) (lf 3178833) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288637449) (lf 136354475475040) (lf 3288637449) (lf 3288637449)) (node (lf 8707854109071898132676) (lf 5903651732698609958920) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 108203214755541699262988326) (lf 7453340383171314171946) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14161207443) (lf 3473789) (lf 14161207443) (lf 14161207443)) (node (lf 11879702695) (lf 8634031084182186917932) (lf 11879702695) (lf 11879702695)) (node (lf 8043744303020015894674) (lf 7010456379322219577356) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16175177957)) (node (node (lf 87421711769747) (lf 918836587893719098) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341791) (lf 1117019163908161594) (lf 4228341791) (lf 4228341791)) (node (lf 52233044189259) (lf 7231871356900223533078) (lf 52233044189259) (lf 52233044189259)) (lf 2007267))) (node (node (node (lf 1089541) (lf 3211543) (lf 1089541) (lf 1089541)) (node (lf 8264866511433774596240) (lf 112162266873932) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 15638077577) (lf 909811794976522266) (lf 15638077577) (lf 15638077577)) (node (lf 123710025113761) (lf 8560054952304818077732) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 81605370723245044590002182) (lf 3539291) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102816082665643) (lf 1035926880811532316) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448519) (lf 7453223270889304653832) (lf 14027448519) (lf 14027448519)) (node (lf 7584161895) (lf 8560262124484747264048) (lf 7584161895) (lf 7584161895))) (node (node (lf 99516339658901) (lf 112160387686476) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686289) (lf 1117021361991925804) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834291348) (lf 7453232280287582666764) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 132507192090799)) (node (node (lf 33537319477275) (lf 1035940071326973963) (lf 33537319477275) (lf 33537319477275)) (node (lf 5033730115) (lf 8412724216084984234060) (lf 5033730115) (lf 5033730115)) (node (lf 120410684874907) (lf 7453367393773962166294) (lf 120410684874907) (lf 120410684874907)) (lf 2007221))) (node (node (node (lf 13221601413) (lf 3195179) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499043) (lf 1035930179077980218) (lf 99517413499043) (lf 99517413499043)) (node (lf 129206375243971) (lf 936859781019861066) (lf 129206375243971) (lf 129206375243971)) (node (lf 15369789635) (lf 8560054953404329705510) (lf 15369789635) (lf 15369789635))) (node (node (lf 1187857) (lf 3359079) (lf 1187857) (lf 1187857)) (node (lf 26941055131661) (lf 1117009266290098204) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448525) (lf 7453277314084833198088) (lf 14027448525) (lf 14027448525)) (node (lf 61030076604459) (lf 8781695125257353756746) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5838659603) (lf 128653062135914) (lf 5838659603) (lf 5838659603)) (node (lf 134152566751396) (lf 136353804615766) (lf 134152566751396) (lf 134152566751396)) (node (lf 122609976631447) (lf 6051225691885624573972) (lf 122609976631447) (lf 122609976631447)) (lf 13577312605488510992432)) (node (node (lf 121506572181645) (lf 1080981567642140758) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042021443) (lf 8412697198885266473044) (lf 55531042021443) (lf 55531042021443)) (node (lf 6241755165) (lf 6272640667264605274138) (lf 6241755165) (lf 6241755165)) (lf 1007723))) (node (node (node (lf 10268844169) (lf 3277119) (lf 10268844169) (lf 10268844169)) (node (lf 95668720124038) (lf 1080980469002928212) (lf 95668720124038) (lf 95668720124038)) (node (lf 100344827939109294114947140) (lf 7453151213295266594824) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307766132901) (lf 8560181054193896308774) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 14026940553) (lf 3482023) (lf 14026940553) (lf 14026940553)) (node (lf 130304007577765) (lf 918833291573428268) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728595) (lf 8560262102494514708488) (lf 1728595) (lf 1728595)) (lf 1071985919098699946)) (node (node (lf 119307817394325) (lf 1035922479140667403) (lf 119307817394325) (lf 119307817394325)) (node (lf 94905178124558541550665770) (lf 8265096210403906191418) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101272279) (lf 7453340371076686266388) (lf 15101272279) (lf 15101272279)) (lf 1085498367650955440)) (node (node (lf 10805829783) (lf 136354743484423) (lf 10805829783) (lf 10805829783)) (node (lf 14295801989) (lf 1117015867252277334) (lf 14295801989) (lf 14295801989)) (node (lf 53332690001999) (lf 7453376403172240179226) (lf 53332690001999) (lf 53332690001999)) (lf 16577716415)))) (node (node (node (node (lf 1597573) (lf 3293453) (lf 1597573) (lf 1597573)) (node (lf 10805829785) (lf 1035913686403563548) (lf 10805829785) (lf 10805829785)) (node (lf 13356277897) (lf 1117024664284954724) (lf 13356277897) (lf 13356277897)) (node (lf 53332690018337) (lf 8560262115688654241824) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 112710479093893) (lf 3424597) (lf 112710479093893) (lf 112710479093893)) (node (lf 7046733833) (lf 1053968766843306086) (lf 7046733833) (lf 7046733833)) (node (lf 8707854107422429315212) (lf 7453178234893030866952) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407277777063) (lf 7969903260431649685546) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1220629) (lf 10201653259) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 8265123224305089069100) (lf 12819226795) (lf 12819226795)) (node (lf 48933972254741) (lf 8191048000041778364428) (lf 48933972254741) (lf 48933972254741)) (lf 15906676909)) (node (node (lf 120407060603027) (lf 1008908580441292858) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564859) (lf 8265096220299510841420) (lf 1564859) (lf 1564859)) (node (lf 104576584825608357357961242) (lf 7969741119849947774998) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2023635))) (node (node (node (lf 1409392645) (lf 3162395) (lf 1409392645) (lf 1409392645)) (node (lf 11476967587) (lf 123157383151712) (lf 11476967587) (lf 11476967587)) (node (lf 1044949476048404616) (lf 792724801734443046) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1013431976714764448) (lf 7453340379872779288612) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1433745) (lf 3408225) (lf 1433745) (lf 1433745)) (node (lf 129205167038635) (lf 1116994972638724124) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966972619) (lf 8781388844198808289288) (lf 14966972619) (lf 14966972619)) (node (lf 15638257893) (lf 8560199081786545356862) (lf 15638257893) (lf 15638257893))) (node (node (lf 117110136316053) (lf 117657945825366) (lf 117110136316053) (lf 117110136316053)) (node (lf 1080961229026328720) (lf 136351925567546) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48934106488855) (lf 7453250294686092181516) (lf 48934106488855) (lf 48934106488855)) (lf 16175194287)) (node (node (lf 18143888187405) (lf 136353133191244) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 1117015866581188684) (lf 13624713411) (lf 13624713411)) (node (lf 990912328639266970) (lf 8560199059796312801302) (lf 990912328639266970) (lf 990912328639266970)) (lf 974935))) (node (node (node (lf 1105927) (lf 3375405) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 954875281389813836) (lf 125906229502117) (lf 125906229502117)) (node (lf 129207314800843) (lf 5460866824533992112136) (lf 129207314800843) (lf 129207314800843)) (node (lf 15504007331) (lf 7969786164642314584102) (lf 15504007331) (lf 15504007331))) (node (node (lf 5435957261) (lf 3506535) (lf 5435957261) (lf 5435957261)) (node (lf 59926403964941) (lf 8855419025868775440412) (lf 59926403964941) (lf 59926403964941)) (node (lf 16174948559) (lf 8781442887394336833544) (lf 16174948559) (lf 16174948559)) (lf 109412288176133265261412394)) (node (node (lf 711652314142883974) (lf 16644243595) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 417831) (lf 136354073051226) (lf 417831) (lf 417831)) (node (lf 9076798002144061571270) (lf 7453178241490100633620) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 132507192107241)) (node (node (lf 990878240020267148) (lf 1035947767908483083) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953868503918561476612) (lf 8412724220483030745172) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 14832853149) (lf 7453232287984164061210) (lf 14832853149) (lf 14832853149)) (lf 958557))) (node (node (node (lf 221195) (lf 3227973) (lf 221195) (lf 221195)) (node (lf 1035923583015338118) (lf 1026938372986011734) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301387) (lf 6051207670890045292552) (lf 121510062301387) (lf 121510062301387)) (node (lf 9003074085041039229092) (lf 8560199068592405823526) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1543675923) (lf 3424627) (lf 1543675923) (lf 1543675923)) (node (lf 1062946280693907620) (lf 8264979109117012951084) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5839151123) (lf 6124985642184786214924) (lf 5839151123) (lf 5839151123)) (lf 7315742797)) (node (node (lf 7969714099905612644488) (lf 136350985674796) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 94905178124557991190806554) (lf 8855392020763685584954) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564384921) (lf 7453178242589612261398) (lf 14564384921) (lf 14564384921)) (lf 958547)) (node (node (lf 12819095707) (lf 1053968763756265483) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182341) (lf 1117024663345430614) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025195727) (lf 8560226083593100328986) (lf 123710025195727) (lf 123710025195727)) (lf 16510599358)))) (node (node (node (node (lf 1597575) (lf 3244303) (lf 1597575) (lf 1597575)) (node (lf 10805813401) (lf 837764098891923500) (lf 10805813401) (lf 10805813401)) (node (lf 15638143175) (lf 693629117257695240) (lf 15638143175) (lf 15638143175)) (node (lf 12986944728738600517664) (lf 7231871364596804927524) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 7526974222789667537028) (lf 3408215) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 860169) (lf 136355549216880) (lf 860169) (lf 860169)) (node (lf 5436465223) (lf 7453205256490795139080) (lf 5436465223) (lf 5436465223)) (node (lf 9076870068535266394278) (lf 8191327239711350259754) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1243039678521843716) (lf 94568201642028) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 16040583343) (lf 8634085127377715462188) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400518164) (lf 7305631306099873546252) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 62129856929895)) (node (node (lf 6862900449933387776138) (lf 1053944576446644282) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325087) (lf 8855392030659290234956) (lf 12819325087) (lf 12819325087)) (node (lf 122610379350227) (lf 7453250300183650320406) (lf 122610379350227) (lf 122610379350227)) (lf 1728691))) (node (node (node (lf 4630683653) (lf 3375389) (lf 4630683653) (lf 4630683653)) (node (lf 12013854883) (lf 131953476173936) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 936839989810561062) (lf 1663051) (lf 1663051)) (node (lf 1859683) (lf 8191264186018032074788) (lf 1859683) (lf 1859683))) (node (node (lf 1695883) (lf 3514795) (lf 1695883) (lf 1695883)) (node (lf 6862972516324592599178) (lf 8855355975473992138780) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040845519) (lf 7453232278088559411208) (lf 16040845519) (lf 16040845519)) (node (lf 136905372803301) (lf 8560199086184591867974) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 117110136283269) (lf 123155503964256) (lf 117110136283269) (lf 117110136283269)) (node (lf 417811) (lf 1080976072835465292) (lf 417811) (lf 417811)) (node (lf 103367511432038939215151174) (lf 7453340366678639755276) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16040911055)) (node (node (lf 85837127663781805736280076) (lf 136353669611527) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14161600707) (lf 1117018065604477004) (lf 14161600707) (lf 14161600707)) (node (lf 6241869909) (lf 7010483408616565243930) (lf 6241869909) (lf 6241869909)) (lf 2023655))) (node (node (node (lf 581639) (lf 3408183) (lf 581639) (lf 581639)) (node (lf 1026919682631049378) (lf 1080976070956417100) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8634058124478226456714) (lf 6124949611188743929864) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1876069) (lf 7453340380972290916390) (lf 1876069) (lf 1876069))) (node (node (lf 5436088337) (lf 3441003) (lf 5436088337) (lf 5436088337)) (node (lf 90673421238059478307651596) (lf 8634085118581622439964) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 132506252353741) (lf 7674737322161552801800) (lf 132506252353741) (lf 132506252353741)) (lf 130307900137643)) (node (node (lf 963857191810515078) (lf 1053928084040663068) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 319511) (lf 136354744139876) (lf 319511) (lf 319511)) (node (lf 9076798002144061472918) (lf 7010483405318030360596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 132507191877809)) (node (node (lf 4228128799) (lf 136354072715354) (lf 4228128799) (lf 4228128799)) (node (lf 15369543875) (lf 1117015867118059604) (lf 15369543875) (lf 15369543875)) (node (lf 14832804045) (lf 8781397861293667696666) (lf 14832804045) (lf 14832804045)) (lf 761917))) (node (node (node (lf 1269899) (lf 3260743) (lf 1269899) (lf 1269899)) (node (lf 7046750245) (lf 1026940572009267290) (lf 7046750245) (lf 7046750245)) (node (lf 130305886871749) (lf 7231799291609604079624) (lf 130305886871749) (lf 130305886871749)) (node (lf 1892455) (lf 8781587019075087368230) (lf 1892455) (lf 1892455))) (node (node (lf 5570256915) (lf 3252619) (lf 5570256915) (lf 5570256915)) (node (lf 3288719403) (lf 8412634126500250615852) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 5682272791614206427148) (lf 14698586323) (lf 14698586323)) (lf 7584194605)) (node (node (lf 972865490711117960) (lf 126455917625355) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 104466155454634) (lf 8634058113476532584506) (lf 104466155454634) (lf 104466155454634)) (node (lf 14564368537) (lf 6125057705276382412822) (lf 14564368537) (lf 14564368537)) (lf 974899)) (node (node (lf 14966841503) (lf 136354878021734) (lf 14966841503) (lf 14966841503)) (node (lf 12027736546106338197510) (lf 1117015867520712794) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15101321423) (lf 7453232291282698944544) (lf 15101321423) (lf 15101321423)) (lf 3195139))))) (node (node (node (node (node (lf 286739) (lf 3178761) (lf 286739) (lf 286739)) (node (lf 1297054836638056464) (lf 136355549110384) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 14430101703) (lf 1117018066946654304) (lf 14430101703) (lf 14430101703)) (node (lf 14967070927) (lf 7453340377673756033056) (lf 14967070927) (lf 14967070927))) (node (node (lf 80999653353768227677749252) (lf 3457357) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 860199) (lf 1035951069798908000) (lf 860199) (lf 860199)) (node (lf 130306155323533) (lf 8191029983444245594120) (lf 130306155323533) (lf 130306155323533)) (node (lf 61029808365639) (lf 7231916403891613597738) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 14161191059) (lf 3391869) (lf 14161191059) (lf 14161191059)) (node (lf 4228243495) (lf 8265096202707324796972) (lf 4228243495) (lf 4228243495)) (node (lf 14430134419) (lf 6051225687487578062860) (lf 14430134419) (lf 14430134419)) (lf 15906726117)) (node (node (lf 85231410240267290920763402) (lf 16644472967) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094124061) (lf 8855446063959214129210) (lf 4094124061) (lf 4094124061)) (node (lf 16711884953) (lf 6272640665065582018582) (lf 16711884953) (lf 16711884953)) (lf 679987))) (node (node (node (lf 1597587) (lf 3227925) (lf 1597587) (lf 1597587)) (node (lf 123705863905425) (lf 1080958478770372652) (lf 123705863905425) (lf 123705863905425)) (node (lf 15637979273) (lf 1103492969447112726) (lf 15637979273) (lf 15637979273)) (node (lf 123710025212065) (lf 8781397866791225835556) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 385041) (lf 3440987) (lf 385041) (lf 385041)) (node (lf 90068884478223274941366282) (lf 837768497206870044) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 6493992579054663139336) (lf 6375989319) (lf 6375989319)) (node (lf 1908841) (lf 7674755358550294872112) (lf 1908841) (lf 1908841))) (node (node (lf 117108525670547) (lf 102264783036474) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702701) (lf 1117018063456993324) (lf 11879702701) (lf 11879702701)) (node (lf 9003002018649834406036) (lf 8560027917512914272268) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 132507192090855)) (node (node (lf 1286173) (lf 136351925231674) (lf 1286173) (lf 1286173)) (node (lf 12752126112) (lf 8412697194487219961932) (lf 12752126112) (lf 12752126112)) (node (lf 122610245066955) (lf 7969849206241004863510) (lf 122610245066955) (lf 122610245066955)) (lf 2040053))) (node (node (node (lf 13221568645) (lf 3244321) (lf 13221568645) (lf 13221568645)) (node (lf 6778298403) (lf 981886983549435962) (lf 6778298403) (lf 6778298403)) (node (lf 120410416455883) (lf 1071947978631921702) (lf 120410416455883) (lf 120410416455883)) (node (lf 6913024035) (lf 6494019617145101828134) (lf 6913024035) (lf 6913024035))) (node (node (lf 1695903) (lf 3457381) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 8486457122796149047324) (lf 1417261) (lf 1417261)) (node (lf 62128917192721) (lf 8781397851398063046664) (lf 62128917192721) (lf 62128917192721)) (node (lf 1925227) (lf 8560226109981379395658) (lf 1925227) (lf 1925227))) (node (node (lf 7822230220957683957892) (lf 126454038847590) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550824083) (lf 1053958873117704276) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 8560199054298754662412) (lf 119311441649815) (lf 119311441649815)) (lf 62129856716849)) (node (node (lf 88521223348365) (lf 1026938372113596502) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 1117024662674341964) (lf 1613893) (lf 1613893)) (node (lf 6510321693) (lf 8560009910810986151962) (lf 6510321693) (lf 6510321693)) (lf 136905708437720))) (node (node (node (lf 1122313) (lf 3473723) (lf 1122313) (lf 1122313)) (node (lf 385063) (lf 1026937273474383956) (lf 385063) (lf 385063)) (node (lf 44535388921869) (lf 5682263782215928414216) (lf 44535388921869) (lf 44535388921869)) (node (lf 107598678076773038304034852) (lf 7674728331454972461094) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 14026940557) (lf 3408241) (lf 14026940557) (lf 14026940557)) (node (lf 130304007577771) (lf 1117021360918183964) (lf 130304007577771) (lf 130304007577771)) (node (lf 16174948497) (lf 8191291192222633558024) (lf 16174948497) (lf 16174948497)) (lf 1071986469458690218)) (node (node (lf 119307817394327) (lf 963864887586111532) (lf 119307817394327) (lf 119307817394327)) (node (lf 33539064422427) (lf 8265060181606887161914) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564384981) (lf 7453232284685629177876) (lf 14564384981) (lf 14564384981)) (lf 1085498367919587536)) (node (node (lf 4228112407) (lf 1035953265466703883) (lf 4228112407) (lf 4228112407)) (node (lf 15369609413) (lf 1117021364676280404) (lf 15369609413) (lf 15369609413)) (node (lf 53332690034775) (lf 8191147086930162090010) (lf 53332690034775) (lf 53332690034775)) (lf 16376496348)))) (node (node (node (node (lf 1138821) (lf 3195149) (lf 1138821) (lf 1138821)) (node (lf 88521357631641) (lf 954848893110747164) (lf 88521357631641) (lf 88521357631641)) (node (lf 14027382981) (lf 1117019166726733924) (lf 14027382981) (lf 14027382981)) (node (lf 8265145767599913156766) (lf 7969903254934091546656) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 95118293082253) (lf 3342673) (lf 95118293082253) (lf 95118293082253)) (node (lf 7046832165) (lf 1035953268822163556) (lf 7046832165) (lf 7046832165)) (node (lf 8117504253868195217548) (lf 6272586614173472079880) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 108203214782563847118569510) (lf 7453367404769078444074) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 12013756563) (lf 3506557) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 8855392013067104190508) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 7305604284502109274124) (lf 1744981) (lf 1744981)) (lf 16175177933)) (node (node (lf 102815008792731) (lf 954865384912748602) (lf 102815008792731) (lf 102815008792731)) (node (lf 1432179320012783646) (lf 1117021362931449914) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 52232909905995) (lf 7305658333195195957270) (lf 52232909905995) (lf 52232909905995)) (lf 2007251))) (node (node (node (lf 872488965) (lf 3227927) (lf 872488965) (lf 872488965)) (node (lf 2885984291) (lf 116560313385044) (lf 2885984291) (lf 2885984291)) (node (lf 15638143113) (lf 1103492969715548186) (lf 15638143113) (lf 15638143113)) (node (lf 123709890961617) (lf 7453277329477995986980) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1187979) (lf 3318163) (lf 1187979) (lf 1187979)) (node (lf 129204361732267) (lf 1053941279321047068) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966989007) (lf 7674584199774221926408) (lf 14966989007) (lf 14966989007)) (node (lf 7584161893) (lf 8781695110963702595632) (lf 7584161893) (lf 7584161893))) (node (node (lf 117108525703317) (lf 112160387719244) (lf 117108525703317) (lf 117108525703317)) (node (lf 16174686381) (lf 1117024660526858284) (lf 16174686381) (lf 16174686381)) (node (lf 1761367) (lf 8191102043237306908684) (lf 1761367) (lf 1761367)) (lf 16175194343)) (node (node (lf 15944730714125) (lf 1053954472319729740) (lf 15944730714125) (lf 15944730714125)) (node (lf 6644342851) (lf 8486511192379956658252) (lf 6644342851) (lf 6644342851)) (node (lf 999920078253867210) (lf 7674728322658879438870) (lf 999920078253867210) (lf 999920078253867210)) (lf 2023543))) (node (node (node (lf 11074183301) (lf 3244331) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565667) (lf 1053944577587494970) (lf 125905692565667) (lf 125905692565667)) (node (lf 129207314784459) (lf 1103496271471706186) (lf 129207314784459) (lf 129207314784459)) (node (lf 15369789603) (lf 7231916401692590342182) (lf 15369789603) (lf 15369789603))) (node (node (lf 1140957193) (lf 3408231) (lf 1140957193) (lf 1140957193)) (node (lf 33538124898341) (lf 1117010365801742364) (lf 33538124898341) (lf 33538124898341)) (node (lf 123709085573325) (lf 7674638242969750470664) (lf 123709085573325) (lf 123709085573325)) (node (lf 58830516477995) (lf 8560262142076933308496) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 5838725143) (lf 131951596986480) (lf 5838725143) (lf 5838725143)) (node (lf 134152566751380) (lf 1035947773143072858) (lf 134152566751380) (lf 134152566751380)) (node (lf 135804653068487) (lf 6125012668180596998164) (lf 135804653068487) (lf 135804653068487)) (lf 13577312605488510795824)) (node (node (lf 720662262378037388) (lf 136353804247126) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042086981) (lf 8634058127770183745620) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305051) (lf 6494001596149522546714) (lf 15101305051) (lf 15101305051)) (lf 1007707))) (node (node (node (lf 684626317392527492) (lf 3350935) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1035923583015338118) (lf 136353670168660) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114947084) (lf 8559955857719852957704) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108474179749) (lf 7674755353052736733222) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11879587985) (lf 3506545) (lf 11879587985) (lf 11879587985)) (node (lf 130304007577741) (lf 1053941280394788908) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 8560289124092278980616) (lf 5839167571) (lf 5839167571)) (lf 1941613)) (node (node (lf 119307280490633) (lf 1053936880133685292) (lf 119307280490633) (lf 119307280490633)) (node (lf 94905178124558541550665754) (lf 8412670162993851039802) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136904298930391) (lf 8560262109091584475156) (lf 136904298930391) (lf 136904298930391)) (lf 1085497268139327664)) (node (node (lf 12819112095) (lf 136354743771236) (lf 12819112095) (lf 12819112095)) (node (lf 15369543813) (lf 1117018066275565654) (lf 15369543813) (lf 15369543813)) (node (lf 53332690001951) (lf 7674755346455666966554) (lf 53332690001951) (lf 53332690001951)) (lf 16040845503)))) (node (node (node (node (lf 1138823) (lf 3326221) (lf 1138823) (lf 1138823)) (node (lf 123705863954585) (lf 1080949682677350428) (lf 123705863954585) (lf 123705863954585)) (node (lf 14564335815) (lf 1117021365884239974) (lf 14564335815) (lf 14564335815)) (node (lf 53332689952801) (lf 6272640672762163413028) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 112711552835717) (lf 3473749) (lf 112711552835717) (lf 112711552835717)) (node (lf 401417) (lf 1080990364607578214) (lf 401417) (lf 401417)) (node (lf 8707854109071898083468) (lf 8559982879317617229832) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 127008828350631) (lf 8191264189316566958122) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 46731190509587) (lf 126452897726475) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040452267) (lf 1117012565898772524) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400632900) (lf 6051252709085342334988) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 15906480301)) (node (node (lf 120409073885339) (lf 1026922978950807610) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564847) (lf 8412670172889455689804) (lf 1564847) (lf 1564847)) (node (lf 104576584825608357357895706) (lf 8191102048734865047574) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2023603))) (node (node (node (lf 2483134469) (lf 3195163) (lf 2483134469) (lf 2483134469)) (node (lf 12013838499) (lf 125356406407268) (lf 12013838499) (lf 12013838499)) (node (lf 1044953874094915720) (lf 855775196920397862) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1013431976714698912) (lf 8560145024297365651492) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1695889) (lf 3440993) (lf 1695889) (lf 1695889)) (node (lf 129204361715875) (lf 7822338307344378200092) (lf 129204361715875) (lf 129204361715875)) (node (lf 16040714443) (lf 6272640657369000624136) (lf 16040714443) (lf 16040714443)) (node (lf 136905372803303) (lf 8560262132181328658494) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 99516339626117) (lf 117657945858134) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466419) (lf 954875283268862028) (lf 1466419) (lf 1466419)) (node (lf 52232641470535) (lf 8560054939110678544396) (lf 52232641470535) (lf 52232641470535)) (lf 16040943847)) (node (node (lf 33537319477269) (lf 963886877818667092) (lf 33537319477269) (lf 33537319477269)) (node (lf 14161584323) (lf 8486529206778466173004) (lf 14161584323) (lf 14161584323)) (node (lf 999919527894007962) (lf 8560262110191096102934) (lf 999919527894007962) (lf 999919527894007962)) (lf 2040055))) (node (node (node (lf 73735) (lf 3457325) (lf 73735) (lf 73735)) (node (lf 125905692565637) (lf 963882480644571212) (lf 125905692565637) (lf 125905692565637)) (node (lf 129207314768067) (lf 5682227753418909384712) (lf 129207314768067) (lf 129207314768067)) (node (lf 15772442819) (lf 8191147093527231856678) (lf 15772442819) (lf 15772442819))) (node (node (lf 2214731785) (lf 3539303) (lf 2214731785) (lf 2214731785)) (node (lf 33538393350181) (lf 1117012564825030684) (lf 33538393350181) (lf 33538393350181)) (node (lf 15101206733) (lf 7453340364479616499720) (lf 15101206733) (lf 15101206733)) (lf 109412288167125515646877738)) (node (node (lf 7895918115861830975622) (lf 98966516621340) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 417815) (lf 1026943872423198816) (lf 417815) (lf 417815)) (node (lf 8191327264458147414166) (lf 8559982885914686996500) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 132507192107217)) (node (node (lf 990879889489035404) (lf 1053962168901124186) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11953940561512599404548) (lf 8486511196778003169364) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15101305045) (lf 7674593216869081333786) (lf 15101305045) (lf 15101305045)) (lf 958525))) (node (node (node (lf 352267) (lf 3162439) (lf 352267) (lf 352267)) (node (lf 3288653861) (lf 1035945572240769110) (lf 3288653861) (lf 3288653861)) (node (lf 130306155323595) (lf 6124994647185017716744) (lf 130306155323595) (lf 130306155323595)) (node (lf 9003056068993060733092) (lf 8781559997477323096102) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1812111379) (lf 3473779) (lf 1812111379) (lf 1812111379)) (node (lf 1062946280693907596) (lf 1116994973712465964) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107586627) (lf 7010429357724455305228) (lf 6107586627) (lf 6107586627)) (lf 7315742765)) (node (node (lf 972865490711134356) (lf 136350984929291) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 105015911276715) (lf 1117009268303364154) (lf 105015911276715) (lf 105015911276715)) (node (lf 136903762043033) (lf 7674539171474529533974) (lf 136903762043033) (lf 136903762043033)) (lf 958515)) (node (node (lf 14966579355) (lf 1080990361923141643) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172895966150788) (lf 8412724223781565628506) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101321435) (lf 8560262112390119358490) (lf 15101321435) (lf 15101321435)) (lf 15973728446)))) (node (node (node (node (lf 1204363) (lf 3260687) (lf 1204363) (lf 1204363)) (node (lf 10805813393) (lf 954857689203769388) (lf 10805813393) (lf 10805813393)) (node (lf 15637995657) (lf 909801899371872264) (lf 15637995657) (lf 15637995657)) (node (lf 12986944728738600452128) (lf 7453232293481722200100) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 7527046280383705464964) (lf 3424599) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1400875) (lf 810742501396021276) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 7674566185375712411656) (lf 6376005711) (lf 6376005711)) (node (lf 8781695141208057757862) (lf 8560262121186212380714) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 86321931657363) (lf 94568201674796) (lf 86321931657363) (lf 86321931657363)) (node (lf 1450033) (lf 8855446056262632734764) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 7453205258689818394636) (lf 117112149942421) (lf 117112149942421)) (lf 62129856897103)) (node (node (lf 8043492070650799079562) (lf 1053944576715079738) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819243169) (lf 1117009269511323724) (lf 12819243169) (lf 12819243169)) (node (lf 122610379350219) (lf 7674611229068567592982) (lf 122610379350219) (lf 122610379350219)) (lf 1108019663920054450))) (node (node (node (lf 4630814725) (lf 3490077) (lf 4630814725) (lf 4630814725)) (node (lf 15235080355) (lf 16644472984) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 936839990213214246) (lf 58829979623499) (lf 58829979623499)) (node (lf 6913040483) (lf 8560199067492894195748) (lf 6913040483) (lf 6913040483))) (node (node (lf 1302663) (lf 3539297) (lf 1302663) (lf 1302663)) (node (lf 8633859947400709554314) (lf 1117004868243521564) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 7674593206973476683784) (lf 1712209) (lf 1712209)) (node (lf 16175145189) (lf 8781560015069509140550) (lf 16175145189) (lf 16175145189))) (node (node (lf 6641530511650192507012) (lf 123155503997024) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12550840499) (lf 136353133527116) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151126) (lf 7453367388276404027404) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16040911023)) (node (node (lf 85837127663780156267462668) (lf 136353670029396) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15235342531) (lf 8634112166567665778764) (lf 15235342531) (lf 15235342531)) (node (lf 6241869901) (lf 7231844337501482516506) (lf 6241869901) (lf 6241869901)) (lf 2023639))) (node (node (node (lf 1122439) (lf 3424567) (lf 1122439) (lf 1122439)) (node (lf 1026915284114751620) (lf 136353133297740) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634058123378647646346) (lf 6272523563778688778248) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 59930162520133) (lf 7969849215037097885734) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 5436219409) (lf 3457387) (lf 5436219409) (lf 5436219409)) (node (lf 90673421238057828838834188) (lf 8855446047466539712540) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 123709085556881) (lf 7674755336560062316552) (lf 123709085556881) (lf 123709085556881)) (lf 131407411962059)) (node (node (lf 88520954929301) (lf 136349911932956) (lf 88520954929301) (lf 88520954929301)) (node (lf 974871) (lf 136354878357606) (lf 974871) (lf 974871)) (node (lf 9076798001593970114710) (lf 7305631310497920057364) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 132507057856721)) (node (node (lf 6375612447) (lf 1035951066443415563) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289283) (lf 8486529211176512684116) (lf 117111747289283) (lf 117111747289283)) (node (lf 14832803997) (lf 7453250302382673575962) (lf 14832803997) (lf 14832803997)) (lf 14020074998952721350716))) (node (node (node (lf 1400971) (lf 3162443) (lf 1400971) (lf 1400971)) (node (lf 401447) (lf 1035947771264024666) (lf 401447) (lf 401447)) (node (lf 121509793849485) (lf 7305586267904576503816) (lf 121509793849485) (lf 121509793849485)) (node (lf 65428391796839) (lf 8191327237512327004198) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 82814444134824463330082835) (lf 3449251) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449485359) (lf 8633995055385167888428) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 7231799293808627335180) (lf 14295916739) (lf 14295916739)) (lf 7315693645)) (node (node (lf 1269787) (lf 128654941151338) (lf 1269787) (lf 1269787)) (node (lf 104466155454618) (lf 1117012566838296634) (lf 104466155454618) (lf 104466155454618)) (node (lf 136903762026649) (lf 7010501420816051503126) (lf 136903762026649) (lf 136903762026649)) (lf 1007715)) (node (node (lf 8191210140627843104918) (lf 1080992562758418538) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12027736550504854511622) (lf 1117018066544001114) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15101321375) (lf 7674593220167616217120) (lf 15101321375) (lf 15101321375)) (lf 3227907))))))
set_option maxRecDepth 524288 in
private def p29825 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1647288e4905fa01dc7e681711ce20a6473a8f11083e02b4734881d0a6a3f4a80fc31d1f9d3c4602f849901960c7473b84a109523c4280ec7130fcd3ffe03080411f613e8e63681af18c5057e0f6806102be3e8a457c8af1ffe3334728501b8cae00aa42bc8ed10ad406641b82069fff22bc6668ffea02b192c3754fff915e404a772c0e300f6027404d8ee504593a8603081ed02ca0552457c8af1d411f0e2b987bb0f8522be7fb83a090a7214c0d581a919f5214e68f81af1ac1205603b83690556214c4578815120600040434ff780c207b40b28ffe920701dc0f18369202a061a41bc07710922114472890310a220dc7fb4ea1a022397413f8ea0a02f129c788ce6f083639a2316c62d1e213f36020805f1f991036032840ca02b20ec1554fdd8e521fda41dcfdd1075404e14b8cbc999b09fc1428ccca0230d641ad8d90910b21bc4424f3f808a3cfa037c04300dd403e4068835920220d2806c07d03ee3f02805c1ed01954026205855a9de301fc778481f903e02b2803c5830c7540160f683a4a00703cc25680ca9f8303cc25780ca81173f04045500189c618ea7ffc15500223ec2037c16100dd20a647288289ffb21e4440c90311013fee03f830b01951176040845c86630cc40654fb5815a3ed40a84ff981ca3fe2230c08108c13fe6031830d01953fde1558007030d223626d80ca90333fdc23044cb815a2064480888d09953fde00e80ca9feb13840654ff3903202b27f8c201074d23ce48488f30f113fbe11a82fa80d3015c0344fed908a081a7f5c057006601a2436c8e510d93e661758765066908360568f9904193eae1d5849d0ffb002c0568fab0ff93eb603f8fac90eb23f443a4fe9846a0bda7e0cfc101593f9e11a825a9037206c0564f05815a132478288189fcb0c443b34fe3901620427f0c5bb09e6179c2ca4f9380c63e4a152c0770549218e48488629fbf20bc4234fdd91ca21427edc853115e20527e4c07b01ca0bac7e44fd9843a07427ebc20107493f56186826c9fa720bc0a84fb9816602fc7dc4f93861a3e4a452c9091149224e48488929fa3088c1d34f97875220960718f969013209448188089f6303a47d84fcf8962032a7dfc0e11f7d213615380ad1f562132425c90110953f36070806e901723f4405486192262182407c903101d3bce3c487df1de623c27e5c6631f3b1e247ce88c09f93012c04d4fc7920621327e2c22307513f0e0ec81ab015a02247e0c819120220327dfc07b0082026a7dec81d01593eee05683fd103a21ee47e887a9f73010c0374fb7810212ac065482f91fa20ba7dac82f11fa20727cbc07b038e3e5a415c90110553ece472883a9f6305940374faf80be01ba7d6c235058921de48088769f57240c40d4fa989323e9e1038fa5815a3e667cc8842834301f40d04fa3820205527d0c207023221147cfc90310493e7648988f084c701fc1314f1d81023c7246dc90911b53e6e06e820684c70c54160425d84ba004c13141a580fa04240d24f99920220627cbc04901353e5603183191f2708cc13648eb8e9a201640288ea9f2303ac19a4f8f80fa06927c6c72f0fe51f1e3d583e50bba14922b4c7ab0ad21f1a7c5c23d047e1e7a7a6c5e11e993e263db8f878f4e15ec3e34f858f4e15ec35d87c29f0708041d44f81830606ea7bfc06d02f53de63ef861f1ef2241a7becf1f00553dee30e87a509de22dc44a851890b7244c42d4f79921222d27bbc7ab09f615ac2ef812f0a4d3dd63d5833f026a0d3a7b9c7bb0ae63dc63d387c691eb23d43c44f6f89c21daa44ac8ff1129228e451891310793db63db87f29ed703c41d44f698f4e1adc3dc87c49ecf22ac45e88689ecb22447b1c91311453d863d386c30f853d7e111863a9ebb16543c488a711fe23d27adc53d1122226e489889a9eb30dfc1c08345057d3d5e7a8879e9eab0e9c7a9c3330656032a7a8c025004e196a7a7c243062e0afa7a6c21f0122074a7a5c78d1df53d2618a82bc89f313c427c83d5001621cc48087fa9e8f1c242e9844f09193d163d486730fca14927a1c37f070601fc11a8315057d150e25c85429e830e541bf4f3f80be03ac0374f3d8bae08b40f783a29e770d2c082813e8abb0eec2ae45438a863c3a79cc08109660eec230434d8f5a0d3279bc15f1e6b040409f4f33827e00941304f31897207ec2a8860e9e5f02dc063822c9e5b3c3c794855a906323944184f2b867e0d32794c7bf1e1d3c9e05e80c300553c9637c8f238f46199c790c7df118a23fc4854f1f846e08e43cf4f1d896a118278dc0650f861ee43dd840c9e331d9c3b783111e2f12f40654f15820e1432789c5d909253c462578f0f83e2183a786c7b90f911f2e2c087ca9e171c5c3f34f098f4e1f2a783c7a70f6e1f1a782c9011119157604084b308b1155e2ae87950aad189e0f8822d0c4e1f9a781c5050a0e1e743c7834d1e030964128802a9dff1c5c77ec78f1df717843f34ef98b7e1f3c21f86f51def164c77ac7df11463bce48989049de30c5c1604eef84760af2776c7cf0dea10fc36a48c39212230a775c2db1dd31f7c42b88ed12193b9e3c78ee58e2e3b8e2ec87e69dc31f3c2df843f0b313b7e2dd85949dbb134c27280ca9db71e643ca86a10d360c6c1364ed989fe1404015427584760c4c13a4ed78b761f3c2f384f30b253b5637d85c508d9) (ReplayFast.packedGroup 6 0x37540558dfd03b206ac6b380f71ace00d40688fa0806f034401b43b986060da470240ab9a5a392476a8d67015605c61cf8e5c815706bc01a80f706d2078c0c383b9107100ee0568dd500ea392461d8fcd007637f40ec81710be2387c11782931cea10bc20f842d084e39c47348e6f1cca017406e8619075600fc0558209108e1ffc07b80f91ace05846c84171815a3754724803b1bfa03ac0208fcd1cba0c0c1b48e2f1c0a0374737842b085a39d41498e1f05d6027c26c8487066a3c2418883810dd22e3a01dc0ad00823f346ea80751c923b547a781711ace364473880f703c200ec70f8485843a3f2201dc059045e0a4c01d8e75083e109c73484851cc934e61c980ca90df0bb4375879b0472192c1a78260806f00dc16888339026021a416c30f03fa3f022f8c041061e03ac7e482a985d60cd404f870f1df502ae03d830f03b203ac02f8075034e06a47df8fc91ace0b1c70f816102de08bc6c88e7101f234e405583051cee0aa4739853383fa3c5a154c0f903b214cc30a8151105a20cc7e3886f0552060c2f84d3980b20a9c4278fc7105e206c0a884990a6634e40654ea982820524082834c9d4f19443754ea58ace13ec3e34e8983b201d402c8fa69c5f06a46b38161202138160ec90189a7307f473940ad815a394469c8ccc9bc704040ae4da183f2018480f4d39815a394474482310602016c6f18da11c0a0a1c755842d1d4e03740ec8075083e10bc7528ea9093a186440d887f1f8e210c1538209058e069c0d58fbf1a7136860568e5104f238bc0228f4f06ba368278bc31d1e2d02b613f80ac89f300e4235849d09f13cce1688f329a8311ac0444801884e107c69f8fab1a81046e28a811a815b37540568e48890b14d41d58151106220020e6c0e7039a121404e502f90c223ea816cf1f04bd3f7e30a853304123f7c0a8502b9086081a08dc3ab023620a6414880087670ecc2065029885a351a813c0250022409a41dc18710760aaa813c10b069e096a812cecb0d0a3aea811c3ab07f912b6256840ca043121c04f50178f7e1fc2809c1f9200704040aa4ff389c61dba7f0c4d90edd0bf638487e6815b0e8c0568dfd05fa404a450c53d114223c2407cf630b250bf614c8e75085a39bc06d81d905fa01dc7f08d2d0356081c422880f1f8e0b34001c08700060a9a7f0c07b01c2034c217841f1ce239a430c805d04193f6e0ec881390263f5642482069f873d8c2f485928907039c241809e9e7b1c2c17b4f33806e08bc0438fdb054d3c6e1638f119f7e209e04f85e103a1034e78881fd1ce6127c80b40ad815a34b416680d320263b546b381af01ee00d404388110773209c08c43b787720edc3cf40ad815a404a772c7bf0bf61fc2056c04105323d3c73a8d91085a02b406f8e6e9dbf0bc43f34ed581d205ac489c0431f5d24460d78904921f241c45d861a921b2224483490b808a3eba484c049038e3b92482c0f7120520561818814811701cc04544f981a23f0a27bc4f709f1240e181890292031e9c78d48ff8bbe3cf247ec04f1e6523d603290028f971e9c3e546d58f9a1b5236bc7cd0dad1b4e3e686d28da31f34368459b8f9e166a2cbc7cf0b2d164e3e785928ccb1e8c332418780ea061a154c07705510a9e03b82a6831301d40c443fd80ba0ff2043c073010d110e03c844287f701741fd43ff80ba0ffa0c5c0750315054602c8150888301e4220408980e60222476c4c51da914763d2851c8a371e9428d45198f4a1462155c07705550db63e8836c8b331f3c2cc45958f9e1652472c7cf1dbd0dd63e8837486e71f441b943718fa20dc21b7c7d106dd145e3d285168ccf1e8c33346618f461982331c7a30cc51f0e3d387c280df018403748df91fe23d2468c8ff11a1227e47f889e90bf23fc42f48c591fe231245ec90912091ffe47e87fe904f23f4413487f92023fca3fdc9010ff521c6480887e90d721c4435485990e22162420c871108103fe45e80fe917722f445d48ab917a22aa450c8bd1141226645e8898911322f4444483f917a20fa46cc8ed11bd234e47688d2910f23b444348c791da231a401c9131005233648988d89163244c466486f90de22c2447c86f111d212647288488fbf24443ef4907921e1f7a482c9070fbd23ee48287de91f324343ef48f792161f7a3c4c8fb0f1123c647c8788904323dc3c4480391e21e2207fc82101fd002e401800a9003200400547ff8ffe002a3fdc7fb00153f4e18a8729072a0b127d8c0631fa93e163e78fe09e9f017c7d84f498f723e122b4c7bb0ad13cee03f8f4e9e5701fc7a445438c56150a786c7a71e193bbe0278f3a88b3020422c40a380f6028a04fc07b013d19d63d4867486a31eb41a8426d80c609b222dc08108b5117e040845e84e3018c138426f80c609ba139c06304e50b1603f82c4857b01fc15e42bf80fe0afa160c07f058122be03f8eee858701fc16145278f56149a0aac06102a9056e030815a82bb01840ae409d80f6027204dc07b0135028603d80a082b301840ac415780c2055a339c7a90ce519ee3d4867a8cef1ea433b46798f5219e2296c7ab0a5914a63d585288a4b1eac292452b8f5614aa1a7c7ad069d0d4e3d683528f8b1e9c3e247c98f4e1f220cfc07d033d067603e819c834701f40d1481d8f5a3caa13ac06304e902b645781ef01c201ec6ea80f903c2)) (q (ReplayFast.packedGroup 6 0xeac408881710f621d444783fb07aa158c264475b835e06ac6b58ed51c050c1e7cf8fec83c702b40008ccb01d6377c03a800300b63a3418381e3050e09e474c8e2b084e10b40228e8f1d26107c2178e911d2a0eac24e8fbd10f60fec1fe83610a6219f43448d9d1d2e3a6c03784bd06221d6c3a0886f0669203625c840c900301840fc80ca89f31efc2fd87f4898300bc23580691fc60222000c00107730a1400142d59a4624446b142079a0224446a5408783f60552003c7090dd5000600180ad0002001c6178c9501d6021c6ba828704f201bc6f98dcb1aaa109c21680450be237ac6f7842f083e3d3c688803908d637c46f68dc3036a022428a83ab102221d41ea411b8e721fc2043c087185e0c0403b805b073e370c14382791be6372c213842d0be237ac6f7841f085e34442358ded1be2127430c8f04810f076c041c39f1b85001e00380eb01ca03bc0798c63193a337c0d581d9060201dc02d8207108621fc250849f19ca1fbc6704007861e0c04118807700b6001c1ae8c8100c207e41cf8c9d03b209e41438cad19c6021c63181ab040e01dc42288431f8e020c43f408780f63f2406581a71f51020e15382c7066a1d6c3b28ce50942337a003c30f060208c403b805b000e020c1cf82d503f20ee4799806f039e021c0ec8d611bf603dc01a82871e7e384c0b48427083e383c704811b1c15021e1808f3300be08c402d8087008a13048158077109621fc1538499058e032c19a802112ba097c382901489830c04118807700b6358407b8035050e384c213842d083e38247068fab1c15021e180807700b637ec6b18287006a38fc4098087058e0cd43ad87651c8238ec10384a11f490ee6041806f10a50b561cf805b060201dc1ae8d7b050e36d4213842d083e36b46d984f91b6108263258672800f0c04118807700b60e7c10480071a3e07640378cfb01ee0a1c6a38427085a34fc6a1803d10010aae38282a98e521ba2003c1f900be0c3c180823100ee016c03d80cb0932061c0ec8007103e069c7ea420984120d74680420986ba309c2f880fc8317314413c85f11c79061e61985f102df09e46fd40fd84f2360a003c05f00ee01ec7df80cb058e1264426400180060c04118807700b602b407e80eb01ca03bc0798c9519ae3274631818719be0da40d5883710760aac003820900023f1c406881b0982022207ec00301fa0d646f440fd80060c04118807700b602b40b782a9030e208c1dc8c1f1846335c64e83691206205400388370556000407e82d305aa203410488511f8e02242e28fb3103623ec7e1818a8773061c1dc8e07105e01bc6b6803510260a1c0448eb5084e10b4758846b1d650ee61808f33046224441b0883910da058479f83b91bf5208e04181ab10a63274703836100de35ea154c23101a60aa466b891110450aa61808f33055238d4022883492030c443ad8334855308c448883610552059479f8ed51ac5034e04181af1202335c0698fa292030d6476a8d6c85533b546a5416f80060c04118807700b602b4154816f030e240466b8c63193a0da41b0807b106e0aac640820910a23f1c03086111f66206c0c584990b1617a467081fb1e62032c66d831109523392480c9011a7a0ee468f49018006359c03781871202381c0208301046236947ea88509b4b3c6c1534d67920220ba61dc42f02ed2406118890306c203dc41c806f10db0ee46b04839877235ea0b7c2a9000608c40b78cd7120603dc411c0d318d905be1548003046205bc69e890306c203dc680806f19f505be1548003008205bc41c882282df0104154800302de20e60e3838f871e20d67a7882e871f08c4481836101ee3d3c6a542a980060c0411882a9030e20d466b836905562144436838e906b0d6470381a91ada01bc41742a98552069c0018301046201dc02d882319ae318c1b481e300f60aac7e3881b06c2126464080612015208e0018301046201dc02d805f104634f41b481e305563f1c40d8361093234040f6816501960e044954823860208c403b805b1f7e0b1c1538fc7104520be1ae8da49047010403d805f1f9a3d3c10a80cb0932206c0f181e11b490aa60d3816f0005061e0f181d91c0d05be056832702de0d6469e416f9f923efc01dc2791959000e0568dd5000632f401d8d2d02de0aa46fe81d9030e033c0178207108e202c03442a9815a0e7c0b7418783560e7c6fe4171860a3ef20b7c003197a00ec69680cf005e39246ea8e5d02de001c403806882df375401d8d2d035637f40d78d671cba034e0af90108077000c65e8c3b015a039401d830f0522387c7e4804b055102ae38787e68077375472480ab1bfa397401d8003197a035c1dc40ab807602b40018cbd1c92375405581c71ace00c40b880f7000e208c08c403b815a000c65e81a7007502ae0018cbd015a00ee7e482911c3d00de2ee87e6800f0da41818835109600dc00382aa806f0da40f18186800739246ea80ad007634b40558dfd03b206ac06883b91cba00dc70f8f3f107205840b78d911ce203e47ef8e7300060c143f78e768007034407581d903560ee472e830f006e387c79f81611b2203e40b78e711fb6011400182c7066a081c4238e89105e126406981510042008c29a825f04b639a435f812d12022582001c087000600e44278e65105e10540a885351cd120e6056803b1a5a) (ReplayFast.packedGroup 6 0x113c1b889d510d222ac2cb437590da0dd42dc85c318610dd64368c2d111621b4425807500f201dc2ce88e311c221ac44488ab0eee27542cb85990bca1e1c3fa838b06e91dde03c80730ba217542e989b912b626b41c4885308de11c44b689f7097e0f3c1978c210edd1676445877713ea212c03a807900ee1b5436b871b0c7a1e143f887f30bca0e2c2ce89d50b2e22b4435837586ea24122cec7e300ea01e403b85d50b3a16842cf895b0f3e377c1c383771331222e3bb89f50f9a212c03c8077185e222c6288c4f11f5314603a807900ee1e943b9877513721b5c2e888e113aa22ac2cc4c2f90da30bc3bb89f50f9a212c03c80770fbe23ec4358c4f919a1b5438d87f3189701d403b838b06e224123bbc777186721b46164c31815a26e2617c7a10fcd30b63f38c278f5a25f2611c3711331308635f89e68eef212c03a80790eee26641ca87f50fe6179439489f71842256c60f8c2313aa174c2d0859f135a30c4616890d10a5308e03a80790f9e165c45488ab110e241c42987a5135a17744dc4c2180ea01e42ef85d50bc226e44ea89ad105e214c44388a8983f0e244b6897d056a27ee19f837c8eef21b403a807900e61ddc1c2838712da256c2ef85d50bc226e44ea89ad105e22a4443885308de27dc25f872912bb0cbc3b547778fa2212c03a807900ee222c1b8837307161ddc3fa87f311f223ec2f28729110e3d8c2cb89f713aa214c447c5d31359222e03a807910d221ac45587df0f4a1dd44dc85990ba22752436c84b00f201cc377888f10da27dc41d870f0e1a1c1438888e1119a26b44f389f5111211c43d187cd079e26e444588fa922315ec7b0488b92da0e141c4899912b625f419f839502761fcc1be8351062e08d415f486d911e1bbc425886d1116214c4d687090e2627d447a89e690a701e4039885291171bbc03c8077110e222c4f387150e0e25b44fa87cd0daa1b5c38d87730fe623e41c28905872a2662445c88b10b22224377807300ee1e8c47a89f50e1625b4481890705be1f441228999103a25f2481c70b12da0e144cc897d067e0e543f986db06f923d603c8077107121b63a1888f0dde212c03c807311c22364444886d0dde1c5c384871312da27d44f387cd0f4623e41c2899912fa0cfc1ca87f50fe60df418b84bd0e81223e377807900e601dc3ee85c50b8e170c4d6895b13721c5c384871312da27d44f386410dae238c42c82df048a25f409d835290db26b4429c4c508dd21463f6837e909b3f5c0de484b8f6e27ea424c07500f201dc3f887f30bca17dc2fd838b072a27544e4899909e60ce41ba8f670b3520de03c80770e361ca441b483b80f201dc386870513ce27d441cc6410dad20de36a89f4906b0e5c25b8740905f13c42cc482780f6038c06548238022096a40fc5e11e9a032c03d81d29037174c2da48178d16234c4104815809a0272409c7ad0f520982408c6510dc91d6e2ed81d68cb7010404e460186221d7425887408be718042f8c5030b5d13260f981090339121638b84948857183c1ffc7bf0fe50ee62c18638871f140c2e785f30b5d0b560aa815d0a8a05f2105c10303d607040ce420784ba097c0f1c341069d072e1ae8db283171c1c80a4187833a068408885ae82df196480d40fd8cb61e7a069c5dd015b1eac3f340a98bbe1f9a052c40d0869020e3f78554807717ec3194003877e0ef43cf4001815a000c00080cd0076020c66580d701b2033c7018e931a6a312c13d8e2b1f92012c0e580d2810700ec00080cd000602b40418e0301a234d405280dd1d26034469a8c4b019a01040c340a5871e09e471540838076000400180831a6a03547498287085a3a62041c0ad000600ec13c8fcd090a38aa01dc3b90002000c056803b192a0d646f480a51a22034404140a586b205bc6f4403b8002000c056803b014a062c07e8ed50151062e052816f18420124066839f193a037466f8187839a034e06987e682df0e7c0f1842d04f20a1c62985f11c7d034e1779020814b029406980fd98c603441cf8c9c81a70e7c054c0a901a60344143902881a70a1c2168e12815302a406880dd1a8502a668f80d51c19029618780cd014a0e7c64e80dd19be09e41438cad1f32338a053c8df114e164a052c07b061e08c405480a5014e033402f839f030e3f3406e816f02ee07e40f1882d071e23d407e842d0316034c16380f703520a9c427885110f63ecc42481890416179c30a8ebb204a0ffa0f1c18701ba313c13c85f11c7505be215842f050e3b1a07ec0411e2100ee0f1803b0006000407e82071c0e03740b74207819a01bc80841e38076000c76a80fd86b2335a01dc0030462000406680ad0076081c07e82d506b2078c1c7c0411f920bac41342d585aa03dc4818d3d01a2381a16acd6101a233ea07ec003046202b4000803b040e0b5407e81651e7e034c07b890303c709e471a40fd83c603f406a816f9d660a1c0b742d580820e3a103ccd7120a31b20b7c42d1d6903f61188361040d00ee0d3803b10a63f2406981a902dd034e13c8d628077069c11880d301fa00ec6318d3d1e9e09e402282d480773f247ff803a81fb078c7e4882f06c203f20f1cd3d06c23402044c7330fe100061dc80011bbe312c00180ad1996078c14382791d3238ac213842d0be23a3c749841f085e34d401c846b1d223a543ad8089093a))) (q (q (ReplayFast.packedGroup 6 0x1e0c28b494989fa14aa48bc25506a1241635f867292070cfc1a8488b867e0d3a36ac8fb119a1b52436c3eb109b13ec294484b87d614b2424c8f911b21b5a420c4fb0a4d20ee2bc8524906f1eb43f348278c961b923d0c22307491e1e2e9844f0b5d1e162ea86248eef20fc48347578aea156236dc8b50c3518960cb85b08b5b0fac7a2459b8c9e00aa274c8950a310dd609c852a86e3193c326802a866313f42d7415786ea277c0ab88ab066227542fb85cf0c4a1b6c1b889f50f9a13a44fb87850eed13a61b889f50db60dd44ef833113aa173c2fb859b0b590dc636d862506ea277c19889d50b9e17dc0ab88ad10d601d403b875709d23f7439485b107161fc41b8879313320dec37347578db60dd44ef833113aa173c3f3837513be0cc44ea85cf0bee1e3c44585ae8db718940ab88ad10d622a442b807300ee1bbc36d89f50e1625b416e831f18960e8a36dc1571152236441d86ef06ea277c19889d50b9e17dc03c80770daa1c6c44587f10f2a16ba312c37513be0cc44ea85cf0bee055c45488d90db620ec4fb888b0b5e1e543f889030e3618944fa46db86ea277c19889d50b9e30b2198c33106ea277c425884886630cc44fb87cf02ae22a446c8f6306ea277c38d862513ea1e1c4d686fb0b7e1b6c2ed85d712b626e43d288fb070e26641ca8c1e8db7055c45488d9066227dc38d862513ea1d5c61689030db61c2c3cb87eb06fa25b41c289988eaf1e1c4d685bf02ae0cc44fb86fb0f9e22ac3bb87570e1625b23c3c37513be17643848c2c8eef21343f387a1120d1d5e0ab88ad10d62104454885706ea277c03a807300ee0b7418f8c4b0742080411181bd12b5189603c80770de21b52198c157115223641ba89df0c4a1ca43bb89f5135a17642cd432986520cc2312c75702ae22a446c883b0c4a16741ba884913bd18961ba89df0bfa17fc0ab88a911b220ec48b80710c4a3d4c3b5475782ae22a446c837513be1d5c2ec89ad120a1dde03b871b0e523bb44fa475782ae22a446c883b0b5a1ca42cd89f48b5b1fc42cec78b0fcd166e0ab88a911b220ec41b86f30eed13a60ab88a911b220ec110c78f0fcd055e1ba89df122e01c403a80790b3a166c436822109da1e543f887350e661ca44fa815713aa166477085c1135a256c26e82130c6d055e436837513be166c11087950fe21ca439987350fea167448b807100ea01e403980770a12140c285840d139213a42d9845b09ba18dc0f788270196345468782270a76055c67e44e98a161e543f887330e6a1fd42d681f5184e032c0ce84e906f618dc4138d34844321b41ba89df0b36167448b807100ea01e411089b90eae256c41789d50b621e1c0c88c270fed20be2de882e8f0f0e2c3ab895b10da0dd44ef859b0b3a245c038807500ee16c40cb81911332309c3f8878b0f0e25241b84c278e6a1ccc065821309d218da4bec73501951d5e1ba89df0b3a166c4368c270f0e30c41ba89df0b3a1f9a110c86d06ea277c2cd859d0f561e1c619886d06ea277c2cd87ab0f0e25f43f887330e6a167448b8071042618dc3ab87e68427088410980ca8f0f21b41ba89df0b3616743ee87e70f0e1c444ea896d0b620e141c48999032e256a4bec7970f5621b41ba89df0b3616744be8c3392b61f9c618c07500f201cc377870f107626b447188e10b9a2104444846f037a12fc100863692fb1eac03980770fce1bbc388883b12da238c42c82df048a25f4617c13b06a125261ba89df0b3a21b443388d90fce20ee377883a90db25241ba89df0b3a166c3c28c2f13aa21b44d685c913721eac27e85af10961f9c36c87f090db113c43685ae985f16fc2de89ad13721c24056459b80ea01e42f285f70bf627544e484f30b351e163ec87dd109627d403c80770fea1fc438d86d50f0a238a611c31d0e81308619c837292930dd44ef859d0f0e27542fb888b0b6616bc3c787950fea1fc418e8c210e8212c43198583129130860fa831d06ea277c48b807100f201cc03b873901961f9c36d8d3501ce209c31b488b86ea277c2fb888b10961fc436c8c2c93cf1e9c3f3488b920a12dc445490590961fc2445c741063a212c3fa486d8f1e0bf2426c6f90eed20f62bc86328f0f0dd44ef859d00ea01e441785970b3226e42f284ed09e627243df85650aaa18cc2d0c40f0a49167603a80790b72173c2eb884c86eb01d403c83750fb230cc2d088691156222c1ba87d91866168443488ab10da256c3ed8073107e01d40de82010f0e279c41e8395133216744b6888f865e0ea2436c07500f2177c2ea884c8b431e1c4f38c3306ea1f6c436884b00ea01dc2d0895b0bc226b437d86f50e0627dc4fa896d0c961ca43f986e707160ad4611488b93ee1bec4d685d30bba21364ea882f137120f661983750fb2212c03a80790fea1fcc2f287290b2e27d44ea86f5111d168661983750fb21f6c425891700ea01e4039807718961fd43f985e5097a213441e8f630b2e27542e985a10b3e18244d68ddf1a221bec3818317104e27dc4b68853865e0e9a426c7d90fb601d4039884c8f0f30cc1ba87d90fb6212c03a80790dfe1bcc37c89ad13ea27dc2e985dd0e5227544dc87f3105e22b43c2c86b189516761ba87d90fb621b4425807500f201dc38186f70dfa26b44fa89f70c961ca437287f10b3a1fca3bbc9e70f521f9a2cec5e50716) (ReplayFast.packedGroup 6 0xebe040807b09ba124a180c6410cc50b86040807d0bee16ca132c5db0446074a0dfc08100fe1bdc38089aa837b10fc2c941bb89e214620b3c08100fa17440b341b98c820a840b4c43f0dad059e27e85b481ff10fc6ef408385423732038c0b91c0a059c2a2801f02ba37f43df87d102aa380c4b089dd070e0ce42e0818306de21a443588ab00e21dc43bd87b30b2a27f42f287f10e6e1cbc5018a070de21f7a038ce050a8a059c05c801f02ba05547018961070e0ce46fe89dd03060dbc434883f10ce215c432885f118a17040a5808100f6003c03f807d06c601c40df8d11037a342c08a820107520c7c0418d0701fe25e44378a03050e1b2c3678663131609544f940ff810201fc17082a10e02280c0c589f2810704541228353131501c670280b9003e05740aa8e030672052c2a2816712c20e1c0dc8dfd13ba060c1b7886510be0d8c434883f0b8201c40dd80b9003e05740aa8e03131604541a7879d0172007c0ae81551c0601f4143827f050a020c1d48ea11921020e08a807d073e32346e38169084e37142948dbf0a2a2702038ce050172007c0ae81551c060ce40a5854502ce25841c381b91bfa27740c1836f10ca217c1b1807d036a01c44c5828518ce05a413287bf00fa0d3c3ce879b050e09a46ab89fd083e020c352407181a2059c05c801f02ba05547018961036a381419c814b0a8a0e1c6fe89dd03060dbc432885f06c621a4455889510d6170448c87d1010201c403f807d02c2152460e8c8f192a0c04118898b026a2704278851b0f1203fc2ca83af0072077c25287fc8a93059c4b08e050672052c2a283870172007c0ae8dfd13ba060c1b7886510be0a141b141b9803e02e40aa815d1c0625841c383390a920dbc432886910be22ac708807b00fa343400f80b902ba052c67b8d511d4206e4649828506c61dec3d78dfd0fea27742f285948a93007c05c815d030637f44ee45458716007c05c815d11d615142a487f491d7381405c801f02ba055471f8e3d02ce39040c183870b820e2c3e8808100f601fc4e483390f7e13e43f9871b11d6384c5038e6512f21bf461582a114061cdc4fe8d1303161c244f984930f461aa425f8e7391f220143a54d13940e279405e80af00f601f44da84eb1a2530ae3e8807f00fa0dcc615902e9ccb281c4f280bd015e020403e8e65140639c438b89b509d610fc2628dee9ce301ec007807f00421f9c40982f89ccb020403f870b0dd61e343f34e138e360ce405d807b00fe00847c6872904de27f450186431c2638ec4bc8e5d8e220bda71dc6f705420dcc3698e2b91b2219a709c07f00fa1d641978e2a91d702e400f815d02aa272470287bf07161fd42a687f31c7e38f40b38e41030602ec03f802100fa1f941d188eb1c263e3413789fd1c5739741348dcc9c2702e400f815d13921efc1c587f30fea153471d88eb803e02e40aa838b07460c7c70887e50e36057470287bf02ce39041c38e3f1c7a17043e8808100f6003c03f82f91c2638ac4378a0713e6346c35787a311d623e272ec0bb015e25e419a82a10552280a720ce0312c138fe00f80b91bfa057271ece0313b9344e26280851a2538ee05d80af066a0e8a71ac8f91c5f231c3304e2b8fca01fc03d82f90fc602f405d8081003e00840c582550e820d24324879e98671ad46194e138fca01ec03f832f05ed37ce3e883851be526ae4d7818b135537f6040807d0a06180c2db42a9810201fc154496f9bfa27fc37e896e9bfb1bc437b89709b7b1f446f94d5d8042097a68dcd1b0df21bcc4ff4d1b93d21bc44f54cf780f601f46de8cf71aba06bc68d4dbd9bfa36f2708c15f0749383e10e83a482cf007c05c8155043a007c05c815502ce057403d807d039e04b44e4898a9c1701ec03e821d039d059e03d807d02c6059c0e74e09817602bc19a4e07900a23e2274c4e911ed27564ea85168eff230c45e877f0cc5381605c801f02ba05544d38e038f7615dc7b84dfd9aa206d46864cf7835206ac67b4df1861a37c26fdc04d013d1de63bc87830a7937ce37b82a111f621841b642418482090c3cf4df1846609ba6f6c0f309d534f607c8d3c9bd737ac76486171c1d37ae30986191c2137a60fa837b0339372e0f780ca9b8703bc6dac1f1019536ce18582e31b6308d415e4dad9b5a334c1428e58921703a44854dad853209fc14b8cc49b4b1be46654d6b80c235aa312c5030c49365632086649b073554065807d070535ee376870908b135b6442800a9ad701942ab4d6789761fc26b1c04f0289358645d89069aab01fc18a80ca9a971c243734d478baa075269fc487013e1c442754d3d80b23ed269ac0530055348e19687171a3f024c17b4d1583e604240ae4d0185de33ee072809e85e30bc40e3835099cb178404c81d699c72d8c3578b5c99bf337c1d44ce18b0e3c2266fc82d0c75336e3ee85631ef5335e1ad8d94999718fc3314cad89de158c28c4c9d91622302636c63f1f95318e096834e98a704d41a74c518bae1f9a627c5d70a49312e28185b08293040c0ce4143829200440a14c3387ce19ca618c4fd0f8d30b627e8524984f1c143f34c1f918a23724fbc8f9100a1d4a4fac0e7013d277e3cd867893ab226448349c98f763dc24dcc5bb0c3926b62e884fd0a4d26662ee899891eb1bcc47a499987ca14aa4b6c33f0705256e44988c30cc2)) (q (ReplayFast.packedGroup 6 0x3a0c40b87ef0e3a280c38586e88d97000436786a70d961dec3e28959940e1ab44fe477b80021b3c3bd87b7140d1dee36586ad0f6e27f2365c0010d9e1dec3dc86cb140d1dee35380010d9e1f1450386a70f8a0004365c6af13e6163649b898a85c324ac4bd80010d9e26842c6877b022a04d44c78937132e1be435789a705c2380c4ca8991195a225c46388050d9609146d2899b12a31ee435d87c48d9701ec03f82f305f20c7c38b86cb0ea524de03d807f0e2a095417c477b869e1e5c4a889a68b1b24dc4ca826512b217042e5877a800300042c689a6926f170c2dd877b931e059c4c9458d800235443db87c50d861aec4cd8963017a02ec057808100fe268419a858d064609a4728818b1c8e267c3a0858f8d9a396a2c6c9971342258c05d80af001e008419a825f064609241348e18894b0d6c70d43af913614fa170cf070b0a24aa0dfc229074900060008c93000209944bc8961037e17641d782e113b90ebe4bc83af140e1bf41c2826512c20ce40c185c10b1a1294501458d8bb21dea0e5c4d71e2506fe03880bb010201ec03f802100fa26d404281bf0542280c3c489dd03063074434826e837f01ec03f807d1a16060c3c489dc80030ce4038808100fe072c4bc89e50002059c4ee85bb0b1a26d40df8a03054210fc6ce8c49135506fe0e58339000216340b389dd12f201ec03e858f12c2177c0df458f83060aa4689458d93ca020403d85dd0b1a280c38483e5092916360b389dd0b7625e437b82a10bba059c4ee838500f601f4615818312c206fe0ea813b131500060e58979070a279419c87d113821e942e18001037e163450386fd11f223642c78a03054237cc1c5886513fa1ef43f9871b0da618f432089f30e2630ca48fc6b50ce521963d986431de5163e040807f0e121bac31e86511de61ecc4fe458d8396270400089e50b8625e4040807b0e1e136424985d30bc227744b081831392217a234c7bd1f1906fe040807d09da13c440d89dc8003072c03880bd017602bc010800109d606fc35c86bf04de11a20dfc1cb12f2000405e80af09d60aa450182a1037e26d44f289c10b861e941c283390fa2163c2c68865063e3baa432c7690e1a0e8c4f9838b079e19041b68665118a21922c6c2a1070a1f4438d875d0b1a0b7c042896107460e2c3f7836d1a06219c4ee88d91dd9163e2c7885f8552280a2c7c9b5138225e4038807b0046003c03f82a10b1e1c343b189f307ee0f3c74382d91a65163e12280bb004209b42348675107e262a000c071039625e40df89c1070a27943e8808100fe35440008a0708d2062c35f870d14061dbc150831f0b1a217c14982da8b1b170c3d28ee888d326d44e089790046003c01089f307ee097c1e782490b1900064da89c10b861e94040807b0046003c03f807d098a163c5018001031627cc1fb83cf08d1163e19c82a11be60d6c6cf41cb9ee6072a234c46906ba399a2c6cd8106ba38720e5c91f039633f42c687a70fa2259c4e289b7070a24dc49d85c30f4a01ec03e858f192a13c410089c30baa074a49dc5611e0d24de3778efb037d163e2e187a500f601f464a8907040222640e781150a31163603d807d0bbe15a40e9821d126d072e2f281cb0f6e340c67b41cb8f6e33dc6a88071017a02bc03f858f0b7217842c6875509d625bc49d81cb12d2274c4ec89a9054213146cf835d1c95072e05e80af09d602044d7896b12e22594262843f039639ba4d7c339010201fc15089af1b3a0d7472449af85420e142c88c2a927702f405784eb010201fc03e89e113ae00044ff89af0b2213146bb835d1bad1d563db86c30f8906e637a81b88d2709a440b458d8b1e17843f2891f1aa2020403f807d0d8e062c37486eb00021edc3e286931ee6259c0df858c8b1f247c3db87c50bca1e9c040807f0fce1bbc49d87551b52062c3f887371ee6163619c87d112ce270c4e589c7070a163c2c687b31b5f18fc3d18ef28eab1d543f84da9817a02ec35d8d0d8e821fc249dc7a70fce354405e80bb010201fc03e80010d8e1edc3f887c51ee21d543a086b31a1a1c6248fccfd123e179467f893b1a07020403e85d50b6533fe3db89518b0e3dc2234c4691a06119467f446988ce11a46d7491f99fa14bc6a88071017a02e43db87c51ee236a430787f10af6161c03d8d050d4e02f405d808100fe01f436086c30d761d043638001123e1784686491f8fa2247c499893f12a224bc4a283850b8611a41248f249b531f14040807b003e003c010807d02ce17540e981d50b6a08740a2879d069a1b0412f4d578f721f12697cda906ba398249dc93b0bce24fa682cd0506ba34ba6a8c0bb1a230084136490f898a243a686c08100f610a4211848e99fb1edc67bcf710f8a02ec05c80af0b0e1b0c1168cf3866a0ea264acd610c39324e3db85811ee10ebe2ec83ae992308a41d44c8f89ae18ea3bdc08100f61c243bd42a98e0a0aa260eccfd06ba34224e4c339070a1bdc25249ab86b637ca4c6c8f11233226428b48eb8e1a1f9a0dfc703037d10ae21587f690df15f429348698ca21cdc376485f9c9a09fc13c82da907f1e6c1a647898b9e0b821d7c70f075d1dee26b84928ee31c6c3f946cf80f601fc1978e5c8d9713144c6426580f601f413245498f8240222a2cd59035633ca28dccfd1a120d8468645158b9e08b2252c2a11855) (ReplayFast.packedGroup 6 0x7ac28a4c678e16319a4a2c5d3128934fe0738d3e89831c3c7f040d581aa130241dc5d710753a1e2ea8e869c7b174471e483383ee20ca4e3c5e1138d36563798d948b431efc2d0492f8de224ba6d2c6a91b4932b62e18cac8c4b175431248278e0e209a4d4c1f71351073602481cc8dc31b8479d48af862622ba747c21f074d3a360f583a69d131e0c2cc4e87832e16ca737c5b10f3a0e0a732c45d096e0e543fb4e61816a02dc15f802908b5397625e83170195396e262861a9c8308a48034e3f8f2e0df24b2c22312c938f60cb8cfc9c371e5c7a04e13863e0ea2708c5670a49382e35989d69c0b239c3a64dcd8aea155a6e3c6ab04921c046654dc1861a09ca6dfc025002209826d4c23304e1367e32587070ce935ee6bd86e69b3b0cfc1bf4d8182b6378c0be4d77896e0c5c37187409ac31efc28186030aa935463018c4a9a83013c0a34d3d9a7a350437d86f91771350669e8c110dfe2f0a69ec6f10dea1bcc5dd4d3387122bc268ec5d70a4d29765488a5d079e29b25dfc6f91b4a198c3208bbe9a272f941e78bc0935304444d4465b81c2196a687c7e505660be2685c23504bd33f627e85b099ef07dc0a44cd38b823e02635c79f076e202632a802a8a1f1c2432b844d0dc904761fb850f00d2202408e4515838a14540cf4c698bb620c2633c2b505e93166026809a98af1bfc3304c558bc2075a624c5dd0a55311e0e1809c987f16f427885169867358431048338b56067a317c62f0fcd07a6068883282a307a429d81509857174c2494189807a062243ec79d0f2e157a418c7110fcd06ee2de81ba800b21f443d88311f7a00140a84c1d8c821bcc3314bb78c9219d24ffc7990f26156a13bc277198927e63d68efa8d4718fc330469f8d461e4c34f49eb83b636ea4f4c9e91b8206bc68e49e9836a06a468749c9889e1b924e3c7170132125a4ddc7bd13912456061801d122911061d88440936f078469e491d923a31a462a81ab18cd247648e8c59035e323248ec1b50352315a48ac70f0e0a116a02acf070af6275c78389bb00aa045435385610f4e006400685730b0e1b0c36086bb126a24f449889470282253c4a084ef0b86131428c892d112e3bec46387171b4a092448e40558d4e3c1c2b0806300be24542b985870d861b0435d8935127a24c44a3894f128213bc2e1863f0df2146444b88c71b4a198401f8055138e31aa48acf07136e00c42c38055850a24c449e8f071376170c48a80d90d4e158402a85730d861b0435d8069126a253c4a08947100e13bc14884c30c7e1ec46d288c11192226c45888bb0a7e1a2c30e872103b621fa4dbcf0713761e9c06180bf00c6017c006801b0ae6161c36186c10d7624f44a784c5125a271c661860f1242174c1a989b70fcd27862e9883693b31be464a49d78f6e1f124e9c261139b1c543f349cb89de145a4ddc9bb1e0d09de13b8cd293930194031872f0d45271e1348946938b0e541d349c38baa1f9a4ddc5870f6e15843e285730d761b04214857b00c6018449e89351262251c4a085c30f4a13bc3da82690c7e186c61f8d93116a0d5c47949b78e2e097a4d8c71504aa26be4ef834c91071c5433d45918c921a820f2c06303ca0a5c1488e1883cb018c02f8cb90516328a0c4c0d503ca06bc2c88d41201e062243ac015003a008c0148ed90a510f5624d846508820f5443a888293571944376418981ee06bc0c449a98b523e3a4d0cf8b04d9267e1e1879e933704140098341027d148602883f70a4210e22f9c5d3088e17ca4cbc22b09be18da4cac1d30eb6040c7c74993896e1b7c1e1845a8b4317ec2b2863309f616842aa4991842625924c7c8f911b21b424c1c8d9115125ee2e087cf0672060c7ae49718c82190c5db496f8e5e25ae3de87f0895b10dc256843a92d315ec3e349678c8219824b2c5db0c6d25360f78d549297074c0e88049013d25162278494923f192448f493f91122322499c34302520d42486c5c5121a23b2497c71d0c861b423bdc71701320bda365c3dd07de00aa334c08100fe3a9a2c6c669129633fc2c6466985c20ce400086cb0b1a1dec3d380bb004209b43e886cf017a020403d801f00fe1ecc134892f03161c5449b874112660be41a487c50cd21e7c27689810e3a190c6238816925f000417086cb0b1a1dec05d802104da2594499892f0c7e190c4f449338f6e1632497c96504d21f147b88423085216042bd8587129a1c5c4a2892f127e24cc26283cf1ccd253613487b300f601fc17c8245128a369446088b10d161c744a6496584d21ecc040807b00fe1c2c3db86eb05f21ba47b8863d048a1c6c3458587119e230c6d289448ef71f44367808100fe27e419c82690f661dec4f587a312ca18fc38587b70dd23dc438d85730af6205c4e684ef1375259636789eb13f201ec03f89ff0c86346c4b288c11996198412282f913061c5c1a689b10f2e0f3c7b8857b137525964fc89ff0c8602f405d874113d61e8c3d9826910b622c4401868d0f6e3db47b8838b0ae60d8c29c89cc8ef724dc4c1458d80021b3c3bd858d0d891dee00086cf0ef6281a4b1c8c511d11dee36580bb004209b417087d1000201c403f807d13fa1ecc13483391c9a376c6cc836912aa262c731893713e618fc3bd8dfd13ba060c4b0812d1c151dee62089fd017a0204011807f081a2744736853b0a72)))) (q (q (q (ReplayFast.packedGroup 6 0x19543cf5033a0662ff42e08ae0a06716ec2e38ad6812f00dc04b503187060dfc18a82be806f1eac3878036a04b1e6c1be4e61812e13f42e885b103321eac73087e68d631c3432486b10ce53ffe7ff8abf0b8a2b827ffc5cd0b8e2ed27bdc5d109fa014c027852a92bb1c347ff43c38e1a117422f84ab096e25741e14f5d857e0e4e1c9837c960b2c142dd8b0695871c444ae4ac1958216ec2e08ac295832f2c2e38ac09d331c0445e4aaf8b7a40c204bcf5d072a40943fb8097155d24664b389191191347e2788ad189de2faa557c4b708b9271e35389d68997172c56840978e1e3d745578081012e1f9c7bd8e9909961e2c1cd89c71a3d40961ca87f71c7e12dc39a902508c140c61e78f8c97f316f42e18bf8a05f1bfc1e789d495a316f42e18ad0812f16e42f08096a0570f3c4ad4ba58b7a17242e18ba4a04b00a415f4f5d9eba1f948128e61872a1c3c48a871101021fdc71f84b70e6a39840655029872a38fa28ec51d119140960cc839d0b6240863ca87f4a03f1af44eb501b8f66200a2cdc67b0cea0fcc2cd4fe59fca1dba80cc79b1e8527563d289d4a02b3d4c1d450118f82102c2aa500f8f6e1fc2805c04b0145267e1e0899e9fff1af43b34fe38de63f8a1e1c029002a0f0a576c6f70dea2bb27f6c08505bd2ee65dc87010dfe2bfa5dccb230e062ee27f1c6f70dea2bf27f0c7950b610f0e1e183b504b619e255cc6bf0ce92ade55c8fe1156e17145614fe18b8e17345ca4ab98b92170c2e58ab89fbf012c04e4fdb959a17345cf4fd7895618ca7e9c6f50de62ef228ec8990a393f2e32486b10ce937a62558de89f571b2c3394fa38a16066c2d84f5d872a3a643fa85a51c353c46255845a9d1b301c2b18bee9cdf1f0434d46d5877612cc22d447f8862011c21c40978daa025c23f4e3f9c7e1fd223fc32f05ea0bdc7ae847f1dbe11843c8802707060df40fa819e812f1b5474685d30102112c2238e6f0336066404b805f00ca3d1204bc329012e093c17a4e8d8daa3a3277ac7cd0c821bcc753cf210cc5025e194802b012e0bda746c5d3088e02043f3832f1a461e3c3c882f505ee16c41be809703320e44065801b04c1263e3e686410de6263a68fc3291a3e032a744c7bf0f3d360e23084ab092d0dd62ee83f106e9358e3d18b5c9843082c31a4b539ece0dca558c0c702a9271e1568aaf01121fd42308377073a0f041e183b50f3e360c3f1809309c2125a36ac9c70daa178404c8ab116a630847c781d503a608746b1814505f6004c18582c49843009401382c5019211825a9c0c5018e3f2a36dc8a50db52d3e46c8838968f00541304b41804a3e3a558c6d5138e2ac2557c01d155d2cce282802a90731bcc41c4ab195623c12598c20f01952ac604c85e11d323dec265837b08c23eac0ea81d3004e005410d8144955f030c23046d5938e3a3436a8fd31d212ab613c868a9093226446446d59d1a271c14f843d1d2e3a9c61086d516622d045548b471692060c378877590921dcc3ba86d713061662424c8fb10923d8c74446d5938e3a347538fd30f4a30845998e971e223ce414f843d155e2d3c5a98ab10de21b544248fa30e3a18f47ea8aac96a71e9459a8b6303061bc477a882e969f0a7c21e8b530de21b544248fa30e3a18f45a78fd58f7a1a92610c6bf16673aac16280c908c20f0c1da8672955f2ccc5a88aaf1faa060c456886b18413aae12182350ce93a9e14f843d1d563f4c7534fd596662d447ea8aae9d4f1e945b08ea716b93f560c1882e9fa71edc75987f1062a12dc7e5c2c5005211827e1c7990f2615527dac3e7123d3ece0f98109033d3d9676b8f6519593a367468f05872a3c127d5c461003a355271ac63f0d521be471a4fa991b6239c3a54fa7842a0e92746c9c71d193e96283879e9f1b13c44178f650a2d3dee2ce808889970e7474c40df81be132a459cf6311653a3615882ad01020cbc7ae8461003a009c1da8e8d1ef63e3423a876b1fa63b1a7c6c7e7092e1e442708d3906fd3dee1978f5d0102024c23f80cb0fce0e4c3c8837e9d1b0dec746819e9ebb13446f4c4b70ed5271e4e38de89b0336040bd49c79eba271c04c85d3088e02047828f8d062a3dec0fa821103a53e3600d80c105893dee16280cb046a0cb417d4f5d8ba6065c77f85b0938f3dec040844b088e3d7404c819503223e941628f8d06160bec02984d9138d3e9600d823506520bea7aec5d3032e3d727d1c29f087a1c6c6bb86d50d663cea7cfc8df11ba1b5a7ccc6c3098137a66f48f7a9f1b0b14060802a9f03174c3f34f7b8ba63d7611085b09e8b136435f83e708693cee3d28b4a9e67192435a86749e6307ac0654f1b87ce19e2424c7cd10913c5e60f86629e271bc460a4eb182ee10940b94de99d6237a2763c32f074537a604084471d6a37a47634ee988523ba2788c23b06260b12782c7f70fea1ef46bb4ee9882e1a7a763ceb507460c2c162801b1ff607ac1d24ebb88321a943624eb5816a02cc162802503393ace3db87f49d63174c1bd8e999d321f9a6f4c3151bd207d400c80ca9d572d145548b31168e3a5c3d186f30c820e1c4244ea78f9a1bcc32088489d37306c37c8c129d331e2c3fa4e978fa21f345994e938ac62d3236ac7cd0da93a465598387166926562ed899485ab07ec16a43d5875a0f5271dc3851c75334e1c38cd28a2b) (ReplayFast.packedGroup 6 0x22ac46288d9100a1c6c38087a3120e2d844c38641105e2f4439a843d087e0b3c1658b63167e0c04332874f0d5217841e384bf16be123c39f9074a1ab070c24a90a316a9434e397896f0ed220b43b350cf9ec6421a77ac60b0fe10b5e38087a305ae22f447d8ef511ce23343a682c917a10b5e16b88e71186236c18082cf17a1428e24a90a29e0b0cec0e18b4b092a2f4c2dd8be7219e1efc370c33f0f5a1dc41ca904902fe1fcc4fd85e50e361b8414f84ed17a2260c2ca433b867642840e18b5a8677434c3b8819702fe070c0d390a11b06170c3d18b4d16aa26244c28b611d2613bc2f38f850c821ed47c68f05114e0f341e9814d112a237c19d8caca1431dc40c78197072a4282869c1c316960cfc6318a6ea1a3139c3b650cf8e021bcc58647358e6a3d4c866ce8f01953c167828594901f203c46050cb9d6642e43074095812a315240cc081103143264628da4a0fb158c83e50c78d863382862c6bb0f85430e7fd83a29aaf1a9c6ab50c18bc23cb285fc5770f913d863dd85731ec130ce2628c329e2f09141a642d78c821d3416582d71e2e2f42591cb230de21bdc3798b24a0a7170c5824f2d8e1e279a5e8c6410da514563e68f2112cd070e28a8771032e064c0c790531c0605540e14bcd8b8616ec5e844198b8616ec5e641c3872a42e47b6818f032e1edc82487a71df61c3c2f087c30ae61aec3a0909f06220df41d3879d03863cb420c84131e72123a85ec6430f661c7485dc2690d1542e67b684bd1d6542de30384470b653c16782853ea16b182c2038556911b12d430744cd899a2232417c82f2167260c36850b180521432857c4070e813e367c690868a2b1edc3d381c50ee20e54824819703263db482984bd1c061f0c35d86c30e821c6405a83110fce14541d34fe38f6a3bca5dccfe3177142b63d18ef4a1570f3c48c50a986362682853c67300a6096a0e2cb3703893c6e3898f1a838b428c71e81c4a14b1c6c2f2900ea1471dc41ca818f214327ec84f82bf046a207284fc0c9062e10aa84ec18f097a183a84dc6c10f854266477861aa12f1ef43f95095818e13aa849c5051d11424628284030789423e19f8c628db716ec36d8592a11b12d422e508b86461d3283cc4ab08b941667b18594a03304dc12c83509f1b229c44a8c3e91df22ec4774f59979601340ea4eab8f6613c440b4e3d8d82275a5d9c3ef0ced2d462e48bb296770f9c24641c5838a2cde0cb877095db17142e18b368ee30e547ac42d3896a116a0e2cb551c7a2d2c2788b61207a2cfc21f8af116b62bb45a88f3b0c4a0e5459d81c5115222ac5b1888711b2241c262892f08de2d7c16987bd0ee23bb25c9c6491cdd20a638d87f086770cec4148118920b1c3448241c5872a40f471e870d11d61afc5c99089078e0fbc1ee90791d5641640e2837d1c7e05fc0c7806100ca26cc4df879d0f2e183c2ad843f0ac23e325c9c3950e1a23ac35f8b932031422639984d50ecd2e963e08ba4909f0c6c13642a5881610e2117c22f0ffe213c1525055846a41523fdc7fb10e60f5a82fc6490ced39be2058e6e9f971c347e54f558e1a19ea5d2c40b0d4118965d286249677164c82f8598838b063c0e28f5495df221c44b4aed95da2cec577508789e223925e5c1d103aa038c04f4b9589e23b825c9c1c50749189631285c50b762e4a312cb950b7e2f2a24ac6030c490fce2f08713002a02541f98494a10b0c8c4fb508386460b6a840c5c30b7a2ff282cc37f070241e41a29058a0ff2ff42788bdca07f02e481f507d89de275283dc05f00c205ea83cc07d002e41827c6c5bd1f193aae75590589c2b3b3c70a86171da141de827837ca0d316ec5e95059a0d2416283ac091019541ce030805f02f1414e3db839520923db425e860f0172414a838cf850bce1b6a837c4b5096e403a82fc17f20bd41b6321871d0da52d463e787cd16a122ce2dd861b1166165a835c13b069d419602f80650162030c832506981820afa833c31f074141962758434a0c70c2c072833496771c0c59d506186fe0e0403f904ea0bf179470d505d80fa01fc1c04f0f897a3c3a82dc4fb1d114166827802b032640c271ec3eb1c79413e1a28347005540de03e807b03a938f62ef8e3d209e177c2958395206e3d661c0837f00fe3d62827d04f20b2386a558cf3908ba2ac42af4e1b9c36412282cc5df209614ac0e09057872a0e926c1c7cf0f9a300a24acd83092938f627e81671c7a065c30385b5207a116c01490311eb31e5c7ac505586160afa829c1f7207d413e1ca84fb209d3d661ca8f590702414618b87f2a09f1e743ca837f03ee413630784bd0fe51b861be86e10f3d412e3ca9049872a1fd2823c8fb1ec63b82487c5c5121d41161da845a9c2313ec2ef8e10a08713ec7084ed78bce1b6c76b4aff95fe1bd437b86f116012f3e5e786f70de22cba820d0410dea1bdc5815041965a1c0c5e250198ce6406433d48eb8f5223aa81fc0c503fa3d627dac7131f6940f63d4903b8e263bea786c5871e1931ae38d874c979f306c37e8b2c9787170c2dd8bce96571ef46354aff95fe2f0c3818b2aa05305b41d24aff8df61bf457f4f05913e229a608cf0520512c8e60886fd0df22c8a608cc110e022caa732c1c1033d39860aa855e812f398404b8e64a07340e42df85bb176940e65fe85c5175540de0e083a4a06b)) (q (ReplayFast.packedGroup 6 0x455431c49b98bce26e28d1d0ed005604841a751a18bae138c41e519f826a15f4294519da21a157a8cdc4b508b1466609d89aca32f1c244f351958f2e0d328c9c4650e9537a676c85248e5737a439586e4a323141c2ad518f870e22f24ecc641118e23644ec86629f533ea4368518d80a64422874c60321d1462e7b3859495df17242b188ed15de272a8c4cc13230f1bfc5e242b985720ab40e1518583d606728c1cf8b04e1379e12d888b1e55378625183b107f5090e16082bd04861b926b9cde11ae614ec6f351818c961b9a8bfc7290ed145f62628f78a2f71ca43734cfd8ba233f28bcccff124115fe2bf8f06930f248467f898690a31e5c3ca819710a21e12135c26b0d1545de371845a933b1f443e6899c9cb7171472d517583063e1239ac5df0e6903ee07d80f50a314196277853c922b2454032805f086a11dc832517387d624128b8c35b06b2365a8b7cf2118ad45b60a38178a2d71efc03280610a06180c2af51218afa44826b5cc9d0d1915ce2b98d6aa2d31bcc46188db199627664ec8245053e0bd28b3c5d50139278e388832f0ed124f64f18f070b0e24f2895c59f0dc944861f585a0a16f0fac48f5059937e158c4f149098fc224222b7c7bb0add40063829120985b1bcc8004bd18baa4162560c5d3216d27663798bd08997132c56049678de6259a4a2c709128906562ea8194936f1c5489545a18ba230b208ec5d70b4100c6018811c90cb1f3443244918f462762002c0590009123e24887e5091d01d603a89b6a2cb01147be5163a1ae070a74cc7a31d314586205857508711dfe3d1877ea2bf0cb419380caa277173c89d515d8f6e1fc418e8eb28adf15bc3e4515ba27e1fd28acc7bd0e7e1fca8abc245053e0bca8aac4f91dca0e641cb84b1019603cc1d451538c021fda8a8c15d229f0d0c1a745858f6e16128a6c0f11f9d452e3f98317060245261c0810f033d451e115913e92fb1ccc4be5145888e16ba8a1d13f0fe61fd41d291418746370e1888dc2a27f0e641cb80caa27b0e5c3f983111fa144ee2fb8636a27344e460d86fb178944e637886f5178d44de17d82f9064e0b1289ac6e7115e1a9288bd117066944ce03e80810b6944c63ca8797022544be070809ea23719341f18672843702cc10d911a8eb7088c3ad512d843e0ea2873c3f521cd44ae327824f0ce944a60f58f8e828b01440a251278056064c83051258a0a0f1287ac25921e91cb639691170ed50b6e15082da9daf16ec76b512387c613fc29551218e4e1b9a7d2c7c11f49447e03e807f0705447688e8bdd0b8a2e7a88ec5c30b922ed255cc70d15712d065a082bca2373e3c0e951098102442269cc1fd06fd06560ca8d38a2330c2c160511786160c44373511586160af2889c2a106d93f9e32586751fce44460298672a21f08d416150a78f3608dc853510d83e604240aa510b83ea3e3a411c02510453f665f58fd917e544261da802aa20f0cbc17d5105862a0b1287bd0f715e1440e1e08458a2031e741a750ff8a1a041c1a750fd863209ba16fc2a105bd3c9e2ea850b032a3c9c16985b49e4f175486e85b108b606547934ad189be2b445e950fb832216c287acf0121da43d287cc8cd0da543de59a82a116c143d6092834e907f20fc33a50f38dd61cb415e50f18cea1e6c326864f06a243be092802a9fcf192c3758fe70ce943b61a083430055439e1f190e68907013424150eb83f605ea874c50321b90da674f8eb706d237da873c13b21cb24cc1a88341005506360c681ce824f177c76c802b024e149a107c1d703aa083c7c750e3825a0d4a6d6cdad053a0a641438cb8a1c3176c4f34105820a041c3cf50df96be1ab45b14b3184362cc286ec5d50b5d436e085855aa1b3023c0e942138426032c04789949a73142c2d84391872234e286bc5db0fcd4356006801d00be01941fb8432a147003400e805f00ca0fdc21b50a186221fca84ec4f10b7a260a83ac4030871021e2ad80870aa941660cb85b4a0a304bc0bb503f8f2e3dc2803c6330c7617f410950018c821b427ecc43f17453b862c19000991f15b46474b37872a13e20c7c18f207d260e82c88fa8f731ee42c086bb0f9116162c28f70930326042de85bf173d26065e985c9175525fe7ce8da4873b0e740c7837e90df088c82b482f89ae401a26fc4f109e62f2216bc6a90e3a0b5a180c39b20a20df2167c4df099e032a0e2c9831dc1070e0e282cf03860c02167c1c3059e20bc19f8b5a8e6b04bc43742cf9fb220bc19f897f13020b3c2ef87970f22071459b83950ee2412483a87e70e6a1fca442c88508852ac68468ab09fb33f64417833f0386261c4c582cf0bbe1e5c3c881c5072a1dc482487e707fe1cd60c7860b0e6a3a9438c4fd983861e8c4178337067e1f3432082cf166e3f6283ac3950ee2412484e87f29fb3177c5a687b516aa13cc46f88a71f0a28fc0bf812f1fb1411e3e685bf208d41ae3e0879f1013194c4044f0591221462472c19706fd0f7e1ef852a90531794414482f838620bc1ca8e0f147d20be83582ce8dc3159c42044958e1e125a19dc7010de62cb2167c2cf03860714180d0a116b90b3e19d8495059e1efc0e18c0b17ba2ff484086f30dc22d6a167c33b2146070c5788f0506760e5486a84f1038612546c190a30b861efc3b8904907fe01f40bf818f0bca182c47288a71152) (ReplayFast.packedGroup 6 0x27042e187a518c202f401180210d4e1794165840d13fa153c2a58dfd0aa2190c4ee84f1113e22844da843f0dea1d3c2c9867f0d061c743918725114e22a450388df110e0cdc03a87e10e1a03f203ac0bd00461034297808100fa1d9c3b484bf0836103c236846f079e27cc33d8df11baa32f46c880cf00e9228600b856f13ca27042e182cb18c202f4011840d1bfa2774278889f0d4e256426c870f0ecd227e2b78c61017a008c2068dfd13ba344450189fd0c86179405d871b0e821d3c4da84d90d6248c23a7c43f0dea42cc2c946b1810201ec1f3848e859717942b78d111406270400b89e518c21a9c45086b10e361cbc5038d590f9a170c3d283f908163ed44e889b50ac6131430d88b5116e22e444988db117a227c40289cb0ef21d3c1e386d30596247c38a89788d6317943e689e50b861e943588a071ab2102c7da89d1136a158c262861b116a224c45e89cb078e355c48f89a70e2a0e144bc46b18d621c342078766914317942b78d1114061f344e087a5002e279463083f913e6190420589d10ac613bc6ab89a70f6a0ce44504d5792da262a688d2370adf318405e80230d4e355c3e1840c802f318405e80230d4e005c2b787b90819263e385866883971e8c4c7403b8e2e3bea00bd237017a02ec05c8017015e007c501803b13a2057413289610f1227746e8838b20ba344400081cb1ae9374613289610b8213cc6e88395134e00040c18387236e072c7b385988397072c21f8ff29aeb020403e89a7030646bc6ba4dd1817a02ec05c8017015e01f482e8d11134e060c1438dd09fe71c5c4da403b8076102c630403b92b2318405e8023081a27f435386ab007627cc367923c8077138c2b68ff30fca00ea4d5c08100fe26aa6dcc7970f361a6a42ac2db054243e442a4d598df21bc44f992211405353603d807f247e0bda2a2c5451a99345e68b8db9035e356291fc07b001e01fc010871504c20bca91dc28905360a5470c523780fe48844f986ab0d5e27f48008a069a3306bc68c4c61a46e1a9c91d80bd017602e400b80af1a22318291ec0bb015e003c03f802100fa0cd4386858d12da0e0c12d879b0ce948ee2c69239872a417267cc96d000127a64f48cf898c31ef42c84c5f98be48e462d82c918c148e616682d1194d48de4e389f30d5627f405e80bb0172005c05786a71a221a7c357872f140d48d665b86cd198d48ce82e9210994b32944f9496d80fe01f44b64ca58d5e281a62fcc5f194a0b6466441cb810201ec3c489dd087e072c4da52318d5627ca917c5030b6d166e389859aa45b1c4c339522b8e22279a81ac7bd206946d60138509103646d42d75229959a170c5704ac58b8e170c5625227a44a0ac483b52258056066c8305223888e17d42d7522180fe02040c54c67856a319c90fc2f9243b039404e521b8c06405a15dc81d1116013c15d52199e7e0ea290bca8d098a297a907d20f1695485622486e4a4273c7424652118d9e0002907c3cf167d48366e187f4a4171e2c3f952098f4e1eac3d68b4aa40f101c2ad52059586070a866d15f21992a1e8f38a86a407171452a5201844618d28ffcf9d0cc121ce43b88729fd703647f545158de614528fec60b011147ee273876e96631f8c59880cb01ca075a8fcc2270c750dce150837285770ad415d825ea1771ecc85d51cb8e0a1ca48e5876692bb1af4386895d2397472c3b451f7a18637043b45141872a42e47598f6d2282415a8c9c71d232624ba8fac65123e71cdc37351f183fa183a8f7c31f13b102a63d580a89f171a942a08f8aa3db16dc264855ea3d70c647ca826d047a0d328f4c2491839479e4a88a8c87830f042d38460a3cb0e541d142db870a0b6a8f1c6a51f173e2c73a51e18e361d2a8efc049014547761a0834c976f1c5412a8bb6a3b71c5433a51d981d208b26e1c4bd1b853a1e2278e86a3af1efc30687f49a7307dc69c51d58f7a1cdc34e42818a06440a13bc28104ee32ca140d1d5050209ec71851d59c4a0a3472c51d380ae016402e8c7ea3a307840ec8c72a39f1f940e951cd8f5617443f351cba01e20b47b651c98b9e176c0cf512f8fca0bda6f4c5df1bd10106020912e901f16f42788641079e315c21f880e9eb7272c2778f5aa38f0ce41b641bd89e606f2419c70b056a0e041be879b021e20cc37550018ca240028e2c7130cf511e623c804913e93b362ef852a9d7f1c9c4084ebd8fc60742684c1b50352342273bc44b078939d618c826c9cd31d0425e87f49abf0c5c16242999abe0a6414982871c31357e6af8279051639626afce3104fe38926adc5dd0a59354e31980f10c69353e3d285cb11791a063408e751d7a1a2476646819a9e39a43408e769a9f1a143418ebe99f3354c67c4cf59a9e33d26a9cd5f0356354a6a7cd4f0356356a8e1c24916b947068e08c150d5a303a8e0c6ab0d5e3062688cd11019546fe12082bca37b07d41bd8186a377090479551b98af23472086c10d02b941162559044a36f0ce41b751b583ee06728d9c1fb02b546c61ac8d7ca35f0d746ea4313808a098412d87150ce508ee11d831304d93ee60808fb902a93cd60218f34896712cc1dd840ca3031c1c8c051ad8e220bd28d5c44f103546a62e785f70b61469e0808158a1870c6c1394fd783f2056a4fdc5f51fae16ba1c8c391218627ea8d2c7c108161a928aac2290bf6))) (q (q (ReplayFast.packedGroup 6 0x1c6c739868f1ba2130c30983f907f6358443c8b171102110c2c94d5787fe1b9c1c58d56a4531e9447c88d30f663bcc85d84f10e36486c58b5203a1020ea410e8aa4a3971f4419c88f2a393180c2818786a38b23a446890baa35f15847838b10a31f411c4674fe98ac63292716c25d04c21c447f44cb39c5a32ca8b8c4e50c751d663ac87e6a1f744fc8eb897ca1f31a5486150b38f7a17f4853c73d0fe142761d283a31b861fca840c389070e2bda838c19d034607dc2d7506d802600940a05069826e049440440a181c60282823c7d1231d125e24b85d308c2123a822c7bd0fe940de2ae8433204712ac22c5009809e012c0ea4ff3854234d2599c10716653f3e114888e9c571b4c715836c9ecf1c2c4f34ec586e209546894777870e1ddc6694ec38206067a0f5c10303d6067a75cc0e31a87012404e4d2984d234a24efc7e51a86277c1a84e9d8a1614247804e8b8aea4022732c72907fd38c60648311061635ea716c2870c5132ce314828504f232ca713c5f91081272638489c88a1f00a415e82c3062e143a706c44f055537c6012801104bd37be1b886769bd71c2c15a82f89ba313143a54dcba3921f9a663c70f1dc509f613e8e851c8a09ec678427d84fa331c14a8e269b7b328430b8cee920704dc4814db5872a42e26bbc7290fe535d6388832f0edd315e876835098930f3c62b43f187e231225d9c6490d6a2eca6adc651002a004c352826d047603246bd4d57853e0db269dc04f008a05e269bc40b0b21240e1298902844f089c1dc4d27965e2c842628b02859b020425a8db485930b3469d8d27059234da6a3ca8d14de158c53d488d83ee22326a2c6f90d5218fc3a589630cc10ede03183b69a870f8c1fa852321c934d6378906c9a5f0f946ad4d1b87d614a43cc89049a271c5433c4d118e161b92686c71b1a95340e2ef852708423b32652c4ef079e172428b4c618e160ad43754c4d889e001a619c253027a0d425bed2290b96171c5ee4b418e121c5c0e149fda10241a45ee49d183d62d0444581031cc9247e3e787a52139215637e871d0c86215216cc31d1b95036e06d891e859b0b3474582d11c610b3616c82cd1c590ede11983b691130c2c4444959808e3eba48fc2ff1f79243624e9022800b0eac00248b78c9619e234cc0f3116d1a5e34b86990f3d23863f887930dc922e6254868907f922de1888fce800b00141fd48a184820b1244fc6510dc61a72444c2e306691d1e25d840c893707e40ae43ad89360eb422140df8e8e037a418c05f01d6032a181c07706063ef21dbc3b71a69169618b84b70dc635dc22d845d0052169441882be878312d41e0447388e64112410c7cd1041221e027814090bf0e1419c8dbc90970a6c1468e429083175487d48218f9e1f445be47578bc21232391cd13181d1ac62fe80888d23014c1fb468380ea0be2004c00907f518a63148e25053a328a314c291052633122b7d1711a5d11c610b86348513429c12e427d84fa0a2465a410f821e067213bc2770ade48ec23886288cff170c901462984ee15bc91d8ca68adf09dc147829504fa32e2238c283194511be3828f0905521ca48e5900f0ece1794314805488db1bd4823440f8276103a20dc3e72389103e2ef903686ab171461942cb80f601f46a3420f89b230aa0d9c4c50c4103f626c86b0819f1bbc3348d1a80eb003c0108260802f15bc4aa856f1a22280c03a80bd015e005c06784eb2472484203ac0750afa15bc10785df12c21f9406789b5002e27940b389dd0b761f3c040807b00fa1a9c37a843f01fa0b2c1e383eb13e61e8c32083550da21c6c3b38a07098a24346f781b31a850d5637a807b00fe237447088c5111236542388245010a0be44bc42cb82ce27744f280bd0172020403d884d13a2183c2f38eb91d8a11ac6a240fd80ea15bc07e420f98c2005c2b78075019e0b2c4da816713ba2794040857d041e17942f389d10f7e13ec4208d110eae057c501843f1bd6383430a8ec2841f15bc03a820f0d4e318400b80cf059626d40b389dd0f9e27942078a071ab20d5421f8d111405103e42f841b13ca059c4ee85bb081d106e2be87a313e6262c09a884a881f059c4ee843f0dea15f410787cf11f6241c77c88cd111213b43c187350a4a1b444b083c70e3611c43b380850e2225e21aac167017a02e404084c51d8a3134307890d078e410a107c16700f6007c4c5896d026a269c107838712c1033e03a80cf0bba15bc63082cb881e105c29680fd826a262a067c08100f60f9424740758ade005c630808100fa27046888075019e03f44ee85d30b6503f62b789c101fa0b2c2b78c610d62102c4f986ab13f90b2e07e856f18c202f4011840d0d6225bc65240fd8ade344450187cd002e27942e187a518c201fc25f84d9082e03f450389d11ab2158c2f390710c363a7445a8d57117a0d9c4d340fd8f7e344463080bd0176102c26c8d0c819f280c3e687a507f202f401189b50dea033c38d80fd081a27f46fe864313ba13c421f86d111ba236446887b310420d5434840fd936a1bd43e689e50b8602f4057808100fa25bc50384eb098a03f44ee8dfd0b6e340c2d989d109da1e744b087e50ac6447c4d3838713aa0f1c1e7891f13e503f604080fc819f25ac06740fd887e3b1420585e713a1033e05e8023202e103203ac56f1a22280c3e6801713ca) (ReplayFast.packedGroup 6 0x1fc72e43798d8a1074783410f83ea0de408742d987460ea411282d8a483195c32c8132a47f1b0c237523d872a0df2252c35d094948ee02c805b1b3136ae1ae8daa808f011c1fb52398a06156291bc7950f2616c43f286e69fb73f6c2e585c9157d037e25080dea00b07e4802523183f20552906d20d0fe53ff60e781d70baa442a6f0c4411ffa3782914c3a3228e0ea228ec5c9079e14746244c598f2e1e6c34e448d8926316424646f78dee2ef43818b268def1c0437f8b0286770cec59386f718251b4627981830da1488e32591728eef15f46184751900a1d4230ac6f91b5d14563d1851489d313c40c187d1123e13a430a8776a40713143a952018d72128a8fecf1f04c1204639b8810a3f707bc8eb51d58c8642ea8dac3e7071946be25b8458a35b01ec1794b3d8de21bd459e518b8de228ea8b6c00d0032017c8b6517b8df639ca7d5c9b71f5545962e5818309e2452e8c591b6989f13ec627411382262022883cb890b8e2ad2555c5c315553d5e0878f57033943ce0a989fe9aa3140c3018d510f7e13242ac50d38e52486a85fc7970f221e7445050bd8c16359a085c10b093541c639b8d7a9aaf41c42da4133824604cc01548ad8ca222b25b0c6ff1aad25de07889768bd317a45b04e8b8f823a2a81fc44b23690b6e37b82da837b16fc0de4f2792da45024fdc5cf13f51cae382872a9377009479344a3937611a2232c0c5207d11062518440875b11941d64e7d8afa39f2113c4e5044d42be38b89e0a0c70b9483143df8bba0f7a855c5cf24453fe603d8ff89e6b058479a509f8ca247527dcc32f23593ae60b08fb8932f1c148bd486d8ace21b2198c5d9132d07ae2e88330838f071c75c41c1838207aa104c70704113afe3df91fc83e71c1475f41a583e6069284ec39b2295420e02f9164931b1e944c647758f9e1dd2829c70521e5412e37990aa92331bcc48c4f2780223c9a16bc7cd05ad26ee4dd90d2a07f0e5c84f472d8e0a1cb2417c5d9105d323e2ec8c8ea05718448294f7d81c62052623c0e3188d22362d5888c8287013c7be413f827e050c02885a09fe308541d04fc78bb218ea7dec5ab1e393e0e18c82729ef7180c2e88d610daa0cc20d9c5c503653d7e31f8fe90d5221246244b618076070a51dca3b19fe2d823fdc63f0c8e1fea786c7bf0fea40442aa8397215d38b6199870d0d7e47ea044c60701110c1e388832f1c5a441a08cc11901ba0c1a77dc43b076610e275dc4fd0e6939f609983ed0a51374637d8dd099bf1e9427447a18bb6337c3d04ddd87b614924c1c5c10306260a6e9c5db1ebd355e2e4902a98d7176c9004aa18c7e42ea4e6c7a9139925de25882d892e71eac628493b8d763c3246bc4fd1ef640b245fc6fd21051fe630488bf0b6616bc0fa87950ff1235606586070e7222ee45d88bf8fca238245dc5b30b5e412c0c348b7915e032c304915a915f181c08d46058c0a2102456c73710221bb438588ae8f770f9c48247838ab60404043477f8f7642fa3a4c6ad21791d161ca87371ed91d0e81f834c8da310fc0e286d08d1f01040b941b79156229448388b5036e1872343d09d0fe9187e38d921a8bd72014635428192760a022f4c7091df5130e2e38aa087f70e5484e9048864b0e2c8db428195e22c442b18b1314521584140832516521ecc3d2897912ea1efc1ff87f124360e641ca85e50c162c5c57b913f09e20894036817b02fa0ea42a881a5025a3704552818312f609a46ee86871ba50c965148b110ac62c4c140897912ea15843a187bf0d8a3c0c19285550ab21fd420384030826054c18e87411e020e3638388b6864b1fbc84e4281871a1cfc1408b110b86158c58987c108160c941ff438d85022c442e18a290ac62c4c3e0840b064a1ad459386f90f4a1a9c1c6824507fe1be438d874d11ce230c60e873716590e363d6881d069a438c57b879d0f362a9482389a1071a1a92192c6b5164e1be451487ad16221e943538325103a0d348718af70f3a1e6c552904723c60e364738c6a864b1ad459386f9145225e44ba85610d4e1d0c1228df11f2a0c941038809025a1a94552871b0e9a239c3bf839521010c96027806b00a634ec1a7817d08661e6c1128da11d750a068d7893b050228a2153c7ef1cf90a0649d85631626170c3d2831f0d4e479457b92030fa20ce41538b290d6a2c9c37c88f90fbe231c4358281165a0a2c60e42818f7e194439b91a507fe1fc46ab823b072e182c3f087090dda0a044d042a792760c7c8f28af706721f4490185631626170c3d285610d4e1d0c33e87b304d21b1426186ef0de21bec3a48745179e2c0c32583e70cf236a48e48b17064a13c41538816864b0ffc37382351e550a9e322878316262c0c8e48b1704d21ecc190832512e625dc18f87390e760a9c45688bf11ae0e3434783fb10f221ec4408fbd088617ac2c942a78c8a191c3c182690f660c7c8f2920316261efc190832512f225d443582a70d1e235445d85e90bca1fbc7f8861e8bd3456c03684db052e32fa1c6c5e91f06187a153d1e515ee2c4c4b9897912ee25d41fc8d61162e0a9c25184a70b26229445a861f04020e841cc87ef099a39e2153c33907f621e443d8fc71f7a0a9c1c6836c898709a43d983390fa2158c58985c30f4a158447c89070fbe234c40288ab10d648a431e87830c86191459687071aae)) (q (ReplayFast.packedGroup 6 0x1bfc38186f5140a27bc4ba8a01065e49aa04ec4ef0f6a32b44488f63013a45d44d985d313b502762dc87d1070e337c04e838b0df61c0c1d18a05065e25d20b6c88b02da415a04ec8610f4a1f4419c838710060db466f863d053e1b2437d8a01132e2812031c987026a26fc3d2806524be49644af8561003616e493e893d0186018c030805f003a04540b9888b069e08044d2879d066e1e5c3cd87d1070e1fc43fa871b07160e7c6d686a7013a179c4ed85d324e226cc22d9177132e2814262917a813b257c1c385b90162018c030800d0c3a459445a89db10c6174c1b7809d035e3412032c987026a496493e806500c2017c0bd90730402045431087631b9a17944df895f127a45ac94189db134a060c66988a3210d18864c39073022a017c030817b040204d400d85b924fa24f44df8759139e32b444988b5137218844ed84bf0ba649744d981b314091d664c38135137e41cc08a805f00c205ec100801b0b7249f449e80651b9a179430e88b5112606ec8b589da8037261c00d813512a512169348350831304ec617879d1d99006e93e8759124e02c405f9281045a1214061806300be007400c800d0036240440989d30fce1d7c6d6866d04be3b7c9288717123613ac1fb90d502da222c1a7819d0f3a355c3078297050a35946e78e4f1a56394c72881891cad1d7e00d800d10260304058891505da05b43af8334920349f449380b1017e4a0411680c300c6017c0f28cb312022734197898706a620dc0b6871724c524061cf80c101620cd4480876124161f9a493c48524fa1d649408c85124e267606080b1001a006c4ce4c8580c2017c00c800d028e05cc490492783ca415c02f8063196624f406180c1017e02c400c800d06a60d3441b81410f3a1d8483d83350852246c6ab860f05220a1443e8e210c2e37e243ec291050a388a242cc85124e1d6493e887d0b124a0406180c1017e02c4031806100be0064006817303ca32cc0a3881d069a20dc0ce879d0ec20cd448d85b50c1e1214639835d1935121693e893d00c6018402f84850c2e321c1ae8cc2990b249c06080b1001a006c4e9899d906e0ea4176927b0669249e3ac927d10fa1624940806300be05b44c387ad06a624546d6834f0f3a02fc00c888b033a24f4006801b106e1bbc336825f0e16246c4ce85b512be26fc4e789db134a493c27785e7124d245606080b1001a1f9c176833511d6081a43ed27d0eb21d8c02f8063198201841ae8c848ec741644e74485a50249f44a9820100c6017c00c800d20f624540a3883710fa0ea4242835d197d121606180c10162003421484210ec6121248ac20100c2017c0b944859a7e245419a848509d521f6031806100be31dc6418287085232223acd28100ca018400c800d0eb237340a08921069e0194030887c9237030c00e870b0e2e116a3acc5e5250249f494187591235249e1c389828eb301843df80650aea156c3ce89ff2502018c02f925b22da20dc1a6875f0eb236b41d1866d0fde3f54362491ba2d602fc058822d074a0e2c48d8931124e24e4942c38722c94a0e05f801922d6067c3df80b100ca01847a0879d0ab615d411690568eb320dc3d680c101620e7c17687f30eb20cd24e9c00d0036274c12d5281930e49644a9527f8e161b9a936c70f106d2cee3898b3aa4a749b41a849d3801a006c40989d283cb494c14281e4a4fb49f42c18952a4fb49d44a9527b91d6097a92ac29724a94966030805f043a496293cc63f24ef13bc4c6527580c2017c114817aa4e70cfc91e5271817e00642db90dd20920672937c6ab0d45428e2f187e68ebf1c3c386925d0ebe428a936c79d1a3925262e88948a4d71afc8bf52698f3a14aa933c71d147549961e385a0a4c713ac86a526181321c5c17d525f8b0e15d44e7525d80ca017c21c86bf21a904d62be813520e545be37f863f22dd38be44b863f1c5d496e030805f0aea05ea92cc12d02e5495e09d91011d99438600c800d21c2050292ac27f197d494e02f81e504f2329e13f8ca6a4a31c4441b524986b60d646cc483d8bae20f286cc5d70c6536ae6d58e62a08f170482347fb8ca21cdc7ea46458c8a1fea4ccc4fd133142a610f90d89eeb1e8c71a43fb872a41741fd4f318fca43ea6dcc385070e2a92629c79b0f2e1e7435090a91b712f2e2be8c530f361e5c3ce81351eea1eac2949073179602ec03889a10b1a05e421384150d412f2e629879d17963cc287dc6e50dd60c5c8df50bf862a42fa347cd150d1d3cc673e91a307b649225e5c34118a504460888bca8f931b042bd87c88b5b1e4c3ca857b0b59346e2be8d1a8467193c11986749a2f43ec89f83fe9a0f259c439cc1f185915164398544921b01f479848739a2e06d40d48d0688d7216416d43d7839e070c7c7403988d600e41d5890d10e60f5a2d3c5a7096a440a1d6c6cd07592abe21f8aaea49f1e8c3d28be08a5b15e42eb852c9f773b64295405d875601742548fbaa49b04cc29444e9870e13a2925cf951f260e8a924ced9233d491e3cf92458a16142401541138f32044a485cf3f12160ea274ac07700f23a526a0c1071a8107c631d81f10c6547462df86430e3a1d3a6b8c7f50c6a25dc319448989122052646cc0d17ea158c5f449eb93d607640f08d7893d727ac6b84c71a3a232340ed8c70a4871c2c32c82b30dcd45de25b91769cbb) (q (ReplayFast.packedGroup 6 0x41b617191e49cd339a43f9506b8f7a0fea834d1f90195419e27d8eda9ae335c43f850618bca0e2c8224c218bae13f44d691a90bee308282cc52b090a140427f8253049a00aa7fac60b019526a64d48ff49bc314ec6f0504f873e3c0a7facff50fe941360008dcaa04b17fc80ac7410fed40363df860b214d015602a81d4a00f43a436c921a9e1f1fd478787f29ff7442c8eb8f8e9feb07ac8854fc58bfa17fc1cb82129f83373c7e24fbb8f6e35c4807491b889e246a7dbc053040d367609d91009a77031c3a04d1789de253a46ad06d06a11cae1ca905d1d1e1cac428cebf1a2d1cae1ca905d074e3a3c395821110a225f43f9472b872a41741d38e8f042225f4185842b0fee1e4c257872b24090c2e1ca904d209105b61ca905d02da0c2c3df868686170e5482e833f24e636741a68d1523ca415c44582e31a7608d41858215044a04840e0802b057e115c46a4fab8f2e48f24adcc6b12b617fc4ed41e58bee07924adc5db12b500360068fba9cbb003472e490d801a24327bcc00d22853d4e00692469e4f00349224113801a044a1fdc00d07f535c60068d709e33003492642d9801a0b62782c00d2481050e00681429e0700349064133801a04ca780c00d24513bde0068faa91ab003446a4edd801a45024bbc00d12ed1e8600687a0916f003445b4687801a1a1a6f7c00d1bdd315e0068c569d3b003474e4ec5801a3b12166c00d05992cce0068b32932300344c84809801a202276dc00d20d53b66006906893bf00344ef4d17801a345a743c00d1f6d395e006918c8d33003434c4e4f801a433271fc00d244d38ae006922486e300341b84b31801a2cc2711c00d22b52576006895c9c3700347934de9801a37a2701c00d20ed373e006915e9b97003489f4dc3801a451a6bfc00d22a935e6006914c872300341c84d65801a468a4bec00d12f9357e0068dc29aab00348934d3f801a43c2695c00d2211341e00690f4824f00340934d05801a43b266dc00d21cd0b3e00682ce99a700348724213801a084a266c00d099932160069014969f00348274b2b801a4182557c00d1655166e006859a8d970034365494d801a2532502c00d1ff528060068d5486530034194481f801a207a299c00d0a6520b6006882c93df003480649db801a3f024e9c00d1ea5273e0068f18938f003478049bf801a3c0a065c00d019526ce0068edc8057003401549a5801a3b624cec00d1db5261e46790ba92ff236c46749758e2e20da4afc5f70f0d256e006900692a71b5422d855f004e05524a0c6031281090e3878729089e38344e482430f260c546bb4479801a175439487050552309c3c5878d011235dc3f886e5227e16ac199821f1d7a42a40e984790ed5253e31f87b112fd251e19c8641054238aa4a0ce030a063acc1cc900f0f6e17540ca90e913ce055436c86d50abd061e0c385b2927b00343de90b322b524e638b89e6926b17241e786f912b622d44738e5b214a3742498c7970f360d046bb8f2b132d23be00686cf065e1c3c39489310ed61f9c27084d108ea44fc47786e49263003415487290e1e1e2c3c6832f1aee1fc44cb872b0ed607f418a8ff4925b0b146af83150fe5249e3289134924317848cb41b78e1247ca0d8c0911f1e040c3ad41ad8bce06c40dd8cdb112206b486741b1836206dc843491b8e122042235c46b1839245640286f923de1d32235c46b1195129618a8243023646ea155c2ab094a265a480c38522250dae320843f09e20f3c2df8aaf194a263444b836b169d238600687050e521d9c10582a911c21b9441688ef8f2635da451c00d0d0e0e648a1915f2259218e08a8f04901f271c1e7843f101e42946834829887e0f3c40788291a0d204e01290b082371e5488185a702351d8e1008f788ebf18fc8ff42b5856a409463047598eb20dec8d547598e12113c3f786e88d931e1c74387990c43174c2278c4d237a16ca2d2c5cf0bee1e643c985af0dbe02720b7c79f001a05ba2b9c5090b5d129632b919a86df174c17e420b8e0a45fa0f2d0490f161e541ca90450fee38fc70d819b0332173c2d78dcb18221c3c2d241c9a0ce1d32061c8ef1ba103062fb8634817f1c2c3f340b18e6e25aa02ad12903ad00763e78ef680370dec0d04019801a04dc877400d8036006400689870b021d0a006c01b22f2006c02a85e50ae6006405f800d06a61d0c1a6881d0b0e15ec3ce8ea9003a082c0e485b121960e7c0f2401d803600643a180550bca15cc1a687970f8a1b0c2c380c101620ea419a801d0036015449e89350bce24e200ec01b215e00641a687970f3a02c400e800d201e49c448d917713ce459c17c40198032006c7b984a51269006600c801b0af60dba00cc4a51242129400c80c306dd06be1428d78818724f400d80550bce17944a880c3018224c44a38939201e275c3aa8741084610a4360894f1e8e25047af892c8033129400d8019001a16047b881af0f2e088c0a0834e894b006c2c3836f9e0e006a0d7c01b1ee21e5c93a892100360d3c4ce87e50bae438209ac4a5236235fa04ec5f70fe101962778cde80c7095417d40618e26176441b401b8036254a02fce5b1052374200dc0650aea15844c3813524b2006c2dc87e524fa24f406180bf00c2017c4df895f24be1e940b689a50fa20e1c04e811500c605cc2f2860f040232542e989b30df6) (ReplayFast.packedGroup 6 0x1d3e3d588d68b7f16fc3a74d7fa0ba38aa633c70b18cd15c62b88d7e9fcf1c1c7f3504b8b92412a762c9371d8938fe82e8e3e9c0741747014d079a0e45fa8fcc0511d51336e2078cda97af174c5eb4cfda1da116c063814919f9075e3ce81d72351438602883f696331ef458c4aaf8f82438228fc3ed07b624cc3d68b3919a6147c55750e1881613ec2b3808697f31cf47bc483ba37220ea58cc80921c12b265ec85c715912c2658c85c316112f0e5fc8bc287e30d0483483f11a0947ce2b0863b1a8d2dae5b585bb16d92f5620c8bd497872f0c5ec4bd78f7a102c2818bd69cc3103c73051b987da0f6c83489a52371213620587c109f61e0c42651ef87fe46c63058dca9cd30e54734475b8446176c3ad810303a504463f2879f020a0442877ca23070a292a73bc653080a0f642848e769d9b094446a4adb816643ba427cad9109e2e4a0b2c58323622b6c20390b5087205942fd8638975304ec0c48ecd04b22ea268ec5791a3926462fb90b312d61cfc4c84cfb85d633ea4cec79f077a341c1a643bd80520ef44ce50a58ada42928ebc3430d9546f627d85670f82102c3c1918d069d46760aa802708b5436e11481bf1b4336040fc817a989709441a64ba784b22eca55dc4051a092a9e86d879e8b9b2aec2e68ba6953f08a4417476f8ede2a7c1c28aa697af180c8ce8c4a95b7134c6d091b0958f2b1c2e185cb15b52b1e5eb85c7158d454e8a983a6a377134c2728dcb127a17fc8ac89b295bf102c3e08adea02312bc25887f095bf48bc808855f0aea4432565cadf1596171c5ed4adf8b86172c56f51b189f2308c7724da189ca102c27c85fb1dca15b46d08556a35705f4080817a907b17fc41e515f8ace213271dc79d0f2e268462c4ddd8afa149c2be8ddd026536ee00b8dbb1b96457a0ccc1990b6a16cc3ce8d388b6b06642da4dbb8e22005c353832912fa1da2629c79118a520063df80cb100218342ac4d198c8638ea684c7951c4527a64f4868519eb33d46848d191b75468e38684d908360f9c3dd84c11f92193424b519b93a61db2878c23511a91ac634386b10732370c64250758f360d041a189058d9624125d6c57520e92e5e5cb90f1175911ce36a8473086d465e08781f502920d3a730c13b24ae2d0e1a78b3987da0f6c6824aed8f82102c2b384fb0f061b82302caed1686172459c41958c0a140c0ca8e6085b70f3c4c6428385060b6a282c0270a0a021a8c6c79d0686021a8bfc34d06a604dc6824ed99db20d3a575c1fd03f2155a2fccd0500320d3a10cc2190bf1221e1a6834f1be2221a398c39721761db44e991eb0e6123561a088d48edf0e241c38aea8c4742a41d186230edd45ee204860e9a6f15f42d04ad98f8234da562cac515b22f525a9c33916a51cae197872a9fbf3f7c17a517981c60bda5d4c25113492b5687689ac957b1c5c069468f8d1e2af42df8ad48d1f17342e08ba883af17dc08787f4825f177c7bb812f043a075c34781d0a0cf1eac8334ad3a0d20d3a55dcad30b7e2aea5d3c5c1174d45b638989e09ba7141c4e344839ba6120c3ad516b867216628b3c5cf1aad457e1088852a2b7088c0e1515590121a72815c22519092c561d183a5042a274a582d02b160a16f458a43e187c248b26b8d18103162ebe39c8458861b09d41864b3da4961642555cb3d147511c623885fd1ae12aa65558aa90b8e2d0a4c9c5f11326486a2f8c6030be12e7654585c314d92e665cc8baf0b922f5a5a8cb5117b617145ce4b518b862d42416c707216d18d61d28635105a18ea7a1c1031e85018e38a80628437070c10d4ef78e2a3bda8a6c0c501660cd289ad13508690c36137830d05e93dae079833492ef02d406484ea8c6337b47b584ea8bf317e431b462392ee0ea20ffc6230c6207fa8a3c0170d4e1b2c1b88672a28345048585143897642c28a0c7470ecd44fe2ba92069e8b3d1402591358966123a7efcfdf05ed278e4f18d7512ee3b1a896c64f026544a627084d1019540be277902e9733170c2e28b98824f0f6c09351278b9e1f9a889c029002a097a884c4b10eba139c48683a6a207004404f4ee184523b8287ac4fb0abd33f667e84b521d943c62e48bd4a1df08442ea8191129518162818604a1db13f42e890e79aae040c2da50e5816e3eba870c9a50f3d43562828046a19f087c0e850cd8f5613f43cf50cb830611b285dc4d509ce032a34bc4050a1a1a5a290c521086942c621c847f1f5d41a609e9068a0e70bd483982f696f716f42e18b7a811b1c44046825305f142a63f287688e631cc4853c4090d3d2aae2e58aaa8347040c0d14d9d8fa23672852c5fb1ae141a6094802a88e3160c23889b320d1427631a85ff136517d62fa85af2156259422884551e2112f625e8e4e9db71cfc39e80ca972f17142e18b9695b32b142e58ad89d33141476d4c4f820605022b2c565189d276637989d89b3b0e1474c4d1d8276367468e507b8e1e27e24bac5d912e91e8611182650f4231aa2ccc2a10b3141de2f3897aa0e7012c13042ab8e521c141558d769edf0ccc7b74e658bce13cc4bd462d90a61ca47328fdd0c5a2b0a5a9c2a11f3d07160c184f30389166621f84f303062d4c2cc44718bfe11c20e2c1c5037112963df86030fe90aae25282aa9f570e5482e8fbb0bfe1edc1ca909d019608ac31d83a701e6276c5028fab2139)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17762ee82fca1d704f48ca50a5a1d636021fac3f5214947e65c582a1164d465e5f4806517e9195e5f391f916ed0f163ca8793078903b607684ea8a1f465c9058c14889b195c287844ca43f1b8c161520d97ba2fa42628b9ea4171be437f8bc6a38b487c17a50fba38a2f4c2e08acca0a71e4c829502f97ce2f148178bf29d532e2c60983391d510c5e3848007062e1b92798cf311aad3aa65c58df3164d34ae1c687071a5643ea72fc34f0f361e5c3ce87ad0a4e397c3f28ea921f53e8e2e78fa2a3731e8c3d28a66a32f1bec37c8bbca32b269441d41ed8c7e3a9a0afc1ed02bd43e619f8d050a1e43e2753c7a31d4d414e38290530dc9404e886901306fd071654d8a1914f62a0c5298a9314be071451451539a3e337a8a8cf792022111424744518d0e3de48cb8450a1471c6485144518c0e1142688ca7b151a29bc5498a9914be3d7c54e46ed8cae00a47bc86ed0e72114c68846ed87f61a1c7bc8f2b0dd9453e22b90ec8ddb1ce422986eca22f1efc39c8ef49e4f46e45f046df8f5a180c90d8f27245e115c36f8d051d1144063e787d116fd43e63cd844d1a093c8e1e78bc4976330745738bb117e52f8e5f18b2f07122ba25f1cc1b215a30525dfd0ad1e462efc66583cf17c51136226800697772eec60646ed8cae1bb25ddcbdd176a301c4d48c088a3b2f1c60a8c190a3a2fa2592c3cf17d12c0626289f695fb2c0437e86fb0df22bf2580cb01164a1c0c5dd4b018dfe1c0458050f58dfa1c0460a436b90422fa460a8b91180a306460d87b306d543662758430a1270e241c28a0ca1031bf43808a909c431e6c3cb87390fe212d43764d19896a1fc22fcce8104fe3ab2129d17f049a094c2fc4cdd8e3a34620e3c70b038d19a63348cdc9b733c8c2c7cdb921022ad2029c58f00a532be6578291050a388248ec91d050a33d2657ccaf04f232fa82ac7ef246243d2802c7c110121a920afc15f229e05527e4c3710f3d2ac6558802708bd3a6606480b7066903de07b8fa084f709ec48e4dd38f5a3a248498dd299bb19447d28e990055127e253849f19b93c5e3e090d90abd277e4ef8f168a4b14943f286789f2f1c4c4fc484b9d5a212c6764f939b96454a13dc54504f633d2754c05101020ed456949e393c6223a6b9c23b21f246023a9c323030635ca1c8c335072e0e9215fc2bf058602d406280c9072106ae7e48f9681ab13143a9403981aa06ac01c437792da16320e3c3a30752071c1bb82f2996f32dc1d04ad39a0a2b4a72fd1010a5133be67782851d05330e13c8cc29cab03bc88b4317862e0af2728c26919e9391e8ca87c49b4f3ec473a83a699a333241d2445188a216da4f1c6cf13c532f60278f1f0f3e050c326825e841b0344106458f84fe0a1465e405380a60a5c2c74cc1998209fc1428cd09983330414b8e5499af335c1ae83591b4d335e66b8e5e9c3b0e7c6d04e19a2a205e26e4cae717ce2e3c8b28c029a43009c00a8140999b3aa41a94cb7816a03141164cab870e2872654c2e320a9317611680c50669316e0bd90051b010b4614b8291050a38620d5c279196e0b4462e4039995632d462d8ca3195e32a4344803881ab0a441428df91a42388470e8dc903560352439c873183933261a7810b02e532f66668cd50d9a332205ec0bd17f225ac25c91e28b1f391c2c78e5080a748d465e405180a2014c1a94f2f8e26034a679c0c9016e3cbc679499b9f263ec41a6899b06a5194e3cd86530caa2b4a903cfd723661fd2902c323049211aa8fcc2a1162147162e585bd15ad46e65718b8b250a2ffa891d24f159a2f845bb8bd30c821ed426f897aa1331eb435291e31f261e741a64753a1321d4a86cc7ef23c542fe03d80e517f13c7607884ea98af42d46e14c2d86221d025fbc7bd216646ec3438dc30c752f560df8c91061e42cc1cc883121b52ec65e58be709de2ec40b68b8e9763172c3e8838719bd2e6e8fc835295bb17943f84ac9a38a37424d4c6a90a3b18fc28e45018baa27320f8c501135105ae1f287c703e234bc773816a8eeb10fc0c182a10ee9213e56485c30b962b7241ccb9b0b92170c5d840c18b9e0302417c7112401209603f807b05f11a0e35a884e88331c4403f807b0d0505ae26b85d9105e18cc412816b0bee315c247430597aa10642de8bf6845f23d46168839060a08ba78bd123090a0fd46694afb8b922bea5b2c5c516c926c612a893713620d341ee83ef1a093b0e19b8f1698af3ce42194393849a315a1a2c34505620e0c1c98ec29213160c0bb459b87c2271c2cd452d8a5a46e4126925289ff1b2c68941f18bae34bc61887c707ca135c06984ff21b207c431d89091e3a123a85ec6bf083540fe12a83eb207d0f8e92b840f07c6341a852c3e31a092f666e090c30ed52e6e5cd85c517b13d467a88e88a09b176c7d44ff58f2e46342018d049a7f18347fa4725a03234fa135c6430e4a09aa81fc9331d8a344c3cd8c3287e31e741f849918f1226427d4c7bf214920f6271883c8433173c10c4f6f8e1e3dba66dc3952099166e1f0859a9753336c5d441d78f2e075a5d4c40f17512e4e35a8b9295b31ad456c416da11e05b200dc1f5003516b636085ac9c571efc85e49bb8ba640fa4c1c02713750f8632683e086ef0ddc85f43df89fe0f7a17fc7d11305037e17f80de9bcf1bc47d4439192da0e4246bc2351bcd) (ReplayFast.packedGroup 6 0xd3c1a6883d08e604a402780010f5a09441b883eb134a32f431a8d3b17f64734259866d086920f676a92188db333cc6e583a318ba0e9231ac70723021fac1d18e550749188e128890484671ab43be41a38e0e09c46b9823282d7488422689c72369041e3d6810700020d346f8816b0bee173c36c91a11dc2221a0b5c107069a444c6f88001069e1eb40b584e30346221c78a8229037e160c0a187ed0c71068e8d0883d0bfa274c780416b8002041c0b58887045206fc64885830c4505ae08386c5069e0d34027825f0472444c92580010f5a2f2c2eb857902d6314467b87191b5a18d4718822b0669041e1a78001069a013c12890eb11ba313c0a081a3020e46a246ec121045206fc6488583120a188e62d8397073207fe74c883083470d3c0d18001069a094487580610f5a469c69088dd19ba1c3441b86bf09c638b431190892282372c0ff89d299bb163c471c68f19ba2a6a46ec64b0e0e3f5c87691771ae10a0e1248a9b0c82294c15086d71c2e237447188c510b20a0c60e4cb79b8209cc18c8cb6a51b0f3c5d1501584924054332524d95ae02145d545cd8b1e17349264c1f983e06e28b8cb2915ee472c467874882d715e40b550159b8e1c8a67bced522e23eba0a4c14919ee4052945cb2916424a0c581516b9ffe163c34788570c861c743be8b2115922c0a42bc58f22d51df6191871d0e9a23a4468874885bb215c46c82dd1a6a1df291bcbf10ac62f928d9c271047608fc4cb490586e224128d1c63f20ed459e38686bf2112468a26fd10115ae2afc5678ab515ca2b9c26f843f0f6246ca884c563159d34262e9926c8dbb167c3f844739b6236cc1cb8cb6818b1eb4716825104b245b474e870d11d61afc7d79127211216246e58efb0dba11cc56080c50c121fdc88485b6958325f44e990a88dbb1ca47eb46d98bee449c36c90230e32067456083311a1246a236cd1670bee1b7436c809d0fee48dc944c3990339459e2e785f722ce061c3ca83990fe903b62188437095603b23a9c75316414a1e52f8a9d15322a34941c71d0c862b22935c89117163d8c93552818d56305a728cc171ca22b9a93ecc0116fe2c5c6018269054239328d9c64316a5465637e908a85b70b6c5494cdd94322a645298a8319ba28a2829c6ad165140963568ae48efb02145e045998b1e1df43d98598a047031406383992049146e52f8a1914a62a0c28d8a288e071c0c58186fb165d3f5e38391811b6236cc79580b50fee189c1d34dd5830637520adcfd72366056a80ac0c5018e0e6480a475398122e241918854836744045f68bfd09e630245c48c070f660ce46d740c3953a28a41008e550ea6297c06181b28ea72fb45c48bfd0ea62b82396c4651b61114e39487ad04a2192c8c0872d08a6414a006c25104b20fac006472da04646544cb872d1b6149ee5ee83cf176949d64998aae9e272fa459283390f6a13bc320898c8a3f059c28f89489d371eb427e899902ce40d4834484f958e1c744274d178f9e1f4452346f39d361bcc78949dd9812345c5f649a7a20227f48a944e9a1f625844e089a713ba13a44f2527195ca2fc46009175181149ae5718bff17de45d46034cad959a2b3c6568ae0a4d32fac6568bfca4c72f245e9917517b945765bb8b79195a2e2266ec33903063372864d0c911ed3fce91a86fd0f4a23ec466806517e22de47f98bf282d72f6c0b550e7a2ba1d0272fd0e708b60b4c06381490b612d0e2b384fb168614a20f1c1e31cbd16662cc8b8ca2d72e345728bf118022f048b58b28a4bf2e345bc8b6917162e445c48f5f16ed49760328ba2a4b72fc45f28bc11fd2302292ccbef17c232b46034b25964a2f1a92bcc13182a303c8fc8d3488e3160c23851f9a3f2304a929c4b70fe149365de8c1317162b8c5ff8b2722d62fba2cccae517e230045e085991651491e5f88be50ac63022876c6eb0dca1cec6d8499f99fa267c87652458daa06527a8c5071ea136563d28a6e85b7294c19c82da8ccb19946ca863f182d0b6e52f8a9914f629bc3d9863f09de0b6a69dca9d14be2a6453d8a83151a2a6c27985e723a12e1e4708621170e1e4c4cb415b82b61fdc0628d3a8d1f306c5e38bf5165e2ba43478c0522d62e42920c3391de542762b0909d23e548d63e887cd171d098e77882630fe50dae5e3836b17e948c66038c0b17ba41fc82552299292108c4d649a996062ca458889a9164d489e15e8f2b0e761fca912d10b1f1e07dc3fb520b87da252288ac1a103ea07dc3fa451b810a146a381c7030dfa2f1a420c6091081114e22988bb8e721b923fcc7f9117513ae21d840709d52ebe38591c50dd61b9c00a8bae8a37060c28d50238e0a1ca481186210ed61e4c88a8996a32b1ca426e84d120a6265c3c98d7723e21fc2829cdb11e5603143078fdca04718848119052a29f453c8344bbf9e422efa810c8b111f53d1e31f868a9dc713c41e7875e9aa310a42118f4697f713f42e8813b21cd2e1e382872904161d9c88a80292045257e2e885671aa10aae39487bf21a60aaa310c72905570aac3f845a58bee16944af862120412e062e18b8096eb2e1c2e18b7496db17245b64bdb8e123b8a5e6cbcd17f616f45ed51879fa6461a7aec0c51eb918be31784d70e31389e71380ca9c0b1e5c205918c890b2ce42424cdf99be22f47028be8a1eb43d459786f9164d)) (q (ReplayFast.packedGroup 6 0x12cc23a847b013710c421a806b0b11011e052800100721eb4003879d0f2e460c1a0809b008e0b0c08582830d0e078c1cb86c504660a647c88cb28467470492792351ffe1bdc2c78245201608cc5df8be2850748d47ff81ff9a8e0b6a085c0070682026c02382c300721bdc3d6879d0f2e460c1a18bcb0e9e17446ab843d15260a0c514409b814a3ffc01c86f70b1e00043d680070f3a1e5c8c1834306820cdc880809b058617343d181ff038a1a1c085816b202a137c12488c11192232c44c885924b60a0431f8d1f07ea200c2cc8c5c87eb347c46488990f5a428c7ff84ad022a0fd4791851682d705ac58b43f58d0e0e643d683532226420c22f8173044a0e7c4be805283ff026c01c8bcb0389078e3438399011240ac7bc4047814a000401c800706860d043cd87970f3a1eb449888af1e621b148e084b308ae00ac083804700d618c40288434808f16246a380ed08fe1a440238ded1095041e1a087970e9e17448a78484818733cc083409b800e0d043cb92271c4200e449886c5014a00043d6879d230618c47bc809b069632cc0758298814b000401c87ad000e1e743cb8343068220ec0528a9f09ae331c36280c30696097c7db91132106012c89a41d796521ecc8b840c386a633345cd8049008644d2052c001000e1e5c343839707321ac40618001000e1e5c358800703ae029466e416b96222c0c5948b2d02931aac41440c39922160c0ff90da814b000400383410f3a00e43d68797230624c491386c51c421a1c7bc83970732370c27283a9013620c41a58cb281370d0c3cb879d0f5a0d4c7db91132106029201cc00706860d043cb800120ea1b2c01c8259138e1a1c1cb8399018601848b690f9020e02dc04d9150820f1d0430787f08187001c3cb800100721a1c1cc8343138e0d2c1a086cb20ea1e7406181071ffe05242b0887503c6317470c885700da11420a4c107018600e4805800706961e5c0008687021e0d0c4e383410d9641d43d6879d230605ac0f181491ffe48d42c78aff0d1e215c6058be7178a39443d2820106a9078e08380c30072001c3cb80010d0e0e641cb834304b20d0436590750f3a162467987410c621fc430781e30fca19b46ab8227896610c20f1c3430682451c0d5d287153505ae7ff8bcb1292215c54d414988a201b41128cd0820f001c3cb800100721a1c085834b020e08a448441078b1e030c00381d7000241d447140c38072402c12c800706961e5c000868711ae043c0858343138e0d0436590750f5a1e748c1879b0e0e43b410486ed230220dc8a384b308ae1c6c3f781490bc62f2c0f18561085e030c0834149a01608ac11383a91e7e041e48e8a188073001c1a1834100021b2c83a879d0f2e1e6c08386790fca1c4c0b58039156e163c1a9811511ba397c6908451044a01b462d8561120900e60b5800706860d0400086cb0f3619dc33c8713020e0b0c83a865d0f5a1e743cb91831796277c29291df029210bc20e84290d0e33cc1cb8741195e349c01c839f05a2317a0b5c0070686041c000907503ae0d04365879b0cf21c4c3f287970d0e0e5c2388cdc820f0d0c1a0879b0f2e1e743d6838d07de34aa062d22107ea0e32003c7ad069e0454083834d048a013c0d58007018a00dc9368d090b721cb40b5924f1be2444c12f850d04723c7c4cb87af1042163c19d81b308a6190479084d90e1e198c33286a7078e422424b44ad918223247b18899195a457493181bb24d1114e5f98c0b17ce2b9c60b8b8f180613bc8d141b3a4d649620b5c70f08a6459a062c007069e0d3402782450002041c08a816b156e0314685825f0472265c5dc858f246a06ca239c4ef17450a0658886571fda2e7a119d1f9177a2b8c6078b27010a34a20d9d24f120e23e444c88c724b2496c3558cca818b013c47586230bc60484062416b800e0d3c1a6804f0002041c5e5812908e6188c889825f0472265c67e81c4800f0d3c1a6804f048a041c08a8521095a05ac92788871a16097c8e082390b1e2df487a80070366313491a8c5d11f642b446692568367493c88081b311ee48dc462889519964962003c58f009e097c11c91c10d8a342c8898df1048a04540038c4d246a43d45be924f11ee231444a8bb124b1001e11c81150f5a14341198f1f05fa001c6a5847b096611d43f59029086105ae2568521069e0d3402782450002041c08a916d04a21c4c396816b179e08cc6a38c8d18ba04843a9859b228e48dc3be82808467132c2c78bcf1042454c8cb8b1117ca08cc5f3416b8f5a192c0b58635020912b6290834d020e0d3c08a8ab70b3e221c88986c5238243842c7925f0fa214742b084ad1daa01b41c8c3910751147657e924f177614744d4832313ee4834262925c8b3f14840838ab7069e0d340278245022a163c38188dd0b3e24146468c5d0ea648dc356877d251531765f98c0b0ac62f9a482d2350e0624145f9806517cd241691a8703232e24143568bf100ca2f92482d28b0efa3fcc5f248dd8e06163c55b85e3106e1c1c42b8bf318162f9c2b189a690af163c347870310ae1ab48b5459f869a094400087ad0c961c1c7a9883721da18d42cf921f1e561fda290c34d0002041c1a78bcb19e620f42908f2f07ca444c36286d9081a136c21a4521869e0d345e5883d020e33cc31888dd22261b14206852091bb041c5e58cf30c62) (ReplayFast.packedGroup 6 0x11841e08873222634844d0824904f62a92051d123179101860038001237611c43de911508a6481c01b8061174e0b641a58ecd01461cfc136851a88e317dc89d822b1279114e2c18bd488233ce4208848e86970b6435a8649237642cc3de87ef1b8618dc31c83b90fca3b343398e750822164216cc6b50c921ef43d687f30d3a0e5c7ca8e3b06990ade01b80070f7a19f4328873701621fcc0fe83970072018c66d860f13920adc16c834b10d210f454e8a6f14f62a4c52f8a87079e2bba1a5c2bd1b62235216cc7bd0e6e1fcc328806d044a47ac62d909f083a1a9215bd181104e1ad411d889e80c71cdc328806280731ef439b87f30162194400087ad2166370c2fb8039005210146d38fd481f3179c17f40398ca21ef48389227056e46fc012850c806f001c01b896f08d21cbc00081fd17960e5c35c90bb0eda274c4cd865308123f5201bc039246a163c0038bcf006e00045e580f9020e2a4c81982a9953a28a454d82518c821abc08bc2491d4d00de01b8006820f1ef43a791cd0a3e2fec38c813d0896341474d40f98f5a1ad45d383eb216e417c3f2800d04a204a41a58b188073001c01b87bd0ca21cdc4d5882d0fe21fcc1cc80390c1e018e20484b5115a3f5201cc107219900de2eb80010af22fda003c007007200dc2c680f924a21c4419785b900c6080c38d873305b248d408b8d4705522a4c2298d0909821a9c239445387ea493c19c84530c8211c43558bf117ca1c8c93b447193b20b0c44b925a88a72f9c5f98c17250213bc134863f102d0aa62388b8a8407011c7634063865e1c4412a8e2d0d7e018c244867a822f001c07c858d1f9e0aa435887eb1d8d03e6003803708a6125c28e803909be470492783f5246a0ce408b871713c22b440d980f9191a1904923871d0d25045e8e0924f07ea115c10181168a3b497c857845e89bf1bcc9278b7d07ea48d45f38c1315ce2e3c5f98c170c7e0e1c277924088a700e42c68037000e25d4811810b22722a6c52989b1249e470454984530bee173c0c3843d153a2a64256c92f12fe1d2224bc9b1000d1246277847f8ac6412a1e8cb8d16f22e3c5c58b8916ee2da427785630d56412a102cb8f16ee2e443d286f107a100de01c8007207e08149288711006e25cc2e8858d17960cbc1548a930e36461c238847325021aac3208ae517e22f043688c0088e711c454d82c313b222a49384471971a2e3c35582c2840b00e4003903f238208145e58abd0355115e6098c15180e303c9418bbc87a348d45c68b8f220e2e448108748840b001c2c68204879309c46d491dc858719048b4898685531c443d68ac3008e139c42986270fed08162bc852d21d600a41a080c2814b26cc31d4039800e1c2c052803924a20aa439480470e5235dc7ee8793225500e63d680070e16029489380391362493c8e083f50586081419087ad0e16449c85782038672323437c87d116fa0f24101838708fd0f2664686f90fa22df45f28acd241a115a190ce8d17c1081616183f5000e029401c89b10f5a1c2c89390af022f0ce43e88b7d2382493c2878471022e0814101838715c22b3c5728f5f157d081660c8bf5164a49e2101c8f911ee231c44a925b0c7e18546248472822f143c3e88c0713da2b8c6078bef13e230545de838709de13144ea8355121e019477989f707920f4410182050bda045c32383210ff911c628787d116fa493c5f28acd241a2f845f484578c7e0e1c4fb828b1d4d0b0e3d680070e1602948938039136242bc92f40a58072001c052845713624704927910108be06cc16180f908e211fe8848ae088e30ce464683f515a2132c1c38471119e11d423f8615246d11fe6048bed0c7e09a44bd85310d1903e6927845f05860fd45689101099611fc56b8ae1159e2b9457485e70c7e0ce48e58803131a237c44e88b511220f4c453853f1372186c28c859501f207842638fa088ff0e1c1fa9101067211fc6068c0913ba18fc242c2451006218c1a9447f88fe2fc430a8bf488ff44041fa8387067211d40c191750bce22ac4bd8f8d0cbe241a23acc010c2a3012238c3f5114a49c431f91ca85870fd45688be517ba2b345e491a317a506ce0d989f3058604541c5834f0f2e1a1a22fd101249e132c55a8b7f16f22e2c5c48b771722179c2b186f9035a269c24881a9123d115e0528039000e494447785e2814b00e400387ad17b60294927858d0136042c8e0850f14a62a4c229c3f515a2440419c8a990c7e47fc1f8ca6f079e297a119c3cf22dd042e2c18229037e32441cb83991b9e26cc2fe8638814b1eb40038bdb04aa192c5d782b304aa0e3449b91d704aa0d3201cc0070e161eb462880390b1a2f2c55e91cd0136440428780a5152503161c38dae818730cc1a6824d15a502965298a8d14321e8c5419033070e241c455917514f5026e3168729008f0e5c1cc90bb158500e612a80c50699001e003879d066e1e5c1a083430072000405280470216030c04d924f0b1e1a1c1c582c307ea0fc45888b1715ee2a94589823316410fd63d987b517e10fc6568882108a6190446f8803114e23046e3927117190b0e6038bef17fe179c793428384d22e3204dc5d3137634244f08d5700561b1423e84b308ee026a119c5e722c9030e3cb8bcb006e0fc436c89bb016a02cc061410b86821e6c3d68931062e0bf42ee90f90d8a))) (q (q (ReplayFast.packedGroup 6 0x376c50c816783062a0a0afc4c902aa009400886de81f7036c3df857501f6445c3058e2b20221fc4786843121aa10e207dc5750f7e18c47bc806d044a10ec5d690e102f9036e77284f90bf615b418e8399136618e42b8815f18ad020e00387bf01b6043c34182710b1a03e407d810b125a178c88a8837139a1bbc0b38c19183630145978b9115d209a40c1808282cf163c7ff82050232059c35690251782300460b87751651059e2c792351ffe04c4945877d06460a845f28ae505ba1e9447c413197ce2f1459681298f4a13148424119981630245da8bfd022710fc256410f8682312a085c7bf0a06180c90d87f5063a1d0471584b723d903ee3df87ad0e0e192c41b85e30a06180c74487f506820d0c08786df0d9609641c640f98f5a13ec5e5856710da04f40948ff51f91036e02989370001014e27c83991dca0c742b685fb0f7e26cc31c89bf0ae2057c2ac403796fa257c819401d8306376a003c007006e007401fc72f2422080a00ec037000e1eb4085801d00a600fc0308131215e03e41c38ae1159e2b345748ae315ce2afc27785630d5e412a01fc10b00a62df400e8037000e1ef43d68131215e018491a80f901f600fc6468c151e262fd201fcb7d01f6143c92781130d5e190447c8ea70a2a236401f824711ea49ec08c80db0ac6483414589f681b7046406d84ef05b1036e08c927b173e0ce413183cb01b504669468bc881b722f447384ef09ea26f45cf920d0ffe243c1aa8dd113ee17bc2f680da8227143c9278b7d0642301c5f08ae317de27cc5de83550fbe019434381a910d60c9207dc2a9182503e65bc8b8916ee2e2c1988b8f09222da2030c7bd0389014e0b38037207e001c02986f3246a00742e8810b0f5a2f2c0308f0b1ffe2a6c5498a9d0c8209143578ea6803b042c01b8007206644040898ad1038e00741c387d715ae2b845678acd15d2072c2f3856306721ed40988ae703661904357891911e623c41e9889d116a2264455853f1372186c28c908701f6078408c401d800e00dc0858113038e2b44098924f0366072c37980f90c820604357801c830330145748bf5181a1ed483b401d95a2072c07c8641220240cc3de81810e2e08bc3ef88f910d6245438d87f10fe617941c5801d0d9a471a117cbeb06723f8a07ccae717e6300c07c8c0a83032b448809033045e0aa41e081811fb210fc07c8bb485533174817422f95a2300c5f58bfd17a611fc5d541cb8f7a1c2c39b881101621fcc25a91f0838f04c422f41138226059e5e58a53070e2862089c037207e044c0b38bcb0809044e003803700a640fc379810b0f7a044c0b38bcb157a2a6c52f8a83087e28640c0d1012066060c3d188fb03963d8c38d8add0b2d059e5e58a928227001c01b8053207e1bcc880810b20662de45c78b7f17161ed427987a30c8242b47618ef28217001c0b38037021600dc0e38181056e001c08982a902621ef42048387045e2b5c4148acc88132ddc5bf88291715060601b81810217005c117810b080b1abc54e4181838e2b44003803712ea044c09882c7030208bc15482b712ea2b44098924f1fb614541e78acd21962f4a0c0cfdb246a44e455a8b8f13462dfc5b4818117150f06566834b90522afa198cb910d5e2e2a16cc33904c50ade4ba89b50216297a154ca0302162a6a131c8f7205e23143208ef30f6a2f246248ba2845f001c01b813113e6042c54941c78bae001c5e5857912aa2fda0c0c43f0f4623ec856851508da233412583cb030208ba0e2c70b0e6e204436e87e682cf1e248dd847082631ad45db411392ea1ef43d686510e161cdc0588811224e425c2d3855d23c501868e6816709fa2af43de87ad0a3e267c67e81c7065a1142029c7bd0ca21c2c4c7873710221b9c921823b213e1a94209841d080a16848348d2f0ab900de0038001006e25bc234872f0d7207f43984037800200dc00387bd056e01842c78b7d00a6044c9278131179e00043de81c50d0e1c6c1c58ea904c62cbc5c889471835098e5e792350d5e22f44738330826300dc15b8061179e001c3de800100a6044c91a8a9315362a745be81218b1e0944514405380c200dc5be82b7179e48d42c782d90366014c62e8c8d04a22c4458985631641014e030858f056e00dc16c924f0f5a428c0d98b7d246a000400387bd05521a1c1cc839723d61334029871b17f201b41128cc918b60ea408a813102420c7c85f880908221a843538ad116fa2f3c66f40538f7a0004343838b222a163c13187f100a617946e443318f7a1c6c5fc874d044a384a154cbcf246a163c15442d9800e1ef400080370f5a192435a80a30f3e0ef487f41c58f7a1a1c1cc91eb0fe2181c66d806d044a33246c083a9026204844049155083a4262089c7ad0c92028c3cf8e9d0699028e5d386b51576314a029c7bd0d0e0e643f8860f1d32102425a805307523f540358f4f1daa1e6c0894061800e0adc00080372376114c0308a9b0146071413dca9d04571abc54941c5800211c49278ad1153a07144b585e5152608ac5529205156908ae3208a7b1506294c3da897a838b42cc66d87ef06620712051c007000246ec23882b708a61ef488a8a9b00c200dc56890fb2166425c8ac90450e3617942ff8a9d019608ac1d380e510622a4c35780a304f60b642b08fc703890b6648c83c7091e071213dc7ad087a) (ReplayFast.packedGroup 6 0x1fc20c2c81f0362032a0b5c72f0d7203fc71d8ed88097318c096821d06a60d0c1d483a51ffa012c67d4061881640343de81cb00c2141422c40638f7a1cdc05887f300c647c20b3ce61000905260258188828337c449941258d8a408c4ca8edf05de3f3413b8f831fa100562fe87930fda3f448318d01002a35ea088c2230eb648948e7410f81462672085c3671dd903fe3de896b1cde1fcc34d81fd22f5014e3d6879f07c6435c02981110a1903e671688eb0e1a1afc83a90890e4a40645608623013e0844092818c807b00f4322400d82762ea42ef800c81b70f445b48b8d16ee2dfc5c58b8f0f7e052205cc64309e210fc3d987a516a5021e3d28b0081073f4c8c44023981a302c1288b20800f02541034005800e00140118ebf24222144059902a804700140038ebf0f7e1eb401185030c0637f4869896f0fea214468483991c5a3d5c4a9922e8047001c0028ebf004625bc397860d242221444e986b921a1008e00292110046001400387bf10a238b419984e7011a021c0418d2309823dbc353871b15322a4c51480b91541033e6658c9d1541020e002800710a20ccc273808d004638b492780db196e3afc3df845d0bc649445dc80830b1e2a64549863f02d6405412488c11196233442c80cf01f22afc0dc8ae681f3208414084f10672406a067cc03249a0b7a046c7050e521daa043d0f1125900de26c876a80470014003921112be00140038ebf004625bc397860d13a61ae48548aec8047001400387bf222a13ec08e87ad230603e4752856700462ac400e808d010e0fe401b858f0106033c5728ae7154a2b8c3218120819f2ee4410810b01fe2c0c5968b29019e2c5a07fc249021e19041508121178230040c180fe82431ecc13486ab1ad6371a087cc17250207b2085cbbd181e2ffc60991f904d210fc724408396d22e3455a8b7f171e2e2c0418af6810f1efc3d6918d1ea2021a067c269087e375205ccc9d1b8d023642883330ace1efc07c84fb0f5a4944101808d1f7244bc7fa824d01c63a247a8802b074e0efc82a4083810a10fc13482491a5a402c70f40238136188200ec2411259001600380231d4a00142058fb502ce493c00e85751ac2020c03880cf1d161e741a7811509d1020e00380050816059c0118ea5003a15d46b084cb1f6a493c80687bf0d0e3de41c5839909b601b411291eb054a10cc1d491ab0d4e0f1c1f483d91b9e40146828737069a208459182451b723aa200ec007000a102c0b380231d4a1eb400e800f003e02bc05c8071028208b41a783a50f3a1e6c78b401d800e0014205816700463a945eb84cb00a23ed480687bf0f5a294c3e88a9d15261be400e8e050366042c3068d3f1536020c090401d800e0014205816700463a945eb8a9d1f6a294c54986f90fa2132c028900d0f5a018454d801d0241042e20587bf0e6e1c244938d5b248619a2041c7171b9e020a00ec7bf0e2e0074711832d0107348c0498fef125901461cb9158803b1efc2a08d3f1142348a002c00700463a943df858d01b6042c041857507921a1c1c58399072e133402891c10d8a1efc88a81c50d8a493c26587bf222a14bc087801d0fa21b1419c81c715ae2b845728ae309e209a43d986f90c7e472c40b8ddb1cf647fc42e88cf0e3e1c840c284c706c6001434641c78d8a0e1c0e38205181230040c191650c2637d2102c38706721f4436287b304d2376c0c18bff08ea144471a41c79bee3a040c182691801007600e8be4821f16345c68b8904d23a0473d86130c323a0c70082251a7d014601180070f7e16340418687072e0e64266857502161c4c1f3810f00a226bc12c8d650c9a42441dd8445103201b421940838106057e54e80fb8d5a2a62041ca9d000e163406d8cb70f7e008c085911501061b140af4083800e163406d8cb700463a9408584cb0f7e445402888211536294c54c871d0c86020c07d418186721a4a085d1c90215057e529818115310076566801d17a503ee56b8acd09e20ce43d982690f4a205a041c6f101061e948c7874881071bc45e982690e92060c4678c29208d014601183e7000e163432589b1071a113412c8d051ba5008e003808301f6057c01181c7153a08ac02841c7a01a102c3df85030c061fd40588adf0abe0e648ce40518106057c00380fb0816059c0118a5300a21efc88085e3106e08140e38a9a840b102c3df87370e16356c03089ab1fea221a0f0d0e10d220d420e5c6510e6e22b48d241c7838e2b5c566834b15c5071e55b924f070e2a4c47b88c507e2259a030c40b0f7e1eb4328873701623e2c1ff40518f5a1bbc69e8afd106e01842f140238816059c80685750c6235842f1883700a2003c011807119f20fdc2a484330f3a0d341a782ed1daa0ea2028c40b0aea358480686310f7e1eb43438f7900da08948f58433075246ac028832d200a1cdc85141b38f7e1fd47e1855707323e940aa41678bf615b406d80710aad057e00380fb179646f207dc083000e163436281b301f62a74003858d01b6020c36281b301f632dc8e087bf14a6059c301810b0fea0e640af8a9904d2140c91c855f082e485c73d4167a22a2a6419c87d1249e143c3d982691bb6059c56b8acd15c63b8c55f41c5983230145c88ae9003b09a400e41b3800e1efc4af91150f5a13ec8c18bcb0106294c5e58a9917964704362818184d2)) (q (ReplayFast.packedGroup 6 0x36639b87bd0fe201443d688ad0b4e2682051c7bd02761d3c28f409b802a00143de8649001a1eb400080a3174e3d4c0148d06806346ec4c84015800a00342ea8015106e0004377809b01b248d401c8031223a07fa018c5d5034e04ec8cc84fd245225247ac8d03078e2ce41f683db084a05fc61782451b522a4c33288c110c200c408c86ab171a2ca419c80f8806300c4141833904d22ca460b80f9870a0dca06cc09b000a00342ea88370002005423c90071a221b148e081a70276466427e89491a060f1c59c83ed07b6109461782451b52294c01887d1151a09a45948bc1181e30641c285c51e4900c673d8d69198a0364018409b800a00342ea88370002005407c870702be06aa01fc5c50b862be201cc7bf21d2180c9224015801a00142fb81b0801b00140068c63025a08741a9804b068202546728f9704bd003600287ad001a41ec2f08f9700760bf400080150072059c13d924f13fa1ef45e79101007e294c54d8a2900c22a72043cd3f1c4500fe5e78b8b164e3aa460a838506460e2c47c85eb0fe500e60288223036242cc2ff8184802b00143d6800d0076178417e907b179e3e5c88091c10d8a0624927801513fa00e401f80870136190407d8b2f180a306408791e881f719048808061162e13c40eb409b979e305c6018b2d06721ecc27883851b5d021e5e78b1117d22f9c030c38504a100fe5e7812915ed00e68e08bcf181e2c9c609877d1829005600287ad001a00ec00085e105fa27e483d81b1204617f400a913d01961d040c64015800a00342f08f9720f61b140c48223191e1eb401d81b10bca2a4c53785fd07ea135c8f982fd204647044fc87970fd21fb40888fd109163f347fc9119086a49f41fc840d22260d4408a81bb112e2244463889b20ca2fc46e38b12801b0034030803f000a005400680391362018473087bd220203ec13d809b1382021c4da40db914a236c45e810b1729029e5f086af17d1026e4d8809b14be021e3de8a931506021c414923116c2017c60d409ba49e01443de808320722f4c5f0920d17ba2e7c5f48be70c8210fc6f3871b12d61fcc2f28399013640342058d3f1b9e087c04780a70ac2036c2c9859709da05fc3c181ce81b7190445388a9118a236460e91570dad029e21f805f121e22cc46d83670dad026e6a38ad10db501860028015001a00e44d88e6100c21a9c8e08d7509ce13546dd40618b1a0184388832f14de026c5e08bbd178a0b0c38d804715861fdc42987f309aa3ca204dc08320722a0c2788a93079e021c48c85171c5e305a043c09b1a8d018606d924f220201845e08bab178e2e7c5e289710e3a09a419c8eaa80c3115c541806109e2021c04dc7bf10522a6a043c3cf2072351c1b5923112322a547af8bf280c32fa45f2811317cd00e600a806114be0054002800d1362163404d91c10a1e2a0c01c8a93079e2a6438580a90d46232444c8c3f1a8e1efc88b88a280730014006870b015229ba011cb6100bd00365148087014e001400a8001001a1eb4011803900a205aa01cd041220200e406d4119a502304a01cd24f153600e45e08bab173e2ef44b88dc7021f1ecc19c84f11f3900e654d82a1249e2a0c21f8039181e2f8419c86430f6613c47cf4039983e4052011c0390f7a03ec54e8385249e40e488080230d5e2ffc5de8be118263aa427890611df1008e1c2924f2082014c0118251026103ee5b48b8f06621022043c0050002005400680a701f2021c35a87ad0f7a192408740b991b622f43d2877317ce195c3694087a082021c05c9053165d02e688080fb18362fa460c8bc7172202e46024087810e2cbc9458b2c810f41048808129070a04940438c1b17d2306405c8bc6810f410481c9101023204c4191877d1782021c5f2412997222e343be8b8e814f001400a8001001a1eb405387e5025203e431082ab0e5224c43c985890dca1b9c23282bd002600a40f0845921ca40da094c005002a0004006812900c200e63818038825300540a086b5002a050435381291451017e45a88e700bd05061048d9f07ba1cb46b84129953a440400a9039000a000400681a314a60e1409483230f4a005481c91010e06485c4fb41298e0648345f48be5013e0c8c1348c35187a3a646f64125a07230145d58bd302522ff2053c005002a000400687ad106e309c377870700720054030c06100c500e6927903922024704529803900a628a419c83850492027c27880a7079e2a643d9875e814f07b45e0409fa41a42145f44053980e30545de8b27098a0e14842400d8276177c006814100aa014c0598f8f219d014e04f8dfb029100e681c8c0517562ffc58b8bfd098a0c8c3d1838513ed00560028265002a00e402890b32376084c2ff8964807300143d690d70e1631a438a85db0446049200ac005036217fc2fe8265044632140028265209a34740d885e514a61eb486b9101002a1c646ca80390f7a192435a8ba701461e7c1de805280730ce4568898107ea2a0c54d8a990c86472c05388cf087e1d245e34015800a088c2ed8265209a34740d889810f5a435c88087070072005484e82da802b44f439d8015022106c6132822312ca46ec27284e309a63e4c66d8fd10fee1cec19a418d812204420c4c9f90f5a00ec7cb85e102763a941ef8d2f07ca050429580550f2a121c2408fcd03e210d40e885430e8e) (ReplayFast.packedGroup 6 0x7563bd81d524c107b625c84bb0fed079e303873d12d505161ca8399028a02440e58cda828b17840a28c5483c316743fa87f303ee0c444ed8f8f0b56124a0a1c1d702850256095809482b3113c5e8414583a6040c0a289451f1d03ee07d832702b1075e0148b4681f7088c1328c6b1fa203044e28fc481f303ec07c8f8e83ab08d449641cb8e12008c90a41c789e2056a08bc701022d05262278c61056a1e640a441c5804e067a0e0c39b0fed06e63e883fb145506de2f28762836718fc46288d1155a332a023c6cf111e3b1c10a822512fa011a0d8c60708aa1fe20d6c65b102a10ca003c7bd000d012e847804a824318fc09041ab8d562a820d1c7b304d506563d5905a83271eac2ee418d8b5a1f220c5ce1b000506263e781ac830b102c34b417f9b6a3eaa0b6c6fb232505ae35a8b3c82cf1e8c4a7415f8f520dba0adc38705fd0566132895a82931d643644141844a0e8209dc7bf1de904de7f087f08263238410587290e0a0cbc19583330ece3a1c1cc87f31fba1e5c3c589ef0c123d045c3412994160e1c515412589e616fa08cc2650bb617d471341118f560442024c049226d044e3b58769039a10a429441118e163142087c323240502c602081ce80930124058410b89f615ac78c40a58af20292083c14702f903fe56a89ad0b420ed467e40f9a20603e207dc2230bb6252a07cc223132903d62e289f681db0fac05340df966e00042b840d999b60e8205ec50701790136633804d1bd502f63df8aa6816347146a180b50589029e35a905e8147173c2d8409f8e4e40040f9823b0aba1a7a04dc0b32129022661783e30e9d01e658f85c3161d001e32881b7000d01660368436803302bc00c4053847e0dc405d826e803301b400c404f86e23d4a01cc6bf1ea900662668438800f1944003879e802b046c0c5400d8e5e1ae407f40078162169c4344005a442008a001c005067e0034631800524e6001419f80072026003409b839d002a1efc4b687ad00720ac415680191666000c2af860b1a7e0e546e78e8e807300543df8005067e25b43d6881d1116013c11a8b331a161e7c65e864b1e850056002833f12da1eb491e8f41072a00341ce88e50326014c48182ad0562393c6aa80b70802016418580610e561ef40b6833f1e8200e400a83c50d8a0f6c2c490b080c312c425787f680b3435c1738fd080a70014006805320ae0cfc91e839511ca3d0415c89d080a70014437800c80732234608400d800a0cfc91e803920da003201cc00502da0cfc7a0923d001a08d4003804f1a16313c82b82bf0e0e47340e04031977a2ffc21f8c12805b1cf4853401587ba3b12006c81d0009001e4458005800a003400a907b000e180c8e4802d18c600c402c402d801a005400385f32392180c3df800520f606543f8840b18461fd2003c005002a0034003802d006304b41658c63043a39dc04a8d04805b001400a800d0baa1eb478580070f7a001400a907b001a17543d68039106e00048b68051006239dc37781070b12351c02982451be201e40a18687005a0e645fc87ef099a087c1d4831f23ce022470a8331014e48d454d8a29153a2a4c2e1806081131a9c54d8a29152611ac52940799cee014400087bd0baa1eb41a7879d0f36341434380952012087c05e890c80a7001400680070002005473b917e805b1fc43f986070b523d3466d4007800a005400685d50f5a3c2c00a800d000a00b4096821d06a645b4003402d8072001400a907b001a1eb48b6815b23821b14029809b221e36a4016813b0b12351c41e8e81050a33b2016d07b22da4704362923b2226175441b84630b161eb44cc85891a8e35bc0448e9f1d0236dc7658e95046203d404f80a3101a3b0403c80d9005a16a481640d99e9a075424390b081473b443f887471bc23b0204fc7950b5e1fb41b08eb681371eb4002800d002a41ec01c916d00a61b148e08353027616246a38e43069a1e743cb918304f23a02044c47708fa089a03cc3b11ada110202cc7970f3a1fc486e88350fe9014e2fb8c6b0c5e259201cc015001a1eb41b74015800a012c00a40238e761ce40654015801a001400a805300720224002800d0baa0054029898300b2351c2c4802300a220dc03c8021001e02bc899826d1f5e1e7466082ed069901e600a8005001a008c3de809f0e7a228a02cc40f0135008e0448005001a0054029898302b2008c2ea925123821b142c6809b0b12351c6db805900f2027e3f88607114501e62ea9251218601e4756832d185a18048a14079863e17e202cc0590baa20dc92887950f2e210404f90dd1d961fb430387e900f23adc6e78e4f1da6079c75683a712ee0bc47678d4908ce037a04fc4b301da0ed40f0409b827641641f683db072600aa044c00d000a1e24018800d0f1217dc00a8053000a088c4b284e509a63e4a029c005001a17543d680be804726c400ac00d000a00540118603016200e2011c015001a001404d80230f7a175441b800115b6014438c90bb0e5e1ae4044919a8047026c002800d0baa00543de87ad184e194439b8afd013a028c9278d47223a1fc406c85e50d3a3f5435383f901f21f44029809f223a351c546810b01f6008c58140fb849203ea085cbf5164a1ed47ad40fb870a1f444878d9d1d4e2e8c44e8778813f1f4488e8b11070a027a07ccb9116d22e245bb80231715)))) (q (q (q (ReplayFast.packedGroup 6 0x54657f8e730556349a00ac0bd00d21b2c11b823506fa492c38d83eb0f860f744e38f3b12160f9c12786710cd610542ba8ad90f520b3c11787bf1ac23a2427c8e0f002a1fd441084ed1a8217940a881830402070c60d8bc7057a30120e1c9810e060b3c10f8b03157e070c17f421fa2fa0b9a034c90b00da15d49258ad9043e01a43df8f79097612c4218421f808a00840b2825506261e6c88f858c82cb00841bb825a80d31ea43e1804524962b64485806d041202f412b83711dee15d400187bf02ca1fc412d860b00d24362102c48307ad02f63d48205082a109433580bc842327a43568ae8840b242c0368153004a007c283804503aa0c4c3c981f1a27e3de20eac027003e00946b241c38d5a2f1a0a1c6ad17d104b633d867507de25640578370812b01d40a140798f461be447d404ba25230aa01fc03f000608c201fc079007e16e44f380950c0a25445cc804b11d61c1c3608b511072391c19182a8809725445cc8f73040a00fc02587d30faa2e5c31f8dc711820ce43d988030cfe0d2c2e484ef1741025603c803f0b7208144f387132182248404a8a3b04e2040c19540958b7208144f387131242025412882050b72279c389809521822e742dc820513ce1c4c04a895106ca00fc163800102060ce401f82a10b72279c38987dd0f6e1a1c1c58a8506da170c4338bdf11b234d203cc079040a00fc16385b90422279c10f812d124243043898b7503860cc40f8895123d22304458874903a9087e1a9818b0c09084601f82c7040a4474096836083e31abc5ba41d596e2170c5c141c3840a00fc16381c316e6170c5c2407980f2189401f82050e121c3c3898b4117862f34182834302070c8c12486af08d501e62dc89e713f900fe01f8253040a16e403c81d50e2e040c7858e71043e08443c68023139101e603c89fc83ab00fc1298717040a16e47858e710f1e1e443c581f3108207c46e781d486632e045b7432b96ae170c5a2425386aa01e61298951067e00fc3d38205160a40ec584834100f2162c2f4832b12420cc438e86a90c821f4c3ec87d5067212b43d982690e92205c46788d1118623a460e86610e96092c28983d484a700fc2dc8938807f00fc88e87b70b721894102922b16a23d9c41c8605031625445cc858d095a228c129843d0c0e15ca1b0cb770b862e221aacb110b862c82096c12d03850d4e1a98b6d16cd0d4e2e18b64869719fc532434396f62daa1a0c205160a00fc38789c2867f2c6c2e18b0a86632c742e18b0c86572bcc2e18af4840b2adc2dc8aa90f5a081480e8ac4840b2aa42658ab7000642bc1028331159625441954331956e16e47968b7c86572b1c35787a7156e132c6e388c311ce46541b7884e800b00143a042b5856a20cc60842cf80062d7a01ac02f006a31ba0fac5811f75074e2d285f70e2e17643c7878b0b6202743fa81f5063a074c16780931d6a44ec07782f68587158c51a417189e60b0a03bc07702e10c969248daa84af0dc491640b182c202c210bd1c315e107066998ab2827f179c94240c18bae17dc27e85a1135a03046108d530c663e8c0f589fb0f0a0ed409f821701963c4401181c0849f095c127802a86430a1c14e8cba813f1ae404f43178df24322185c4ef04150c0635786ff021e258c8f442ff87120aaa0a8c54d0aa63c7a034c54f0a963c7a004c82b10ee14ec253800902a100ce01980691fd6035c6ff42af855e0be2051c62b230a028a17ecf5d033e40c2178c91704aa1e6c68942ef9f06430c7b642ed91fe0ea216ecd59140d060e16e8eb10ce500c65718b8b17fe00c48fc81831bbd0b9e6048c0d17fa41fc8e88c0a81ab1bec06a42dfa1ce403a16ecc3b02e50b6e38a864f049e19e216cd1791fbd0b462e9893885971e9c01d42c38bce16fa052c5d701490afe716885085071afc3d484d91f6a0f9c85e87bb07c2208c3cc879306e2420c7a240a19f7e028414142bd8c8616fa15cc70d0d7e45cc68d911b22590a061408b7c856f2bc437e8b6285571bf4703908a8553091442a42a58a8a09e467a426d84da09e41488c9a84d709ac43e8cc28507477c0be4281a0661ddc7ff427b989221247f4427196b2170c5a44205840a2c1c2e58aa284df0a7c31e8d0c84d721f4658426584ca09aa136cdf9050a3262135c2d1194e328a132c28b04f20a4465c42638492286a12fc18316a904e609c920a84a329ac2e18a88847f1f443e68a4e84671e8c2e4823284632d6c2e18b4a845f2bc41c28b34845713bc3d8898c844f2d6c7498b4a807f00fc57d8b06842709048e2420b8f4631b2103d093195628220d4c1a91f0908162e184c2840701fc03d82f683ff01f403f807b239e0be20e9c5d9226642ac06541cb80fe46b2093c1271bd105664d28ddc825b1c242f0822102b10256096821d21c602546728206828b1c2405481cb0289026610e85e10132074c03e8e0f20ae0e6477f83a9023e07cc6e741f78f2a17d20e5c211043e1c242f08f4b0b3a072c7bc4145a0ae00040a241f38c0e451208fc5e118aa074c08f910a828b1c242f0905705fa0e941d48f4b1dfa0c3c1cc814503ee07cc012811f062e112459841f78e123d2c7a681cb103d078616692528207178438b8e710b3a3c2c3c881f11e963bfc04c8ce503a6040c0f981e1074d07ce88589c90fde1e1a0f8c395073a0c0482484bd0fe5) (ReplayFast.packedGroup 6 0x1e240a48137017e1e2c3fa8055013a22dc6e186e3065a44ec0738f3c82a304942fb878912ca06447e085cf03ee40420a4c1e50b9e074c78541378b9e17dc0f28125025a16bc22d8027033a46140598219127a3e4a096c7950a164a243fa41258bee173c8d485b3026e1e3c2848ee7096e02fc22d411189e213bc5aa921b1699037e5aa80df169903ee30384b703d5038e9338b6281bf038c59f40cf87c60202060c57b0afa041a05ec4b91acd020605e8a37010228fa05eca3f13ae1b0451f408181021c6c3db895114721aac31f87a312463b740dc8f071ee628ac2bd8a31145e1ec42778180810319744a88a390d56020451680bd0df23db41ca87b314561f4419c8f071ee616042bd8a31145e00fc06f84ef0c2a286c1658128817b02f45168081947e03041ca8a370dfe3db438d80fb010204447a480cf1471044607d8a1b072a3db438d86ff145e0f3c0b28a390e8a1ee43978a3b146a0c0451e40fb81f6054451740c1946e28fc096808102a228bc3db8463124624442bd8f49147a28e431f8149146a175c08880c1023a07d451d8a331462179438e8124829305445178f49147218fc3db8911147a1714564871d14761c2c0a441518f6e248c0a88a39105e1ee48628a3d146a28c41618934825b28fc3db8a370dfe04b451783cf02a2199c51c88c90f72431444c8a351fd228c2096cf89147d03ee1ca8a3f0f6e3db438d812d03060f1c488857b1e9228f42d08a390c7e2b2451a85d701f605fa096c6a70259060e1ca8f6d0e361bfc0b28f49147105960d58c9d0d45054631f86ff08c6172462488c1118e22c40a88a2b072a1fcc38d81aa82a31f441b2863f0f4628fc3d98339100613bc2788a311466250409488f8829318fc3d18a2b06721f443db87a70f661bec0a488c1118e200c47c81290152270c51784f11465052631f8c491f0e28ba071c1bd1475025e11d8f9505e9024e40380328097444433a40378ba61c3c41b804b1c1a00dc22580971f7a024a01bc4d9006d02061318a36806f00dc387804b1c1a02042e98493091a038c07289c48103065c040916281271f9c040c7910705012e025844f0ba61c3c04080370ee102062d587e70f5a025a025c70f1f021c3c107878f10360dec2e98bd10b6a01fc02584dd09a2138450283a7162a08b2025c78f17a2206c01b837b0ba61c3c24680e501c60e9a01bc70f0ba60524040819911d642bc20c832f006e0bec17a8093055a3974894876a806f020438785d30fce23ac85784190332052401b82ad05d2012a01bc32f0f22106438782f706fa024c29980368103052438785d30b56111c04087e70f220cbc69c837f0706280404984e102a102060a4844b088e16ac040870f004a00441a38d7f1a720e0c500832901260bec2e988eb215e36fa0a4c1490ba61c3c11085ae82930524857809682a31c3c17b82fb092a0ac472b41198232275c546412d8af63c2208cc7cb020f000c51f41059f6239d41d140f98fe203e43ca81188203128403b40ed8f561efc0ca810506920e5415a40bd947a1c3c51f8f6901d228e451b80ed065e098c12e86ab04d21b0c05e40ed9f3228fa074c6bd0f8a1e4c3dd40df81da1edc0748f6d0f4e0e5406f40ed945e0b1c51c8f73146213bc3d880ed14561f4413183390d56082a076c3951ed903a6517803f0b7a027451940df94560e5c1c587a3070a0ce43e887df1be621ac51d836d053e1aec71d800680873a6402140bda3ee389205dcbdd19fe2992043c70b117501a62a6810c80ab17dc04e831d0fe9010e19a8dcb2141010613987bd134100e63d480410f822e4c56c831b1342140c0208ad91e662ecc3d487c30836010c3e08b930636029c4d08d9f00721f94076800500061cf47d480550166141c034842113ea35e451f821b0a0e041a034d161147d01563e080868083001402a871b00d201041ff406980aa1efc38d800504ee3e0c3f94055800a01a413b90c300a901a66cf8039000a3a646168dc104f9015602a806919e20a34722406985360a3c65a40559d5e335414a8e3280830c3c1398cb2807300144db91db0e2a19241868cb2800b1f0c00280390082010e03f807b0086014e38a82f88087005c03d807f1c120b244bc40418072001420d8d9f00a619dc33d88830c9a193c05d80690fca1e4c3cc8faf0722004475080410daa0b4c2af40419f5e010c00880410f3602f44c98fa923f601548ec40bd9eba456c17e838f23b102ee00280530cee1e4c3cc806b00da37bc0a981f080a700e420a83ef084a014c38a80bb00da0e447a78557017a46c41d140bd884a10541f7803900a61c5405d806d07223d3c2ab839f1abe0ffa05dc95900d303ac07483a880a710941f78415000a1f0c33a879b06e227fc080815306a228fa01cc00500722ae420a83ef084a27fc029837102a638b47d74053800a00e41f78425157210544ff8f4f0e1a3f2c20d87c300fa01fc00f807b015e0be4096805300de02c41528960800b492c0228ad9000a01a415f800480d31b3c0b24005a4962b64002922101761efc734858c800b242c0368005002b47bc80b400580d20fac3e183dd017a271c79d890b00da0f9c1278dfb0d9608d411b84150aea492c56c871b002a14cc575831d0aae00140378ea1222e358491e80df040a3fec3b782cf042200fc4108aff0172233c0a891d51835)) (q (ReplayFast.packedGroup 6 0x1e041c28316807b00ec0a6803d08c6131452e8a91152e30e493c403d89de00ec84082c7237201dc54789430316002c87787d100ca3bcc01e89d480ef00ec84091b90006275c35387b700ee0fec005407784921f441c2820b152e296c19181030556045c775826f152900ce8dc803b000629b45338a6914c2131431f87b114aa062c00587d100ee00cc50f407785a20b2c5318e65141d00ce1c281168013000c027803b13ae017c217842908461edc7b9920706f20bbc01985e51d66495403c839f00ee32fc7358e671b26002404940338006013c4eb842f08520bbc92a8003009e00ec4eb805f085e10a421187b71ee6481c1bc82ef00f20274001871b1eda0e7c1778089195e02ec0198077850a0d746414033a3a632fc7358e671b26392c06b84a903b601dc405803281770e546d9409d8006013c4eb842f08520bbc3db83770d0e027414282a71cf1027667387ef19d5022664f82851bfd01e666782851ca5018e02f804f0ac200ec001818b1ee615ec4eb809d007e02ec35387d10f4a2a145438a8b14e618fc3d983390df213bc242820a80bf38f4001404f9e0e000a01dc7550005009e29a84151c71002e529800b19260272005ca53004e28342e3805f14a2002c11f8a4f0de2018c0278a45007623ec45890c50e92293201dc04f148a294c3d2803a809f294c03c8a43009e1e8c0c4404f80f2290c031805f14a2002c52786f1047e009c50685c714a6061c47b88c5031a292c8f48a1d001608fc02f8a51149e1bc40138a0d0b8e018c47c880511f6233403c8a43030e145455e8a4102da013c526407980c6017c528800b149e1bc411f8027141a171c0c387a51a9e158c27788fb116a01944ea8f63010204541e38079148e022450e82f1215e292c2488a408113018c02f8a510016293c3788027141a171c11f88f7118a061c52982ff23d21c740c08a4a80f306a44dc406380be29440058a4f0de2009c5068a530fae081c09489511ee629345228f070c861c742b080c1026e290c5208151215e291a005c05f14a2009c506818714a6002c3eb87db040e04a47b98a4513ae3c1c4d885610182292c521893502a229046a88a468017060c529800b0d82292a005c05f14a2009c50685c7030e294c3d186bb149a002c0318d1704660c5c521824501821d0c04040638c7e017c52886f9004e061c0318a4301822b542d0843d078e23b449f866080c7017c52884c51ebe0f3c522861f1a89002e52986bb149a1edc520800b1a2e35447b8400b948218fc02f8a510df21e8c3638027141a171c52981871252249403c8f75062e045c7b188b1048e092c50e8081215e064c5238a430f6606ac27b83cd0e361c7c779900f067a179400588850b25017e3aa8a52804f294c0138a4f247e017c7b98a5280bf29145288027149e294c02f89211481017e02f8a4d004e293c52981870f4e018c52185df031a292c05f8a1d1b8e258c0874063898a1bec2e2818714a63d7c2b18a4b0c961c1c3608673078e272c5778897087a20148f0882680bf009c527861114a6061c70586510e6e292c0448a5100be290c8628063148a27242b189351481022635b846e80bf3d2452940278112017c0138a4c81131e8c3d28a4b019e290a02fc95114a5013e529818709223d24521402794a61edc0138a470b76013c52284f30bce017c52581951482203c8e88a431222294202fc027148e013c52285e709e6190c3638a531256017c52891d114821b041f3841b05960fcc7cb882304ad017e5228a5312562574074871b02e22902027ca53004e291c2dd909b14a6292c0ca8a41101e00ee2b48a42804f19f43638a530baa009c52285f10c0641bc7b082de804f175432187cd14a61edc49587b1011200ec0148027024e292c0278337031a294c3db8187148613bc2b188f311d640f4528805f1481049e0148643030e24ac09c8a410322030409341398a121844529819512d200fa044c6430c22022452581391482065401f84fd06e9065652982cb143a0b5c528907b010104e60c38139032309ec521403b8076022671e8a528077175452987a71496022450e803b2456290452884c50e3a3d7c6a28a4301824992044ca4b01020b1c3088a530f6e061c4958d050112290c01f84ef0ac60b5c8258a5120f629020c4c18d1495061e353818393ae294a0c0ce0b149905fe27e87c701fd05ae19683a882d31c2c1574037806e090a0b2c5d303e501a60fd806881b71f3406d41138fca044a0a8c5bd031101ce039820c82933c3480b404f8f52013a09bc6ad1591043e37d810e825b096431141258ace2132053c16b014d04661908cd9050a398a07ac4c501e903e637a816881cf2d6c67f8a3481b30e847f882251db5028e81f8a3e813b292467f8b8880ab1e242fb809d00aa08a46e18eb3020d015604e80550bee44ec05187f709ca336a051d13b09ca028c04e805501b1028e89d80550eba0c447b5409d80aa17dc0f285cf019202dc063809d227612ac26784b101f2061a04ec1e7018e02dc06480550bee07942e782290446061c25584b720de078431987f700061e54051839f004a43f4308809d085e046204ec82304c901562fb81e50f12173c4e6812502a204b40a485af00aa031c2558455096e41bc0ce913b0fee000c0128011188e0e7c8828dbf05e501562e785f703ca04940a8812d0b5e) (ReplayFast.packedGroup 6 0x34dc27e85d101fe149c8e083b3017e085c12e8e43004e10e40278f1d0741009e79a80271b0902761fa8b4d007e3cec1678e9116c62d2c1138b3509de1f4419c861516ba1ea404e89d510ca0f1c1048a3a813b2d8c37d806506de2cfa04ac4a50126000c51f8e0f00aa0324063860704e61fd43fb87950f2603ec39c84b702ca00fc2db85af1a2a06743f283a3004a004474c921d226e36fc33983c7064a0b3c5ad92351d2244e40a1907d1699024e0018a3f094a41741fd91e520ae41ac3cb8793006603bc10a837f06fa34540cd8a050c0e1fdc39988891d320ac427f91c10d8a0c92047c36905c1022602881e701950216303860910624292041d05d0b1900f60d0819f002200f203ccb3f1566021457840779e0e161c040406f80062624031cf070b0e013600180808093174c785402b801e00aa01ece03038a0e0200ec25f1669006e7b9801d003628fa00ec01b003a007c4b68aaf0b19007601e824d003a0f6c8348b42807b00741f683db003649d41bb8cd3003649d41bb801d07b641a400d8021009100768af801d1c22006c02688fd20861f9401e82031c22006c8af801d1dde159c1d480c312160bb420180f1086501362b38f070036028a024c567027a3fd41a6401d803a00f6752801b024a457c2b285671e0e0cbc19680a30d8a244c2758436803b410c3f28e111d4a006c09282f505f609d432d82648037159c75284fb0f563ddc00d85652086457c69b919f0fca048c00e804d00de080c01e810b05b60d143f280490f7e0252024c7bf009100f63f2840300c6075c17d81cd007a06b2037c06f0816101c27d8567003600748cf8f07065e0cb4616898b002901be0378ea50ace006c8af856500ee058421b87651bda12c4257901680ef3a9400d806f0ace15942ab84af065e37b2037c4fb0ace006c8af843300da01bc3df855a809b41e42ae908d08ba10cc6e680b700dd007600d915f1d4a34dc00e804d244613ec8cf84191e0a042c84890430fca39f41979073060e1b8c089401d80520072026c01b22be13ec73e9043233e00ac7828f7701d900ae010922101110076385865900f1006e047804d179600741ed83eb09f639f47bb85671d4a1744291801b0042022200dc01b044a017200dc70b01064714159801b0056054c0ba913100ed013602683a4811f007438580ac809b007438587ab0fce089410a8f771d4a3df45e5801d0e160f6c1f584fb1cfa159c2e885230106209402640838e16098411c8079856601e2026c169009a343c06581a10056101c0a991310ab500761f584fb1cfa3ddc2b38ea50f5600740498f071796020c053817f10423a44047809d015e1f9405991c4815f1b847528f7709f639f404980a707d600742b38f071796020c0bf8821015d02ce3df8240815f3c1c748808f07460e94193832d1e6e085485a80ca813b02740ac408f837e023a04ec7e5013a4712053c5671eee00741ed83eb09f639f43d5905d1656380c5a78e3f1f660ac42a48f51005502763f29137058a02d42444093803a024c1ed84fb1cfa159c3d587bf1e3e00ac099815300ee05e2049c56709f6417403885490b1900761f584fb1cfa1eac00187bf23fa3ddc75285671ef6047400183eb09f61eac00e84070826105478480831b060e54748808f012602d4196804104ed024e40a8801061e0c54179408f9ac6005c0e58419136a281c4f2831f01e900761ca87bf09f6159c2aa860b0ab62bac0018e7d1eee3a943d5801d00e247143f286e11e6e373c1d440498092004c10940898fca098441240798dce46bc3754077882a10948c84065a3162d8a031c64d224900f604780e10bc6159c21940398f82102c3d480a70d6a2b64324803d076e00e202fc0b3016a02bc19990bb0119017688b87bf1c46005439d8d3e809f3a646f68efa807b141c553403b8df206ac0d988cf11d2230c3a6828b1b4900ce7c18dc10745002e07e828280130e8c654914906f9000e0018c93000633fc00189d70d76000c4eb8063009e1edc177805f1ee6481c211842f0012002c01d803d006606bc63940338076185c019403b807609fc1428c7a807731dc14b8d888067037401d800313ae0de48e9805d00ca01dc6c78d8d18ee365c24e82910fde35f47f58d8b0066202c0ee83031b0d01de1008285190e1fbc1d240659b360a14645405d81ba080401d800313ae0de48e98f730e36403c02e8d8d18ee0a446be8feb0066201c4058d8710e204041d689eb111a364202ec0dd04020a1413c830918fa31fc63a83ab0d1200cc45c815718f221e402e888118e20eb44468c80807b000c3db839f06ee3c0a019cdb3057632a2005c04f00c6017c001803b13ae15ec01f80090f6e3dcc9038379085e474c21182ef0d4e1584019800300763dcc1ae835f06ae0d6c01e80650016118c2628a5d15222a5c61c80768017000c03c808914b2288c0c582d10596002c53e813f1425022627791b90076000c03b8a97144a296c37c818b05a20b2c0058a7f142a179c0ad407789de46e401d80030c7e08ac40188df1122229c28c81151116002c03b8a5d144e0b441658a8122ea285a03cc7d1186e0e5400540778c7e13bc242816680cb00ec0018a7914ea29dc51084c50df2062c52b800b05a20b2c3e88a71142213c4062403da372000c01d8f73007a29e453a8a77098a09240c580770016))) (q (q (ReplayFast.packedGroup 6 0x490c5ae82610df2020c14c8e251c020c7c015824b006e418c69880d100ef07a40458073070e03d202fc08100da00341048d9f2302209c212888908aa3244005404d9882311474287390fde12ec51d8e831cda190c29b8816808f020467f898b002e013466240318aea2e9420590f31011005e00680170062011c083800321be0136036802c808f01dc7238cff121500c601880088067458420586990d3d00c66d68017001a275c083800316c6437c6718649174a3ed470e8b3f0b06039c2628cbf01361a64774400d800602040238081218e0134006821715e21ae40268b5d0e0200241ca8b3506721f44908838b001a1a9c16782690f66371c090820b1182216c43088b106c624047a3853914761c6c5a6805f0029003602680331ed2278c12e898b001a0a64199802d801200b46e5400d80663da44c584a300663da40828655131602043f28ee10062078c0064033810201346708b5d059e278c355826904ba085c0198e24810732cc14c839f1fee0c941498134809b013480f8106809b1c3435f8e2d19fe01344c58086809b1afc4f1870d009a33e4096883e80df00241cc806f011101c664890b31b9d01be112816a8017010467f8b4d16b6179c03884f30016020c113400b80de33fc5a687b5130a01045ad85e70b7601c4279800b16c602345a5808f034e08740bb811503763d9444b8891112610f4469889b116a14f429f861d0c36396c24e83b1029e03747cd84bf167e211c42288430bc22cec43d888110fe338c1fe81a30885023e5a6804116b6179c279804e811b33fc0208b4d16b6179c03884f30107013c10e9050801733fc4c5800b0572020c3878711025e097410b80a100f23492041cb4d00822d6c2f384f30152013a005ccff13162d6c0058082810f00248448dca810733fc5a5898b00e22d7404184d90e1e021c51d92010e1e01045a68b5b0bce16ec27982cf17b21aac1348cd7123239fc0fe83c70c1e013c25a8756810f33fc4c58041169a2d6c2f384f3009e011c0a24083969601045a68b5b0bce2cfc90786ff194a225c44888c71ec649bc06f809f059d002e79d8b4d1c5a1afc4f1800b02622cfc4f1870d0082179c27983c3147610fc77c8ec91dae0704117818f097e273a038c04119fe2d345ad85e71a2a052c27987b500120e640278de3021a087475e81cf03a21cd462d83a90bc2089c05882e50a7e00ac44e88a501bd013e0208ab30b8200241ca838b009e2cd2030c1a700120e541c58b351d2200748db404f9d2200748a5404d80220752020c06300062d5201ec04905b100de0ed81df03b236647418ddb1a2a180c0d2402b8732000c05f870b065a00ac6e5802324fe1ba43c98d1880631ef401940278d8a19bc21940098006009c01b8a3f1c1e00c45b1803d20662d543e7804f009a0e941d18201044a0c9c0308215169a13cc78787950f2e1e2c3de804101060b3c00487f7004628ec37891d1167e2af4038837f1a2a15ba004c003006e28fc02683a5042a0e8c013803d00c23c3c3de80831b9e0b3c3c583270f2a01043c98b55169a13cc1128201009e1f3c0188b631c1e40cc16687e9010e28ec378871d23a22cfc55e807100123c6c8e086c51d0a09e472240719e762d6c7488227192901860018037009a013c0138b55006228fc70787bf07f62cd400d86871e7625844e082dd038d013e0018027006e2d5401e8b5b0bca179c3fa87bf1699013601e8031000600dc51f8027074a0e8c11282151d320cd4188842a807b000c01b81bf147d00c601b8027000648cc51f83a300e21a1c3c98b150e661f943fb84b50dca360c2f280610ece1e5c1d28215037e11a4167804d10a20fd45a68ec71c1e2d54279803101a61afc5a68217009d00c651d86430d4e3b1c59f81bd114e22a446288d90d7e03e410b829f183a0df401e803080e311a401b82cf000628fc91981bf009a009c6e083a5209e08543c5897d0856167461380ab0fee07b43b08a3b167e12d4340843f16a9013e1138af116ba1c046e386ab041623041ab83ae809b0ccc0a04037809a42e47598f07004e16142bb8fa70c1d009e0018077004e11a400192331d8e024c51f8e0f094a00dc038825d009e3f7409891b30c0e18244e9808d085a0992038c6bf0e1a422458a404f800628fc04980271d8e48cc234821704ba43dc02782cf21863bc41348e16809f1fdc3038b14806f0b3c0018b3507ea2d3451f84d90eee00dc387828313762f6451d833b042e097457882a1009e1a9c7f2876705821d1c70b86851c51013e3e88b4b16ba0ce41854027800628fc02884a5169a024c7078055004e1a9c5ad8e9105022d8c59a87d100e22cfc3bb85d3010a28ec02786f1117a233c473808f0d8a41143de85e50fe6325438d82010391023e0018a3b0de21a9c35a89cd07ea0b3c321871d0d1609fc04740859236057c36240718df6131473980f50e360c7c3fb81b70741014679d91211ac5009e01387bd0fe61cdc38d90450c12079c0018051094a2d340498a3f1c1e01545ad8281009e021403880cb01b20cb418f8bcf16c615f4047d2351d223cec05c87df11ce21643a68af121ee0a4c45f40718042005c038810506490216042807d00fe005c04740858c12014406580d9044a0212027c5610ac605fc5a54027800612945a68093147e383c02a8095013a1eac06091211862) (ReplayFast.packedGroup 5 0x33fc5b1401f800628ec0048395001e00fc040838b19fe3cec008caf110be2cd2007c0230006039c0408009000a0034016800f073e08746a6806f005e1ea438a803c801f000c0408009000a00341d4803100560044017806f00fa003c00f807b12ae051c1524011865a1ea40298049243a350c32d8011093605ca015c03107520c7c00483950006020400286a7001a00cc037802f0f5201240158aab1d2e018c5b18f3b167e3a4407a4033931601d4359858c8063000c0408005001a1404017806f00ea07fa016c03f0006039c04080050d4e00340208cff15a22d345b182270bce013c10e809907522cfc18f80d48047000c0738081001201fc18a802d05c60e641ca83a91f5a0874112894d004606c40208cff15a22d342f3804e805b00b4019807f000602040048005001a0e540378427006200ba019c00301020014217800a80630b6c1c69104805f33fc362402d80fe000c0738081001200141328e1d073e0cb41368dcb005e181c1358617005900be00180810012099470e8005001a010467f8ad108522d345b18caf0bce13140278099167d00b62148cae802f15d40fc81ef15d6107c0bd4005801a005c143827f04f209a41ac802d006e001419281191d46011475c80eb1e7e4534704833519fe0c441678c5900620d3c0174005801a005c143827906b200b401b835d04fe00cc6d68da31d72409c00b828704fe0d740198da303f2003413c8359005a00dc6d6804504d2055424d877f059e00146ae80308067003400b8287005a0d741348285061e453474c8e09073e0cd441880cd01ca03cc6448c65006a400c0b18de31e0e00ca01ac017050a0a1c6508c6f006a06d401d8c9703b203da01dc017050e0a146748ca106ba3224133805b1a2a042488682d502fa33bc6de854703be127c0394037853232cc71b830f1f2100b6001802c806700cc167402d802e0d74134827f050e020401b8da3065a33fc0164037806e36b47fb83a8806f275c196801704d200b6167898b005900be411815c802f002400b829d00ce36b41cf8e01188618a414b800d0006275c1ca803713162cd46d98e4d005e43dc12e88230c963f9c8c082090e0e012c3f587e7051205bc23d85a3023500be1ca8db31c9a000c5b18399073e380406b8c431882311402b82c705d6373c0158d31093228ec032802f054601da00bc0030102005c662800d19fe01b44c58b63008e0b3c3d9805f009a00145ae805d01c600ea02fc00d16c62bc41918e59066a0c3c004404d80120b1c0408cff169a011c16787b3130a00345b1898b002e3314035806d1886310462283951b962cd424c8339009a1c6c071872100be)) (q (ReplayFast.packedGroup 4 0xc0408001072a005c2be91211d7634dc0bf802f08261fea00bc003010200042bf8009072a2cd43e883970732262c0068b63000a1a9c2be800f01ce002c00d8f771d4a1efc57882b7045e01e40508ab3222a2cfc19180f5003a3092007c22901490006001800f01ce00047b98b4b131602040048005001a15d400b8395072e1efc00f84cd0056010401184f115664454027801d0bca00b480b871b004d00b600486130c2e37646e2827f073e3792015c503010a180c0a4402780120e54001898b001a2d8c04080050d4e008c5599115003a01846eb886704fe1d42011c395043a047c04c83a90122010a00fc0011ee6000c0048395166a1f443df800d001e00fc0738f3b1696262c5b18081000a1a9c59f84c50df6007c38d874b1ce6239c748822f043a00c44518041222e036c51d401f801a000c0008f7316c6003c0738b3f098a02042ba8b4b1316001400a921b0276405c088822500da17940bd817d2356013c2a8812b0c6240140138cae801f000c0008f73131615c404040018006020400082290012001467f8583169a2d2c6d087a109de10b472083b90b9e179402740018006020400480050d4e0034073803f001e0e54000801f004633fc79d8af1056e2cd411783230fa203d447d8b3f10c202140a280611565008e0018081001a) (q (ReplayFast.packedGroup 3 0x1bc01f893b00a20042003c0090732002c0008e75047a3e0c00390350052009401080130632000c040800d102600540c2857500721a5476d805900320fda005c001001239d411e8f830caa009401080130f7a0c64001808120ce43341cc857d001e002a00ac001001239d411e8f83000e40d44b580690bca13b40108003010233fc409804f0aea005410e8f7e800f000c000823b00123e0c73a823d000a28ec32a802900421ef4040800d0fc21e9c3d487e324122d8c1fd8b3519c62d741cc810315e2025c03780711b9e010480680bd20221cf4414800b0d3625ac59f8423242500168fa87e1000d000600680050012) (ReplayFast.packedGroup 0 0x2c0018001047600247c18e75047a001451d8021071602041ca800700aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29825 : (runProg 6 (evenMask 217) (s29825,get4 s29825 0) p29825).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h64 h84 h94 h96 h100 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u26 := (R u28 (R u27 (R u20 Z1396 20) 27) 28)
  have u32 := (R u28 (R u27 (R u20 Z1399 20) 27) 28)
  have u12 := (R u28 (R u27 (R u20 Z1402 20) 27) 28)
  have u60 := (R u28 (R u27 (R u20 Z1403 20) 27) 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u96 Z3294 96) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s29825 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3323,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z758,(R Z4714 u60 60),Z758,Z758⟩,⟨(R u100 Z1792 100),(R Z5830 u60 60),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2438,Z7421,Z2438,Z2438⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3663,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z976 20),(R Z4880 u12 12),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1960,Z6758,Z1960,Z1960⟩,⟨Z2619,Z7628,Z2619,Z2619⟩⟩,⟨⟨(R u65 Z415 65),Z3866,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1141 7),Z5265,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),Z6911,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 Z2790 62)⟩,⟨⟨Z606,(R Z4300 u26 26),Z606,Z606⟩,⟨(R (R Z1497 u94 94) u125 125),Z5566,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u100 Z2285 100),Z7207,(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R u57 Z2943 57)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3408,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z799,(R Z4775 u12 12),Z799,Z799⟩,⟨(R u100 Z1855 100),Z6006,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R Z2480 u64 64),Z7496,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨Z297,Z3722,Z297,Z297⟩,⟨Z1032,Z4927,Z1032,Z1032⟩,⟨(R u7 Z1987 7),Z6791,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2663,Z7699,Z2663,Z2663⟩⟩,⟨⟨Z469,(R (R Z3986 u12 12) u26 26),Z469,Z469⟩,⟨(R u20 Z1189 20),(R Z5296 u60 60),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2177,Z6946,Z2177,Z2177⟩,Z2832⟩,⟨⟨Z649,Z4412,Z649,Z649⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z5718,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨Z2325,Z7242,Z2325,Z2325⟩,Z2965⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3458,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z854 65),(R Z4815 u12 12),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,Z6441,Z1893,Z1893⟩,⟨(R u57 Z2512 57),Z7556,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z328 71),Z3775,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1073,Z5013,Z1073,Z1073⟩,⟨Z2032,Z6814,Z2032,Z2032⟩,⟨(R u100 Z2706 100),Z7828,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨Z488,(R Z4026 u12 12),Z488,Z488⟩,⟨(R u121 Z1270 121),(R Z5374 u26 26),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2216,Z7016,Z2216,Z2216⟩,Z2874⟩,⟨⟨Z679,(R Z4584 u60 60),Z679,Z679⟩,⟨(R u65 Z1703 65),(R Z5745 u60 60),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2358 62),Z7300,(R u62 Z2358 62),(R u62 Z2358 62)⟩,(R u121 Z3058 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3589,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z914 u84 84),(R Z4859 u12 12),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1923,Z6720,Z1923,Z1923⟩,⟨Z2581,Z7602,Z2581,Z2581⟩⟩,⟨⟨(R u71 Z361 71),Z3808,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1102,(R Z5040 u60 60),Z1102,Z1102⟩,⟨Z2072,Z6871,Z2072,Z2072⟩,Z2758⟩,⟨⟨Z574,(R Z4116 u60 60),Z574,Z574⟩,⟨(R u27 Z1358 27),(R (R Z5413 u26 26) u60 60),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2242,Z7076,Z2242,Z2242⟩,Z2917⟩,⟨⟨(R u7 Z716 7),Z4660,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1744,(R Z5777 u60 60),Z1744,Z1744⟩,⟨(R u126 Z2394 126),Z7346,(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3352,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z780 u12 12),(R Z4734 u12 12),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u100 Z1797 100),(R Z5845 u60 60),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2443 127),Z7462,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨Z269,Z3677,Z269,Z269⟩,⟨(R u20 Z980 20),(R Z4885 u12 12),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1968,Z6762,Z1968,Z1968⟩,⟨Z2632,Z7637,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z424 65),Z3875,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1148 7),Z5271,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),Z6919,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z2806 126)⟩,⟨⟨Z621,(R (R Z4307 u26 26) u60 60),Z621,Z621⟩,⟨(R u62 Z1520 62),(R Z5570 u60 60),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2291,Z7216,Z2291,Z2291⟩,(R u57 Z2948 57)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3417,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u96 Z803 96),(R (R Z4782 u12 12) u60 60),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1861 100),Z6241,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2485,Z7505,Z2485,Z2485⟩⟩,⟨⟨(R u7 Z306 7),Z3738,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1048,(R Z4942 u26 26),Z1048,Z1048⟩,⟨(R u7 Z1996 7),Z6798,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2667,Z7719,Z2667,Z2667⟩⟩,⟨⟨Z476,(R Z3995 u12 12),Z476,Z476⟩,⟨Z1212,(R Z5305 u60 60),Z1212,Z1212⟩,⟨Z2186,Z6959,Z2186,Z2186⟩,(R u127 Z2853 127)⟩,⟨⟨Z653,Z4524,Z653,Z653⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),Z5729,(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,⟨Z2334,Z7262,Z2334,Z2334⟩,(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3472,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z877 20),(R Z4819 u12 12),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1900,Z6469,Z1900,Z1900⟩,⟨(R u121 Z2535 121),Z7572,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3782,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1077,Z5017,Z1077,Z1077⟩,⟨(R Z2052 u36 36),Z6818,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2726,Z7837,Z2726,Z2726⟩⟩,⟨⟨Z492,(R Z4031 u12 12),Z492,Z492⟩,⟨(R Z1282 u91 91),(R Z5379 u26 26),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2225,Z7032,Z2225,Z2225⟩,Z2894⟩,⟨⟨Z691,Z4603,Z691,Z691⟩,⟨Z1717,(R Z5759 u60 60),Z1717,Z1717⟩,⟨(R u62 Z2365 62),Z7307,(R u62 Z2365 62),(R u62 Z2365 62)⟩,(R Z3121 u92 92)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3595,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u27 (R u20 Z926 20) 27),(R Z4863 u12 12),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨Z1931,Z6733,Z1931,Z1931⟩,⟨Z2590,Z7612,Z2590,Z2590⟩⟩,⟨⟨(R u71 Z365 71),Z3828,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1108,(R Z5054 u60 60),Z1108,Z1108⟩,⟨Z2076,Z6876,Z2076,Z2076⟩,(R Z2769 u125 125)⟩,⟨⟨Z581,Z4224,Z581,Z581⟩,⟨Z1461,(R Z5540 u60 60),Z1461,Z1461⟩,⟨Z2271,Z7105,Z2271,Z2271⟩,(R Z2926 u128 128)⟩,⟨⟨(R u7 Z723 7),Z4680,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1751 100),(R Z5786 u60 60),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2403,Z7364,Z2403,Z2403⟩,(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z787 96),(R Z4742 u12 12),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u100 Z1846 100),Z5857,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2454,Z7476,Z2454,Z2454⟩⟩,⟨⟨Z288,Z3707,Z288,Z288⟩,⟨(R u28 (R u20 Z984 20) 28),(R Z4891 u12 12),(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨Z1973,Z6768,Z1973,Z1973⟩,⟨Z2639,Z7667,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z431 65),Z3879,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1165 71),(R Z5275 u60 60),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2138,Z6926,Z2138,Z2138⟩,(R u126 Z2813 126)⟩,⟨⟨Z629,Z4388,Z629,Z629⟩,⟨(R u96 Z1581 96),(R Z5584 u60 60),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2310,Z7221,Z2310,Z2310⟩,(R u121 Z2953 121)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3427,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z823 1),(R (R Z4790 u12 12) u26 26),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1865 100),Z6271,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2493,Z7520,Z2493,Z2493⟩⟩,⟨⟨(R u71 Z319 71),Z3757,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1054,(R Z4949 u26 26),Z1054,Z1054⟩,⟨(R u71 Z2013 71),Z6803,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2693,Z7770,Z2693,Z2693⟩⟩,⟨⟨Z480,(R Z4010 u12 12),Z480,Z480⟩,⟨Z1224,(R Z5330 u26 26),Z1224,Z1224⟩,⟨Z2194,Z6969,Z2194,Z2194⟩,Z2857⟩,⟨⟨Z658,Z4544,Z658,Z658⟩,⟨(R u1 Z1672 1),Z5734,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2344 u125 125),Z7272,(R Z2344 u125 125),(R Z2344 u125 125)⟩,(R u57 Z3032 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3522,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z899,(R Z4823 u12 12),Z899,Z899⟩,⟨Z1908,Z6662,Z1908,Z1908⟩,⟨(R u121 Z2544 121),Z7582,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z336 7),Z3787,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1082,Z5029,Z1082,Z1082⟩,⟨Z2059,Z6835,Z2059,Z2059⟩,⟨Z2740,Z7849,Z2740,Z2740⟩⟩,⟨⟨(R Z515 u12 12),(R Z4040 u12 12),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1339 u94 94),(R Z5393 u26 26),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2233,Z7059,Z2233,Z2233⟩,(R Z2903 u64 64)⟩,⟨⟨(R Z701 u94 94),(R Z4616 u60 60),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1730,Z5765,Z1730,Z1730⟩,⟨(R u126 Z2380 126),Z7323,(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨⟨Z194,Z3620,Z194,Z194⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4868 u12 12),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1949,Z6748,Z1949,Z1949⟩,⟨Z2605,Z7619,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z369 71),Z3833,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1121,(R (R Z5206 u26 26) u60 60),Z1121,Z1121⟩,⟨(R u57 Z2089 57),Z6883,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 Z2774 62)⟩,⟨⟨Z590,Z4244,Z590,Z590⟩,⟨Z1471,Z5546,Z1471,Z1471⟩,⟨Z2275,Z7175,Z2275,Z2275⟩,(R u57 Z2933 57)⟩,⟨⟨(R u71 Z740 71),(R Z4687 u60 60),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1756,(R Z5809 u60 60),Z1756,Z1756⟩,⟨Z2423,Z7384,Z2423,Z2423⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3382,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z794 96),(R (R Z4749 u12 12) u60 60),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u100 Z1850 100),(R Z5866 u60 60),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2472,Z7490,Z2472,Z2472⟩⟩,⟨⟨Z293,Z3713,Z293,Z293⟩,⟨(R u28 (R u20 Z988 20) 28),(R (R Z4896 u12 12) u60 60),(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨Z1977,Z6779,Z1977,Z1977⟩,⟨Z2659,Z7676,Z2659,Z2659⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z3966 u60 60),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u71 Z1172 71),Z5292,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2159,Z6933,Z2159,Z2159⟩,Z2821⟩,⟨⟨Z641,Z4403,Z641,Z641⟩,⟨(R u127 (R u96 Z1589 96) 127),Z5712,(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨Z2320,Z7225,Z2320,Z2320⟩,(R u121 Z2961 121)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3445,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z847 65),(R (R Z4794 u12 12) u26 26),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1869 100),Z6419,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R Z2505 u128 128),Z7550,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u71 Z324 71),Z3761,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1064,Z5005,Z1064,Z1064⟩,⟨(R u71 Z2021 71),Z6807,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u100 Z2698 100),Z7805,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨Z484,(R Z4018 u12 12),Z484,Z484⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5366 u26 26),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2204,Z6986,Z2204,Z2204⟩,(R u127 Z2865 127)⟩,⟨⟨Z670,Z4571,Z670,Z670⟩,⟨(R u65 Z1695 65),Z5739,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2348,Z7293,Z2348,Z2348⟩,(R u121 Z3046 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3534,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z910,(R Z4853 u12 12),Z910,Z910⟩,⟨Z1919,Z6716,Z1919,Z1919⟩,⟨(R u121 Z2551 121),Z7586,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3801,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1088,Z5036,Z1088,Z1088⟩,⟨(R u100 Z2068 100),Z6854,(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z2748⟩,⟨⟨(R Z543 u91 91),Z4068,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u28 (R u27 Z1346 27) 28),(R Z5400 u26 26),(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨Z2238,Z7068,Z2238,Z2238⟩,Z2908⟩,⟨⟨(R u7 Z707 7),Z4640,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1739 100),Z5770,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u126 Z2388 126),Z7328,(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R u62 Z3191 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3644,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 (R u20 Z972 20) 28),(R Z4873 u12 12),(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨Z1954,Z6752,Z1954,Z1954⟩,⟨Z2611,Z7624,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z398 1),Z3840,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1127 u94 94),Z5258,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2102 57),Z6894,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u62 Z2783 62)⟩,⟨⟨(R Z596 u92 92),(R Z4248 u60 60),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1485,(R Z5557 u60 60),Z1485,Z1485⟩,⟨(R u100 Z2279 100),Z7189,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z748 71),Z4700,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,Z5819,Z1765,Z1765⟩,⟨Z2431,Z7398,Z2431,Z2431⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3327,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z762,(R Z4716 u60 60),Z762,Z762⟩,⟨(R u100 Z1793 100),(R Z5833 u60 60),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u127 Z2439 127),Z7428,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨Z247,Z3665,Z247,Z247⟩,⟨(R u20 Z977 20),(R (R Z4881 u12 12) u60 60),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1963,Z6759,Z1963,Z1963⟩,⟨Z2620,Z7630,Z2620,Z2620⟩⟩,⟨⟨(R u65 Z418 65),Z3868,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1143 7),(R Z5266 u60 60),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2121 121),Z6912,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u62 Z2792 62)⟩,⟨⟨Z609,(R Z4304 u26 26),Z609,Z609⟩,⟨(R (R Z1498 u94 94) u125 125),Z5567,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u100 Z2286 100),Z7209,(R u100 Z2286 100),(R u100 Z2286 100)⟩,(R u57 Z2945 57)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3412,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z800 96),(R Z4778 u12 12),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u100 Z1858 100),Z6007,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2481,Z7498,Z2481,Z2481⟩⟩,⟨⟨Z298,Z3733,Z298,Z298⟩,⟨Z1038,Z4930,Z1038,Z1038⟩,⟨(R u7 Z1990 7),Z6793,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2664,Z7703,Z2664,Z2664⟩⟩,⟨⟨Z470,(R (R Z3988 u12 12) u26 26),Z470,Z470⟩,⟨(R u20 Z1195 20),Z5299,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2180,Z6953,Z2180,Z2180⟩,Z2837⟩,⟨⟨Z650,(R Z4413 u60 60),Z650,Z650⟩,⟨(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R Z5723 u60 60),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,⟨Z2326,Z7246,Z2326,Z2326⟩,(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3469,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z856 65),(R Z4816 u12 12),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1894,Z6442,Z1894,Z1894⟩,⟨(R u57 Z2518 57),Z7562,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z329 71),Z3776,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1074,Z5014,Z1074,Z1074⟩,⟨Z2038,Z6815,Z2038,Z2038⟩,⟨(R u100 Z2709 100),Z7833,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨Z489,(R Z4027 u12 12),Z489,Z489⟩,⟨(R u121 Z1271 121),(R Z5375 u26 26),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2220,Z7022,Z2220,Z2220⟩,Z2878⟩,⟨⟨Z680,Z4592,Z680,Z680⟩,⟨(R u65 Z1704 65),Z5747,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2360 62),Z7301,(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R Z3118 u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3591,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z916 u84 84),(R Z4860 u12 12),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1924,Z6725,Z1924,Z1924⟩,⟨Z2582,Z7603,Z2582,Z2582⟩⟩,⟨⟨(R u71 Z362 71),Z3809,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1103,(R Z5045 u60 60),Z1103,Z1103⟩,⟨(R u100 Z2073 100),Z6872,(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z2761⟩,⟨⟨Z576,Z4200,Z576,Z576⟩,⟨(R u27 Z1367 27),(R (R Z5415 u26 26) u60 60),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2243,Z7089,Z2243,Z2243⟩,Z2920⟩,⟨⟨(R u7 Z719 7),(R Z4666 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1746,Z5779,Z1746,Z1746⟩,⟨Z2396,Z7347,Z2396,Z2396⟩,(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3353,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z781 u12 12) u32 32),(R (R Z4735 u12 12) u26 26),(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨(R u100 Z1799 100),(R Z5848 u60 60),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2444 127),Z7468,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨Z270,Z3679,Z270,Z270⟩,⟨(R u28 (R u20 Z981 20) 28),(R Z4886 u12 12),(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨Z1969,Z6763,Z1969,Z1969⟩,⟨Z2635,Z7641,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z427 65),Z3876,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1158 71),Z5272,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),Z6920,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z2807 126)⟩,⟨⟨Z623,(R (R Z4308 u26 26) u60 60),Z623,Z623⟩,⟨Z1553,(R Z5575 u60 60),Z1553,Z1553⟩,⟨Z2295,Z7218,Z2295,Z2295⟩,(R u121 Z2949 121)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3422,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u96 Z804 96),(R (R Z4785 u12 12) u26 26),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u100 Z1862 100),Z6245,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2487,Z7506,Z2487,Z2487⟩⟩,⟨⟨(R u7 Z316 7),Z3739,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1049,(R Z4945 u26 26),Z1049,Z1049⟩,⟨(R u71 Z2007 71),Z6799,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u20 Z2670 20),Z7721,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z477,(R Z3996 u12 12),Z477,Z477⟩,⟨(R u96 Z1217 96),Z5307,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2187,Z6960,Z2187,Z2187⟩,Z2854⟩,⟨⟨Z654,Z4532,Z654,Z654⟩,⟨(R u1 Z1663 1),(R Z5730 u60 60),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2336,Z7263,Z2336,Z2336⟩,(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3517,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z880 20),(R Z4820 u12 12),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1902,Z6470,Z1902,Z1902⟩,⟨(R u121 Z2538 121),Z7573,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z333 71),Z3783,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1078,Z5018,Z1078,Z1078⟩,⟨(R Z2053 u36 36),Z6823,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2729,Z7838,Z2729,Z2729⟩⟩,⟨⟨Z493,(R Z4032 u12 12),Z493,Z493⟩,⟨Z1322,(R (R Z5380 u26 26) u60 60),Z1322,Z1322⟩,⟨Z2226,Z7047,Z2226,Z2226⟩,(R Z2899 u64 64)⟩,⟨⟨Z693,Z4604,Z693,Z693⟩,⟨Z1718,Z5761,Z1718,Z1718⟩,⟨(R u62 Z2367 62),Z7314,(R u62 Z2367 62),(R u62 Z2367 62)⟩,(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3596,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u27 Z935 27),(R Z4864 u12 12),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1937,Z6735,Z1937,Z1937⟩,⟨Z2596,Z7613,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z366 71),Z3829,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1114,(R Z5194 u26 26),Z1114,Z1114⟩,⟨Z2080,Z6877,Z2080,Z2080⟩,(R Z2770 u125 125)⟩,⟨⟨Z583,Z4228,Z583,Z583⟩,⟨Z1464,Z5543,Z1464,Z1464⟩,⟨Z2272,Z7112,Z2272,Z2272⟩,(R Z2928 u128 128)⟩,⟨⟨(R u71 Z733 71),Z4684,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1752 100),(R Z5794 u60 60),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2405,Z7371,Z2405,Z2405⟩,(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3376,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z788,(R Z4745 u12 12),Z788,Z788⟩,⟨(R u100 Z1847 100),(R Z5858 u60 60),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2459,Z7477,Z2459,Z2459⟩⟩,⟨⟨Z289,Z3708,Z289,Z289⟩,⟨(R u28 (R u20 Z985 20) 28),(R (R Z4892 u12 12) u60 60),(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨Z1974,Z6770,Z1974,Z1974⟩,⟨Z2640,Z7673,Z2640,Z2640⟩⟩,⟨⟨Z436,Z3881,Z436,Z436⟩,⟨(R u71 Z1167 71),(R Z5283 u60 60),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2141,Z6927,Z2141,Z2141⟩,(R u126 Z2815 126)⟩,⟨⟨Z631,Z4392,Z631,Z631⟩,⟨(R u96 Z1582 96),Z5709,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2316,Z7222,Z2316,Z2316⟩,(R u121 Z2955 121)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3430,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z840 65),(R (R Z4791 u12 12) u26 26),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1866 100),Z6326,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2501 u128 128),Z7521,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z3758,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1056,(R (R Z4950 u26 26) u60 60),Z1056,Z1056⟩,⟨(R u71 Z2016 71),Z6804,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2694,Z7782,Z2694,Z2694⟩⟩,⟨⟨Z481,(R Z4012 u12 12),Z481,Z481⟩,⟨(R u96 Z1228 96),(R Z5336 u26 26),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2196,Z6974,Z2196,Z2196⟩,(R u127 Z2859 127)⟩,⟨⟨Z660,(R Z4546 u60 60),Z660,Z660⟩,⟨(R u65 Z1689 65),Z5735,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2345 u125 125),Z7278,(R Z2345 u125 125),(R Z2345 u125 125)⟩,(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3524,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z907,(R (R Z4824 u12 12) u60 60),Z907,Z907⟩,⟨Z1909,Z6666,Z1909,Z1909⟩,⟨(R u121 Z2547 121),Z7583,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z337 7),Z3789,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1084,Z5030,Z1084,Z1084⟩,⟨(R u100 Z2061 100),Z6837,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2741,Z7851,Z2741,Z2741⟩⟩,⟨⟨Z523,(R (R Z4042 u12 12) u60 60),Z523,Z523⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5394 u26 26),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2234,Z7061,Z2234,Z2234⟩,(R Z2904 u64 64)⟩,⟨⟨(R Z702 u94 94),Z4624,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1732,(R Z5766 u60 60),Z1732,Z1732⟩,⟨(R u126 Z2382 126),Z7325,(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R u62 Z3182 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3632,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4869 u12 12),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1951,Z6749,Z1951,Z1951⟩,⟨Z2607,Z7620,Z2607,Z2607⟩⟩,⟨⟨(R u71 Z370 71),Z3835,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1123 u94 94),Z5225,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2095 57),Z6887,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u62 Z2777 62)⟩,⟨⟨(R Z593 u92 92),(R Z4245 u60 60),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1472,Z5547,Z1472,Z1472⟩,⟨(R u100 Z2276 100),Z7177,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u57 Z2935 57)⟩,⟨⟨(R u71 Z742 71),(R Z4688 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1757,(R Z5812 u60 60),Z1757,Z1757⟩,⟨Z2428,Z7386,Z2428,Z2428⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3384,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z795,(R (R Z4768 u12 12) u26 26),Z795,Z795⟩,⟨(R u100 Z1851 100),(R Z5869 u60 60),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2475 u64 64),Z7492,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨Z294,Z3716,Z294,Z294⟩,⟨(R u20 Z989 20),(R (R Z4899 u12 12) u60 60),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u7 Z1981 7),Z6780,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2660,Z7677,Z2660,Z2660⟩⟩,⟨⟨(R Z462 u12 12),(R Z3974 u12 12),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u71 Z1174 71),Z5293,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2161,Z6937,Z2161,Z2161⟩,Z2825⟩,⟨⟨Z644,Z4404,Z644,Z644⟩,⟨(R u127 Z1594 127),Z5713,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2321,Z7226,Z2321,Z2321⟩,(R u121 Z2962 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3446,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z849 65),(R (R Z4795 u12 12) u26 26),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1870 100),Z6426,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R Z2506 u128 128),Z7552,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z3762,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1067,Z5006,Z1067,Z1067⟩,⟨(R u71 Z2022 71),Z6809,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u100 Z2700 100),Z7819,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z485,(R Z4020 u12 12),Z485,Z485⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z5369 u26 26),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2207,Z6990,Z2207,Z2207⟩,(R u127 Z2866 127)⟩,⟨⟨Z675,Z4580,Z675,Z675⟩,⟨(R u65 Z1698 65),Z5740,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2351 62),Z7294,(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R u121 Z3047 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3572,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z911 u84 84),(R Z4854 u12 12),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1920,Z6717,Z1920,Z1920⟩,⟨Z2556,Z7587,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z342 7),Z3803,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1098,Z5037,Z1098,Z1098⟩,⟨(R u100 Z2069 100),Z6863,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z2749⟩,⟨⟨(R Z544 u91 91),Z4103,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u28 (R u27 Z1347 27) 28),(R (R Z5401 u26 26) u60 60),(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨Z2239,Z7069,Z2239,Z2239⟩,Z2911⟩,⟨⟨(R u7 Z710 7),(R Z4642 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1740 100),Z5771,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u126 Z2390 126),Z7330,(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R u62 Z3192 62)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3645,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z973 20),(R (R Z4874 u12 12) u60 60),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1955,Z6753,Z1955,Z1955⟩,⟨Z2612,Z7625,Z2612,Z2612⟩⟩,⟨⟨(R u1 Z402 1),Z3841,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1128 u94 94),Z5261,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2112 121),Z6895,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u62 Z2786 62)⟩,⟨⟨(R Z597 u92 92),(R Z4260 u26 26),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1487,Z5559,Z1487,Z1487⟩,⟨(R u100 Z2282 100),Z7196,(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z749 71),(R Z4703 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1787 u36 36),Z5820,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2433 127),Z7405,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3335,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z773,(R Z4722 u60 60),Z773,Z773⟩,⟨(R u100 Z1794 100),(R Z5835 u60 60),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2440,Z7438,Z2440,Z2440⟩⟩,⟨⟨Z267,Z3670,Z267,Z267⟩,⟨(R u28 (R u20 Z978 20) 28),(R Z4883 u12 12),(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨Z1965,Z6760,Z1965,Z1965⟩,⟨Z2623,Z7632,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z421 65),Z3873,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1145 7),Z5269,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2123 121),Z6914,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z2800 126)⟩,⟨⟨Z615,(R (R Z4305 u26 26) u60 60),Z615,Z615⟩,⟨(R u62 Z1509 62),Z5568,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2287,Z7213,Z2287,Z2287⟩,(R u57 Z2946 57)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3413,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z801 96),(R Z4779 u12 12),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u100 Z1859 100),Z6037,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2482,Z7499,Z2482,Z2482⟩⟩,⟨⟨(R u7 Z304 7),Z3735,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1044,(R Z4935 u60 60),Z1044,Z1044⟩,⟨(R u7 Z1992 7),Z6794,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2665,Z7712,Z2665,Z2665⟩⟩,⟨⟨Z472,(R Z3993 u12 12),Z472,Z472⟩,⟨(R u20 Z1201 20),Z5300,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2183,Z6955,Z2183,Z2183⟩,Z2838⟩,⟨⟨Z651,(R Z4414 u60 60),Z651,Z651⟩,⟨(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),Z5725,(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128)⟩,⟨Z2330,Z7259,Z2330,Z2330⟩,(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3470,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z864,(R Z4817 u12 12),Z864,Z864⟩,⟨Z1898,Z6443,Z1898,Z1898⟩,⟨(R u57 Z2521 57),Z7566,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z330 71),Z3778,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1075,Z5015,Z1075,Z1075⟩,⟨Z2044,Z6816,Z2044,Z2044⟩,⟨(R Z2714 u84 84),Z7834,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨Z490,(R Z4028 u12 12),Z490,Z490⟩,⟨(R u121 Z1279 121),(R Z5376 u26 26),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,Z7024,Z2222,Z2222⟩,Z2882⟩,⟨⟨Z682,Z4596,Z682,Z682⟩,⟨Z1706,(R Z5748 u60 60),Z1706,Z1706⟩,⟨(R u62 Z2362 62),Z7303,(R u62 Z2362 62),(R u62 Z2362 62)⟩,(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3593,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,(R Z4861 u12 12),Z917,Z917⟩,⟨Z1925,Z6729,Z1925,Z1925⟩,⟨Z2585,Z7606,Z2585,Z2585⟩⟩,⟨⟨(R u71 Z363 71),Z3823,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1105,(R Z5049 u60 60),Z1105,Z1105⟩,⟨(R u100 Z2074 100),Z6873,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R Z2766 u125 125)⟩,⟨⟨Z577,Z4212,Z577,Z577⟩,⟨Z1447,Z5532,Z1447,Z1447⟩,⟨Z2269,Z7096,Z2269,Z2269⟩,Z2923⟩,⟨⟨(R u7 Z720 7),(R Z4668 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1749 100),(R Z5781 u60 60),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2401,Z7349,Z2401,Z2401⟩,(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3372,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z783 u12 12) u32 32),(R Z4737 u12 12),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1817,(R Z5850 u60 60),Z1817,Z1817⟩,⟨(R u127 Z2446 127),Z7474,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨Z285,Z3689,Z285,Z285⟩,⟨(R u20 Z982 20),(R (R Z4887 u12 12) u60 60),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1971,Z6764,Z1971,Z1971⟩,⟨Z2637,Z7654,Z2637,Z2637⟩⟩,⟨⟨(R u65 Z428 65),Z3877,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1161 71),Z5273,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2131,Z6923,Z2131,Z2131⟩,(R u126 Z2809 126)⟩,⟨⟨Z626,Z4380,Z626,Z626⟩,⟨(R u27 Z1565 27),(R Z5579 u60 60),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2297,Z7219,Z2297,Z2297⟩,(R u121 Z2951 121)⟩⟩,⟨⟨⟨Z35,Z3424,Z35,Z35⟩,⟨Z806,(R (R Z4788 u12 12) u26 26),Z806,Z806⟩,⟨(R u100 Z1863 100),Z6269,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2489,Z7510,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z317 7),Z3741,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1051,(R Z4947 u26 26),Z1051,Z1051⟩,⟨(R u71 Z2010 71),Z6800,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u20 Z2673 20),Z7728,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨Z478,(R Z4006 u12 12),Z478,Z478⟩,⟨(R u96 Z1222 96),(R Z5308 u60 60),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2188,Z6965,Z2188,Z2188⟩,Z2855⟩,⟨⟨Z655,Z4535,Z655,Z655⟩,⟨(R u1 Z1666 1),Z5732,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2339,Z7266,Z2339,Z2339⟩,(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3519,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z895,(R Z4821 u12 12),Z895,Z895⟩,⟨Z1903,Z6653,Z1903,Z1903⟩,⟨(R u121 Z2541 121),Z7576,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z334,Z3784,Z334,Z334⟩,⟨Z1079,(R Z5019 u60 60),Z1079,Z1079⟩,⟨(R u100 Z2057 100),Z6833,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2735,Z7842,Z2735,Z2735⟩⟩,⟨⟨(R u27 Z509 27),(R Z4036 u12 12),(R u27 Z509 27),(R u27 Z509 27)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5388 u26 26) u60 60),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2228,Z7054,Z2228,Z2228⟩,(R Z2900 u64 64)⟩,⟨⟨Z696,Z4612,Z696,Z696⟩,⟨Z1720,Z5762,Z1720,Z1720⟩,⟨(R u62 Z2368 62),Z7320,(R u62 Z2368 62),(R u62 Z2368 62)⟩,(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3610,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4865 u12 12),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1945,Z6742,Z1945,Z1945⟩,⟨Z2599,Z7616,Z2599,Z2599⟩⟩,⟨⟨(R u71 Z367 71),Z3830,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1115,(R Z5197 u26 26),Z1115,Z1115⟩,⟨Z2083,Z6879,Z2083,Z2083⟩,(R Z2771 u125 125)⟩,⟨⟨Z585,Z4235,Z585,Z585⟩,⟨Z1469,Z5544,Z1469,Z1469⟩,⟨(R u100 Z2273 100),Z7139,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R Z2929 u128 128)⟩,⟨⟨(R u71 Z736 71),(R Z4685 u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1753 100),(R Z5800 u60 60),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2406,Z7377,Z2406,Z2406⟩,(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3378,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z790 96),(R Z4746 u12 12),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u100 Z1848 100),(R Z5860 u60 60),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2461,Z7484,Z2461,Z2461⟩⟩,⟨⟨Z291,Z3710,Z291,Z291⟩,⟨(R u20 Z986 20),(R Z4894 u12 12),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1975,Z6773,Z1975,Z1975⟩,⟨Z2646,Z7674,Z2646,Z2646⟩⟩,⟨⟨Z440,(R Z3895 u12 12),Z440,Z440⟩,⟨(R u71 Z1169 71),Z5285,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2151,Z6929,Z2151,Z2151⟩,(R u126 Z2816 126)⟩,⟨⟨Z632,Z4396,Z632,Z632⟩,⟨(R u127 (R u96 Z1583 96) 127),Z5710,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨Z2318,Z7223,Z2318,Z2318⟩,(R u121 Z2956 121)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3441,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z843 65),(R (R Z4792 u12 12) u26 26),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1867 100),Z6405,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R Z2503 u128 128),Z7533,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z3759,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1058,(R Z4977 u60 60),Z1058,Z1058⟩,⟨(R u71 Z2018 71),Z6805,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u100 Z2695 100),Z7785,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z482,(R Z4014 u12 12),Z482,Z482⟩,⟨(R Z1231 u84 84),(R (R Z5338 u26 26) u60 60),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2198,Z6976,Z2198,Z2198⟩,(R u127 Z2860 127)⟩,⟨⟨Z663,(R Z4548 u60 60),Z663,Z663⟩,⟨(R u65 Z1692 65),(R Z5736 u60 60),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2346 u125 125),Z7281,(R Z2346 u125 125),(R Z2346 u125 125)⟩,(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨⟨Z88,Z3527,Z88,Z88⟩,⟨Z908,(R Z4849 u12 12),Z908,Z908⟩,⟨Z1911,Z6713,Z1911,Z1911⟩,⟨(R u121 Z2548 121),Z7584,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z338 7),Z3791,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1086,Z5033,Z1086,Z1086⟩,⟨(R u100 Z2062 100),Z6838,(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z2743⟩,⟨⟨(R Z540 u91 91),(R (R Z4044 u12 12) u60 60),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u28 (R u27 Z1343 27) 28),(R (R Z5395 u26 26) u60 60),(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,⟨Z2236,Z7062,Z2236,Z2236⟩,Z2905⟩,⟨⟨(R Z703 u94 94),Z4631,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1734 u36 36),Z5768,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u126 Z2384 126),Z7326,(R u126 Z2384 126),(R u126 Z2384 126)⟩,(R u62 Z3189 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3635,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z969 u91 91),(R Z4870 u12 12),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1952,Z6750,Z1952,Z1952⟩,⟨Z2608,Z7621,Z2608,Z2608⟩⟩,⟨⟨(R u1 Z389 1),Z3837,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1124 u94 94),Z5228,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2099 57),Z6888,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u62 Z2780 62)⟩,⟨⟨Z594,(R Z4246 u60 60),Z594,Z594⟩,⟨Z1473,Z5548,Z1473,Z1473⟩,⟨(R u100 Z2277 100),Z7182,(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u71 Z745 71),Z4695,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1758,(R Z5814 u60 60),Z1758,Z1758⟩,⟨Z2429,Z7390,Z2429,Z2429⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3385,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z796 96),(R Z4770 u12 12),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u100 Z1852 100),Z5965,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z2477 u64 64),Z7493,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨Z295,Z3718,Z295,Z295⟩,⟨(R u28 (R u20 Z990 20) 28),(R (R Z4901 u12 12) u60 60),(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨(R u7 Z1984 7),Z6787,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2661,Z7682,Z2661,Z2661⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R Z3982 u12 12),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R u71 Z1175 71),Z5294,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2162,Z6939,Z2162,Z2162⟩,Z2826⟩,⟨⟨Z646,Z4406,Z646,Z646⟩,⟨(R u127 Z1595 127),Z5714,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2322,Z7232,Z2322,Z2322⟩,(R u121 Z2963 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3451,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z851 65),(R (R Z4796 u12 12) u26 26),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,Z6429,Z1871,Z1871⟩,⟨Z2507,Z7554,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z326 71),Z3763,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1070,Z5009,Z1070,Z1070⟩,⟨(R u71 Z2023 71),Z6812,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2703,Z7821,Z2703,Z2703⟩⟩,⟨⟨Z486,(R Z4022 u12 12),Z486,Z486⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z5370 u26 26),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z2210,Z7003,Z2210,Z2210⟩,(R u127 Z2868 127)⟩,⟨⟨Z676,(R Z4581 u60 60),Z676,Z676⟩,⟨(R u65 Z1700 65),(R Z5741 u60 60),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2354 62),Z7298,(R u62 Z2354 62),(R u62 Z2354 62)⟩,(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3574,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z912 u84 84),(R Z4856 u12 12),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1921,Z6718,Z1921,Z1921⟩,⟨Z2560,Z7599,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z343 7),Z3805,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1100,Z5038,Z1100,Z1100⟩,⟨Z2070,Z6864,Z2070,Z2070⟩,Z2755⟩,⟨⟨(R Z545 u91 91),Z4108,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u28 (R u27 Z1349 27) 28),(R (R Z5406 u26 26) u60 60),(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨Z2240,Z7073,Z2240,Z2240⟩,Z2914⟩,⟨⟨(R u7 Z713 7),(R Z4644 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1741 100),(R Z5772 u60 60),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u126 Z2391 126),Z7331,(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R u62 Z3193 62)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3647,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z974 20),(R Z4877 u12 12),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1956,Z6756,Z1956,Z1956⟩,⟨Z2613,Z7626,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z405 1),Z3854,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1132 7),Z5262,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),Z6901,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u62 Z2787 62)⟩,⟨⟨(R Z598 u92 92),(R Z4295 u26 26),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5562,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u100 Z2283 100),Z7202,(R u100 Z2283 100),(R u100 Z2283 100)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z751 71),(R Z4704 u60 60),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1788 u36 36),(R Z5821 u60 60),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2435 127),Z7417,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3351,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z779 u12 12) u32 32),(R Z4724 u60 60),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u100 Z1796 100),(R Z5841 u60 60),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u127 Z2441 127),Z7455,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨Z268,Z3675,Z268,Z268⟩,⟨(R u28 (R u20 Z979 20) 28),(R Z4884 u12 12),(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨Z1966,Z6761,Z1966,Z1966⟩,⟨Z2625,Z7635,Z2625,Z2625⟩⟩,⟨⟨(R u65 Z422 65),Z3874,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1146 7),Z5270,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2125 121),Z6918,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z2803 126)⟩,⟨⟨Z620,(R (R Z4306 u26 26) u60 60),Z620,Z620⟩,⟨(R u62 Z1510 62),Z5569,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u100 Z2288 100),Z7215,(R u100 Z2288 100),(R u100 Z2288 100)⟩,(R u57 Z2947 57)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3415,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z802,(R Z4781 u12 12),Z802,Z802⟩,⟨(R u100 Z1860 100),Z6210,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2484,Z7500,Z2484,Z2484⟩⟩,⟨⟨(R u7 Z305 7),Z3737,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1046,(R Z4938 u26 26),Z1046,Z1046⟩,⟨(R u7 Z1995 7),Z6795,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2666,Z7718,Z2666,Z2666⟩⟩,⟨⟨Z473,(R Z3994 u12 12),Z473,Z473⟩,⟨(R u96 Z1210 96),(R Z5301 u60 60),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2185,Z6957,Z2185,Z2185⟩,Z2852⟩,⟨⟨Z652,(R Z4416 u60 60),Z652,Z652⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5726,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2332,Z7261,Z2332,Z2332⟩,(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3471,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z868 20),(R Z4818 u12 12),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1899,Z6445,Z1899,Z1899⟩,⟨(R u57 Z2522 57),Z7567,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z331 71),Z3780,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1076,Z5016,Z1076,Z1076⟩,⟨Z2050,Z6817,Z2050,Z2050⟩,⟨Z2719,Z7835,Z2719,Z2719⟩⟩,⟨⟨Z491,(R Z4030 u12 12),Z491,Z491⟩,⟨(R u121 Z1280 121),(R Z5378 u26 26),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,Z7025,Z2224,Z2224⟩,Z2888⟩,⟨⟨Z689,Z4600,Z689,Z689⟩,⟨Z1712,(R Z5750 u60 60),Z1712,Z1712⟩,⟨(R u62 Z2364 62),Z7305,(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨⟨Z141,Z3594,Z141,Z141⟩,⟨(R u27 (R u20 Z922 20) 27),(R Z4862 u12 12),(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,⟨Z1928,Z6732,Z1928,Z1928⟩,⟨Z2586,Z7607,Z2586,Z2586⟩⟩,⟨⟨(R u71 Z364 71),Z3827,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1106,(R Z5052 u60 60),Z1106,Z1106⟩,⟨(R u100 Z2075 100),Z6875,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R Z2767 u125 125)⟩,⟨⟨Z579,Z4220,Z579,Z579⟩,⟨Z1455,Z5535,Z1455,Z1455⟩,⟨(R u100 Z2270 100),Z7101,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R Z2925 u128 128)⟩,⟨⟨(R u7 Z722 7),Z4675,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1750 100),(R Z5784 u60 60),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2402,Z7350,Z2402,Z2402⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3373,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z785,(R Z4741 u12 12),Z785,Z785⟩,⟨(R u100 Z1845 100),(R Z5855 u60 60),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2449,Z7475,Z2449,Z2449⟩⟩,⟨⟨Z287,Z3696,Z287,Z287⟩,⟨(R u20 Z983 20),(R Z4889 u12 12),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1972,Z6767,Z1972,Z1972⟩,⟨Z2638,Z7661,Z2638,Z2638⟩⟩,⟨⟨(R u65 Z430 65),Z3878,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1163 71),Z5274,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,Z6925,Z2136,Z2136⟩,(R u126 Z2812 126)⟩,⟨⟨Z628,Z4384,Z628,Z628⟩,⟨(R (R Z1577 u32 32) u63 63),(R Z5582 u60 60),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2306,Z7220,Z2306,Z2306⟩,(R u121 Z2952 121)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3425,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z817 1),(R (R Z4789 u12 12) u26 26),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1864 100),Z6270,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2491,Z7516,Z2491,Z2491⟩⟩,⟨⟨(R u71 Z318 71),Z3756,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1053,(R Z4948 u26 26),Z1053,Z1053⟩,⟨(R u71 Z2012 71),Z6801,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u20 Z2679 20),Z7732,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨Z479,(R Z4008 u12 12),Z479,Z479⟩,⟨(R u96 Z1223 96),(R Z5310 u60 60),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2189,Z6968,Z2189,Z2189⟩,(R u127 Z2856 127)⟩,⟨⟨Z657,Z4540,Z657,Z657⟩,⟨(R u1 Z1669 1),Z5733,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2342 u125 125),Z7267,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3018⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3521,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z897,(R Z4822 u12 12),Z897,Z897⟩,⟨Z1905,Z6654,Z1905,Z1905⟩,⟨(R u121 Z2542 121),Z7580,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z335 7),Z3786,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1081,(R Z5027 u60 60),Z1081,Z1081⟩,⟨Z2058,Z6834,Z2058,Z2058⟩,⟨Z2738,Z7844,Z2738,Z2738⟩⟩,⟨⟨(R u27 Z512 27),(R Z4038 u12 12),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5392 u26 26),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2232,Z7055,Z2232,Z2232⟩,(R Z2902 u64 64)⟩,⟨⟨(R Z699 u94 94),(R Z4614 u60 60),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1729,Z5764,Z1729,Z1729⟩,⟨(R u126 Z2377 126),Z7321,(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3613,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z966 u84 84),(R (R Z4866 u12 12) u60 60),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1948,Z6746,Z1948,Z1948⟩,⟨Z2602,Z7618,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z368 71),Z3831,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1118,(R Z5204 u26 26),Z1118,Z1118⟩,⟨(R u57 Z2086 57),Z6881,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2772⟩,⟨⟨Z587,Z4240,Z587,Z587⟩,⟨Z1470,Z5545,Z1470,Z1470⟩,⟨Z2274,Z7168,Z2274,Z2274⟩,(R Z2930 u128 128)⟩,⟨⟨(R u71 Z739 71),(R Z4686 u60 60),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1754 100),(R Z5805 u60 60),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2408,Z7383,Z2408,Z2408⟩,(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3380,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z791,(R Z4748 u12 12),Z791,Z791⟩,⟨(R u100 Z1849 100),(R Z5864 u60 60),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2463,Z7489,Z2463,Z2463⟩⟩,⟨⟨Z292,Z3712,Z292,Z292⟩,⟨(R u28 (R u20 Z987 20) 28),(R Z4895 u12 12),(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨Z1976,Z6777,Z1976,Z1976⟩,⟨Z2655,Z7675,Z2655,Z2655⟩⟩,⟨⟨Z447,Z3955,Z447,Z447⟩,⟨(R u71 Z1171 71),(R Z5290 u60 60),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2157,Z6932,Z2157,Z2157⟩,(R u126 Z2818 126)⟩,⟨⟨Z635,Z4400,Z635,Z635⟩,⟨(R u127 (R u96 Z1588 96) 127),Z5711,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨Z2319,Z7224,Z2319,Z2319⟩,(R u121 Z2957 121)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3443,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z845 65),(R (R Z4793 u12 12) u26 26),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1868 100),Z6415,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R Z2504 u128 128),Z7537,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u71 Z322 71),Z3760,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1062,Z5002,Z1062,Z1062⟩,⟨(R u71 Z2019 71),Z6806,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2697,Z7792,Z2697,Z2697⟩⟩,⟨⟨Z483,(R Z4016 u12 12),Z483,Z483⟩,⟨Z1235,(R Z5363 u26 26),Z1235,Z1235⟩,⟨Z2200,Z6980,Z2200,Z2200⟩,(R u127 Z2862 127)⟩,⟨⟨Z664,Z4556,Z664,Z664⟩,⟨(R u65 Z1694 65),Z5738,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2347 u125 125),Z7288,(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3531,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,(R Z4850 u12 12),Z909,Z909⟩,⟨Z1914,Z6715,Z1914,Z1914⟩,⟨(R u121 Z2550 121),Z7585,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z339 7),Z3792,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1087,(R Z5034 u60 60),Z1087,Z1087⟩,⟨(R u100 Z2067 100),Z6850,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z2744⟩,⟨⟨Z541,(R Z4060 u26 26),Z541,Z541⟩,⟨(R u28 (R u27 Z1344 27) 28),(R Z5397 u26 26),(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨Z2237,Z7066,Z2237,Z2237⟩,Z2907⟩,⟨⟨(R Z704 u94 94),Z4636,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1735 u36 36),Z5769,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u126 Z2386 126),Z7327,(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R u62 Z3190 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3642,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z971 20),(R Z4871 u12 12),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1953,Z6751,Z1953,Z1953⟩,⟨Z2610,Z7622,Z2610,Z2610⟩⟩,⟨⟨(R u1 Z392 1),Z3839,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1126 u94 94),(R Z5233 u60 60),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2100 57),Z6892,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u62 Z2781 62)⟩,⟨⟨(R Z595 u92 92),(R Z4247 u60 60),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1484,(R Z5549 u60 60),Z1484,Z1484⟩,⟨Z2278,Z7183,Z2278,Z2278⟩,(R u57 Z2937 57)⟩,⟨⟨(R u71 Z746 71),Z4699,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1763,Z5817,Z1763,Z1763⟩,⟨(R u127 Z2430 127),Z7393,(R u127 Z2430 127),(R u127 Z2430 127)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3386,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z798 96),(R Z4774 u12 12),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u100 Z1854 100),Z6005,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2478 u64 64),Z7495,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨Z296,Z3719,Z296,Z296⟩,⟨Z1023,(R Z4921 u26 26),Z1023,Z1023⟩,⟨(R u7 Z1986 7),Z6788,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2662,Z7683,Z2662,Z2662⟩⟩,⟨⟨Z467,(R Z3984 u12 12),Z467,Z467⟩,⟨Z1182,Z5295,Z1182,Z1182⟩,⟨Z2171,Z6940,Z2171,Z2171⟩,Z2831⟩,⟨⟨Z647,Z4408,Z647,Z647⟩,⟨(R u96 Z1640 96),(R Z5715 u60 60),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2323,Z7233,Z2323,Z2323⟩,(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3456,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4797 u12 12) u26 26) u60 60),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,Z6431,Z1879,Z1879⟩,⟨(R u57 Z2509 57),Z7555,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z327 71),Z3764,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1072,(R Z5010 u60 60),Z1072,Z1072⟩,⟨Z2030,Z6813,Z2030,Z2030⟩,⟨(R u100 Z2704 100),Z7822,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨Z487,(R Z4024 u12 12),Z487,Z487⟩,⟨(R u121 Z1268 121),(R (R Z5371 u26 26) u60 60),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2212,Z7010,Z2212,Z2212⟩,(R u127 Z2869 127)⟩,⟨⟨Z677,(R Z4582 u60 60),Z677,Z677⟩,⟨(R u65 Z1701 65),Z5743,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2356 62),Z7299,(R u62 Z2356 62),(R u62 Z2356 62)⟩,(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3575,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z913 u84 84),(R (R Z4857 u12 12) u60 60),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1922,Z6719,Z1922,Z1922⟩,⟨Z2566,Z7601,Z2566,Z2566⟩⟩,⟨⟨(R u7 Z344 7),Z3806,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1101,Z5039,Z1101,Z1101⟩,⟨Z2071,Z6869,Z2071,Z2071⟩,Z2757⟩,⟨⟨Z573,(R Z4114 u60 60),Z573,Z573⟩,⟨(R u28 (R u27 Z1351 27) 28),(R (R Z5410 u26 26) u60 60),(R u28 (R u27 Z1351 27) 28),(R u28 (R u27 Z1351 27) 28)⟩,⟨Z2241,Z7075,Z2241,Z2241⟩,Z2916⟩,⟨⟨(R u7 Z714 7),Z4655,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1743,Z5774,Z1743,Z1743⟩,⟨(R u126 Z2393 126),Z7337,(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3661,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 (R u20 Z975 20) 28),(R Z4878 u12 12),(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨Z1959,Z6757,Z1959,Z1959⟩,⟨Z2618,Z7627,Z2618,Z2618⟩⟩,⟨⟨Z410,Z3861,Z410,Z410⟩,⟨(R u7 Z1139 7),Z5264,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),Z6909,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 Z2789 62)⟩,⟨⟨Z599,(R Z4298 u26 26),Z599,Z599⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5564 u60 60),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2284,Z7206,Z2284,Z2284⟩,(R u57 Z2942 57)⟩,⟨⟨Z754,Z4712,Z754,Z754⟩,⟨(R Z1790 u36 36),(R Z5826 u60 60),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u127 Z2437 127),Z7418,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3321⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29825 ok29825)
