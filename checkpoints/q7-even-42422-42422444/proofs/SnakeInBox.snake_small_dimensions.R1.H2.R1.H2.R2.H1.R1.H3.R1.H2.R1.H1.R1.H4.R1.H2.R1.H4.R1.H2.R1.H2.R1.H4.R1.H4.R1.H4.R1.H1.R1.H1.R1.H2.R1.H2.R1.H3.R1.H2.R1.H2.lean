import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s41355 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 893021) (lf 936849889374634032) (lf 90117)) (node (lf 6375596055) (lf 963882479503720524) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 8265096208204882935862) (lf 15235342531) (lf 15235342531)) (node (lf 104576584816600607743361050) (lf 96764875702320) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 42334217805837) (lf 3490077) (lf 42334217805837) (lf 42334217805837)) (node (lf 1368103) (lf 7822284261949826400280) (lf 1368103) (lf 1368103)) (node (lf 4899528713) (lf 8043681241621995257920) (lf 4899528713) (lf 4899528713)) (node (lf 12986944728738600517712) (lf 828759097586614280) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 12013723795) (lf 3539291) (lf 12013723795) (lf 12013723795)) (node (lf 3288719403) (lf 9150422815860589019164) (lf 3288719403) (lf 3288719403)) (node (lf 130306155323533) (lf 9150639012831959007304) (lf 130306155323533) (lf 130306155323533)) (node (lf 1108016365720617126) (lf 882782498684698636) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 101715094462601) (lf 819740903148535836) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076626847213796245654) (lf 8265042159511796252716) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14698569923) (lf 1026938370301657174) (lf 14698569923) (lf 14698569923)) (node (lf 131407411994799) (lf 936831191771381782) (lf 131407411994799) (lf 131407411994799)))) (node (node (node (lf 1597575) (lf 2023647) (lf 936857586492899398) (lf 1597575)) (node (lf 53330676293657) (lf 1035945568885194763) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377182403) (lf 9150611981338590085174) (lf 125908377182403) (lf 125908377182403)) (node (lf 6241869909) (lf 6051162634893771505672) (lf 6241869909) (lf 6241869909))) (node (node (lf 385041) (lf 3359035) (lf 385041) (lf 385041)) (node (lf 319497) (lf 7896161310237346398232) (lf 319497) (lf 319497)) (node (lf 936859236700815496) (lf 8043744292016778559552) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1153045214430625952) (lf 909801897425715208) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 14295408787) (lf 3391851) (lf 14295408787) (lf 14295408787)) (node (lf 1450033) (lf 7896125283639350624284) (lf 1450033) (lf 1450033)) (node (lf 7449731147) (lf 9150566957436944203852) (lf 7449731147) (lf 7449731147)) (node (lf 991333) (lf 6493974571253223391252) (lf 991333) (lf 991333))) (node (node (lf 85232590831888008332066826) (lf 1035922479140667403) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11585104749883086422042) (lf 8634031084182186917932) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 117112082825364) (lf 9150621008329054142554) (lf 117112082825364) (lf 117112082825364)) (node (lf 974931) (lf 6493992592248802672672) (lf 974931) (lf 974931)))) (node (node (node (lf 13221568645) (lf 3178761) (lf 13221568645) (lf 13221568645)) (node (lf 123705863905425) (lf 1035953265466703883) (lf 123705863905425) (lf 123705863905425)) (node (lf 8412670172896167501956) (lf 8043681238323460374586) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 14832804045) (lf 828744803935240200) (lf 14832804045) (lf 14832804045))) (node (node (lf 1695903) (lf 3211591) (lf 1695903) (lf 1695903)) (node (lf 129204361715875) (lf 8412724187497681911832) (lf 129204361715875) (lf 129204361715875)) (node (lf 129207314784459) (lf 9150611986836148224064) (lf 129207314784459) (lf 129207314784459)) (node (lf 8634112179769926238370) (lf 7674512144379207122956) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 84023517546408279781031942) (lf 3252619) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1532083) (lf 981870488190664732) (lf 1532083) (lf 1532083)) (node (lf 62127843418185) (lf 8486466160781729382484) (lf 62127843418185) (lf 62127843418185)) (node (lf 131407411962027) (lf 828747003898052630) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1286173) (lf 1116992772206690358) (lf 1286173) (lf 1286173)) (node (lf 1581231) (lf 8634103141776224976940) (lf 1581231) (lf 1581231)) (node (lf 1108007568553951430) (lf 9150639028225121796196) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 958565) (lf 747687704002871332) (lf 958565) (lf 958565)))) (node (node (node (lf 1630343) (lf 3162391) (lf 1630343) (lf 1630343)) (node (lf 11476983971) (lf 702645112269930520) (lf 11476983971) (lf 11476983971)) (node (lf 127008023109831) (lf 8634058113476532584506) (lf 127008023109831) (lf 127008023109831)) (node (lf 123710025162911) (lf 6125057697579801018376) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 10805715081) (lf 3375445) (lf 10805715081) (lf 10805715081)) (node (lf 90673421238057828838834188) (lf 7822194192156302082076) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928551710733) (lf 9150539933640156676168) (lf 59928551710733) (lf 59928551710733)) (node (lf 1892455) (lf 693631314334793740) (lf 1892455) (lf 1892455))) (node (node (lf 48929945346069) (lf 3383707) (lf 48929945346069) (lf 48929945346069)) (node (lf 1499191) (lf 8043600165833586163756) (lf 1499191) (lf 1499191)) (node (lf 941365585509941392) (lf 9150611997831264501844) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7315693645) (lf 8191102048734865047574) (lf 7315693645) (lf 7315693645))) (node (node (lf 121506572230797) (lf 1053947874981527616) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953460897) (lf 8043645207327418089526) (lf 12953460897) (lf 12953460897)) (node (lf 53332287332425) (lf 909809595953266710) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577781943) (lf 101166210547750) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 155659) (lf 2105581) (lf 882802289893998640) (lf 155659)) (node (lf 14966595743) (lf 1053954472051294284) (lf 14966595743) (lf 14966595743)) (node (lf 1613893) (lf 8043744286519220420662) (lf 1613893) (lf 1613893)) (node (lf 121510733373595) (lf 12348989528) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 95118293082253) (lf 3260711) (lf 95118293082253) (lf 95118293082253)) (node (lf 127005875298467) (lf 864774698855563288) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973286981) (lf 7822338327135587500096) (lf 5973286981) (lf 5973286981)) (node (lf 123710025212113) (lf 891813890416492552) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 7748434236364146507923) (lf 3408225) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468971) (lf 8043645193033766928412) (lf 7449468971) (lf 7449468971)) (node (lf 8117504253868195217548) (lf 8634031101774372962380) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 6913040457) (lf 936825694213242892) (lf 6913040457) (lf 6913040457))) (node (node (lf 101715631349897) (lf 963856091224653852) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115288719513) (lf 7822338316140471222316) (lf 106115288719513) (lf 106115288719513)) (node (lf 46734814781461) (lf 1053959968065929302) (lf 46734814781461) (lf 46734814781461)) (node (lf 16040911023) (lf 828750302701420570) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 873787397950718084) (lf 2105569) (lf 114361558040656) (lf 873787397950718084)) (node (lf 88521357631641) (lf 1035947767908483083) (lf 88521357631641) (lf 88521357631641)) (node (lf 125908377215173) (lf 1053942375879884854) (lf 125908377215173) (lf 125908377215173)) (node (lf 6510321741) (lf 7305541231908302716936) (lf 6510321741) (lf 6510321741))) (node (node (lf 385055) (lf 3506491) (lf 385055) (lf 385055)) (node (lf 401417) (lf 8486457120597125791768) (lf 401417) (lf 401417)) (node (lf 114362699776136) (lf 963875880890449984) (lf 114362699776136) (lf 114362699776136)) (node (lf 7181492323) (lf 1071931485487562760) (lf 7181492323) (lf 7181492323))) (node (node (lf 117108257235077) (lf 3539307) (lf 117108257235077) (lf 117108257235077)) (node (lf 7583834161) (lf 918820093407363100) (lf 7583834161) (lf 7583834161)) (node (lf 14027448523) (lf 8486529206778466173004) (lf 14027448523) (lf 14027448523)) (node (lf 925769) (lf 765693306419363860) (lf 925769) (lf 925769))) (node (node (lf 120407194837147) (lf 837769595309211702) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362575931) (lf 8412679162496524402732) (lf 4362575931) (lf 4362575931)) (node (lf 52232775721031) (lf 8486529217773582450784) (lf 52232775721031) (lf 52232775721031)) (node (lf 811091) (lf 747685504979615776) (lf 811091) (lf 811091)))) (node (node (node (lf 11074183301) (lf 3178765) (lf 11074183301) (lf 11074183301)) (node (lf 8264866511433774596240) (lf 126452897808486) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 98530627489893313900199942) (lf 900822187572265018) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1826911) (lf 5903651732698609958920) (lf 1826911) (lf 1826911))) (node (node (lf 1140957193) (lf 3195211) (lf 1140957193) (lf 1140957193)) (node (lf 1053937981860438178) (lf 8634103130781108699160) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 129207314768067) (lf 9150639008433912496192) (lf 129207314768067) (lf 129207314768067)) (node (lf 7315693637) (lf 5682272791614206427148) (lf 7315693637) (lf 7315693637))) (node (node (lf 118208171548823) (lf 3449251) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282388627) (lf 1008892085954936860) (lf 12282388627) (lf 12282388627)) (node (lf 101553901283135817486237712) (lf 8412697198885266473044) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1071986469458690218) (lf 828750302432985110) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 15944730714125) (lf 1026922978682372154) (lf 15944730714125) (lf 15944730714125)) (node (lf 1532063) (lf 1035922479812231212) (lf 1532063) (lf 1532063)) (node (lf 1108007568553853078) (lf 1117019159479058534) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121147479) (lf 792723700276658212) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 110511187370117) (lf 3293463) (lf 110511187370117) (lf 110511187370117)) (node (lf 15235113123) (lf 8264916047727113371672) (lf 15235113123) (lf 15235113123)) (node (lf 8486466157489772093574) (lf 9150593969139103825978) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 14967070935) (lf 7305649318299359805448) (lf 14967070935) (lf 14967070935))) (node (node (lf 14027071633) (lf 3490133) (lf 14027071633) (lf 14027071633)) (node (lf 95119232770189) (lf 7379517370382741323804) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 9150548940839411433544) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 56631493189671) (lf 738667310608580620) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 18143619751945) (lf 837753102634795032) (lf 18143619751945) (lf 18143619751945)) (node (lf 1396180759362289686) (lf 7379535393577343860780) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1728595) (lf 9150639019429028773972) (lf 1728595) (lf 1728595)) (node (lf 15906726093) (lf 792716003695263766) (lf 15906726093) (lf 15906726093))) (node (node (lf 121506572181645) (lf 954873081225707592) (lf 121506572181645) (lf 121506572181645)) (node (lf 141300197695649) (lf 7527172402059630149686) (lf 141300197695649) (lf 141300197695649)) (node (lf 48933972287513) (lf 909811795379175450) (lf 48933972287513) (lf 48933972287513)) (node (lf 17181909238) (lf 909818390100131878) (lf 17181909238) (lf 17181909238))))) (node (node (node (node (lf 548899) (lf 17249001711) (lf 7674755358550294872112) (lf 548899)) (node (lf 1302679) (lf 981901276059746388) (lf 1302679) (lf 1302679)) (node (lf 55531042086981) (lf 8634058111277509328950) (lf 55531042086981) (lf 55531042086981)) (node (lf 120410684874907) (lf 111058929516618) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 112710479093893) (lf 3391789) (lf 112710479093893) (lf 112710479093893)) (node (lf 1035927981061849222) (lf 8043681219631762702360) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852041) (lf 9150503900445091135552) (lf 48933703852041) (lf 48933703852041)) (node (lf 141302345490593) (lf 1071957875511640072) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 46731190509573) (lf 3514795) (lf 46731190509573) (lf 46731190509573)) (node (lf 1450159) (lf 9150449837458353291292) (lf 1450159) (lf 1450159)) (node (lf 8707854109071898083468) (lf 8265105227498765598796) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 925799) (lf 828744804740546580) (lf 925799) (lf 925799))) (node (node (lf 828746454143238280) (lf 85770967580700) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 136902151184537) (lf 8486421102795223040044) (lf 136902151184537) (lf 136902151184537)) (node (lf 102762974708232082422267924) (lf 8634085152666482901082) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856716849) (lf 792718202718519322) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 4630585349) (lf 17248821441) (lf 891820484265033796) (lf 4630585349)) (node (lf 123705863954585) (lf 119854284357643) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111747289221) (lf 7822284280641524072506) (lf 117111747289221) (lf 117111747289221)) (node (lf 6241755165) (lf 6493920521460625080328) (lf 6241755165) (lf 6241755165))) (node (node (lf 1187975) (lf 3408193) (lf 1187975) (lf 1187975)) (node (lf 58827831861283) (lf 8043744270026546003992) (lf 58827831861283) (lf 58827831861283)) (node (lf 58829979623499) (lf 981890279399964736) (lf 58829979623499) (lf 58829979623499)) (node (lf 15772459235) (lf 6051198665889813790732) (lf 15772459235) (lf 15772459235))) (node (node (lf 14295474325) (lf 3408241) (lf 14295474325) (lf 14295474325)) (node (lf 105564995961004) (lf 8412670146501176623132) (lf 105564995961004) (lf 105564995961004)) (node (lf 13893198023) (lf 8634112166567665778764) (lf 13893198023) (lf 13893198023)) (node (lf 58830516477995) (lf 7674737328758622568468) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 102815008776339) (lf 963870384875814966) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362575901) (lf 8634058105779951190060) (lf 4362575901) (lf 4362575901)) (node (lf 103367511432038939215151126) (lf 1035951067114553440) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023651) (lf 101165807894560) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1105927) (lf 3211535) (lf 1105927) (lf 1105927)) (node (lf 8265006124671490523280) (lf 128651921064042) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 98531217821735768159698950) (lf 9150503897146556252218) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 12913153249393756454942) (lf 7674539163777948139528) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 5435957257) (lf 3457357) (lf 5435957257) (lf 5435957257)) (node (lf 1417261) (lf 9150620972045170425880) (lf 1417261) (lf 1417261)) (node (lf 1053962173263995074) (lf 8265060189303468556360) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 130307497681061) (lf 7231799293808627335180) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 6715326495144419672198) (lf 3219847) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416606357) (lf 9150611967044938924060) (lf 12416606357) (lf 12416606357)) (node (lf 123709085573325) (lf 8412724220483030745172) (lf 123709085573325) (lf 123709085573325)) (node (lf 1941613) (lf 6493992586751244533782) (lf 1941613) (lf 1941613))) (node (node (lf 85837127663781805736280084) (lf 900825487650652224) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581121) (lf 1116987273641852972) (lf 1581121) (lf 1581121)) (node (lf 66526426882133) (lf 792708309060026376) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986667575) (lf 936838888352776228) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 900799099506311300) (lf 3522841) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11611185315) (lf 7822239225953552613400) (lf 11611185315) (lf 11611185315)) (node (lf 48933166964805) (lf 1035930176393625658) (lf 48933166964805) (lf 48933166964805)) (node (lf 14967038159) (lf 7305658325498614562824) (lf 14967038159) (lf 14967038159))) (node (node (lf 1543675923) (lf 3424599) (lf 1543675923) (lf 1543675923)) (node (lf 130304007577741) (lf 9150404801462079504412) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301387) (lf 1008916275210747976) (lf 121510062301387) (lf 121510062301387)) (node (lf 127008828350631) (lf 765688908372852748) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10330573011789929414664) (lf 963853892201398296) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12416639143) (lf 7379562415175108132908) (lf 12416639143) (lf 12416639143)) (node (lf 5839151123) (lf 981902374027870294) (lf 5839151123) (lf 5839151123)) (node (lf 15906480301) (lf 999900282413105174) (lf 15906480301) (lf 15906480301))) (node (node (lf 990878240020267148) (lf 1026930675263766600) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5033730115) (lf 8633977046484216512566) (lf 5033730115) (lf 5033730115)) (node (lf 66526963769369) (lf 87968782680096) (lf 66526963769369) (lf 66526963769369)) (node (lf 17181909176) (lf 792726998811541546) (lf 17181909176) (lf 17181909176))))) (node (node (node (node (lf 1335429) (lf 2105583) (lf 1071953475720118320) (lf 1335429)) (node (lf 35736342732825) (lf 116557293158484) (lf 35736342732825) (lf 35736342732825)) (node (lf 117111478853827) (lf 1008906379606097974) (lf 117111478853827) (lf 117111478853827)) (node (lf 990912328639266970) (lf 5460866824533992112136) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 918828891648401540) (lf 3359031) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 2617548809) (lf 7822338305145354944536) (lf 2617548809) (lf 2617548809)) (node (lf 110514274869385) (lf 8412670166292385923136) (lf 110514274869385) (lf 110514274869385)) (node (lf 1013431976714698912) (lf 7453376393276635529224) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 10268876947) (lf 3424613) (lf 10268876947) (lf 10268876947)) (node (lf 16040452267) (lf 8265042150715703230492) (lf 16040452267) (lf 16040452267)) (node (lf 6376005711) (lf 8265123241897275113548) (lf 6376005711) (lf 6376005711)) (node (lf 8121098341) (lf 6125012668180596998164) (lf 8121098341) (lf 8121098341))) (node (node (lf 32437673631771) (lf 954857688062918700) (lf 32437673631771) (lf 32437673631771)) (node (lf 11585104750433446281258) (lf 7896161321232462676012) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 117112149942421) (lf 8634103167064992415834) (lf 117112149942421) (lf 117112149942421)) (node (lf 958563) (lf 7305793443383040573466) (lf 958563) (lf 958563)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 936857580050448454) (lf 4630814725)) (node (lf 106113677893777) (lf 1035951066443415563) (lf 106113677893777) (lf 106113677893777)) (node (lf 7822338331541218279556) (lf 9150449853951027707962) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832853149) (lf 666607517547266056) (lf 14832853149) (lf 14832853149))) (node (node (lf 1302663) (lf 3547567) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 9150548914451132366872) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410416455883) (lf 9150593972437638709312) (lf 120410416455883) (lf 120410416455883)) (node (lf 15504007363) (lf 828743704692031500) (lf 15504007363) (lf 15504007363))) (node (node (lf 47832447000599) (lf 3391859) (lf 47832447000599) (lf 47832447000599)) (node (lf 105564995944592) (lf 963856089681149980) (lf 105564995944592) (lf 105564995944592)) (node (lf 16040714439) (lf 9150639015030982262860) (lf 16040714439) (lf 16040714439)) (node (lf 109412288167125515646877738) (lf 936830092259754004) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 981871590655615122) (lf 1035927978913873974) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953542815) (lf 8634085127377715462188) (lf 12953542815) (lf 12953542815)) (node (lf 135804653068487) (lf 1117015860944175200) (lf 135804653068487) (lf 135804653068487)) (node (lf 1859763) (lf 936836689329520672) (lf 1859763) (lf 1859763)))) (node (node (node (lf 581639) (lf 3326223) (lf 581639) (lf 581639)) (node (lf 11208532131) (lf 136348502524016) (lf 11208532131) (lf 11208532131)) (node (lf 127007486189767) (lf 9150539925943575281722) (lf 127007486189767) (lf 127007486189767)) (node (lf 123710025195727) (lf 6493974564656153624584) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 9731940489) (lf 3211601) (lf 9731940489) (lf 9731940489)) (node (lf 24741897609229) (lf 6862963500321660567580) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162635) (lf 7896161336625625464904) (lf 59928820162635) (lf 59928820162635)) (node (lf 129757741858980) (lf 675616915825278988) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 7896026205551422750854) (lf 3441021) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12349489300) (lf 9150638988642703196188) (lf 12349489300) (lf 12349489300)) (node (lf 123709085556881) (lf 9150593983432754987092) (lf 123709085556881) (lf 123709085556881)) (node (lf 7315742765) (lf 828753600967917590) (lf 7315742765) (lf 7315742765))) (node (node (lf 88521223397525) (lf 1008911878707740736) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926222913568) (lf 7379562420672666271798) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332287348761) (lf 720657312494387220) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023655) (lf 7305703377987562766374) (lf 2023655) (lf 2023655)))) (node (node (node (lf 221195) (lf 3375389) (lf 221195) (lf 221195)) (node (lf 15369347237) (lf 7379535382582227583000) (lf 15369347237) (lf 15369347237)) (node (lf 5436416071) (lf 1116994970223247418) (lf 5436416071) (lf 5436416071)) (node (lf 53332690018385) (lf 6494019600652427411464) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 10403094675) (lf 3391835) (lf 10403094675) (lf 10403094675)) (node (lf 1062946280693907596) (lf 7822257242551085383708) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510062301381) (lf 9150611991234194735176) (lf 121510062301381) (lf 121510062301381)) (node (lf 1108016365720846534) (lf 909828289194442764) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 84122774184073) (lf 1035911486239457304) (lf 84122774184073) (lf 84122774184073)) (node (lf 12282388647) (lf 8633941012189639344172) (lf 12282388647) (lf 12282388647)) (node (lf 14295916691) (lf 1008923971792142422) (lf 14295916691) (lf 14295916691)) (node (lf 13503521126143398363182) (lf 7674728322658879438870) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 2214846487) (lf 109960223391816) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 918834387058524214) (lf 14161584323) (lf 14161584323)) (node (lf 52232909840411) (lf 101166881873968) (lf 52232909840411) (lf 52232909840411)) (node (lf 1007725) (lf 936842186887659562) (lf 1007725) (lf 1007725)))))) (node (node (node (node (node (lf 155653) (lf 892989) (lf 101166881636400) (lf 155653)) (node (lf 10805829787) (lf 1026932874287022156) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 8412670160794827784246) (lf 14161633475) (lf 14161633475)) (node (lf 104576584825607806998102042) (lf 96765278355504) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 80999653353768227677749252) (lf 3522845) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6912663591) (lf 7896071238244798824472) (lf 6912663591) (lf 6912663591)) (node (lf 48933703852101) (lf 8265042170506912530496) (lf 48933703852101) (lf 48933703852101)) (node (lf 12986944728738600517664) (lf 7305703361494888349704) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 14161207443) (lf 3318163) (lf 14161207443) (lf 14161207443)) (node (lf 3288719399) (lf 7379562406379015110684) (lf 3288719399) (lf 3288719399)) (node (lf 121509793800333) (lf 1117002666804641864) (lf 121509793800333) (lf 121509793800333)) (node (lf 9076870067985174806694) (lf 891789697939456012) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 88520954912905) (lf 837755301658050588) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953526455) (lf 8633977040986658373676) (lf 12953526455) (lf 12953526455)) (node (lf 14698569875) (lf 9150611998930776129622) (lf 14698569875) (lf 14698569875)) (node (lf 16040943823) (lf 999881586957287446) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 1335443) (lf 1958111) (lf 108863999901766) (lf 1335443)) (node (lf 87045020344130017658339344) (lf 117656804786262) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 117111747322053) (lf 8634112154473037873206) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241869901) (lf 6124949611188743929864) (lf 6241869901) (lf 6241869901))) (node (node (lf 647185) (lf 3391803) (lf 647185) (lf 647185)) (node (lf 3288637449) (lf 8043735262827291246616) (lf 3288637449) (lf 3288637449)) (node (lf 936859236700815496) (lf 8265105220901695832128) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1859683) (lf 936823495189987336) (lf 1859683) (lf 1859683))) (node (node (lf 10537345173) (lf 3441003) (lf 10537345173) (lf 10537345173)) (node (lf 4362477613) (lf 8043699236229295472668) (lf 4362477613) (lf 4362477613)) (node (lf 6375989319) (lf 8412724216084984234060) (lf 6375989319) (lf 6375989319)) (node (lf 827465) (lf 828750302298767380) (lf 827465) (lf 827465))) (node (node (lf 85232590957989897410068490) (lf 1053936879865249836) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12550824107) (lf 954857686519414828) (lf 12550824107) (lf 12550824107)) (node (lf 990909030104334484) (lf 1053962167089184858) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 974899) (lf 738678305724858400) (lf 974899) (lf 974899)))) (node (node (node (lf 10000375941) (lf 3227913) (lf 10000375941) (lf 10000375941)) (node (lf 123708011454617) (lf 125353386180708) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630279) (lf 8265042167208377647162) (lf 1630279) (lf 1630279)) (node (lf 14832803997) (lf 7305586267904576503816) (lf 14832803997) (lf 14832803997))) (node (node (lf 1695919) (lf 3227975) (lf 1695919) (lf 1695919)) (node (lf 129205167055019) (lf 8486511163792654336024) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410416439491) (lf 1035933474928508992) (lf 120410416439491) (lf 120410416439491)) (node (lf 1876069) (lf 666609716570521612) (lf 1876069) (lf 1876069))) (node (node (lf 87421443301523) (lf 3375481) (lf 87421443301523) (lf 87421443301523)) (node (lf 1466531) (lf 9150566931048665137180) (lf 1466531) (lf 1466531)) (node (lf 62128917192781) (lf 963886876006727764) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407411765419) (lf 7453178242589612261398) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 18143888236565) (lf 918836587625283642) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581215) (lf 1026915280557473836) (lf 1581215) (lf 1581215)) (node (lf 999917328870719638) (lf 1117018059967430756) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 958549) (lf 765702102512386084) (lf 958549) (lf 958549)))) (node (node (node (lf 1122313) (lf 3211543) (lf 1122313) (lf 1122313)) (node (lf 12013854883) (lf 9150287705672744402968) (lf 12013854883) (lf 12013854883)) (node (lf 7896134315035445444742) (lf 981886980865081402) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15101321423) (lf 6272631650169745866760) (lf 15101321423) (lf 15101321423))) (node (node (lf 11879456905) (lf 3391829) (lf 11879456905) (lf 11879456905)) (node (lf 90673421238059478307602444) (lf 8043555121041219354652) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928820162629) (lf 8043744296414825070664) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927751) (lf 6125039685380314759180) (lf 7449927751) (lf 7449927751))) (node (node (lf 18143619768329) (lf 126452897726475) (lf 18143619768329) (lf 18143619768329)) (node (lf 30239992635415) (lf 819749697698054188) (lf 30239992635415) (lf 30239992635415)) (node (lf 1008921229322190992) (lf 1035944470044786772) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7315693613) (lf 6494019608349008805910) (lf 7315693613) (lf 7315693613))) (node (node (lf 88521223348365) (lf 105562176880704) (lf 88521223348365) (lf 88521223348365)) (node (lf 17248559265) (lf 8633941017687197483062) (lf 17248559265) (lf 17248559265)) (node (lf 66526963769429) (lf 82471224541206) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577650871) (lf 1071957877524906022) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 286731) (lf 2105565) (lf 7674737344151785357360) (lf 286731)) (node (lf 10671579287) (lf 112159246647372) (lf 10671579287) (lf 10671579287)) (node (lf 46734412161093) (lf 8486466144289054965814) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610245066955) (lf 12349038680) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 112710479126669) (lf 3309863) (lf 112710479126669) (lf 112710479126669)) (node (lf 127005875364007) (lf 9150449835259330035736) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166948361) (lf 8043699256020504772672) (lf 48933166948361) (lf 48933166948361)) (node (lf 123710025212065) (lf 909828288926007304) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1220629) (lf 3440993) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 8412580074508629049372) (lf 7449468967) (lf 7449468967)) (node (lf 8707800064226900869260) (lf 954875278705459276) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 843877) (lf 6124994653782087483412) (lf 843877) (lf 843877))) (node (node (lf 6789122479188201341064) (lf 981870489734168604) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953526425) (lf 7896125292435443646508) (lf 12953526425) (lf 12953526425)) (node (lf 48933972254741) (lf 9150639020528540401750) (lf 48933972254741) (lf 48933972254741)) (node (lf 1076488969238724782) (lf 720660608680460314) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 872488965) (lf 2105537) (lf 122058139484248) (lf 872488965)) (node (lf 106113677910173) (lf 1053962168632688730) (lf 106113677910173) (lf 106113677910173)) (node (lf 117111478853765) (lf 9150639002936354357302) (lf 117111478853765) (lf 117111478853765)) (node (lf 6510321693) (lf 630578720528236552) (lf 6510321693) (lf 6510321693))) (node (node (lf 647199) (lf 3522875) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 8634031073187070640152) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 9150548936441364922432) (lf 1663051) (lf 1663051)) (node (lf 6913024067) (lf 5534689831825006821388) (lf 6913024067) (lf 6913024067))) (node (node (lf 14295441557) (lf 3285391) (lf 14295441557) (lf 14295441557)) (node (lf 106114751783085) (lf 9150503880653881835548) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027448519) (lf 8634103159368411021388) (lf 14027448519) (lf 14027448519)) (node (lf 991305) (lf 7305703368091958116372) (lf 991305) (lf 991305))) (node (node (lf 102814874558611) (lf 900819990092513334) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094124077) (lf 963864885774172204) (lf 4094124077) (lf 4094124077)) (node (lf 52232775720983) (lf 8634103170363527299168) (lf 52232775720983) (lf 52232775720983)) (node (lf 811059) (lf 828759099197227040) (lf 811059) (lf 811059)))) (node (node (node (lf 13221666949) (lf 3195149) (lf 13221666949) (lf 13221666949)) (node (lf 8265006124671624773784) (lf 126451354222603) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 98531217785703672605851654) (lf 9150485882748046737466) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332690034775) (lf 6125012661583527231496) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 2214731789) (lf 3342667) (lf 2214731789) (lf 2214731789)) (node (lf 1053944579064430763) (lf 1026904285441196056) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 981897982156300482) (lf 1116998268758130752) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 6778560549) (lf 6051207673089068548108) (lf 6778560549) (lf 6778560549))) (node (node (lf 118209782161559) (lf 3506553) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550824099) (lf 9150593952646429409308) (lf 12550824099) (lf 12550824099)) (node (lf 101553901350691461298454544) (lf 8634058127770183745620) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1071986469458493610) (lf 720658409657204758) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 33537051025429) (lf 1035930175722176523) (lf 33537051025429) (lf 33537051025429)) (node (lf 1499311) (lf 9150620983040286703660) (lf 1499311) (lf 1499311)) (node (lf 9076798001593970114710) (lf 1117021358502314090) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147447) (lf 101166076330020) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 110511187435657) (lf 3326231) (lf 110511187435657) (lf 110511187435657)) (node (lf 8338730055520019054755) (lf 8633850929201975492632) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489704943750) (lf 8486529196882861523002) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 122610245099679) (lf 738665111585325064) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 14027202705) (lf 3539285) (lf 14027202705) (lf 14027202705)) (node (lf 130303739125925) (lf 7527091322972686172188) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939107644646129676) (lf 981894677446475848) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 61029808136231) (lf 6494001588452941152268) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 48929945329673) (lf 900803497418096664) (lf 48929945329673) (lf 48929945329673)) (node (lf 11437512780695877238806) (lf 8043618180232095678508) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5839167571) (lf 1117009263874408532) (lf 5839167571) (lf 5839167571)) (node (lf 15906726061) (lf 891813891356016662) (lf 15906726061) (lf 15906726061))) (node (node (lf 720662262378037388) (lf 963880280480464968) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1153027619828400288) (lf 7822320307239519846454) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 66526426865689) (lf 738678308073668640) (lf 66526426865689) (lf 66526426865689)) (node (lf 140754200477880) (lf 936839987864404006) (lf 140754200477880) (lf 140754200477880))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249001695) (lf 909823887658270768) (lf 77978150488493595035746308)) (node (lf 14966579351) (lf 1008922873824018516) (lf 14966579351) (lf 14966579351)) (node (lf 46734412128261) (lf 981884781841825846) (lf 46734412128261) (lf 46734412128261)) (node (lf 999920078253867210) (lf 114357061746768) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 112711552966797) (lf 3440941) (lf 112711552966797) (lf 112711552966797)) (node (lf 1035927981531652230) (lf 8265042148516679974936) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436416009) (lf 7896161332227578953792) (lf 5436416009) (lf 5436416009)) (node (lf 123709890896033) (lf 7305793433487435923464) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 10182728842672787832836) (lf 3539297) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16040468655) (lf 7527172387765978988572) (lf 16040468655) (lf 16040468655)) (node (lf 1695823) (lf 8486466156383682871372) (lf 1695823) (lf 1695823)) (node (lf 8121016393) (lf 7453160227091591118868) (lf 8121016393) (lf 8121016393))) (node (node (lf 828750302635278472) (lf 1116978478555529244) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1116998273120780440) (lf 8633995055385167888428) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 102762974726246480931749908) (lf 1008926170815397978) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7583965233) (lf 909828290133966874) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 1409392645) (lf 3162371) (lf 8191246189211708604484) (lf 1409392645)) (node (lf 88521223381137) (lf 1117012563415990362) (lf 88521223381137) (lf 88521223381137)) (node (lf 125907840311429) (lf 7896071256936496496698) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101305051) (lf 828743704423596040) (lf 15101305051) (lf 15101305051))) (node (node (lf 1302673) (lf 3440961) (lf 1302673) (lf 1302673)) (node (lf 90068884478223274941366282) (lf 8265105198911463276568) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 9150566950839874437184) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15369789635) (lf 6124985642184786214924) (lf 15369789635) (lf 15369789635))) (node (node (lf 14295408773) (lf 3457393) (lf 14295408773) (lf 14295408773)) (node (lf 97318457409680) (lf 8486457122796149047324) (lf 97318457409680) (lf 97318457409680)) (node (lf 14966972619) (lf 1035940071998275660) (lf 14966972619) (lf 14966972619)) (node (lf 109412288176133265261609034) (lf 891794095985967124) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 120407194820755) (lf 981884783385329718) (lf 120407194820755) (lf 120407194820755)) (node (lf 4094009373) (lf 981879284283686956) (lf 4094009373) (lf 4094009373)) (node (lf 103367511405016791359471638) (lf 9150621011627589025888) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023635) (lf 882793493800976416) (lf 2023635) (lf 2023635)))) (node (node (node (lf 73735) (lf 3244303) (lf 73735) (lf 73735)) (node (lf 2617548835) (lf 1117021358502264839) (lf 2617548835) (lf 2617548835)) (node (lf 118210990497987) (lf 8265096210403906191418) (lf 118210990497987) (lf 118210990497987)) (node (lf 12913153249393488019486) (lf 693629115311538184) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 3288604689) (lf 3490125) (lf 3288604689) (lf 3288604689)) (node (lf 26941055131685) (lf 1053925883205468184) (lf 26941055131685) (lf 26941055131685)) (node (lf 1053962173398212802) (lf 8412634141893413404744) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 125909316706469) (lf 7305586270103599759372) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7895918115861830975622) (lf 3375485) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12013838485) (lf 1035913683719208988) (lf 12013838485) (lf 12013838485)) (node (lf 123709085573321) (lf 8486511196778003169364) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584194667) (lf 828752501456273430) (lf 7584194667) (lf 7584194667))) (node (node (lf 85837127663781805736280076) (lf 954868683179196480) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 175926223011888) (lf 8043618185729653817398) (lf 175926223011888) (lf 175926223011888)) (node (lf 48934106603545) (lf 74775045799944) (lf 48934106603545) (lf 48934106603545)) (node (lf 2040055) (lf 828755801064947750) (lf 2040055) (lf 2040055)))) (node (node (node (lf 900803497552822404) (lf 3195163) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 125905692565667) (lf 7896026202248525037592) (lf 125905692565667) (lf 125905692565667)) (node (lf 4899528773) (lf 9150620990736868098106) (lf 4899528773) (lf 4899528773)) (node (lf 14967038111) (lf 7674593206973476683784) (lf 14967038111) (lf 14967038111))) (node (node (lf 1812111379) (lf 3490135) (lf 1812111379) (lf 1812111379)) (node (lf 130303739076749) (lf 7084387479601361141788) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 9150593976835685220424) (lf 114912724082829) (lf 114912724082829)) (node (lf 135805726941383) (lf 828759097855049740) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10330573015638421454856) (lf 981868290710913048) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12416639127) (lf 7527136367765052981292) (lf 12416639127) (lf 12416639127)) (node (lf 14430150867) (lf 9150566962934502342742) (lf 14430150867) (lf 14430150867)) (node (lf 1067481769849749676) (lf 1071957876451164182) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 990879889489035404) (lf 1035937874518523976) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5033746499) (lf 900819988549009462) (lf 5033746499) (lf 5033746499)) (node (lf 66526426767385) (lf 87969185333280) (lf 66526426767385) (lf 66526426767385)) (node (lf 1007723) (lf 101166478983210) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 1597573) (lf 2105567) (lf 909834889216999492) (lf 1597573)) (node (lf 53328528777241) (lf 1117009264881107028) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907571876035) (lf 9150593966940080570422) (lf 125907571876035) (lf 125907571876035)) (node (lf 999919527894007962) (lf 5534653800828964536328) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 918828892453732493) (lf 3408183) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 319525) (lf 8633995044390051610648) (lf 319525) (lf 319525)) (node (lf 114912455614601) (lf 8634031095177303195712) (lf 114912455614601) (lf 114912455614601)) (node (lf 1153045214564941984) (lf 7674737322161552801800) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 117108257235091) (lf 3457381) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433767) (lf 900805694897848348) (lf 1433767) (lf 1433767)) (node (lf 7449747535) (lf 8412697194487219961932) (lf 7449747535) (lf 7449747535)) (node (lf 7584129097) (lf 828747003763834900) (lf 7584129097) (lf 7584129097))) (node (node (lf 32437539397651) (lf 963864887317676076) (lf 32437539397651) (lf 32437539397651)) (node (lf 11585104750433446281242) (lf 8043735273822407524396) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 121510330671253) (lf 1026940569324912730) (lf 121510330671253) (lf 121510330671253)) (node (lf 958547) (lf 891797394520850458) (lf 958547) (lf 958547)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 999907975236354118) (lf 9463472261)) (node (lf 123705863938193) (lf 123154362925152) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412634141899923931268) (lf 7527172404258653405242) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101305045) (lf 6051207670890045292552) (lf 15101305045) (lf 15101305045))) (node (node (lf 1433735) (lf 3178821) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 8634058094784834912280) (lf 102815948431523) (lf 102815948431523)) (node (lf 129206509478091) (lf 8486529200181396406336) (lf 129206509478091) (lf 129206509478091)) (node (lf 15504007331) (lf 7231790286609372577804) (lf 15504007331) (lf 15504007331))) (node (node (lf 84022336846697872777953286) (lf 3424627) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466419) (lf 9150548916650155622428) (lf 1466419) (lf 1466419)) (node (lf 16040845519) (lf 1117004865827897420) (lf 16040845519) (lf 16040845519)) (node (lf 131407546245323) (lf 1071938082557329428) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 981886983952629915) (lf 1035927976698888203) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1581243) (lf 1008900882047959084) (lf 1581243) (lf 1581243)) (node (lf 122609976533143) (lf 1035953266137808996) (lf 122609976533143) (lf 122609976533143)) (node (lf 1728691) (lf 6494001601647080685604) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1122439) (lf 3178773) (lf 1122439) (lf 1122439)) (node (lf 11476967587) (lf 7379400274593406222360) (lf 11476967587) (lf 11476967587)) (node (lf 127008023060679) (lf 963872582355566650) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101321435) (lf 828750301493461000) (lf 15101321435) (lf 15101321435))) (node (node (lf 10805715085) (lf 3244369) (lf 10805715085) (lf 10805715085)) (node (lf 26941055082509) (lf 7084324429206577840156) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 8265096218100487585864) (lf 44535388921869) (lf 44535388921869)) (node (lf 125909249589412) (lf 6125012663782550487052) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1253401) (lf 3473789) (lf 1253401) (lf 1253401)) (node (lf 101167016476820) (lf 1116978477548830748) (lf 101167016476820) (lf 101167016476820)) (node (lf 123709085524113) (lf 8486529211176512684116) (lf 123709085524113) (lf 123709085524113)) (node (lf 7584194661) (lf 7305658333195195957270) (lf 7584194661) (lf 7584194661))) (node (node (lf 88521223397517) (lf 1026926277217255488) (lf 88521223397517) (lf 88521223397517)) (node (lf 1441187618913386528) (lf 7527136373262611120182) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 66526426882121) (lf 738672810515529750) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023639) (lf 7453277330577507614758) (lf 2023639) (lf 2023639)))) (node (node (node (lf 352267) (lf 3391773) (lf 352267) (lf 352267)) (node (lf 125905692565637) (lf 837753101091291160) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453641) (lf 7527172407557188288576) (lf 44535120453641) (lf 44535120453641)) (node (lf 53332690018337) (lf 828755799051681800) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 12013707411) (lf 3440987) (lf 12013707411) (lf 12013707411)) (node (lf 1062944631225090188) (lf 8043618171436002656284) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306155323589) (lf 1035937872975020104) (lf 130306155323589) (lf 130306155323589)) (node (lf 1108016365720846502) (lf 936849886958714892) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 101715094462613) (lf 1035911484024225803) (lf 101715094462613) (lf 101715094462613)) (node (lf 12282388631) (lf 864785693971841068) (lf 12282388631) (lf 12282388631)) (node (lf 14698602707) (lf 9150593984532266614870) (lf 14698602707) (lf 14698602707)) (node (lf 13503516619794991923246) (lf 882787996242837526) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 6375612447) (lf 109958679560203) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 9150503894947532996662) (lf 15235326147) (lf 15235326147)) (node (lf 104576584825608357357961290) (lf 101166881923120) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007709) (lf 882806693846089776) (lf 1007709) (lf 1007709)))))) (node (node (node (node (node (lf 286725) (lf 761917) (lf 1071957878195994672) (lf 286725)) (node (lf 10805829783) (lf 1035940073541779532) (lf 10805829783) (lf 10805829783)) (node (lf 15235375299) (lf 954863184077553718) (lf 15235375299) (lf 15235375299)) (node (lf 122610379350219) (lf 999895882152001584) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 81000833945388945089052676) (lf 3244321) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 30239724199971) (lf 8412580072309605793816) (lf 30239724199971) (lf 30239724199971)) (node (lf 5436416069) (lf 900825486107148352) (lf 5436416069) (lf 5436416069)) (node (lf 12986944728738600452128) (lf 792708307113869320) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 12013756563) (lf 3342687) (lf 12013756563) (lf 12013756563)) (node (lf 7449485359) (lf 7527136358968959959068) (lf 7449485359) (lf 7449485359)) (node (lf 130305886822541) (lf 8043735291414593568844) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584145509) (lf 8191246158425383026700) (lf 7584145509) (lf 7584145509))) (node (node (lf 101715631349909) (lf 900805696441352220) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416639129) (lf 900814490990870572) (lf 12416639129) (lf 12416639129)) (node (lf 8043744303020015894674) (lf 1035945569556414550) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040943791) (lf 1071939182068957206) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1597587) (lf 140753999085790) (lf 936859785516154954) (lf 1597587)) (node (lf 87046200935750735069642768) (lf 1117010364392734806) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907840344261) (lf 1035927977370370102) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241869853) (lf 6272523563778688778248) (lf 6241869853) (lf 6241869853))) (node (node (lf 385035) (lf 3440955) (lf 385035) (lf 385035)) (node (lf 401445) (lf 8265096191712208519192) (lf 401445) (lf 401445)) (node (lf 110514207752328) (lf 8412679173491640680512) (lf 110514207752328) (lf 110514207752328)) (node (lf 6913040483) (lf 8191291192222633558024) (lf 6913040483) (lf 6913040483))) (node (node (lf 117108525703317) (lf 3457387) (lf 117108525703317) (lf 117108525703317)) (node (lf 7583703085) (lf 8265060165114212745244) (lf 7583703085) (lf 7583703085)) (node (lf 7449731143) (lf 1008918474234003532) (lf 7449731143) (lf 7449731143)) (node (lf 8121098313) (lf 720657310145576980) (lf 8121098313) (lf 8121098313))) (node (node (lf 87421711769747) (lf 94567060602924) (lf 87421711769747) (lf 87421711769747)) (node (lf 12550758555) (lf 9150539918246993887276) (lf 12550758555) (lf 12550758555)) (node (lf 120960574849172) (lf 9150639022727563657306) (lf 120960574849172) (lf 120960574849172)) (node (lf 1007699) (lf 6494001599448057430048) (lf 1007699) (lf 1007699)))) (node (node (node (lf 11074117765) (lf 3260681) (lf 11074117765) (lf 11074117765)) (node (lf 123708011454609) (lf 1117018060974129252) (lf 123708011454609) (lf 123708011454609)) (node (lf 47834058006599) (lf 8412616119798322495546) (lf 47834058006599) (lf 47834058006599)) (node (lf 14832738461) (lf 675614716802023432) (lf 14832738461) (lf 14832738461))) (node (node (lf 927837191354318982) (lf 3260743) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167022243) (lf 1008889886931681304) (lf 129205167022243) (lf 129205167022243)) (node (lf 129206509461699) (lf 9150620994035402981440) (lf 129206509461699) (lf 129206509461699)) (node (lf 7315693667) (lf 8191020978444014092300) (lf 7315693667) (lf 7315693667))) (node (node (lf 100615582834835) (lf 3408249) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466515) (lf 8412724189696705167388) (lf 1466515) (lf 1466515)) (node (lf 62128917192777) (lf 9150548947436481200212) (lf 62128917192777) (lf 62128917192777)) (node (lf 129207851638955) (lf 6125039690877872898070) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 18143888236557) (lf 954865384644313146) (lf 18143888236557) (lf 18143888236557)) (node (lf 1532087) (lf 9150611975841031946284) (lf 1532087) (lf 1532087)) (node (lf 1108007568553951382) (lf 1053968764158951526) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023543) (lf 828759099465662500) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4899151881) (lf 3227927) (lf 4899151881) (lf 4899151881)) (node (lf 15235080355) (lf 7822194189957278826520) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 9150566947541339553850) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15101321375) (lf 6493992579054663139336) (lf 15101321375) (lf 15101321375))) (node (node (lf 14026940553) (lf 3424597) (lf 14026940553) (lf 14026940553)) (node (lf 97318390292645) (lf 774704905331245084) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 8265105225299742343240) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927719) (lf 828750301761896460) (lf 7449927719) (lf 7449927719))) (node (node (lf 48930482233367) (lf 702645113813434392) (lf 48930482233367) (lf 48930482233367)) (node (lf 1396146124410372118) (lf 9150404810258172526636) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1008921229322158224) (lf 9150621005030519259220) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7315497005) (lf 765694405930991638) (lf 7315497005) (lf 7315497005))) (node (node (lf 121506840682645) (lf 1116998269764829248) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115288670369) (lf 864791191529979958) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332287332377) (lf 82471627194390) (lf 53332287332377) (lf 53332287332377)) (node (lf 2039929) (lf 7674737338654227218470) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 548875) (lf 1941725) (lf 891809489148756016) (lf 548875)) (node (lf 1302683) (lf 1117004866834595916) (lf 1302683) (lf 1302683)) (node (lf 55530505183301) (lf 963870383332311094) (lf 55530505183301) (lf 55530505183301)) (node (lf 122610245066907) (lf 936856482887630916) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 112711552868493) (lf 3195179) (lf 112711552868493) (lf 112711552868493)) (node (lf 819750800901554310) (lf 7822320290746845429784) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4899512329) (lf 8633995066380284166208) (lf 4899512329) (lf 4899512329)) (node (lf 141302345490641) (lf 936849886690279432) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 46731190509587) (lf 3473761) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879702699) (lf 8486367050803601473564) (lf 11879702699) (lf 11879702699)) (node (lf 8707854109071898132620) (lf 9150539935839179931724) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121098343) (lf 6272568606372032331796) (lf 8121098343) (lf 8121098343))) (node (node (lf 720660063086346376) (lf 1035913685262712860) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16711688377) (lf 8043699245025388494892) (lf 16711688377) (lf 16711688377)) (node (lf 102762974726248130400632900) (lf 1117010363386036310) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584211025) (lf 6272640667264605274138) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 1409359877) (lf 17249018081) (lf 130854232637528) (lf 1409359877)) (node (lf 123705863954589) (lf 119854284357639) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907571875973) (lf 1116992771199991862) (lf 125907571875973) (lf 125907571875973)) (node (lf 6241820749) (lf 5534689829625983565832) (lf 6241820749) (lf 6241820749))) (node (node (lf 647215) (lf 3350935) (lf 647215) (lf 647215)) (node (lf 58827831877675) (lf 954846691403137048) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829174317131) (lf 8412697187890150195264) (lf 58829174317131) (lf 58829174317131)) (node (lf 6913024035) (lf 5682263784414951669772) (lf 6913024035) (lf 6913024035))) (node (node (lf 10537312389) (lf 3309935) (lf 10537312389) (lf 10537312389)) (node (lf 106114751766673) (lf 8043735265026314502172) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966989007) (lf 1026932872743518284) (lf 14966989007) (lf 14966989007)) (node (lf 1925227) (lf 792714904183635988) (lf 1925227) (lf 1925227))) (node (node (lf 120407060603027) (lf 918834388602028086) (lf 120407060603027) (lf 120407060603027)) (node (lf 4094124061) (lf 9150548925446248644652) (lf 4094124061) (lf 4094124061)) (node (lf 48934106488855) (lf 1026943867859796064) (lf 48934106488855) (lf 48934106488855)) (node (lf 679987) (lf 7453277327278972731424) (lf 679987) (lf 679987)))) (node (node (node (lf 13221798021) (lf 3244301) (lf 13221798021) (lf 13221798021)) (node (lf 8265006124671624773776) (lf 1117019160485757030) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217821732469624815622) (lf 8043699252721969889338) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332690034767) (lf 6493947543058389352456) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 2214731785) (lf 3391821) (lf 2214731785) (lf 2214731785)) (node (lf 1053944578930204834) (lf 9150611964845915668504) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1053955576194228418) (lf 7822338331533634011208) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 107598678076771388835266596) (lf 6272568601973985820684) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 118209782145171) (lf 3539321) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550824083) (lf 8486529180390187106332) (lf 12550824083) (lf 12550824083)) (node (lf 101553901350691461164236816) (lf 981901274516242516) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1062978719843958954) (lf 6125057705276382412822) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 18143888187405) (lf 102263641997370) (lf 18143888187405) (lf 18143888187405)) (node (lf 1499295) (lf 1053936878321745964) (lf 1499295) (lf 1499295)) (node (lf 53332287348821) (lf 675614719150833672) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798679) (lf 7674737337554715590692) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 684626317392527492) (lf 3408153) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1351717) (lf 774702706307989528) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1026922977138868282) (lf 1646665) (lf 1646665)) (node (lf 14967070927) (lf 6494001586253917896712) (lf 14967070927) (lf 14967070927))) (node (node (lf 7674638256168252833928) (lf 3359063) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318390243469) (lf 8043600157037493141532) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114897932) (lf 9150566955237920948296) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407143526599) (lf 7453232280287582666764) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 48930482233353) (lf 918817895927611416) (lf 48930482233353) (lf 48930482233353)) (node (lf 1396180759362191382) (lf 837764096207568940) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 6107603027) (lf 8412697199984778100822) (lf 6107603027) (lf 6107603027)) (node (lf 15906676941) (lf 936849887629803542) (lf 15906676941) (lf 15906676941))) (node (node (lf 990879889489084564) (lf 981894678989979720) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1597507) (lf 8043681236124437119030) (lf 1597507) (lf 1597507)) (node (lf 66526963769417) (lf 792721503199559712) (lf 66526963769417) (lf 66526963769417)) (node (lf 140754200477880) (lf 828759099868315690) (lf 140754200477880) (lf 140754200477880))))) (node (node (node (node (lf 1106053) (lf 2105591) (lf 936845485422542896) (lf 1106053)) (node (lf 1826975) (lf 1026937272333533268) (lf 1826975) (lf 1826975)) (node (lf 97926681079912863791333380) (lf 9150566945342316298294) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 999920078253867162) (lf 114357464399952) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 774704907479523460) (lf 3457325) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8486322024707295297670) (lf 900803495874592792) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973286921) (lf 8043735284817523802176) (lf 5973286921) (lf 5973286921)) (node (lf 141302345375905) (lf 7674728314962298044424) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 83418980732527781374738436) (lf 3375461) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11745452199) (lf 7822320292945868685340) (lf 11745452199) (lf 11745452199)) (node (lf 5436465227) (lf 963882477960216652) (lf 5436465227) (lf 5436465227)) (node (lf 991335) (lf 675621313871790100) (lf 991335) (lf 991335))) (node (node (lf 828750302635262088) (lf 819749699241558060) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1531963) (lf 918828889500385324) (lf 1531963) (lf 1531963)) (node (lf 102762974726248130400518164) (lf 9150593986731289870426) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13577312605488510795824) (lf 936849887898239002) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 2483200005) (lf 3227907) (lf 909834882774548548) (lf 2483200005)) (node (lf 106113677893785) (lf 1026943869403299936) (lf 106113677893785) (lf 106113677893785)) (node (lf 125908377182341) (lf 8412580091001303466042) (lf 125908377182341) (lf 125908377182341)) (node (lf 14832853205) (lf 7305577260705321746440) (lf 14832853205) (lf 14832853205))) (node (node (lf 1433745) (lf 3506497) (lf 1433745) (lf 1433745)) (node (lf 90068884532267569981440010) (lf 8486466127796380549144) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385788735498) (lf 8412724209487914467392) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15369789603) (lf 6272559594774731063308) (lf 15369789603) (lf 15369789603))) (node (node (lf 7822122132367603810436) (lf 3482023) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 864788446912544912) (lf 954848890426392604) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040714443) (lf 9150621000632472748108) (lf 16040714443) (lf 16040714443)) (node (lf 109412288176133265261609002) (lf 7674755343157132083220) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 120409073868947) (lf 1008906381149601846) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953542839) (lf 9150566939844758159404) (lf 12953542839) (lf 12953542839)) (node (lf 122609976631495) (lf 1053965465624068192) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023603) (lf 891800693055733792) (lf 2023603) (lf 2023603)))) (node (node (node (lf 188423) (lf 3260687) (lf 188423) (lf 188423)) (node (lf 2885984291) (lf 1117021359509012586) (lf 2885984291) (lf 2885984291)) (node (lf 127007083520195) (lf 8412670162993851039802) (lf 127007083520195) (lf 127007083520195)) (node (lf 12913148743045081579550) (lf 6051252706886319079432) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 5436088337) (lf 3539277) (lf 5436088337) (lf 5436088337)) (node (lf 26941055131661) (lf 9150638986443679940632) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 918844282663174216) (lf 1679437) (lf 1679437)) (node (lf 130307497435301) (lf 7453160222693544607756) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7896026202252887867526) (lf 3391869) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416491669) (lf 9150620974244193681436) (lf 12416491669) (lf 12416491669)) (node (lf 123709085556937) (lf 8634085149367948017748) (lf 123709085556937) (lf 123709085556937)) (node (lf 7315742821) (lf 738672808166719510) (lf 7315742821) (lf 7315742821))) (node (node (lf 85837127663780156267462668) (lf 963875882433953856) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 175926223011872) (lf 837769593765707830) (lf 175926223011872) (lf 175926223011872)) (node (lf 53332287348809) (lf 720652914045222924) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130791) (lf 7453250308979743342630) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 900803498022609030) (lf 3244315) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 15369281699) (lf 819738702581776408) (lf 15369281699) (lf 15369281699)) (node (lf 40136939708425) (lf 1053944574903140410) (lf 40136939708425) (lf 40136939708425)) (node (lf 8265145767599913156766) (lf 747672310840082440) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1812127763) (lf 3342681) (lf 1812127763) (lf 1812127763)) (node (lf 792728653582860428) (lf 7379535384781250838556) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121509793849541) (lf 8486529204579442917448) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407143297191) (lf 792710506137124876) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10330573015638421438472) (lf 1008889888475185176) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 101717107859607) (lf 7822284272944942678060) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698586323) (lf 8412724221582542372950) (lf 14698586323) (lf 14698586323)) (node (lf 1957999) (lf 7305793441184017317910) (lf 1957999) (lf 1957999))) (node (node (lf 1302559) (lf 1035937872303685643) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 9150485880549023481910) (lf 13356277955) (lf 13356277955)) (node (lf 103972048137830297584074776) (lf 792723702222815268) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1007707) (lf 882798991359115306) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 1204359) (lf 16577847519) (lf 936856486981271620) (lf 1204359)) (node (lf 35736342732817) (lf 981902375571374166) (lf 35736342732817) (lf 35736342732817)) (node (lf 117111747289283) (lf 8634103147273783115830) (lf 117111747289283) (lf 117111747289283)) (node (lf 1810525) (lf 5682227753418909384712) (lf 1810525) (lf 1810525))) (node (node (lf 918828892453707908) (lf 3424567) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288653833) (lf 918817894384107544) (lf 3288653833) (lf 3288653833)) (node (lf 114912455598217) (lf 954868681635692608) (lf 114912455598217) (lf 114912455598217)) (node (lf 9445746397716005126304) (lf 891787498916200456) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 10537312403) (lf 3506533) (lf 10537312403) (lf 10537312403)) (node (lf 16040452263) (lf 9150485866255372320796) (lf 16040452263) (lf 16040452263)) (node (lf 5302214727) (lf 8634058123372137234508) (lf 5302214727) (lf 5302214727)) (node (lf 925797) (lf 693635712381304852) (lf 925797) (lf 925797))) (node (node (lf 50031738724379) (lf 981879285827190828) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104750433446215706) (lf 8265096202707324796972) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 120960574963908) (lf 9150612001129799385178) (lf 120960574963908) (lf 120960574963908)) (node (lf 1007735) (lf 999883785980543002) (lf 1007735) (lf 1007735)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 999913472794493008) (lf 10000343173)) (node (lf 123708011454621) (lf 1117015861950873696) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412670170696942895236) (lf 7822320309438543102010) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101305037) (lf 6124994647185017716744) (lf 15101305037) (lf 15101305037))) (node (node (lf 1695879) (lf 3227973) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 981868289167409176) (lf 129204227498147) (lf 129204227498147)) (node (lf 120410282221763) (lf 8634103152771341254720) (lf 120410282221763) (lf 120410282221763)) (node (lf 15772442819) (lf 7305577262904345001996) (lf 15772442819) (lf 15772442819))) (node (node (lf 84023517438318590189256710) (lf 3506547) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959873587) (lf 8265123215508996046876) (lf 3959873587) (lf 3959873587)) (node (lf 1712209) (lf 8265105231896812109908) (lf 1712209) (lf 1712209)) (node (lf 131407546245291) (lf 5903651740395191353366) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 981886983818403986) (lf 1053942377423388726) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953510047) (lf 9150593961442522431532) (lf 12953510047) (lf 12953510047)) (node (lf 135804653068439) (lf 9150621013826612281444) (lf 135804653068439) (lf 135804653068439)) (node (lf 135255098540210) (lf 828753601907441700) (lf 135255098540210) (lf 135255098540210)))) (node (node (node (lf 1237127) (lf 3195157) (lf 1237127) (lf 1237127)) (node (lf 12013838499) (lf 8412417942723020161048) (lf 12013838499) (lf 12013838499)) (node (lf 118211393151171) (lf 9150548933142830039098) (lf 118211393151171) (lf 118211393151171)) (node (lf 123710025162959) (lf 7305631303900850290696) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 11879456909) (lf 3260753) (lf 11879456909) (lf 11879456909)) (node (lf 90673421238059478307651620) (lf 7379472334386467536924) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928551710789) (lf 8634031099575349706824) (lf 59928551710789) (lf 59928551710789)) (node (lf 1062975421309026468) (lf 828747003226963980) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 18143619768341) (lf 3506557) (lf 18143619768341) (lf 18143619768341)) (node (lf 11946721428) (lf 7379517379178834346028) (lf 11946721428) (lf 11946721428)) (node (lf 1008921229322191048) (lf 8634103163766457532500) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7584194637) (lf 7674593214670058078230) (lf 7584194637) (lf 7584194637))) (node (node (lf 121506840682651) (lf 1035933476472012864) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953526449) (lf 7822284278442500816950) (lf 12953526449) (lf 12953526449)) (node (lf 48934106505241) (lf 747680009770287126) (lf 48934106505241) (lf 48934106505241)) (node (lf 2023607) (lf 792724799788285990) (lf 2023607) (lf 2023607)))) (node (node (node (lf 614411) (lf 3440925) (lf 614411) (lf 614411)) (node (lf 15369281669) (lf 9150422813661565763608) (lf 15369281669) (lf 15369281669)) (node (lf 5973286983) (lf 7822320312737077985344) (lf 5973286983) (lf 5973286983)) (node (lf 53332689952801) (lf 7305676339897124077576) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 14161191059) (lf 3473755) (lf 14161191059) (lf 14161191059)) (node (lf 1062946280693858444) (lf 8412553052910864777244) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912724033677) (lf 9150620998433449492552) (lf 114912724033677) (lf 114912724033677)) (node (lf 1071983720075411622) (lf 101164465717260) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 88520954929289) (lf 83571944325144) (lf 88520954929289) (lf 88520954929289)) (node (lf 12282290327) (lf 9150449846254446313516) (lf 12282290327) (lf 12282290327)) (node (lf 14430134467) (lf 8486529212276024311894) (lf 14430134467) (lf 14430134467)) (node (lf 16040943847) (lf 7674755344256643710998) (lf 16040943847) (lf 16040943847))) (node (node (lf 2080595991) (lf 1117002667811340360) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 7896161326730020814902) (lf 13624729795) (lf 13624729795)) (node (lf 104576584825608357357961242) (lf 909823889604427824) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007677) (lf 891813893100847152) (lf 1007677) (lf 1007677)))))) (node (node (node (node (node (lf 548869) (lf 14020074998952721350716) (lf 7305793455477668479024) (lf 548869)) (node (lf 1319071) (lf 1035940071326973963) (lf 1319071) (lf 1319071)) (node (lf 8338874188302428700867) (lf 9150539923744552026166) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610379350171) (lf 1071953476190060592) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 81000834017446539126980612) (lf 3277089) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 88859811120685952352403462) (lf 8633941001194523066392) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120437257) (lf 9150485886046581620800) (lf 44535120437257) (lf 44535120437257)) (node (lf 12986944727638820388896) (lf 882806691161735176) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 14161240211) (lf 3375457) (lf 14161240211) (lf 14161240211)) (node (lf 3154468903) (lf 7822284264148849655836) (lf 3154468903) (lf 3154468903)) (node (lf 8707854109071898132676) (lf 8265096220299510841420) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121016421) (lf 909804096448970764) (lf 8121016421) (lf 8121016421))) (node (node (lf 101715094446217) (lf 954848891969896476) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622839) (lf 9150485875051465343020) (lf 16711622839) (lf 16711622839)) (node (lf 1744981) (lf 9150621006130030886998) (lf 1744981) (lf 1744981)) (node (lf 16040911055) (lf 6125039693076896153626) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 1597603) (lf 2105593) (lf 111063023157322) (lf 1597603)) (node (lf 87046201075363972919787536) (lf 1008926172358901850) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 112713432342661) (lf 9150620988537844842550) (lf 112713432342661) (lf 112713432342661)) (node (lf 6510321749) (lf 6493884492663606050824) (lf 6510321749) (lf 6510321749))) (node (node (lf 385031) (lf 3473723) (lf 385031) (lf 385031)) (node (lf 303113) (lf 8412670144302153367576) (lf 303113) (lf 303113)) (node (lf 114362699792520) (lf 8634040102376557953088) (lf 114362699792520) (lf 114362699792520)) (node (lf 7181475939) (lf 999873890375893000) (lf 7181475939) (lf 7181475939))) (node (node (lf 10268876933) (lf 3506539) (lf 10268876933) (lf 10268876933)) (node (lf 62126769446957) (lf 8412634117704157593628) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449862223) (lf 9150593979034708475980) (lf 7449862223) (lf 7449862223)) (node (lf 991345) (lf 6494001592850987663380) (lf 991345) (lf 991345))) (node (node (lf 102815008792731) (lf 1116987274648551468) (lf 102815008792731) (lf 102815008792731)) (node (lf 102816283967642) (lf 8043744281021662281772) (lf 102816283967642) (lf 102816283967642)) (node (lf 1761367) (lf 1117012562409291866) (lf 1761367) (lf 1761367)) (node (lf 1007667) (lf 828753601639006240) (lf 1007667) (lf 1007667)))) (node (node (node (lf 13221601413) (lf 3326217) (lf 13221601413) (lf 13221601413)) (node (lf 7084274890716363292816) (lf 1053968763756265483) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 56630151028807) (lf 8633977048683239768122) (lf 56630151028807) (lf 56630151028807)) (node (lf 8265136760400524181660) (lf 8191029983444245594120) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 1187857) (lf 3342663) (lf 1187857) (lf 1187857)) (node (lf 837765199746654370) (lf 9150593950447406153752) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 129207314800843) (lf 1053947873438023744) (lf 129207314800843) (lf 129207314800843)) (node (lf 6778806341) (lf 8781316788803793485836) (lf 6778806341) (lf 6778806341))) (node (node (lf 118207768879251) (lf 3424633) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282388643) (lf 8486511165991677591580) (lf 12282388643) (lf 12282388643)) (node (lf 101553310987325458780586000) (lf 8265123246295321624660) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1071986469458690250) (lf 6493974572352735019030) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 33537319477275) (lf 963872583899070522) (lf 33537319477275) (lf 33537319477275)) (node (lf 1532079) (lf 8634112148975479734316) (lf 1532079) (lf 1532079)) (node (lf 1108003719927611542) (lf 9150639029324633423974) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121147495) (lf 7305703376888051138596) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 79791760533807327459983364) (lf 3277079) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12013887651) (lf 7895981166252251250712) (lf 12013887651) (lf 12013887651)) (node (lf 8486466154191170060422) (lf 1008908578629353530) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 122610245099727) (lf 828752500516749320) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 11879587985) (lf 3473749) (lf 11879587985) (lf 11879587985)) (node (lf 97318390292621) (lf 9150359765465805717532) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947140) (lf 963880278936961096) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 6912794663) (lf 720652912099065868) (lf 6912794663) (lf 6912794663))) (node (node (lf 48929945346057) (lf 819738704125280280) (lf 48929945346057) (lf 48929945346057)) (node (lf 1396180759362289702) (lf 7084387488397454164012) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1008921229187940496) (lf 1053958868554301524) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 15906726117) (lf 828759098526138390) (lf 15906726117) (lf 15906726117))) (node (node (lf 121506840682637) (lf 918844284206678088) (lf 121506840682637) (lf 121506840682637)) (node (lf 141300197695665) (lf 9150449851752004452406) (lf 141300197695665) (lf 141300197695665)) (node (lf 66526426865737) (lf 747682208390889498) (lf 66526426865737) (lf 66526426865737)) (node (lf 1693419988264583256) (lf 891803991590617126) (lf 1693419988264583256) (lf 1693419988264583256))))) (node (node (node (node (lf 548883) (lf 17181802716) (lf 8191246178216592326704) (lf 548883)) (node (lf 14966579355) (lf 963886877550231636) (lf 14966579355) (lf 14966579355)) (node (lf 55531042054213) (lf 9150548930943806783542) (lf 55531042054213) (lf 55531042054213)) (node (lf 122610245001371) (lf 108859906261062) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 95118293049477) (lf 3375405) (lf 95118293049477) (lf 95118293049477)) (node (lf 1035923583015338118) (lf 7896107267041817853976) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973352521) (lf 918839884616663104) (lf 5973352521) (lf 5973352521)) (node (lf 123710025113761) (lf 101164197281800) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 46731190542357) (lf 3490145) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702695) (lf 864776897878818844) (lf 11879702695) (lf 11879702695)) (node (lf 8707854107422429315212) (lf 8043744298613848326220) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584145481) (lf 6493929535256949604372) (lf 7584145481) (lf 7584145481))) (node (node (lf 828750302635278484) (lf 1035913683047514123) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711622809) (lf 8412634126500250615852) (lf 16711622809) (lf 16711622809)) (node (lf 102762974726248130400632852) (lf 8412724223781565628506) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584210993) (lf 6494019610548032061466) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 2483101701) (lf 17249018049) (lf 7674737355146901635140) (lf 2483101701)) (node (lf 106113677910169) (lf 119855828041818) (lf 106113677910169) (lf 106113677910169)) (node (lf 125908377247941) (lf 7379562422871689527354) (lf 125908377247941) (lf 125908377247941)) (node (lf 6241820701) (lf 6124985639985762959368) (lf 6241820701) (lf 6241820701))) (node (node (lf 81605370723245044590002182) (lf 3375425) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58827831894059) (lf 9150539907251877609496) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829040083011) (lf 8634058116775067467840) (lf 58829040083011) (lf 58829040083011)) (node (lf 15504023779) (lf 5903624713299868942348) (lf 15504023779) (lf 15504023779))) (node (node (lf 117108525670533) (lf 3342703) (lf 117108525670533) (lf 117108525670533)) (node (lf 864788446912544912) (lf 8265096193911231774748) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040730831) (lf 9150611993433217990732) (lf 16040730831) (lf 16040730831)) (node (lf 61030076604459) (lf 101165002588180) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 120409073885339) (lf 954863185621057590) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362575917) (lf 8412697176895033917484) (lf 4362575917) (lf 4362575917)) (node (lf 52232641372183) (lf 9150612004428334268512) (lf 52232641372183) (lf 52232641372183)) (node (lf 111830139851395718072385586) (lf 792721501253402656) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 7231862348606289805445) (lf 3162383) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8265006124671624741008) (lf 1117019159478976523) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 98531217821735768226848774) (lf 918836586081779770) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 105784551419033653416149022) (lf 7305604282303086018568) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 3288473609) (lf 3440973) (lf 3288473609) (lf 3288473609)) (node (lf 1053944579064422562) (lf 1035911484695953432) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1053962173398221003) (lf 8043699260418551283784) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 130307497681093) (lf 6493929530858903093260) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 118209782210711) (lf 3187075) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416606373) (lf 1026906484464451612) (lf 12416606373) (lf 12416606373)) (node (lf 114912858317001) (lf 9150566961834990714964) (lf 114912858317001) (lf 114912858317001)) (node (lf 1071985919098699946) (lf 6272631657866327261206) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 33537319477269) (lf 1116994971229945914) (lf 33537319477269) (lf 33537319477269)) (node (lf 864793395251757214) (lf 9150638997438796218412) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 48934106603593) (lf 720650715424620552) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986798647) (lf 891802892078989348) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 7379382255801213173892) (lf 3490073) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6778363941) (lf 9150359763266782461976) (lf 6778363941) (lf 6778363941)) (node (lf 44535120453701) (lf 9150611983537613340730) (lf 44535120453701) (lf 44535120453701)) (node (lf 14967070879) (lf 828753600028393480) (lf 14967070879) (lf 14967070879))) (node (node (lf 1204243) (lf 3408215) (lf 1204243) (lf 1204243)) (node (lf 130304007577765) (lf 819740901605031964) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082885) (lf 8634085142770878251080) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407143526567) (lf 7453250294686092181516) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10330573015638421454868) (lf 954846692946640920) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 101717107957927) (lf 9150422824656682041388) (lf 101717107957927) (lf 101717107957927)) (node (lf 6107619411) (lf 8486484176279750525014) (lf 6107619411) (lf 6107619411)) (node (lf 15906676909) (lf 101165136805910) (lf 15906676909) (lf 15906676909))) (node (node (lf 990879889489084556) (lf 1008916276754251848) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4765294659) (lf 8265042165009354391606) (lf 4765294659) (lf 4765294659)) (node (lf 53332287234073) (lf 101165808181280) (lf 53332287234073) (lf 53332287234073)) (node (lf 16712122552) (lf 7674638261661448142890) (lf 16712122552) (lf 16712122552))))) (node (node (node (node (lf 1204357) (lf 17248936159) (lf 999895880608448560) (lf 1204357)) (node (lf 1318945) (lf 1035944469373550603) (lf 1318945) (lf 1318945)) (node (lf 112713432342723) (lf 8412724203990356328502) (lf 112713432342723) (lf 112713432342723)) (node (lf 999920078253801626) (lf 130850138996824) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 918820095555379332) (lf 3522861) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3288653861) (lf 9150485864056349065240) (lf 3288653861) (lf 3288653861)) (node (lf 114912455614661) (lf 8265096213702441074752) (lf 114912455614661) (lf 114912455614661)) (node (lf 1153045214564942032) (lf 882780299661443080) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 86321931657363) (lf 3391845) (lf 86321931657363) (lf 86321931657363)) (node (lf 1433771) (lf 8043681221830785957916) (lf 1433771) (lf 1433771)) (node (lf 5436465223) (lf 9150548943038434689100) (lf 5436465223) (lf 5436465223)) (node (lf 843849) (lf 8781325800401094754324) (lf 843849) (lf 843849))) (node (node (lf 1269787) (lf 900814492534374444) (lf 1269787) (lf 1269787)) (node (lf 33539064422427) (lf 9150503889449974857772) (lf 33539064422427) (lf 33539064422427)) (node (lf 121510330785941) (lf 8486529214475047567450) (lf 121510330785941) (lf 121510330785941)) (node (lf 974965) (lf 101165405241370) (lf 974965) (lf 974965)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 936856480538820676) (lf 4630683653)) (node (lf 123705863938201) (lf 1035951068658057312) (lf 123705863938201) (lf 123705863938201)) (node (lf 8412670172896167502018) (lf 864793390553235514) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832853197) (lf 7674512142180183867400) (lf 14832853197) (lf 14832853197))) (node (node (lf 1695889) (lf 3522881) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 963853890657894424) (lf 102816082665643) (lf 102816082665643)) (node (lf 113813212455107) (lf 1008911877164236864) (lf 113813212455107) (lf 113813212455107)) (node (lf 15772475619) (lf 6493920523659648335884) (lf 15772475619) (lf 15772475619))) (node (node (lf 1237015) (lf 3359091) (lf 1237015) (lf 1237015)) (node (lf 105564995960976) (lf 9150539909450900865052) (lf 105564995960976) (lf 105564995960976)) (node (lf 14966972615) (lf 1053954470507790412) (lf 14966972615) (lf 14966972615)) (node (lf 109412288176133265261412394) (lf 909808494495481876) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 837756402579759250) (lf 1026920779659116598) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953542831) (lf 8412724198492798189612) (lf 12953542831) (lf 12953542831)) (node (lf 118211661586583) (lf 9150639026026098540640) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859795) (lf 909815091565248544) (lf 1859795) (lf 1859795)))) (node (node (node (lf 319495) (lf 3293455) (lf 319495) (lf 319495)) (node (lf 2886000675) (lf 1117021358502264843) (lf 2886000675) (lf 2886000675)) (node (lf 118211393167559) (lf 954865383100809274) (lf 118211393167559) (lf 118211393167559)) (node (lf 123710025195735) (lf 6125039683181291503624) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 5436219409) (lf 3178833) (lf 5436219409) (lf 5436219409)) (node (lf 33538124898341) (lf 1116976278525575192) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535388921925) (lf 9150503904843137646664) (lf 44535388921925) (lf 44535388921925)) (node (lf 129757741859012) (lf 7674521151578461880332) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 7896026205551489900678) (lf 3416479) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12349489316) (lf 1053928082228723740) (lf 12349489316) (lf 12349489316)) (node (lf 114912724066449) (lf 1008922872280514644) (lf 114912724066449) (lf 114912724066449)) (node (lf 7315742797) (lf 6494001593950499291158) (lf 7315742797) (lf 7315742797))) (node (node (lf 85837127663781805736230924) (lf 981890280943468608) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1441187618913386528) (lf 9150422830154240180278) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 66526963769431) (lf 720652914447876108) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130775) (lf 828759099599880230) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 106507) (lf 3326235) (lf 106507) (lf 106507)) (node (lf 11611185285) (lf 9150404799263056248856) (lf 11611185285) (lf 11611185285)) (node (lf 48933703852103) (lf 9150639005135377612858) (lf 48933703852103) (lf 48933703852103)) (node (lf 1843297) (lf 8191102041038283653128) (lf 1843297) (lf 1843297))) (node (node (lf 10134659219) (lf 3359067) (lf 10134659219) (lf 10134659219)) (node (lf 1062946280693907620) (lf 7527109337371195686940) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 112713566560397) (lf 1026930673720262728) (lf 112713566560397) (lf 112713566560397)) (node (lf 135805189808295) (lf 882806691430170636) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 88520954929301) (lf 1026904286984699928) (lf 88520954929301) (lf 88520954929301)) (node (lf 135802102669479) (lf 7896071249239915102252) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295916739) (lf 8486511197877514797142) (lf 14295916739) (lf 14295916739)) (node (lf 62129856929895) (lf 7453367393773962166294) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 2214846491) (lf 1053952273028038728) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 8043699250522946633782) (lf 13624713411) (lf 13624713411)) (node (lf 1794139) (lf 792724802137096230) (lf 1794139) (lf 1794139)) (node (lf 1007675) (lf 909820589123387434) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 1335431) (lf 2023663) (lf 107764488273988) (lf 1335431)) (node (lf 53330676293661) (lf 1008923973335646294) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311491) (lf 1026920778115612726) (lf 125907840311491) (lf 125907840311491)) (node (lf 6510321755) (lf 5903588682303826657288) (lf 6510321755) (lf 6510321755))) (node (node (lf 253969) (lf 3522871) (lf 253969) (lf 253969)) (node (lf 401447) (lf 9150503878454858579992) (lf 401447) (lf 401447)) (node (lf 114362699792580) (lf 9150539929242110165056) (lf 114362699792580) (lf 114362699792580)) (node (lf 1153045214564843680) (lf 8191246156226359771144) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 117108525670547) (lf 3359083) (lf 117108525670547) (lf 117108525670547)) (node (lf 1958063) (lf 7822338307344378200092) (lf 1958063) (lf 1958063)) (node (lf 6375989323) (lf 981896876469731404) (lf 6375989323) (lf 6375989323)) (node (lf 8121000009) (lf 6125039689778361270292) (lf 8121000009) (lf 8121000009))) (node (node (lf 85231410240267290920763402) (lf 1008900883591462956) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 94905178115550791936065562) (lf 8412670155297269645356) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 120960574963860) (lf 1035947768579670106) (lf 120960574963860) (lf 120960574963860)) (node (lf 974947) (lf 6125057710773940551712) (lf 974947) (lf 974947)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 1071971067906162768) (lf 11074084997)) (node (lf 106113677861009) (lf 1035953267681312868) (lf 106113677861009) (lf 106113677861009)) (node (lf 8412670172895966150788) (lf 7896107285733515526202) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101304989) (lf 6493929528659879837704) (lf 15101304989) (lf 15101304989))) (node (node (lf 1433759) (lf 3162439) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 9150566928849641881624) (lf 129205167038635) (lf 129205167038635)) (node (lf 129206375243971) (lf 1026926275673751616) (lf 129206375243971) (lf 129206375243971)) (node (lf 15772442787) (lf 7453151215494289850380) (lf 15772442787) (lf 15772442787))) (node (node (lf 84023517546404981246148614) (lf 3539315) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499315) (lf 8412697168098940895260) (lf 1499315) (lf 1499315)) (node (lf 53331750395977) (lf 8412679184486756958292) (lf 53331750395977) (lf 53331750395977)) (node (lf 131407411962059) (lf 6272586621870053474326) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 981886983952621714) (lf 100064618741814) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1581239) (lf 8486529189186280128556) (lf 1581239) (lf 1581239)) (node (lf 135804116066455) (lf 1053967664647323748) (lf 135804116066455) (lf 135804116066455)) (node (lf 991349) (lf 7305658340891777351716) (lf 991349) (lf 991349)))) (node (node (node (lf 1368199) (lf 3227925) (lf 1368199) (lf 1368199)) (node (lf 15235063971) (lf 8486204919017992585240) (lf 15235063971) (lf 15235063971)) (node (lf 127008023044291) (lf 8486484160886587736122) (lf 127008023044291) (lf 127008023044291)) (node (lf 15101321431) (lf 720650713075810312) (lf 15101321431) (lf 15101321431))) (node (node (lf 14026940557) (lf 3342673) (lf 14026940557) (lf 14026940557)) (node (lf 90673421238059478307651596) (lf 7527046286976412385308) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 42336231399437) (lf 954873079682203720) (lf 42336231399437) (lf 42336231399437)) (node (lf 129757741613220) (lf 7453178237092054122508) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 13745439023113) (lf 3539325) (lf 13745439023113) (lf 13745439023113)) (node (lf 12349374612) (lf 7822239236948668891180) (lf 12349374612) (lf 12349374612)) (node (lf 8265082710607389065360) (lf 1026937270790029396) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7584194605) (lf 747680007421476886) (lf 7584194605) (lf 7584194605))) (node (node (lf 86322065875085) (lf 1035933474257109003) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526433) (lf 7896071254737473241142) (lf 12953526433) (lf 12953526433)) (node (lf 66526426882073) (lf 101165137043478) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577781975) (lf 909828290939273254) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1155085) (lf 3473693) (lf 1155085) (lf 1155085)) (node (lf 1026915284114751620) (lf 7379562404179991855128) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964745) (lf 7896107289032050409536) (lf 48933166964745) (lf 48933166964745)) (node (lf 53332287299617) (lf 765686709349597192) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 10403111059) (lf 3490139) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 837755300114546716) (lf 1433647) (lf 1433647)) (node (lf 121510062301325) (lf 1053952271484534856) (lf 121510062301325) (lf 121510062301325)) (node (lf 1108012517094375590) (lf 7305793435686459179020) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 101715631349911) (lf 1116976279532273688) (lf 101715631349911) (lf 101715631349911)) (node (lf 16577388711) (lf 7822320301741961707564) (lf 16577388711) (lf 16577388711)) (node (lf 14430134419) (lf 8634103164865969160278) (lf 14430134419) (lf 14430134419)) (node (lf 131407411994831) (lf 909809594007109654) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 6375596059) (lf 954875280248963148) (lf 6375596059) (lf 6375596059)) (node (lf 14161600707) (lf 8043735279319965663286) (lf 14161600707) (lf 14161600707)) (node (lf 104576584825608357357895706) (lf 936845487368699952) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 958525) (lf 909828291610361904) (lf 958525) (lf 958525)))))))
set_option maxRecDepth 524288 in
private def p41355 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f5c3f451b3906241b2235c06108d546c63b582f8919722b446550d5807e4352036c03d00d946be012843ea35b083c8cd51ab840a03128d4c25904fd469e0a485c6a34b116c2e351a380b600fc03851a1807e42b28cfc0eb0a5603128cec56b20f9466e0758d0f8a5a031245fc5af1a1d01b60bc806c908322fc420519990e623028cbc0eb22a5254646088c992a223228a9c30d018902be05791530279465602f830f018946468c884d2810f00ac04351938a2a014c1f9847b0895464601080c490b32164057518f80a6058c09e509d8cfa42728c6c41f0db9213e42780aea31704c42d1493992ae24e43d7403180a600c42468066a31319f42a5518790ca21d28c2c0f706b122f64a088bca30703dc8b048c7915a231a428c851015d4276057854b213a213a8c0d17507b5454612c9150a2ff014c064808300ce45f6421884ca2f7187c2b7864b0bf9450602f9140a2f30ebc19183da9147255c451517781ba0bb4197515b81ba0bb48ad5175928e22ca8b9c26d06b945c6187828ca2df201c4a2895712a9455605980b922a945b622d85ca8fcf1efc2b685eb0c421f9a41dc83b11d1450618791408acf159c34148f992ae23e2457c32907a522864508961115d251e4a4894690af215c05748e392ae238a8b5c12306b145a61e9883f907e22828a2c3eb01b645128b3c27f06b94596070817d00d9458e29780c4a2c30174108837302a1210e4a08842a2bf01540579153028145764b088a0a18f00f4863484b92a2212a83ec7af100e41f449b515b808a0252446c9511119456611e83ea90a7214c05748c39282230a8abc3f30b5e11428aac03d00d9215642a80ae90cb2504432515390ca2504429485590aa430c09d514583c64512430c94f10c1454618d805f06e20a328a7c37106ad453602d806c90e7254443948bf929e22fa8a5c0af10e62544428488981ee0542433c86712562222445c861129e210242ec95110b920de41b888a9243255c4905149862e0b2a8a3c0ff037d45160218094a287017c18d914184b20a32039c05b00e524ce02f831b04b20a3a41cc839126542560209094a27f10a42ce513d8846227e320859c907b20f444f513b84c609943de50f18c8a43c23f3c58f11d21f9c41dc83b129544e6315821b0d0522be45783d4a26f052c1c0513581161442899c19d03a144c6091818ca25f08cc0f950ffa1fe2282896c33f06b1446e403868522362552895c90f107644a645a83d4a24f42f4014483f907e22ba892c6830f8615ac48588e50b1d448e12d804504fd4476091911ca24315cc32181310b3d447e457889992c2226288ec341071e0d6288dc9571211446610f83d4a22f15cc88ac643024a167a888c38b2221444e1a0911182560d62887c7bf0fcd443631b880ea21704e41b4493b92761eba884c87d11cb252447248f791ee258443c510781d20faa437c83b10dd441647f89111151440e470910192c223da87fc961128543f611e86a0a1f717f43d788fb129224ea87cc8e111db258447650f78046009436050f58c8a022c11d81eea1e709a418c82c8a1e308e404581eea1df1f442ec81390b6143b618b82c6a1d70c5416450e98c821db42178506a1cf20b43f450e58ed218dc2608506a1c71a042b3c9471292242a2aec55d016e159a870c6d7101a167286fc8270fd5437600b80250871097612e825b074d436e1d390d984b6435e18b82c8a1ab016c071806c8d2b0ff434a50d38a620ff42694d299a52434c38287191a69434e69d87071a6534a66978d2d0e1a34a2868c71518e1433e8678ea308f23a72867c48f08fa3a6a3f7c7d30fdd4336415880ea19702dc0608248a193018423287df08c5431e02d80e1030601ba862c8c5218724ac43350c186820d5a85fc0bd005142f612e825f0f79170e3ef85c300c214c423250bb80c214c423150b98a66134a85bc0fd0b0942d631e850ca1671ec43db85c4a163082433a47f1905e1fc2857c7d50fdd42b6070805b031201b2855c0f7026942a631e851084a302c405c824c84970944059824aa14f1dc440750a58a5a1592851c337017e0932850c05b01c601c284fc8bf213b253c46b509b823209c401446958a62132a2e4c5c90f66170a349c6950d26203a84cc68d0d12203a848c3f72121425e2958061092e0fd4232508d8a56423284ac05b01ca1274038509380b614ac24d8464a12313bc847c5290995423624d8564a11715f42bf87bb210e0d5a844c80707a625544ab88b0a10f09f413a8028a10b1f2c2f887e6a1071dc4840c645101d41fe31187f509621d5c2fd880711ee41f64b08952a0f71cf483cc319059541de13082c6a0eb1fd43ab84b10e6d245e4ab8916a0e71fd4311876520e30b74837c807112a24d44ad506d8ee241ae31e880ea0d31e1c37c50678fea188c2588600a0cb187c2fe506381fa041c0f650618aa6156c062505f8f7e1f242ef87e6a0bb041c0dc505b8f6e1ecc37f86f9063a0a3282cd0591aae17446bc50598bae178c6a150578f7e1f2c3f35055a0aa0ea41d88afea0ab2c3c1d68c36a0a732741d78ba2a0a30ec41d98b7aa09f2c3c1d78ae4a09b15dc2bc8028a0971fdc19e83a90731412630f87f50c9615bc2fd50478eba18a42734ca39946175c2ed8c82994731fc2f68ca2a08b32ac65c85d5190d410e193875f05b941062a085451a4d) (q (ReplayFast.packedGroup 6 0x263c32186390c8a285c5148a07249623f44689271a4c2292a937c7f700f201ec1ce807900fa22a445588ff100e1f0c3cd8a170c0218d45144927924e292a935c25b0591249e9358751124e49bc9308a070ed21db452392631481498603e807724c149be3a8807d00f623449388a410ede1d9c4d08a470fe61cd43cc926ea4e3235444b875100ee01ec9318a470ed62684934926d8ed649b44d0526380fa01ec9294927a4d61d4403e8077124e249446992630ea21dc43b4876d1342291c52087f30f8249be49f926d87560ebc932d265139549ae3a8807d00ee01ec4028629140e1dc43b4876d1342291c52086a70e6a24a444b926984de0b82933c719148149961dd89dea4c7281c930c54309d1497e03c80770762497610f81d2a4b745ec92b88faa4b323942c6840908221b5c5205257928e443a92ac07900fa01ec41286490cb6197c1df83bb145228844dd89cb0ade0cf41d091050c05494e3538734a4a320c4407524f8782493629a878aa49715b4300524981b60312923d0f10189491631b8618a487011c04b5241899e134c1fb90a8a3fb03a48fe45b58a6e080c2da869f0c1a08ec33a50c580aa16bc28f90c5028148fe35b8746a47b18fc0f948419082014a803d23d201a122c803523d88ea11fc80446678cce48ee2bd8612a473082c07f81b6a46f1dc4287469f8c1a417234cc69f10161a6291ac105068206da919c57b0c66195c309523181f2080c0ec81b6a45f09fc1a18358a3db1d9c8f651bb836e06ec08386128d7f1afc8dd522d804a03ec07e846b0de71bb437987bca4571b043de52299032203a913c643101d48963228098a4471f7441252218cbe1a5a90fc40107fe1ef290ed0470871486e2958464a433246447d85faa42f01840625215867e0d5a909c05d04220312908c68f049d483e1098150a41b1da43a6520b8ed24202904c7831049481e10380c4a40b038c8ee52038d621b5a8eec03d23b948060c090d4a35701748d551ff81ce15828fec68f049947ee10a83cea2af1904407419f833e455c43a51f9877203128fbc311042a466a8fac13501f60d5a8f9c573227947c607b8158a3df084402e91bea3db1ac43a650659086217c432906500a547ae320859ea3d314ac231495b81b6256a179c2f3101d479e1fa8438a3cb009c21d51e3a17a09fa8f0c13d10c2216a8efc5af02811ebe45587aea3bb061c8a65187827a461c0d051d1a3a20f3a8edc3f508d547661ca83cea3af20ac1f54f139e26057c0b58f7e9e273c4c0b38f36a33f467c0a851d5807e45328e9c3cf0fb6474618f8824a0870dcc82151cf8a5611aa8e6c7db1049472e10891c981ee05428dcc8b7100d46ce3b4880ea33f04041ac518f8eda42028c4c8f3126d45fe041884d22af217c08950a381be13f404c509b87ea10f2832c1150b9e04f2828c807209f22dc1ea504787f60fe43de4505808a0bcc2828098a08b18f48e05043a2c2055c08083a7079e0c7c651c8290fb6197c412418381c2060c01e914c92c32564487868092bf234c4ac495d881616324adc565237215824abc04303c646ca2e1c5c30b892556093909a929f14648c4451f8a3e455a4a4c07722fd250607390a29277328c822473980c2467a043c1f9231d019e03b808680a7014c03347378fe61cda39ac7f30e711cce3f987348d9b1fcc39946038fea180a2ffc7f50bfd17ee3fa85fa89671f04366419f80f2067a159c07b0565068603c81a0834701e40d1444d80b21132225c0590895020e03b808288a301f4259444980b21122227c05908a10a1e02c844e80af015c143414180aa050209ec055027904fe02a813e8277015409d408580ee021249ac543208d16463e185908b2b1f0c2ca45938f86164a2c7c7c30b1d0ad603d82b4896b01f425a43998fee0e62300c7f50c0117f63fa85fc925f1fd483243a18fee0e821cfc7f7073d0e763fb839c87371fdc1cd458d8f861632496d051209d24ae1d7904280db01740364919929224ea478c94911e122764a4889c9223252448c48cd92ae255245cc957119922464ab889090f7255c43d40139282004a42fc94110bd213e4a7884e9067253c41948b7917222da455c8b91155225e45c8896910722e44414871917221c2487c911121d23fe48888fe91e7244447948e9922223a2469c91111a522064888880924b24d449248d1926a234248dc935123520d64b08834923f258448f48ad915a24ba482c8ad120923d645688f491bf22b446f4903920624b2443c92b110d201e4af880692b32574403495592aa201a4a9c953100d24fe4ad8806927b256440347af927e1eba49bc93d0f5d20d649b87ae802720d400948339066004a8e3c0d9007645328b8c05f22e145ee3fa917aa2cb016c8b251c58faa1fa28e1c7d70fd94236072908c851b017c146429580be0a52148c05f05210a3e02f828e8527017c149446580c211920a8c05d02a1055e02e815682b301740ac406f80b601ba03ac05b00e9055602e815482a701740a9407180b601c2233c06108cd11a6030846888c70184231518382f6460a85dc3fd2175428601f90a0a38320a440751bf863e458a111c885044546f63b6880e91130174102817f02a105de102805d02ee22228ddc6bd0051225649a8894a373140434951b381b6025c04a82492366091a835c83120d546de3b882f6a36b) (ReplayFast.packedGroup 6 0x46c3ed85c50b82445c211814902f61a540dc8f929377233c1d088291472187c3fa8827149e1efc525882b13be202c404896300f201f403d887b11f2233492f860122f61d743af875b0ea6263c3d68a21140e26845208a4701260e7c3ed842f0d62272c36e850f0f7a0d341a5827b097e00a246ac3a1104e293c82b89bb11aa0f144e54eef923e254a46ac07900f60e7c3d1910e919f0e844148a390c3e1fd44138a4f0f7e292c41589df1016202403c807d0ad2180447d890111fe23e4472888312b2242492f875d0ebe1d6c4c78a071342290404988b9142e15cc2178a210a22192c2eb853d0d0122e62f1858f0b1a042c20481f30a22085c29e86868e7b0e844138a4f105228e441589df101620244b1807d00ee1cf452388b911aa15a43db857b0aea288450b85cd0f92233c50384c10c2e1d343a383190f063bbc43e925f131e06a4062808b1e0d3bbe1d0882724ae293a467c3a1149620a451c880900fa01dc2a1875d24b2233c27448d591720e844138a4f0f7e292c4148a391056277c405807d00ee184c30a84c1140e150c3ae84e911aa2344441893f24be1fdc77748b9874220a451c880b0c52189c5038a17098221fe2ba86128e7b0e844148a391056277c405807900f61cb439e86290c56189c503898f142e15d43098615097a06bc4e5904b073e26ec19d87dd0f7a04c42d1835d0da6097c360473d8742292c3a987f3104e293c3df8829147220ac4ef880b00f201f403d895912a62334440891f128a497c39a898f0f3e1eac1cf89cb035e18542bd8575221e28842e68a1687434994936873d11fa225403b807b0ea20e8452387670ed6290493489a087431cf447e89250ea221fc51c90fd145218cc32d807d00f61cb439b88b90eea0e8441287b30c2549b643f8a3921fa28a4319865b0e7a23f4492880524ca292c1d086130f662094936877524f6291a932c87f147243f451492558c66203a87ed255101e4994401873d11fa249487e8a4124c649b452350fda4ca201440192550e7a23f4468887f147201f403b876d0ede281c4d084e907660ebc29e898f21fa277a932d25514961cf447e89252502291c3a992631482203c3b7927d134149569328a4b0fea1cf447e88d111fe21fc51c807d00ee203430e863f0c7a18ec4c78a07142e1d743e184eb08121044520895910fe28e41d883b313be268492a82790f621b72932ca4b0fea1cf447e8925220221fc51c877524f6291c93f8a070eba188c941863f0c76263c50b87c312a60ec41d69264a5071cf447e892514961dd493d8a47250249b44075281a4fe281c525875d101e49f43b589a0a4ff21fc51c863d236549f639e88fd112a01dc03d832505bd49ee03e807b0ea61cda93ac2170d35492e310924aa4df1f248ded10f22eb45d41ea422d847608b40624eef939606bc4c7492982620d7239ec73d10fe28e493a89291172292c7778a292366281c3168a170aea184c942927ca27f0c9c16f4eef8c4646cc503492980f201f4324865b0cbe28a4510856f0c0522e652388b9140e20044028a4b1dde24a43d987d30c26293c5148621227e285a494ca47149621fc51c807d00f620943ba831f0e6e1e2c494852f116e22ac34e926f042e277c1eb8327214e2682777ca471dde4a2c4124eef9172281c40087c50fb61f4c5108a4f237a285c2e88eef221d46f63e98a4f0f6644fc5254eef928a24848de48b99002201443f8a3900f201ec311862d0c6228a450b898f0cb615d43098615035e272c1ce887f1472229c49292632506290239ec87f147249d493d8a290cb60e8430b86130f66209418f9289041a0c7c43f8a3912c601f403b807b0f060314407873d1dde037c924869c8743292c9408a0724fe285c43f8a390cb60e8445c927da4fa209245cc75d00fa01dc3e287db0fa6288452785d1221e251445c84eb08222904947c767101d0e865258a4707424a2e29a928c87431fcc3ae87c300f201f403d88250f8a1f6c3e98a21149e174494588ab221e251449088cd0e6a498c3d58a41101e0e843b789cb13420eec1d789dea5171d7403e807700f6235449484e90f1a1cda940c87f1472196c525928b25022092945c87f1472196c9458613098212e4946c31f0f154a063e99281149d4a2e43f8a390cb61ecc412831f23664a263c592878a5e1a5a93fca4b0aea49fc942c7d3227e293a941c6970d36167429480e9085e10a42b0513f8e4a1c644fa913f14814a06407876d24cd46f693191bd148149fe43f8a390cb615d43098825063e14d43c5927d8e76203a93dc87f147249d403c807d249617fc3008a170c9215a42b78a210fb6170434b90970b3949d603c807d0c3a18cc31d927c90ff01e403e887f100249d493d88a911fe49fa93dd27510fe49ec4c78645140e1d74525527f94961d7450386370c8249f6514924b142d49ee43f880124f6277c92f8881116a087c40183d4a4f721fc401926ea4f3457443c4927857e1d2243fc92710fe18744075277873e272a93ac927101d49c6403879d221d21fe493887f101d49be03c807b073a49da43fc87f131e49d4525487fa4de277c03c807d0762497c43f887911062344880927114521fd4300879b100d49c631b9271140d49be93792778776272a93ac07900fa190c31c8645142e28a4503924b24c249ce46888fca4df01e403e926f075a))) (q (ReplayFast.packedGroup 6 0x4c5e40681ee9f1b0ab47c653158eb20ab41cf8733114f24944534eef855a3bbc39953138fee0eac9795311927e20e43ca530f8f720d72986c7f725e54c263e59308a617228c44d530986d2443c41e894ca60f42841f5530591d24c0e4a59056a2fb197c34d40678056014c8be8066a60320e449f45ff8bfe24f297fd2690b194bf63eb92fb905e1fb2773c1c91dcd4be618a8261051d4bde18792eaa5eb011c04c52f38eb20ab44a9915d0731099e13382690f794bc63de8269074d4bbe82485d70c964bb647c89090d054bae12c828e92a3254425a52e981d6158a973c0e707ca0cba972c0f5015d3a9633d867f1d4916de2db83ff08d519e633c8652a5c708341d281b6a5c3039c90352df8a7211a296ec30d05ca4b6e12d82c6a5b30094957904d0269475607091d4a5af00fc03752d58e3e1c6467d52d38e1a1c4c3838cf6a5a3114c01452cb80ba4b2a967c57b131d4b3635384b294074b344f3840f14054b36208840b13e14b2626d84d71d753c4e7898392a5671a9c50152178f7e3e1682b83af22dd3cee1d7832721113c5e47289229e271f5c959834125921f5c9598207049e20b4123863f0fda0e9c0d58889242d210642084489e1b3c4c786815f02d63e143978f649e1b3ca40b38f0d0e5e3c5a794cf290e5e3cea47acec302ce3aaa423c74f0ed2132a2fac5f511ea211a90bc3c70cbe209434b85c90a5e485a964c207049e20b43eb82470c7e197c412869723de4b24965c0610b914b2641387d7040e093c960865f0b920db629c882486cb0d943d1836ca58f1bd414a52b3840e0f3c95980b5049d4b164878958a587034428a80aea5830c5c06252bfa1a61a5495ec7690e914aee18d828ca57303c407a8eaca56f04140df40af80aa02ba95ac04d00514ace1e7831f0cbe4ac64148824a55f1ae4956c7e10f794aae06180b7051e006403852a9841603fc0ac44418a621102953c20d074a4a9618b83cea5470e94876433981ba0262198c339016a0cc2950c645012607ca94fc3eb23ee1a8257ccaf9076230c2892c8050b9a449294ec56b0b9a163a94dc63f0d354a6631d9250a52f18ec2ce52958af61852949c0f9036d4a4688481d4a517109436b528988461692942c7b70dad4a0e2ba913ca50315d42ce527f81be158a932c82f24c911061fe8464886f10dc00d8440a4fb037c04c527b808e13dc93bc3f7087149b63dc86dca4d323a44ac5267905a203a932c38b0fd9498e30f8682a4c318d42ba859ea4bf15d42d1525984f20d728c5c34106b944fe1c5835ea1fb10bc2d147378eb2254c48f8736a1cb052c7c9c7e30b953b7e2148de98ae61682527c4290b49292e4188696948f24fc492873494831edc36c86d7009a0fe421c4a398ae6167a514c33f06b5288621786dc942f0afc1d34a0791ca22924fac6b10e8d277e31b84c10c25272e31c898e937722044ac49a192121a024c7c1af0c2925ee21490e092c71ad4014487b91d2252c887473d91f617fe472858e8743258c1d08809101620ac414882713be28e45278a4b0bfe20141d883a9075e263c4e589a106821cf4503809310f60d7417d810b02620474091812d0576285c014897b0bc6088448686870a7a1514288841713e92436484890b11c623564a3858f0f42443a43dc3a11056277c2ff83af1342292c413887b149d1cf61d0882b13be17fc1d489cb06820ebc4d08a4b104e293c39e835d10f709e4933473d874220a451c85ff10062014525926111a224342a1882b13be0ec44c78827149e04c40918a1712f6178c11086868bff0e845258829147201f403b85ff114e234439e887b140e233e2a1875d09d121ee46a8a410e7a0e8441589df105228e42ff88a9110226ec4c7915d104e293c3df8a4b101620244b1807900fa01dc43d89530ebe1d4c4d08a470126233c51484c123da143c76f82bd083e10cc0d68028919f235452083a11056277c4148a390bfe22a444089bb131e23fc405807900fa233c9258a17085e462a43dc07900fa1fd43fb87f31452272c43d8a4691ab1cf41d0882b13be20a451c85ff115222044dd898f114e2494468915d104e293c3df8a4b00f201f43ad926312a6498452387f50fee281c51489cb10f713040d78de88e7b0e845258827149e20a451c86290c4e281c50b873d085e499a39ec3a1105228e430f8a290c4e285c2ba882b13be17fc45488811376263c405918a8bff01e403d873d148217fc19d839f0682272a39ec3a1104e293c38c8a4a8bff0e8441589df105228e446a894510f626ec4c785ff14521cf4409880b12c628843148627140e285c2ba842f0b461ef4097811f1e0f1ad4359802894430e8441589df105228e446a894510f626ec4c7894b121e22444138a4f0e7a17fc51486691442175c3248a4b1016202403b807b0e4a1a044fa853d0a86281c212851121ca024c52389a10ea644fa4ddc62b24bd23561d08827149e1cf42ff8a290cd228843e488291472175c88745ff87421cf440988170c92209c52787bf149620a451c880900f201f403d87f50c3e233c2ff88ff12b21d7c3ad87531342290452386b10f7a1d2419d82bf24ed1cf61d08827149e20a451c807900fa1cf451489bb142e492c2f188fb128e23524ddc73d1452233c1d08827149e20a451c880b00f201f44dd894511aa175c2f885ed0b3a167c510897b13ea) (q (ReplayFast.packedGroup 6 0xaba0e9c19907521f2c0e98bf9077e323a0e9c7cb0c0606641d487c518b60ac4402880319460c7c32f88290f8e1e843cf81d31246239434d8207095a104c2f3895c895b1a5c965906088272fcc1df8c84856330141df8c9c83a7328c3ba937526f20efc993937a83330e543018ca3063e197c41487c70f9636240cc937b079a104c5248dc50f06074c1588b5283a7180c651831f0f8e104c3e5819926f60f345248dc50f0603146c48d9f26b2197c41487a30f421e743df819d0736229445488ab11ca220447f88070c021d4425581d3095a12bc69941d38f8e29243d0863b0c7a358c69984e109ba074c2c682170bce1a648308cfa8827180c3e587c7194606649bd83cd1b124d641ca831f0cbe1e8c3d0879d0f7e1e1c3be8da314a2104c5ab819d0736229445488ab11ca220447f88070c02214c31d863d1ace34dc27084dd03a6163410b85e70d32418467f485389561d44651831f14a2031432f8829095a34dc257c5590d3a492485a44ad89c249d40e9441399460c7c3c3877d14a2197c41482b18c7e08b49c7869c833336249ac83950c06328c18f87750cbe20a43e387cb0f7e066461289bf18261e1c9c08bf90c7a0abc103869a855f18f41e780c5033709142ac869c833336249ac860319460c7c3ba865f0f8e1e8c3d0879d0f3e1efc1e692870c7618f431f938b14164e1c9c28787153a28b45188d1f018a1d5c063880712a62564455891f11d20e641cd86cd05620abc0cc819b095e12b44298013082604442c94a9d8c7a18fc9c38a0b0f461e74979938d101a1cb41ca9381033a0e6c06288a91156220440387551a5a2a7434c80df01d60be417e8273059d2a7631e863f270e18ec9c58217048207440878a9ca70b367c9c08d32a50f180c651865f10524a1c41486030cbe328c18f8d89079a4d649c286970c06328c18f87bf0eea282c062865f10524e46074869a9417282c9c08a2ea71f031411680df27114e365d9938117294e2e6a693811a154e260f7923d01f206fa54ecabd27022a729c3cb4127022ca29c2c6970ab24b2c0624d89872a180c651865f0f8a18cc2bd8d8925294dee612877d18514d661ca86031946197c3e387cb0f8a187462d8b390c061f142bd865f252a328c6c4d2330a6a362299fc7bd248314d439f840509993626651831f0cbe20a48be85c5259608b491c4c5b8cbe328c414932b22fa4cfc34b817706f615cc2e0859d212e1bb43de4b39863e20a459c86230c4218946858c051432358c59a83cd0f0e08b49b4855901892ce618f88291826367c5178d4d079a1e1c317862d018a2d049c28d1e8c0720a43e387c90f961f146068a231b0a180c6b886330cb620941df83cb079a0f143ba87870efa32a462d80c51b120ea459c8801248215d46a1862f0c5a4e1a920c7a30f3e1854309819709560e6c45386cc967318cc3e487bf16721d5c68a85590d2d2ce63d1879d0f3e201c4a988ab123e0e6c36681970956185a301c7c70f9236143e58c0d10521e8c3d0879d0f7e4dec65483cb079a0f1462d83a92482192433188230c061adc59c93590ea2201c4a988ab22020e642fd82ab09561d3a9acc6b70f461e8491f874909560aac2fd910507312ce630e862323663452301ca23018a316c2fb8d890c0641fc68a877117564c4c31086251a862ce404590f526b206fa920ca2310521f1441287750f0e1df406292410c4618949c3cd1516724e162ac9383845a4da2920cd890f461e743cf92f317564e0468a877124814e063ce879f09621d5c9bec93f124a1b32301cd8920fe34542ac937d073622a447f85fd0c0618942558b39011642d29bfc92511f949062ac8d890bee4df498a8bab011a490485a537d832e067487a8b38a6f70efc6065379a6ea328c18f877513c6330c5f287870efa0f341e280c5198e30dc3668733096212ac1568c8f16f618f42ac808d0ee214329bacca30eea4ddc1df8cc319621df49199375198d4dde6518775184a304c3be923318524dd625586cca1f718943fa833d033a43ea9b9c5fd11ee074a9b8c7d910494dbe2b9936d8fc61ef28e7c4a5239e12a29b5c03d00e54da631f869ca6cf0e1489645898f521624259535f87664d7a9b2c1ef03da010c04c53638982143a9b0c6af0dad49de36c86d7009a49da9afc765010213b649f88d109d94d763f185c0a6b70d14090835ca6b308b408f923c92bf18a44af8934a6af1ddc35486cca6ab1dc404982f8a6a7106c2168028a35f005c8d753518ec60ebc137832305c53f8e023809c9fa73f4c7ef872f1fc54bee3ea92faa69f10a4252534d91c223b42d8531d8c5e043c98e534b8f9e1aa483e53498db21ee41ab53198216163a7bcc75726313b5e3c588249da33de476b84d71da13de626d84df1ef125862a18960a68f102c97f534586660faa9a1c7bb06b14d069628682a67f15cc32f87db0b894cf612183eaa67715543504937926e23a42c653398c5a4ca299bc8e9126d4cd62589048a667191428653318d6e1df43a74f1b9e463c6c0e28eb8a65f2434341532d901a0be28d2c7df23494cae31d8a38a653495c49e48d58c4e1efc2f18959127a23a446a532789621b32992c4b10bf54c8e2f293218ada163a98fc64b1f05442e3e8910aa63b15ac2e9858ea1f318bc3e881390ba6043c2d890f90b1d4c6e3fb9268a6331a9c15684b10e69) (ReplayFast.packedGroup 6 0x3a949e9c481276f018402d90cea3ff1924965805d00b6397c7518e450cfa16bc50f4ea5a796285632492cb00c2017402d8e5d1d3a3a9472185ab143d0cd640780bd017602e4058818507ca093c34b91ff0ee20cd2380ca1509022854380806127951c063808a15276e20a423680610d124f5424693d320614f5624a8a14a7a7203c9e8c0bd016213ec2b053cf93a60c9c50c53cd94b20c9c4f253c786420a747df53b780c2125481d4a1580c2016c50a90cea70f18f421c4e7180c2016c7448e8f08ee3a3250ac701142a018402e805b0d1e39c47448e411d1e396c0c9865f278939c623680bd0162158438093c7142a4e1c030805b1ce24e9e4da8e9c9ce30d5423e909900b60184734805f1ce202ec058877106660a5c741539980c2016c741847d1d094e1e27d8701213228524eaca2313aa0c9c4cd4a1580c2016c753847d1d3d27fe05d80b1066d103650189ff081a2852990c62126413f960108015087a1db421c47018e02120423680bd0162018402d8565219d26d62398e968e034edc9c28a3d00c2016c38089b51426179c74e848d206126d6030805b136a4e1c74e49b58e0211b405e80b9016201849c3903b2062121c81c855f0c8216742b993a68e034edc9e3806100b61c0429e89b51f9e4e1c7f249b58a7a4e1451e806100b6284c2f38fe51f9d1c069db9385147a26d450985e708da1c024dad3b7278e4e1451e89b5085e1c7c51a5387a76e4e1451e93c70be604ac4ba49b588da02f40588021002a157c21c8fcf2732176c50f93870fc61f7c4da539988da02f4058855f1f9e018402d8fe59d3a408c7e6c35505323f327e7c06100be3f9c9cc8fe49f9b3f3c2488fcca797124c24a90389e63124c79853c7a78e016c0308e351e67125479953c789024f1a9e4c7d721cd4f1e23e805b1c714f160b285ad12e138de71c84771c6d4eee10b818ca76f19dc9dd846d26f64eda9e1c6af0db14f063db87b10b8d4efe4c9821f13c94ede9d5938500b64edc75153bd8fbe4e1a380c0bd0162018438053bba75611b405e80b100c2120424a87018aca40e237ec7010f621bf29dcc64114714ece03093b2a76f17b42f085d514364ed67248a24a76712542409022a757018402d847927564ec62498e88a757124c9d553af82c63c5287ec5730c8243f29d6c4c10e8d4eae23c853f270a018402d93ab0bda17842f7867f0baa28345128a1b12fe3974320818514714eae23c805b00c23a729d4c771012614429d3c5750ce94b960fe92e49c931f6c9c34e1f8c6a203a70ece1d1c3e07247244e1d839a070c70e53a58c4e1a0a9a6c7d10ad64d342c853a38eb64d029d0c76f101d3e0e09c8f82a7270a6414e939307ca3f229cfc56b0b194e761c687eea73727541948a229f7f018402f805b1ce23efc1518fd8a733018402f805b08ee12447385397a72e17342f089eaa72f27bc2e78a1e947f26dc1418a3ea72b0a5c14c8e84a727017402d938f9eaa39ac0b18fa2a71b017c02e805b271a38f40b58f0aa71b017c02d816702c238ba9c5d38b271a287c2f789eaa71b17642ee89eea71725d44b585d512e14e1e030805d0ae6171a4dac9b5050628da9c2c7d3104e1fa29c0ce8f02ca3902791c15d1c81219e433816302d23c42433cf2302be3d220a0c05710ce05029bdc0bd016215929bcc639035e07b26c4cd8921dd4dde030805f09020a847f25375a6ea395c14f8e58a6eb0a841548fa4a6b318e440753479c620a847934fc5853a0a647e2533f8ede09e4979d26d06ad4a1e02f805d067e0e0286fc7d3071e437a93ac06100be461e35786fe9b1323b44834b3980320a3254ec845118a11ec224800700a528c688f83d4945b1edc3dd826a941718e40f949cd87de11c4224406f80760364037495d80360084013904d0b4122a685f846490a71dfc35b86f8900713dc301c3f70995138630681be89bb44ec14644af8bf2068a209c4050f790ac602584a708750abe31b84b90ccd03d60fe80f5038605748c341d381b201c20ccc7c70f961f143d087bf1052180c651865f063e06640e982af18b60ac463889cd17aa30dc62b87870efa0f340628c75095a31242f384af09ba313c2ac869d042e08b41208aff14f618bc20944dd8f421e743168757268d12be4e680c5186e0ebc82a8b6d045a022434e833f271215642bd933f24650ac63e286030f7e1f2c3e38ca30332197c0e982af18b60c7c41483c5079230944df937b17ca301425687870efa2fcc06282b1075e0ec45b18aef01124b3c11681f303de304c34e880f254e1564075876f17f2133c17a8437081612c41aa901a8563180c651831f0f960f141e489bf0f8e30943c380c50f8a1efc0cc865f03a60abc62d8829095e2bbc967822d16721a74158855917f112be3e286030f7e1f2c3e38ca30332197c0e982af18b60f146028829063e0f242568bf30bce26fc6128787018a2f943d0862f05622fe42ac869d042e090453a8413821e0f542c788e511650ac6651937b0eea1e743cf87572702254c48f9376855f1dd430e863d0c7e18cc15783c526f62bbc5f28bf918260ec49c042af8eea31c46278c6320aa1df49c08c7483a70efc1dd8bd483331f2c1ca8199075a074c31f8aef077e41520e9c19907520eac1ca86030cbe328c41487c70f96074c15790a716f50abe18f8829077e0f0c61289bf0f0e)))) (q (q (ReplayFast.packedGroup 6 0x68472f818d03f2014428b8447088a1474751897912e204f475093bd10c6079c4b7884b1d2e102c01b896d010613cc7154051813e016c19a810b00ba06840c68e5f00be39d4016846d017a02c4028868908e63a5c0f384ff1d4238ac1f980cb039a13544b2923d0abd1a2602d8335021601740c6802d08da3a8c23793ab1d2e25d434688290d41068601693d3013e00b419a846d017a02c40d085648a070f6c142c687121e22d20d0c0f1017202c402d801d002a19dc34792cb1d4e080429185af034225c44358237120a262432785f70372394c0e485f91c563a842798096813f016c01689b5005a11b419a805b02ba397c9e993d1013d032e019807701e207e404180cb109a21244328013109e0a1409d44ff817a02c427e856087d3120401643e387c6203a0d0c201006b16bc09e402d805a068401a41e780420054277909124c210e20f0c327075e0f6a0d0c1a108da018479993ca8343018423693cb013f02f405886930ac900b601a802d00c212547da402d813e00b49bb8034813f124c01a402d805a07e401a805d00c2017c1508f5a805b11b405e80b1005a1592042d3c700c23efc14c8fc6805b00d419a81a1110a027c0428169019a00b4030805f00ba07847ad80f120ca3f9a0f0c08502d2016c085846d017a02c402e829d031a25942b080bb0162018495084fd0666401a04fc035066a05a4085805d00b648f404f818d12c9068633b8035066a05a40668225013f018419a8035010a07340b4810b08da027c9e8848d1dfd027e02e80611da6016c84c8f05031a3c0c96581a0810b070c0e0816900c2016c08580b90162017400e8015012e13f42798501010a06e4919809f1eea4264819818d206206862d58970813f02c400a80970a0213cc27e863d012a042c02e805b2132184c0c685a50f7625bc1ae840f04f225da042c0611f32122c7cd403580c2016c19a8e890d1200d474e4083839a032c042403580b6018423680b90162008400a80350b0e17842c585e71d2610e4041809f034218f41268249072228f204fc05b00c201747218161021602e400e818d013e25c44ba8e4f0b92195c0dc41a19fca203c1f482510d2220b408ad2cb1449020e23680350b0e008400a806100b6162c74984391fca179c2f0805d1c8605843228083022a042c0f94115901e0fa408a8649259625c411b9396822b02e4058806100b63a7c348824f21be28f2041c46d0042005421c806100b613f42478e9a806b016c030805d1c86058408580b9003a408c0418e29006a393c0dc81e103b606344b78a3912e100d602d806100ba390c0b0810b2046020c71480f108da02f4058801503fa04f44318873006a025c04a8771013e04540d081e7141e28742d2819d10063a64257880f1d3e1a4485841e78ee2018402e85c9101e0fa434882508343018402d84ff0a063a6c2418e92822b26249dc8986813f016c030805d1c8605840858e5d031a070c4b2403580b6018402e8e4302c203c40fe813d10c6217443980831c52042c05e81c1022a068401b80351d2639a44018e990bf23a7c04f818d12de25c43218a38813f02c4282805b00c202f405d80b9004200540f3880f07d21a448bb86751d0628e49e7843901262662041c05b00c2017472180f10106393c0fe91e11f99020e019805b00c2017472180f1017602e400e81b9037e070408a885b10be2184426813d013e07e41d280831cba39f416882d525ce3a0a811c06100ba498450785c90cae4e1450985ed14351a2602d80610d123a6c2478e9c9f9b00cc0e481148d1b008400a863b270d1a267e6805b00c2017472183350216408c72e815d2046016c030805d1c863a740c685ab0bb6173c74f897f12de1a3434487e90f66167a811c05b00c20174721868f1d3e16ac74e500b8dae3f463db85a29f9b016c0308fcd1d393f3e3be87029f9b17542ed9385147939c632085730b4538de030805f0fbe1bfa206c46d081938d6156904a8e03018402e87b70f62172a1f3c7bb0f6a172a19ac3e7066a11b405e80b10e0218f42b04a158f92443a380c46d26f60f9e19a87010c9201841f38e371c6a39c47e88a151f9a3f3a7e8c6491c6a39c4965846d00b63f449cb847f08ee16a42388a0f0b363a527e8c05f23fe11ec7f5835505323f42738c0b9016207940c282489c6b007400a86990c7e18ec0c28134866b0cd471a93b700c212047e78e7109220a748054e7180c23f3c14e900c9c6b38d42408e351ce211b40308829101e3cce9e88ea49ce311b49bd4e3580c2016c71a8e8908fa3a3a71ace35066a1c0432492cb08da3ccc811938b030a11f4030805d00b639c2811c05f00b63ce6742829f1ce93cce02d8f3300be39d419a829f1d093cce3808649066a4b2c23693991e664f4479c85a924a24e6a79cc06100ba016c721880f0b5620b49ea4f3380c2016c798c47d09123a4a71ac06100b638d219ac06100b60cd47988e359c6a11f471c4f31866a12040308f329c6f018471b8f3108fe11ec79c4e3780c2016c71b8e349ce3390c72e85ab0cf6287a19ac7010c924b2c23680bd0162018402e805b066a0f9c9d98e891c823a3c2388e870aca4f443498193278a396a1f3c0611ce20f9c23f847b20510f9e811849120410cd6380833507ce27fa9eaca230e4a2892752c48d092a40c219ac64908da018419a869b26f6) (q (ReplayFast.packedGroup 6 0x36543128b4aa8d3187c3158b42a8cf0ebca2050d7a1ae0e9aa32c61f0c52322aa31c567221d51861108a62a8bf1f7c3de5129910244a2a2ed45d165618a45a5545d8c6218ac693545ba8b618a43158b26a8b7348c3188b44a8b318d42ba804d0092168aa2bc32321112ffe5ff861f18012cbea2b861f0c4a2cbaa2bcd470c562cb2a28c62128a151562b694538ad635ca59ec62f167944d63229134a8a3104488146c78d8e41f2a27c6210c4e36429e2d3c5120151363b0944b88224bfa59ec6210c4e2cf2a24c04d0879511e2b692fea88b0ebc4ac54438c4218b43138d18a8370aac929491da83624724b1c6df0db210cc4b1544184420cd2a1fc7e1070150f645b9178a87718443de5439817e091a97fc7c325fd50de03f82e2a86b1f7c22d85c0a8671f4c4125431808a0272832c63920c9104e20184129aeb17442f18d74971f1d545c7542f92223b9a695cd2b0ec61d845c94d2b97821d946954b8f8eb21d5c5c7542d8ad2163a170d06f05c150ae040895911a613aa592cb2528562c7c3148b2ea85718ac3188d06964b18b4313862f164950a60228096a84f2cdc3188d0ca84b087c828542386420bdaa10c5290d2d507e3ab87551a5d507606f8096a83723a42ca5419843e4602a0bc583036a185248bd10f128a245c47185890b19505629484cca4d349a42ca54139b5e17346c154118fbe1be2a07c3fd0a621332a06c49f0082129a9bec7750fe61a9c3aa937ca8171f6c3de4ac1843e0864560540989a614a42884a85950a2c2aa03c02d13f9274601689d0a80b00b44fb5403a20a0e7aa00c0c102a14b4e3e492d2a7ff008c01282cf0186134a4d0c8f913414ff60728070a7f7155c06253f98afa00a28c0d181221d494e3aa9252a7ef052c2e453f5845203129f9c40509a522e632289451296238c48788b8a7e320a49b853ef905620929f6c7df0b814fae474891ca13342643cc879b0e6a4dfc300509992a6291c8809098a7d31f6438153e78afe00a2677c5e30bce33ba9f2c5e30bce33c29f1c7b70f6217029f0c42526c14f7e10580ff03714f760748564a7b7174499453d98fb21be29ebcf170b1d075e4dd81d6a7ab03ac19b53d38bae17b466c53d1843e2d629e7d0b70f794f2e014834d278f15fc3de51038ada492c881858ca78b22dc1e94f938afe05347c94907a202241a9dbc10f0fcd4ece22d8f04a75721ec2ca4f339e66064a9d4d1b907ad248e48c89230e694e6610f9397a2ea415a13dc43304f61b729c5c20301894e263d5839e948f1fcc5235387843e0cd29bdc7531b854dde2f085e31a0104562f185cd02294dce1868336950b086c5424985805a26129b1c02d13d14d7e1308315059d4d5e10f8ccaa69717842f185cd19d14c8e2eb8aa0a62b1d4c3aa8b4ea5cf251c43e52e19b961d6c6e052d58fe60eb419e856b26954b4e2eb9328a59f18949b952cd8c7e4e22963c63126bd2a760688a9ca58b0eac98a46798a3219e2862c201218948b629c922c9f37039c7cd4ee78eaa3b9a753c7c91d4d26d61d689b49d4b1204752529d8c424c8a257c1ff095d4a6e31b9362a4eb08dc94d52258e0e4b528bec31125c143e62b590f8929f20a48be494981aa253a28fc0590a3d00ae01589489f9b18d47e6436f84c60dba0f3c20f03cd488e32293a8a3ff1d549664c5b8fb6316a8fec75326ad478618e92c6a387189c94e51778c724b3a8b0c20923f942163df908493eb1d9c4fa44e1841e1382416c82d238544ce091936683a700ec0e9469f841e1a7a879c74121e541de18a9076a19f408c8678098a1d7133c266857507ee168a4c7c4cf099a009c201898f0599433e00c801b0592030c26650998f521802832c1af0c2a40ce3dd83a6a04702d405b82c9004e1332803c5430d013f9e41d905e9fcb08f49b44fcd835e38a27e3c2590519018e031840909453efe187829286df0dbc1484f9b87ca09327ccc25905213e2e35887670db1211e42387489eeb1eec1c04f1387be3c4a7adc3e5109911361f7844c9e67055c8f881949e0b1f6c2bd86690b813c0e334929495f32be41d483ad160d3bfe471858e964718845914c6b8e321c346354ee788224b32770cee11dce1d743ad8d2a9dcf3b846df87611a6d3b863a987570eaa34b2769cba10ebe359a753c5d10ad616ca591c62f0c5a2c8a04fc09f1dce3e2a74fc63b0b3d3a6607580e70d313a2638d870f0e4a36f2741c7e10d5e1be273ec7270e2233f2729ce53219d39a607183369cbb0e9c17290da9ca712049e54cf98e521c9c67c4e4f8e0a1c6c38c8cfc99eb33e49698cf489c3041c2704e2b84b609fa714c5750c29287e1079292936b189489949798f7a411c4bac6bb005122d61fa91e890c70984875403980721214365841490c3488c1e7485d81fe458242dc7690d7a12fc3a3484d81ce0cda425c84b192e174465c484b8b9a175c64f4849808e0252401c5d30bb2177c6ac447d88fa284c2eb8a0e88fb178c2e88a1e80a302c400a9225012900b601680510902017402d847d1c891a4632281f28d1b0a741518f4c8d130cfc1ae455f8c82168a27fc76d2089111e310856d0b191116484868687d31f6493a4335a58a1a1a0f3c60f037106860fc80d3015d032e2c287bc813f07340e18ee080a30fa4028847d0059020e1c78a2480a30cd4078802d021611b402e805b013e) (ReplayFast.packedGroup 6 0x15b43e187f528ce2f8c8da8ca70c963624340495f9ace2f346638ad30f8654a23cdc3bb13ce46e44af879b174a2dd45c494d7223a12c4532833104420ca47d6901123fb03a412780c10ac51e6e4af91b90fea0d04a3b89e71a0e47f49ec8c9f155e343419383af02460d7486d819707a64224458879b11f2419a9ecc7f528ee535c88e8a9915020cc419284b1075e37f484451fd92be46e43fa89e71a0e4e1464f8d0d064e12c42a18c9f28ee0cc4a95952892bf46e41a0951b28ee279c683951912be4e145be8b97134e29bc25894fb0a8653b40918b8706ba436c13a8329032e52f4a7888fd124a20e48fe8795299e2f2a4afd5190f8646e43fa947713ce341c9c293d912be3cec648495f8682546ca3b84b10a86257c4f28a8b29da048c1ae90db04ea0c940cb94bd29e223f4492883923fa1e5466294cf8eea53363ec84550df1257e25887c30fea0d04a8d9477075e257c4a9840922025334a7894ed299d4f668dc938513ce341c2ae93d90e52335a9ecc7c30fea0d04a8d947729f6150c64389fd2a660c9ca7687750eee0cc48088cfd0d2a4f62a8cd1b90682546c4f38d070bca4e14a8c8b7d172e269c11084b10a8653b4343949512122eb447189212a6a47f45e555198bca1f0c3fa83412a3651dc1929529066232444f284b10a8653b4a4a8cab281615f42689012a02312c42a19010a3731fd4a3b89e71a0e54646b58d0b1746327482994d7223a12c4556833104420c8c8bc8dfd237154762be940aaa331fd4a3b938517a254c46654d158f8654643fa8c8f2a3a3452a8cc56d0fea12c4a988be51952192ca8c5531864654c2a9cc02d13f154de2be8453080d54d63ef87bd0ad215fc2be858f210e042c1ae5533864e0ebc9884abd97662af4a948cb0aa631f0ca97c3af2111268630f89a10bf554b61c5916aaa5737f4a918dfeaa530ebc110943da87a201aa93c533099d54962be87bcaa4714a4267552186821db4a7781ab2a3653b436b86d9083e421aa8fd1010bf954761d7864b04424d02a8dc12d04fa0d725d3cca1075e2e9aa8cc8f120910e461c887f0aa2f011c0f855158ade192c8775513896247f2a88c42d0db5543e20486deaa1b18b4692550b84b21bfaa84c533099924be483892eaa0f1abca6e55058dfe5046a0888bb863a0a32419c45b094d105641988bb0829540e13686daaa031abc36d54ff88b64fdaa6ec45b28214f6e3e493daa067537422d87df0dfe17044319032a9fb1f84a21c45b0dfd341ea218d06a9f715b425885e1081614fc2c684e729f3234447354f7864e0f6a871d0e3221d53d62b6892ea9e707b40f880db013153c62b690669b23006401384389a8f1fd43f98d909a0f341c314861f1a09341e68386231a8d53bea6e90db0db14ab635792ac999b33343148cdaa9db1ad435994bca9d719a48bb54e98d6a52f440d870093db00b44f654e1a9c23392a73c5e30bce17ac5494ed39da61d4c3ac8ba2a9cb1fd43f98d4aa9c719143b6801b012210cca0454e18bca17a467954df983617845fa54dd8f721ad486b534b8c4e18846ca4c97a696325a9e9c32307a54d2e2f68c7c980330042f38bee99cb2b1c54b85e1155d25ae016896a93ef33949a593d313ed53666a6917b1a85440e3109102a9371c9c54a549780461614a4b4ce5a9b23394a4d54db8c3e353aa6ccd3d1ab2176c66d4ce58ba2179c67254b181d244d2a4dccf30b9e35ea4fbcd450baa33824f3c64329a210bc210843513ce0d0488e813106b20d741c6827521b652c4a5e81a70162093a4f3d4d1293610d42148421085e190c1a0813106ba09d4a5894bd042e00b44f389f713de27f44f68629147212c497789eaa937190c2ba8fcd035e1864299949aa9af133ca6ac5330a6a50caa68c64329a1534e35487770e654ca63df9328a9a304c42d254cd80b6018405880bd2999533e36d819721b553362b184a2a9975194a64c20703d9531e06e8332a98b150c81454c3957e17646b954c18be2175c2f68a8ea97f15cca0554bda95a00a4a5dc1ab21ad52e6a5c85df0be63392a5cca930bb62acaa5bc0b70ce952d63258d8ca9672ed48bd8baca96307cc0f692f5035602c401454af9b4a192c6c554ad86960d3401452c380fa4b0aa55c23303e603640c654a98d6a09aaa53c24f03dd527e06180b70665500686984cf2802172aa32c1ed03e2036c1274bdba8ca2f845ed8bdf17ca2f8c2a1949ea94b419c8bd8d16a947372c1938bcea9431fd43f98da4a93f12c4a4a4c118fea1fcc6085271929a49c2a04d4090a1d527619383d292c318a44b0549b885e52661fb84cca92f0d2c35a87bca92b192c4d09048a8ef51dc3ab94938eb21d4c5ca54918a8614fc675548fa91e368c3ac8bb2a91f1d4c3af8bb0a8f751ec3ac875317a15236a4687570eb22e5aa46cbcf0eca34e2a45c643024a1692a44c7530eb22eeaa43c289290b1bfc37d94838a72118a9f0c76d27c1520645983d291270c9c44988b328ff0b8c03f81f3042e0f5aa23c7f5288d51f645883da89d3150c04084e8a8f7372c3af8bcea8f31f644bc5477a8ee34dc3b28bcc91e323ec47890eea8ef1d743af8b92a8eb23c447d5433904e50ca5e0d4750ebe1d6c5e054759b7e1d8c5e6547382a2172aa38d4710c46187c69354719b2a18a4690546f8fc251b635d87bca8d7037404a5469a8d2))) (q (ReplayFast.packedGroup 6 0x3cec5af53fb9502299455693fb1545506e6a78ba5193e35ac9fdc61f1e754fae2f585d31af5496e5de8d7b197236e409c925aa7b34e140d783c50682436c860835d27af048c1c9534d8bc6179453b4fad835e0d047d692f19042272a4f3c9e723fd4bbe09c8d159a2a17f2939d3eb23fd139e93984e6a5db116c37e528b804652ea944c0910d21496e1938f68a3fb04e49a651b9a5520554011834d21ad46d620792fea2e7187c2ec92ed209144760859172a20701248d4499b93362e3a867c543066940d62a1856f0962192c2ec89a0a0674f5c8084ed389560c9c1d787c1100e225c171807f125624fc48d91ff0e5e10247699532a047233445894f697832f043a987590eaa2f0a5ffc62717fd404635387329f5b4bc486b4d498c4e187c6a44f37881e511a6d1c7f50fe6368a780c7f50fe63662769c53d0a1129465288c949bdb191409892889b2745ec47f82849b1305ec0bf81ec9a97108ca454d2b8cda12e430b4d15a8ea16c2684c67108ae1722657ccad075e2eba646c5350826134a2a7c54f27f5304e9258be5a6fe1b325ddc0270b092ee622b878a976350bc49e4b93922252025c7c4b10822111c88188e7032e2494a0d83a69713411c21d4b7991da254a55ec56f0fa241f254dcb8f1a5529565328b990442192c3414a5197ba2a0464988f18ade23c2509d5291591276686b83a700462762478c64b11e245ea4f3d1011229278690f846a93b3009c2c2826693a73cdc7bf815d1f6d268e2059037206a136c780499f804e525a4ccc31d09b9263e0d790db06ba048c86083c50776267a08ac115035e0d044cc898e933f4e141c9498f822a06bc1a083a721b60d7409183bb131e208440d83c521821fa41c9498f8c72185c4c790cf20460304a53499b8bca17345414999a1ae007ca9042858fe61d64a22411593ce0a148c78827022a26646b387271ad1266608a8285133228aca904999822a1fd44cc8db517721d7c4ec49999336178c4cc499b822a0a148c7882714aa54824ccc7f5022a513c3e18285231e20ac4cd83c5134629444de89e10ebe3e1208ac28513ce04544cf8999142254824cfc28513ce045450995209333045414289e71332274c4cf4a278bde33824cfc9e7231e209c4cf49d3850a463c4f385d70be217b44e9805d00c211f440d85c893a70454142834129c6279ca7689d30eda0d7436e8123084a2a324e9c34129da09d4a5e951d0e4e350a4ccd18f104e26644cfca1b2a41266630f8ed30fe6463c41587bf2a420f144cc89af1f0a274a08ac285022a267c1428a272a41267e4cf899d2a41267e313948f0f861fcc8c7882b104e548451983c51366275c2f18f84822b1fcc1428115291227644cf952093b318843e18285231e20ac4cd8a3b1e7627624cdd5210509045614281150ea61d644d29520822b0a148c7882706821db4a718115133617842e685e3170e2eb44d38a9a93370454142918f104e0d043b694e32a4253bc01089a7032e2aec016899b132e53a49454abb8f92496a08ac11505092a6e21287db29da1b743de82750afa52f208ac7f30682463c41588270eda5484a77805f00c2065c40d8819022a1bf454d83af13c6279438689dc9537538c01086210f86463c41586450eda511c4a988070812440444b86d70dbe50248bd94e904da01fc4ea82e295131efc8444a6d8f7e257e1d79456850b0eec4af828514da1c9c6da4a6d92be0a144f38a6d0e4e355a536c95f050a29b43938d9294db279c683828512be351c3938a6c950f15f48434a6d8f7e0d04a3b8d25177632dc1d78953220253c40cb83c521b630641ae87cb0216048c3f38ac492bf0eec142895f0e4e1efca3b89e71a0e368c6b38bcd198e1fd42f18f85078a30a24afc2850e4e1fcc14287bf28ee279c683895f196235345d985e31f0a304c8998abc92bf1fcc14287bf0682546ca3b89e71a0e257c6858a1920a612c4a7688cd12a6251488090491a86502c2bf857d210e0d741e28123180a4214556495f8fe60a143df947713ce341c2f1895f172a323c7c283c517f1257e14285e313ce341c258895f150e2a245364a878682048c899835d150e2d8a544c3412a362694a768b7b0fca056c11092ef1756502c8458a6b878a0e4a4afc95f050a178c1a08a6b1512048c899835d17ca2a1e86d87cb032e495c47d94f094d7279c683947729f60a142f1856d0fe61efc1d78f8512a624f483f83c517e6440492b86490c9653c43e38c0d032e40cc612495f850a178c3f987e50682546ca3b89e71a0e257c4f194ed078a056c1a083931a2a422ca05495f8f7e51dc4f38d072a510a161dd828513ce4e143cdcd4728ee341c6dc8bbd1ab232e43e18f3a850b279c683879b12be369468e8d4b1762368c88e939d0a862aec65785e504420a148bc495f87761fcc3cd83412a3651dc4f38d07270a34845da8d4f1466369c65985430f8653b45359533157e1dd43bb81231b420d743ec86f904ea1ef41ff94bc8f37279c683879b07761fd4a3b89e712be35a45e78cc90f86528ca974a6b8f861794a33495f8fea51dc4f383c5223a0cc44af8a6b174234245558c9b064a150c11095291bda47f46ff4a6b8fea51dc3e18a6b0a862e4c6469529153529ae3e187f528ee2de45358f3b150d2de641394770bca2e245bc822106521a1c489c91317c722dc1ec4b898bca) (q (ReplayFast.packedGroup 6 0x1e6c3218a6b0f7e1fcc2599385022a04c41ac835d04da436c0cb8c091806266c30f8abb194a2ea43ac88cd127e22c444a832328fd266e0988359181232b45d78d6d173e175c4cd910e980732bc55d8c029813445c1c94c03994a0ebc5d44bdd8f3615d47d64a6b89664e1408a83410f3604c41ae90db035e36740cb8359178a0eec6608a6b06460ebc88b8d83278a45ea259c34109652f6ea939400976f190c2d181f109ee43aa5d9c7df0f7a25d635c89749763116c32493f6974f51bc01444b38e4212ca5d0c41d0b452e4e026843b004e09fa259c4b3270a1e6c098835d04da0d645de8db7077632e41d7832314d62e4c5d091fe896712cc3cd4abb8bae2aea259c7210965266e191899a973f1f243e58c089563175c2f88ab089670eec2594b9b8ade2e6a259d38502620d7486d81af2942257c0cb87c1096636946648bcf0c3e0ebc4a991012a5245ec56a91171b1512ce9c2813106ba436c0d784b30c3e3e0a48accab075e2eb2488ccb3075e2ed2259c6a7270a04c41ae90db035e065c1368359173e0f1435394a112be190c3e08393222e24442d284090966245448d9101127e45ec1d78caa9223445ca5988fb122212cc5d0c40929152e7e9c2813106ba436c0d794a112be09b41ac87c119662ed41d7893d122212cc20483c529160e4a536c15b0725224644888b094a315f435c945e923b104448e8ee6942715f4957495f8ec61d545e7479b822a1e6c4af8a131aa20eec08a8bb71b561fcc3ac8a511b1e18845368cb494a332d41d78341146a1efc0d7863929d60f141d38d75182e0f247c293970c5a085c69181ef1a56022c9604a138776257c3cd8a13022a1c9c5e14a1392be04543cd8b9f0bc6189c3df8115174232f45e08a511e023e1460e9133142529462f18a51078a23a49818c1c94a30d040d794eb21b629446bf4ba18bc6189c08a8ba1078a1efc3f987591f0a3cec60f4ba1822a1c9c65f4b9f99322e7c5d08d4929d60f1469f8c030bae415c4a688b7075e52746af4ba1973e35743ac87bf19320ebc3f9945692bf1e6c9c281151ac20eec08a9385178a37043ac87f31b5e189c3e1895f198129461ae810b23851e6e390879a91271f04844479b91264e146ac879b29d64e141dd8cb91b6e1d549a58bbd1a8e1f0479d8db891271e6c528889297171d8c2c7858d02161b2ca1b869094a30eec5284b61a20253d2528c72114a12d7e2088917223a1652559c34121b60e9c1ae82ab021640ca528d38514a250f252ac671104929469c2876329d6528431387c10e3a257c665499b928e5202449c7210f364e14a758d4f29ca0eec30f8ba511261f044af8c9e8f370eec3cd49178f821fcc5d848938ec61d545d0484b8e4e41623cdc7210f351f162f585d115651e6e08a8bc110964f643e28d470f824e145de879b197236e49a583af119a24fc458889529ee085c44981230d2201fc9a84893a70a0f1456391b918364fac198925a90971f146ab93850f8a1c646ac47c5a7b20d049c281151782224c68387c52266048c1ae90db032e2944425891729423e0ca3a856d294a52bca7a484ba8362f7a3e2d3d91126341c08a8bc106821f049c283c51336212c5af87c5032e245e5b085e30f821f2c5d3810b06ba09b448b841114aa1fd455d8f85171529565c68d1d0fe63e123e2c34113b2436c3e28a5496bf178c1a08bdb0f96506c0cb90db14ab0d740858ba69097212ca728a549097324c64a8c9d1912326c425856f0c96150c25889a09337341c1a087c129422ecc4cd8b5f032e364ca224b5f8682266ca5091b90f82276486d882106ba042ca278b5f17f64d345c78c2a933732cc664899b19212ece6a28ba5193e35ac5578d0d1006150ca334893822a2f049ec8341270a19145288bdd2266048c1ae826d21b6065c769941b11262d866088b609127178c1a0835d21b6065c13686270f82224c5d98abb0e322eaa449d057128e0ebc7c288931b452ece3938bb29da7189ca508bdf1f0651d4a5994f5249645eca578ed31b1951d63e088ff12b20ebca1ec71d17a13e0e38e8da697bf1c746654bdd94a2191408a8bc127b20d043e09385078a2f740cb8f830bc650f46088bdf16c3178c31387c116c22aec38c8c0c96c330245b083af27b53e0e0cb86270f8251147c18d93a942189ca27947515aa2ae46c98a6ea8eb15b431385e504422e6c6c68be117592e6e3e881391735513e55f8bb51b4e08845f0c3af20452f7e5f08abb17bd51165f38c2b16ca303c6c98c14a87b1f2c5d3810b285f0e4c1ac541b8bc6506c55d87191951506e38c8cb0a7f70ebca1e52ef976a3cec6d34f838c4e32cc5458cab0c9615b42f28bff8fa24bba5eec3c523724e14313811517820d044ec94cb0f8a20840858ba729422d7c5f38c2d1e762d925d3c6270bc6443c4a288e32386163c3d2856d174e23525afc62729422d7c5ee8ad71e7629ba5eec5e504422f7447588b710e245e40b7813917592f768e1929d1ae52d7e6598a8b1956192c2f28f8294a304545e093d906824e14528913302460d7486d819729ca1f04a0d8b5f0f962f744a2910f0e3241625eec8f90e3253625cdc64b1a2929461e293d929ca04545e087c1270a2f740cb8a5114ab506c9fd8b5f0be24214110894b272e243c40283af14aa2e6a5eec3c506824e1486d839321812d7e5ff8c0517ba) (ReplayFast.packedGroup 6 0x363248accab0ba62a2a0d3c915034d27662f385f3154127464e885d10bd6299a4e8cb990bbe299248ac7e5122a364c38c9538922b0d041e48115105218fc2aa86970d42198c11b823b194a24524c7c56d0c422f7248ad0d71ada0e9a3cdc7df0df51406954818c834f04541e481a70cbe0f1c9658d22834f045431f8829101e0d044c78915182e2f0412f87c1034e1a8434d85010c9207bc0f981970216048c3cd8be118fe5284604899d0c4217f447d88ff11ca25642c9840f075e321a4cecd45155e1774670479b8f3604545e087c1133a32f460e89d1280a00b45db8996834f0d0460b879b131e069c3e989d9175e076400f801522cd069e08a8237042e245460b825f17c2069c6b48ad50bd234022e7ca970b9e2ae26d5c453094d245608a8555182e097c31f8829195e1a8410b8237122a2f840d38d691b16174c56a4be1974a2eb42e98a6e922b1f4c87341a7982e2f0412f83410fe6263c3e0938518fe069c31089150ba62a2c5f08ad6922b3634655891520451e6e4c7928b022a1ecc3cd89d898ff353c6b985d3157d2f662e3920f0b8129fe63f8bd9027229fa6ccc4a7281a45326c9c11507920f1c6914d8f805a265a6bfc1af0c3135c63d9859c9adb007c9604d5d89f61a824f3c9e720cd35266158d8b02722b52695c2370d41348e414863f0aa2347634b86a10cc608b2656c3f508cd1c263848dc884bf305c12f4ca18962345a60bc34102620d7408a863f1052203c3b985a5182e10c427d86630d420f1c13f801f0459305e2d284fb0d2d300e2b6856b1ae12e3e09c8f6e96bf1044316944684bf1c8412f491186ba4f5c1ab48938ada15ac650425f8682097a259c65b1395097e08a863f04be224c54d8c03195a34742598bcf1b4a15b46918cad2942275c60b44b384be224c6018115195a34744eb83bb022a12cc31f88290cbe0f241e384ac8967045465694a1153624445c78b97192212cc66b49118f822444690893d11ca2d7a68ec25f1126300c08a8cad13ae18fc5d28d691a1a3474691c831182134766568d4f0962327c1d787c126fa328a657c829244132b632b917698074f2408a48939126097a5ffc831171708f431f86a0956749cc22349a7846e3c4a449c1150c7e20a432f94eb07921f6c1e283c7077612b45ff895f29422e2c4498bcf1992369468083af0c4215b48da4893822a197c1e487db10520f1c31f84ad078a2ffc5c581151052197c1e28bff079218fc1e384ad29d6224c3108da70e3633b2449d4eb022a20a432f83c517fe52844af83c9078e0eec65187750f82224c2b68ab318064da429e855113ca269ca998a58980708dc11d81d91e260d62449cda7196624445da832711252e2e50d85511ad62e2c7274bff8c7e20b493a869b04763c4a5eed51f12a528ae310856b0fa204e45ff85b1032e23bc0f688e3263127b63ea90e689670ebc79b425f931e097c2598bdd13af275c31086231a19275e6a7862d1a4112ce12f899d077612ca2acc71d1ad512ce2598621034f069c3ec8d650e0a35aa0d3ca1b0792263c08a928b13b21e6c3de8d6b078e300c0d389d68967263c259898f14660f2408a928b078a28ac4ec879b0f7a32b41e38c030c92198ca5e93f3217a15641ae84090216048c657499d931e045494587d313b21e6c65e805b00c226744f6862126c532f63e98bae995f353c6b98c1523fa2afa656c829078e15449b48237194b0764a174c1d80b601844ce953893a3016c030899d13a1305e6b48cc91a720ebca25425f84be0454414863f18231dcc4074bdd822a18fc3b99266850b1f448ce425f84be0a120d3c115034e154435d94bd01222e2c331822d27e61a440258558971720a441293690f0e08b212fc3bb04bd275e3828d6484bf097c3e987d913ae29643828a4c93af1f643e98b8b17ba069c08a87f513ad30262b6856f1a89275e3ec87d3105242043a883c71042275c2a8821726d12f763ec87d3022a20a484087510fea435c1e383c91042007c2a89369042e275c5c5cbd10e0a2f2a4ebc7c127f62e2c665425f822a20a484087510fea263c94587c113b21e6c4eb825f13ca269c9e683af1125097e08a88292516263c4ec879b078e0f1451587bd034e065c84087510fea154460194bd04be0d7408581d902464da4324866327e61564604840917ba2e945b28bad23fa29ba604cd6b185a2b5c6c6856d17fd300e82384050ab12f763de87c10d763cec5c5c705198928ae096809106b21a4411b839293af045441490810ea22ebc02d8061133a00b4a9c89971e7627424cec555094d0a161dd898f1716523c3e08285145626744eb8a2f176f1fcc79d4b8b8fa612ce3ec8da70e0a3682142c1152516263c3e0948f09661e6c5d78cb3122252846d28da71a9e2ed46b98285064e24fc2b588e92752225410b8b8a975f069c4c78115078e2ebc1ae90bd04fe006c026855929aa134a5d7c551105218fc0ec86a08f37069c3d985850042411c20183c70ab320a431f85510a12076c04593690cc603122a8c5590aa20312259c9d90fa632cca5092ee822b12cc3cd8115270a36bc5d4c7271b59266e9bf90668f3712cc08a899b0f362ea46cc93851b820d04098835d21b6065c55d91211afd2ea63218575035e3f3430c853302622eda4cdc3bb13352e7e20484a493370d044cd4a6b8f7e4b4a4cdc3c517ba))))) (q (q (q (ReplayFast.packedGroup 6 0x551e1c19214a4bb0cf431583ad24ba21e48ae839aa6d3013492d527f870a4da2279c4f324fd4416334911c8bfb44142fe43358fee086c1d68334a9f318b42e6893529f24e7aaa2cdc10ec234e2aa1c2c3056e0452aa0c203036d54fe3b883309a1f44ec148437786de11ac4f0802706ee0a42165c0e500b60854687426985960b1c134874683cf03fc0f351df8402477a0b4c16902c63c3aa9ec6b10e9138a631a8e289f6b058c7aa4f4b80c201747a585af1f6954ee4228052aa731adc49352f18f664bc22b8c0f10ae216c2a9ac7430999401e3149006a2f706748bd54978c3e18ac4c55463937e150c4d654458c4e178ca314f4d8fb6018402e857b0cd2172a7a2c05f00ba1ee43d883809c5b017402d8e2c9e17017c02e805b1c7a3d1415381691e9a0d547854e2d854238b29f9c5af000528ee19e8366946f1f849434a35947628dc38e8a34946f0fa451b53a38fb21bfa3eac6af00c2017c3ea4a3794761c4451b49278ed6249a96cc42926c128f62d3847d1436173451e529b870a0d62007c15d001d404631c94449dcf024c7734d7f8c7235fa7f2c75520212cf64188fe4965f2cf4597427b8ee209ea510c76d14414a063b4929a9e4718cc7914c7f8c7231fa821c76f292d316e31a9280953b18ec62d4855804e4b62420c7c12745142e02a88548a13084482140878a162034284400f83f24fca001c163153a11ec8618087001e000c4205531807e449aa97c7c3075249a2195c32d065603126aac8290c663552a95c04b21ba04d2a92c21929c554861949088aa3f20a465183c3078214bc06280eb07d554660258438a9f70564a7bc34506b13ee626b8fb8a9df208c34c54ed840e0c7c34b94e981d2458a611cc2918461c9c6154c2390521fa43ec87d31856308c3868c28a9cb0914a7054e38c4a15b4087858f221226d2a70c3c3078203126aac65b0d3933be10f862b0d0533766778cdd0bda3552a6fd4df1b961d7469c54df8ea61d5c69d54d99e5e3a3c0af8f6ea9af0bf417d832b059d53560208072a99f1d2483b8702a74f3a949d354cb829a4f02a60c34723f152f60a28380a9771ecc3da8108a91f52b40148117035615fca4754b981b20262a59c6b308421b5aa23c621288d52be0b4815d1c7d529e0f592a9031552963f185c6a94708f491e4ccd999a189c3168cd09f5b1f8437f4beb97d63eb289bc435226d52763148a6aa92f1ad413986d8a92b080c0df548f828e0422a44c7e32a4949ce13e9272a9030964819547f855a41d2a3ac33f255d27be9b1802d0bc627baa37c2ad05b93c8e32b929490cf219c72d8f231c65519e30f9494a8a710842bb85a2a7eb096c9fa53c78fbe4f1aa27ce012a51512ea258d590c523432a25c6270c5a349a897c123225d3bc60d5811d03e13ba67748ff11dea0b647e44ee99dd20b4c16d8ef09dd33ba416a8fc2a88b04740d681f08e6f1fdc156873698ff06b463f5437861a0b2a9b6c57b26d95036061940ca83749dc4fa540d816e0cbaa02c25b059950061a08358a7f7082c07f8150a7ef08340df4ca19ae632846c54fe99fd23a8414e9012a4b70fdc0144c53a4b6310c2f38c52a4b7178c92d53f581860b1a9d7d3eb1e4a4ebc71c484f827a002442753f381e204f29f5d3eb1c8a05a47a553eb82ba057c72f53d9862e0b3a159c72f05654f4e20184caa79b0174108810327f205629e4c3810422054a600c7c320e52fae60085ed17d54f169818a87a3f22a1a9d8c3af27a54dfe7479003053a3f829bec58501fa0d629b4d033269b0c6c14753398a6e1192999ccc9055a30e2972c5af25c94c663139312a6070cfc9b652ef899227d2969c6390b0606b496995090c314b4e31c8d930c2a13340d690bea5833024a298d4ea51706a430a4beb97d62fbc2f18bf4a4e7421c8bb9272a4eb1f841a387bca4e704741ac491f923e1cca7e2c3f522ed3a067408e671f8a3ef2933d4c12971496e2f68c3ca4430e04907c1030f7947fe23c93b0a3f31f8c9e351b98db21ee435986b506ba46d608e802896ff2e042f18b7ea2ef0d0c1a28028a26f108489b4347868e45da851c047214546760608464a23b15ec6c94e81a23a3a028bbc3490051336e18e828e95272a4c54685f119b52a4e2f585e31525459e3d0858ca26f04c48904ce586be0d7419f8392944f53846728a271ab144869ad835d068600a288ec2a3052e39ba875c3a9272d2456098835e845306a411481ec8bd317a448a50e78fc615fc1a487bca103190c8268029023e167a833c1f303e208a40df50338fc644da811c09326653f36091835e9f5b537c6034c97992e321c64f85e11971325e64b85e70bc6320a740cfd71f8a3a027c2c04b08720cfc8234f378c7e499a07dc0fb01fa1ef2789c0b70182093a3eac7d50dfd3c0611993f4983b30747eb82a11d013b9e32292369da739f467d87151a05364e31c86129adb093c0f549b993721c544e04d238202171a5d7c53f175d32f604481ee994b08b40628089259931fe2c18614983b0a7c1548e6e982f1efc2e89338976f1514a488cce975f102c2f09036973309e436e43b7876e47e2541c63f24a1245648a8c9e8bd317a42e885e90bd62a0a550c58109992a0600a802100b6018421f84a4834f0eec1e281a6933b177c55645e99926177c54045cf933a173c2f485d319d1299e6b58ad70ba6) (q (ReplayFast.packedGroup 6 0x58bc35b88470cae1592b17c66921a558860fc9620ac5b208c762562b8202483a84ec519213958a60718c611d6d589e8fb8eb691af0a6c758484f91b6235c432884eac4b016c07180c483cf48f40f3519786060c1c75b91971d69588e18f8ec6944f289c76252b5a08e4ad2b10ceb906ea3aaa130c26104b20bd4071830f2c3f3ae4b0ec3dd066d586e28d8ec684c70964131835cac335854758561781c658561528eb68597148c1658ec4a9cf062475c549981ae1e4c2a5534788ee3b0a945c3751d71466629995c29f7b0c547a4c3711d7113be27794988597145c1658ec09e37183c8694c61853e0a94549ceb91d6645447584a2790463b1a23dc1811d7111d604481f288df11bc74b847b206d11be23784751d4517ce3f98c608bdb289c54994e70be617b45524edd86ae44b4767c04902693b2e2f585f11aa12f8662c85e518d10b6676e8f1a85ab3ec472d81671e910b4e16a82d905a63b3a16acecb05aa3d42532ca6517c1053e0a78f358fc61712793c639251531863fa87f718c139e632285069cdf39bc79a84df1d8139be27284d71d7d236628b867f08ee152a464c01b08c90326026843e80cf0324033454989ae1524397845191b22324228454989ae15220a1c1430211140e1d8862b0a05399e1d88e789ccb3994150829b1ccd39967de82a71cdd389e10683a6846308c434d4e239cca389c14f8e229ccb0a841548eea8c0f083c30381ba8e7b15b439e85fa9c5f4d1c793829f1c5d3986b0a91991cc258548cc8e64ac2b0a94153829b1cd9398614f8e60ac270ec41d48af4ac230ebc1d88adcac1f0104038560da4ee10dab05c21f136958262b9945eac0f125c36b4a29870a28a2986c3a9067a4c32b02c2ad1fd9305e3e48c16a19f18a486756038a861a1ab00c56b0ba2163aaffc3ab055a0c9c8b455fd8ada43fe087858e838b415c87f904a813f027c0e255fb88d6127aafcc63f238157de21495a0a77318ec527538782564ee25f2c4b10eae2f942fd4f2785420aa4793491f8f6a1ee437c488fa8de0ab448f888e9e771d7c79d519985420aa41538fba9dc718ac1d687f7043e4ea2712c1c91dc5388671291991c420b4c713519985aa0b647324e798c564e1a365ceb10d963aea731c8c30895147e28f9199095d38967128e6305b639e2adec7d90d6e56f2afac57b0c35258e3b68962abe71ed41ab55f18882486c28655ef8eda1b5a7e8c641085e3f4451054af8fe61d5c31888cca8db1f64a365245804a160492294af0c2557b659b8627169557ae3158627166157a617d80dd012d09ce35a82731441579e33491ccabcb43541f555e3958e150c54f52d781c24b5aaf0c23d0d35490e25284a701b213f627e9242abbf11f451255dd82fe1712aedc5e30bd62b1206cc0df01b2129aaecc1d30319575e12086a0abab1dac35b8748aba70afc162827eaba31df43a455cf8d721ef2a11c3a920960f4c1559422ab9b085433a55cb8fee0ea48444d239a462f62ae4c61b2472172aae3c31b22860a341318356ab8b0c6c26e55c38806182c26955c181f600a2adfd245143e184aa37c3ab28dd56ee3de8703227656eaadec77d0df1479600c91e4ab770c6c1bc828cab73010c04e55b786360dc426e55b5a70a2b1c3938ac4ab670d0c1ab55b18ede09e49e155af8ede1b62ad6c641085e1672a60d4c1005156ae3ec877d0df556a62bd93d2a9730ca45d1403b807652e2acfc04524f950ee995863b00961672992c56f26493e26a1d83a69dbb567c7c48edcab4f1db436f55a581f203f430a55a38c86168aad0c5730b39567e0e68edc9db707340e18edaab3b361c56885d31ac9566e25e840680db0394036559986320b3a51dc7cf050628ea234c52b08d145a68b4904aa72319042d24f1fa7221a5a78ec7c30c5e2332772cee51d653c6600d8070838b3b0c78e81c51e493b9678c81c51e3d3b7677281c31db93e260e48f889b7b36f4acbc7150e421c9c6dd4dbdab2e370c3888dbcab2f1c2c38e8dc8ab2b1c8c6e1559386aa0faaac8c02f00a5563e14e8f5ea7034e040b681631edd3ed67da816d02c63da27dad58f1c7d38ee71d816d1f69563e0b28e849c7739ac0b28e3aab1b1bfc4cc86f8ab17099c16355898a66180a68ac56f0c463452ac3c2a92019561613390ec916b125c45a558387e61474225558182060562a4cc529293155fe19e839aa95f083c0db4e318426055a0b4c169295e38c2abeca9f1a2e04e45fd4b0d82ba3ae252fcb4714be0884586431584c20c54146557b81ee45540a855799f8e00fc05a914caaef519410281ecaaeb03841274da99b52356c2f18dbcaae714c41fe846aaae346a4ab7c33f070601241ac514b8a4e452aab6d5530c32185436d83f72a1154f63b3953caad7130492255698c66196c30a556782f6559607b8154aac70c7414954218422055a32cc6592842184aab0c5eb0c5e4ca2aafc6351e05547e121865f2a3e1a62aaec14b0325498e3259262aab720ec50a45498a2a1522aacd177005204641ac54818d72117c37f527f870a0cfca40927eaaaf04ac2d05555a7f6172aaa9c7b70c2a18642029508973b1f6c41286690a66132a534c13124c129965ce8a690bc629925f0cba5177a17945374b9d8be217ac5ce49d193a22f82aa8c1232955553e2648612aa9b1bd4252554b870644b2aa4c3ad1199) (ReplayFast.packedGroup 6 0xe403880b708c643242bf85c4805f004cb1e400180263aac077802500a611ac23285a7005e3b0424d8e1911ea000405580a3027a222c0184001804a014c232802f1d82126c70c80131d56007401a813b1d8a080400080c7019e031475b830f2c8d04ee0178ec1003a589c012805308ca00bc760849b08a100be02980131d56007409d802f03f23abc8be84511d6d00be012805308d6004c09d8e1911ea03442d38eab000e03bc00092c31d7e00bcb23413b804a014c2358ec308ca11b42d380131d56001c077800b093258ec7578ebb03f219fc226813d1d8e21ac42788df1d6e153428a4001804a014c232846d08d6169c0098eab000e03bc09d813d015e430c000953a8277004c47a4053800a0d840098eab000e03bc01180c30a2614dc298852b052a3b1475f8ec11d66080403e80d100a602bc755963b0159014e0098eab0a6e58d4762400580263aac00380ef000a144c29b85310a563b1475f8ec1040201f4068963522bd001600b813b000a3b0402993fd1c31014e18380051d82009409d846508c6007401a82ff01d61ce415991530a410016012813b08ca1b8423180131d56001c06882531d8a3b0c0b28e19055204fc47a84911d6e21a48618213106e21147598053000a015a0b2c00b00720594757425381a2009409d84650dc2118c2bf85a700263aac00380ef040214648af807900123ab47598105014104ee09d8e1904a63acc109830785523ada018c49711ea00c475d402f8026008c28d85191d8e3b148f0802f06923c6cae181088427008c01a82ff061e084a129c0ad027704ec43588df08da002c24d84991d5e3b0475d8ec30cfe14542dc8eb705fe213cb0d413b80263aac09d80ab03f20bfc7578eb700163864129829d1d6504fe0098eab01de169c47a813e84a70c6c129413b80263aac077813b2c7623d470c42ff8622004c755800701de007401a80c50e72589406380e71d823864757816303f204ec28590c30002211445e4253803a00d406280131d56008c10081f903fa3b147578ead0b6a0414050828e8427273476386f5051d004e009821306223ada109c451002602d400b847a82db1adcad5401382da004c0548eb282db02dc0098eb3053e587c75b40ad85423862054c035053e0a8475b96251c31029e39f881d0f79029600e8035018e0344062852f1d81004e945801281431bc437b87bc805f009401191e10dea1cfc1a491f92355004e011828c800f001c17f8023051a3d24003c2ff004a005c00e80351d660c0c1838eb71d6a004cb128e19005e52b41d280071cba0a6475840079d660c2c763962d1d660c1c75a830b1d8e1d0c75f872d005e0e94756839506063adc01a82ff0026589470c801d22fa3abc8b18ec1015a02a407780250cfa17e4257887510ee210c4658905096a193c00383f30b4e3af4a418ec308da05b2017ceb306063adc01a82ff0026589470c801d22fa3abc06291631d820c1c75a830b1d8e02b4050802500460b3c8768741065a0f3c1a491f910463c643be8ec5020646ac75593f31d79004e759830b1d8e14d475f85391d7a0fcc29d8ec5003a458c76083071d6a0c0c75b80ad0152029c05282ff01de008c3c182c9059e0b941ca83a51d623ab412985f9095e21d443b8013120a00bc3288e190cfa084a8b1c30b1d8e00d429791969e33207c3a087bc9cdf20943d8874688a30aa470c43f18a3614f475f8e6f0a2a1cbc1f88450944f1f8414486fa939b146c2928ec10e723af245ec49300a516e64638ebb01a2153475e851711b227343c885a9144d1536236867f0a9a3b1428c94988a9b0ff4030846d0cfe034429e84a90f2652642a6851b09aa3b1c9208695054a182c758803f0b7246ac8bb86f28b7301842dc9531068a1ef228ac0d10a7a3afc73785150a8d213e29c80350cf30c4cb1245bb863e1276071961c85670c4c8b1416d819a05b402941f586120aca01cc1f507fa3afc1fa8ebb07da127476080871cde1454760848501a2002c7578ec30cfe151c46d88bd00723ac48508eb70f26335224ec1f501ca3c620fac53700163abc99c84630b4e16ec7618eab03ea3acc37a8ec704c6113424e8ec0889b146c2264263806a0bfc1828262893b00d407291a3232a5862226c1f900aa034433f878d091e213c2a54263ac4a3ada0fac29b053e3ac48508eb6806b00d476081f5040e3abc108820d042a3aac95c8ec52c723b0c2d5813d10d6241433c40d181a20354b1f421380163aba01ac2631d6602ccb248e1900163abcb268eb705363ae475891a324023b0c24d82131d563af446290c302ca00d2109d6491c32098c759846d093612747618ebd1d761b9c22685a90b5a084c762564d84c6592e14f8eb28427084c7555169875245a2b24c2632c8f0a84759564584ce0b3ab21c6b70e861beab20c0d3019e58fe757800b1c3100d60fa8211041a085475592b9006a3b12131cf4904c558f6755963b80163abcb1cc1651d8511ee23d914cac6f0ccc75b4263817e098c14656358b563b0ab19c361051958c630588472b8558be75594e78b5a3b0a8d5c53908d5424e1088158967314cc76248d781ce46aa293c49b1e32424a005c00b1d660a7c75b94e721aa235a0a0c29f1d6d002e75c831b06e22ce485640098012002c0a045219d8e030c05a851b0a4a149c2908ec11d7a3b1475f845f08b6))) (q (ReplayFast.packedGroup 6 0x3acc37380011d8e016c01a80391d6e1e4c020d1bf1d8100e60068ebd00023b1c0058eaf00b600d4001831300620cdc76080c51d7e0f44068851708f214ec1f98ec5089607ec33e88c51186221c46d82270a8e056c9648041229900be0008ec700163abc02d8035063a558c97c8cdb25d6588475a80191d62585c062914d00e214bc0ad846d1d82098401787932c6d00be0058eaf00023b1c2978ec10a763b1433e80d10a2601ec0068ebd00b2152c84e88dd0602221c75b822707a25032006c0011d8e213c0068eb68003016c000802f0dc21b943718eb31d7a4be475a80391d82034428d878d00f23ac401f825925d600a405a83ed07ea0ff40298ebb1d7e11b42a44079ac2e00bc37086e31d7a00e476086e51d664be475a800b1d5e00d4029846d09323aec761867f07e214c48ca961480a701c495588c880730394293402f805e3acc14f8eb71d720c4424e402f80f20e8401c8ebd0a4a00bc76090951d7611cc1f7844b118e01640058eaf25f23ad4184807d2c422164b208eb725ee014a03ecfbf1f32586203cc0390eea016c00086fd00f200fc12c80290d721be43f0914280f31dd401c86fd1f7a014e0178ec1212a3ac401c8ebd0a4a3aec23983ef0896230444680e5006a3ad4b0c8255232a0c3c2948ebf06660b440fa402f9d86014c1d080391d7a11e43c680d10a4a01640058eaf11b2236c46f88c308960a1c1f985a70b5216b475f8ec51d5600bc299826310b1014e01c8ebd18c23adc07184790f1a0344292877500163abc01a86fd232a3b0c46c88db1186112c14383f30b522ce475f4039807202dc29585311d823afc0068eb700a61164850960f1d76021c96495010d9612146694053807214ac760878d00163abc29b8ec50cfa1a646d8400d80720c8405b80c3053e0a947598eb1001a11648d1403980b6000401c8eb7053e0a947598eb11d7200fc12c802907fe10041a780a10f7a0a443f18376807300d41889624806314d433c402f9d5e00d40fd81f71d8a3ab429981e70c1e19d2009c00b1d5e145c29d8ec5268e19f4a4c400d9d6e0a3c12c82a51d61002635886dc800f158431e8564800b1dac17e400381d60aca000c02500023af40028ead020a041c00185130a4a148c28e8ec71d8a3afc30780a709a5000e0048ec500a6003401880051d5a000475e80131d56001c0778017003a00d40178eb7235a3b0401c8eaf03f2000c70c962501c614cc8a68ebf02b601f4057403980a600bc01c405787c22132017c02f2c95014e0178eb306220502018c0011d7a004cb17400d803a00d406380d1018a14b4760400980460024759831b2c660032008d2a710564dc2006c0091d660c6c0098eab0402000475e85af000a3ab40838105000e03bc01191df10d6231c008915f00f601f40068eb51d7e113c1d286e126be0a543a2837f0f79004601180310dc20a3a004c053053e3adc0008ebd00223b1c375831100263aac10085af000e03bc018800922bd014e0298eaf053e3adc0008ebd00220c4432480051d5a004c755800701de0d8475c83dd254e3ad4a19807b00ae03347348e1880af08042d78a6d015d014e14f8eb706220a7c01cceb71eb63ae2008c29f1d6e004c755820100023af42d780051d5a001c07780350626029400880af22be00e40ad83611d5e0f8407383cf0356091a008c0051d5a0094011807b00fa3ad40088ebe80730a7c75b8313014a004c755820100023af42d7800701de02bc0b18b0d0b763862008c5350e860b3c0da84d2800b00140088ec700263aac03c80011d7a001c00e80350626029401c80c52c4a039c0758e191d5e3b040b1851725ca58b201cc0111d8e004c75581fd00f2000475e8055000e144c29a853b0a5e216475f8ec51d82231c01c400580223b1c0098eab03fa01e40008ebd00aa001c75b964100a6216446380050a6a14ec2978ebf1d8a3b0401cc3f30b5e4d1c22440059d6e59040098eab03fa001c03c805500a621644828851111a001475c83610072004476388231d8a015c75a802f1d66095c0008ebd00263aac2d780111d8e07f40038025006a206432a86530bee17e475f84d309961cb439d82b5072a0f3c1ef8eaf101e19f42788ec080af000475e80131d5600447638eb710463b142d7964103fa001c03c805500a6216448280250caa17dc2fc8ebf0e86134a029c0111d8e000475e85232c59001675b8039005e3acc0008ebd000a0b2c14e8e18800b3adcb2080048073588c008c02f1d66050418880011d7a00bc75986eb00263aac077801d006a004401c80c701a259040628ec11d6e14b42948eb91d8a3afc1ee91d90a3d00e60178eb30282004c755802f1d663ae40008ebd0a4a07f4003807900aa216446388571206214443980110dd603bc012803507ba0f3c1ca877b03461cb42fb8e691c320cdc9ea80b71d82134c8c98ebe8023000475e8525005e3acc37580131d5607f403c8055000e03bc00e803506c200c442b885922be20dc46385af053e015c7628eb70022466c22584791d8100c60008ebd00263aac077801d006a031c06880c51d8214b42948ec5218a3afa017c02306363d24146400580023af40098eab00f207f4077800729ce457a000c0051d6600040564005800a0d8401192ba800300bc000801d006a1164b1480c506220c6cb258eb6805f00bc0098025002e) (q (ReplayFast.packedGroup 6 0x18f40cd46539052194a24ec1e3093927663b39202939b15cca1d420b8416451a27ec0df09f926ee19f8a86934f174c515499b80b654c24c7c7c327b524de3e1893692931fd484c491d8692488248bc761122d24163df927089d318ac274485d8ebe54ca284c85d0a11233e00b92d2847708ec4d345cf8c5a2472248cab129850b6e16d85ce891718f499d42298c7208a2241c629119d066e418819a88ff0fd41ff85a288ef012489344718c7a1a84404850688df1ecc7ba4227844e11bc23f847708e23a52113c2270922122c2418e9a892340bc2488e92844f089c818412f825e047c4ba49038c7a1db42aa882f884a141a3a0c82f0e8123d60958a3891bf1a042fd853d095639e2281c21f0a05237632090a690ff19a431a8f05281e21fa46dc6292c051ab684181148d4b1f0419493a8882b1a94356841491b304e47c048cb88124b1a464c7db286a17041e08bb890bf4574abf457184720faa2b3c56714290b8e32195a084470c747e34113912a0b8a06ac56b0f92178c313910f288a25144a1894b11c623b44879601273e16c42b88681006e07e40ae811301aa217c11148c78952476c25348c58aea4452461c12908561682460c2210bca4e9245fc28904d522f619e910a914f1f0c2ff488fab0247c42cf488d906218fc94f488b88321672443c625033a2f72143c7c3050d21de22d87df0ae6170243ac63f2bc121ce297804090d70ec4a9048698c5e043c7f39600844f089c81c485b8aea51648f148578cb650ca428cf1f0ac21a5a427c6a1212a0632426c3852ab2049c896474b8982202c404874d0e961edc40b8612908b2114406880b1cdd211630b861323761edc1dd83c5254e1d3a335c66b1e4d210e1d980810c6241bc171483f8efa48fc3a7876b20ed20de3ee93c8859f1adc35d82ce903b09e46724803898256fc2c181350096010c94042db85b6176c4ec42db85b6177c2f58cd885b72a342e88a8e85a70b6c1698ecc8fdb171c07b8bd88f8b0c6c149400387020c6c001477b875a17fa3a0c38d0e811d0e0ce83ad043226d493c957e8e830d5c3da87ec8e770ca477140098ece1eec2bb8579210e00242cc835c8e5b12c44cd86cc8e270674abf470983864d0237bc8ff11f2256448481cf0d051bae19f93c48dcf447c1b346e582460652371c76700111b2e3fb833d127119fe334857b13bd19e62eb8a148cab15d426095bf0b45194e3ec86630ca31e1c412464f884a569a307cf3526ba053496845bb8b762b6c1d48ad88b770ebc1d58af28b730ecc1d68b6e8b6b01847e2459b8f8649a223ec25508fa25fa107c1b7037a083c309455f9da23dda16dc07f05a63d3c16d8f628a9b487c231454b8032008c09a4549863647ea2a3c0b5287114ee096811d12e9149e3fb95488a4b459c887452387160d5a290cc43044230ba28fc049008a07c228cc0fd27f10e6639988a70731145e36b92030d66502228ac33f28ea2e9a289cf070a1709e409d44f1875a26ec4da44e784f2448225ac0f9037112be021941c893b036c24dc043012d125e325821b22e5119e90f8466890f09e40fac80d03ea49b41ae447b8b0616048434451976e524468f43d7a09620fc1eb403180623a24228871f0e2636ea228ce8908a2370a239c769275911463618e890e11113e01382c7059a0c6442d444d889a113c72c82991f49113e15182971cad11367d08e55053a3e7a225c023002e09fa224c03f00e510c63fb83ad2651100678386da87e3101426843ef84fa462a1f6ce770cfa39ca15ac12d05690e868bb835c86ff4c3c36d43778862157a185c6af2a210c26ab79546860f1e843ce862f0bfd0bfe1c2921485c3012401f819085ab0cfc1c290328597116c8c342b584ee462a159c2410d310a1e3178286852b02dc1e6865f077e20a425686991a1218fc0a58246850f043c2ff426397a22ef42a18b9684ab200c12a85eb0be234f2130c64b22e5095640182551af5095e2aa90a884ab200c2f28d4482cf09545638aaf0b9a2ae20b0d4d902c23c440b58e4082c3059c0b08e3284ab09543e28aa484ab178c9914253817e0a3a113c46f090e3a72109c21f1be6399a0ebcdd51bae075a100c6230eae12c4273932483fb017c00641f7a7020b520fac421086a166c89041e7868a047492c416587661d94a15414187661d94040863105c104fe3a994d2827b108c9c8413b8ede1b72082c1ab074e0ba40f540d18ba215ac208862d0b19033e00b811d29e503363b582bf0e9902be13b813306b902b6af6862f0c563562055c029209a1074ad140a9816252c407493690a19029e9a594db1ab1029640588090147141c287807d81be025203cc7f50f86263a02cc7712045014e3af87770d52223a020c31f240d00e62fc88be806b202c0f9403199ea48947278d02805f0e9497192a3037e18e423a4013816a0a32006c2592569002e1fa8462800f158400385650ee24942000c0011c320a841538a92800744ec147400180061b84b14800100723ada000d62900023b1c02d8035008258a400186e1001a3af40008ec700b600d428b84792c960c74062853500263afc46d83f31cc5000e0178eb3000602d405b80a88007003475e802f1d661b9c0008ec700163abc02d803500a6592c75b8003062600c476080c51d7e145c23c853b07e63b14225909f1291014e0068ebd005e) (ReplayFast.packedGroup 6 0x33e22ffc1eb022a06fa23cc43d08721db49e14141a7de0f3a009c03f04b200340388013089202d497581410fc2016c19f921f1099050612c803f001a004c03880b525d63d243778f9f1e2211e41e281408a832764ae94479807e003412c83bf0025050601f807100b60cfc3f08f630892208c05991330f7a41748268569070a20643f595bd191a3a6c2f9805b007e01c419f8255089244cc07290a100f6074c136808726ce042c34c8d070c8e203c3a8814108f2150464082791fce1efc3948c7d185e1dec5814141810e00e434c8d070be609b40a082790bfe393c1d888a719c21c8c6b045ff810e1efc38f85ff2c260ea41d889a315ed1c7e38f832919bd1c7e394871f1abd050601c8d070be63ff458387bf076217fc0a08b72807300e47b441418f7e1c945d18d0b1ace315c156814096e7338458ac72719bd2c1e2dd8b07163a2c543df85fe960f1ca459a8b29175e2d222a0c699010e11e4640854116062c144d18b068a83021c63d854116e6268c5ba4c81996232dc3258ca88a8315043928c908a8302042a08f0898f7321c5b88c8518f61efc192884288f311e47ce8c2f160606746404479a07611e481e4f9f801a00fc0388f49016a4bac3778259002601ec22487e101ca016c19f838504aa1ef4857904d29de27da7a4c259007e00340098071016a4bac224805b1e913c4601f800d04b2004c7cf84489d6f182c29993d2801b09649a68eb7001a096414587e1007e3c4408c806b00b60f344ba8029018a11548344eb7807e003478882590232016c146831d12ea5334014400d9e220d540064039a01a402480b9013202a3e4426b8038801b00fc8a680e5001a3adc24f47798a360c143c887789f4317446c24f1184b23e847cc803f1e21408e6df8d811b362a9469650219b7e366c6af94f11a59403e25894509fcf3f9c5884ffd86460ca45e84fe7993e30e46488cc119920eb448b4fc78f821f0c6b04b2196422cd27e2c63b0b493ef682685a29f4345447d04255a91253020b3c25502cd16ae2d685ab201d3c7678e90029f43096401f805b06b20cfc146831d123e11548bb4f9f82f24d9a7bec56f192913c61d684f09eef3b544264f75a09a555a7b1c7bd1e9f160c7a74f5ba34a15f49f34f4f8b0200a276ac40328e93b463908d2c99a71edc669455f9da2157c76a84e51ef93adeabc803f229a02d497587e104b2016c3788455068e3adc1ac42578ee2095a006cf4f2af20cfc006915106b10036abc803f229a02d497587e1238e435402d800d01f61abc8d48121235e1dc417c83c5059d3d3e12c8f4f26992c8659186311a152c7e58f8b2b16422c8c4c74f4f80b612648a18f490dde1f8412c936706a60e1474d4f498fc2096437c86b910993c767fe85ad1ecd3c6e65f872119953c4614780b526ce4532104c6a104121a5a766c599216d2f9631186a90eee2f92763c82929da1a6a762c0c109953b0e82c8db91b1a17346b54d25857e46c24cec5d1133913b62768b290c563492760c5352a693afe0da8ebd8b06042275dc20d24693ae605980c10ac9386670c90b28027004c0384eb780b600f4ae04eb58af617125fed4270c5e18b45954a73a1f23632538ca7117fa29dc2e88a7297fb174c2f58c0e94e329c45fe85df180d3ace2ba858302691e3e81f878f20293ac607981c922fd3abe12d90ec9417282c0f54ead83d607cc31c93f69d570c44a634e9d89024082505ca0b04153a6e3de835901fa4ad2749c0eb0ac93a262d3926719e6176454b4d2b901a20246954e77a4ce2ae467485ef1af5287e2708a1f0c0e167a737c7b50f721bea424c50d1092141a734c0930ee250224afc95f178a1d646e0472d8ade06743964e638eba254a15ec2bd04d5241ead687b714411b9e37383d4881f103c49b488584362212450c19d060122162f294e290fb1f043ad852690f328c451d4865aafe4c2c51d464d82fe092a278c56d033a1fdc03c85ff0cf613c2180c8a12afd089621289d883f744a44da41a1843617c40ce89b510fa21e44a3915d221e1e8c1cd40f58bc64c82078c77d247d034ea7a890719dd01ee07091a2801f0cf482b9397261225144a6815d03f603c400788a3116e2194825957f07a6221403d8301038603d406981a10c9a089272ac7db0cbe253c330c20723a1053e330814e9c9f0ca45ad4e338f721edc0a681089c334ce49e045fd8c5e06742b685fd2afd375e3938b0e9bab0c6c2374d3d8cbe474a67ac573252d336e78f82470d353366315942499a704244ba4c61a8c22d2a5eecc690c562c02276c6290c622d22205cf1d12121f0c205853f0bc2166c34381cd09d92ee66dc85e51ad52ede2bd86691e061f6c91c85c4974f32fc3aa8cc695932b24565875515a52e86334955f0fb62ce610691d095931d6c3a98ac8961b36e49ab8b5a95e71ed43dd964486db19c41b641018202424a423c7b90f6a1eec133935f2b321bea1bcc7b90f6a0de437d420f8efa211a100c20f0c3104a632585430401046e08d8129005120fe35b883e90e703a44394adb8c4257f2356d20b0d591cf6310873c95b312f49224ab18eb251ba552c62326492a4e10492108cb318cc32c48cf8046233a0d3c6c3034d097e361825e90eb20c443a42b38ab60aca547c77122192a361749122950f19045d04a6d82f255ea515c7df290113ce29484f28337)))) (q (q (ReplayFast.packedGroup 6 0x4fa44c643e9843a2754355805d00b60fa431785f5146a278c10b818d021627942e893052c01278e4ea821d0d560fa42fa8a3513c617444f2c06100ba176c9cd49e38d560ec49cb45f58d560ec42f1939887d30ca44c8421d93aa003c1f4838f043916b6030805d1e5a3c3c2d68f2a843b02e405889e3043a09343ea8a25017602c4030805f00ba0cdc1418f571fb216b47ee421d93c61aac4c9800f005a02ec058806100be017402d833705063e947ab8fd91cda087c10e818d02b60d547ee8fbb0b5a17d4ac849e394b216ae19486aa87d31aac4bb8a590652003c05d80b100be016c19b83e906aa39821f4c0bb01620cdc1f489770172017c02e805b031a09343ea8a250b5638fc1508f568b5702ec058833700c2016c2d584458d1e129a1f4c00f07d20e3c52643e98b0e018402d84a7094a14f420484450aaa0fa45404445801e017402d8a3504a2189c0c6810b0b2a0e3c47193bf0889277638c89b6932f1744aad899693ab25dc4d5c9c10e4e26fa4cbc62f1e1125de1c7800e8d8f08dc89844e380b60174095818c881b1b1c97f41e380c20174a52400f881a018402d84a50fde078c271897f081a003c4b7842912ee1c644be496b875255fa271c4e3017202c4501843c89c7016c02e819318f604ac4ee84e291bf018402e8f6b1ede16a47b8400f83c610343f786ab00c2017402d800f12fe237c63d81930216048c10b8993076218bc4b5856d0ad628cc51286570b9125ae1ea806100b622c44718b9f0b25237e3f7800f03c625fc02e805b11be048c0c848df8fde003c0f1897f04a210f2007c1e3001e1a4e393897c801f003c51a858713ba016c02e84e30325176e32f85c889c7103405d80b9079e43041ecc06100b6008400a84a7094a155434986d5087d003e4ee85e30cee1aac2ed800f07b2138c63e910f129a22dc46f81232802271c1d483d491bf1aac02f805b04a226247d38e5b07620a748c044e38bc6189c030805d0b9231ec324810b265d0f6600785e30cee1aac0f180b90162017c02d824f12ce3e9c72d9057129a22dc14e83d8801f176c2f186ab03c6085c10f88df087a25944b387cb20ae2514471896b021650044b483a9001e138a4b5c1e326423d344b948df80ba016c4b889890246062a2edc5e30c4e02ec05c8a150ad62514471858f021650041e744e38c4e438c88789451296238c47c890f1e9a25cc3fa856d088e4ca420484e30ea2237c4b641e383c61b0a12bcf4d1465078e0ad840d0fde02c4030805b03c6095c51292cb1526129a12bc7ef0bb6078c50d8257027227744e042578ba601747b741e3817202c40ad824712d60764085824f0c7e085c2ed86ab03c61f2c12b91c1130a443c4cb894b129a0d0486083a710de22dc175816f07b204e44ea49978f96443c4a5886f02de04e487589c684af02e4058815b0faa093a0f1c0b90162056c12787d5017202c40ad824712d6078c085824f042e176c20687ef0d56277412b49858bd6177c507425798fa26c44d78a71221e15ac4a2894d11c622dcb0085910c5a10244d68257132a07844df496b80ba016c0b045db82b602e4058805d00b61b0c123813102c1103620685da8d87017402d81f68bb7017402d89e4887b017402d8192881b10f420487ef280e1aac05c80b10bb625ac1278247081a179e09893432b45103610b802d26c617ac2f389ab081a363c1d79396881b102499f840d0ee21a4c91145e7805a3d142f383af132e28dc90a827913e61c1c4f845e7805a018402f83d51166251c7d6910f0f8e27ca2edc0b90162179c36185e713d2085c35587ef280e00b411b89e3130a27ac2ed83b124dd179e4f482170fde501c01686ab13562f8c11b89850762179c9cb4be3817202c4501c24d13df048c63d49e9825631ea21ec9dd08791b0e899824c887b00b402e805b087a27c436189e5832607dc4b546c38fde501c01689ab0d5602e4058805d00b6085c4f2896b048e0584098896b0f964d8c2f586c3221e2f8c4a649e580ba016c0c88123005a26ac10b805d00b6064409587ef280e1f2c355898504a20ec436185e723011b0e190802d13ca0c8c13c8996887b00b4361843d26c639244f589ab017602e41e789ef027227a24f7c0b901760f3c3f7940700ba3dbc2ef89e9a22625aa21ec7ef280e008400a8587087a407c4f785e78faa176e4f485e70bb6283a4f4c9eb0ba227a24f2c05f00b63a02206ca03081a27a24f1c05d00be11bc030865f21c927763ee928693b718ec34b46ab8d56278a3eac65f25951aae355871113b91aae35589e50faa1c744ed46ab8e1a27743ec86aa9e23018402f86b70efa4fa2355c06100be1c648c389da882b1aac20a4f098ba24e7a74dc2a31ce933e60959260997b08e465e4cf78096545a63ec7c90f9626c24ccc3ab075a2b9a48fc7b90f6a1eec37f8999123d2ebe095838b175e31ee02d8c7c975f04ac89f91110f761684026838b068a1ed49328baf18f600a421086ee996f01349174cb187560eb456e43198e8e1d3418c958a95e70c5c5794c81990230ec2a18c48990314fc2a28c4e98fb01740c84c7b9186556420c8f74975f0d0c8884b738eda10bc320900a960f041ca7947eb8c5e043cb00477b8d6a096436c47258f1a1e4c80c47238e5e3ffa38fc7bb06b91bbe377872119f21cac67b46ef8dde565468146ef8e3a) (q (ReplayFast.packedGroup 6 0x11be02f8fe087cf020c177843d095a018402e805b003a00541f38135275e25fc4b2896f12e22e7c4cb44318c9616b20e7c08305de10f4237808305de12b40e7843088df016c007838b1d1d10f651e95de886302e4058805b049211f472f41cf85de12b40418a35001e017402d801d002a085c4158431026a11f440793af1ba638e43a8897f12ca25bc4b8862b039e263a218c21707cf003c02e805b0716064a177c2ef25950e26030805d07cd0bbe256800f003a005421882ef03c7003c02f805d071211bc0f144318c9212b4041800f0b5210c41c5843c8b5b0eb4443443d80be016c21e85ad183910c67a6800f105628d4218896512de25a44b3868f12e510c640787510cfa10c44c98a1b139e28cc347c3ad0bf910c6a4b85f10f9642142188943288a226410d898313160cf43f3815d06d119f64c089a9135e27044d9810f03430eb40d045a98776003a256c00f095a0f7c2d485ad87c2003a256c00f095a0e2c4f744ad895a020c51a86c30b5a286c2f282968b5b020c3618a350be20a5a1f6c727145d0a5e0b5829682c7017c02d85ad02c60fb22d6c05f00ba3d8433e8f5c86d7017c02d87a90f56163c1b5815d02be395a222c76d105d10c64c3843113890bbe09a954a810716b4177800f077e1a3c2228083137e270413c89dc8d1f017c02d8e648d1b15b41434445810611122d6c0831355111605d80b1066611142d4c05f00b63072222c00f070626aa1b0c721136d0bbe1c1800e8107003c177838b0105021631d91c0810712b4041808506c21f544c28a2486c3020c31d84452b420d82222c42906c24ef46de436192722892042c08505de018402d816b088a0a5e02f805d00b64ebc1aa844d1f6a0a5c71d416b87ba003a041c2ef001e017c02e805b02721a3c177800f106202ec05885df0ba6296450d863b101e020c199876f0e3a2912041c13900be01741b0816b06aa1a34041416b82d64e3414e85ac86c3017c02e805b1c7a0a7c71f408586c20bbc007883100c2017402d887525961fac51281390d8e18ec34d83e5065e021472385a91c85021602f805d02d6237c1aa8085010616a414e8f6091bf38b49c6432f80ba016c1978e448fd74b2c007805f00ba016c49c85df02721a3e7228f5f065e4e4c1f28355275d12b6349897e85df1a3c17787eb0d250bbe34787eb001e017402d801d002a05840fb82ef047a04d449c863b001e20c405d80b900c2016c22284ac8d1f1fac007805d00b6007400a897f02c207dc11e8135276a0bbe007801500ba016c0b0801d0fd607dc11e8831026a18ec407806100be007c09c88df1eb239043478299053a12847a98f1d08520bbc13f49138c9615bc04092ce8fd7003c02e805b0486064a374c3bf001d095e50d86e9088e095c512470b8c8e203a374ca3d273d1b1e4c989c10b4e286c363897f0ba61aaa363c00f0172016c121838b1e651aae02e801d002a056c09c810f026a3c522facd550b090f6631a925e85a7017402d82d302c63882197c05f00ba563c7b4408380be01747a882991ead003e007802d017602c402f805b002a007c041832f1cc21aac1aa827f270a17d41ec825113f90f669dc83d88beb016c05880bb01060cbc02f800f1cc20d5471785f500ba4dd40b4815d053e3c2a041c00f017602c402f805b066e398438586e90d8e0d545218e2f01061c8452c4083817602c419b86ab005a27e404180b900c2017c02d8f37048e490c4c887e9a6ea073471146ab8bea020c35580b90162017c02d8a35049e08849ba46c780be016c05d80b1066e1b1a374c70b00be016c05d80b1066e398413c86ab0652017c02d80bb01620cdc73085f50106003c05c805d06aa05a437493750e4e093c1238f3714891c2e02f805b017602c419b8e61001e00b4404880d0ede1dc41aa870b13e2290c3f4872714891c2e007805f00b602ec05883371cc20d5435586e906521c2a3f4c7e90f66167c540470b8e161c8452491c514b11ba602d80bb01620cdc02f85f5010602e402e816926ea093c38e870b0e4229244f68a588d8f09e473045f5810625f49c2872712fd16be3dd85a289c702640f543e98fd6260214bc05f00b60a8c14b8e748107003c1c2800f005a020c1f4838f13f90fa6041802d04a31c9c4fc4083801e020c1f485af0bea0d5410e842904a2138a2fac083001e17d436385af801e0e3c2d78a450e3a29622d7c7270b5d0946a458fc504a11b1e030805b269d0fa605d80b100be016c1f445f5871e286a2d5c71f1d3d08763938a188107020c10e832100be016c730421d843a1aac04185ab0646269413c85af8e42290a10ec21d01050d8e049877105f9087600786ab071e0ca452c40838106087405d80b1066e048c007838f0b0e1aac030805d00b6063410b8237146a28f48068f690b5e244c9d2408380c201741b18083278225dc2fa8e37149917d61b189770e222962041c083001d0d8e4ea821d12721f2c030805d00b61724363864900ba016c51a944502464eea10ec21d06c602ec058833700b6018400785f5094e0174374818d22c2172449cc72714451ba602f805b030a4dd22fac00f017602c402f805d00b6085c0c6835507d30cdc7304363843a27542e89057129a22dc4a2856b07d21f2c3e189ff0d56018402f805d201a3f747018f6906c616bc1e98939202e0ec435186e91046) (ReplayFast.packedGroup 6 0x196c7638248817b02f41e483c503d2078c1a0825101ae0c1464388270fa60cbc1c783612316450c224836b0af60a5caf393fb1e320e9a1b5ca7f02ae37341508ddc86c3078c06b8305190e0cbc1c781e9017a1f4c1e2918306aa4dac14b8a7f1b9a0a9c6ed432f81ae078c18287ef190d0c160f180d705a71c9c64240d784a202f41a083c9078a07a40f187fb0ff21ff416987e5065e0d84370877d0d6e54e412484730f7a0cc42ae857b0aea56044fb89051bca380c70b8e15116e01543bc851b060a035c3c883d5115a27ec0fc885886c3003c19782d304a202f41a081e92b2e1ac47c5827504fa3d8a197c2d304a202f41e481e90f661ec440a87d925e2207c41089df108a565c3b38e1f24ed0b4e12880bd078a1e9c3ce87fd270a2fd4681832907a622cc44e836705020a0c0b68cfc852f19a475a42578efa54e2128c7f319fe1c9c9c28d008493196c958421d8e4e3402058c2b5016107a63fa8ceb0fea4e143938cec83c70eec05e416b9d1239da05ec7f7017a30bc0b5939d1895073e3be937083431da4886416b8fee31240b587f70fea310431986370c6a310c2ae8c8118a638520b5c0bd185e20ac3f98c47101e1d9c38c8c4482c7196c414869a817b1fdc05e8c4b01eb1c9c62440d5a09e241205ed0df104e1fdc1e887f5188229e406a8c430a4202f461e80f5049637bc1c38ba1187e17646f940f58fea1fdc62080bd14d230f205ec7f701aa310c41387f3188e1fd462080f50c724a3c05e40f58fee29e406a83d10a422bd4125810f1bde37641aa8deb26d60a9c6e740d5801e1fdc3fa8c410c66196c7638856817b1fdc62286770b0e1fcc623880f0ed230ec640855d086e104470640bb8cd2171205cd12b0d0d02c6007906513960aec7a740978d6e1df43a4880926e1020ea4a81f280c3107444f405f801e04b48da405d81ce4dca02dc0f702a50056b158152801f003c00a838d0fde0052028c7a51dfd00b62b588a6804309e43b79348803f1db4835401d9062456200ac015280e00b41288015810628d40e7861d03c6005400e85d70f9219e44a2894b11f2243c00f80210c82190c31a896d12ca25cc3fa864b1576412493190e3038e1364a4e402183c6007c00e8015010628d433c894511c6175c0e7861d00c2016c4b78b9f273d007e00e8015010628d437481e30cf2252c487894511c6175c0e7801f004201444d989af0c720fa2028c05d02723dbc0b5832e804328d405c80b10c8618d4124898b04363d2c89c401f8cf2252c487894311da175c00783d10c9615bc89c90ef01aa260432189ae803b00542d386e903c6073c0418a35017a02e402e897f1382176409c801d146619d498f401d946a25fc2ec86350c72286c3558992802b005451281e312fe020c51a8e491e9a286c519801d132616a444289ce803b00545128e491436078c4bf8083146a17940e78645003e239c47188d1107224240108a0d1e9a28cc3ed8a35001e02f405c80b100b600742b18a590a861d7480389350c9217e41dd93ef037e1dd472882a90f29008600f88e31212005450681e312fe020c51a8a251c92286c2f286e91382073c40680bd016210242088a4526c22934141856314b2401c46d864902c5007e00a8a0d03c625fc0418a35144a392450d85e51e9a28cc37489c1039e187440680bd0162017c02e805b04ae4c842048411148a4d8452682830ac629642a18e7302be3d7200ac1e30d26078c0e78083146a003c05c80b100ba016c00e80150be20a5c00f86410c86392404b8249037228744c483bb0436271c0d0819d1c3a057c79e401f810628d42f882970dd2073c30e800f017a017c02e805b004210f432284cb003e26c463e8a1d1402283c84287e7128a252c08593eb11c6243c0b08217088e0f9434384d71fd1007e05e8021039e10f432284cb010628d42f886e90c3a203407a89af136626b405d836b0c9208743ed800f27de1dd440583890e020eec2b68645135a1874406801f00a20fac1ab810b25ba163c3f3874d11ce1e7c4de89250eae4c9a05dc9091216238c4a38525081210444dc9361136d007e406800f0176017c02d801f07760e241ee805106aa07a417e844d132a0b1c1694051803a3ab4028925906c10dae2f894630d0103d62f890851296243c07a821d8c3a003c10b81e50d0619241c483df06b103d610e83ed210a251447189430f9617c43df800f0fea03d42b6844702160eec44c88e30c8a187440680b9003a06fc0f5805106d620d4365833b1386496420889c886d71024351836b050612b42088e37173228fa256ca051e224d849598a08887b020c51a85f103c602e4058805d00b6007400a8249026a4eba14bc1e3039e020c05c80b10c7210f41248296887b02e4058805d00b618e412481f683c7003c1c589e913de020c030805d00b6064c63d8217021616b421e85c90c92078c50d8993146a3d342d48a33139e06744da88f729e9078e041800f071627a42d6843d03c6017463d810b00b6064c10b89ef146a178c4d789871e9a16a450889c5136a4b9c25645ad801e0e2c02f805b1fc20a8474744ada0ae1c9c2f18a1888fb16bc1ae446f826224a43dd95a287cf04c449487bb0b3d0bbe3b890cc839f073c04180bd0162018402d84a5094e108c2b141cf810602e402f84ad05de10f40e783e705520a842378f9b1fb9))) (q (q (ReplayFast.packedGroup 6 0x32ec5a68677177d26ee3df8c6d20aa32fc5a78bc30fee087c3b290508cab27e41bc460b8c3a516c315861f0846195459f4379877e2ea43ee80d3137605b4ade877d0d6e20fc83b92bf012e182c1bc87bc937727fc3f2870d18d632ec5a68da9177e1fdc3af89ba93ff415465f8b4f1abe36ec10f85e30f8e46f2298c16d2b7a1df435b883f20ee115429880a12c62025a4eec64123e6108c32a89ff0e1a32ec5a68d971afa087c4ee49ff969e27566368d8113aa366a4fcc33f015e565c0b695bd05121de405040d393f621a44fc876b01a527e64fc886901a61f9419f959713fa03c40b695bd0efa575476a845b014228146ba824b13fe13043938d2c93ff161485b810719ca0ba404f4869abd618bc5a240d3940227fc3f2959713fa1c9c6368f1b10d236b40698d9a90d318dc56c8a05159221a49d98d80940b0cfc9b3838514071f4c1ab40d3843e178c442819d0ace2b2c0698bb11b01280677089fe93f31efc26a945b13f23b844ff8d5f16622be464c8c551aa21c342a1821f0fee356c867911b293a3b2c3248d3f29fe2a9a4ffcba913fa1c9c63690550fee2354085810f26ce2b2a4fec727169d27ee3938d5e93f3135419f959701e20e3c0b695bd1daa0a24050884d0b060dc476e49f38a32517a4f8c57d12dd27be07c813480c31de403049c1897e02924dfc9c1137e2c5a362c341056a285c0d586c49397272c53c49ed8c7a1a824f5d2950af6170c88e49b389921d1a2e1d3fb0b92170c22f84409147228c04989b293d320243a4488d90624cf23c0c23d111a21d23bfc77f0f020312429c77f10a614c491f46838d0648fa4f1c2ad13c5279632590fa84cf099c16641d78102075a491c2ad1245278e258856f033a500c30049df809a1de2118c665046127762eb856693ab067455d498d826226342cf4261896209824e7c13917e9272e2ef8c3e939304c44c68e9e8f5b43bc3d6910a938f06745cd49c58c820bba4e1d5d7018925e64bc8824938318943188cce937f188c58949bd8fb225c43de49bb8c56087c3df83b1120a399c45b879307b526e64dc86310c5633424dccb190c522c4a2d1c5a308fa15e42bb89b784ee09c401449b5923e0d62430c20710c1091e05b80c1048d19c633880c49367190c930859f0af2020a26fcfb31f723eda26bcf811ef6135c7bf44db89be26cc26d84d71ded26ce80d84e51df1137e77d902509be4072328c7db0ce21942041c08303e1228e32192610b3e16942bc85770876228c023808293271e0c4c940ab8c86024c0f881ab056a462c13880aa936333b454885df19c526be1108a311179228e67b843a8643253445b89451146310c6788c8306422fba4d6c77d20f126ae049906693530ab48b449a5a33a47221b5c36b185e0ebc5b44997a7f655da4cac131285d2636098898c932725cc11680c501be48f24c8c20d299126363dd942e9317152c1ae4989837212d4225918a930f091406246938c7e1a4a04dc0dd0135261690f8f04801f003c7de4983801e4e2a4c0c00f1ec525fe0078f4e92fb003c6694979801e3b1a12ac00f04a925de0078f7692eb003c7ad4477801e11da08dc00f023500260078008825f003c0974873801e21ca426c00f10992236007888c89cf003c2734487801e121a200c00f08010e8600783a088f7003c23d4513801e144a28cc00f0a3125ce007938292e3003c4ba496f801e2eca29dc00f0a75183e007860e83eb003c0fa4515801e14524b6c00f256925a600793688083003c02040ab801e02aa4b3c00f24e925960078f0692c7003c9e5432b801e0caa4aac00f29c1254600794e49273003ca8f4935801e53a2493c00f2ab1242e007948e91ef003c78048e1801e46e246fc00f24b522b600789ba90bf003c93946eb801e1baa1dbc00f076d2166007908090af003c8bb4855801e44da2a8c00f0aa121160079120868f003c1a34839801e32922a7c00f0a9d20d60079478905f003c4b14827801e25e23fec00f26a51fe600788548fd7003c924422d801e08b23f3c00f248d1f5600791f68fa7003c4aa47ab801e421a3d4c00f2115031600780c48f4f003c8304029801e00a23bcc00f20991c06007905a8def0e940f546e98d7a5472363c6371e051b160f189268d87328c32f8829195e14bc42845678c96159a35fc7c90ba2495a355d61116060ecc5b84693801e20a468e41a7a14e482c0d346878cb655a4550861681af18cc06b4683a1761c0a340d40f1e0919f61d593288cef0c9c7714399867a1a9c15683988bf30dcca10440da376185a1e9c40d0d8a1b2449b4321a0960f4c1558321064e4d545c045af8c66196c06b88510f6619622d4c6330b5116b697f87a1265116a63ee80d68b4f003c32994e08b0f0cfc2a6457198a6312a292c7cb2651148635493368a3b188456d810f2521146e35b94ce89b31da4ae844ad811606fc07c94a28397067456d8a072afd071e32581cb2642449447081c716c1072e0e586f729e911368d48836887b067442f43f38ee2024c17d43ed801e0f0ca70832b0ae10fa69c286ee87cb008c5dd438fab7a05b434a883e87131ecc9e98eb724110e1e34a95ba86d70eac1d48b7086c34574731432f813a3f8c02286e2860b0d340a38ebe852f18cc3ed80d684a31fcc3fa83f32b0614744a841e9801e3d3caa7802883c7003c35f40d7801e) (ReplayFast.packedGroup 6 0x1efc6298a410aba2c6423d86d508a20f2c1e2926b17662f1c7fa8ff11ff224f4242879319ce1afc6234be381a656c4357829510961f749f095ef068e218c1e2837117c531ee38a8d6297c72ecc7f94aa196462a825cdc045009207ca590c8f703e52be638a85de95431c9c590439b964616b21a3c6af230e0fd4a42429581a60a541a38b4d08522e6c5cc43478ae61abc981429581a6320464183bf18fa0d1c19f8279152649fc3758be30afe2be40a68aa1052a0d545b48b9f0212065c1e28bc707362d9e38a8b66873731f406a890514be22ac4ee85f326521e8c3e3839b0e4e31c25e3c3af07521c9c5b64b67978e2d9a1a3cc811906034c7c58295077e0bfc5b48b9f18f610b420d83470c9e1d5c63e83c519321b3c4708ca594be0354393905494bf1c5452f4c999f1656bc12a9215229232161b8826a98f7034c36f88090c9e1b6c4068c7b0ede1ad43598f8b0eae0a543df83bf18fa0f142f982ff06fe017c2dd932920a21f1c52f4c8399021f7406986af08b6439c8c382890ffa1baca804c81969a034c3f286af21ce2a4c58cc2ff16310a5665183cd07961e9c14a878a98fb1c9c61dc71519851d5e38a8c3b1b8a1d5c6994c7b988a4904af344518aba1fd46a384511c2920be3b6882e98d710bcaf74c558cbe1a72629c72b05a5311e3958cde988b19a491d4c438d6615dc8704b918ebe1d745c84c41822e277261fcc8f0eca2dea61ec0b701292f1e3a9875f178d30ee3a9875d1a6130be6178d570c52342a617c6272a19304eaed8d570be22ab25f1c6d10dd52efe357950106160d748238981216d2eee223858d0c5a347a5d9c7270e5633fc62482ad17091f5634d87d50d412ec607c90da97531c545e44ba1885a3e2c3fe8965208609ac08a9148973f1c9c38a8db10bc6358a5cdcedf02422a4a5ccc6db06fe2a463598a90970305345494145828a1b5a5b8c28f061e0bda5b4c7270e2a358c3138db096cf37143ac8bc896c302d40618562969b1cac3f28e7d0e2a33ea598c727156d0d261c283490f55003600686da965b1de495647e18d5e1f84a8084350842521c4b34b198d5e1f8436c95012a8e1db47c28ce4962f1cac6664b13a5d2441c2b144e7925e139a581c7f3119a52bca494af98d62439a463c0b7118d2bd63fe89650dad2b6e214948a958b12a48b0818c95871c546a94abb8e2a35020a2caa1028a259255ac4990026461a52fca5f0432087c5614aa9a8520be2550c7b915412a9e21792852b592a863d88a7895271eac35986ea905f1b7c20f882e95231ad44974a81832201ec0c74a7994f20e0253fc6b31c3129e63bd934c849b02dc060824c94b343dc07d4a4d8c5a4ca22efca4d1a82177c5544a4d8bd6174455a4a498ad65132522c0130949290e04e80ec947f17c4887894d116e08841d883d4947b1d5c258819d182516ee2dd89fd075a0ecc5b34a37804e006c13f4a35a6421afc6b74a338ae6172a518ce290a6628a2517c22b0c7206a49b2466b8af619aa514c5750c6a289610080f90c31288e3bc87bc943b188c5964a1b8d760a24513907904d5286611c81ec94270dc41ac4a118aea1ef24b3c77912cd283e21584a9007a1692506c385141a28a2006c00d09452836006818a9413061c9214a0788aa161405042b18562128a500c44b0b0927fe02f94648ff3006c3fc4153867e0dcc8c28152925f04cc497412f8c861edc097859e93fb0ec42dd49f98f6e1bc42e549c388b21bf24ddc7f32651034e39080d2936f46a4298497981f206f21bec62f06f90f4eab984a286fb15ac1e9417382e635e42ef8ac482e717c42eb8ab68083090402040d38fca36f43f286ef01a60df40b948c18cbe19e21bec45b0cbe4f8c2e4837d1f5905ce3f281731b79210e3b2884282e70efc3938d8111822b2c0b98b4f197e0ec482f821922e924be090802891830efc3f286ef01a60f2c32981730e4e2d3c65f83b10fc236043d080d70c3a18ec31e8d9b1abe34b43fa898f0eca3b845e18257071d0a1e2b582868f4320a411887a713850d261a494bc82e71f940b98dbc8cf320a44bc417381a61f943778653079608b4414863f0d26047e34d86650f4d034e5d487e51b7a1c9c06987e50dde05cc08f8d5f1376189c3f286ef08b644cc565833f0f7e56f450989b70f420d7433c827104ee0ea412a802918da06ac71947a1867e04b429d89f305123eb233ccdbf0fe644cc565833f06ba19e43d0827104ee09540148e331f26065c0d686491b3624bc46049b79b7e1fcc5e18bc12a5119e611086270be25114994864917823e4c4db41738e4e034c8998acb0be236041e2867918da252c4a6886f121e22dc0b989bb877e32fa0b9d13315960cfc1d4822124c60f6c8bc8d9b05522f0c0ba8173021604dc1ae89bb13bb06b475e411f8c8615ccad08a390856106408f8347106927560cb81af1576366a4ddc27704e219da069c3c501a524768868d9a8cef25fc28a4379a43e3eb2069cba913fa1f9437783790e4e19dc77080d323e64a0c4ea40d386f21f94377867717820efc06946778fca1bbcacb89fd0e4e0cfc63683ad0fee18ac3df852714d622c46c0845b077e32fc10f91791786034c0579609299625c232ac7f319b1182e7c989708a6324749e443798fca1bbc1df8ba906f2182c32a87e50f7e0cfc29889dd1a5226ec3868c6b0eba)) (q (ReplayFast.packedGroup 6 0x435a2c6c92d10a216b43ce858c907720ec1d483af16d920ee5bd83ab186d1636887883b0b1928ae3b6910c88f311e400d83f907ea247c41a4a1b96c60eac5ea4a158afe1eaa506c62f0c4e214400f8b488ae31f945f58cdd192e2dfc08a8327135215c24ffc2371a56428c91e4321822a2fbc668832120ad251e3fb87f318e911e623c9519008e528a2c6c58d0b59066e32f819b12a91d664a38cff0eb22e12429c06d10a527f65c590a32945251e3a9875f1705214e3938bf290a318bc3168b288b1b1e942c6481d867a278a3c9d14314551b3e3f286ee8b070ab40e244e192e21bea26fd13f0a46049c14ac91f01a7117c42b406d81a601b414a84290fba135c19f827504fa1de43de86b3125e168226bc42917310a5614a806d01a62d3419f827504fa2cb214ac0d300da0a543f08b4c8937196c124863312fe493430943f1aaea0a6e01d81f282a749f498b40d5883e57ba036c7dd01a60cfc0a9882901aa2d3403686b11f1627643de827904ea09f4212897f078a0e2487691ec80db126c06a83bf18fa034c0a98b4d053601b414a8af907e2443c4a688b704f20f145e38b6704fa09d441483cd067e1f74406876d0da21ef400a898107964d341c085f307aa1e9c1aa9329042e2a8434e84e129e5126e06a83bf18fa034c0a98b4d053601b413c8295078a2f1c57c8b6707e205142f993290c3a47021f8c7270331051631991c080db09d419f87dd070a01b436a86d312da483c53c406d870a09f413a833f0fba051440686d10cf2213489687bd0cc60ffc3d0849f094a01b46ea429b81aa2d341df87dd01a61f9417f864f078a0a6c3b790432b5e20743db86b300be0f2cb22839b85f60bdc06e849a853703540698b4d0c9e1d5c14a82ff078a2be41df8c7d02a60cfc3ee87e50f7e2f1c14d8409085a16a41f885f30f7a1b3c4708aa1127a251c1cd8a1515750a6e06a80d3169a193c3ab829505fe0f1457c8153079a1efc36d837f0f6e1acc35a810b00be4a4cab485f3154224f499488e50f921f1c51a8aba81ab054c14a87dd01a6194c06a876701e256f43be89d921760924212860281ab0f14069829502a61f9414d84d7079a0f2c3d387dd2b62194c06283bf066209f49f084df0b061b5455a9477067e4ab423d87bf0be6470430e863f013a16ec076821701aa41442f4458381a61abc3ee8153079a0a541e587e50536135c3d3833f255a11ec36b880d0b061bec2c3c8230cf103562dd80d50b7617cc3df893d128e286a2c1c6af067e00341b8845526f9137e899806b0482290a26bc0d302a60a543ee86530b0e3a0c26b876d101a20a4411885089af0cfc956904514810a6e3c98b1882a70cfc3ee80d302a62d3414d86b11f1627643de827904ea106c212847b078a11468768349aa7a47b43c184ca8537054c5b483bf18fa2d3414a884b067e1f7406987bf053609e413a827d16ce0d244c08451078a17cc5e3893d100e283445b86bf24ae0f5459887c7044235da228c0d305361f7419f829502a62d341a487bd0ad209f413a898104f22d9c5b483bf18fa212c8999367078a27f408585f3114e2aec5358ac2869309f435986d10da605148e7914d01ca02dcafd4145870a051214dc153077e31f45a687e5052a212c19f87dd01a60bfc22883f10f7a0d2435986b50ede207402f8a5f04963e8c26b829b1f51135e97c8b7087e31edc36d841b1d9a33921a4c451052a054c06982ff078a17cc3df8b69169a193c3ab87e5077e31f45e3893d128e212c19f87dd0f7a1acc35a83f106921b3c67291cf00be00f48a680e501c2297c9948a1509be1f1c6894451852a054c06982ff078a2d34327875716d20efc63e87e510960cfc3ee84d70f7a114435986b5103a017c65244d785fe0cfc1df87b70b06485436d842d19ca3acc1b88ba088a3034c3ee833f0f7a1ad43598153169a193c14a87e505fe0efc1a4880d0d9e55b467291cf00be03e48aa81b686930efc198829501a6054c17f8b4d18fa212c36f842d11c2297c1258fa3054a3eba0a9c33f052a1f7406992ad02a61d9c07895bd1f1627644298ed5217611ec21284ca82a7034c19f92ad052a2f8c0a98b171a0e11ec3c9415381a656c45f19477067e4ab42b4829510961f743df84510f2611ec1e683c50be60d2436a89ff178e24f450688a70d7e042c9b380d502a62cc410b8aab275e08840ae90d3211a135c6884a0d8f7e24f44a39089142a52e41928d4293ff034c14a84510f260d2436a880d078a0f3419f92ad08f609f413a95b117c651dc2b483bf10961f743df8a0d15462aac22a87ab020e27fa555ca45230d2a8e14a80d3067e4ab4ad886af10960efc3ee809d20ba375c125809f153303ec09a4a0d8be609d4ad89133109a4d9c2dd8455021624fc74188a7124a1dd45ba8c95191230c4a3f8c9a8693034c19f92ad052a11443c9847b078a17cc13e82752b622f8ca3b856910961f743df936115ea102420d8ab51d9a040c5bb8bc712b24bfc47f80d5042e0d249d78b312b6a2aac54c933515450d26506834896ef0efc14a884b01a656c419f92ad0ad22f8ca3b8451078a1e4c23d85f326c210245bb894514352dde3df88e3119a1634393905294371efc8878a150f46329c619931316ed1e4e19f92ad2b621f745df83c51435114606995b117c651dc1df8331067e4ab43f282951096) (ReplayFast.packedGroup 6 0x302e3908d5e97ef1c846d649fb8e4236fa487cba10f961c3405e806d0ea22f0439089fb1b5a2fdc2f190570fbe116c4a58a09123e243c9f691a50c92438c677853d174e20cc1c58a6d06b12fde5d087211b5a27ec5e080bd00da41646c09057128a253447188b72386042c5fb8ba7071644fc1ac82771807247c22a885697ef44646d64bf18776251a5f7c52d0a5e4dc25d9c65f07be1a62238c72717650dae211813d250612a424f90d3030611c2190c36b0c620c825f6d0d30a0d2b3e38a8ace97d31c546c24be3968e368a5cac7890df526764ce8d430bd62ada5a3c7d901ad2cfe60c85e318092cce3f9802c96471c845a74aa78cd2555494a48538eda2a9a3fdcb230ff618c43128d048e1b02f4592870d172a4f8438c8852943b154c5bb8b7a8e0f01b460f870718491c365ca870d143a189c3178b46943b354c3158b328ff71fec4028b23143a2c7a428c851167d2f1e1218194977f34b45a792c717852ece38a8b5296e301b45b84ba180da1c8460f4b758aa6156c4aa48b58e422dd22ebc7210bad0506296852f0281222e31d8a9d0fb219e433287a70f120c6c44586fd0f6e22d494b45d79b5a175c6c04b95972a2cd43158d56972b189c3178b4897071c547d08d6296ff300c5dd4b7ba51a328a5bbc55b08b6197c65191ef0b912dd66af85d11b011f263e487cb18192dc638a8c2496bb116c82186af28220b2a07bc19501ee064a59fcd0b0c622cd242cc27110b12cc63dd87b509ba39ba445c6fd0df622d46b8411b8b3e222c08d4b2da1824f5c8c54b298ce64732593c4a70952115421f4b198726008258bc277024e462a501c34114065002504c91f0f6e1c0437f8271062a0d741ab8a0905f52c5635492c496073b9476d8e251f0d2be635484b10e552ba6335866923a12b0e12d88c28c331f1c30c4abb8726217a08bc11722d612a424f818113ba434a555cebb041a2aa694983589547190c88b8a94954310ac20c8856952b1f7c22d85730fda28e253cc66b0af631fca394a35804a15f45ec4a0d8f76348a4dcc35706be04b442b498b80be215c1ac493b8fbe116c8d3492386ae0d642258ece91870d0c4c54881aa161c02117c22f032521a622c867485971f7c1654853abd621a46a847598ae6116c46191a5123e051c4b740bd817a2d32395c33d12451aae10f91788c331f243e58c0a88f3020423c44838eea3bba231c7cb13750b4e3df910f160625120eacaa905ed05963139328817b02f4ad883e881eb118c061828c817b05941f48a4302ca1cac1f48793141a05941f481d50c761e4c35787d9105216bc33c8665017a0d0430c87bd096a166486d9500817b120c39586ab0eb202f43df885312a6457407a82d28c3318ec74f9453146a462a0eac4830e561aac3f2816500da0fa43c986af0eb202f43df89b912a625648ae888111a607543e593290c3205ac09587d912760d048c583ef0f7a29ae13a87789277120c3f2861912761cac07acbb3209603d230cc06d07d21abc30c816494bf10d4210802883ab26e45f88b5d17e62ba45f481d517dd120e241816507d2290e321813128a60f9c2cf8a358af21eaa241c1650e560fa43c98483141b1c9c66a86311635120e39581650fca0fa451a8baf09061f2c3c98759017a1efc9948953141a440431d88310fb22a742d78679136219243938cff19aa2a946734a358e4e2e141d98b1a941b01b43f283e90d5e05ac30cc57321c210d414a960889071cac42941d581020ecc05e854309064b1c25584b108122fb41ec85750c6a1864085819703a924ae514926090f71e74594862316811e7631886251a3d1e4e3578c6a8d9f10841a1892e8b5b462c860812b0725160e8ff8e9d1d1915c606f9428836318c43128bf6828706c40a1436b967e188c59343218c4a346a0b2c6cf2b6205943958b1482cb1b3c357806d0fca1cac0b2887b0b0609b4190863f06d617442b887270d5e03543618ce68ae318fc13a87ab00be217c1c9823703e607b40e980ff03190dae169875900da13fc39380bd17e62e1466a862d242d0c86169806d022a2ecc190857127c90c8608a836b0eb202f43df8321199a23344039329128a225c3e5879312562d72190c11506d61d6405e84d52bde0c8420486270b59160e43d872b02ca1b3c0369501278610243b68d910f3a1c9c2c149ff8fb248722c1c4090eb2160c2f58a95024627fa3cec759017a0454666836b0f3a15c42d6487b8e5605943ac86ab05a61c9c05e87bf170a2c6c31794568f272fcc9f290568cfb1f7c46041658e4e059223cc10f00010596036872b17e61b3c0b282750f962e143ac86af08f219f43c985eb0f020e2c54a47938cfa20c45c28cff0eb202f4887894511c623e43c98cd50c5a4ca41d58c490682435c0d7819729e233aa3c9c76d2bde4434204844719d519f65c28759017a4f9467881150c4e19f4624447980da2fcc13e82750f9602f458d8a0d076655844c78a9519ce0e2c3c9892682cb1cac36793c30eda3354316950121ba10245c2875900da059458d84790f3b2e143ac80bd27ca04542d683ab189105963168cff017a1efc1d981650b5a12ac25885d127ca33ac9198ce68b1b4fdc0d4865b23a1160e2c6887b0c5a188469b8b9517f2323c68f85830f3a313a43dca350b5a20ec8c5810b0b2a066443d4a359b46251c3cec1af0682)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36f40348c031222187ca458d4b222a1de413892f48c3f05cc05e8051046e045c48e8c0b10a220a4245417380a2045c05e87e50f7e27ec5918dbd0fe6176c0958cf90c7622d409e8e9f0f3a1ecc4a9910102e6192433c41738e42408a031cbaf00c5045e0368199017a01443648173024608dc31f8a4303da48f438692a92956045c9f095b10131045e02880bd17d231ec14687f3182e118c2aa84252bde240c3dc811712c905ce02887bf0d920b4c2ed8b8308e231ec146910f0c5e1fcc8b740638fca0e2c3c085db1b79014605e806d00a2018c33e861f0e0e2a8c3e481728c3f1f2c0b9c67d00a2018c32180bd026205cc7708bc10846168a0b9c0bd00a2018c313867d0c8604c451c8173123a27ec5fb87f32652527430f8ed108460f643d2467d80a2018c05e84290caf04c423795a304fa29aa313c06300a201b43f285058c8604c44e483e71f8a20c411e94a313fa203c23a85048b67195c53c45918cb6194c41493f10f1225ca241ca1d195d018e02880bd00da1f942418c0b1b7a2e844fd82a90f961fcc2f5806317ee189c842859126521d445e08721012622e42b4856b0ada24746cd87df08b6404448f87bd12de14ec13b835c80c7014431f87e51b7a018c33e891c8b2327ec3f98ba10f963b845268ed080c70aa42f58ba1017a014482b894b10de250c476894511c61f2c3f28dbd00da15ac09c85b10b661924221891f10a2155459e839306b2042c2c8806302e121464fd87f31dc2305c76847a58e42366a241c051017a1e949f08851182630bc19cc6c92b6204544a39329128e02f403687bf0f3e1f2c3e48c2916c62f54241950685db0bb419c485180da02f43d280510fca0c2c60185f48f4b31ec5b88acf051a17ac3e587f30d921e945b493288f4b0a343f98b71159e1f2c2f58051017a01b43f286c9265218b423184252bde193c3b686b320d62aea3abc10707fe1eaa2fac6af0fb21ef41ff85f50726217c48845f58c7e1f64460823d16ea418c2fa43ff804e0ffc380470d885a2e6c096837e863b02f418e870d06fe0474200470d96e2102420d885706ba042c43a86490cbe47f45f4431d8c7e08f45b880bd00da09d418e8be916ea2cf46aa8649134e1c546cf44638e2a34ca18ecca316f6197c46493cd1a1105d638a8db080a305d402882d3817a10a45cc827504fa1de421485a112f61acc497428d8e2a3712028c1750d9202f4169819900a2298459a8b5708e217ac3f993e110a24ca2028c2d3033205d4364831d051a31ec31785eb021e5584028910e851b0b4c0ba86c9017a01b49f08463051a2672231c85103322f8c994431d82ea1b2405e806d15a62ab456787f30c5e263c55b828d8596541c18e828d04b2230a169c1750d9201b43868c1305a62bbc2318b5685a705d4364806d05a630646028c2914ea1fcc08788d48d9302f4364875716ce09e432746c9a7c256c4a3b42d38f96304c38682d318f62b3c82b810f26520146028894485a71f2c609870d02ea02f49f095b10d92415c1699329128a359c3d288e321fd1b263e582d315a505d65d082a90f962c8c0ba89bb17ee24342f886c893770aa44fd87e51b7a02f403687bf0c762a5448e905f128a52bc768836b8aaa0daa48ec7211b0124365d089fb0fe61f2c5fb862b0be24ca477089c5178122d631d87511dc21554211928317da127a441c1552aca15e474f46c98c5628fc5d389bb198d196662d92830aea19644958419099916563ec845b0af6194478186690c6e172cafa81510b1f0094266417582ea220c5918c0b055217ac5d087cb0e42043c3f28dbd017a165482b890d106225144a58bf711c621bc10d91c32272163c0b78d810c9215a409b87df22d916560879057276e2514471858f0b2a1e9499487511dc21b2448e4175916a06643f28f1b1646302c0ba85eb05531c8456541758c5e27ec3f99329221e2b244a5810f043221bc0ba82a9230122d603687e51826092c1c98bf71e362c8c10f8fb08bb71c9c03680bd09be176c48281492b624f840cc8be310a251dc3df8807265222dc45a49058fbe541c165831d051a1dec40688c0916b22d42e88c9d27622e8a45acca927622eaa2edc72700da02f426f81490bb6220e591862f181505261c58243111a0c44441819310c605243d3883291070e2c446831100d2300c1ac85230232004c4b893a300d611543e9833290c7064c07b90928bb7137c05e8be300da1f943df8f1b10c6220c40388b70bb622d439093b1178522d603680bd08b6247c45a835706b201a41388a6d12e9176e05e845b17c6241450481810bb5282605e87bf094e129429e855508121c845df490580da02f422d891f116a01a40c0818712ea09c41ae48b5817a116c5bb84a69107116c48f87df0ea23b845e08555106628248d28a6d03020d62431c19910c622d499448638ea2411477044df8e4e02f460693e12b620c2ca3b870d00da1efc48287df08b6541c165829510c60c74146802304ea137ca808409104e0d741ab85690af6042c0bd8da30b92201c49e869f110623941d3859318ae355c59a8c9d2c163532185c27d0615241603687c920b202f460693e12b6251dc386890517e24ca2482d477265224143f98b56920b51dc48288b705a636d466386ab17993036393890f8e1a2e843e589fb0fe6178c99489fb121e4c522f1cbf70bc6) (q (ReplayFast.packedGroup 6 0x2a844228599106917ae22d85e38ae62f622edc78712a9174605892968b63154434e449992e2288a221c355001d0ee62bd896e876f022c34843778f762a1c154431d905215d432d8b392ad10aa61a1892f06ee215a12fc6a102cd05d64148e54824b0f241e380c481a31f6422d857b154d02f67be8c92816310ac20c892f00c71de474f4051817a01440588063024a05d43b7802104f20e2c36c86df0f721024214925902161c9c5b88c7b159e1f2c2f580d082eb02c4ad8812482930d543fe9500824b018c0588051017a01b43f281250ace0ecc1d5847102ea1c9c56790d106820454a8d850518f617ac18e412580c602c402880bd00da1abc9f0830b18061c9c092814902ea0e2c29183b70c4d049603680bd01620c2c60187e50772110c1dc806d0e4e02f4058830b1806018c0288115024a304c50d87cb04be09d4a80835d0812042c0688ba30756315a12fc0b10d5e0ce403680bd016205f46098051022a286c3e5910f128623b44a288e327c21abc12f8b7f08120aa212fc25f1a990ee6393806300a20eec31343b786b209d486d83b902322bd43fe80290eae12d44048455080e130c58983b7090701ac25144438a0a17d2154d361055200a43ec812e85534f8435783ff0905049618593e10d5e10a496c8b991012203413a8779001e24bc1aa8455080e176c2618b1309464754af240638162014405e80630ede56c413c8c7d0dbe0ec4216812508e1018e24c80b100a202f403682a90886018c63e83af0acf1c9c5d44499816201b43f2839300420144154806d0fca0e4c05880bd0e4e20ec1a08b2d2802436ca8d885f023a06bc4b2849918fa0ebc5d4449981aa106c3ab848388aa176c203444380a20aa4393867c85531c9c496425f955a355ca8a8d4284471c943c74199847a18fca5180f903dd04be40687bd01f62c1a006c7a70019034640293aa81631c9c3f28dbd174202c4068883100da06640288805017a0524154812f0c7e141460585eb221e25144a188e311da088c48e81390ad6580475385b10216110c32494a3123e2cf41ae855505e6567a111c06d01621c9c0cc80bd01a21f946de814900a20aa40978505181617ac8878945174220c43658875171619742ad83b6825f2c8c1d683bb0931034603680b10e4e066402880bd0fca36f478d83af07620ea4591863f0446048c11b81ed032e120c48e92a9031a01a46018911002604bc60585d10d7e443c47d894511c612649bc856704be03449508ed08acf2f0c950902089331c84636412fa22a522c09787b309321bfa241c72700a21f9478d83b1164602c431f84830179088e3f280510e4e3c6c1d88b2300da36f45d080b10332201428283930552302c2f5910f128a250c47188ed0446247409c96011d4e042c22189b4844701b40588727033201443f280bd1e360ec4591850518160aa42f5910f128a0ebc6de8ba10d96088c12f8bc284472cb413882b50682187c31440b181621c9c5d040b18fca36f439087271b5a02c40288805017a01b41118c6d06821c1c5a78123022a0ad48c582710e02187c2f1891d13aa0e9c54681f103d618e410b85671b351c1e1a0880500da0ecc1d88bc3197e2c5c5d7838b0bc6302ca008a0320ae042c08c83ff128a25bc47196011239088e1d483ad197e088c5a747018ef2445230fc45b0fbe242c38095ce8be3187c57e83b1186902c63f28dbd0e4e0aa42f8872117ee42144a188ed123a545444c80510fca366c45e8c6d0e0e02c459145f1817a014439382a917ee17c484289450d9601b422d891f0fca1d643868b228eb31f94383c3b107763c6a365c7210fbe116c03687cb0f7e31b41d583ad17862c8c5518d5f0d961c1c6cd46cb923e1f7c47193210ada042c365835d0d4609c4a8240b1822a02c432487ac8e1b045415a83bb0c530e4c488835904e218a2383c66914f11b26a1687bc8cfb045441d46298a7627ca313c62715fe0eac5724627875a0ecc5b6461f87520eb458540518e4e01422edc6af2a46133c00685350df9175e325896089bf1ae422a84170b02566a19cc7d913010b4e13a88c2851b02cc517417d859622eca8341738fb22e520b2c5770f55049682181e70ffa144a031c63f046e048c0f6923d0e1a4f8448295b101324aa4aa84051824a2e840368063024a02f40288b7102ca2b6c59f8c1927c22fe4314833882cb018c02882d309bd04960be817300c6014405e87e517ee36f44fd87f3024a1d444008ee117821c846a580931abe178c82b88b90ad615b448e93b31b3504965fb87cb02ca049488b813d123a5274768416597ee178c0b28c0a8447048c1c5952d046a44fc48f8c0308b600fc02294a682fb05cc3e5806300a202f403687e50d9205d4521817d27c20c2c6178c030672244482c82cb0446541a0bec063051a1fcc5b48b9f265105d6091838b2a5a08d489f802106860d1413e8af5101220341f58eab03e505ce3e5806300a202f43df817302ea243c0958cf9027a368c43d8ee1119a2514036910f0eb2175a0bad59702e7018c02882d309be1efc364828d0fe611c403181750c5623344a287cb022f2e7c887406380c6014408b812b2655045e0288117046e018c31f894e822f018c05e80510bb62dec50e84571a12129c0be865f0d31018e05e805100da1f9408b806302e6048c11b863f247a07b49549551031a) (ReplayFast.packedGroup 6 0x23ac324887102de085c10d8db716ea1a6220acad51b160efc615813910561b2c7b785d30bb235a46db83bb16b231dc32c8da5033a2aac7a0437d9056194c1b4cb7512a21a820e5cb5915aa20ac1dd8c7707822aac1d681cb1b4a19a4af3924d2be90cee6158b5915aa20ac1dd8c7707862aac1d681cb0b2a3692183c3070502372a183c10d273a0e0c615830708520c2c96c9501101a0d542fd430795aa2d646db821b1b1604e46e58dc1060e05bc0858a3f15aa36dc3158d8b138e49846d243078c5621b443e8a3e85031c446e34137875a072a086c391060e372c1c58893179e0c9408687a9145e2d641df87db127230ac6db95c5026e0a047eb810b07c2289a183c10d07222d641c589391b82372c1c5830706b21eec3da87b90e0a371c22d9435104656ea183cdb725c2042c140cbaf1ad21f0c317882b077631dc2788da50af619a446495e6821b2ebc08683911ad20e2c6c585cd1b6e223418882811b82224c199806b077e28c2140cdcb0e0a371c088c38b111a0c441df865307865894518410d87160e446e5810d0222224c3d48bcf064a400c140912d06be30ac8a081371fc10a0608c812712ca4c0c61581371fc23efc8b8834312dd04de14082830596371a088c10d175e0e446b487c316b218bc6e5838b1b824b8409b8f2f28020d643dd811116b231dc1d68e0b0e0a371c49d9435088e19243848f96826f04341c88b59071624e408592e11b82372c6db8baf1ad21f0c31783bf077630ac63b83ad067a21f42788307113636941b48137017504361c8810d1b1504466db8243144e2232086cbaf072235a42b587c316b218bc6e58a5714a60e2c236837d112628bc5e783b3064a29340858111021a50041ac912d06be31dc19d8c2b04da1fdc3e8884325fe41f469c841527c2371a526cbaf149a35a21bec391175e35a43e18b59071637049708a59021650041ac912d18ee0cec61587f7075a1f441be4a5996b22ebc6b4856b149b28e451fc3bb18ed28e631787f7075a229a518c38b0486218a517d47b121e537a513d40106be2aac8ad82d8944727ec9ce8a1b9a021ca46e54a099d1a123480e4701a67e09e4380835e8f233dcc7b687911ecd27ee9c28cc893f33e641ab49dba20a110478242739a9a189459a400f9fa210bc320876d28a65024022800f04e6025405b80df09a643a24eac9d50c62188c57149d595be18945c649c9939218c43118afa939331343128af681e703cc6458625160927161e687dd0c660f1432d8249081a14d42668687004a06da4ddc7dd049126d61b183f3061a59124d7cc451e0612f40d6802883ff53ac0ff41b183622bac3118aec921f09ec13c933f06ae049c487498f896206741568948931b0a0c6fb497b82562dca2fdc275001d058e319816282f705ec05dc57b0fb602ea13dc2790ee20d7413d87b9231909ee13c835d07421ee413d4447a46a2aa20ffc7db15d1067e9e685c881e718c43118b08806f15b4990844729e212c42fd803701e607fc0cf49738f5625864b2951c92af1b4ca054905846e048c91e81ed25522414aec403b846e18fc091923d007607b2400c12b090d1fee40087fa929706744b549478f6a0d14414858c928b09e48c5892d82322432451c345069e056454043398d5e0ce2280c97d0fb211643c38702880b1e5c4bf8d7f25e226042028028807700ec2804845a8a611f421a8844815704ac09e80ab114524767458e910e5e39ea027c427009d224e13c933f06ae106c2168856817b224c05e491784e20e8236fc42f07b1121e24382790dbe4964a29843510ad0d2e1a582bb122b0e9c71384b4921f107c42b490d81aa1eac4174905846e048c31f890503e516ae7e280b104e216aa482c18d120613fc01d490384f2079c92c87b906861ff409d4209905218ec09e9283227a108c2aa857713b6082435089572172021a47dc27908521b7a476c643131923860248e2a91bf0ddc1ac48878bce221a46ac6af2c11233e37985ca8e0f086438348c1a67e1b3c1ab48bd88be2f6245dc275122101761b1805d07e522e60328e8e8bcf179c210870c916b108442b48ada446237c02c4887922a04c465b85e690df43dca05486594b204d242fc63f0fc921563da8a0d08a6215a338c6730ce1138e3b786d90f72546c470415782ae4aa4ab280b3040a138a383cb0f04422d2236fd35b0a2604ec3dc80ae89cf1dbca5990430dbe10d4273434d8e0e2b045428cb485531eec1544143869a050a428c6af14fd20d64148c54815704c40554231905208c2402c7b113f1200e1d489ae8fcb1f6c46047c9875221920d3c645034d195e42a86568f5b1aec51343e78c860f9a3d2c3f91d990db63ed836c8f3b18dc56c4797804a233a06ac6b301a90e8e3df8fc686f70e8c579410186f604023c7c577150d1d663fb88868153022c05443358c560cd23abc63710050c1e3cb8306805f08340174725867e3b72390c7b71159145e3b68516820b0d3408243d787520f5a2efc5df2b3918b6316891689d31d94274470d90be26e2383cb0b14ba08845a24701809647d2365d56529ee05522e1c45b0945034631b857b0cd2034462285c31e051afe20387b30dfd16ce919940f0b6519f651484cd01824a4c51846298f763aecab44627a08e10fe025843e89331f6424c461f815e2e222f5c7df0bd517d6215841926b6))) (q (ReplayFast.packedGroup 6 0x282627d838d02e20d54504827d0ddd002e1e8800b029d28263bc85a08bab15742ea49fba1764b7c4fa47f18fe21bba4e6c2790ddd232604388c88abf157c5958c51172e3484156819d1e7d1b3e26d8d388bbb01442ee459da2b6451227dc17109f60d5c1af859d0d9e0fa24c3d46914de2ed45b28b6f177a2eb44e38ae68b3b13ec0b883570f76167440687b90dba0fa2464c4db17f513ee0b8939d09f6232402689fb006123264648987026609d4621826889f705c44e6804d13f628220b5c4fb02d527360b888c90266282413a86af1399282697d86ee93f709d42108268939b1de4870437b87d612741bd82f4930f4e74018426990ae09a249dc12106a61262495c41d125d13ee93384fa91934d0c2d044078f66101a03dc38b00f5220e4418e2b03c62434a0d47419c56220a0b8c171119224ac464874092573e2c377491da9362a5a475c7c3108523261dd939d02e21bbc13a827921da27643b386b123da583427a90cc9173298452e871914c5220e0f1874891030a0c581487f8efa54f243ed03709263a5a438c871272a39ac14e8fc890e33f7474d8fc090db012c54c482f871613f230dc4c30c3501ee03d80708fdf012485e87bd08ee1acc13f47238e460a7448e47239fda1c8c802417182e24e740288a1a843b087467f471ba9f6064238bcb591ad231dc2fe8da48e1f0f440a74439887215741fa8e528e13009400d81348d93042c1a886c88de320ac03d417180a205c2347c90d0ab919e61a089808bdf1f0c86745dd9cfa340a038c35f007a431c03880e323ad14de90f90bf0a9901ee03d930689fb0d64080818a8887176c9b885372b750e4673f8ea90e5e3a82032c04b009a0d7a005c171273a0e4431d85dd08862ebc1c188830c7617bc00584fd0cf24d6c377882f00c9002e5258e530a6e002a2eec3910c7620c440785dd252e1eec2bb857906ae1eac37746858f6e1ecc440406589ce1ca403246798c761bbc36a92508bf71dcca35808688871bbc5cc827504fa110a2f7d36b0892535423e406595ae2d6c6c68bd1185a34ec03280810272386a2eec6ef0daa108421a885706ad17565048493090a3a1a1c8cbaf072213ee27d85ef0baa2ae227dcac70bba35ea223d36b08920d7a1c8cbaf10560e4431584fb0fb217ec3c3844729060fd42a6835112b919663b691568bf72ebc315882b26e20f0c1dd8447217614dc495867489f720ac1da84fb088e4b7c2fd462ba6d61124a6a835d0f7616822fdc3dd044513ee234844701ca01d2223d3a71ca6157427d9156876b1c5c6e44391975e1ca41c840c3818602dc865934485471ee435c86bb04d324bc1ac417184d205c49ce82da82e34e742238ce9163a340c6708a97021e4c743a988eb10e20ed41c1942117ea04e478a81710a960d547aa829905463d7c8b88f68876b338454b8b1d021e33a42b585fb14720ed462545fb952e33a43658b8f17e916566c18acd0a7f04e461045219a8a04e460344478e524e7456b8b5b1b1a35ac087931d11d621c42908383088d14866b58ad716b6043c797936b1171111e616813900ca05c2207cac70272306a1c8c7ef15ae36341df86cb171e30b2134c269071622341df8a312142038c1af812700e10cee1568ba4863718bc3108b42860f2d446378c210d1e3672134c391060e27dc1c5882b07760c6c814826919e62d2c6348db920821c6c5558daf1f2e28ac0ce8d9484d30efc1dd838b13ee382405682690a8a150c1f48c4b17ea335c19e890f26262e1a18dc82b17de072a134c3bf077620ac05689f70716340c5ad8c2d1b1a35ac63c856b0fa20cf45558f97033a369c18d8dc304d228ac814853f1a750c6e3f986a7081d0c1e1c589f7015a00c4517882b07760efc1349029060e33cc6d9870f1b710c1e70483070a8a312c6748b1d19c233f496a8bf484d30e2c2ae81cb0eda243c06185290a5e09a4813902d0e5e3fca183ce0916b637246168d8d1ad64b5463c41cb9d264f741f5416fa38615ac3e187d1067a14820a7c9fb144604360b7814f153a02c6086939d16b205bc0a780b107062b546e58db70436072c8c18edf0e3a37020e5cdb71b9647cc69c854316b218c4a6f857318561f6c43f85c70b8a369422d86490ce6371c1dd8d0f0d0a06ec1418c77121206746f38526829f04349ce80b1070605bc0a783071b6d053e9ce8d69021a4e7456a8b590436179408780b102de053c8c183df1e49053e5ac80bb1b4a221451f40b1877e05bc0a791f3021a072c31d89cd19ea4a64afb885501621dcc13883568397053c086816f273a072c1e18151239253da0e5cdcb23e634e46db85430ae62d6441587db077621fc68485c518ee287c6d28b13033a3e520a7c16f021a4e7456a81cb0676551caa58309067e1f8c2a58519082a0e040a78f3500260c6c32e898703ed10561ab8359009242aa19dc10d02de072c183cca30cbe287446483c30d3215fc0a882819a1225420e5c3bf039508263788380839704349ce8d6902de30ac56a8db70bca0cec0e5416f821a4e746c58ad5082a05bc2e985d91ad236dc31d882b16ea0f7c350416f821a4e7456a8d8b077e30ac09c8b591b9605bc6b4830704120a0469c83bf0c7630ac3e887d9168e19e46d283bb0c9234540ce8c76860f04349ce8ad516b2362c1df8c2b02de35a4183841482df04e4087931d21f2) (q (ReplayFast.packedGroup 6 0x117419585bf045d089e09a83e90e020094a4f8464832b0d4c0248195023225cc1f441958aba54ac1138ed28323055c2b040d382d6055c07a87df01a60d7c1ac91410f761ee41a283430a5e1bec48f83130a72064446b819481a703d41f486af01a601241a98275068d034e07a87df02d6055c1ab87bb053a13dc14c812701a605ac07a81570fbe0fa41ab87bb053a1abc2968702853317b414c456186ae39941a19170852b527c51b846482d7055c0b5835f052a3e6460e429581ea055c0b5835906be0fa413e82948a5f03d45ec83e908be09f4014416b89ee05ac0ab8561024e14bc3778353023225cc07a45838aba160a297c15701ea0d5c3dd87b50f72215c37786db26920fd4404852f07d515862a58291183905ae0ab80f502d60464093856106a625bc3d483e88ac3049c1ab8343124e0d5c3dd80f50fbe117c8eb852f82ee171a296c7df104617020b5c0f50fbe13dca9583e90d5e2a64024816a89ef13dc0ab8359068a0d7c1f484fb8f5652cc406945289f31eac1f444f789ee0d4c1a187b502422ebc07a892f09f20fd450e83e889f304842f144f782ae0d5c4e6815706ae048407a85730fb61fba24ac7df12e21c0a249c0650b6908760bb919e833306fc98b4157843a055c0cc8a1a87cf04740968351076b25943de437f84f2138a115c6a10d3603ac2968560843b08741f480f504560dfa1c1c72907690dfe07a838b02ae0fa432b8383043a0dfc1ae90dd23161ed450685b5008e0f7c756437f8cae4374096835112c2546210ec3e902ae0e2c1c180f5092a087411e863f10622a0c0f693a113221d9c1bf849317fd0dfe8c5835d0f6a16cc95b421d87d20e3407a855d06fe0d3c13e827507ce08744ec85dc86ff0fa41bf849582ae0fa408e84fa89270d54acf94a289032f6c01284d082af0f740ab430fa4b209e43dc95ae853b0c3c26e422b869e1b4c244416b8db654040b541578456055c1aa834f07160e341c180f5143609f413a82790eda43f406a801f07ce17b47cc8f391da6120414e95872be230f4232429d9e723b4c249829d01aa13e490d89d9087310e42ee448f89ee0be43a293fe8913502ca8e8a14853b3fac14e9014890b394c8f3821d843a1254244848f1d2910e69d38ea51e6108ae07a822b176608ac0ab83e901ea0d3c1aa827d04ea0f9c21c8469994614bc5bd4439a6561ac43b38a4128150f8e3f48e2e84570e341c583e30bda08ac0ab8469006209f42ae85dd08720872234c157069e03d41f4843784fa0fee13a83e78d5e0d1a1f1c0f50ae6055c1a783e312ae055c07a83551bd10f8e0ab8355069e03d41f182771bd210ec1fd951c87c72e4c6f4422b82ae0d3c07a822b07d209f44ec87db24390d1e9e389f1005108ae0ab834f01ea15cc11586b1281508ae0ab80f5069e07941c6803083cb1adcb04415782ae286c00f8a1b02ae03d40f2835d0f721b6440686c283cb03d40ab8a1b0716460c42886db153a54aa0b5c7b70f721ec4359885106ba26943f6416183ea21120abc38d0716055c1ae81610bda1ed43dd95b710e105860ab835d0f76167c0fa83e882af0e2c1c6838302ae17b446192bb10e1055e099935b01ea15cc8c18351071a25bc0188851281503d607a800b02ae048c9b5415782ae03d4005954b06be0d64850834502c20fac01a9093031e01ba0b0c23525ad055e07a800b071611249b5807300ea074c8c5801704723ab207ad39d001603d40cc86ee81eb0efc115800b02ae05ac52180f5009a123436a8a83087243740aa891d03ee05840f283e28457002c0ab816b148603d4026848d05b61b5454184390aba09e486e838306aa24740aa93af090a08ac11c8051169a1dfc44140f582ae002c0b58a4321ba123416d95471f16055407a878100ca10e4028855d08d103d6005815702d6138c52180f5106221d44fe812d06a2208490e40f58016055c0b58f8b0aba03d46568e530bb903d6005815702d6290caa38d9107ce0d743da891f068e0fd407a43e782d6290c096835113fd05ae0b5843723ca04c41f389df0b3d055e1df86ef13b2002ca68848d05b6055c3c086cb0e1a009406a868f043a0144234c485152d055e377800b02ae0666415918e82af002c377862b04fa09e4a68848d05b611a44ec819917fe24740ab8051090918ae36d837f0d6a1acc02f41998aba21d4296856101be528c0cc84fb825a0d542004469801608749d3846923d256c4a80802501aa567c1aa94a30d1d12361c582350dc90a667478fcb05323f82242cce917ea05c446c421d90fa12142468ea282e3340c66b854319e505ae3218645086d002e0b88baf0c5628245118a1f001605c45d784fb070628241c683e90046055400c9043085e3e2c35a86d9013a087440489cf02d616bc4df89b10776272c6258bf5163a33a466b8b87133220724e7c051152e2c746748cd7170e02044e78ed8943f282450f8a2384ea0fa250fc023003210041f449cb939632c43938bf319aa2e1458d881d19cd002e27d8a09071a002c13a86ee801713ec1c686ef1f16002a504c3e902e213ec5048a1f144601343bc834f071a1b4c3de87d91da5288e0b8935b14be0fa250fc4fb071a1bbc0b88a09086a10842178779125e002c74f855d1ca642eca4189f4801701440054a0989f60e340b88a0926b61bbc50ec37f0266100250dc38d0ddd) (ReplayFast.packedGroup 6 0x16fe10e8ad68b1333241d88b5880eb01d45e8875b1789157e2c4855e883b04cc20e4435886a22d22decc6f055a2f1229cc53918a116e64bf86148b6b020c04c85b3816606fa2c4c3ab075e30e22c1cd6b005a36322b0cd6b0c42369a2afcb6f07522df229ccc9117f62e5c71a8d38867735a419d8c58880f1ae420386f88a5f03942b144db99960ea463c44418882136c6e1444f927e166c97f891b0b1101be0378e5284131af422782088a5b1ae435f42519c220944707452b980e2f9ca978bd68a1f0ec457344f99ab235ac2a18d0c89ef067492e44db8eb61d8469d44bfabd20bda18dc31b1a9e189459b449d92d6353c0ce8b36892735a469c8a491b1512166378c211b820cf46379313178905c6820817088cb18cca0b445d850e3592223cd8d1ad60a1c5ad43b387660ebc588421b8436086465c44418eba1d6c697441d8ef2174210ecc2d02723632102c20504390fd65958c5117f634843a18c9085530d0442b844f05510f8620e89c122ad0ef659b8c59174a34346a7852101020674764438da8aa229a0a0c95507820f0c0a084b7010d0cce4aa8aab06650dee3b9870a866719b430d4019803236e46c685d915ad0c4e2648a2886231f6c3c18a54860f0c1c6b043098cd2579c4bf95f509921cfc42b940a85b31fd43fb8c6485531ee4104885685471fd43fb8c6285332cdc6a78c591a1a1cb46a242959ad62b5c5ad8da729c631e2071c5df01c509666b58c2d16b6369c2fe8c78845f35ac6168a7316b508ae6b58da71566370a113c55f09b604e468b4209897e48320e5c455208e291437f419b95a235942f28db2832b2ee456b4161898e199a0abcb5515a235946d083b30d1903d62088d6a81c736849908d6481c3158c593407b96b635ac6d38c7915ae22146dc40758ebe1d8c6e1401d9012072a00ccb5b1b1a2b5c6168c791b72271c6d3400781ea001c00c883100f6111c03a80e51765006600e838b000e11249b5918b00e6006403a80b503a6038c1ae87bb0f6a037c16380b301c2005c75692350036039405b94d5071a286c0b086e32b4e17b42668ee9013e2b7c56e89a315c1037e17a82fd0ed6591200ec0070de20072038d21f0b8d00760388007877e001c07a80df02ae20c431f801d27420fa200ec01d062218fc11e833301d620d20c5c9b904e209dc4c540df81be001c0ab870d0d66006c01280f50f52179c0c5834113e21ef43eb81948317055c07a92fd000e055c06f870d0036009407a87a90bce062c11a8191032b3b4c347890d0909062e0ab91d7000e055c06f870d0036009407a87a9121a06540918fcd03160bb45054195804a1a3c00d800702ae179c07a8191032712147694191804a1f7c45e41778eee2c5206fc1570fe1001e003883102ae03d40bb95472a960c2406f888d03221f8c19f906d04f2064c39284150afe171c0b580028327187c67a4191800e055c06f888d01ea05dc3f1833f0612552caa38191070209640c9934d0d5e582454c419382ee551c07a87e302ae0cfc00380df032255c41c0419181ea2234aa387e3067e0c2420a857319ea4dbc85e86d304fd037e1f08177000e20c40ab80f5077a0644aae87e3067e0c24aa59547153210541c092f70d5e201406f865d0655064631d8cf5032235744074177800e055c07a882d02ee27340ab819302ee450c60e4193800e055c0c98bc70326527c0ab8359068a1ee43da87bb02ee500496e800701ea456c41683111d760f841998f23016603ac651865f033620d40a8880d10ce172c34a874d0f16117c3d582d91171064e0bb800702ae03d41a98049293e0c441f08333032a082400f87a907f6089c08c81931d3216f43f74227aa5627645bd42099272248a0cac8310c761f520bbc0071062055c1af835702ee41b40ca83eb093a0bf40e5c76b06f50656003883102ee41b40ab80f5105a0f840c886ef12721c020bbc15706ae1ee43da87bb06be001c41880f5105a06541f581770b8e124c36d86ee832b055c1ab87b90f6a0d7c00380f5105a0c441f0833301d62a7449c883510da203497986ee832318ec115400782ae03d497e83bf000d037e19f91a905aa248a069c9990b722c02052c7231fa5001e0c8800701a6055c07a82090882037c052835f06b21ee42498087008a215c22e95ef245e02344aa40df888214ac84b80de814b055c0ca8049088202941fa909b08ca1db413a8279016e2124493880b018502960248157010e0fa413c80a50b39037e0e585651012202c06f850e841306440ab80f508be08241af8359068a13e2104c0f50322034c0ca804906a60fec1f4419582ae0d5c24995a707d106460ab819101a60d641a2890d07d10646069815701ea1bbc48687a902321f6c3f6400781a6055c07a8195041211040c8800706b2124c738400781ea08242208641175e04cc090890d000e1194454921b016e09c442488090185001e320841d146e11741139237011a001a0c8c64101ea0d7c1ab89070266124c154845d0322089e283808710121dc43b485fb2289082622f82a3055258220cac0d302ae237c5d7812101ea15cc3ed8bd8832320ac0e5416b867e2a6420a820881a70efc0ab80f525fa055c069816b06b2064424985d51da506462c18ed282d705ac06984f702ae03d40c8804906a606541138119045e25cc14a422f82ae03d413888a9243e)))) (q (q (ReplayFast.packedGroup 6 0x292e3e18de30a4314845574a49917a0d7234dcda118ca2ed46d2832700a5198641486450cb6198434d4a3f976a57fc6d24a3198b2301c64f8ba51ad60cec2f14a2998f22f446dc93191b9523fe5e885bf1b960ab47b248e585b2029c1c64803993e200c55748bd8ed219143dd87b50f720d1415483190122130404146c19602189463245938e12152c36044f189e20ec42c98c3889e30b64056893d100e13c44ac43079b3a360c183864b1b5d164e05688bd1621127649e880711ca22ac2c98c07093a327a2f0cc5918d2312c2f0859a916b032c36e44f191ca23fc4558a29148a28c427888b5147d291659b8b3b23862d2a278ca31147e13c40ce896b183528fe6b991c31b2928c66a28d4f22f63562514cc5918ba470c634471396b631e461687131b4d05de19e819d02ed289e16c893d100e239445586bd28aa164a14acccb16b6299c56b82190529175656689610ba910ce3b687b910ae10cc36e47238e462df248dccc916b231dc6d28d692a4a2b522a3c73f11ad091e123854690c316ec35a47078b76246c4e586b50e0d151e2a3878b10c105d631e81748c2b20a406b865b02c61ecc66d82030c2917e62fc88450211251e31f8359128e53ca512c6390cd207a24d2c9a5074d075e1d98b5b1a76075c5e84a23944a1334a8480c125261852205d45d1622324465c8c9f0816321a4f1c9e318e520766398b551b0e36846138d35103a2f2a50fc8290b5d286e6398b551b421c4c61340f581ea34ea21ec2d91a5e31bc6e18b511842367421e8e6292932a6c2dd8d2f1b8231bc5a88d9d0b7a06742588948942b42c476b4a0d998237046378c21261a2f122dec5bd1b81282e6978dc118de2d446108d9d178a20746c149e396aa361c6d08d3513c62f2a14ccd650d520a62504cd871aca17346d944f79a5e31bc5a88c211b5e36745e2808109ed1d363a687470f0a4b6a4ffc67d082628a24fecbad005a2e922e9cd83159a17542e98d6093e3503c53c49e99a5e2b346d78c6f1b86150c4b08221075202e24f3cd3b09b635ac0ca8b5f1b4d235e41488d692e70ec44f387c112e5279e1d8891b119a1c94a3e49df86221e0c4f449cf878e0c44062486f8afe21ba4e5c55f20a111e623c8a8a92df1f0c4d88aae9007301c6a28c5910063562330c65b105207644b7866084bf2f5c6108b65182a3de461541998c7e20a412f869b24fa19940cc49c185b22df45f38cc51922327c61c80bd196633243e787c315f126ce82881e10f862e924d8c7c31a9e35a42908d0d09623782441c65b18fe1eec3da8882934b0e9440f874e93472b5c54f8ad115722afc5638ad50ade192c5f2472396ca1c8c5de499d8822279a4ccc7f719b1163e2c795409317349c6288bfb1006345a079c3b316fa2c445f38c91195630e40798cb3103a332223ccb7d1622324423c8c9e90a3092ca2e83b310a1075e58681d68a7f14fc6c1487b9b9634ec6168d8d17a22d6c43d8da7103a31e2396c7770e591c16287870518e633146d98d87184e200c568497399820d34450496f8f6655a24b0cd610bca36ba08fc829023e097a130ccc9192232ac38c8cb904c232ca4abc7f70fe631da48ecb51043222866ce8b5118de2284610491b958e336453148f18bda4eba46fc2ad07ad236653e8ad714de29dc54595ff15a9143e2878cc091af2dec32f80c123a522f66598c9f116b13c465c48a98f6220443a343b187620ea45804421884254aa428c85116f9220e414858d2ad11ad679d86b520a121f66d78d9d1b062b344788c2090cf31e456b8ccb185a36344018db890932d6c63c8ad71092332a428cb1119221c640eb474396fa2dbc5378b6515ce1d0c5da450f8a1e36ba424cc2d0e86369a422c20d037520c68768317079e009c76246b58d6a29ba416c7650ebe34ea262c66f1e4d05a626287830e8d057e0b48f211cb2057c7a34421884224ba402c435297d1a76847869c8197411c06547f190521eec3da831907ee18a4265958901824742030c13300c224ba3f6c4a507d11b0636093ce8fd3078c4d9802886270c4c497460f8fba035c0b385ed0cd215ec30747e383c618bc3de8027216d18be0f1802908261d1c3a68785058d09ce139862f0c422d023efc3cd0cb626ec31983cb249a10321adc62902c6035c1ad87d78f6648c4ab447d5a0ee152404b42118cd21f6c5db80bb101608448e847818a86399a3bfc5750c6a04c451247638c6a2eda3b0c65b0c6611940f4473f8ed241121f0c133125e1da41f041d184320742392c22104322d2a391cb6f14de200c5d6450f959a308463788031b05086e10d871904422d2a1d9c3b30a1e2df225ad0d70de212d238fc1e31421143e1d9850e8e332a2c10d8b108e172d643188d388de302fc1648e268dcb0ea44668807116222aca1146cb8336055c5e546c399920ea463b46bfab4a04d2143cdc11b862b346b08d8316a233043a985d307620a1a35ecd69174a31646038e35193d1ad610c8ae68ba3174482a46a1a112572c1d88b0088fb2a8423e468d901a1c7c2cf41e58fbe116c50681e48ccf1adc95e90770df519766328c59134e31721cec807211222ac1ce8c388c37106449745fd933a299a2fdcdc31e7633022f1c32722d1176663c8b5b185a2b5c6b581371b4d17565668d611b3a31bc5a895251981174638c85f08b8f2bfc62b810f14f5) (q (ReplayFast.packedGroup 6 0xc8c34d41c5983636cc3e48c68816302c46de411386462db2058c0b10716044c2a981c500a251ec41e897b146202b4304483d87160144a3d945d19f228c4304c7c30f62140c30447b180a21c2e66287111995140e028895728f6272c4358b0c838b044c3588767038a0cbe260874d1f15071605881130aa60e2c2dd832f19f22c940e2882d0a062c44304ce4f0399140e1988f8b04da3e6428183db0a4f3b0c3888a088a07327c5be8c391922332c3e183250fee210a1edc82d07b635ac63c8db90f8626621edc82d0652163c10f850307b613e42a188b10f86149c628458f977a306c6d989c71a4d07162388113016233e4358838b0aa6163c1ae827504fa2604408953d0556212c3938b7121a2071463e458f8162044c1c5858f065e1d9c35883310dae3e2c20d8f990e9a1eac40786091d7a05fc0c083e28b1f1d9c35881131f161d3493092768aa736f4414870b09fe1036319865b1052287c06b816304621a5c3d9840d0aa6163cab4470b8ece495234dcb0115e226a45ac44f789ee31da303c2d916862cac59d8b0116aa2bc45ac8c0909621f341e844f79b4a1ec46e3409b98e62f5c6328c5118ee0a0c25880811fb6026c776443185b210c46608b7d162232443e0826f10860c946654431a8d201d416c85bb09ee1f0440389cb107a22ac10f8a1b160228ec57841139b7a02c41c585bb06ba09b4303843112f6162c08982599b4e0964a5a8db88227044c5be875f0179044e59783290c021d7c08981cd966e2c043e195ca82271d7c16c8b2f0b7620c43e184f1127e41440e681128c032d945e58b6f15ce1ec45da458b80a208961128b4c88630e2c13685bb0e160b64a34882d086203cc43d869b09d628c42c587c3100e272c455852f096214e2275c27d04ea1de427584292aad13ae3948ed288631c2c4169469071616ec3588767150e1d3425580bd0b1613ac3008b5a817b0b646598c9f162232ac61c8cb9017a1f0c218458b954e13ae2758b4b166e173459d44eb905a51a416c85bb10621f0c278893f12a6272c2c581cd03862344880821f09d6492c68c4aa7905a51a416c85bb0c022d0c58f8b4b167630242a1864b1341180616c88310f8651541c689531396070c880821f0c023652385c27d04ea014435887670e9a2a1c93b8af513b200943854a878ece1ac43a689d929661c2e30193f50691181e1ae827d04ea09b4058838b0b7613fc30380510be651ec079887b0d36018c518831b0f8624fc4038925115614e450d95130e1631da303c35d09fe02c41c586b10ece1d3404292770c0e2762539cda71996372463c8c2d0f622d6a4e9c325138f0a0c0408eea9063353c6038d6518b21ec60ce87c88e832cdc5738e4f0f8641c2303c41b0c0b20c41a4452fa7a236da058c0b106b113be225874082af18149f740b19b7a055c1c9835d1056001c515847b150e2a9c058957309de14a624f84a50a5214ba277c41b09de13342e3c0b71b3102c60ab839306ba11ec55394210162171c1ae847b04fa20ac00387bd0d66259436891cf1d7a203c8a68607016a02dc3c593ee8b8f1ec436b880d1042184a1c8ca73177902c60ab839306ba271c23d8a8702ce2a9ca108051000e02c4a02827d04ea1b4c4c0881f07ba0f7c1c88ad70e222b421c8cf0d0722274c84a8f29044623fc2e34aa786ba09f4550c2750d62297c40f8980950f20ac51580070cb618cc92a95690c261b543b39573078606dc01294151aaa475425149c78726001c1ec84291b79261e6db89c715a922065738ab1160113ee6e38c2b11022d6214cc2991ad10f46354872a82af0d641c984fb07a220ac543807b02ce261c3af82d90e22055a543c3931b7a001c53b842513b2014253bc64714eb4a3c02843d19b7a13ec1ac839307a20d7400f943114ea508402880d3029e21ec1e181bb000300040bbca6315a229f453b8abf02ee29ba000c3bd14fe0004542c711179529fe3888b548003043c388800114f7020469a49e389621c4469a47a381a61e8c4f187cd0f9e303a53ac3590726007c1ae827d04ea001c3b38a5f0f0a4b6c1a4802515e920b64168b970eba2f424e3cc771b1630ac5ac89c71b4913ee6de8359072650841ae8a7504ea09f43bc810909f529d61e181ba94e736cc6348a6d864a014a535c3c125b5297e876953c94bb09d413e8a598ef2167a2aac555211d295e6ac84111a4d233e3ec8ca30cbe233a51fc551010d178e90f84130a5908364148f23041a34f22decdc3178a16f46608c6f0bc630824a5d35b0bd50f5e5a88dc3178a16f46d78cc118de308410f832707ad1ebe4ab8c2d1b1a372c6b58713067a15ac3e886a70f5d1c2e6118b59129636922f8c3b116220eb461c443d8be210f21fac3f5153d188641486530fb21c2a2fdc5fb1789158651885610c4230546328a3f19650786403838d116e0b6c4e885e914ce07842aa821713d9262e648898b153d29566b589d581ea0cf43e8856b0d4e24da130c261151515263ec85490df527262ba926128da24ba48ec7d502d91c2e32d863316721a1a0d8c95711b2157c22080f310f624743e08861036227544e495ff0e15294e3fa88a68a3b067428e4a4d8aa242d23aad2e10eaa4dea0e8cb5b15ae36346b5810f03a2442498e422f845e2b5a207c40f1af523ce053816712b20e344798c07155e35146ac95151a9d) (ReplayFast.packedGroup 6 0x184314809b000e21ec3dd834506861ff494b816f28623aec080835300021c3a19ac051044f018404d8345000e0d0c3fe89d882df01841a2809b000e0d0c3fe87b90db5038e2a183348137018404d80b104da0d3c1a9827d09fe0aa40288a6d001f1b7c00740b18eda1ee436c409b80c2026c058826d069e05bc02880e314d905be0588061068a0d0c3dc87670e9a25a436b40b1813601847c580e300a202c4085850302dd02c61af80b1107a0e4a071c0b1086a0f641a884d681630144a2e813f0101026e03083450c52026c1a980b10f561a1c31d94528163026c13e8061068a0d0c3dc87670e9a0214228409b80c202c4314809b0d0d02c63dc87670fe21b8a04dc345086a2872030cdbd0722089c05880e300c20d5c415809b021628ac53583d300a21174496816688bb2cbc0698423a8f617cc1c685830e2235921e9c82b14560d5c02486b10c0e0f6c07d43919b7a089c04d8b2500c2038c41580b106ae0124136810b07a6034c22e842308d63b0c27889a9072113c66c58db70b9a35a2235c957105a160c3888d87005a359222ec82d01a62c94323880f0ece04fc6c58db71ad21734472413f81a621ec388813e87a702c4071835700920f4c028842395420d5a1e9c227013601844158a7685631d9c028422781c601841ab882b000e026c0588baf01861a6c1138659084628dc2c7846b0aae128a113c0b101c601844158357175e1a6c04d80c3000e2c4c1138a3708d60ac2113c4f100c2026c41580e3175e030c58980b106ae1a6c535956502421674024800704ea10a43bc87ef07b6117411383d30efd089e26789a30d9e089c464469b830657922c7c82b01862552278cdbd00c2038c1ab8a6b01620484024827512ca1de43de805107b7207ca9e411386463b8a030cdbd09e2018404d80e3022602c20b7c05112ae32e45f38cc5195630e464f816f19910cbe0288957174a1f0c34d411382260f6c197870b0a0702b451885530f86140a197c76d0d620cba1edc10b022602b42dd882d07b632e46558c39193e1f0c98d91c287b7044c41695b9015a0cc42dd83db1d86163c1948619143d0f6e08989f9015a0cc42dd83db0b1e2d6a30cc7670ef60a42089c0510d621d9c19786190b762c943838c7d06621d0c3fb8dfb11a2044a3a1c84b26511c1e30c88431d8630fc421910f0d1f250c4a68899116e13de9d8860489e3018404d80e3016236f426bc331024204ac26b805112ae51ec433872309e21e743d5890689e3042cadc885128ba1c1c1938df889af0c4c13a8f8a810301446158cc909ee2d62030cdbd00c2026c07180b102160204093811909ae181c0288a2f09e1181e3b682090fc61eacaf944d780c2026c058810b09ae20b4278c4f1017a1f0c30a44d78162020408c812700c2038c02886b10ece1f8caf982750e9a114657a92768103018404d85bb0162042cab2816701021c8c43382d914961d7c47940818162038c030854b0e12162c08595b908a20202030cdbd0162135c483827500c1135e05880e30136135c214812b021656e44ec808089af0484095810b26d63b4c429868f1ca656e44fd808086b7058c3eb80d6813736f407180b106b6001c1ab804904ea107426b89ef026a026c07e956889af090c446886307820f0ca4f9624813702c44bc835b000e038c1ab8275083a20a42ce801f2286042cab2870909ae1344a3b805101a62ff44b7887b01361c3a26bc6b10ece297c3a68ec106910d6e27f80b109ae04ac07186070d0e058c1ad923108f655a2343c05117fa255ca4685bb01e618543e1887b12a645743888a1a8c2b20c459b46018c022df2303c4d70162038c1ab82750d621d9c3a6811912d22762302cb6d179228ec5b144d789fe038c05884d707eb56e408580810c661852040c33100a2255ca4685bb07ea03cc43d874306523bcc6fc80810c46218226bc767105249543b386b101c602c41ab874d010a1c2430243bd90fa3674637819d16a10c866d78b51043e3302124c4111a2d02065a180811a4105de06983211415043643883151dd1038e6de80b106aa038c086852302ee152c0b3956704920b3402880d312ae51ec1de83d088bb0f0c94943d191fe31e21dec1670e2229fc6c3845d15a109261aa8f8a82ef02c41aa810d09ae001a09fc0d3103904360588355072604ac07185bb02163e2c02880ad1462255ca3d87c312b223a452285030f61038e058835509fe289c2918aa71552152c1488709000e56e4ab3810b28ee0f0c94982490ff61344028896f01a6043443d809b8f4605dc1de809b0c0e2b9a04dc09b17962dbc5d68bb5172e1aa4396409ba8aa05dc06985f3064a026c156813f11ce4c740718c0f19420f4209fc895124a0b7c09f8a7a8493196c3198a230d0e185c3d9853504912aa62a5870909fe20a43b3925508a12a9e003835526b604cc042841d12ca1d9c8a487c504d5289e05884ff072606140b1812b0ff6046409385bb06aa042c7c5805128f628c44b287c3144e102436d40b181620d62536ca6d18f230b46b5833d0f8628a2536caa716fa331461c8a6d19912a9ea3d80ad06620ca450fc1cd141337e428149998b9a306a2c7c82d164a0cc41948999039a163c4d4c7111b0e17346b2499986620ca44168b2507b60732468c3291bf5210e38a8b908d3716ec304cae716fa33645de455395ce))) (q (ReplayFast.packedGroup 6 0x1abc9f0830b026e21ec04e87bd07fe134485b858506b2040c1c5816712de0f7c04f8b4316962cec2eb8b2a85a70e2c3ec95c7000e4fbc336895500d608fc27e8127023213820bbc0070d5e0c2c09b87bd130211ec16941378616300a052c7d9078620ac9f78675293e116429980a507d64fa4034916503061ee44be4111800203cc415839f000e007c3298b75022209141ec83d712a204dc53389ed0e3a05da09bc5d90e3a31bc6b08b511842367409b8acc87eb35845a88c211b0643e456643d7800203cc00f83d6848b355412285a687b30e7c02843d787ae001c5ba86531046254434c43d78d5e1f6437d83c12576450c59882d38a460b4a1cfc0f31056001c00f80010fb21adc3be81cf042a0f0416f832f0cea11cc1cf83d726623adcae2816c87af0b1c96d88c2873f0e2cae3816c86c354f44fa83152c850cbe3be86b708d50b7e415877d039e1adc00386530cb60b04013845525764fa2079c01f000203cc1b083d905be140c66542dfa8f6255c05685bb065e28c428183250f862c445f38c391956332465c8807067a0ab42b585cd112e22ac1cf82df039228e21b5c9f71a02312c1568ff086d3192c3ac42c18d6e1f6410790ed0582562c011858486c3247402840f3803e00043ec80d7123a0cc40289149108a06c418d947b12ae28c43e180f3063b255c1928f3b010106c65e88c7916b6372c6658da7055a06741918f8e81e72df419486a081032c4461c8cc9010232ca00fc369003e00040d880f3000e20ac5d7849109ae0ef4a34821b8e3a0062079c1b1003e0da40798cf906620e4c12588670e462364192821b1f5503ce0d8801f06d251ec4ab80d3000251a407983d70f8208c64a9915d0e3a1c4a079d47b046204ac198895701a625ec079887b06520c4c527880d25b10c4ea34855d02e237fc4a987292202312c6768cf3163a45ec6744231a8d20cc4a3d895701a60e4c12588670e460c946fc8fab0d6a1c620d8c0010c760c4c00087d9003e20a431d865306d20d840d8812b0462223c74f85a523a21edc42782410a921e2406241b1863a06c41b586ee86c3000435783610a924fc21b0c0010c7620a4329878906c204ac11885a5111e213c12080c486c30da400f80010fb2452418e8331072650841b093e107ea4ee21b0c4fb06c21ca45fa436189f62364a3d895701a60d8428d83291bf242243948793137d146e5be8cc9064a581227dc0d310f62124085800e86c3317463c8c390d8204e46ef886081030ab40ce8f8e803f00041b0891d0fb21df404086b7003d0da61b4805089af387c930877f0ee604cc25e885713911246185842925b254044068a5d04ea24ea1b4c00106d21f6435b877d01020f6400fc00727de0f0c00f867508d71164299883f27d1007e00f8a1087b32474000436980a20d8641486b70efa073c2a4863b062720a43298369000d0aa641481cf0efa1adc2a440818ece27d428d92d92175000600082a91b7900061b08313010220ac1ec800120da07143878dbd07a6537c5fe89570ede09e4169925529ae4b0403f829908d6299c38885de88d7026c24886a909ae11ac60744d78d520cf4a87893689232d545688da1075a147214cd4df1aca35ac3bb82988553020400383d9062600043b7827911260e2c0b387c505a6535c8e383dd10e1020618983d9000202046de80510be2255c3b78279086a1034a6f847d180e306c5788c2d17ce2fec15487c3043e433a23ec05129be02b44ab85f107a611f43e184879aca1c446b5447d919a254c458915d28461ec222ed4df199235a469c8db709e2372c29785ee881b24b413d408187b20c4c000882920da0204314865b0c6610341c9835706b209dc35f435b86b60d62040c05129be2ff404d8957044e4b043e1808104861aa422e8c0f17ae11ae5788c2d17f61cb460a445d8d5217c41e9833d12321c4422e42438be234d41218dc888bb2294389443587261c021ecc001001636f21e9cc730e2231e21c8c2911f3256ca1b0c31300a1002e24388fb100209e4005839311810d7ea098d60866b130431b956b0c2e1edc40b847286270004180c18f1b790aa64cc8c0e84d30b641d18b2f1602319462e8c6f18d2316463c864b0b9a1d6c0e388e51082070c03c424386c2286a113c615193d07160038243071622341e083c306561e9c3318698831f09e47c540c3818631a20b7c0af06ae05061388268827f4624a8a40e396862afc24880e31a41040610f8300818732e46ca8b4b033a071204dc09b181e1f34613409b8f9e1f446c340618ee6387a00fc3430f6a216c31a831308f900066de8061068a0d0c3da809b000e20ac3fe816f04fa1eac1e083c30002007c51582a9018602dc04a814081871e2c33a93ee8003026c030816f069e0f0c1a287ab06a6001c1a187fd0f76089c000833528ba04044ae80c309e21c6c09f806b0665040619a8001044e05bca188061069e0d4c04d87b51d760d143d5800706861ff43dd8d0f031e030c080945d12ae034ca3b887b027e36dc6b48d3909f61f0c10b90ce81870004113816f00c2026c3da834f07860f041a2827d000e0d0c3fe882b0f76030c3c58b1327de19d41af880d040255cc24f435f800e0d141a18af4831f51745d783d9027e261a080c33300d608fc417400180c2026c0b7834f02020d4c0008243031d000619a80d3044e) (q (ReplayFast.packedGroup 6 0x1f6c194824927c20a1418080ad0a0609e409d827b086a102420f810b121e10cc0bd87bd0ad202e43a981cd0bc20714079849d17d604043e1819d1a9d02e605685f11ad236dc9bb80b886031abc51090fd06a65822142c5f100022a74414820d063641b4a3d824484930ca41138231003e00043ed82492b620ca4281825986625174a6f89570d5e17c42b9960904ce0d0c0be855d02e23fbc6ff88cd100e256449888ab11a61ca43ca85391a022c745c38cf30e5e13a2124d4df003e17c40008a9d17fa56c4122c95721121f0c518424382ea0002118c1f5003d089e00f805103eb05b4088c77d062a57543ea40c388be11843be86b72b521a545ce940b10160d149718f02803f000406185f1003e37246168c7916b6332c14187cf0f920cf40ce8da7041a2c34373401f803e04440b7cdbd022f044c20684348223030c00f80011b7a1dbc13c811111ae044c23e80e2822709e42734111831e007a061c01f0602014200fc001003e235c02880c317a230b463c8ccb161a372c19188de8187007c02881570002007c46b805106620ca4281855301864e1c3b1839328d22822071c711184d030e00f80510002235ca2e83290662140c2a987631412030c1c9843111ea04ac27581f4803f16ec00f80e3022237246168c7919962c3443c411181c6055c00f80e30002044c33f8601064a51a4088816f022e07320b7c01f01c60004089867f0c020c9416c946902224e1c01689728227038c08981578e223312089c01f01c60ca4000811128ba044c0e68211022f030c11382d9043e1f0c4e54113803e038c0008763005a10c40614111905a1d7c33f860081c7007c39380e3187616ec0888c2516c62cfc5778c190f8e0c8ca0c41118f961a3c08b40e38002038c8f9802d07d1038e00f87270f7e16ec276801d01c622cc49e87f718ce2db461b86ab15fd038e3df889d0e2a18146d88c7116a6044c661401d8e4e0072016c6b1100a276200fc001041a007c5398001153a083411387c305b20c6c2a387110485007e00080190fee083454e85bb0e4e09cc2a3801d0f7e201c45b8567276231f200ec5670eca118a00cc72721a1000600f800102220064ad88387075a2d6c38e8b50803304440b7801d015a006400f800101c620acad88a8f02ae255c1c38231005a3b0c6e18c2d14aa3632016c71d0059070e1248d44805b11041d180ad06be36bc6b08b511842360c69790cf100e00b40e188ab2afd08c612c8dc082af1f643b5877d02ae03c2071c11102de0074056801f000208c41d180a512ae1d540718807116e09146658b0d07a909164ab83a3015a09141838c9f19822f9c1428caa860f0e8c0568329039a3b8c0794269993e330465c8c91195615ac2e6944c8463007cad88000838b03cc13c876f043e071413d890f021606142958df10dc907162ae81711c26399a079ccb91ab21f0c43540b9999236dc680852f0a8a02e200ec0190222007c00080a501e600742f840f3803e00040528019038a0076003801d04e203ca0e2c111003e002c00080a50eaa255c00c816f038a1f041188b5b1b7233646654231803e04440b780190e3a07160058cf90a1d038e5808c6917ba31e46378c39043e1a9200cc16f0222007c000801901c607141d68b5b2b621c7418341c58002007c088816f0032038c96081c52b620e8c18382310eaa09a4353871d1b4e30b45ad8d8d1b721f444f2426996b2362c6d283691b6d09662788492846320ac3b580f1039e14cc1e18674838b000400f811102de006416c946904b256c41d183070eb602f40a7c32910d60732071d5b104d100660b7811128d2007c000800b014a1d540e287ff076217c44158baf11ba053c00c8231075a038c5a58b3b165640d45314231960231746348c6514fa31442588496838b0444000801f014a002c3aa816f070e07143e082d928d208c2071c0e31b290916664886b16b107161de8daf16a230846ce8baf033a0404660416f803e0004414906d02ee05bc31085a7000e156c122416f8002007c0b795b102220e641cf85f1070e07141be871d0bf90e7e0b78001003e05dcad883a302220e1c1be871d0f5d0e66000801f105241b40bb816f2b6204441c3837d0e3a369c5ad8d6b1b9634ec0ce900e870f31e438e8c6e86fb20a40008845003e05dc329906d099e05bcad883a302222ff421e8dc116a2367469781c5033a12c4a108acd0a7e3d0a0b7c001003e002c31d86ef11160df42d58a0f025610746018393004e05ba199c3331686188c59543338c62189469042d38f82332465986a720fa15bc655415782ae43320bbc82920da1f6435b876b0efa073c07892551d6e0e1a088c01f0002029402840f398b6186c930401d9056387c2ba88dd0fb249844ff867d06a200741968332814b1adc3b5877d0e920c540b6401f81e6007c00087d9073e04441ec80d3015a02940bb83a305a6059c1eb42d3a8f60b4c3ba84850e3a2f446168c790732372a1ebc01f073e04441ec80d328f600043ec80f3014a05dc4ab9149021e1c74a1083d0821f02b46b08b511b062b34087802c850b1a9c19e828484371c7476140a582220f641cf801f07ae03cc18380ad000e000410d838b2b8e02942ed806b047e218a052c7d9108a034c8a493ef014a192438b8c2a87af03cc00087d9108a0e7c1ec947b12ae034c0888007003e) (ReplayFast.packedGroup 6 0x25ec053870b12f6103411841e19b7a066438581e10002007c091830f03320884a3882d90463090c3888d6504622f2a121cc79185a37245e893b1223e28ea118c7c31e750886521800083c3000400f81cd8c7e217c482419980a207d46de858b00a2000400f812303321f6435b877d02221c0c34a933101e20c5c1e7880d132106666de8c7d0002007c028818f066206640e68d070c32007411081e10fea1fdc1518b6b064a317c4c68bd284431c9c41d41e18f7e1c9c466889b116213da0e6c65710022a1a0ccc051000257e43b382a91b79034ea0f9544803f034c2f9800100a20e4c00f87d9039a0664322819107460784053823f0442024c0c5802514a215f4118808284431d5446c8a0d04862f7c11089ca84871c746dc423f80a208fa118c3531369078600080d300a2007c0cc8191039a0e4c41495f920da217c8a4953f03c2092466541e180a2158451887550be6157c1d1839303c2272c085821719ca4a249174191800207341c984ff0e1a107c0c8933f03c90666000801f039a1f6406980510be60e4ca6f89d703320e8c11882111372062ca0283310bf6279c12182498a3630e2121c71d13d108fe433871d0a1d08c6069801f03320004afc87730fb20e4c0c582118d720ffc3de891f08aa1bba0ced5cb18b10666000801f039a034c028839303321c340c895b103c906463d48190833300040698051003e0734a6f85f3105218fcafc865310be50849d084cf146223640ce89b102160474096855f13ae23341c688b10bfa17a40cc8217136507361c988870262190c4ca818b08fe247a00fcdbd0002034c02885f30726179c0108561146251ec46c87c3003e13fc3d889cb044202e61088db8803f034c00083930bce01440108a310f862364a3d8561072217cc0e687db10be1ea413384810f6202e44e58221003d07361c980210002179c0698051039a07960b38230839b00041c985e701a60084afc819d02160474096805128f6270451887c30abe15842f989cb0846085c0cc419d87260004672827d128d034e06981cd1b7a0004069819d0fb60e4c35887a90ece008438681e50632009c012801b08a106763ed8393110e2a7409882e30c8626540c5876b132e11fc1fb880f0f7228cc40b874681a707d400088ed0726034c0b3819d10ce08c401087048463219c1c983310e460c9480141e5831e0824386419d9b7a00041c987670e1a009c012801b02eb2bd45a640d3800257e43b38dbc81a32b0c9ec40b998a231cc5eb8c6518ee0a0c2588fde803f306c6d98d271b2a36dc5de828309620ab47ea40018002007c00380d301720344415865112aa155c035883281a3000400f800701a6116c06180b927c247cc06880f7ab7a01440f240d39b7a02e400f80010fb606741c583c1000e0f0c2a7882b01ee1db4212817501a64bcc13e89270d6654dc1fe84b7090646420cec01f1056000405c80f70186001c8f98dbd0c9e034c13c80510be601eca3d81018e221b2a07bc67f029d034e00f80070172109400086b1031e1b8c104827d10ae122205cc01f000e000405c80d30202030c07b819d2766079603d83870e3a07945a84227887e03241ae42058d6e1df441f879a83cb36bc6ce8d61110a2b320cec01f000e0004069845b2b7a014207bc0c3000e116c782882b0ca20e2c589895500d608fcae384a107d603dc032832d092a1df41bd417da7c617241e193c702a10406000801f1056034c328800708b602e45d7887703ca2a542f5894b0ce62034011844b27b20cac17c80d903a9034e05c8dbc8187001c651865f063e0f0c3d38bb30d3224e410282808173007c415800700021f6c040817502fa0a4405c80c3029e4f643238845101e4e843a8810101a637246e58da717a230b463c8b5b050606747c640d381a651741e9871114fe34d46d08dc7131e2f2a108c7111b6505d61a182750172148c461414f8fb615ec33495e7063e1e2c1b685352b910406000801f01021f6c05c8051018720ac00387670d62203c323857b28160d0c1a28ebb06121ff413e86e28173001c2b98baf1dbe04cc0908855076902061e18ca3063e001c32f87db0f4e2ecc34c87a9127208142e2401f803e020482a8001044e30b463c8b5b199605d46dc8101032e06743638da6803f020400f80010172332c0e680508173020482a801f000202e40e6805112ae1d546e58c7916b634ec6e187c10d4e33646dc8ca3153a08343ba8d6b147a369a05cc08120aa007c00080b900a2255ca6f8c2d18f22d6c0618db919b204043e18197033a35acaaf8da681870204000801f01720144651820d2b6221141989079036102e635787db0efa0444a9e89f501861c0a040c2270102071405c82270102000400f81cd0eaa255c1218211074602b40a74211a3e61bba05cc081044e02e40e2c71d198102e600082270102071410885f101721f0419088a08173517405c41cd8d6e1df4088879a838b2a741068bfd074602e638e843c8103089c00f80b901024f8409dc729190d02061138231017233243a98b1112ae17c400f80011922020465c85430276102c64f817d16ba0c2c3e1802304ea2df446584008277020411380b90462007c35780010fb62014285825901e70c945be4081844e02e4118801f00020834ad8884522920cc45be8325010102e6113823112ae007c35785f10002))))) (q (q (q (ReplayFast.packedGroup 6 0xd943cf815d0d9a3c5c94e407f91f22484466807f29e104fe2ac8d6082771f4409f40ab800200dc1bf8dbc80eb007400f882b000e04ec000801f006e36f4ad88619015500de00c803700ea0206a1e8bc480eb00dc0ce8001003e0074040801900ea372c0ca8dc301ea09bc1154075874651c438e8484806f00640ce8001003e00740408007006e1f6435781370f7a15a403a8263172e2ef45da8bcf14ca12c44d094670c922eb422d817c80eb000400f800700320074040819d006e1f643578137105601d4646914903a6372c0ca8d3b18f2369c15684b11fed074e00f8007003200740008081033a00dc41586af00ea1f6409b87bd07fe1c342b48775291a51c416c832503da0eac0e9820b042a23bc498879509f2578c2a185e5114e2fec08595150332345a10ac921119a1f0c3cc8d6906761cca105cd211a9e150c3e1931083a70eaca388d271b2a35646db84b103a507b6a388c5114fa31a462c8c6518ee150c2588be128ce1e5462e89310332238c36441d38f861cda01bc03701c7038c6164037a91a00dc0e0ca8517a100de16c81c11b9635ac6e48d3b18f200dc6d341c1a8e21c441928c731b42371c69a8d6503360eac4f182ad0f86511c523907308121a8ca81419d803e00744158007033a04ec6de419d803e001c4ec8f8b083629ac1a4419989120d7209dc1d30381026e95480cf02a902060988643148606640418081016606fc50c408181324bd40ce401d803e001c000801d01020f043298b751072199459e4081803e0004541863f047a20ac1e1813a803b007c0008a830ea20204003885f0c7e08f400c81f50c9200745eb8bfb180e30545b28c0f14e20eac10a8c2b055a12c4552873d11fa24040858925115607b439a8197271100760008019003e08f431f800710be02040fa8649041638c454182d9042a1dcca93896f01361f64357830b026e1ef41ff801c81370cf496089d701360884118824304921aa490c84b10e2234ea124cd87134e2b42121cad5134e362a118cda70e223682110cd4f1ad635946868be51ad10856000801f10be0204541876705be36f2105c65d14f907d65ba8b3c8033007c4158001003219148d9805083cf000400f8ded000d07863f384ad0189006600f882b00020064094d52d024608d41c5913f068a0fac756804505d90066094801900a2074e00f800708b620ac32887d9040a28d426540198032007c094882b000e070402841c59056001c0988aa30c86489c0e087730b4617d4215841910b107060e7832f2b990676022846e8333112c9ad40198032007c00380011506217c040812907822dd43298b3d0cca20e416f877282774b3417982f1238e39841e0829282530064acb4081975e141200cc019071e014203fc39720e901d63ec937129ba1be410a8868803b1ef45218a83010204bc2c2401980a201d4000801f1486341c30c80ab00320074393807f0ace1fdc1d587150a4a309203fc82b000e4164609831100fd02ae35880070042079c13c89030dc60d4415e87fc80ff2554035848c80eb000400f82b1150500de354856d09621f3c3e1872a803f000400f8123033207843ec813b039a00dc322807501264a8405589ab03e2085c0538017004a0d14083820b07421ef413686b70eaa39a42049449234a04a40e280a707460b64194819d27520ea43618c6918ca31bc62e85cd156501d601b8001003e07843ec813b039a066416c80750abe01fc1d181f5014e28344a9915d0d7a044638e80a598f230b419e8a2880ff048c32293871a961e3c1bb835d0896020c04891a912e2521201bc001003e07843ec813b039a066401b807f014a04440e28cca82230e8ca388441022234ec63c84db1ad6370c6e5862d054a572a088c44102220ea41c34111874651c416c9520814b1adc3b5811080ff00dc0cc8001003e07843ec813b039a51c42208123222e190c05285a3081204a403f81c482530b6463c8c2d1b4e136c6e18dcb1b1a0cf43e086a7157901fea3882d900fe54843e08daf1b3a34bc6c181291b8101fe1d486c318a231a4632812918b900de0cc8001003e07843ec813b039a51c403f83a303ea28345ef819902760b64000801f03c21f640e694710abe110403f83a3127e24940fa895322ba14e412f86bd12b223a488088cd1162056c0e089cb006e0cf44578a2880ff06642af8001003e07843ec813b039a51c422082d9222e01fc61c8be7198232ac19e891d0fa20b4a03fc0010c86007c0cc855f03c21f6409d81cd28e2110416c8123123a16f43e0893f12a6272c44a892522ba085c29c81f303da097c03f819726a225ac5b741cd824620a431f8237247a07b42c6834506ba0bcc225413b83c206640e693e103a604ec66541d38002007c0cc81e1148607349f084ff024609ec32281f528f6029c16c8a310f86272c10b869103da074c105818c83eb07d40f041cd800207845218199003e0734a388221199632e464f87c32b6232442a1875d19660b642af8b7d119a254c192893122021e543948775071e321ca838cc9266a32aa110c1e12b620882088c7d90efa044407886950e0508860cc855f105a000400f81cd28e2290c16c82211ad62f443e19456844306642af882d0002007c0f081cd28e2290c194838f048900de3e18c6918ca31dc2b6907f0cf600da0f0cdbd003e07840cc82d909fe) (q (ReplayFast.packedGroup 6 0x20ac515844b000e137c1e087d906b2022c26290bd1336153c4b684a881171f64053878712aa0f7c1db40818002006403f801f000e022c415801d002228ac26b81670fb2452426f83c11372029429d83510f7a029c3c380ab12aa020430890f0815719bc30687e6810318e430b83dd03be3ba40288080814f20ac412866d0c1a43c44aa40a5800e0d743dd8857098a4a2404884270a9e08e404384b9018901fe0008011003218e403f8a8f05de024c4149011014a048c89792a100ba09c413b88ad12fe00a425e8ee70c26105c85240a58032004403f80010c720bbc1c980211b7901fe03f8dbd0002006409180110c72243406a8345035a27746c4870c811f00040088911016236f203fc0110032007c4158a2b1b79019685e922a808f1ed43dd93ef249e364a00fc01d0002004400c8051072623b40f2866111060d6200ec011000200640d084c10ed20824415874b066a22a40d6801d0726048c52488bd04b61eac546896d250100760d0874b0412007c4dc8e2b151a019494040118002006431c808f220a19a4781801d0d02025c3be8010803b023c00c8001220a1a0400c8001011e19a463f801d014e07fc40491050af61f6c09182290c7205842648047217a28945cd823311ee01fc18b87490f7245ac0bf80ba808f0064000808f0cd231fc00e80a7220a15ec3ed820d024618e44888fcd10ae276c2e28069111207cc02384f30951023e000801d014e0064052812902760fa46de87d9011e09c413b897f005225c422a958c811f000400e80a7003218e40528129015636f43ec83e9024624443dd87b9123e211c22a84590742023c59082f5053a05ca055c0010032007405380a50276048c31c876b015604dc48880f10efa0d0c26395d50fd20ae40478b20827718e40128345035a062c6c48c40826f04a46de40ab84e209dc05541298002007405380a502460c3a055c6390ed6026c9ac40a7905604a2052c0ab014e04ec052805128960e8c50681110ab1029605580a700a204eca25855f291a0064000801d024608a406f81590c7201d419894ab014a04dc4fb80f319962f44191824481e715740b8901501c70ca407940a586620144a25948d0246038c13e809903e6085c028855f12ae28c43e180a520a2055a09bc13706160ce209dc0190002231400e41398a3e53ca071c12312223f341b78e6103120a6a053c0a7123a36f2055c001003a048c00c82371106355491e959f1221029e05380010032037c03a80aa81bf18e40d680ce81571ac43b38001003218e400e812304520564a55807f25de27d43f487ab24ee10b4371407f8f0a1e0c0624075868622ea00ec0190002007400d807f003a006c03a8001003218e43cb813b000e04e4055816702fa255ca2583871056038c3ec815501be1e1c09f81c50e3a16540ce41c59b96370c61689d51b19067638e8acd1b5e34bc2a18f8125d2158c7b4823901ca0a9423a9593271d05f600e801b00a105461388277069e260209dc0ab003a006c03a823e81bf20ac31c93ef0cde19b41e083ed065625541ef8089197a11d4ac9860d01bd04e609885a30856106448b80288157007400d8019000202ac071c0751b79006e00080190c721dac9ac90cd0726062c01380250036026e0f488170fd101d600080190c7200743b790cd1631007600c8001003a01d4334866b00fe073c04b882b254901d600e8019000201d404d80a70156059c071839300a2200c287898b0e461044137901f1f9628dc06440e38c7220ac60840a7803229a4000409b803a1f643be86b7123a1bec3be87d927de0f0441f8eb709b901d600080190c72026c00e87d90d5e290c01b9477014e255c055816700ea512c003828d078204dc185914913021ef41e882750ad218ac1ae84090216038c09d8151172e2e945de8a6f175a53e45b2833d0fa204e449b87311ec9054619282ad1fe23f0ca4f9625054e39fa09dcbcf1ad20eac2cd40e382ce29f45eb8c5916de317409c859b1eca0b5c7aa40ab9052188404585ae814f007401b805081172dd42c840378fb21df41b0401d9b7a022c01b882b0002006431c880f051a007452187670f2e01fc0a8816707a6038c0538dc715a237246c3813917960ab41928f69286e3d92053c71105062b5c10e88ff062a3d7a045cdbd000200dc00c882b0c7229d203fc7db220a19a44f84037803a00dc6de807580020e4c44380190c721c340f287db0cd229e422989ea806f00041c9801900a236f400fc7670d621c349ac84c90b0222a418c401d8032000432d8875000200641c9888306b50066000801f10560064a968123046a44fc094834325124a848c7827e8033006416c801f1056001c000801d0c8a463c84191b328f600dc03a81e7014e0e8c03f92c1070e02ac7c1815d0d4e1c7456b8db9185a022c6c640ab959a36bc6108d9d178a360c1d58b792a29022e19e813a80ff20ac328895521e208e404593f7023a1a4203ac3c103ea194c33281e0806f000400f882b003a463c6de401d8002007c00e8037003201d41bf80ab038a0b644158387027e01fc0ae817d0e3a34ea0becf830ada51c420884b10e3a06545dd900f11ce249492983972899057638e8dca80ff04fc1d180d328e22b346d78c211b3a34bc6e08dc312c2150c19e856d0962268432493710eea01fc44d89091262236c3ca829f06ce) (ReplayFast.packedGroup 6 0x462c4a282d109aa0adc17482e50dde00cc3b882571016206437e83c921a6153c286403388da056c1e480b90f0e0314063806b074a388c717803300ce3ac4725829f1c99018e09e86ee80331f64000918b22860d0400c8041089628dc12d80790ed21adc3be87bd0d0604f42c2401b800e05bc6de8063066200048c58007068213fc13a8b2f011e014486b94a10de20ecca3d8197003e006c7fe83c7014e42242a788230f8637fc703878d1ad5006e00d8b7c814f3ff484487c31c0a353c6a2864b1ab1023e00386b1011e57ba00dcccb195632cc64f8cb90ebe006a047c007084a089400f4063800250041c9800712f636f2003c0010682001c3ec808f00c6002c1a580910c4e245418a80a7015e178c3e940af80020d040318915011e029c1aa8049000e095c02894df069602443ec800b0c4e0adca508135015e059c058901f0e3a03d2057c00107920d043ec86270dde1e9c24f922d27e219241fa871d045d029e0008007011e0d043ec80630696245418a90c107260464093802912e2487c37f4091868202bc090849880171dbc13c86af001603ec45a40638002001c047825700a20d0492c80d3231609dc138914304da50041c9833329421f6403183a32582029c06a864707d202ac05880d908aa116401481110df60494063806b027e3e0c08d83a7032e024410d8ab3201e295c0e18c91038e336208dc46d02b6462c13b834128020e944be864d005504463798107074e0bac91440d987d20e4c3ec86850dfe1bf44b887890f0e050c062806b0949035632983c9078e031437787a700d62c9a031d18b04ee09c43bc85a1231609c413b8779068212640a1806302b649643ec861f08da046c406880b078e02e43c386f3018a031c03584a710e600ac07580d905f100ae8c582d105d20b941d28e2f1c4600cc1f18eb11622393c0158e4c81731bf4434937081630e8c6608d2f1b862d446d7835f0f0102ae2c4845c814f0d048d7822707f2209a047c00700020d040478915014a009e47080010682245418a87d9218216b41c98119024e25c43de90b7004e487c7e784b4814b1f6400083410d5e00643de85ad0f4a267c37184b4811f001c000918b0002450c00c804104b605b403cc34100f2435a00cc00122861f641a086af04ea1ef40b690d70de24172003c007011e00640008b17023236f43b7827912ca1b62048cb5116862cac59b899d16b1023e00083410032022e92c8dbc80ff0cdc0ea40798de22622023cbcb05062d9200cc00700020d041988019122a04acadc82ab062a01fc1d9808100f209b40234079800e00640008341122a0c54198807881032c446488cc519962f9c4e98b7c80ff0d0448a8315024e04641988051058a01e4715876702e901e68608069830e3982032cf8b1b790066198800700020d048c58dbd07de09d400c86f121b651dc028819703720ccc1d994a1004a13443d880651ffa42243e18dfd1ad2353c4f18d6a80cb0ecc13a806309d62f445ad8d3b1b4e363458689131b7101061a083a71c4e262200cc001231650c47cc826d06620d043b386b10dae102400c80410c8e203c03283b3017201a482383490556206402389f51922332c6558c9f095653e2034c3b30ece2044454953d09560aac0238c91199632aca7c8c9e80cb1d9c323880f0d62462ca1883410792205440c87bd13ea41749e9824d173e013e04f847080831d9c35886d708522d3400fc3831da500663b386b1000e00044148085003e29041c483c70e8e1e0c02083c91046006200fc00128021ac48c58275000e0d0400f87bc808f011c5e88b5b1a7630b46e48323138d011e38883291b4235945e58c011a69007e3b386b10dae207c410953d13ea0e944b49091021205fc34c401b8c9601e200cc7a70d31001e00083932182001c004c2791b79001e000839321820d04a00891504b6012471584b50d62001c54c80090f79001e0008393218250041a08915009238ac12d84b5000e1d9c2a0861b0836205440f880f13ea191c2aa86950b8e180a008c791064a55f47fd8ef309ca4002003c25b009210842a0400180020064008801b0cd219fc003804f2a5a007c023404f8002001c0918019003619a463f8011220a12f4157857b0fb618e410681ff1012013c03290bd135e25a49448091046614449d9856480cb048c4888fcd10ae4a240bf8eb4809f0064008801b0cfe00043348c7f220a12f42bd87db0c72343c04790bd13361eac03289af069e09dc00ec3311839001e00c801100360abc33f86690fb6000453c801d000e4fbc22d928c803b004400c80010036441425e867f041a0e4c476818b0e1a01a200dc0010022006403f87d90036048c114801f003a04ec950815900ba09c413b89710052054426f8a80803f048c003952d046a137c9448856803b00740008019003601fc3ec801f009e073442d80698746014451881110b79013e00080190036048c114807f0fb200449f086af08f6228c3de401f8002004400c801b00fe244405886ef0246137c42b809100d2013a00dc07f0002004400c8639003e0bbc00d839300a2062c0c884df0ddd007e03f87d90002004400c801d003e001c4158a2b09be0204225815501160d5434d8477014e176c11c81f700a22b5c38e8acc8117001c26f83c110561f6431c808b0f761ee442b92890a3e08e422189828117))) (q (ReplayFast.packedGroup 6 0x49c0c3803b07d236f48c583410fb225c44de86270cf20aec1d384bf04d61a7c404954d26e100ee01380510032001c000803b008e026c030c0ad0746257c1d9807700c1026e31b83c91052196c1e385510d2d01de38e815d1e362c343f9905080ab2f3c5738b7d17a21fcc43540478032000400385ad10b61f646de403b8032009c028803b04da011c003805500ed02061d1908904d101de1d18061076604fc38e815d0c5a34ea030c0611b5d01d600c8dbc80c3257c1d98b51198219546e040558ee60512027c3931245011e00380190076009c42d881500c100ee01380510032257c000918b021616b45fe800721820e4c0c281630746049cadc818703ae0fa46de871d164e2d446d78cc106be14f4109403799f20e4a013c019006600640038001068243048c583930232049c0f180271b7a1f647c49330804f0c540134019800e00041a0801904f209f401b90db036a1eac01d86370eda12f420f80a2807700041a08007003211ec13e8279006e436c0da89650f7a09d419c803b008e203436a88210c26503c0288529003d011e00c8279006e014400380010682436c0da827d04ea0ce457a801e807700dc00c82790002001c1a090db036a1eac23d88290cb618cc30984c31e3e049201bc001000e006423d83410ece1ac43de80370c6e46cc26088a8806f000400c827d04ea001c3b08767068211ec35887bd006e0f6c19c803b228609e413e809d0a4e2c94155826d105a0ecc19880811ffa380c7ee8e0120e2011a01dc01904f20cc4000827d04ea001c3b3834108f61ac43de809d07b60b0c19c9143079200ec1aa8b4d009e046457a404fa3e21d9c01b87610bee0e5409a89ef02ce092c077881f104227d426380c5018e3bf47b78fe120063e5c7d8902d205601dc02a81f90606452c0d1403b8002006413e8275000e0d0419c8b4d280209e413e809d04ea1d9c1a0847b0d621ef401b8761067200ec0da94bb0c9a212c027403b84fa09d43b38af4806f18d470f809b1026505a00cc0012182462c1c98119024e2594ad7801880372f3c5d68b3317490066000918b00360062017cffd01c6332a00cc0010682462c86083930232049c4b28f8b00a20ecc1988007030a058c08581870b5a0274592947703ae004418a83a7078e4aec14986e10fb251b47c4869f003211b49e1880926e21dd437a84a70a7a00bc27887f3006e038c3ca8df5260100de1d982a5054e38846e88608805f043412889fc803327dc079401186623982003c00700020d044888011006e09c415a8019079200bc32280931de222b401d95430a9e1bba01dd355078e4f52017c00700020d044888011006e00ec028801904da0f24017810b024604c48f8835502ce3dbcabe8d490a42173c2ca402f800e00041a08911002200dc00c8271056a450ca00839307d236f43ec802f074e06ac014897108aa1bfa017c3c92a862a340178105035623dc0bf8500805f1f64014897108aa1c0c3c388f7018a00bc0f5403b84e2000415a8341142e1b140d5881f0052078c20980cc806f00640008341000e004448881150067450c013c16d1b79006600080072bf220a4008834112220f2400c9083034e1cfca9f844b00a205645e28dc3064a009c0918355159a14fc7b3402790520004a008393046e122c37740198002001c31f882900220d044888019056a09c41798ef1005236f43ec82108033000400395f90c7e20a400883411222112c51b8773003204c4096805f216e38ac0f1825d217a26940ec88210d3900660008019000d00460008341000e244413c83c9002213fc08a86b1078e009c63586b10eda463c322890d0dae3bc493d881913e9009e3b684250a9e39e489a84bb018900460008341000e546c03a8033023a017c4b280110fb2009a008c0010682001ca8d8033023a259403a805f12220d54098812304f2450c1e48011022a1d9c0b48037014a54f201bc1150ece059c8f883312a8603140ba937f1ede0394abe85bf298a103a008c0010682001c488803306aa0f248f8812304f20cc4a8d8075228657e43b386d500a2435c0ef83c70f6230747fe8073229a3f5c7b387a7016e011c2df878b002100ce0008341000e244413c8033022a00dc01d953d069202968f6881f082500ee01d870b00020d04003891104f200ec41682ab04da3ff40e083af05ba22449d840798f8613e46ff403b855600041a08007122209e413687bf18fa159c38a8727075e0c8c6cf90731a6500ce00080070682244413c8019a80200ec1c9400b8232049c014400780020d0400c8915062a001c01987d900161dc41a59045012201e41aa82e5011e04643e9896d0bc5023e0b38fe1053e400a03cc0010066002c00c834b06821f6486083930232049c4b88029004f0ffc3de400b8066002c00083410032009c48a40339b7a002e00c8001068200cc3ec800b014900ce003800109fe0d0400c89150216045c00d825b096a0f84597803325820ecc03c8ccb16fa32ac6598c9f19721d7c2e68a5280f3001c08b803300020d0400c89150036096c25a83e106aa13fc496833102ce3ff48014033800e000408b80190682245400d825b044a12d200dd0c1125a0e4a00cc01b0002462c8a194010726001c1a080190ee225148228033074e4f7c3b886ef00ce0494046806b05f225040c640678f0e270a019c771208a) (q (ReplayFast.packedGroup 6 0xf2c2a7404f905216a41e683cb0ca641b4269827f008a013451f403782ce21c2015c001003e009c0348007006e01ac5928167067e4abc3ee87bd0d6e552c01582770082013c8e390d5229a4cb405980b701ca554c26681972376208c111905500da074478d404f8002552c0138069000e007c01b802b008209dc03581670dde01c44068b270ae2013a038c0012a96092c19f92af01921f743de86b72aa601c491c81b3275e22e42528b2701422d8439c857107c500ae0138001067e01a400f8007006e01acaa592af019251b413f8331007e1bbc25280a1005501c6aa98201036e0304266406b800201a40138007003e00dcaa585a9008100de19f92af28da552c89692611d3e16842cf804d08762034405827f006e011c3c486f32486129c03f80eb05f101a60138dbc809f00cc17c4047a38e435417c404180da0a5438e85d2807702cca5b4037a6e217e41e690bf0ce900ce5b093d48057092c0369375069a1c74586402780020cfc3ee87bd0d661ac495680070da609f401384490047453405b80e50045009e8e784670871008e4f0849e803f00041e28001067e0d7412d93d9003e000419f835d05d609dc12d9259151a552c0118779004e05dc078824b02ce3b5401481070206027c45c93af002605b2013c001067e022c00f4023803e000419f87dd0f7a0ae4167808a803f00041e28eaf000d00663ee8586800f0004aa58ce4800300041a080070fb6006400f83bb024645ac4888023074e06ac1e38027056a4964138890b0afa487c038803711120604338808908ea4cb49ea8dab07d1009e0008341000e006400f812322d6009c08a8069077600cc4884023800e006400f8001068245ac1dd891102461f6c12d8023056a0ba448580250afa00ec038402380320004003801f068245ac01395430776244412d81230fb6008c08a87b70afa15fc0348963151a00fc015803b91121bda015c18d11ee34241f440278c7e08ec4a74023868245ac09187db0f7a43cc6519543022a1ac454686f7046619c4aee401f800e000400c8341077624441c9801f04f2062c5288dbc803f000400c8341003e0eec488802b0726047400394eb0fb61fbc3db857d0f52008c08a89df041e36f2011c00710be006200fc0470032000400387db005604b415d85190682017c90f811d17b1006600387db00020d0400f80190af619a41dd803b074e06d4013802302f6170490f8a0280472c5c8c582710045009e1a0839327f64304a0085cb243e11da011c7db06820c144c28028803300041a08007003e00ec71383a7122a06e400b802324b24f7c00c886f12ea1bba00cc00100760eec1a0891528020e4c1d3801f1c4e001c3ed905d0f7a0f1c9ef801904ae009c2e2818d0ce2250406d8d248077007c003800106820aec01d8041162e04640058519137a54743598dbc8083000401d83412396007c15d8315000e1f6c1dd8393218209e413b85190f7a36f4859882325da1bba01dc02b003e00048c582770682496415d8007007629441a380290f6e051c8d286ee807700041a0808b003d00ae000803b2801007e00387db00020d04027802b074e007c2bd81b5008205ec3f790c0808300041a080070fb6007c2bd87bd00560e9c0da83bb0122014400c926100c20fbc4b2401f8002013c1dd8091068200ac1e38e27074e001c3ed891500824f7c82e918b07de06641fd86d3004e014400f4027837200949ef87db004e38640358670803f007c56285c4812300041a0802b078e001c3ed80910af613743de816d00e902461a08915008201a635881988057000402783bb0662001c3ed802b062a024486c80692315024618a80070122026e35b877d0f3502460008341000e1ba4162804f0fb602443db857f12c6049c1f7918b12da00fc1f484a9094a115c2db812501d20632048c001000e1f6c1a0808f8f7a01d63588dbc809f001c3ed80010682011c1dd83a707264304a008049122a03e44f785750fdd011e00387db000200ac01dc3bb072500ae1a090c12802012412d85191c561ef43f786b11761006600387db00020d0432f83c9003200ac58b80d7004e0e9c32f8ca310521f6c15f82bb006e0db490f8b7b0dda258a01bc19f0b8100ae00c80070002030c54e83410726105421a90c1280209c413b851913de04d44678a1710dd006600c8297000d006600080070792197c3ed834100320e9c013d05d27be171200cc001000e0f241a08829078e030c54e865f19460e94879940b0032009c15987a7139e049434c90db1a1205fc8604027800e00041a08ca321e6502c00387e50c7a203454e8a4107d100661c987a9009d001e00083bb00020d040038019122206bc31c92f1074e097428f898112fe16e42598d7f10361d1435684048033000401594010032009c04d8047006e00ec13b800704e225fc8a183411b7a26f40da81191cba023a015c39302b6011c1aa8019004e014404d8001007609dc003827112fe450c1a083e908da01d44de81b502120e9c3268181078e019c01580c7242500de01d804704e200640008037280202446de4037806e001a04dc0010076011c13b800704e225fc00c83410cb611944de8dbc808f00ec00c8007000243048c58393024e04641e380470ee22a3c40a8dbd12e219e415d8077a36e0bec0468336808f000400c85ad2316001c86083930232) (ReplayFast.packedGroup 6 0xcfc002803d27b201d49028033006210fc25483e880eb0bdc17a876f0086219201ec54b0fba27149ec859300631dbc1cd400580024854aa3800f0e121f743b5803d000a0bec186920527aa00c4025c6b110da1b8a01ec00f0e1200043ee91c7095e010c54c86b1006310fc2548030803f003c00c854b269a003cadc80012a8e0cc42dd80190a96042c3ee803d002e03f4ac2804b28ee007c06b860f00c72c9477480510035007ea3b85bb0146007a025c0010fba003c01e807501f500f66de8001001e006409a804b007a551c1988709002a00dc2d480a310e1009e0d8831d00a9007e2f987fb00a20e340504019801e000419f8133004e018c3fc801f004e00643208001067e003c03187f90ee2272409981210a2a25c44b38599051222fc15e9409238e0b9c730401980020cfc00780630ff2009c0998019003f0d540a040198002551c00c833f001e018c3fc81330242009c28a857512e2259c14482bd02263b84085806d0be25174130801f18c2086410f95b48033000419f800f00c61fe409981210a2a25c44b382890b2e1f7400c86fa80fb1dc48db82fb01ba01be1e5833680d3471c90282f480c7009c030c1131b79009e007813300021f7419f802700c2018c03487b700de0d544db406f80020cfc00780610ff2018c037914900d21edc45f892e80df018403180010fba1df4333406980020cfc44f946d1255018e000833f001e01843fc87dd00c61edc2ba838f229224bc14488bf06aa14c2031c0610002003c09981210a2901860138dbc8047008c8e74027801e048401395ad02ca241a013c00f0266048400087dd067e009c38f89fe804f003c09080010fba0cfc01387bd0aee1eac007812100020cfc3ee80270f7a15dc3d28015229248541b8826b125d009e548800e803f0b6482887c116a236740fd8c6e802b1eac371400f80020f14000954b001e00543b8904504960cfc1ae827104ee007c023912d24b2009c3db87dd0ef2059c1d18dbd09b201849d795b511722b240288a7d15161cec56b40618f6e040c1ba86ff243e00a2027c4a50ddd003e02780012a96007c013801500d21edc26c800f00c60144030400f80d2013c00f80270f6e005426c800f0002552c003827d27c211242f6824b0fba0cfc0428107020623c4045809f012a01f405b854d00de01b454b408b94b61ca45304085921a0052034cdbd002a009c3db807f08f6009c3db801500fe09f4027806902ce00043ee833f010a243401281070206022c04a807d016a02dc01d89e10f16134c412880b088a01bc2ee408b8eda000436b954b0496027c21294d511e201b45314085802a007ca9e91ed103246cc27a89d880d300549c8813d085e00c2027c015004e1edc00f80012a960cfc41485a9079a18f466d866300d213641e59199010a022c1f2835d146e013a045c027002a20a400083cd2a9618f466d8663003e1edc03484d90796466403180858eda154452687eb13d901a600085a9002a009c03484ff014d01fe3b686d880d30054013813d012200c200ac001067e00541ae912d24b2009c3db954b0fba01a40a8804080d3000419f8015004e022c1ae827104ee15e424c4015802a007c013808b00e20004aa5806900fe092c0b380072862112c042809f079a06da042c5bb117201440b38a9b12ae043c38e844680ff01a400a8027000216a405340698002552c00f8027011601c400a85750af206f4034801f004e022c0388085002b009c003847b0116005403f80012a96001ca18826d003e009c038947702ce2c9412585bb0f6e1f7419f85f3012e072c2c28107013e01b4055847916022b9c1568740812f007c013808b00e217cc00a807f0002552c1988007286251dc2dd8051052a11e47fe8312802b0004aa585bb003e009c04580710f6e1f742d483cd0796194c2f98015066251dc04b800704da50c405785e905b617f44e88327018a1e9c0288bfd017a02c45578a6311d62a7a05ec2db26c212a440691d5023d02c636a8ab5238203b47da868b22f24fc44588775042902bea18826d003e009c045807128ee0004aa583310b5217cc42285bb015e2ff414a891b01c63cb47008ef51f22201c0e48897110102be00f8027011601c40284097804e15dc2bc87ab277200043f0808b80020cfc04580971b7902963448000812f009c04b847b000d025e00f8027014a01fc04b80012a9651dc1988167049601444d180bd1ffa1c947d740a5a3da100c1a4407f804e15e42bb87b70f5601fa04bc0010b52009c04b80a5014f001c51b8a00814b025c00080270f6e0f34414801f2a9618ec66d8eb7014a02163b98084814b208c3a740978002552c1988027079a16a4414801f0122001c13e8097079601cc05187a700da027414a88230445028ea3b85f30ff616ec2f485fd13a20c8c79d8a890f86028614c8d68813b20a4123869880e700043ee833f243a119c0398438812f0e248f640918f6e18ec2d2807f0daa021203fc68d0db101c604b8eb7266101ae3db833f0a6237541474069866201b4a2e89490e3a06c2015c9c50081009e00f800700e200ac3b880470002009c0358007005647ac000802700d20cfc3ee87bd0d6e51b4957804f2a9609b42048167074601b409f85f1015a1d544ab844f050d01c60008027005601a419f946d000e09fc01f804d000201ae37784a9079a)))) (q (q (ReplayFast.packedGroup 6 0x1442af88a7090d00260048dbc80171f744dd898120f63212004c0030c7e1f9400087dd000657e43b3833f06ba04741e5812d22920d5c1b894a909360f9c4b287a50db5000e00083c50002000c19f801d001229445028003003a002400082d502960a241c2800b001e0b8413f400b80020cfc00e800300124ab439082fe801300740008003001e002c004936704e209dc08c86768013003c00e8001000600241448013146e213200fc6b709b2007a009c00f0012000400e828900160cfc13e833880130004001801d077e0cc41c2833f287e00240bc8c1c8017003c00e800100061f7419f802d26ce09c413c8277025604640058013006207f43f64031940e14da005c00126ce046413b82710fba0cfc4b88379001500b6000833f00060f340dd800f003a0efc3ee85bb066200b414490770516004c004812b0232049c8d4802b12ee21fc0108005216e17cc3a8880d0eda487c20395b90eea1e1c0628031006e01b40d880e3042a0c4c49884a30a7a1e5201bc5f306621e8412080ed0a7a01b40d8872919c2321c5c387c310b900c61398727066500b6007801d000600043ee833f001204ac093802b216e1e9476a921f0a5900ae19f8027a55a478a010c6af000a1b5a00ec01d1266003a00ecdbd00021f7419f8003070a0e040048179077e008400e40118ece18ba007c00105fe000a004c001067e4a6c001400792ca2602002c6d30195000e00083c5000a000419f8003000e00ac013827700120d5400787dd00222a6409a816b082a1edc7c988cf0cd203da008c289002100ae0008003000e0014004800f2206009e000802b0009004619f8a51125d003e3ee833f0d5e235454c886d04fa5402004c00500020cfc50940058012001c000833f002200141aa8415287d0016004800504ee001c0018001067e009c22d800f26da19a4305400f8006001c013845b00020014004827104ee09e404d8011001e03da013c005139a0022007c33f14a220a483689c5001d00460018007001200141388001067e2944497800100060cfc0038009000a09e413b827114a2003c33488770ddd0016004800700060014008844b1d9e002400180070022001400083bf004e00dc04d80510baa1c7403d40278022000c003809b17820024a02844b000a00041df83cd036e3c8c013401180020cfc0048007086e000a002c0010fba0cfc46a857323c604cc00240098012001c00186ef08b63c1400880010006001c016954719ca002404d8031007a1bba018d547242a230c19f83cb01a2460c467851900860bec17a880d00ae4f5441a402d814a000c000833f005a4db43349215230642ca016c02d0f6e000c003800901360294008854b059a0004aa38031009600f622d80f680630004aa3800700060cfc4678509242900b605280010fba001c00195472886012a008c0010006001c19f936f0d76294449780a48013000c000833f000e235435787dd014a21b4a804007801224cc0088009000e152c9a640118012000c000833f26de09949a64009807a00246de80110082152c016803d0002551c3ee876f009a01249ec8030809b1dbc2a593d9073501262a593d900e90106030803d8022000c00087dd067e00f41aa8381029a10542b987ee807b000c0168041007a36f2020cbb71016053a01ec02d0022010400083bf0006012401e804b86624dac73040498cbe11a404e404180020044001833f15224dba01ec64f0be651dc028810100f500b60088dbd000600043ee802d0095003e014800f04a900460088dbc806f02ec00cc373225900460038001000600445c080ba80230004003800315261bac007ce33079a06ea002c04d1bd1000e00083c5001e00043ee833f0032000c002804906aa2a640b584150d5e50fc1e683cb00260044377854f094d004638480c9009d00160018019001e00043ee833f2a8e0014008828b006e4d7c01e877100ed00f600087dd001e00640018005007a0cfc01b95470216010402a816717820cc42dd805112ae006c087858304de038c7e44041800216a40078001079a4a4c002833f0fba00640018037007a2f04008935f2a8e009a01ec76d008100de38486b70eae4f3a008c0050002551c001800f0032152c0b693d900fa000400780190a96000c002816d27b2551c198801102ce00dc8e3936b1dd24f841d18bc1007a015602880ac807b014402a40118006000400783cd000a41143b68751252618f41e588290032152c0b693d92a8e009c32d85b10002003caa381830021009e1d1833100a20c6c013402b86e24852002c001067e453c002401f8d6e01c43de40058002551c001800f0032042c3ee8005005600f40b38b2500c63b8400f805112ae09a42c183290101018e3b780418d5e21b436e403d8002006401580052a8e000c4e295b1008100ae0b68002803f17442f840058002551c001800f0032152c085833f0b760cc4adc90ed02da51dc002816700c5001638489c5216e4ab401540038032003c00087dd067e00140248355026a105407e8002800b003c00c854b0002551c002801f1b7a063c9ec807c80630bec046806e803f003c00c854b269a0004aa38331000a003c00c801f006200dc6de864f26d500c63ee833f0fbe41143b68592803f0014000800f00321c243ee833f0eae42dc04740058002007c90a9547001e00642a587090fba) (q (ReplayFast.packedGroup 6 0x11c0198b268027519423a81072342004a00ec001000e09c413b827900121f7419f89710052006e0e583e88033001c006827104ee000c098864314b1003600080070012000c89987dd067e0d5c494835d023a04b429d89bd01960f942c28513243e00341b893e8801b1df4acc80690fd9001e001800d01be001c00bc0030012000419f83b926da19a409680192165001e00180012266003406f8009067e001c00b801b025a0d54226401b8002000c899833f0fba0034007800b002e002406f83bf0c72001c51b80c90dde04e40d483f100362e6c01a824e80370004001800d0012037c003801b0f5a19da00dc77d0ee620649ac401780020cfc001800d0012037c1ae812d0a76005c33b40078fba0cfca8d92ad0d5e001c23d8017917e26b43d6400f9252290c42d400d801e003400ac001077e002400191330fba0cfc00b811d0afe009c672400d8002002419f800f14a2000c006801b0a76017c144801105120cfc52887dd0f560b2c45f8f85002a452200dc00b00020efc004833f001e2944001800d226644b4672801b15260324405865127ee132c102801d1652010c1e58371018a1e6c4b8804503d603a400f401d8012003c00083bf000644cc6728a93067e29449fb800d01921e2400e804503d6081c49a803f0012007e2e186ee803b00240078001077e000c8998ce5152625c48d48011a9fa1bba007c001067e000c0068009001e0474096853b137a15a41f2858500020cfc3ee921f00123b54001800d023a032c203810b00020efc198800b067e000c006913302ce341c004877d2b3217cca3b80510abe00bc453833b1fe1003e00083bf0016002400191330fba339400880170056041c067880b001e1f74412803b079a02646b6400f800244b41b880090f0e000419f87dd077e000c8998ce508961abc00b812f0056041c067880b003a51dc2f981030ad200340058167079a19d400f93611f5a1024b03806d0abe003a00fc02509a20cc486e855d290600e4028802e802300041df80032266339419f87dd001a002c004801b1016004451b80c90b0a1bbc8f1899b008a004c412803b079a093c75640138de61292008c00300020efc8998ce50036203419f87dd001a0084004400d8262190c4948a430896006a005c001078a000c005882920da0024329800107960f3411688391aaa1e9c2d7400b801a0024329800107960f3400180110016112c00981bf0aa21642005c001000657e4004833f06ae0d7408e812d003e25c4005401f8002000c1e6833f06ba0474004800d0022194c1e593f7002743d40624011abf200440098772802357e419f89290ee60f2c3ee86b70efa007c3de8ca313760f94163400d8012000cafc863f000244cc3ee833f2a36290c357876f09fe04bc01182750daa00dc1aa833913e61dbc32983cb079a20dc00886af140e0032011c0032bf21d9c00087dd0ede452427f833f2a360024357812f06ae0d7445f81490006000419f95f90fba1dbc00486af09fe546c09786530796004641485af27ee08b40a98692801300041e28dbd000600240009133007a008c001918f0002002413c83bf09fe19143ee801104da44cc19f804b079a00b4a32810701fe06b43de86d30a2e076c024404b921a008a021d1c72aea17fa011c0231b7901060df94648047002400080032266008c01ec11d06aa09d413c87dd067e2a4c3f7883704a600f2011c001001209e41df80410022000c521833f2a3609b48998043101a187431c804b0046439c719814d032e0774024914d01ca0134028855e809b17cca3b833100a200bc03c9089073a4ccc5be404980a20cc4017815f15a229bc53e8ad700a62b52011c001000644cc3ee8a430082010c4058639101a012c024802500220cfca8d802300e501260018001001209e41df87dd14860cfca8d801122661b4c90e87bd21ce041c1e5804903d6471c04c959f118d012e0008003001209d43ee833f2a3625944b686d680933c4c50a404380060004004827904ea1f7419f951b027200dc08380ff0f7a1b444078043103642ca021c00900020cfc3ee80032a3609e413a80370272041c3de86d3077e010489981a507e2009452180230aba064a020c00904ea09e400180010fba0cfca8d91330c7e57e41e686d10f7a04bc01b83550fca00f602d806a806f001c00d401180020f14008403581d212a2018c64523661da4aa5801322661f7419f80312542024c04181f1034a041c12787bd2962039c074848f00b100c632287690896020c022881909dd00b68e39575006900460018001001200446de401d8f7a0e243a6401b8272020c02285b48023004c89987dd067e546c13c82750d620efc00889810f7a009408e810721da0f34a3286450691004e89987dd067e18fcafc873f0ed61d9c2258013025a0d548d487e52791004e1e6863f105204e49fb865b13761e144c9400980020f146de800909c6000a007d44b25fe2abc27c8d59193e384ca2040099b7a0004aa3833100120194001833f06ba04b408e810b12520d5c89987dd001e0f9c4b285690af601fc0b3947700a2157c4ab944b0036160c45380e3155e3564a278c9e801f0004001833f06ba04b408e896500ca00040048003067e24a4899807f001e01440ca87110335003e0018001067e24a40048d0700ca51dc3ee87bd0ad217ccaa3835d0216) (ReplayFast.packedGroup 4 0x1600083bf0006001c322800b22663394002844b001b0f34020400580060004899800b000e19141df8ce5066200243ee833f14864ab49f0827508920014012810720c607c4a328f1312b602fc160854d0592394c036802f06d62e1a002d3e10eda290c3229133067e01043d580051d723b542834007801a001c0018013023a005c00080090006001c0068013023a04b433b853b04e20cfc14482bd0c721f7409895b11dc222fc15589bd0b02062c2b4810b00160efc89981670032471c90290ad03de0bf43068809104a1dd4036895728960e1c09f86c9114e239c36183a9124a3f9466040198002000c899800b000e003400981310012047409695b102ce1bbc33b827105120efc593803310e1004e00083bf0012000c89987dd225a33940a8827712e21adc3cb400d801a002400180130a76000400395b1067e294402f82890021004e000833f00060024003800d077e56c4528913319ca09dc13880290afe05348d283e8801b001c004800100061f7419f800d04f209c4009853b0036017a009c00b0002000c8998019000e003413b8279077e0024896801d0dde004c1b883cd0172019c405802d01c22c9c0748474802744b4138827704f20efc899833f0f0e1e243be9599002602cc8a680e0802709e48d78277018a0224009880d265a))) (q (q (ReplayFast.packedGroup 3 0x1400a8001067e0efc00180070c8a002c899912d001a4db433483732165001600380090002000c89987dd067e0014007811d025a14ec33b89bd05124f241aa8a2d135a11cc8a4400f80020efc00380032266339400791c723aa1a42007c001225a0dc4000800322660cfc3ee8005001e002c0b383bf066201b40178e8505423f72002c003000e0004004833f000a0474098812d137a0f94009890d04fd004e000800900060014098833f023a04b44de90b71daa1f7429d80cb000e44cc1ab8013238e477407280868027000c0038005023a04b4098800900020cfc4de87dd0a76004c85b921f01961fb2009c76d1169) (ReplayFast.packedGroup 2 0x191402e836307e607bc18693d52446016430887a48017001c001800501261dc400083bf0c8a002c89987dd067e339492c92a103e209c4101824f016a02a40739011020e4d540189644800b000c0008009067e00145288015001a04b429d805f137a0a240078a930021003e0008009051228b44d6879a801b)) (q (ReplayFast.packedGroup 1 0x191400480010fba0cfc1df80050126002c08e812d137a003c02e836307e600340f7830d066e0ee42d9400f823a0cfc138805f12da3b54773400d8126) (ReplayFast.packedGroup 0 0x270a00041e28003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41355 : (runProg 6 (evenMask 217) (s41355,get4 s41355 0) p41355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h28 h52 h64 h69 h84 h90 h94 h95 h108 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u31 := (R u95 Z1553 95)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s41355 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u62 Z3191 62),(R Z7692 u28 28),(R u1 Z4 1)⟩,⟨(R u7 Z723 7),Z4518,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),Z5466,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2320,(R Z6517 u108 108),Z2320,Z2320⟩⟩,⟨⟨Z267,Z3456,Z267,Z267⟩,⟨Z917,Z4828,Z917,Z917⟩,⟨(R u52 Z1828 52),Z5590,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2475 u64 64),(R Z6829 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z3741,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1132 7),Z4977,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1966,Z5703,Z1966,Z1966⟩,⟨(R Z2664 u116 116),(R Z7012 u108 108),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z580,Z4062,Z580,Z580⟩,⟨Z1391,Z5251,Z1391,Z1391⟩,⟨(R u121 Z2126 121),(R Z5804 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2864,(R Z7283 u108 108),Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 (R u95 Z3256 95) 127),(R Z7749 u28 28),(R u65 Z27 65)⟩,⟨Z777,Z4603,Z777,Z777⟩,⟨Z1746,Z5497,Z1746,Z1746⟩,⟨(R u62 Z2354 62),Z6717,(R u62 Z2354 62),(R u62 Z2354 62)⟩⟩,⟨⟨(R u7 Z305 7),Z3589,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u52 (R u20 Z980 20) 52),Z4859,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R Z1866 u108 108),Z5617,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2506 u108 108),(R Z6870 u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u90 Z476 90),Z3803,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1182,Z5003,Z1182,Z1182⟩,⟨(R u7 Z1993 7),Z5730,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u52 (R u20 Z2681 20) 52),Z7071,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩⟩,⟨⟨Z621,Z4235,Z621,Z621⟩,⟨(R Z1473 u31 31),Z5273,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5830,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u57 Z2940 57),Z7400,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3351,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z802,Z4675,Z802,Z802⟩,⟨Z1764,Z5524,Z1764,Z1764⟩,⟨(R u126 Z2391 126),(R Z6754 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 Z331 71),Z3644,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1062,Z4883,Z1062,Z1062⟩,⟨Z1905,Z5641,Z1905,Z1905⟩,⟨Z2556,Z6896,Z2556,Z2556⟩⟩,⟨⟨Z519,Z3854,Z519,Z519⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5033 u120 120),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2042,Z5756,Z2042,Z2042⟩,⟨Z2758,(R Z7178 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z652,Z4362,Z652,Z652⟩,⟨(R u127 (R u95 Z1588 95) 127),Z5299,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R Z2236 u108 108),Z5858,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7497 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3422,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z849 65),(R Z4748 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1808,Z5562,Z1808,Z1808⟩,⟨Z2434,Z6793,Z2434,Z2434⟩⟩,⟨⟨(R u71 Z365 71),Z3707,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1101,Z4927,Z1101,Z1101⟩,⟨Z1934,Z5670,Z1934,Z1934⟩,⟨Z2613,(R Z6928 u108 108),Z2613,Z2613⟩⟩,⟨⟨Z550,Z3881,Z550,Z550⟩,⟨Z1341,Z5214,Z1341,Z1341⟩,⟨(R Z2079 u120 120),Z5777,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 Z2789 62),Z7224,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z687,Z4454,Z687,Z687⟩,⟨(R u95 Z1640 95),Z5435,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2253,Z6209,Z2253,Z2253⟩,⟨(R u121 Z3059 121),(R (R Z7593 u28 28) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u126 Z3201 126),(R Z7708 u108 108),(R u1 Z12 1)⟩,⟨(R u71 Z740 71),Z4538,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1712,Z5473,Z1712,Z1712⟩,⟨Z2330,(R (R Z6553 u28 28) u108 108),Z2330,Z2330⟩⟩,⟨⟨Z287,Z3503,Z287,Z287⟩,⟨Z958,(R Z4835 u120 120),Z958,Z958⟩,⟨(R u52 Z1832 52),Z5598,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2482,(R Z6841 u28 28),Z2482,Z2482⟩⟩,⟨⟨Z436,Z3759,Z436,Z436⟩,⟨(R u7 Z1145 7),Z4983,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1972,Z5713,Z1972,Z1972⟩,⟨(R u52 Z2669 52),(R Z7027 u108 108),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z589,Z4086,Z589,Z589⟩,⟨Z1426,Z5258,Z1426,Z1426⟩,⟨Z2145,(R Z5811 u120 120),Z2145,Z2145⟩,⟨(R u127 Z2869 127),(R Z7297 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u127 (R u126 Z3293 126) 127),(R (R Z7759 u28 28) u108 108),(R (R u65 Z34 65) u69 69)⟩,⟨Z785,Z4631,Z785,Z785⟩,⟨Z1752,(R Z5503 u120 120),Z1752,Z1752⟩,⟨(R u62 Z2362 62),Z6724,(R u62 Z2362 62),(R u62 Z2362 62)⟩⟩,⟨⟨(R u7 Z314 7),Z3595,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u52 (R u20 Z989 20) 52),Z4863,(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5622 u120 120),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u57 Z2518 57),(R Z6880 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z481,Z3809,Z481,Z481⟩,⟨(R u20 Z1200 20),(R Z5009 u120 120),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u71 Z2007 71),Z5738,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u52 (R u20 Z2685 20) 52),(R Z7114 u108 108),(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩⟩,⟨⟨Z629,Z4314,Z629,Z629⟩,⟨(R u62 Z1504 62),Z5279,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2194,Z5838,Z2194,Z2194⟩,⟨(R u57 Z2945 57),(R Z7419 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3372,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z806,(R Z4698 u120 120),Z806,Z806⟩,⟨Z1787,(R Z5529 u120 120),Z1787,Z1787⟩,⟨Z2401,Z6764,Z2401,Z2401⟩⟩,⟨⟨(R u7 Z335 7),Z3663,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1072 u69 69),Z4890,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1914,Z5648,Z1914,Z1914⟩,⟨(R u52 Z2572 52),Z6901,(R u52 Z2572 52),(R u52 Z2572 52)⟩⟩,⟨⟨Z526,Z3861,Z526,Z526⟩,⟨(R u121 Z1277 121),(R Z5039 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2053,Z5762,Z2053,Z2053⟩,⟨(R Z2767 u125 125),(R Z7192 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z657,Z4398,Z657,Z657⟩,⟨(R u127 (R u95 Z1595 95) 127),(R Z5304 u120 120),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R Z2240 u108 108),(R Z5866 u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u57 Z3021 57),(R Z7518 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨Z182,Z3428,Z182,Z182⟩,⟨(R u65 Z856 65),Z4777,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1816,Z5570,Z1816,Z1816⟩,⟨(R u127 Z2439 127),Z6799,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u71 Z369 71),Z3713,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1108,Z4954,Z1108,Z1108⟩,⟨Z1948,Z5678,Z1948,Z1948⟩,⟨Z2629,(R Z6955 u108 108),Z2629,Z2629⟩⟩,⟨⟨Z557,Z3994,Z557,Z557⟩,⟨(R (R Z1364 u28 28) u31 31),Z5223,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2083,Z5784,Z2083,Z2083⟩,⟨(R u126 Z2806 126),(R Z7244 u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z696,Z4474,Z696,Z696⟩,⟨Z1651,Z5443,Z1651,Z1651⟩,⟨Z2257,Z6271,Z2257,Z2257⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z7619 u108 108),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u127 Z3242 127),Z7718,(R u1 Z17 1)⟩,⟨(R u95 (R u71 Z748 71) 95),Z4558,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1729,Z5484,Z1729,Z1729⟩,⟨Z2339,(R Z6659 u108 108),Z2339,Z2339⟩⟩,⟨⟨Z291,Z3528,Z291,Z291⟩,⟨(R Z967 u84 84),Z4841,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1836,Z5606,Z1836,Z1836⟩,⟨Z2490,(R Z6847 u28 28),Z2490,Z2490⟩⟩,⟨⟨Z458,Z3763,Z458,Z458⟩,⟨(R u95 (R u71 Z1163 71) 95),Z4989,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z1976,Z5718,Z1976,Z1976⟩,⟨(R u52 (R u20 Z2673 20) 52),(R Z7043 u28 28),(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4110 u120 120),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1439,Z5263,Z1439,Z1439⟩,⟨Z2160,Z5819,Z2160,Z2160⟩,⟨Z2888,(R Z7349 u108 108),Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u126 Z3306 126),(R Z7799 u108 108),(R u1 Z39 1)⟩,⟨Z791,(R Z4639 u120 120),Z791,Z791⟩,⟨Z1756,Z5511,Z1756,Z1756⟩,⟨(R u62 Z2368 62),Z6737,(R u62 Z2368 62),(R u62 Z2368 62)⟩⟩,⟨⟨(R u71 Z319 71),Z3615,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1041,Z4868,Z1041,Z1041⟩,⟨Z1879,(R Z5629 u120 120),Z1879,Z1879⟩,⟨(R u121 Z2538 121),Z6887,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u90 Z485 90),Z3827,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5015,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u71 Z2016 71),Z5743,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2738,Z7153,Z2738,Z2738⟩⟩,⟨⟨Z637,Z4334,Z637,Z637⟩,⟨(R u62 Z1516 62),Z5288,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2212,(R Z5844 u120 120),Z2212,Z2212⟩,⟨(R u121 Z2955 121),(R (R Z7449 u28 28) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨Z88,Z3384,Z88,Z88⟩,⟨Z810,(R Z4710 u120 120),Z810,Z810⟩,⟨Z1791,Z5540,Z1791,Z1791⟩,⟨(R Z2425 u63 63),Z6774,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u7 Z341 7),Z3675,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1076,Z4896,Z1076,Z1076⟩,⟨(R Z1922 u69 69),Z5656,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2593,Z6909,Z2593,Z2593⟩⟩,⟨⟨Z540,Z3868,Z540,Z540⟩,⟨(R u90 Z1317 90),Z5045,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2058,Z5768,Z2058,Z2058⟩,⟨Z2772,Z7204,Z2772,Z2772⟩⟩,⟨⟨Z675,Z4422,Z675,Z675⟩,⟨Z1606,(R Z5310 u120 120),Z1606,Z1606⟩,⟨Z2245,Z5985,Z2245,Z2245⟩,⟨(R u57 Z3034 57),(R Z7557 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3439,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u90 Z895 90),Z4803,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1820,(R Z5578 u120 120),Z1820,Z1820⟩,⟨(R u127 Z2444 127),Z6811,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u1 Z389 1),Z3719,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1118,Z4964,Z1118,Z1118⟩,⟨Z1952,(R Z5690 u120 120),Z1952,Z1952⟩,⟨Z2655,(R Z6978 u108 108),Z2655,Z2655⟩⟩,⟨⟨(R Z570 u28 28),Z4014,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u95 Z1372 95),Z5235,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u57 Z2099 57),(R Z5793 u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z2818 126),(R Z7254 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z703 u94 94),Z4490,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1666 1),Z5450,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2261,(R Z6333 u108 108),Z2261,Z2261⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z7639 u108 108),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 (R u95 Z3246 95) 127),(R Z7729 u108 108),(R u65 Z22 65)⟩,⟨Z770,(R Z4578 u120 120),Z770,Z770⟩,⟨Z1740,(R Z5491 u120 120),Z1740,Z1740⟩,⟨(R Z2346 u125 125),Z6713,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R Z296 u69 69),Z3572,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u20 Z973 20),Z4849,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1848,Z5611,Z1848,Z1848⟩,⟨(R Z2502 u108 108),Z6863,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u90 Z469 90),Z3778,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u71 Z1171 71),Z4995,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1986 7),Z5725,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u52 Z2677 52),Z7055,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z602,Z4214,Z602,Z602⟩,⟨(R Z1469 u31 31),Z5268,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2171,Z5824,Z2171,Z2171⟩,⟨(R u57 Z2935 57),Z7370,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3335,(R Z7823 u108 108),(R u1 Z45 1)⟩,⟨Z798,Z4655,Z798,Z798⟩,⟨Z1760,Z5519,Z1760,Z1760⟩,⟨(R u126 Z2384 126),(R Z6744 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u71 Z327 71),Z3620,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1053,Z4874,Z1053,Z1053⟩,⟨Z1899,Z5636,Z1899,Z1899⟩,⟨(R u121 Z2547 121),(R Z6891 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z503,Z3835,Z503,Z503⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5026 u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u71 Z2022 71),Z5748,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2744,(R Z7163 u108 108),Z2744,Z2744⟩⟩,⟨⟨(R Z647 u69 69),Z4350,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u95 Z1582 95),Z5294,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2232,(R Z5850 u120 120),Z2232,Z2232⟩,⟨(R u121 Z2962 121),(R Z7479 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3390,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z840 65),(R Z4722 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1797,Z5549,Z1797,Z1797⟩,⟨Z2429,Z6782,Z2429,Z2429⟩⟩,⟨⟨(R u71 Z361 71),Z3690,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1082,Z4923,Z1082,Z1082⟩,⟨Z1927,Z5663,Z1927,Z1927⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6913 u108 108),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨Z545,Z3876,Z545,Z545⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5052,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2071,Z5772,Z2071,Z2071⟩,⟨(R u62 Z2781 62),(R Z7217 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z679,Z4442,Z679,Z679⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5431,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨Z2249,Z6111,Z2249,Z2249⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7581,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3451,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u90 Z908 90),Z4814,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u52 Z1824 52),(R Z5584 u120 120),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2459,Z6818,Z2459,Z2459⟩⟩,⟨⟨(R u65 Z418 65),Z3735,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1126 u94 94),Z4969,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1961,Z5696,Z1961,Z1961⟩,⟨(R Z2660 u116 116),(R Z6995 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z574,Z4030,Z574,Z574⟩,⟨(R u95 Z1378 95),Z5243,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u121 Z2119 121),(R Z5799 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2850 u63 63),Z7267,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4502 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),(R Z5461 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2310,(R Z6493 u28 28),Z2310,Z2310⟩,⟨(R u62 Z3181 62),(R Z7678 u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u62 Z3192 62),(R (R Z7693 u28 28) u108 108),(R u1 Z5 1)⟩,⟨(R u71 Z733 71),Z4530,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),Z5467,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2321,(R Z6519 u108 108),Z2321,Z2321⟩⟩,⟨⟨Z268,Z3458,Z268,Z268⟩,⟨(R u20 Z926 20),Z4829,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1829,Z5591,Z1829,Z1829⟩,⟨(R Z2477 u64 64),Z6832,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z3756,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1135 7),Z4979,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1968,(R Z5705 u120 120),Z1968,Z1968⟩,⟨Z2665,(R Z7018 u108 108),Z2665,Z2665⟩⟩,⟨⟨Z583,Z4066,Z583,Z583⟩,⟨(R u90 Z1421 90),Z5254,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u121 Z2128 121),Z5805,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 Z2865 127),(R Z7287 u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 (R u95 Z3257 95) 127),(R (R Z7750 u28 28) u108 108),(R u65 Z31 65)⟩,⟨Z779,(R Z4610 u120 120),Z779,Z779⟩,⟨Z1749,Z5499,Z1749,Z1749⟩,⟨(R u62 Z2356 62),Z6718,(R u62 Z2356 62),(R u62 Z2356 62)⟩⟩,⟨⟨(R u7 Z306 7),Z3591,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u20 Z982 20),Z4860,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1867 u116 116),Z5618,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2507,(R Z6874 u108 108),Z2507,Z2507⟩⟩,⟨⟨(R u90 Z478 90),Z3805,(R u90 Z478 90),(R u90 Z478 90)⟩,⟨(R u20 Z1193 20),Z5004,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u7 Z1995 7),Z5732,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u52 (R u20 Z2682 20) 52),(R Z7072 u28 28),(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩⟩,⟨⟨Z625,Z4238,Z625,Z625⟩,⟨(R u95 Z1484 95),(R Z5274 u120 120),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R Z2187 u122 122),(R Z5832 u120 120),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2941 57),(R Z7407 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3353,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z803,(R Z4682 u120 120),Z803,Z803⟩,⟨Z1765,Z5525,Z1765,Z1765⟩,⟨(R u126 Z2393 126),Z6757,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u71 Z332 71),Z3645,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1064,Z4884,Z1064,Z1064⟩,⟨Z1908,(R Z5644 u120 120),Z1908,Z1908⟩,⟨Z2560,(R Z6897 u108 108),Z2560,Z2560⟩⟩,⟨⟨Z520,Z3858,Z520,Z520⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5034,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2044,(R Z5758 u120 120),Z2044,Z2044⟩,⟨Z2761,Z7182,Z2761,Z2761⟩⟩,⟨⟨Z653,Z4378,Z653,Z653⟩,⟨(R u127 (R u95 Z1589 95) 127),(R Z5300 u120 120),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R Z2237 u108 108),(R Z5860 u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7508 u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩,⟨⟨⟨Z141,Z3424,Z141,Z141⟩,⟨(R u65 Z851 65),Z4749,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1813,(R Z5563 u120 120),Z1813,Z1813⟩,⟨(R u127 Z2435 127),Z6794,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u71 Z366 71),Z3708,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1102,Z4929,Z1102,Z1102⟩,⟨Z1936,Z5672,Z1936,Z1936⟩,⟨(R u52 Z2619 52),Z6933,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨Z551,Z3955,Z551,Z551⟩,⟨Z1355,(R Z5219 u120 120),Z1355,Z1355⟩,⟨(R Z2080 u120 120),(R Z5780 u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 Z2790 62),Z7227,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z689,(R Z4458 u120 120),Z689,Z689⟩,⟨(R u95 Z1642 95),Z5439,(R u95 Z1642 95),(R u95 Z1642 95)⟩,⟨Z2254,(R Z6217 u108 108),Z2254,Z2254⟩,⟨(R u121 Z3060 121),(R Z7596 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u126 Z3202 126),Z7713,(R u1 Z13 1)⟩,⟨(R u71 Z742 71),(R Z4542 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1723,Z5476,Z1723,Z1723⟩,⟨Z2332,(R (R Z6555 u28 28) u108 108),Z2332,Z2332⟩⟩,⟨⟨Z288,Z3505,Z288,Z288⟩,⟨Z961,Z4836,Z961,Z961⟩,⟨Z1833,Z5600,Z1833,Z1833⟩,⟨Z2484,(R Z6842 u28 28),Z2484,Z2484⟩⟩,⟨⟨Z440,Z3760,Z440,Z440⟩,⟨(R u7 Z1148 7),Z4985,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1973,(R Z5714 u120 120),Z1973,Z1973⟩,⟨(R u52 (R u20 Z2670 20) 52),Z7040,(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩⟩,⟨⟨Z593,Z4090,Z593,Z593⟩,⟨(R u90 Z1432 90),Z5259,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2151,Z5812,Z2151,Z2151⟩,⟨(R Z2874 u120 120),(R Z7303 u108 108),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 (R u126 Z3294 126) 127),(R (R Z7763 u28 28) u108 108),(R u1 Z36 1)⟩,⟨Z787,Z4634,Z787,Z787⟩,⟨Z1753,Z5504,Z1753,Z1753⟩,⟨(R u62 Z2364 62),(R Z6727 u108 108),(R u62 Z2364 62),(R u62 Z2364 62)⟩⟩,⟨⟨(R u7 Z315 7),Z3596,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1023,Z4864,Z1023,Z1023⟩,⟨Z1871,Z5623,Z1871,Z1871⟩,⟨(R u57 Z2521 57),Z6884,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u90 Z482 90),Z3823,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1210,Z5010,Z1210,Z1210⟩,⟨(R u71 Z2010 71),Z5739,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u52 (R u20 Z2686 20) 52),Z7121,(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩⟩,⟨⟨Z631,Z4322,Z631,Z631⟩,⟨(R u62 Z1509 62),(R Z5282 u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2196,Z5839,Z2196,Z2196⟩,⟨(R u57 Z2946 57),(R Z7434 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3373,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z807,(R Z4699 u120 120),Z807,Z807⟩,⟨Z1788,Z5530,Z1788,Z1788⟩,⟨Z2402,Z6766,Z2402,Z2402⟩⟩,⟨⟨(R u7 Z336 7),Z3670,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1073 u69 69),(R Z4891 u120 120),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R Z1919 u69 69),(R Z5650 u120 120),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u52 Z2576 52),Z6903,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z529,Z3863,Z529,Z529⟩,⟨(R u121 Z1279 121),Z5040,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2055,Z5764,Z2055,Z2055⟩,⟨(R Z2769 u125 125),(R Z7198 u108 108),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z658,Z4403,Z658,Z658⟩,⟨(R u127 (R u95 Z1597 95) 127),Z5305,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨Z2241,(R Z5869 u120 120),Z2241,Z2241⟩,⟨(R u57 Z3022 57),(R (R Z7527 u28 28) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨Z185,Z3430,Z185,Z185⟩,⟨Z859,Z4780,Z859,Z859⟩,⟨Z1817,Z5572,Z1817,Z1817⟩,⟨Z2440,(R Z6802 u108 108),Z2440,Z2440⟩⟩,⟨⟨(R u71 Z370 71),Z3715,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1109,Z4955,Z1109,Z1109⟩,⟨Z1949,(R Z5684 u120 120),Z1949,Z1949⟩,⟨Z2632,Z6960,Z2632,Z2632⟩⟩,⟨⟨Z561,Z4002,Z561,Z561⟩,⟨(R Z1365 u28 28),Z5227,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2086 57),(R Z5786 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2807 126),(R Z7250 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z699 u94 94),Z4478,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1658 u94 94),Z5444,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2258,Z6295,Z2258,Z2258⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7623 u108 108),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3243 127),(R Z7719 u108 108),(R u1 Z18 1)⟩,⟨(R u71 Z749 71),Z4562,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1730,(R Z5485 u120 120),Z1730,Z1730⟩,⟨(R Z2342 u125 125),(R Z6673 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨Z293,Z3530,Z293,Z293⟩,⟨(R Z968 u84 84),Z4842,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u52 Z1837 52),Z5608,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2495,Z6856,Z2495,Z2495⟩⟩,⟨⟨(R Z461 u26 26),Z3764,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u71 Z1165 71),Z4991,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1977,Z5720,Z1977,Z1977⟩,⟨(R u52 Z2674 52),Z7047,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R Z597 u108 108),Z4114,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1445 u84 84),Z5264,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2161,(R Z5820 u120 120),Z2161,Z2161⟩,⟨(R u52 Z2897 52),(R Z7356 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3317,Z7800,(R u1 Z40 1)⟩,⟨Z795,Z4642,Z795,Z795⟩,⟨Z1757,Z5512,Z1757,Z1757⟩,⟨(R u126 Z2377 126),(R Z6738 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u71 Z320 71),Z3616,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1046,Z4869,Z1046,Z1046⟩,⟨Z1894,Z5630,Z1894,Z1894⟩,⟨(R u121 Z2541 121),Z6888,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u90 Z486 90),Z3829,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5016,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u71 Z2018 71),(R Z5744 u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2740,(R Z7154 u108 108),Z2740,Z2740⟩⟩,⟨⟨Z638,Z4338,Z638,Z638⟩,⟨(R u62 Z1520 62),(R Z5289 u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2213,Z5845,Z2213,Z2213⟩,⟨(R u121 Z2956 121),(R Z7464 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3385,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z814 1),Z4713,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1793,Z5544,Z1793,Z1793⟩,⟨(R Z2426 u63 63),(R Z6775 u108 108),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u7 Z342 7),Z3677,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1077,(R Z4898 u120 120),Z1077,Z1077⟩,⟨(R Z1923 u69 69),Z5657,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2596,Z6910,Z2596,Z2596⟩⟩,⟨⟨Z541,Z3873,Z541,Z541⟩,⟨(R u90 Z1322 90),(R Z5048 u120 120),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2061,Z5769,Z2061,Z2061⟩,⟨(R u62 Z2774 62),(R Z7205 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z676,Z4430,Z676,Z676⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5423,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2246,(R Z6015 u108 108),Z2246,Z2246⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7568 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3443,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z897,Z4804,Z897,Z897⟩,⟨(R u52 Z1821 52),Z5579,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u127 Z2446 127),Z6813,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u1 Z392 1),Z3722,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1121,Z4966,Z1121,Z1121⟩,⟨Z1954,Z5691,Z1954,Z1954⟩,⟨Z2656,(R Z6982 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R Z571 u28 28),Z4018,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u95 Z1373 95),Z5236,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u121 Z2112 121),Z5794,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2821 u120 120),(R Z7256 u28 28),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R Z704 u94 94),Z4494,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u1 Z1672 1),(R Z5451 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2262,(R Z6335 u108 108),Z2262,Z2262⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7648 u28 28) u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 (R u95 Z3247 95) 127),(R Z7742 u28 28),(R u65 Z23 65)⟩,⟨Z771,Z4582,Z771,Z771⟩,⟨Z1741,Z5492,Z1741,Z1741⟩,⟨(R Z2347 u125 125),Z6714,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R Z297 u69 69),Z3574,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u52 (R u20 Z974 20) 52),Z4855,(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1851,Z5613,Z1851,Z1851⟩,⟨(R Z2503 u108 108),Z6864,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨Z470,Z3780,Z470,Z470⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z4999 u120 120),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u7 Z1987 7),Z5726,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u52 Z2678 52),(R Z7058 u28 28),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z605,Z4218,Z605,Z605⟩,⟨(R Z1470 u31 31),Z5269,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2180,(R Z5825 u120 120),Z2180,Z2180⟩,⟨(R u57 Z2936 57),(R Z7379 u108 108),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3337,(R Z7827 u108 108),(R u65 Z62 65)⟩,⟨Z799,(R Z4662 u120 120),Z799,Z799⟩,⟨Z1761,Z5521,Z1761,Z1761⟩,⟨(R u126 Z2386 126),Z6750,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u71 Z328 71),Z3632,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1054,Z4879,Z1054,Z1054⟩,⟨Z1900,Z5638,Z1900,Z1900⟩,⟨(R u121 Z2548 121),Z6893,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z514,Z3837,Z514,Z514⟩,⟨Z1235,Z5027,Z1235,Z1235⟩,⟨(R u71 Z2023 71),(R Z5750 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2748,(R Z7169 u108 108),Z2748,Z2748⟩⟩,⟨⟨(R Z649 u69 69),Z4351,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u127 (R u95 Z1583 95) 127),(R Z5295 u120 120),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨Z2233,(R Z5854 u120 120),Z2233,Z2233⟩,⟨(R u121 Z2963 121),Z7490,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3412,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z843 65),Z4739,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1799,(R Z5556 u120 120),Z1799,Z1799⟩,⟨(R u127 Z2430 127),(R Z6783 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u71 Z362 71),Z3691,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1088,Z4924,Z1088,Z1088⟩,⟨Z1928,Z5665,Z1928,Z1928⟩,⟨(R (R Z2610 u116 116) u122 122),Z6919,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z546,Z3877,Z546,Z546⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5054 u120 120),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2074,Z5774,Z2074,Z2074⟩,⟨(R u62 Z2783 62),Z7220,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z680,Z4446,Z680,Z680⟩,⟨(R (R Z1632 u28 28) u64 64),Z5432,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2250,Z6179,Z2250,Z2250⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7582,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3452,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z909,(R Z4823 u120 120),Z909,Z909⟩,⟨Z1825,Z5587,Z1825,Z1825⟩,⟨Z2461,(R Z6819 u28 28),Z2461,Z2461⟩⟩,⟨⟨(R u65 Z421 65),Z3737,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1127 u94 94),Z4971,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1962,(R Z5699 u120 120),Z1962,Z1962⟩,⟨(R Z2661 u116 116),(R Z6996 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z575,Z4031,Z575,Z575⟩,⟨(R u95 Z1379 95),(R Z5244 u120 120),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u121 Z2121 121),Z5800,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2851 u63 63),(R Z7268 u108 108),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4503 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),Z5462,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2316,(R Z6495 u28 28),Z2316,Z2316⟩,⟨(R u62 Z3182 62),(R Z7689 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u62 Z3193 62),(R Z7696 u28 28),(R u1 Z6 1)⟩,⟨(R u71 Z736 71),Z4534,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1704 65),(R Z5470 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2323,Z6521,Z2323,Z2323⟩⟩,⟨⟨Z269,Z3471,Z269,Z269⟩,⟨Z928,Z4832,Z928,Z928⟩,⟨(R u52 Z1830 52),(R Z5595 u120 120),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2478 u64 64),(R Z6835 u108 108),(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z3757,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1139 7),Z4980,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1969,Z5709,Z1969,Z1969⟩,⟨(R u52 Z2667 52),Z7019,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z584,Z4074,Z584,Z584⟩,⟨(R u90 Z1423 90),(R Z5255 u120 120),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2131,(R Z5808 u120 120),Z2131,Z2131⟩,⟨(R u127 Z2866 127),(R Z7289 u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 (R Z3258 u125 125) 127),(R Z7754 u28 28),(R u65 Z32 65)⟩,⟨Z780,Z4614,Z780,Z780⟩,⟨Z1750,(R Z5500 u120 120),Z1750,Z1750⟩,⟨(R u62 Z2358 62),Z6719,(R u62 Z2358 62),(R u62 Z2358 62)⟩⟩,⟨⟨(R u7 Z309 7),Z3593,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u52 (R u20 Z983 20) 52),Z4861,(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5619,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u57 Z2509 57),Z6875,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z479,Z3806,Z479,Z479⟩,⟨(R u20 Z1195 20),Z5005,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u7 Z1996 7),(R Z5735 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u52 Z2683 52),(R Z7078 u108 108),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨Z626,(R Z4242 u120 120),Z626,Z626⟩,⟨(R u95 Z1487 95),Z5275,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R (R Z2188 u108 108) u122 122),Z5833,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u57 Z2943 57),Z7412,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3355,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z804,Z4686,Z804,Z804⟩,⟨Z1770,Z5526,Z1770,Z1770⟩,⟨(R u126 Z2394 126),(R Z6760 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3647,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1067,(R Z4886 u120 120),Z1067,Z1067⟩,⟨Z1909,Z5645,Z1909,Z1909⟩,⟨(R u52 Z2561 52),Z6898,(R u52 Z2561 52),(R u52 Z2561 52)⟩⟩,⟨⟨Z522,Z3859,Z522,Z522⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5036,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2047,Z5759,Z2047,Z2047⟩,⟨Z2764,Z7189,Z2764,Z2764⟩⟩,⟨⟨Z654,Z4382,Z654,Z654⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5301,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R Z2238 u108 108),(R Z5863 u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3018,(R Z7512 u28 28),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3425,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u65 Z853 65),Z4774,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1814,Z5564,Z1814,Z1814⟩,⟨(R u127 Z2437 127),Z6795,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u71 Z367 71),Z3710,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1103,(R Z4934 u120 120),Z1103,Z1103⟩,⟨Z1937,Z5673,Z1937,Z1937⟩,⟨(R u52 Z2620 52),(R Z6936 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨Z553,Z3974,Z553,Z553⟩,⟨(R (R Z1362 u28 28) u31 31),Z5220,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R Z2081 u120 120),Z5781,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 Z2792 62),(R Z7234 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z691,Z4462,Z691,Z691⟩,⟨Z1649,(R Z5440 u120 120),Z1649,Z1649⟩,⟨Z2255,(R Z6219 u108 108),Z2255,Z2255⟩,⟨Z3071,Z7613,Z3071,Z3071⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u126 Z3207 126),(R Z7714 u108 108),(R u1 Z14 1)⟩,⟨(R u95 (R u71 Z745 71) 95),Z4546,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1724,(R Z5478 u120 120),Z1724,Z1724⟩,⟨Z2334,Z6611,Z2334,Z2334⟩⟩,⟨⟨Z289,Z3519,Z289,Z289⟩,⟨(R Z964 u84 84),Z4839,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u52 Z1834 52),Z5604,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2488,(R Z6843 u28 28),Z2488,Z2488⟩⟩,⟨⟨Z447,Z3761,Z447,Z447⟩,⟨(R u71 Z1158 71),Z4986,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1974,Z5715,Z1974,Z1974⟩,⟨(R u52 Z2671 52),Z7041,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R Z594 u108 108),Z4102,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u90 Z1433 90),Z5260,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2157,(R Z5814 u120 120),Z2157,Z2157⟩,⟨(R u52 Z2884 52),Z7320,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u126 Z3302 126),(R (R Z7765 u28 28) u108 108),(R u1 Z37 1)⟩,⟨Z788,(R Z4637 u120 120),Z788,Z788⟩,⟨Z1754,(R Z5506 u120 120),Z1754,Z1754⟩,⟨(R u62 Z2365 62),Z6731,(R u62 Z2365 62),(R u62 Z2365 62)⟩⟩,⟨⟨(R u7 Z316 7),Z3613,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1032,(R Z4865 u120 120),Z1032,Z1032⟩,⟨Z1874,Z5626,Z1874,Z1874⟩,⟨(R u57 Z2522 57),Z6885,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u90 Z483 90),Z3824,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1222,Z5013,Z1222,Z1222⟩,⟨(R u71 Z2012 71),(R Z5740 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2719,(R Z7124 u108 108),Z2719,Z2719⟩⟩,⟨⟨Z632,Z4326,Z632,Z632⟩,⟨(R u62 Z1510 62),Z5283,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2198,(R Z5840 u120 120),Z2198,Z2198⟩,⟨(R u57 Z2947 57),Z7438,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3375,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z808,Z4702,Z808,Z808⟩,⟨Z1789,Z5534,Z1789,Z1789⟩,⟨Z2403,Z6768,Z2403,Z2403⟩⟩,⟨⟨(R u7 Z339 7),Z3672,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1074 u69 69),Z4892,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z1920 u69 69),Z5653,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2585,Z6905,Z2585,Z2585⟩⟩,⟨⟨Z535,Z3864,Z535,Z535⟩,⟨(R u121 Z1280 121),Z5042,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2056,(R Z5765 u120 120),Z2056,Z2056⟩,⟨(R Z2770 u125 125),Z7202,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z663,(R Z4410 u120 120),Z663,Z663⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z5307 u120 120),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨Z2243,Z5963,Z2243,Z2243⟩,⟨(R u57 Z3032 57),Z7547,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3433,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z864,(R Z4781 u120 120),Z864,Z864⟩,⟨Z1818,(R Z5574 u120 120),Z1818,Z1818⟩,⟨(R u127 Z2441 127),Z6807,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨Z386,Z3716,Z386,Z386⟩,⟨Z1114,Z4958,Z1114,Z1114⟩,⟨Z1950,Z5685,Z1950,Z1950⟩,⟨Z2651,Z6965,Z2651,Z2651⟩⟩,⟨⟨Z564,Z4006,Z564,Z564⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5232 u120 120),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u57 Z2089 57),Z5790,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z2815 126),(R Z7252 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z701 u94 94),Z4482,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1659,Z5446,Z1659,Z1659⟩,⟨Z2259,Z6305,Z2259,Z2259⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7633 u28 28),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R u95 Z3244 95) 127),(R Z7723 u108 108),(R u65 Z19 65)⟩,⟨(R u95 (R u71 Z751 71) 95),Z4566,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1735,Z5486,Z1735,Z1735⟩,⟨(R Z2344 u125 125),(R Z6675 u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R Z294 u69 69),Z3531,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z969,(R Z4846 u120 120),Z969,Z969⟩,⟨(R u52 Z1838 52),Z5609,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2500,Z6858,Z2500,Z2500⟩⟩,⟨⟨Z462,Z3775,Z462,Z462⟩,⟨(R u71 Z1167 71),Z4992,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1981 7),(R Z5722 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u52 (R u20 Z2675 20) 52),(R Z7049 u108 108),(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩⟩,⟨⟨(R Z598 u108 108),Z4194,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1447,(R Z5265 u120 120),Z1447,Z1447⟩,⟨Z2162,Z5821,Z2162,Z2162⟩,⟨(R Z2902 u64 64),(R Z7357 u28 28),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3321,(R Z7804 u108 108),(R u1 Z43 1)⟩,⟨Z796,Z4650,Z796,Z796⟩,⟨Z1758,Z5515,Z1758,Z1758⟩,⟨(R u126 Z2380 126),Z6741,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u71 Z321 71),Z3618,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1049,Z4871,Z1049,Z1049⟩,⟨Z1897,Z5632,Z1897,Z1897⟩,⟨(R u121 Z2542 121),Z6889,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z488,Z3830,Z488,Z488⟩,⟨(R Z1232 u120 120),(R Z5018 u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2019 71),Z5745,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2741,Z7158,Z2741,Z2741⟩⟩,⟨⟨Z644,Z4342,Z644,Z644⟩,⟨(R u95 Z1580 95),Z5290,(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨Z2226,(R Z5847 u120 120),Z2226,Z2226⟩,⟨(R u121 Z2957 121),(R Z7470 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3386,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z817 1),Z4714,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1794,Z5545,Z1794,Z1794⟩,⟨(R Z2427 u63 63),Z6779,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u7 Z343 7),Z3679,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1079,Z4899,Z1079,Z1079⟩,⟨Z1924,(R Z5660 u120 120),Z1924,Z1924⟩,⟨Z2605,Z6911,Z2605,Z2605⟩⟩,⟨⟨Z543,Z3874,Z543,Z543⟩,⟨(R u90 Z1328 90),Z5049,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2067,Z5770,Z2067,Z2067⟩,⟨(R u62 Z2777 62),(R Z7211 u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z677,Z4434,Z677,Z677⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z5428 u120 120),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨Z2247,Z6041,Z2247,Z2247⟩,⟨(R u121 Z3046 121),Z7572,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z3445,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u90 Z899 90),(R Z4810 u120 120),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1822,(R Z5581 u120 120),Z1822,Z1822⟩,⟨Z2449,(R Z6814 u108 108),Z2449,Z2449⟩⟩,⟨⟨(R u1 Z398 1),Z3732,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1123 u94 94),Z4967,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1955,Z5693,Z1955,Z1955⟩,⟨Z2658,(R Z6988 u108 108),Z2658,Z2658⟩⟩,⟨⟨(R Z572 u28 28),Z4022,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1375,Z5237,Z1375,Z1375⟩,⟨(R u121 Z2115 121),Z5796,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2825,Z7265,Z2825,Z2825⟩⟩,⟨⟨Z705,Z4495,Z705,Z705⟩,⟨(R u65 Z1689 65),Z5452,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2267,Z6357,Z2267,Z2267⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7663 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3254 127),(R Z7743 u28 28),(R u65 Z25 65)⟩,⟨Z772,Z4590,Z772,Z772⟩,⟨Z1743,Z5495,Z1743,Z1743⟩,⟨Z2348,Z6715,Z2348,Z2348⟩⟩,⟨⟨(R Z298 u69 69),Z3575,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u20 Z976 20),(R Z4856 u120 120),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1857,(R Z5614 u120 120),Z1857,Z1857⟩,⟨Z2504,(R Z6865 u108 108),Z2504,Z2504⟩⟩,⟨⟨(R u90 Z472 90),Z3782,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u71 Z1174 71),Z5000,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1990 7),Z5728,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u52 (R u20 Z2679 20) 52),(R Z7064 u108 108),(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩⟩,⟨⟨Z609,Z4222,Z609,Z609⟩,⟨(R Z1471 u31 31),Z5270,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R (R Z2183 u108 108) u122 122),Z5826,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u57 Z2938 57),(R Z7392 u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3339,(R Z7843 u108 108),(R u65 Z63 65)⟩,⟨Z800,Z4666,Z800,Z800⟩,⟨Z1762,Z5522,Z1762,Z1762⟩,⟨(R u126 Z2388 126),Z6751,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u71 Z329 71),Z3635,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1056,(R Z4880 u120 120),Z1056,Z1056⟩,⟨Z1902,Z5639,Z1902,Z1902⟩,⟨(R u121 Z2550 121),Z6894,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z515,Z3840,Z515,Z515⟩,⟨(R u57 Z1248 57),Z5029,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2030,Z5754,Z2030,Z2030⟩,⟨Z2749,Z7173,Z2749,Z2749⟩⟩,⟨⟨(R Z650 u69 69),Z4354,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u95 Z1585 95),Z5296,(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨Z2234,Z5855,Z2234,Z2234⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7491 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3413,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z845 65),Z4745,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1802,Z5557,Z1802,Z1802⟩,⟨Z2432,Z6786,Z2432,Z2432⟩⟩,⟨⟨(R u71 Z363 71),Z3692,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1098,Z4925,Z1098,Z1098⟩,⟨Z1930,Z5668,Z1930,Z1930⟩,⟨(R Z2611 u122 122),(R Z6922 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z547,Z3878,Z547,Z547⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5210,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R Z2077 u120 120),Z5775,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 Z2786 62),Z7222,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z682,Z4450,Z682,Z682⟩,⟨(R u95 Z1637 95),Z5433,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨Z2251,Z6183,Z2251,Z2251⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7584 u108 108),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3454,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u90 Z910 90),Z4824,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u52 Z1826 52),Z5588,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2463,Z6822,Z2463,Z2463⟩⟩,⟨⟨(R u65 Z422 65),Z3738,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1128 u94 94),Z4973,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1963,Z5700,Z1963,Z1963⟩,⟨(R Z2662 u116 116),(R (R Z6997 u28 28) u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z577,(R Z4038 u120 120),Z577,Z577⟩,⟨(R u95 Z1384 95),Z5245,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u121 Z2123 121),Z5802,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u127 Z2862 127),Z7278,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z716 7),Z4506,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),Z5464,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2318,Z6509,Z2318,Z2318⟩,⟨(R u62 Z3183 62),(R Z7690 u28 28),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R u62 Z3194 62) u64 64),Z7705,(R u1 Z7 1)⟩,⟨(R u95 (R u71 Z739 71) 95),Z4535,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1706,Z5471,Z1706,Z1706⟩,⟨Z2325,Z6529,Z2325,Z2325⟩⟩,⟨⟨Z270,Z3472,Z270,Z270⟩,⟨Z943,Z4834,Z943,Z943⟩,⟨Z1831,Z5596,Z1831,Z1831⟩,⟨(R Z2480 u64 64),(R Z6840 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z3758,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1141 7),Z4981,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1971,Z5710,Z1971,Z1971⟩,⟨(R u52 Z2668 52),(R Z7023 u108 108),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z586,Z4082,Z586,Z586⟩,⟨(R u90 Z1424 90),Z5256,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2136,Z5809,Z2136,Z2136⟩,⟨(R u127 Z2868 127),Z7294,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u127 (R u126 Z3291 126) 127),(R (R Z7755 u28 28) u108 108),(R u65 Z33 65)⟩,⟨Z783,Z4622,Z783,Z783⟩,⟨Z1751,Z5501,Z1751,Z1751⟩,⟨(R u62 Z2360 62),Z6720,(R u62 Z2360 62),(R u62 Z2360 62)⟩⟩,⟨⟨(R u7 Z312 7),Z3594,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u52 (R u20 Z986 20) 52),Z4862,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5621,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u57 Z2512 57),(R Z6878 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u90 Z480 90),Z3808,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1197,Z5006,Z1197,Z1197⟩,⟨(R u7 Z1997 7),Z5736,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u52 (R u20 Z2684 20) 52),Z7096,(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩⟩,⟨⟨Z628,Z4246,Z628,Z628⟩,⟨(R (R Z1498 u94 94) u125 125),Z5277,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2189,(R Z5835 u120 120),Z2189,Z2189⟩,⟨(R u57 Z2944 57),(R Z7413 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3359,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z805,Z4695,Z805,Z805⟩,⟨Z1771,Z5528,Z1771,Z1771⟩,⟨Z2396,Z6761,Z2396,Z2396⟩⟩,⟨⟨Z334,Z3651,Z334,Z334⟩,⟨(R Z1070 u69 69),Z4887,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1911,(R Z5647 u120 120),Z1911,Z1911⟩,⟨(R u52 Z2563 52),Z6900,(R u52 Z2563 52),(R u52 Z2563 52)⟩⟩,⟨⟨Z523,Z3860,Z523,Z523⟩,⟨(R u121 Z1276 121),Z5037,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2052,Z5761,Z2052,Z2052⟩,⟨(R Z2766 u125 125),Z7191,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z655,Z4386,Z655,Z655⟩,⟨(R u127 (R u95 Z1594 95) 127),Z5303,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R Z2239 u108 108),Z5864,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u57 Z3020 57),Z7515,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨Z163,Z3427,Z163,Z163⟩,⟨(R u65 Z854 65),Z4775,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1815,(R Z5569 u120 120),Z1815,Z1815⟩,⟨Z2438,(R Z6796 u28 28),Z2438,Z2438⟩⟩,⟨⟨(R u71 Z368 71),Z3712,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1105,Z4935,Z1105,Z1105⟩,⟨Z1945,(R Z5677 u120 120),Z1945,Z1945⟩,⟨(R u52 Z2623 52),(R Z6942 u108 108),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z555,Z3990,Z555,Z555⟩,⟨(R (R Z1363 u28 28) u31 31),Z5222,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2082 u120 120),(R Z5783 u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z2803 126),(R Z7238 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z693,Z4470,Z693,Z693⟩,⟨Z1650,Z5441,Z1650,Z1650⟩,⟨Z2256,Z6241,Z2256,Z2256⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7614 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7715,(R u1 Z16 1)⟩,⟨(R u71 Z746 71),Z4554,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1726,Z5479,Z1726,Z1726⟩,⟨Z2336,(R Z6639 u108 108),Z2336,Z2336⟩⟩,⟨⟨Z290,Z3527,Z290,Z290⟩,⟨(R Z966 u84 84),Z4840,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u52 Z1835 52),(R Z5605 u120 120),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2489,(R (R Z6844 u28 28) u108 108),Z2489,Z2489⟩⟩,⟨⟨Z453,Z3762,Z453,Z453⟩,⟨(R u71 Z1161 71),(R Z4988 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1975,Z5717,Z1975,Z1975⟩,⟨(R u52 Z2672 52),Z7042,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R Z595 u108 108),Z4103,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u90 Z1436 90),Z5262,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2159,Z5817,Z2159,Z2159⟩,⟨(R u52 Z2885 52),Z7332,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u126 Z3303 126),Z7798,(R u1 Z38 1)⟩,⟨Z790,(R Z4638 u120 120),Z790,Z790⟩,⟨Z1755,Z5509,Z1755,Z1755⟩,⟨(R u62 Z2367 62),Z6735,(R u62 Z2367 62),(R u62 Z2367 62)⟩⟩,⟨⟨(R u7 Z317 7),Z3614,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1038,Z4866,Z1038,Z1038⟩,⟨Z1877,Z5628,Z1877,Z1877⟩,⟨(R u121 Z2535 121),Z6886,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z484,Z3825,Z484,Z484⟩,⟨(R Z1229 u84 84),Z5014,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2013 71),Z5741,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2735,(R (R Z7133 u28 28) u108 108),Z2735,Z2735⟩⟩,⟨⟨Z635,Z4330,Z635,Z635⟩,⟨(R u62 Z1515 62),Z5286,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2207,Z5841,Z2207,Z2207⟩,⟨(R u57 Z2948 57),(R Z7440 u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨Z87,Z3382,Z87,Z87⟩,⟨Z809,Z4703,Z809,Z809⟩,⟨Z1790,(R Z5539 u120 120),Z1790,Z1790⟩,⟨Z2423,Z6772,Z2423,Z2423⟩⟩,⟨⟨(R u7 Z340 7),Z3674,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1075 u69 69),(R Z4895 u120 120),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R Z1921 u69 69),Z5655,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2592,Z6906,Z2592,Z2592⟩⟩,⟨⟨Z538,Z3866,Z538,Z538⟩,⟨(R u90 Z1316 90),(R Z5044 u120 120),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2057,Z5766,Z2057,Z2057⟩,⟨(R Z2771 u125 125),Z7203,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z664,Z4414,Z664,Z664⟩,⟨(R u95 Z1600 95),Z5308,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨Z2244,Z5971,Z2244,Z2244⟩,⟨(R u57 Z3033 57),(R Z7548 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨Z189,Z3437,Z189,Z189⟩,⟨(R u20 Z877 20),Z4782,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1819,Z5575,Z1819,Z1819⟩,⟨(R u127 Z2443 127),(R Z6808 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨Z387,Z3718,Z387,Z387⟩,⟨Z1115,(R Z4963 u120 120),Z1115,Z1115⟩,⟨Z1951,Z5689,Z1951,Z1951⟩,⟨Z2652,Z6976,Z2652,Z2652⟩⟩,⟨⟨(R Z569 u28 28),Z4010,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1369,Z5233,Z1369,Z1369⟩,⟨(R u57 Z2095 57),Z5791,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z2816 126),(R (R Z7253 u28 28) u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z702 u94 94),Z4486,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1663 1),Z5447,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2260,(R Z6311 u28 28),Z2260,Z2260⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),Z7638,(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3245 127),(R Z7727 u108 108),(R u65 Z21 65)⟩,⟨Z758,Z4571,Z758,Z758⟩,⟨Z1739,Z5488,Z1739,Z1739⟩,⟨(R Z2345 u125 125),(R Z6699 u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R Z295 u69 69),Z3534,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u20 Z971 20),Z4847,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1845,Z5610,Z1845,Z1845⟩,⟨(R Z2501 u108 108),(R Z6859 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨Z467,Z3776,Z467,Z467⟩,⟨(R u95 (R u71 Z1169 71) 95),Z4994,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u7 Z1984 7),Z5723,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u52 (R u20 Z2676 20) 52),Z7052,(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩⟩,⟨⟨Z599,Z4206,Z599,Z599⟩,⟨Z1455,Z5266,Z1455,Z1455⟩,⟨Z2169,Z5823,Z2169,Z2169⟩,⟨(R u57 Z2933 57),(R (R Z7358 u28 28) u108 108),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3326,(R Z7808 u108 108),(R u1 Z44 1)⟩,⟨Z797,Z4654,Z797,Z797⟩,⟨Z1759,(R Z5518 u120 120),Z1759,Z1759⟩,⟨(R u126 Z2382 126),Z6743,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u71 Z322 71),Z3619,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1051,(R Z4873 u120 120),Z1051,Z1051⟩,⟨Z1898,(R Z5635 u120 120),Z1898,Z1898⟩,⟨(R u121 Z2544 121),Z6890,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z493,Z3833,Z493,Z493⟩,⟨(R (R Z1233 u84 84) u120 120),Z5019,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u71 Z2021 71),(R Z5747 u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2743,(R Z7159 u108 108),Z2743,Z2743⟩⟩,⟨⟨(R Z646 u69 69),Z4346,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u95 Z1581 95),Z5292,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨Z2230,Z5848,Z2230,Z2230⟩,⟨(R u121 Z2961 121),(R Z7475 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3388,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z823 1),Z4715,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1796,(R Z5548 u120 120),Z1796,Z1796⟩,⟨Z2428,Z6780,Z2428,Z2428⟩⟩,⟨⟨(R u7 Z344 7),Z3689,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1081,(R Z4901 u120 120),Z1081,Z1081⟩,⟨Z1925,Z5661,Z1925,Z1925⟩,⟨(R (R Z2607 u116 116) u122 122),Z6912,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨Z544,Z3875,Z544,Z544⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5051 u120 120),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2069,(R Z5771 u120 120),Z2069,Z2069⟩,⟨(R u62 Z2780 62),Z7216,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z678,Z4438,Z678,Z678⟩,⟨(R (R Z1630 u31 31) u64 64),Z5429,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨Z2248,Z6043,Z2248,Z2248⟩,⟨(R u121 Z3047 121),(R Z7578 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3449,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u90 Z907 90),Z4811,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1823,Z5582,Z1823,Z1823⟩,⟨Z2454,Z6815,Z2454,Z2454⟩⟩,⟨⟨(R u65 Z415 65),Z3733,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1124 u94 94),Z4968,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1957,(R Z5695 u120 120),Z1957,Z1957⟩,⟨Z2659,(R Z6993 u28 28),Z2659,Z2659⟩⟩,⟨⟨Z573,Z4026,Z573,Z573⟩,⟨Z1376,Z5238,Z1376,Z1376⟩,⟨(R u121 Z2117 121),Z5797,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2826,Z7266,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z707 7),Z4498,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),Z5456,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2295,Z6407,Z2295,Z2295⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7674 u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 (R u95 Z3255 95) 127),(R (R Z7744 u28 28) u108 108),(R u65 Z26 65)⟩,⟨Z774,Z4594,Z774,Z774⟩,⟨Z1744,(R Z5496 u120 120),Z1744,Z1744⟩,⟨(R u62 Z2351 62),Z6716,(R u62 Z2351 62),(R u62 Z2351 62)⟩⟩,⟨⟨(R u7 Z304 7),Z3579,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u52 (R u20 Z977 20) 52),Z4857,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5615,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R Z2505 u108 108),Z6866,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨Z473,Z3801,Z473,Z473⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5002,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u7 Z1992 7),(R Z5729 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u52 Z2680 52),Z7069,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z620,Z4226,Z620,Z620⟩,⟨Z1472,Z5271,Z1472,Z1472⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z5829 u120 120),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u57 Z2939 57),Z7398,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3341,(R Z7845 u108 108),(R u65 Z64 65)⟩,⟨Z801,Z4674,Z801,Z801⟩,⟨Z1763,Z5523,Z1763,Z1763⟩,⟨(R u126 Z2390 126),Z6753,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u71 Z330 71),Z3642,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1058,Z4881,Z1058,Z1058⟩,⟨Z1903,(R Z5640 u120 120),Z1903,Z1903⟩,⟨(R u121 Z2551 121),Z6895,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z517,Z3841,Z517,Z517⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5030,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2041,Z5755,Z2041,Z2041⟩,⟨Z2757,Z7176,Z2757,Z2757⟩⟩,⟨⟨(R Z651 u69 69),(R Z4358 u120 120),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u127 (R u95 Z1586 95) 127),Z5298,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨Z2235,(R Z5857 u120 120),Z2235,Z2235⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7494,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3415,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z847 65),Z4746,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1805,Z5561,Z1805,Z1805⟩,⟨(R u127 Z2433 127),(R Z6789 u108 108),(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u71 Z364 71),Z3696,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1100,Z4926,Z1100,Z1100⟩,⟨Z1931,(R Z5669 u120 120),Z1931,Z1931⟩,⟨(R (R Z2612 u116 116) u122 122),Z6926,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨Z548,Z3879,Z548,Z548⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5212,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2078,(R Z5776 u120 120),Z2078,Z2078⟩,⟨(R u62 Z2787 62),(R Z7223 u108 108),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z683,Z4451,Z683,Z683⟩,⟨(R u95 Z1638 95),Z5434,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨Z2252,(R Z6193 u28 28),Z2252,Z2252⟩,⟨(R u121 Z3058 121),(R Z7591 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨Z247,Z3455,Z247,Z247⟩,⟨(R Z913 u84 84),Z4826,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1827,Z5589,Z1827,Z1827⟩,⟨Z2472,(R Z6825 u108 108),Z2472,Z2472⟩⟩,⟨⟨(R u65 Z424 65),Z3739,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1129,(R Z4976 u120 120),Z1129,Z1129⟩,⟨Z1965,(R Z5702 u120 120),Z1965,Z1965⟩,⟨(R Z2663 u116 116),Z7009,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z578,Z4042,Z578,Z578⟩,⟨(R u95 Z1385 95),Z5248,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R u121 Z2125 121),Z5803,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2863,(R Z7279 u108 108),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z720 7),Z4514,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),Z5465,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2319,Z6513,Z2319,Z2319⟩,⟨(R u62 Z3190 62),(R Z7691 u28 28),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41355 ok41355)
