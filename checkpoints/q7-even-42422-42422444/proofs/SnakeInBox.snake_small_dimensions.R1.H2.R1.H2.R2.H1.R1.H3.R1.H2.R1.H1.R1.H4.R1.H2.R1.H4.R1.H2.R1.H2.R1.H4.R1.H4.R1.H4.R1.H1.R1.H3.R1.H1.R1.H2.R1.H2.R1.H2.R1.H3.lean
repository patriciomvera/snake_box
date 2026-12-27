import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s21643 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026938369496236060) (lf 90117) (lf 90117)) (node (lf 31339370061863) (lf 126452293746784) (lf 31339370061863) (lf 31339370061863)) (node (lf 14698602707) (lf 8191327228716233981974) (lf 14698602707) (lf 14698602707)) (lf 3408153)) (node (node (lf 1155211) (lf 1035947767908483112) (lf 1155211) (lf 1155211)) (node (lf 12282388643) (lf 6125057697579801018376) (lf 12282388643) (lf 12282388643)) (node (lf 1117012018962530504) (lf 6789194543922755797030) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3391829)) (node (node (lf 5704491029) (lf 116554675683380) (lf 5704491029) (lf 5704491029)) (node (lf 1450145) (lf 6051252709085342334988) (lf 1450145) (lf 1450145)) (lf 135805726941351) (lf 109960223064104)) (node (node (lf 4228112411) (lf 963880279876485192) (lf 4228112411) (lf 4228112411)) (node (lf 57729259970569) (lf 7305658332095684329492) (lf 57729259970569) (lf 57729259970569)) (lf 135255098540210) (lf 119856096591962))) (node (node (node (lf 1597575) (lf 119852807585832) (lf 1597575) (lf 1597575)) (node (lf 89464347826474012186542088) (lf 5682227753418909384712) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 118761551593620) (lf 7969732118148251156512) (lf 118761551593620) (lf 118761551593620)) (lf 3408169)) (node (node (lf 647215) (lf 131949851967528) (lf 647215) (lf 647215)) (node (lf 105015777091751) (lf 8191102041038283653128) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825498701911) (lf 7969885243834116915238) (lf 69825498701911) (lf 69825498701911)) (lf 3457381)) (node (node (lf 963870385950048390) (lf 131948912312372) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1613893) (lf 7969759128750899150860) (lf 1613893) (lf 1613893)) (lf 66527500754985) (lf 117656804573236)) (node (node (lf 1318945) (lf 1117002667207360584) (lf 1318945) (lf 1318945)) (node (lf 8043708269824413548682) (lf 828743702276407316) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16577781943) (lf 3892641820))) (node (node (node (lf 10000343173) (lf 900819985864507432) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 7231790284410349322248) (lf 1433647) (lf 1433647)) (node (lf 122609976631447) (lf 972865487422292000) (lf 122609976631447) (lf 122609976631447)) (lf 3391797)) (node (node (lf 7600842271574581133446) (lf 1117004865827602476) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1515577) (lf 891787499989942280) (lf 1515577) (lf 1515577)) (node (lf 7181475939) (lf 8191327243009885143088) (lf 7181475939) (lf 7181475939)) (lf 3359091)) (node (node (lf 3825377289) (lf 8412679167994082541622) (lf 3825377289) (lf 3825377289)) (node (lf 125908377247941) (lf 7010438369321756573716) (lf 125908377247941) (lf 125908377247941)) (lf 61030076604459) (lf 100064618856502)) (node (node (lf 12013887651) (lf 1035944469373648980) (lf 12013887651) (lf 12013887651)) (node (lf 7449731143) (lf 7969714098252183502870) (lf 7449731143) (lf 7449731143)) (lf 1040481) (lf 8456077340))) (node (node (node (lf 1368199) (lf 1026930672914726952) (lf 1368199) (lf 1368199)) (node (lf 12819226795) (lf 7969669054559328321544) (lf 12819226795) (lf 12819226795)) (node (lf 53332287332425) (lf 7969786163542802956324) (lf 53332287332425) (lf 53332287332425)) (lf 3547567)) (node (node (lf 1319057) (lf 963870381587218484) (lf 1319057) (lf 1319057)) (node (lf 1414162721943142426) (lf 7305577262904345001996) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 125909249589412) (lf 100064618266652)) (node (node (lf 119857371897994) (lf 119855223881786) (lf 119857371897994) (lf 119857371897994)) (node (lf 127008023060679) (lf 6789122476433113088020) (lf 127008023060679) (lf 127008023060679)) (lf 1974385) (lf 109960223506504)) (node (node (lf 88858040197222780681601030) (lf 1117010363788755030) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758963857) (lf 6494019608349008805910) (lf 13758963857) (lf 13758963857)) (lf 3178765) (lf 1035927976698888220)))) (node (node (node (node (lf 286731) (lf 117656200593436) (lf 286731) (lf 286731)) (node (lf 57728185999399) (lf 131949851967584) (lf 57728185999399) (lf 57728185999399)) (node (lf 1744981) (lf 6051252716781923729434) (lf 1744981) (lf 1744981)) (lf 3277083)) (node (node (lf 1155085) (lf 7114326056) (lf 1155085) (lf 1155085)) (node (lf 11363446580124630417428) (lf 7231862342004387381256) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 52232909840411) (lf 8191147093527231856678) (lf 52232909840411) (lf 52232909840411)) (lf 3359063)) (node (node (lf 10000416900) (lf 116556688949300) (lf 10000416900) (lf 10000416900)) (node (lf 4765294659) (lf 7305631306099873546252) (lf 4765294659) (lf 4765294659)) (lf 1108016365720846502) (lf 117657073008680)) (node (node (lf 6375858207) (lf 1035937872303882312) (lf 6375858207) (lf 6375858207)) (node (lf 110514274869385) (lf 747678908983590932) (lf 110514274869385) (lf 110514274869385)) (lf 8121147479) (lf 136348770959456))) (node (node (node (lf 1335443) (lf 136347495268392) (lf 1335443) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 6272523563778688778248) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48934106488855) (lf 7969741125347505913888) (lf 48934106488855) (lf 48934106488855)) (lf 3195179)) (node (node (lf 1302673) (lf 117653515960364) (lf 1302673) (lf 1302673)) (node (lf 135802102669463) (lf 7010555456314998652936) (lf 135802102669463) (lf 135802102669463)) (node (lf 105785658228184424664121374) (lf 999890383721447462) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3457383)) (node (node (lf 1543675913) (lf 125352782102580) (lf 1543675913) (lf 1543675913)) (node (lf 97926090784102505085681668) (lf 7969786150348663422988) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 62129454227497) (lf 126452897726516)) (node (node (lf 1335331) (lf 9150548943038434689100) (lf 1335331) (lf 1335331)) (node (lf 1679437) (lf 891794097059708948) (lf 1679437) (lf 1679437)) (lf 8121032793) (lf 119852807553052))) (node (node (node (lf 11074117765) (lf 100062001020968) (lf 11074117765) (lf 11074117765)) (node (lf 7449485359) (lf 8191020976244990836744) (lf 7449485359) (lf 7449485359)) (node (lf 8191327264458147414166) (lf 7010510435711887654948) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3522869)) (node (node (lf 3288473613) (lf 1026938369496236076) (lf 3288473613) (lf 3288473613)) (node (lf 3825655849) (lf 999873891047030792) (lf 3825655849) (lf 3825655849)) (node (lf 15369789603) (lf 8781650079365475319864) (lf 15369789603) (lf 15369789603)) (lf 3408249)) (node (node (lf 5973155873) (lf 981884780768084022) (lf 5973155873) (lf 5973155873)) (node (lf 8412670172896167502018) (lf 675621314945531924) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 62129856929895) (lf 117657073008698)) (node (node (lf 55528357437477) (lf 1035944470984310868) (lf 55528357437477) (lf 55528357437477)) (node (lf 1827023) (lf 6272631657866327261206) (lf 1827023) (lf 1827023)) (lf 3187075) (lf 117653515960348))) (node (node (node (lf 4899086345) (lf 1117002666804314152) (lf 4899086345) (lf 4899086345)) (node (lf 16040583343) (lf 7969687068957837836296) (lf 16040583343) (lf 16040583343)) (node (lf 5973385289) (lf 7969849213937586257956) (lf 5973385289) (lf 5973385289)) (lf 3211591)) (node (node (lf 1812127763) (lf 116553870164020) (lf 1812127763) (lf 1812127763)) (node (lf 11732696719070832476190) (lf 666609717644263436) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 57731273482279) (lf 109960491499548)) (node (node (lf 18143888236557) (lf 131948912312378) (lf 18143888236557) (lf 18143888236557)) (node (lf 8486430125394151096454) (lf 7969714097152671875092) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 974931) (lf 1035944471588290644)) (node (node (lf 88859811120685952352403462) (lf 1117012562409160794) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113263389507728) (lf 8191147084731138834454) (lf 113263389507728) (lf 113263389507728)) (lf 3326221) (lf 117653516009500)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8456503324) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 1035953267077333092) (lf 31338833158153) (lf 31338833158153)) (node (lf 1531272257522401300) (lf 7305631313796454940698) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3490077)) (node (node (lf 81000834017446539126980612) (lf 1035953265466703912) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638441930775) (lf 8191093033839028895752) (lf 34638441930775) (lf 34638441930775)) (node (lf 122060489244874) (lf 7305739406784581795878) (lf 122060489244874) (lf 122060489244874)) (lf 3359067)) (node (node (lf 14228299908) (lf 1035945568885194804) (lf 14228299908) (lf 14228299908)) (node (lf 13356277955) (lf 7305649320498383061004) (lf 13356277955) (lf 13356277955)) (lf 62129454243941) (lf 131948911853579)) (node (node (lf 14966595743) (lf 8486529204579442917448) (lf 14966595743) (lf 14966595743)) (node (lf 14564270277) (lf 6789194534027151147028) (lf 14564270277) (lf 14564270277)) (lf 8523800631) (lf 1117019160485757030))) (node (node (node (lf 1089541) (lf 116553870114856) (lf 1089541) (lf 1089541)) (node (lf 11476942986) (lf 5682263782215928414216) (lf 11476942986) (lf 11476942986)) (node (lf 119311441748167) (lf 828750299346173984) (lf 119311441748167) (lf 119311441748167)) (lf 3457325)) (node (node (lf 1433739) (lf 963870381587218476) (lf 1433739) (lf 1433739)) (node (lf 135802505322647) (lf 7969786148149640167432) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610177982670) (lf 792726999885283370) (lf 122610177982670) (lf 122610177982670)) (lf 3342697)) (node (node (lf 3825475607) (lf 100062001053750) (lf 3825475607) (lf 3825475607)) (node (lf 117111747289283) (lf 8191264172823892541452) (lf 117111747289283) (lf 117111747289283)) (lf 66528037642313) (lf 100064886734902)) (node (node (lf 6644097059) (lf 1117004866230616140) (lf 6644097059) (lf 6644097059)) (node (lf 13758980237) (lf 999880488116797460) (lf 13758980237) (lf 13758980237)) (lf 136905775325369) (lf 7113867292))) (node (node (node (lf 13221798021) (lf 100064014286888) (lf 13221798021) (lf 13221798021)) (node (lf 4228243495) (lf 6051207670890045292552) (lf 4228243495) (lf 4228243495)) (node (lf 9076798001593970114710) (lf 747687705076613156) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3359035)) (node (node (lf 9731940489) (lf 125351037239340) (lf 9731940489) (lf 9731940489)) (node (lf 66524279119913) (lf 5903624713299868942348) (lf 66524279119913) (lf 66524279119913)) (node (lf 57731139018789) (lf 999917871512141912) (lf 57731139018789) (lf 57731139018789)) (lf 3219847)) (node (node (lf 10330573028833030733832) (lf 100064014630966) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 8412670172895966150788) (lf 6493947549655459119124) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 110621361578709332567638062) (lf 9329000506)) (node (node (lf 11074289796) (lf 1035945568885276758) (lf 11074289796) (lf 11074289796)) (node (lf 16040714443) (lf 738672809240461334) (lf 16040714443) (lf 16040714443)) (lf 3350935) (lf 126450682724380))) (node (node (node (lf 900799099506311300) (lf 116554675683368) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 91882494582086001678942224) (lf 6789122469836043321352) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8120967257) (lf 909817291662245924) (lf 8120967257) (lf 8120967257)) (lf 3342663)) (node (node (lf 10403111059) (lf 109957605818420) (lf 10403111059) (lf 10403111059)) (node (lf 12819292319) (lf 6493929530858903093260) (lf 12819292319) (lf 12819292319)) (lf 56631493189671) (lf 119856096296988)) (node (node (lf 1279038238836817932) (lf 126452293746746) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1646665) (lf 6272631656766815633428) (lf 1646665) (lf 1646665)) (lf 679987) (lf 117656804655190)) (node (node (lf 1035923583015338118) (lf 119855224012890) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728595) (lf 8781478923887937257494) (lf 1728595) (lf 1728595)) (lf 3260687) (lf 109959619084316)))) (node (node (node (node (lf 1335429) (lf 100059182366760) (lf 1335429) (lf 1335429)) (node (lf 57728186064937) (lf 136347898544234) (lf 57728186064937) (lf 57728186064937)) (node (lf 118761551708356) (lf 8191183115727181119514) (lf 118761551708356) (lf 118761551708356)) (lf 3227943)) (node (node (lf 112159649513604) (lf 1117019159478976552) (lf 112159649513604) (lf 112159649513604)) (node (lf 93696104730989123407855638) (lf 7010510420318724866056) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 999919527894007962) (lf 828753597881057318) (lf 999919527894007962) (lf 999919527894007962)) (lf 3514795)) (node (node (lf 118209782145171) (lf 119855223881780) (lf 118209782145171) (lf 118209782145171)) (node (lf 13624729795) (lf 6494001588452941152268) (lf 13624729795) (lf 13624729795)) (lf 66528037642343) (lf 109960223064116)) (node (node (lf 12819095703) (lf 9150620998433449492552) (lf 12819095703) (lf 12819095703)) (node (lf 972888033719779464) (lf 792714905257377812) (lf 972888033719779464) (lf 972888033719779464)) (lf 16712130791) (lf 136348771008632))) (node (node (node (lf 1409392645) (lf 126450682724392) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 6272559592575707807752) (lf 26941055082509) (lf 26941055082509)) (node (lf 135804250415303) (lf 7969885240535582031904) (lf 135804250415303) (lf 135804250415303)) (lf 3244337)) (node (node (lf 1695879) (lf 136347495383084) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651925142) (lf 855758702970912776) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609909481630) (lf 972870984980430890) (lf 122609909481630) (lf 122609909481630)) (lf 3285391)) (node (node (lf 5973155863) (lf 954863183003811894) (lf 5973155863) (lf 5973155863)) (node (lf 125907840344261) (lf 6124994653782087483412) (lf 125907840344261) (lf 125907840344261)) (lf 108807751488355205487820872) (lf 963870384875814966)) (node (node (lf 15235063971) (lf 9150548947436481200212) (lf 15235063971) (lf 15235063971)) (node (lf 5302214727) (lf 6125039690877872898070) (lf 5302214727) (lf 5302214727)) (lf 16711876792) (lf 100059182366748))) (node (node (node (lf 319495) (lf 7114014760) (lf 319495) (lf 319495)) (node (lf 11879702695) (lf 6789077433839769534472) (lf 11879702695) (lf 11879702695)) (node (lf 5973401685) (lf 765702103586127908) (lf 5973401685) (lf 5973401685)) (lf 3244351)) (node (node (lf 10805715081) (lf 125352782102572) (lf 10805715081) (lf 10805715081)) (node (lf 16644513974) (lf 6493920523659648335884) (lf 16644513974) (lf 16644513974)) (lf 1603338648727093284) (lf 2684583947)) (node (node (lf 85232590957989897477251082) (lf 112156629106746) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 98531217785703672605851654) (lf 7969687075554907602964) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1080995317645164718) (lf 963880280480464968)) (node (node (lf 125355399856260) (lf 8486529212276024311894) (lf 125355399856260) (lf 125355399856260)) (node (lf 13893214409) (lf 7969741119849947774998) (lf 13893214409) (lf 13893214409)) (lf 3211529) (lf 100059450884124))) (node (node (node (lf 106507) (lf 1026938369496236072) (lf 106507) (lf 106507)) (node (lf 131953275027600) (lf 7453205256490795139080) (lf 131953275027600) (lf 131953275027600)) (node (lf 136903762043081) (lf 1071946878650482724) (lf 136903762043081) (lf 136903762043081)) (lf 3342667)) (node (node (lf 7748434236364146507923) (lf 1117004865827602484) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819308705) (lf 7010456379322219577356) (lf 12819308705) (lf 12819308705)) (lf 131407143526599) (lf 9328558120)) (node (node (lf 2214846487) (lf 9150539933640156676168) (lf 2214846487) (lf 2214846487)) (node (lf 57730333745223) (lf 7969732111551181389844) (lf 57730333745223) (lf 57730333745223)) (lf 2023603) (lf 1117010364392734806)) (node (node (lf 26940786663461) (lf 1117018059967332448) (lf 26940786663461) (lf 26940786663461)) (node (lf 14430150867) (lf 882787997316579350) (lf 14430150867) (lf 14430150867)) (lf 3227927) (lf 1035944469373550620))))) (node (node (node (node (node (lf 286725) (lf 1035945568885194780) (lf 286725) (lf 286725)) (node (lf 26940786663433) (lf 136347495776352) (lf 26940786663433) (lf 26940786663433)) (node (lf 14430134467) (lf 972859989864153110) (lf 14430134467) (lf 14430134467)) (lf 3490073)) (node (node (lf 1269899) (lf 119855223881768) (lf 1269899) (lf 1269899)) (node (lf 12282388627) (lf 6272631650169745866760) (lf 12282388627) (lf 12282388627)) (node (lf 136354006221000) (lf 7010555472807673069606) (lf 136354006221000) (lf 136354006221000)) (lf 3424597)) (node (node (lf 3556941829) (lf 1026937269984591924) (lf 3556941829) (lf 3556941829)) (node (lf 12416589985) (lf 6125039685380314759180) (lf 12416589985) (lf 12416589985)) (lf 131407143297191) (lf 116557292929064)) (node (node (lf 6375596059) (lf 981894676372734024) (lf 6375596059) (lf 6375596059)) (node (lf 57730333745161) (lf 7453232284685629177876) (lf 57730333745161) (lf 57730333745161)) (lf 2023543) (lf 126452897726560))) (node (node (node (lf 1204363) (lf 6442811432) (lf 1204363) (lf 1204363)) (node (lf 58827831877675) (lf 5903588682303826657288) (lf 58827831877675) (lf 58827831877675)) (node (lf 1761367) (lf 738678306798600224) (lf 1761367) (lf 1761367)) (lf 3457321)) (node (node (lf 81605370723245044590002182) (lf 136347898544168) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015777091735) (lf 747672311913824264) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909938767) (lf 8191246172719034187814) (lf 52232909938767) (lf 52232909938767)) (lf 3506533)) (node (node (lf 963870386419851398) (lf 136347495694388) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 55530505183301) (lf 8191120057635816423436) (lf 55530505183301) (lf 55530505183301)) (lf 57731273269289) (lf 117657073008692)) (node (node (lf 6509830173) (lf 954875279644983372) (lf 6509830173) (lf 6509830173)) (node (lf 927853687049044106) (lf 8781478922788425629716) (lf 927853687049044106) (lf 927853687049044106)) (lf 16577650871) (lf 112155286634524))) (node (node (node (lf 11074084997) (lf 918834384642424872) (lf 11074084997) (lf 11074084997)) (node (lf 3288719403) (lf 7305577260705321746440) (lf 3288719403) (lf 3288719403)) (node (lf 118211661586583) (lf 999887085186564128) (lf 118211661586583) (lf 118211661586583)) (lf 3424565)) (node (node (lf 1187857) (lf 963886874261880876) (lf 1187857) (lf 1187857)) (node (lf 31339772813353) (lf 8781541966586139164680) (lf 31339772813353) (lf 31339772813353)) (node (lf 7181492323) (lf 8191210153817619808312) (lf 7181492323) (lf 7181492323)) (lf 3424627)) (node (node (lf 5972860937) (lf 8486466144289054965814) (lf 5972860937) (lf 5972860937)) (node (lf 117111747289221) (lf 7305586274501646270484) (lf 117111747289221) (lf 117111747289221)) (lf 1630363545429098538) (lf 100064887291958)) (node (node (lf 15235113123) (lf 116555346870356) (lf 15235113123) (lf 15235113123)) (node (lf 7449862223) (lf 8191075027137100775446) (lf 7449862223) (lf 7449862223)) (lf 991345) (lf 100059182432284))) (node (node (node (lf 1630343) (lf 1035937872303685672) (lf 1630343) (lf 1630343)) (node (lf 16040452267) (lf 8191029983444245594120) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769429) (lf 8191147092427720228900) (lf 66526963769429) (lf 66526963769429)) (lf 3195205)) (node (node (lf 1450129) (lf 100062001020980) (lf 1450129) (lf 1450129)) (node (lf 69823216705591) (lf 7453151215494289850380) (lf 69823216705591) (lf 69823216705591)) (lf 125909249589412) (lf 100064886702108)) (node (node (lf 119857170497674) (lf 125351037239354) (lf 119857170497674) (lf 119857170497674)) (node (lf 127008023044291) (lf 7010483405318030360596) (lf 127008023044291) (lf 127008023044291)) (lf 62129856913457) (lf 963886877550231636)) (node (node (lf 88859811084653856798556166) (lf 1026940568519573594) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16174915729) (lf 7453250300183650320406) (lf 16174915729) (lf 16174915729)) (lf 3195149) (lf 1080963973643681820)))) (node (node (node (node (lf 548875) (lf 119853210615836) (lf 548875) (lf 548875)) (node (lf 57727112241161) (lf 136347898544224) (lf 57727112241161) (lf 57727112241161)) (node (lf 1531272257522516036) (lf 6125039693076896153626) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3293467)) (node (node (lf 42334217805837) (lf 131948912312360) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387139475112755220) (lf 7305649318299359805448) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1558297154224275530) (lf 792724800862027814) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3424599)) (node (node (lf 116558232961156) (lf 981902372551442484) (lf 116558232961156) (lf 116558232961156)) (node (lf 5033730115) (lf 7969714092754625363980) (lf 5033730115) (lf 5033730115)) (lf 1071983720075411622) (lf 119856096297000)) (node (node (lf 10805829787) (lf 1080973869248675912) (lf 10805829787) (lf 10805829787)) (node (lf 14564270279) (lf 6494019607249497178132) (lf 14564270279) (lf 14564270279)) (lf 8121147447) (lf 9060728928))) (node (node (node (lf 1597587) (lf 8456077352) (lf 1597587) (lf 1597587)) (node (lf 95668988559498) (lf 6493884492663606050824) (lf 95668988559498) (lf 95668988559498)) (node (lf 52232641372183) (lf 8191102054232423186464) (lf 52232641372183) (lf 52232641372183)) (lf 3260715)) (node (node (lf 1433745) (lf 6442876972) (lf 1433745) (lf 1433745)) (node (lf 105015642841239) (lf 7231916385199915925512) (lf 105015642841239) (lf 105015642841239)) (node (lf 105785658223678075989245982) (lf 8781650069469870669862) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3178857)) (node (node (lf 3825393685) (lf 8456585268) (lf 3825393685) (lf 3825393685)) (node (lf 97926681115941660810297348) (lf 792710507210866700) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 66527500738633) (lf 126453166161972)) (node (node (lf 2617548835) (lf 1117004865827766348) (lf 2617548835) (lf 2617548835)) (node (lf 42336231399437) (lf 909808495569223700) (lf 42336231399437) (lf 42336231399437)) (lf 8121032761) (lf 6442778652))) (node (node (node (lf 13221601413) (lf 1026920777309929512) (lf 13221601413) (lf 13221601413)) (node (lf 3154468903) (lf 666607518621007880) (lf 3154468903) (lf 3154468903)) (node (lf 9076798002144061571222) (lf 7305658340891777351716) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3359031)) (node (node (lf 2214731785) (lf 1035945568885194796) (lf 2214731785) (lf 2214731785)) (node (lf 66524279136297) (lf 1071931485487693832) (lf 66524279136297) (lf 66524279136297)) (node (lf 15504007363) (lf 999907975907491910) (lf 15504007363) (lf 15504007363)) (lf 3449251)) (node (node (lf 5973155849) (lf 981884782781349942) (lf 5973155849) (lf 5973155849)) (node (lf 7822338331541218279556) (lf 5903651739295679725588) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 69826572574823) (lf 119856096297018)) (node (node (lf 55528894308389) (lf 1117009264277127252) (lf 55528894308389) (lf 55528894308389)) (node (lf 1958095) (lf 6493992586751244533782) (lf 1958095) (lf 1958095)) (lf 3252619) (lf 119852807651356))) (node (node (node (lf 4899282953) (lf 109959619084328) (lf 4899282953) (lf 4899282953)) (node (lf 1450033) (lf 6051252706886319079432) (lf 1450033) (lf 1450033)) (node (lf 8120901717) (lf 855774096133701668) (lf 8120901717) (lf 8120901717)) (lf 3227975)) (node (node (lf 10134659219) (lf 6442926132) (lf 10134659219) (lf 10134659219)) (node (lf 11732696719070564040734) (lf 8781316788803793485836) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 61029942616135) (lf 116557292929052)) (node (node (lf 15944730714125) (lf 136347495694394) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486466154191170060422) (lf 8191075026037589147668) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 974899) (lf 116557293273172)) (node (node (lf 127005875298467) (lf 119855223930970) (lf 127005875298467) (lf 127005875298467)) (node (lf 131955221430416) (lf 792716004769005590) (lf 131955221430416) (lf 131955221430416)) (lf 3162383) (lf 6442926108)))) (node (node (node (node (lf 1106053) (lf 131949851967516) (lf 1106053) (lf 1106053)) (node (lf 57728185999397) (lf 9150666049822886068324) (lf 57728185999397) (lf 57728185999397)) (node (lf 119311307530437) (lf 7969714100451206758426) (lf 119311307530437) (lf 119311307530437)) (lf 3195173)) (node (node (lf 79174300680324) (lf 1080989262411497512) (lf 79174300680324) (lf 79174300680324)) (node (lf 31339772698647) (lf 738665112659066888) (lf 31339772698647) (lf 31339772698647)) (node (lf 122060489244826) (lf 7453313359374526644262) (lf 122060489244826) (lf 122060489244826)) (lf 3440987)) (node (node (lf 1237015) (lf 1080981565829988404) (lf 1237015) (lf 1237015)) (node (lf 13624713411) (lf 7969732107153134878732) (lf 13624713411) (lf 13624713411)) (lf 66527500755045) (lf 9060728872)) (node (node (lf 10671579287) (lf 8855464086054305038408) (lf 10671579287) (lf 10671579287)) (node (lf 13490495625) (lf 7010555462912068419604) (lf 13490495625) (lf 13490495625)) (lf 7986798679) (lf 126452897923174))) (node (node (node (lf 872488965) (lf 117653515960360) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 5903624711100845686792) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311441748119) (lf 7305793446681575456800) (lf 119311441748119) (lf 119311441748119)) (lf 3522861)) (node (node (lf 1695883) (lf 1026920777309929516) (lf 1695883) (lf 1695883)) (node (lf 135801968320663) (lf 8191147077034557440008) (lf 135801968320663) (lf 135801968320663)) (node (lf 1004422578034032798) (lf 828755796904312874) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3457387)) (node (node (lf 5972959255) (lf 900819987475267638) (lf 5972959255) (lf 5972959255)) (node (lf 125907840311491) (lf 5682272796012252938260) (lf 125907840311491) (lf 125907840311491)) (lf 66528037642281) (lf 900819990092513334)) (node (node (lf 11208532131) (lf 8043744303011894837332) (lf 11208532131) (lf 11208532131)) (node (lf 13758931085) (lf 6125012669280108625942) (lf 13758931085) (lf 13758931085)) (lf 16712122584) (lf 136347495235612))) (node (node (node (lf 1105927) (lf 116553870164008) (lf 1105927) (lf 1105927)) (node (lf 7449468967) (lf 6124994647185017716744) (lf 7449468967) (lf 7449468967)) (node (lf 1777753) (lf 6789167521225479897124) (lf 1777753) (lf 1777753)) (lf 3440955)) (node (node (lf 10805715085) (lf 136347495694380) (lf 10805715085) (lf 10805715085)) (node (lf 8120639541) (lf 6051198665889813790732) (lf 8120639541) (lf 8120639541)) (node (lf 1603338648727339076) (lf 1071978764487688286) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3416479)) (node (node (lf 1269787) (lf 1035927978309894198) (lf 1269787) (lf 1269787)) (node (lf 8412670172896167501956) (lf 7010456383720266088468) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 110621361578709332299202606) (lf 136348770959418)) (node (node (lf 15302172834) (lf 1080981565830070358) (lf 15302172834) (lf 15302172834)) (node (lf 14966972615) (lf 6494001593950499291158) (lf 14966972615) (lf 14966972615)) (lf 3514795) (lf 131948911951900))) (node (node (node (lf 900799099506311300) (lf 116556688949288) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11216124826914795094032) (lf 7010483398720960593928) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8120901705) (lf 8191327236412815376420) (lf 8120901705) (lf 8120901705)) (lf 3162443)) (node (node (lf 12013723795) (lf 109959619084340) (lf 12013723795) (lf 12013723795)) (node (lf 105015575691422) (lf 7969669056758351577100) (lf 105015575691422) (lf 105015575691422)) (lf 61029808136231) (lf 9328918556)) (node (node (lf 1279039888305586188) (lf 136347898544186) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 48933166964805) (lf 6493992585651732906004) (lf 48933166964805) (lf 48933166964805)) (lf 1666396739890462770) (lf 117657073090646)) (node (node (lf 1035927981061849222) (lf 1117012562812010586) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5839167571) (lf 8191210135125922136086) (lf 5839167571) (lf 5839167571)) (lf 3293455) (lf 963886874261880860)))) (node (node (node (node (lf 1597573) (lf 3892674600) (lf 1597573) (lf 1597573)) (node (lf 57727649128457) (lf 1117024657439916144) (lf 57727649128457) (lf 57727649128457)) (node (lf 118761551708308) (lf 6125057710773940551712) (lf 118761551708308) (lf 118761551708308)) (lf 3260711)) (node (node (lf 253969) (lf 126452293746728) (lf 253969) (lf 253969)) (node (lf 93696104703966975552176150) (lf 7231871349203642138632) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1826911) (lf 8781478932684030279718) (lf 1826911) (lf 1826911)) (lf 3375461)) (node (node (lf 118209782210711) (lf 125351037239348) (lf 118209782210711) (lf 118209782210711)) (node (lf 14161600707) (lf 6789149493632830849036) (lf 14161600707) (lf 14161600707)) (lf 62129454243913) (lf 109960491499572)) (node (node (lf 14966579351) (lf 1035937873914544200) (lf 14966579351) (lf 14966579351)) (node (lf 58829979623499) (lf 7231952420594004721684) (lf 58829979623499) (lf 58829979623499)) (lf 16712130775) (lf 2953117724))) (node (node (node (lf 2483134469) (lf 136347495333928) (lf 2483134469) (lf 2483134469)) (node (lf 1351106279510458404) (lf 6493920521460625080328) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 119311441649815) (lf 8191246169420499304480) (lf 119311441649815) (lf 119311441649815)) (lf 3260721)) (node (node (lf 1433759) (lf 109957605818412) (lf 1433759) (lf 1433759)) (node (lf 9076626847213796245654) (lf 882780300735184904) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1004422578034032798) (lf 999892582744703018) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3309935)) (node (node (lf 2214764553) (lf 954863185017077814) (lf 2214764553) (lf 2214764553)) (node (lf 125908377215173) (lf 6272568606372032331796) (lf 125908377215173) (lf 125908377215173)) (lf 108807456308923179341512744) (lf 981884783653765174)) (node (node (lf 11476983971) (lf 963886876946251860) (lf 11476983971) (lf 11476983971)) (node (lf 6375989323) (lf 6493974572352735019030) (lf 6375989323) (lf 6375989323)) (lf 69826438225983) (lf 116553870049308))) (node (node (node (lf 581639) (lf 136347495383080) (lf 581639) (lf 581639)) (node (lf 12819243183) (lf 7231799291609604079624) (lf 12819243183) (lf 12819243183)) (node (lf 6510288983) (lf 6789194542823244169252) (lf 6510288983) (lf 6510288983)) (lf 3277119)) (node (node (lf 11879456905) (lf 8456585260) (lf 11879456905) (lf 11879456905)) (node (lf 34638576050203) (lf 6789068428839538032652) (lf 34638576050203) (lf 34638576050203)) (lf 125909316706469) (lf 9328459804)) (node (node (lf 85232590957989897410068490) (lf 1117004865827602490) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 98531217821732469624815622) (lf 6051252713483388846100) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 131957436039342) (lf 981894678989979720)) (node (node (lf 15302172804) (lf 8855464093750886432854) (lf 15302172804) (lf 15302172804)) (node (lf 16174932173) (lf 8191102048734865047574) (lf 16174932173) (lf 16174932173)) (lf 3227913) (lf 954863182198259740))) (node (node (node (lf 221195) (lf 1117010363385823272) (lf 221195) (lf 221195)) (node (lf 3691421747) (lf 7969714090555602108424) (lf 3691421747) (lf 3691421747)) (node (lf 136903762026697) (lf 6789167522324991524902) (lf 136903762026697) (lf 136903762026697)) (lf 3457357)) (node (node (lf 1220629) (lf 112158642372660) (lf 1220629) (lf 1220629)) (node (lf 12819243169) (lf 7231817308207136849932) (lf 12819243169) (lf 12819243169)) (lf 131407143526567) (lf 100064618266664)) (node (node (lf 4228128799) (lf 954873080621727816) (lf 4228128799) (lf 4228128799)) (node (lf 48933166964745) (lf 738671709728833556) (lf 48933166964745) (lf 48933166964745)) (lf 1859795) (lf 117656804900950)) (node (node (lf 31338833174565) (lf 125352782102624) (lf 31338833174565) (lf 31338833174565)) (node (lf 14698586323) (lf 7969885235038023893014) (lf 14698586323) (lf 14698586323)) (lf 3277079) (lf 1080980466318344220))))) (node (node (node (node (node (lf 548869) (lf 1080981565829988380) (lf 548869) (lf 548869)) (node (lf 57727649128487) (lf 8456585312) (lf 57727649128487) (lf 57727649128487)) (node (lf 14430134419) (lf 8781623039076013375510) (lf 14430134419) (lf 14430134419)) (lf 3522841)) (node (node (lf 1400971) (lf 125351037239336) (lf 1400971) (lf 1400971)) (node (lf 1387139475112869924) (lf 6493992579054663139336) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 136354006204616) (lf 7305703377987562766374) (lf 136354006204616) (lf 136354006204616)) (lf 3490133)) (node (node (lf 5704687637) (lf 1035944469373550644) (lf 5704687637) (lf 5704687637)) (node (lf 104465954111648) (lf 7010483400919983849484) (lf 104465954111648) (lf 104465954111648)) (lf 135805189808295) (lf 116557561364520)) (node (node (lf 4228112407) (lf 981894678385999944) (lf 4228112407) (lf 4228112407)) (node (lf 13490512069) (lf 7969741118750436147220) (lf 13490512069) (lf 13490512069)) (lf 8523817079) (lf 126450683084811))) (node (node (node (lf 1335435) (lf 125351036813352) (lf 1335435) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 6051162634893771505672) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 52232775721031) (lf 6494001599448057430048) (lf 52232775721031) (lf 52232775721031)) (lf 3522857)) (node (node (lf 1187979) (lf 100059182432300) (lf 1187979) (lf 1187979)) (node (lf 101717107859607) (lf 8781397851398063046664) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825364451415) (lf 891803992664358950) (lf 69825364451415) (lf 69825364451415)) (lf 3539301)) (node (node (lf 7896026205551422750854) (lf 8456503348) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 55531042054213) (lf 765688909446594572) (lf 55531042054213) (lf 55531042054213)) (lf 66528037642341) (lf 119856096297012)) (node (node (lf 53328528777233) (lf 8486466156383682871372) (lf 53328528777233) (lf 53328528777233)) (node (lf 981896882577490058) (lf 882786897804951572) (lf 981896882577490058) (lf 981896882577490058)) (lf 2039929) (lf 116553870016540))) (node (node (node (lf 13221568645) (lf 954863182198259752) (lf 13221568645) (lf 13221568645)) (node (lf 3288719399) (lf 7453151213295266594824) (lf 3288719399) (lf 3288719399)) (node (lf 122609976533143) (lf 6494001601647080685604) (lf 122609976533143) (lf 122609976533143)) (lf 3473717)) (node (node (lf 1140957193) (lf 116554675683372) (lf 1140957193) (lf 1140957193)) (node (lf 3825655861) (lf 8191327221019652587528) (lf 3825655861) (lf 3825655861)) (node (lf 15504023779) (lf 882806689014251576) (lf 15504023779) (lf 15504023779)) (lf 3506547)) (node (node (lf 3825475593) (lf 8855401025763917086774) (lf 3825475593) (lf 3825475593)) (node (lf 125907840311429) (lf 7969669061156398088212) (lf 125907840311429) (lf 125907840311429)) (lf 1630361895557480490) (lf 109960491499578)) (node (node (lf 1351717) (lf 1117009263874277460) (lf 1351717) (lf 1351717)) (node (lf 1695947) (lf 720658410730946582) (lf 1695947) (lf 1695947)) (lf 991329) (lf 3892740124))) (node (node (node (lf 1122313) (lf 109958276907048) (lf 1122313) (lf 1122313)) (node (lf 12819226791) (lf 675614717875765256) (lf 12819226791) (lf 12819226791)) (node (lf 6510288981) (lf 792723701350400036) (lf 6510288981) (lf 6510288981)) (lf 3342661)) (node (node (lf 1204243) (lf 1026920777309929524) (lf 1204243) (lf 1204243)) (node (lf 69823216705567) (lf 7969660049559096819724) (lf 69823216705567) (lf 69823216705567)) (lf 15369535652) (lf 9328607260)) (node (node (lf 981871590588432522) (lf 126450683084858) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 127008023109831) (lf 7231844334202947633172) (lf 127008023109831) (lf 127008023109831)) (lf 16175194289) (lf 116557293027412)) (node (node (lf 88859811120682653817520134) (lf 1035947767908532314) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16174882961) (lf 7305703369191469744150) (lf 16174882961) (lf 16174882961)) (lf 3244301) (lf 100064014286876)))) (node (node (node (node (lf 286739) (lf 119855223881756) (lf 286739) (lf 286739)) (node (lf 26940786647049) (lf 8855473108646722584676) (lf 26940786647049) (lf 26940786647049)) (node (lf 1531272257522515988) (lf 7010483408616565243930) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3375389)) (node (node (lf 80999653353768227677749252) (lf 136347495694376) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1499191) (lf 7453223270889304653832) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 7010591501604692099110) (lf 122610245066907) (lf 122610245066907)) (lf 3490135)) (node (node (lf 14228299922) (lf 117654187327540) (lf 14228299922) (lf 14228299922)) (node (lf 5033746499) (lf 6125057699778824273932) (lf 5033746499) (lf 5033746499)) (lf 1108012517094375590) (lf 9060483112)) (node (node (lf 10805829783) (lf 1117002666804510792) (lf 10805829783) (lf 10805829783)) (node (lf 13490512009) (lf 7231889370199221420052) (lf 13490512009) (lf 13490512009)) (lf 8523800679) (lf 9329164384))) (node (node (node (lf 1597603) (lf 100059182432296) (lf 1597603) (lf 1597603)) (node (lf 95668988559498) (lf 630578721601978376) (lf 95668988559498) (lf 95668988559498)) (node (lf 103367511432038939215151126) (lf 747685506053357600) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3309867)) (node (node (lf 1695889) (lf 136347495333932) (lf 1695889) (lf 1695889)) (node (lf 100617327796375) (lf 7305703361494888349704) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245099727) (lf 6789194546121779052586) (lf 122610245099727) (lf 122610245099727)) (lf 3228009)) (node (node (lf 5972877333) (lf 131949851967540) (lf 5972877333) (lf 5972877333)) (node (lf 117111478853827) (lf 828739304229896204) (lf 117111478853827) (lf 117111478853827)) (lf 66527500738601) (lf 136348502523956)) (node (node (lf 2885984291) (lf 112158642536524) (lf 2885984291) (lf 2885984291)) (node (lf 182524098150412) (lf 8191327227616722354196) (lf 182524098150412) (lf 182524098150412)) (lf 66527500640313) (lf 125351036780572))) (node (node (node (lf 11074183301) (lf 1035927976698888232) (lf 11074183301) (lf 11074183301)) (node (lf 4228243499) (lf 5682272789415183171592) (lf 4228243499) (lf 4228243499)) (node (lf 9076770979996205891734) (lf 7453232293481722200100) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3408183)) (node (node (lf 3288473609) (lf 1080981565829988396) (lf 3288473609) (lf 3288473609)) (node (lf 8120639543) (lf 5534689831825006821388) (lf 8120639543) (lf 8120639543)) (node (lf 15504007331) (lf 8781650087062056714310) (lf 15504007331) (lf 15504007331)) (lf 3539321)) (node (node (lf 10330573028833030750228) (lf 1035927976699232310) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 8412634141899923931268) (lf 6051225691885624573972) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 69826438324327) (lf 9328918586)) (node (node (lf 55528894341157) (lf 981902372954128470) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893198023) (lf 7231862349700968775702) (lf 13893198023) (lf 13893198023)) (lf 3293443) (lf 6442876956))) (node (node (node (lf 79791760605864921497911300) (lf 1035940071326973992) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62125695672361) (lf 6125039683181291503624) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526963769417) (lf 7969885242734605287460) (lf 66526963769417) (lf 66526963769417)) (lf 3260743)) (node (node (lf 10403094675) (lf 8456192052) (lf 10403094675) (lf 10403094675)) (node (lf 96114251522628260181950494) (lf 6051207673089068548108) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 61029942616103) (lf 116557561364508)) (node (node (lf 18143888187405) (lf 8456503354) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486466157489772093574) (lf 720657311219318804) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 811091) (lf 981902375571374166)) (node (node (lf 127005875364007) (lf 1026940570264436826) (lf 127005875364007) (lf 127005875364007)) (node (lf 131955221397648) (lf 8191183113528157863958) (lf 131955221397648) (lf 131955221397648)) (lf 3211535) (lf 131948912001052)))) (node (node (node (node (lf 1138821) (lf 136347898544156) (lf 1138821) (lf 1138821)) (node (lf 57727112224777) (lf 1117018060370149476) (lf 57727112224777) (lf 57727112224777)) (node (lf 117112149942421) (lf 6789149501329412243482) (lf 117112149942421) (lf 117112149942421)) (lf 3162407)) (node (node (lf 918813498284261508) (lf 1117018059967332392) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34638307581975) (lf 6494001586253917896712) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489179290) (lf 7969822193439333613606) (lf 122060489179290) (lf 122060489179290)) (lf 3277151)) (node (node (lf 5838921751) (lf 117656200593460) (lf 5838921751) (lf 5838921751)) (node (lf 14161584323) (lf 8191093036038052151308) (lf 14161584323) (lf 14161584323)) (lf 57731273498697) (lf 100064886702132)) (node (node (lf 12819095707) (lf 9150611991234194735176) (lf 12819095707) (lf 12819095707)) (node (lf 119310502109321) (lf 7231916391796985692180) (lf 119310502109321) (lf 119310502109321)) (lf 7986798647) (lf 126452293746699))) (node (node (node (lf 2483101701) (lf 6442876968) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131661) (lf 6051198663690790535176) (lf 26941055131661) (lf 26941055131661)) (node (lf 122610110881991) (lf 882793494874718240) (lf 122610110881991) (lf 122610110881991)) (lf 3178801)) (node (node (lf 1302663) (lf 100064014286892) (lf 1302663) (lf 1302663)) (node (lf 7010591510958326464662) (lf 792708308187611144) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610177982622) (lf 7453340383171314171946) (lf 122610177982622) (lf 122610177982622)) (lf 3162479)) (node (node (lf 3825393673) (lf 900819989488533558) (lf 3825393673) (lf 3825393673)) (node (lf 125908377182403) (lf 5903633724897170210836) (lf 125908377182403) (lf 125908377182403)) (lf 62129453998121) (lf 900819990360948790)) (node (node (lf 11476967587) (lf 963886874932985940) (lf 11476967587) (lf 11476967587)) (node (lf 112713499443340) (lf 8191048005539336503318) (lf 112713499443340) (lf 112713499443340)) (lf 16712122552) (lf 8456044572))) (node (node (node (lf 73735) (lf 117653516009512) (lf 73735) (lf 73735)) (node (lf 7449600047) (lf 6272568599774962565128) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348821) (lf 7969759141945038684196) (lf 53332287348821) (lf 53332287348821)) (lf 3473723)) (node (node (lf 11879456909) (lf 8456503340) (lf 11879456909) (lf 11879456909)) (node (lf 8120639529) (lf 6124985642184786214924) (lf 8120639529) (lf 8120639529)) (lf 1603338648727339044) (lf 3383707)) (node (node (lf 50031738724379) (lf 1116992771602710582) (lf 50031738724379) (lf 50031738724379)) (node (lf 56630687899719) (lf 7231817312605183361044) (lf 56630687899719) (lf 56630687899719)) (lf 132507192058063) (lf 9329164346)) (node (node (lf 125355399856260) (lf 1117010363385905238) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040714439) (lf 6789149499130388987926) (lf 16040714439) (lf 16040714439)) (lf 3547567) (lf 136347495333916))) (node (node (node (lf 109960357789828) (lf 981902372551442472) (lf 109960357789828) (lf 109960357789828)) (node (lf 16174686383) (lf 7231844327605877866504) (lf 16174686383) (lf 16174686383)) (node (lf 119311441764553) (lf 972867686445547556) (lf 119311441764553) (lf 119311441764553)) (lf 3195211)) (node (node (lf 14161207443) (lf 963882476215304244) (lf 14161207443) (lf 14161207443)) (node (lf 1564857) (lf 6051225687487578062860) (lf 1564857) (lf 1564857)) (lf 108203214782563847118798918) (lf 9329164316)) (node (node (lf 1302559) (lf 7896161336625625464904) (lf 1302559) (lf 1302559)) (node (lf 57729259987013) (lf 6789140490831622602772) (lf 57729259987013) (lf 57729259987013)) (lf 2023651) (lf 1026938371845161046)) (node (node (lf 1035927981531652230) (lf 1035953265466703968) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6107603027) (lf 8781505945485701529622) (lf 6107603027) (lf 6107603027)) (lf 3326223) (lf 981901273039798300)))) (node (node (node (node (lf 1204359) (lf 116553870049320) (lf 1204359) (lf 1204359)) (node (lf 57728185999369) (lf 5460866824533992112136) (lf 57728185999369) (lf 57728185999369)) (node (lf 972894631594852500) (lf 6493992592248802672672) (lf 972894631594852500) (lf 972894631594852500)) (lf 3309863)) (node (node (lf 647185) (lf 8456585256) (lf 647185) (lf 647185)) (node (lf 101717107957927) (lf 7305658325498614562824) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332690034775) (lf 8191210143922015158310) (lf 53332690034775) (lf 53332690034775)) (lf 3391845)) (node (node (lf 819742003734659206) (lf 126450683084852) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15235342531) (lf 747674510937079820) (lf 15235342531) (lf 15235342531)) (lf 62129454243881) (lf 116557292929076)) (node (node (lf 14966841503) (lf 9150666034429723279432) (lf 14966841503) (lf 14966841503)) (node (lf 99739700883462732043010058) (lf 7305739396888977145876) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16712130743) (lf 3489988636))) (node (node (node (lf 4630618117) (lf 8456142888) (lf 4630618117) (lf 4630618117)) (node (lf 1351104630041640972) (lf 6789068426640514777096) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 135804250415255) (lf 891800694129475616) (lf 135804250415255) (lf 135804250415255)) (lf 3309873)) (node (node (lf 1695903) (lf 109959619084332) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651826838) (lf 8781532959386884407304) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1859683) (lf 855780693203468336) (lf 1859683) (lf 1859683)) (lf 3342703)) (node (node (lf 3825475605) (lf 8043744286519220420662) (lf 3825475605) (lf 3825475605)) (node (lf 117111478853765) (lf 6493929535256949604372) (lf 117111478853765) (lf 117111478853765)) (lf 108807751456828358694338600) (lf 100064618610742)) (node (node (lf 12013854883) (lf 981901275455766612) (lf 12013854883) (lf 12013854883)) (node (lf 7449731147) (lf 6789122477532624715798) (lf 7449731147) (lf 7449731147)) (lf 1040505) (lf 117653515894812))) (node (node (node (lf 1122439) (lf 8456192040) (lf 1122439) (lf 1122439)) (node (lf 16040468655) (lf 7305586267904576503816) (lf 16040468655) (lf 16040468655)) (node (lf 5973401673) (lf 7305703376888051138596) (lf 5973401673) (lf 5973401673)) (lf 3309887)) (node (node (lf 1187977) (lf 136347898544172) (lf 1187977) (lf 1187977)) (node (lf 1414164371814629418) (lf 7010429357724455305228) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 15369781444) (lf 9060122652)) (node (node (lf 86871821664394) (lf 116554675683386) (lf 86871821664394) (lf 86871821664394)) (node (lf 98531217821735768226848774) (lf 6125039689778361270292) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1080995317645164718) (lf 981894679258415176)) (node (node (lf 1368103) (lf 8855473100950141190230) (lf 1368103) (lf 1368103)) (node (lf 16174932169) (lf 747680008495218710) (lf 16174932169) (lf 16174932169)) (lf 3293449) (lf 963870381587218460))) (node (node (node (lf 352267) (lf 117656200593448) (lf 352267) (lf 352267)) (node (lf 3959857203) (lf 8191075019440519381000) (lf 3959857203) (lf 3959857203)) (node (lf 119311374647496) (lf 7453250308979743342630) (lf 119311374647496) (lf 119311374647496)) (lf 3539277)) (node (node (lf 3556941843) (lf 963886874261880884) (lf 3556941843) (lf 3556941843)) (node (lf 1515697) (lf 7305604284502109274124) (lf 1515697) (lf 1515697)) (lf 127008828350631) (lf 100064886702120)) (node (node (lf 6375612447) (lf 963880277863219272) (lf 6375612447) (lf 6375612447)) (node (lf 57729259986953) (lf 6494001592850987663380) (lf 57729259986953) (lf 57729259986953)) (lf 1859763) (lf 117657073336406)) (node (node (lf 22542605918217) (lf 1080990361923141728) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295916739) (lf 8191246163922941165590) (lf 14295916739) (lf 14295916739)) (lf 3293463) (lf 116556688949276))))) (node (node (node (node (node (lf 155659) (lf 1117010363385823260) (lf 155659) (lf 155659)) (node (lf 31338833174537) (lf 1117024657037197408) (lf 31338833174537) (lf 31338833174537)) (node (lf 14698569875) (lf 999881587628425238) (lf 14698569875) (lf 14698569875)) (lf 3195163)) (node (node (lf 1663115) (lf 126450683084840) (lf 1663115) (lf 1663115)) (node (lf 1387139475112869908) (lf 6789140484234552836104) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1794139) (lf 7969786164642314584102) (lf 1794139) (lf 1794139)) (lf 3539285)) (node (node (lf 46732801187861) (lf 1080980466318344244) (lf 46732801187861) (lf 46732801187861)) (node (lf 1597507) (lf 7231844329804901122060) (lf 1597507) (lf 1597507)) (lf 1108016365720846534) (lf 117656804573224)) (node (node (lf 6375596055) (lf 1026930672914923592) (lf 6375596055) (lf 6375596055)) (node (lf 119310502125765) (lf 8191102047635353419796) (lf 119310502125765) (lf 119310502125765)) (lf 8121147495) (lf 136348502524000))) (node (node (node (lf 1597579) (lf 126450682658856) (lf 1597579) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 6124949611188743929864) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 52232775720983) (lf 6789149504627947126816) (lf 52232775720983) (lf 52232775720983)) (lf 3162411)) (node (node (lf 1187975) (lf 116553870114860) (lf 1187975) (lf 1187975)) (node (lf 135802102669479) (lf 6494019600652427411464) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825364418639) (lf 8191327237512327004198) (lf 69825364418639) (lf 69825364418639)) (lf 3359079)) (node (node (lf 2214780949) (lf 1117018059967332404) (lf 2214780949) (lf 2214780949)) (node (lf 55531042086981) (lf 6789194529629104635916) (lf 55531042086981) (lf 55531042086981)) (lf 62129454227529) (lf 9060483124)) (node (node (lf 10805821584) (lf 8855401037858544992332) (lf 10805821584) (lf 10805821584)) (node (lf 981897982089117834) (lf 7969885233938512265236) (lf 981897982089117834) (lf 981897982089117834)) (lf 8121147481) (lf 117653515862044))) (node (node (node (lf 10000375941) (lf 963870381587218472) (lf 10000375941) (lf 10000375941)) (node (lf 4228259887) (lf 7969660047360073564168) (lf 4228259887) (lf 4228259887)) (node (lf 9076798002144061571270) (lf 6789149506826970382372) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3506485)) (node (node (lf 2214731789) (lf 116556688949292) (lf 2214731789) (lf 2214731789)) (node (lf 66524279136309) (lf 972852293282758664) (lf 66524279136309) (lf 66524279136309)) (node (lf 15369789635) (lf 891813888269008952) (lf 15369789635) (lf 15369789635)) (lf 3252619)) (node (node (lf 5972959241) (lf 963870384271835190) (lf 5972959241) (lf 5972959241)) (node (lf 125908377182341) (lf 8191029990041315360788) (lf 125908377182341) (lf 125908377182341)) (lf 1957999) (lf 116557561364538)) (node (node (lf 29140078370853) (lf 116556689047636) (lf 29140078370853) (lf 29140078370853)) (node (lf 1695943) (lf 6125057705276382412822) (lf 1695943) (lf 1695943)) (lf 925793) (lf 109955995041820))) (node (node (node (lf 2751602697) (lf 1080973869248479272) (lf 2751602697) (lf 2751602697)) (node (lf 16040452263) (lf 5903651732698609958920) (lf 16040452263) (lf 16040452263)) (node (lf 66526426865737) (lf 828752498369429540) (lf 66526426865737) (lf 66526426865737)) (lf 3162439)) (node (node (lf 1543675923) (lf 100064014286900) (lf 1543675923) (lf 1543675923)) (node (lf 11732412989545260630046) (lf 8191020978444014092300) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1892455) (lf 109960223064092)) (node (node (lf 18143888236565) (lf 7114326074) (lf 18143888236565) (lf 18143888236565)) (node (lf 7896134315035445444742) (lf 7305631310497920057364) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16175186096) (lf 116557561462868)) (node (node (lf 88859811120685952419553286) (lf 1080983764853325914) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 131955221430472) (lf 7969786155846221561878) (lf 131955221430472) (lf 131955221430472)) (lf 3293453) (lf 116553870163996)))) (node (node (node (node (lf 548899) (lf 136347495694364) (lf 548899) (lf 548899)) (node (lf 57727649128485) (lf 9150621013826612281444) (lf 57727649128485) (lf 57727649128485)) (node (lf 1531270608053633044) (lf 7231844337501482516506) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3440925)) (node (node (lf 81000833945388945089052676) (lf 8456503336) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638441930791) (lf 7969732104954111623176) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610245001371) (lf 7231952430489609371686) (lf 122610245001371) (lf 122610245001371)) (lf 3539287)) (node (node (lf 116558232961156) (lf 1026938369496236084) (lf 116558232961156) (lf 116558232961156)) (node (lf 6644392003) (lf 6789140486433576091660) (lf 6644392003) (lf 6644392003)) (lf 1108016365720617126) (lf 126452897726504)) (node (node (lf 12819112095) (lf 109959619280968) (lf 12819112095) (lf 12819112095)) (node (lf 119310502125705) (lf 765693307493105684) (lf 119310502125705) (lf 119310502125705)) (lf 8523800663) (lf 1035953267681312868))) (node (node (node (lf 7158066364012550996100) (lf 3892740136) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11678343306) (lf 5534689829625983565832) (lf 11678343306) (lf 11678343306)) (node (lf 122610110882003) (lf 792721502327144480) (lf 122610110882003) (lf 122610110882003)) (lf 3440941)) (node (node (lf 1302667) (lf 8456142892) (lf 1302667) (lf 1302667)) (node (lf 105015642742935) (lf 7453277314084833198088) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245099679) (lf 7969786166841337839658) (lf 122610245099679) (lf 122610245099679)) (lf 3309929)) (node (node (lf 2214780937) (lf 136347898544180) (lf 2214780937) (lf 2214780937)) (node (lf 125907571876035) (lf 7969885229540465754124) (lf 125907571876035) (lf 125907571876035)) (lf 57731139051561) (lf 9060728884)) (node (node (lf 2886000675) (lf 1117004865827848268) (lf 2886000675) (lf 2886000675)) (node (lf 13758980293) (lf 972858890352525332) (lf 13758980293) (lf 13758980293)) (lf 13872496543862660726840) (lf 126450682626076))) (node (node (node (lf 13221666949) (lf 1116992771199516712) (lf 13221666949) (lf 13221666949)) (node (lf 7449468971) (lf 5903633718300100444168) (lf 7449468971) (lf 7449468971)) (node (lf 9076798002144061472918) (lf 7969741127546529169444) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3522871)) (node (node (lf 3288604689) (lf 1117010363385823276) (lf 3288604689) (lf 3288604689)) (node (lf 3825639465) (lf 5682263784414951669772) (lf 3825639465) (lf 3825639465)) (node (lf 1876069) (lf 999910174930747466) (lf 1876069) (lf 1876069)) (lf 3187075)) (node (node (lf 10330573028832359645192) (lf 1116992771199860790) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 8412670170696942895236) (lf 6125012668180596998164) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 110620845065368920025317422) (lf 126453166161978)) (node (node (lf 88255274378863047984037892) (lf 981902374967394390) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14966972619) (lf 7969732112650693017622) (lf 14966972619) (lf 14966972619)) (lf 3318163) (lf 125351036878876))) (node (node (node (lf 79174032212100) (lf 963886874261880872) (lf 79174032212100) (lf 79174032212100)) (node (lf 11215841098488869093392) (lf 6493974564656153624584) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6510288969) (lf 891802893152731172) (lf 6510288969) (lf 6510288969)) (lf 3293511)) (node (node (lf 14161191059) (lf 954873077803057204) (lf 14161191059) (lf 14161191059)) (node (lf 12819292335) (lf 6272568601973985820684) (lf 12819292335) (lf 12819292335)) (lf 57731273252903) (lf 117657073008668)) (node (node (lf 1279039888305635348) (lf 125352782102586) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8486466157489704943750) (lf 6125057704176870785044) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 811059) (lf 981902375839809622)) (node (node (lf 819750800901554310) (lf 1035947769519194202) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 131955087179920) (lf 828744801788035094) (lf 131955087179920) (lf 131955087179920)) (lf 3244303) (lf 954873077803057180)))) (node (node (node (node (lf 1204357) (lf 3490021416) (lf 1204357) (lf 1204357)) (node (lf 31339370061833) (lf 1117019159881777254) (lf 31339370061833) (lf 31339370061833)) (node (lf 119311307415701) (lf 8191102050933888303130) (lf 119311307415701) (lf 119311307415701)) (lf 3211559)) (node (node (lf 112159850864778) (lf 125352782102568) (lf 112159850864778) (lf 112159850864778)) (node (lf 93696104730989123407855654) (lf 6789149491433807593480) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 120410617757850) (lf 8191183122324250886182) (lf 120410617757850) (lf 120410617757850)) (lf 3318163)) (node (node (lf 84023517546408279781031942) (lf 119853210615860) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15235326147) (lf 738667311682322444) (lf 15235326147) (lf 15235326147)) (lf 57731273498665) (lf 9328607284)) (node (node (lf 14966579355) (lf 1026930674659786824) (lf 14966579355) (lf 14966579355)) (node (lf 14564270217) (lf 7969786154746709934100) (lf 14564270217) (lf 14564270217)) (lf 7986667575) (lf 136348502573176))) (node (node (node (lf 4630585349) (lf 125351036878888) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 6124985639985762959368) (lf 24741897609229) (lf 24741897609229)) (node (lf 122610110881943) (lf 7453376406470775062560) (lf 122610110881943) (lf 122610110881943)) (lf 3211569)) (node (node (lf 1433735) (lf 6442926124) (lf 1433735) (lf 1433735)) (node (lf 9076653869361651925158) (lf 828737105206640648) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610177917086) (lf 8781505956480817807402) (lf 122610177917086) (lf 122610177917086)) (lf 3244399)) (node (node (lf 5972877321) (lf 8043735279319965663286) (lf 5972877321) (lf 5972877321)) (node (lf 117111747322053) (lf 6051207677487115059220) (lf 117111747322053) (lf 117111747322053)) (lf 66527500509225) (lf 954863185889493046)) (node (node (lf 12013838499) (lf 8855401042256591503444) (lf 12013838499) (lf 12013838499)) (node (lf 1695823) (lf 6051252714582900473878) (lf 1695823) (lf 1695823)) (lf 136905708208312) (lf 3490021404))) (node (node (node (lf 188423) (lf 6442926120) (lf 188423) (lf 188423)) (node (lf 11879702699) (lf 6493929528659879837704) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882133) (lf 8191120070829955956772) (lf 66526426882133) (lf 66526426882133)) (lf 3211583)) (node (node (lf 1187981) (lf 1117018059967332396) (lf 1187981) (lf 1187981)) (node (lf 16711622839) (lf 6272559594774731063308) (lf 16711622839) (lf 16711622839)) (lf 1603336999258325028) (lf 2684583943)) (node (node (lf 85232590831888008332066826) (lf 109957605818426) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 98530627489893313900199942) (lf 7305604288900155785236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 132507192058031) (lf 954873081225707592)) (node (node (lf 125355399856260) (lf 117656200675414) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040845519) (lf 7305658333195195957270) (lf 16040845519) (lf 16040845519)) (lf 3178761) (lf 8456142876))) (node (node (node (lf 109960827576454) (lf 117654187327528) (lf 109960827576454) (lf 109960827576454)) (node (lf 16174686353) (lf 7305631303900850290696) (lf 16174686353) (lf 16174686353)) (node (lf 136903762043093) (lf 999889284209819684) (lf 136903762043093) (lf 136903762043093)) (lf 3260747)) (node (node (lf 14161240211) (lf 112156629106740) (lf 14161240211) (lf 14161240211)) (node (lf 12819308721) (lf 6125012663782550487052) (lf 12819308721) (lf 12819308721)) (lf 108203214782563847118798886) (lf 9060122664)) (node (node (lf 2214846491) (lf 954873078608461896) (lf 2214846491) (lf 2214846491)) (node (lf 40136939708425) (lf 7231862348601457147924) (lf 40136939708425) (lf 40136939708425)) (lf 2023635) (lf 1035945571099918422)) (node (node (lf 8486322024707295297670) (lf 1080989262411497568) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107619411) (lf 7305793441184017317910) (lf 6107619411) (lf 6107619411)) (lf 3211543) (lf 1026937269984591900)))) (node (node (node (node (lf 1335431) (lf 117653515894824) (lf 1335431) (lf 1335431)) (node (lf 89464347826477860678582308) (lf 5534653800828964536328) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 117112082825364) (lf 7231862355198526914592) (lf 117112082825364) (lf 117112082825364)) (lf 3326247)) (node (node (lf 647199) (lf 1117024657037197352) (lf 647199) (lf 647199)) (node (lf 101717107957911) (lf 7969741112153366380552) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825498701915) (lf 855775195645329446) (lf 69825498701915) (lf 69825498701915)) (lf 3424613)) (node (node (lf 963857191810515078) (lf 7114326068) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 15235375299) (lf 6789167508031340363788) (lf 15235375299) (lf 15235375299)) (lf 66527500755017) (lf 116557561364532)) (node (node (lf 8191210140627843104918) (lf 1080973870188331080) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99740291233317385788735498) (lf 8191183112428646236180) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16577781975) (lf 100059182333980))) (node (node (node (lf 9463472261) (lf 100059450884136) (lf 9463472261) (lf 9463472261)) (node (lf 1351106279510409228) (lf 7010429355525432049672) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 122609976631495) (lf 8191327234213792120864) (lf 122609976631495) (lf 122609976631495)) (lf 3375413)) (node (node (lf 1695919) (lf 112156629106732) (lf 1695919) (lf 1695919)) (node (lf 9076653868811560468630) (lf 8191246156226359771144) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6913040483) (lf 8191246178216592326704) (lf 6913040483) (lf 6913040483)) (lf 3482023)) (node (node (lf 5972959253) (lf 963870382258569270) (lf 5972959253) (lf 5972959253)) (node (lf 125907571875973) (lf 6789077440436839301140) (lf 125907571875973) (lf 125907571875973)) (lf 108807751488355205353373736) (lf 100064887046198)) (node (node (lf 15235080355) (lf 1026937269984690260) (lf 15235080355) (lf 15235080355)) (node (lf 6375989319) (lf 7305631311597431685142) (lf 6375989319) (lf 6375989319)) (lf 1040497) (lf 125351036813340))) (node (node (node (lf 1237127) (lf 109957605818408) (lf 1237127) (lf 1237127)) (node (lf 11745452199) (lf 7453160220494521352200) (lf 11745452199) (lf 11745452199)) (node (lf 8120901719) (lf 7453277329477995986980) (lf 8120901719) (lf 8120901719)) (lf 3350935)) (node (node (lf 11879587985) (lf 954863182198259764) (lf 11879587985) (lf 11879587985)) (node (lf 1414164371814629402) (lf 7231790286609372577804) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 15369781412) (lf 9328558108)) (node (node (lf 981871590588432522) (lf 117654187327546) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 98531217821735768159698950) (lf 6493974571253223391252) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 131407076245678) (lf 109960223260744)) (node (node (lf 56628540153895) (lf 1035945570495938646) (lf 56628540153895) (lf 56628540153895)) (node (lf 16174915785) (lf 8781397859094644441110) (lf 16174915785) (lf 16174915785)) (lf 3326217) (lf 100062001020956))) (node (node (node (lf 614411) (lf 119853210615848) (lf 614411) (lf 614411)) (node (lf 3959873587) (lf 720650714149552136) (lf 3959873587) (lf 3959873587)) (node (lf 136354006221012) (lf 765703203097755686) (lf 136354006221012) (lf 136354006221012)) (lf 3375445)) (node (node (lf 3557007381) (lf 981901273039798324) (lf 3557007381) (lf 3557007381)) (node (lf 1515681) (lf 7969687071156861091852) (lf 1515681) (lf 1515681)) (lf 135805726941383) (lf 9328607272)) (node (node (lf 2080595991) (lf 9150548940839411433544) (lf 2080595991) (lf 2080595991)) (node (lf 48933166948361) (lf 6789149498030877360148) (lf 48933166948361) (lf 48933166948361)) (lf 1728691) (lf 119856096346202)) (node (node (lf 57727112241189) (lf 1117019159478976608) (lf 57727112241189) (lf 57727112241189)) (node (lf 14295916691) (lf 891795196571336726) (lf 14295916691) (lf 14295916691)) (lf 3326231) (lf 981902372551442460))))))
set_option maxRecDepth 524288 in
private def p21643 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17c6a8460f8d96183a345c6cb0d151a7e365869e8d5b1b1c35646998d9e360a339c6cf0d69198636786728c93198432446338cc218ca312c6610c49181633086048d1b1a6434646858d321a12308c6990c211ace35f86b28d531afc354467b8d7e19ea350c6bf0d41173636a85cc8d4f1b54353465f8cbe1af2358c65f0d61199632f86648d2f1a5c35d46af8d2e1aba34ac6b90d29198e36886628c271b4430945738d8a15ca2e6c6c10ae500462e6801085cf0b6c0c0824d05cd366e02c8d9a9b7716646904d11810a3442115c085045534360428d0c99b7018c66d4ce781c2339a04cc081013107be03081ee8747021c1d143a5810e0e920fbc06103ed07ce03081f283e301840f841f580c207d2116c085045908be042822e84630214118436980c60da208ec05f0239048e02f8122824b017c092407780ba01da04ac0810129024e0408092812f020404b412180be048208fc05f023d01ce02e807282bf020c0af415d810605720b1c08302c50dae031836a86db018c1b6436780c60d9a6dcc5990b6533e618c8cf8889f010c2274cd780c2335a6bec2691ad1350602f8d40847b08f4318c6450d7e18c26bbc4791aeb166c2d9426f848e033c1374d2980be063469444a3894a128c6bb82ec86df018c1b74d378802125a32ec6970cb918661288059030235f430c8d368c3b35d430e465984a2060416d8d3705da186630c86c70cb119e632f86789b6f00ac1a84db58106065c6d34db380c20634152811c9b63063406045f184c6157a068c05d008601ca051c5f1014500fe01f805d01a136be0218cea9b5b010c6854dab81c636a61e380c09b4f038c6d2c3c9018101be00f801900dd34a608e80171a51368e03e86509b43199c2eb4d9f884612ea2f6c0a30cea17b26cec30d1b0935266a480a29b37092c69b4d9981c636526cbc6690ceb1b4433a4d95810a095c06045eb80aa028c2f586cf0bae01b40018d7e895716ec25543a7810e0e9a6c9c06104b203026c8c4230ca1363e14a86509b1b133c0ea4d8b806602422edc5db0d8e362631c82728beb17d40514d87882e12126c2c541073d172e02a85ca8b9f173c1ae4d838bd6028a6c0c63504e535fe0ed81e29aef35dc0514d7d85b60b9a6bdc3b307d134be05d80b51a5d35e60ba82ea9a9335240f342eb8b760baa6bbc5f10cb71ae432d46718cbe19c26bac6970c15347668e8d6a9ae706d40e84d718bda028a696c0eb00be34b2112c2db0449247e2e2898e8da7018448f46418da61902316c05d008234a22f3c62d0d2e179a6abc08101aa355a6b7c6450c471afc311491f84b234ba44ec5c1123d2226444889c8be717cc05146818da61a02444c5c1111135b613e82869ad709f41424d3581a634d26b4c3cb0181359e1eb84b69abb01046ae4d3980be066469c46278d9e189a6aec05d1ab935960ce84b69ac7017406e838d00ed35860d784f303d1357e36386189abb03740374d4d8d8e176a328c0570146353408b46378daa1942314c6290c6e09c2320c641050934f62b98d3d0d35355e02480929a971b443144d499a961862335c0591aad18560bb81690146023c2f586cf0bc11746064823904e1173e33880a30ba217d22e4c6150c3a17242e785d70cde35222f7c5ef0145172e05185eb0bde17242e585d70cd635266a4806c9ab71b1c3354d598c3a1a5c3374d57835e078a6aac30d08560d7a2f1c5e30c6f1b4431b4d53884612c26a8c04100dd353e04383c5018117e636385f89a9b17e46a5c6c70bdd18f62e7863c9a9300141ac4d35810234d2304c6b90c1134fe69f86149a8f099415d4d458d9e1852303c6d10c0d199e36786669a87028c30386d10bd90586041816081a303440374d4181d604722fdc5fb0d72186a69fc6cf0bad34f636a86c099ef021c67b4d3b8b9e187269cc2a30239076e30e80a30b9e17ca0e9c1d30032076a0b2c08302c934de0d781e082cb03c40b24d35808e024a699c5bd105534c603082651a5f06cc0f74d2d8332047203ac05d00e934ae00d802d03a101c602280709a5303640374d2781060592327c337083117562ea864e9a4b06f40df85809a47077c5ec4d2188f616ca68fc15502dd34763648d1b8da6190268cc0bf0971345e2ce82d70b6d1b0e67d802e8c971b54325469187ea1032341c1150531183e36185728c1b183c36586828c071a4436a860c8ba7174c3014d1580d6117453046898cfe1b543444d138c1e190e365864284eb09dc13a80c09a23070c131822c87df165c22d8115085908ae130822a87cf0f9c05683ee9a1f0fcc2054d0d836a08aa21fc445087e03e2685c05d01b601ba1d0c3190741342604383cd06320e9a683c1090052075a682c2710c2a1b3c31a4d03815a02f40d34d0180c60da42cf836699ff19b467ec6b90bf533ee0db81b90b0133e603183cd06cd33de1e783a699eb166c2584cf387ae0302678c5750af6112a677c0d919db06340d34ceb81b233a602e806e99cf0f241f6444f80ba036c03943a1810e0f341d04449889e15dc2244ce58322069a66ec0870626337225ac3c700c60e141888368896312d405e84b099c70644670c3c9096d337e02e83c7071a0da2038c05d01ba0e4c0384cdd875e0f141d04cdb878e0e341b3469d8da61a720afc0f702bd33661fe83ff005d335e0dd825f03ed335624e83f70915) (ReplayFast.packedGroup 6 0x1e64040808501061cc438a86fd0e0a09f414386470ba618441f8816f03461cfa0b7c16f02a20554035873b0e6a11ec70843f188a604cc708816f02aa1cea16fc023002a04240528ce905821e64040808501061bb416f87310dc61c5439b827d050e191c3428705085a1d14043808307e20fd424b873a8e0b2cec3b782f916811bb6376810101fe1c7a376c6df020a1bb216fc2df0046005408480b1004a07bc3cc80af014a1bb40d387048ecf165c08a8b3b05311c1638280a5002a33a43ae81a30ecd0b7e0118015021202c401281ef014a33a41608799015e021404182df0dca1b7c36d827f050e18fc323864b0d0a10b43ae8b33146e28bc14a82f3147d2cce13f812f028e2cec14c856908191d765ae8a33166a0a541018b6305ee2d7a216c0a5015e069a16fc023002a042416082df0e2e1bfc13d82870c8e174c342842c8e8b10340998137146510b605780a50e9a069c23281a31c4205445b4874900d611e43a242df8046005408480b1004a07bc0528ce905821e640578081010610b416f81a70ede2ccc23c875d02aa28c40978b4a8ebb1c2c3bf875d034601ac5194b33966605543bf8465196b068c5b44b33810628c409b8e568edf2ccc566816916690b7e13f8085010632d4143863f05be2cec08a82950ede05545a74b3b96760b6c5994cb581061c943918155022a2cca16fc27f0c9618dc16f81550ede1a0e2cb8682885b02c401281ef010e020c69b8495092e126c1f8827f0046005408482c1015e02940d3842d196a0a1c323868508ca1032216c42d0ee5397e1f98459081932d6052801519d21be40d18c7d96ba28cc1058b6c885b165c08a8459020210b4344840c97c7088c1cd8cb517c60a5463e4e5d87ea11940828e5b881a39661438e518c921a1a6eec3fb092d1e660578ddc8f131e242e087988cab1acc32a4df58392388a606c78105c61cea582c3b91be92be657c8e5116c605ac5824af995f2303272bc08101062d64609816d15fd3956342840c9a6f021c0418d369ca7166c2db4b538b8a1d3257ccb5302da2be2728c16702d22b72585c16b1615393e12f81bb03e1393612c8e48838307040e185809c9701f412185f29c9306cc0f84e47897202a41f5439f87720c341af8d97073d391607183ea9c870ef418684f306bd3906279835c9c7f386c1d342018436080464c4e3d84a206242f74195832a057271dc0df031e030210cc0df0322030210bc3d506d908061008ab5040e322a100c2190402085c5514e3780be38da26bc4c109ad38e65728137159938de03184489c6b12241ce4e33809a043a718c08504c20302073c0e701d22b3a717c051005d38b62d085809c570f0427583589c53064c07881248f0b0f343c24e27968a2d1c21a8b429c4b035404a4e23897e1352710c3f308aa103270fc6a70d3538762ce85b49c371004249411181da0572086c111002e043270cc3fb0c9d385e1fd84188f2b11dc708478586320da21a9c7950b821e121a4c34900360d4a70ac5b30aea137a709c649050938461fd841a9c1f0fec20f4e0d8682107a705c5a305710c562bd84df09ba014418a834a9c130fe420d4e078682138a702c33b09b9380e264802e9c031324263802e8a8b13042a24dff80b219bc6ad8d3b0bde00240f14dfd80fe0ef434c4dfb802e07426fcc311070e0d9a6fbc04b01290bb616d82ec9beb0c341be8da186b236840364df3832203846d24cff80ae10ac3608cff022d37c601b80cd04360e04036455987961562246c19301e205720afc48d02bd37be05680ab0ab537b60c9811c9b8b0c442228dc49bd705740b080f70921089e11981ad044d37a61cb8076855310ec1c58121055234126f3c56507d913fe24384b089f313e427f85809bcb0a5417342a9853e0aa46f1c31d0636160269fcd3f03c537861e383689bbf0e2c1b64d598c1e1a4c24541e59ab207926eec0230239376e188843b1a09376601481089baf066c08e4d399a72375600b8ce89b63017c6d84dd3897e135a6e8c0bf07d1373e12d819d1b4d33ce0ce8cf29b9b0c241ab4dcb8846047a6bec19900be35f26e4c11f00560d9a6e3c28d03cd0ac615882ab0b01153e12284ed0ac6153a679c26919e535666ac835c9b8b0f4c1b34d05878e0d9a331c311069514f667d81d488af091427685631a0a078a195c1e30c2e187c33186710d620cac1ad84570a79370e21581169b8310dc0914dbf86220dba6dec5cd0c7d36ae277830906b136761e3836e9b1709a4314c3d50181089e1218629044d36161c680d08d1b1a342b94d8381ae0ecc04a4317862e0c542c04d7f8c9618fa6b0c04119d10af615e811e9aab03841f44d51808633a215ec5a3056d0ad615a8579057935260f38d079ab20d6236ac0591afd1b4602c8d488c2b031c30a45c980b6172232cc0590cb1089603e82248d9f091c13946cb80fe3612363c07f1b3912ae1e184aa8d8b016c6b046c18776355235fc04d1a0d1af60318daa8d7701e46c546b9809a0742036c05500d9078602c81e0812301e4048422780fa089a0abc07b02ad056e03d815a86b7016c1ad435980b60d62046c07901190d5e02d835686bf016c1af435d80b60d720acc07b02b1079602c81e483d301640f441e380b2078a0f3c05903cd045e02b8116873b01fc1ce408f80f2023a114c07d04510e7e03f839e8d6b)) (q (ReplayFast.packedGroup 6 0x2d42cd84b88c331c0c30c806300c2017c22487f7147229646008ca705ae1d9c1058cd094b3018402f8a5917b618643fb870305ae36e422d87838e7a1e0c0ef870c94b31fdc30c81371473018c02f805d158a298c2148abe8fef017c30c806308922eca3c0c6190b651c0e30c85b88def1ddc39c81df0e0d186605c80b500be01743fb84b908ee2ed430c8ac90dbb050436e86f7147a1c060988a2e8def017c02e813d0dcf049c52c46dd80be050402e8a4f146604ac538414182820514097813b167d05060a08b61026a2cd20a0c12902822ef230cc6f70fee2ed405c80b5097211dc031806100be186436e813b02522efc5e2870317711b7637b80b501721fdc25c8477014e2ed4564861908a6017c00e801302ba024c36e812f16761dbc37346dd80c62d9c5b687810e011866564805d0dba292c02f805d145e018451b80b7016a007400f82fd05ea28ec116815d147e081451c8a31052a18625a3c1e90bf6045a564c01d0026043a3fbc6f7003a004c5da87f702122d1a3fbc06100be1fdc5648bda8fef018c09787f7188630ec380c37d0e012d1e02f805d14c62fb453e4ac980c6017c6038bfd0e070df410587008def02e405a847908f612e45c38703168e2d8c18182d715922f0c37b4ac980be01745318ac9156608143b34b47816a02e425c801d0026043c02f805d168e298c5f6c12714912d1e02f8bf302762d1a5e1cb8700be2fcc1058c0696c7017c02e8a7d17e62f0a381c70308f602d405c847909722e1c0318e1d05be2d8c5f68565176a02dc05a82f306092ed605a80a7034d1c0e05a80b908f212e45f8870305be2d8a381c0b5017211e425c847b170e017402f8bf514c6301c10586f788f211ec16b87070e1a1c0c5da86890ded2fd605a80b908f212e423d805d003a004c5f982d7176a043c08a8a490ec604143904bf3970e04a400e801305ae1d9c087820b17612e1e030805f00ba00740098aa117b604a40878b8697e302e405b806300c2139c2ae8bed1952328c2758caa97db2fb466584ed19992fb627784f319a52ed639e85c10e812ece3bd85c10ee12d8e3c985c10f052d4e0fc8ab49697346c1434b4180c6018402f812f02762ce45a184ef16912cee097813b16920df47134b33840a2a12534ca6d040a29ba481c20b043630923fbc06100ba30ac53e820b18851e565b98b7b043628d23c0c06100ba31f23bfc1051ada191c3428e5e8efb2e6451d820b16f91dce7288d6c8ecf1c1c08a86fa8ebb018c0308755898a1432344c3f30ea61a241f74753820a38823a8cce90e9f00640f7474d848a1b522e4c5c903c51d2e0d5874984a6078a013c01b0042009c0168cd908391d1e1ea83688e8b30bc1018c2c8e8702b4055855e8e7f34940f7473b8912056a074c17f01d2045a38ec24b03d10c7e1e8831f07451bae37580ff020a1fda375c7cf0202240a36ec71d0dba0414375471d820203fc38e473787f21cd62d185808e6336741cc472b808201d2392c47b0c9d15a62b4856b1cb51c8e20084910f0a114238fc4c509b91c6e2d184468e2f0cbc19f802e8e17005c6db470580960262372ca97191e0ddc64841558982135470986a4821734fc036408382aa020c5a98752810705540b7870b010616d43988799016602c4057859b0b321c1467a87490e9e0bcc3aa871f0ea2157c2a6872305223322041c16f0e1605543988799016602c405780830b6e16643a782f30eaa1d442af854d0e2d020e0aa816f01061bfc3a44083884605543a6873102de1e6405980af014a005404183f108f61d2c25981a700e6127438d408382aa1e643a386e5015e02940408023002a020c0d3810b02021dba38bcbf517e20a3c5ef47158202397a0aac6db0f1205bc37f81548e13072426c415582aa1dcc2e0877c8deb11e472942df8b3216d20aac42305be05bc3cc80b3016202bc01280830e1212cc38a859903ee0bcc38f87170e460b8c60681550de91c8e6618bf30526327238fc71f0efe12843c0471f893a12943c6471b822a2fb45e1814514c51c5e60c8bb50526305a38ac16f0b691c2e058802503dd1c26211816f0b6a1c1605980af010e020c2bb84b909311bfe2cd85b48ae715cc342840a8dfb395432346f989aa1bce35086448de309ec07f82868ddf09ec14346ed96b605a4569416f82de1b6c3c44495816602bc04380831a6e12e424a46e983921b8e26084d48db717142de878c891714a426a442d8736122a16fc73f0b821d0a0b7c0b1004a07bc3cc82df02de10b436d80ff0e291b6e00a80a519d21b6a36fc4771ae91b6e1f8808301fe1c5c37c872502aa1b6c08a812d02521c8c23b8a688db7020c5d98a4d03be01ac3958dbb0e3510b61f88015014a33a437186db085a35d437781150dde1bc405980af0de612cc22d849d180105be16f8023002a04240528ce905821e64042808302de1b8c37286df0db609fc143863f0c9610b43748d750ddd1ba613f8766885b0fc437880b3015e11ec23b86e90dde12cc379806b022a127453143f1810e020c6ee416f82de008c00a8109016200940f780a519d21e641f886ff015e02943a681a703461d721f8c16f05be008c00a8109016200940f780a519d21e640578081010a020c3828115034e0fc45a5875d02aa1c243ca870a87e3068c099812f0ee611dc523416f85be008c00a81090582) (q (ReplayFast.packedGroup 6 0x115a048c03b01212af612c87508e77060c39d4abb87823902557c25b1c751efe0c884b8844b093411246cf819e1b3a365c3bd0d951b1e1dc86c68957062425546c5849e1b120dec1bd0f7d12060cb8480955703c46f646bb818a1aea54dc2611a191d9e23b876682bf065c0af4a8d89e6000a539c3c50745297e52f8a8d0406317a52fc1f903fa2aba52ec3d3086a37e252dc1b303dd29560828e5e8917072c2454a4d88ea1062518c5770b65288628b8df4943f09640fa47cf8a2e07241108e230d3a18820ebc029002e075a3dfc29d03e51e460d981f28f1f15f4286477586120d6a2e4c0d7012d09be119826e8007000c2e4476987ae359238ec1af0e391d7619384d68e932b245858c128a63149c298472994fe29940938a4a8a6714c44ca853310c114c629a853111291c1e1fd84928dc3160418b8669899a00ba30ac3111a09143e5b1820314b912061e7848f096d0ece1d984810f6e072c3df4481838e07243e743b38f361eb40e6879c873b142c28382b30b3e049205bc25903e102d6025809280a7116422d845f138900e62798748803f02d4287805f00ba007c1bb8668803f2ed402f805d016a143c1d98371017202dc053806100a6007c3838a53149e1b8452d83e915560ea41d78a1f14be00e41dc830d15361784330839d090e30ac526861504961202383c37d00be2ed45ed46e1816e017c02e801f00fa12061168a54816b0ecc09480b50766143c093805d176a2efc1ba8a74816b0dc455e8abb0a1e0ecc05c80a700c201745a08129177e120438380b5176a29b42778791171e1e3a05ac12906e202d4053806100ba008400e80130e520d343ae85a105ea0bfc5368a73012a057414a8a210dc11ca61b8812909021c1c209806300be01741d487290ed211445da83af17ea29e23b4c3710252120438384828e53167c24144818042004c1a78729098a1d7451885b109011ca6030805d177e1ca42778bb514d91ca63b481050e511c1e1b884770c3210ac5d58775177e14bc3834bbf80ba2ed453f4bab8172029c5c7c34107d12d0609383b2961306ac6164aff890e12ca564c16d02ce2bfa55ec3b302520ecc09683b300ba049c5da8a7a95770ecc07d86dd976a1b72555c0b9014e35ea287cbb507662aac07d8bbf0a1d2aae1d9813b0a1d29760fe8c5c8a1f0174031805f14ba0ecc5da850e953705b4063808e9493168c15f4a418b6615dc20d477789ba1d362bd841e8a1f049c53b43b380c601745248b090766143c3a68c1714851d361b880b9014e0fb4031806100be01741df8b4114822a6c52d8abb176a061c21584ef14ea1d3455585651592142c55e877708ee30623a6c4ef040a09140678dff06be002c007874c9683017400e801306ea04245254a3180c601842cf850c8cd30dd4532450f8cd20e04287806314622ed461e4a318cd20e04287806300be04bc5ff46c18b3e1142048c239012119a603183b30a1e017c5fb812f180d143e1be83770766017c287812f17f1143e5da8c3487670ecc1b880b9014e0fa21d9cb09003a004c1d98417021d0ece02e850f1492017c1d9842b145e0df45a443b39492143c334837d0cd20efc02f8b49075e0ecc0c38bab15d20c343608b4106bd1b06062807f00c22e2405b8053003e356c2f7824b045a2e3a334c05d07520efc030805f00a628bc51b83af148a0c3452584ef0d8219a433a839d090e12245188c2b816a0074693450f961201740318c2b0a1e290a625c6870c920a2a584c06300ba305c6258a431612291a625cc1718960df41bd8bae9897018c02f8b43026e2e9a621c1af0da930e637984d88cd7092c3354c2d83f21d32615c4171591292652486190f0e1e2e2de878a96130de45254a4980ba2c2430c846f182e292452383710172029c1f483a900ba12142418bfd07f2107c1d78a4500ba018451b80631486292c5fa84ef0f1e1e4260cc54700c60184275850b0f2214dc3874abd95960dd455e4c17803a004c0844c0d898a137a3c7c51f0a561e3a5f9c57b0aea11325a9cb5315452fc633a8616974b17043cb4b0996120dc40318ba517e20e0c1c08bf3181a2ed461c4c0d8c32018c6c38c07976a30ca5f9c38106e21864031805f17e6361c0978bf697e70e0c031805f025e2fea5f8c06300be2ffc5da8bf0974b2c241b8861900be0ddc1be837b174a2fcc5da812f18692fce1bd837d16120dc430c8d8717e62ed46204bf386f618641b88b0906fa017c1bb812f174b300c6c38bf896130dc405c80a716120ddc1be8bb1174a0fa41d783a917562fd430c8bf316832d045da8b6c97eb0c341dc80b9016a139c25c84b70846121c5fa835e9613018c287c05f16862ed40978b668a17143c2ba850a95fb2bf4608816b16112bf60b6816715f92efe031805f177e04a45b34bfd87f238325facd9707392fce2e28790944728845198a1d02d228c2510ca21144605ac5334a2182da059c5104003801e000c6d04bf1825e30f25f6c06b0a460d5456046fb85261bea36ec05f00ba1b725edc13b17892f1e2ce8bc385ae16d25dec10508212e1e2148bc696c7312c1068c848ecf166c3b34b3b83f207f45584abf979e2a3c0978c2094c7080c0a18b7294b3295c0968a3a8f032f640978c288c3318643818780947309ec0e584bf1c46165469e47f7826e2f1a3b3c06300be0fe422647038172) (ReplayFast.packedGroup 6 0x1e1c5e3873d0f161e1c00f875f1aee1dc430c806300c2017c08a87271b7634843c18ed50ecb10945eb47278f161e1c00f875f1aee1dc439e811500c2017c02e801d00261d94393810f020a2d2459c820b145d3b5676a878b0f0e018402f85990f062f542d88bd89daf018c030805f0b4231542be82be9dab0b3c3934ed386761c7a768c5031ccd0bb60c082ec812303240484d7984aa35e2531c1fd14c5341e2798d0700713b3e027834a8c1b03846b443f59a3e344c6b6421987ea0404206860d1a3d021e12e82188103020404383b49d9b04642268eb108953af608c82ba9b07327c6c14e798aee15e407c4cb3898e0cd426e497992f21392657c13b024e295a656c5010b0131562d0850c98a7132426f4b2d8b4639e211dc223047529c66338b2d046e32ca373c14114e21b9c51e4c1786aa2782366c6490d9a16ba594c59f182d2c7e6568c5304722c7a590c0871d792c4e5898caf165208dc6304b13962608cc11c8b2096272c4c11a8c549d97327c39a4ec9879212e228fc5370a3e226a39ac4010e693b1e02280749cf702a473d4ec58e86159a761c193023d3b060da82309d3b3a744914e818b7a3aea0dbc57d036e3a026e8c0ab1ba137ee0148dfa9d7f014426e4ebd862600ba75dc2d305aa20f274dc2d51d353ade75b8b69148e04bc5a24eb990e2077c4e04eb79d6a298409d8bc09d6b049c0948a7a92f30d2c26384de88c311842de8978856f0aec15b8199023d396e0548e5a9d6709a42af4eb187a60da215ec2bd05693abe73a849690bf170442f4ead8b42327c2c04eab933614844354e5f88e2397a10fc1c7043d3aa60e38d6a9cd303d42c04d838b46305a64fc281193d32f60258d82993f0a0c0174c8987920fa255cccbd1572080c64f4ab3955a10ac52b4aa19566322410d8aa0956708141058ab29ccf099c0f849c587d20f2c2b349799cd225e44e244558ed611543bd4a498b461014141858088c311847548e668ed31da425b84b10336292238dc71b0b4615fc15b44619342272c2308a0a9d53119c231898e92eb11944ba4ea7809e043a752c27d04f624c2234c4691309375e2268dd7088d3a8e0e681cb1051219e188836a8a4b14ac296852510cd3a862d085088e130c942978708858f0b1c16688e48ae315c47294e919d220a1274fc3630a0d0fbe2cb849d07ee0fba74ec2cf111919a62cf8581099619a274dc2cd10913a66296888e9d2f0cc420f475d864e33343ae45e18cc217826c3c1cd1b0d3a564de8e9384f60b1452a4c5f98be1d72748c6f309ad3a3e13d82c5020a0a1a346c4771c110fbe34683ee9b0f361c4574e8d82522f9a745c1df0f9d152668d860089ef130c2ca854907c3077c27b43d987b20f82314c0630c51388e28a8e229d1311dc6dc4e879bc60dba72ec27b058a3972742c2670e7d3a0e0828da09d03137402881d092eb11bc22d89749cff11a422c897c9cfb02b425c497988de25e273dc0bd07d1335607a81208d171a2c66a4e79880616025edc5b517b616e26eec27b038e377273bc3f7093a0fba52ac10514a939d61e783a29ce727a4738c5bd1cdf17144f54e6d898a1382735c361199138b62628e2c9cd31194234898c9ccf271c236897a9ccb11c44e34e6384da08ea38cc01f0e311a26250868892a716142c5858712a539867308919093a2452730c4a1093e242a72fc45f08e625f272dc0ad0965396605f80ad04f132a665483b49caf0c4c1d14e558aee104c2d94e53838e0a12723c1c5051539062868509190b0f541b3469387f23212345c68b0d2538f63798e22971f07345c74c8588ee321271dc5570a16389e12c856693d327a42e089f29c3b00ac00d81089c271684266858085a3129424f89d482a301ac0a842c7858e0b444254e0d84f60b141424e038b3e16026fcc5a10dc137d61fd8ded80a2013420f4ddd85860a126dbc9a10b822632665cb6319952af606d8abc9b4339642084d9d8d5e19ba6cbc5c513f5333666686a29b0f072c41548fb91f616f447c434589ca137c1a28e028eaf007c3ab4d7b84f60a126b2c5a1057534fe2ce847d0b65203e50a880e94ab396452a4d3d8d0e18140a84d37822a1a1c302814c9a2b071c4424cff858216d2669c0490131334646e85c111a52e3e0e5882296c717145b147cd8fae17043e64a158b8a2e3a4d8c9ab0b8226c2495ca150b8227e244ec89d125523de47d85c111ed2efe5df822c999b1a142084bab975617042e289ca943317144804815902a28642e08a02902b17142de8a04901f20542e0880e999724bc2e089229993167c2834cc386320f341d14cab8a6e147c4484ca9878a0e9a504c0ed021124b64968a090b7e16f45034a09925a28242e18a0a925b17042e385c51435248649689210b7e2492496c5c10b8e24b2651c02b0036043a1f0c3e101813276201802e990b166c2234c5f8d0a1a8a0b2c19302c9312e3648d1b0d020a1c2b8840c985b03841f64c2b898a30aa301c60302e530ae2cc85069833045468a4c17880a1602609c5c10b8a25ca5dfc257177d301e1aa8ba697f325b42de896a97ef312c2084bf58b8224225edc59b08f92efe1318566976b06ec12f822c975727142de89c6971f16f44084b638b7a2492100c0650401240e1e88e3e8e8b240c3a24b4180b238f2585c3c91c8d2b260c38cfe85db09341764457840a)))) (q (q (ReplayFast.packedGroup 6 0xdd47158d9d0a7531162bf857709ce13ac7438ae0988701f462140d181ba31141b880d0988b31140678daf15a13116574856304a630245f58d88981308145744beb89e60f046ad8d5f06b2003c01c486d875e21b254dc3af15bd2a062768205150201f456b8261045d2a0612286d5161206bc5698a9b15ad115e276800115010f361e6806309da08147188ad7035e19ac22b8d450466175c5698cc3075e2b7c6f88d851439042e0c4818115ce123c56740018002002408543d380c61b6c6f9855707a6339a5eece3914390f4e0c883d306c212e25cac66f0bba38ac002806c971b0664091843715ca0de4574431f87822bac679831f07c637ba5c4caab159e05dc0c08ad105f22b725bbcae916a707fc6d68ad2966b13cc18483c106bd2c765d58ccb020e203a58ccb77171a08cc5ca4439887210c42c04af1826e050c0a38b3495db3344553c5bd0b8a235254ac0a919d12a1e543823704662bc2543caed046a2f2a453cc9f1c151eee08d85a308951ede45387bb020a1eda453c0ff0202229a540c253041617aa516ca2d18ce32640fe8ab6945b28b410581ff150d28b66238215152d08461088c51043a2a02108c21104262a8a515c7f9020a1f42513ca2d152a28ac1028a26952b082c10d8b18945b2cac58e8a2c94d305043a28a690e522a541018aa694d329a4105821b024e2f4a534c59b040a049c52947458e8a29a453f4b33820a04043eb4afd836e074a3bec78b0279125625b8495018105063be81411496080c5c44aa7824e2faa54ac12717b905065998205146d04f65a9813d15fa2a9a09ecb53041e08540ff8a9482570504373813d146604ac527492781b601da3c4c3f91c051d263a489268db71b6c3c44bb18b8a1e32040c34101012d3619d8a4c9667082c10d8b7c9607166467f46b1846e08d45b945df8af215f4283453f806614fc5d886b10bbd0eb604583ac8ddb1bb45a64b0182d22d6a0b5cb01181205ac5ad4afd8416086c10a8c448c633aa411dc63104752b0e2778ac2950b05ac5814025802a00940e848e595fa2392514ca29150a28941198a2a950b08d411b8a848f1f15e43c744d195a6134456f4aa796662a02541c417069d1e263c48bc7010528a65148a8304722a9a3a6c3410e9a381a6d8c3d51b6134562e288e2971f20d448d81c9115523465c78d1511a11906320864c9c43047401481f69bd3155c2b34d6f8b420afa1f0c59507c11d8e3b18a1f0acd087e6b7821e8d4f1a9c31f4dc583960b0c13d81549b8710d467c4d83808e02626a4c0d9034d34f61a084189917360c017408787ae021a5a9cc8b16a62a4a645cc8b040607f46324c8b98a208346454d0788661cfa657c04f0831303e171827f05b910b61fb842c97cf03b40778492949b0fe45264af782da059c57b4bb389de09446a44a8d87822a325d8c0c500d92d66131822c96af0f1c1b64b07833612ea57dcafb02d6059c5834afb95f605b460748e591ca2b8241dc83b15a92d3e00d8072924f2b945ac816916d123965b3816916ad20ee5a7816916b90dce56f8ad515c20f040d5830906e6341a414c8951076073441448b3838e072449348a5914a23940e388b2914b072c0e488a4942714bc5094b1d84062c725d2cba5028e04bc5f34ba59762295a22acba5028e11525d8c13315612e96547813314a12d2e6fd8108854f07d40f882a71a492d260e0822c968704bc5a44b2196922ec42158ba88c2b0e1430a48bf861a0ee41ac486d878a395a3cbc06b14950d3600b834c8e03066c091413d827a1c022cdc59b195e28ea3c9c86d0116209a380c1a102821c0437341d980a200bc19a81d88ccb136c0ec434d80560d32098c12702622b6a2f4c6650bd11e2e06e8de88f0f06ec12f81ee8ef703c4761477982460484054801700e51dc61e6831906dd1d2e276874b0c3e1ac429d476d9bfe0d643b5c00b001e1b523b2c0eb02411d8e13381f48ec30664091475f820a2d2a3acc1070ddd076602881d88ea707ac0e847419182171445f473989960d8c286472f9a7a1042396c57f0af2112a253c4a701451c86202844c8e270144590470384c608ba37bc1bd06de3a1c01682a703e50216042825f01811b761c28dc48cff061c6e145cd872e0374644459b827604bc59e4455825e2f3a087cd6d1ca2388205cc0cd00d9004e38685c517661c3400980b90e59004e009845500421c34031806100be043c2cb827b022a007c3b8861909421d6423d876b07e604143a98b43167219fc2e684bd09e214343c9410f80261c345d2870d0c321ce416b86dc80271154386801d0026043c3a0877908f6007c3ac4455804211543af85b30f2d11562e0870c80431c342e2859b0e1a0084396872101731864250872e804300843b8859b0e1a00740098619017216c408786dc8173167439c859900c2007400980b90ec61bdc0878465020a2e1205cc06100be12843b084550f26348c38940218b3615dc386806300c2017c00f87710c3216742cc87030e721d64392847b004212843b087930e26077c3b28bd8804315dc05c80210ef6127c3b683a309211d860318061094210ac21387930e26077c65047598eb212843b047798f2e12843bc47418e1a18645d247398e7212843a0459b8b361e0e3af8771974a1c323afc5c50e191c9e094812714fd1c36393870c8e7b11e471b47278f16) (ReplayFast.packedGroup 6 0x346c88216837f06fc1aec38b037907b6105825308ad06fe18c80d915aa082c05e80bb0f0a33e468084e7037e2b7c01b838100da175c6a2866b15ae34242008b488353036456a820b04262b9c1dd8ae303520dc41c081ec835302741098ae7077e2b840d485d707762b8c03681bd006e0e2c0f6c1bf15bd028605080d915aa13bc1df81e715ce066c0ce8acd052a2b720d4cd450142036456a81ed09ce19ac0f18ad7035202ec11641ed83da2b9c109c19b0322084a147c18f0332084e0dd8ad083db02f424d83bb15c61e1418c8771071638e40c98e3e837f0ebc73d4149819e033456880151439039e124854e81b303640c68ad101ce28740df82a515b6052414740e781b2063456880bb00d206f40a28aeb15b60a940fa81390a02341a06cc21301b22bac0348a1c81b32b3405d80d903de3b441468ae104262874097813515a22b6c0c58191031e2b3c0738ae715ba07b433f428f8f162b9206cc0a9003233a45668a1d01b228740ddc12f159903660d981bb15ae0364568818b031e04d45678add15b60b6c1818ad715a62b64119881a83db17dc2ff8d4b0ce207b40d481b303762b4c56b822504660a3a0f6c1f11da2139c5708ae9077e0df42d641bf815202ec3a840d983da2b3405480bb037e28746748019008607bc56982a501b22b6a0dfc1ed159a063456880bb028a2b6c0df82a514b507b605d85b7051a07b450e8069025e01ac5758ad1037e062c0c881b31c92039c5738ed109ce2b8433f842b077e17fc338835c8b6f02a405d81ef003206cc67481bf1439154e1818ad0837f2b4c10a8ae8837b2b9471c8147031a2b42034cae9037a2b440c68acd1c7204d40348ada837b05140a38adb15ca01a61538547017606f456a8069159a0a940f781f5027206fc21d8cc8854f0f041e183bd15c22b9c571838b1b8506f6276820b04a605d40de8acd031a2b44065845706e20df41c08ae11bb62b7a0dec253025e2b440c8818f15ce2b7414a81e70c36196c6bc4069825e2b440c78add03222b9c2dd83c3026a2b6c0898e3900ae154c0348ae9037a0a9c35b8d5b0b5a019c435838b15c116b6215835c8aa7063c56e825503222b9c1e1818b159e01ec0ba85f50cbe2ba4153c18f15ba09540c88ae70b760f0c0de85530ac60a3a0dec0bd0176139c27581f1037a0a9c57081bf087231122a7c56304e50f3614681ee8713018c36d80c11c620904132825b15ae2b5456c81af1b16078c066861f0cbe153c2a083cd15c50de66748a1c85430f541b742918db60a4456e82a115ae01bc50e8ee10f0d01be3c3806f04250a46123825505210a86121824f05232b6457580e30796364a109cacd03db0054568878b1d8501be03880e304b22ba41528adb00de07c4685804315a613447368213106e2f1c1698894827307bc014812081b3084c574401587120364570801515d21b6c02e878b15ca01c456f8309027236bc67584d10032005c6d98acd08520a440f681f11cce09645758c5115b107b60f68e6d1be6112443c429199d6006457480711b5e134400a8787157a07cc736882482732ba406c8ae107121e2c5728379002a0a8456e8adb0b5a04e46948acd08520a44420884f0dea211a09ccae907121e2c5728adb0b5a03645708071002a36bc2688139159a33ac15980190b6e22547368e67113213ac575438995d20e2456d8213168d0e265748daf15a6083c147c30315b1036606c828e86570e345a78cde810f0a546cd861f0ce210a43ba401595aa2ba406c801515d6021c56c8dad00ee33a4569804503fe1e2c572838d06e5021e0438ae115d2158c10280d900ee36bc1b88389056b2b4c268874a802b2b5406c801515b2021c570828f871a01da043cae9040a1e2c572807115be0c241bc84ef048a03646748daf00622b4c26881ab065500563c5825d15aa1b6c06c808706060bec15a8db10029021e5728ae9060616e417d8adb15ba0a3c10485ad109d005602e82b5031a33ac00a8017010e1c6c08f42a1854233aa628c56318a10a865748265003207bc1578acd03e2011456f804315a60a8456d8da909a2084c7368ae106ea21841cb813915c90a8613282a10e9e33aa6d4c05d01b2063c36d82651b51392e1b8838106d20c4456f4d8b8db613bc2768ae11b162baa5a3cdaf15a51a5e273825f15ae096456c826715d6015c1208e4b0d2e2d1c2a98ef38ac62ba25a3c0bf017616ec7764009830a015c14a80070bde19446af800d03d1001e0038009168d173e21184e706e20d84570805b0b9d3bc6120825904b62b5456e81af052a184e0f485fb01d105ee0bc817b0bb32b341578adc839f073c06e8a1c839f06b40e2850315c22ba427380c3015a00d41be821500da2c142ec8ae301c6184c56c8233039e134418983af074539a60798e689ddf04bc50e4eed89722b9a775ca1d01be3ba60978ad09dcf2b6c772c2f715b93b8e097811d15993b8615782a1159a04d456d4edf86ba3b761be8ae89db7038406e838b15a228740a38ae49db3067425c4ed585ee2b6a761c13315c93a1e2768ae881b7017406d80c085a316f41684e3782f6091c34c4e2f80fa09342f74d99848a092c56c8d9915ad336e18c8cda9c1708745744def862e38ba6cec19b023d36262778ae899cf0374037482595ae2b4c56c8233041e2092661c30315b531462758adf09a2)) (q (ReplayFast.packedGroup 6 0x75450e801515a20a3e77986ce83ab05dc02c80f1159e01ec0e785ef013a02fc015800d03aa2b842798beb0da20dec1468dc115c90756222836f06ce139c1b885ea830705245408ae882ef027405f80ab01e22b3c07a81cf003a008c04d809f030605dc0c08ae715a22b746798015155e09945758a1d15b22b5410180ad15c22a341b8837b06ee2b9456f8c89086e0ebc24b8b06815b00341c48ae8813b0074011800d015a030431d82f315c2156c5758023003a003405680c1005602741e18ae7088a34141ec83e5161502760788acf02ee0a3c56a855b15d63a1c1478ad501e22b3c03d81cf0046007400680ad0182030c0ea809d09322b72179c2f315c6156c57581d50046007400680ad0182030c04e8add051e2b540788acf01ea073c01584f30782038456881770bfe13f2179c00d013a2b742ae811905e5157632f8ae10ab62bac1de81d50046007400680ad0182030c04e8add051e2b540788acf039e00ac1b784e70aba3bb232fc55b15d60a3c56a84f30cbd156e011801d001a02b4060809d15ba03d4079802b1d66156c27384f915c2197c57183e30745197e0ea8023003a003405680c10186027456e828f15aa03c456781cf0772157457385ff02ee18ee0708ad08bff01ec368876d051a2e322aec07b0306126636883d1851a0bca0eac023015a0a3c56a80db81b62ba2056c09d15ba0a3c56a80ad18122b645bb8a1d040e3b52056c3d103aa2b5c1db80ad013a2b741478ad501e22b3c0e78023078e35f41e48ae115d62b9c279818318850f46056809d15ba0a3c56a80f101ea06941e483c509320f4456783c515c60f245738489078e2bac2858ad5078e2b84279888087a3028450e8d3915b6082457441d5805208b204ec0f1159e0394014809d03aa18242ff83d707a2157457345ff83aa182404e81a501e22b3c1478ad501ea03cc01180290bfe139c27c8ae115d2036c0ab862b8302073c072802b05b6310c309c15b07720e9e24383a715c5036e006820504162b6406d8a1c8bff157c04e455d95c61cec16d815689fb124c1d344a992060a821d0c4450541075601580f301ea02740788acf030201ec0e7828f15aa01640d280a30046007400683b701820754573863b0c3600a46d380dd15b2287410182730ac21574273866b02ad07561df8ae109f23b6c3a341a5803a008c00680c31ad102760788acf0302039400e80230052003457581d5018603041e383c9078a2b845738ae30b76122404e86770d8e055e1168ad6813b0f2457383c515c6122404e86090d2a055c25481a51a062b420eacaeb01e22b3c0c0828f15aa016403d81cf03aa0acc05185ef0d2a356c27e842307422b8459a8abb15be0dc47638edd14390e8621180f1159e00ac00e8023001a111457384ab090e12245718de107b20e8227ec0f1159e01ec0e78181051e2b5402c82b30be634ec743828f15aa00a4006822d15ae1c741468122856703cc07883c307820ef45738ae115c610fc3b841d5801a07542cf85a1024507562738aeb01e22b3c0c0828f15aa016403d80f501e6073c072802b002e00a42c084c5045a2b5c0d782db05660894114854115c613f40518c430c12056c0ea848715a633dc0e48ae70b7625ba27ec0f301e200ac00e8023001a0edc1e183c107462b9c57083d9087e3412159c07b039e03943158d4b0c1235c40ad83c1077a121c5708d0915c50a3e0788acf00f603d407981cf051e0a3415782a515ba2b6c0c082b315c2016c1c982a915d62ed41e08ad705b613f4173c5f30cba0b9a27ecbb515ae005c00e8023001a030c0608ce9078a28745718e0b0a822162159c28f01e603d41598581005213f40f8450589fa14142c045b785522bac1e084e700f600340918ae906fa172c0c18b8915ce2b6c21b814b15c9153e07080dd0a033bbc5684393805207c2147c02903dd073e14781cf15d6093c1aecbb515ad073e1e5828f048200740118029001a03041168ad70486093456c8add01b628740f881cf15a63b8436942a989f632b2147cad5003a094c575800d07963662109c2f715b10796006811e83c3036c77580c0837f0a4c14a8ee6837b094c21584f30c2502e610180b883530f54006825d0db6036a0cdc25d1ad1066606e807681b334ec38e40a184162ba2034c371072a2ba46d58ade801b036456a800d143a2ba40508ad916a6003450e801515a2066c572806902662b32034c0a115b2003450e806915d2036456a80a9033236b456e8ad319d209440d5801b037a078a0cdc0a115b2003450e8397124d01a630f867100d22ba40068a1d01b22b541b88397071a0e4c5728ae115be13bc3ba8425085206a457340a195d2003450e801515a2036456a8175040a0914067806906e20e5c1c6839315ca2b8456f84ef06121db405083bf0c3e2b9c338819b06b610a456641bd89ce13bc66f8ae080d300340348a1c8353066c5664069815201da006cae901b22b540d4800d01962b440c68acd03222b9c0c78add037e2b840668ad9017a02a403481bd15d60e2c6f341bf852a082c277837d08562ecc00781e4801b06a406c8ad5041605d40068ae109de0df43b68251051e2b72006c0d915aa082c1098ae7035205d40df8ae300fe0d7403481bd15d60a3c56e8b411abe0034566818d08762b44642814500560aa456d400d84a20a5436881e109ce) (q (ReplayFast.packedGroup 6 0x2b540148add00d202dc0a48ad904b2028e05184e703e102de56e81ed15c2039402c8acd00d219fc2fc800715aa061c2158057039e19447178ad704be03c2034c00715aa03d456c8149051a0164566818703da126c01c8acf01ee00a40f981ef0d821a5a003c059159a001c14a815b15b9001e0348ad903da2b8405b8aeb09e6055c02c8acd030e10ac0e780e50146001c328415b80d22b6402c8acd05263b520abc1ed15c2016456680e504ae096c56b8add052a05dc33f40b780d22b6402c8acd030e07b4570842b039e039412e81a501e2194405b829515a204c617d8adc81e300a403e8156816f01a456c825d034a0164566818703da2b8421581cf01ca19440d5813080d30164566818703da2b8402b81cf002e052405b8a1d002a2b440788aeb02b617d4099867115ca01a403a415b805201f45ac8ad681e3052402c8acd030e07b4570842b039e13cc6048066816f052402c8acd030e07b4570842b039e080c04ecd8900cf37fc3b5835e807307b45708059159a015c0e7807b02fe027456a803915b203c40a484e700ce2b9c21583bf0bea19c42d6835f06e2003c18486d515be080c7638a1c80cf02dc56e802300720074078809d00b2054c73c81ed15c2019c1dc8ae3063e1432033c0b715ba00e456c8067001a0f4403d809d15aa0164566817f00722b640a480f109ce073c60486d0816f00e456c809d15aa01645668295016d00e601c8aeb00b22b3400e8023001a09740f0803907962baa078c03915d60f2c006803915d62b640338023003a1d0c06040b780ce052401480b705ce055a05bc059159a0074011800d01e1019e0a4803915d6027456a8059159a05fc0f68ae101ca0034134826315ba2b5c14a82db00ce0b9c0ad83bf090e359c5734039813a2b5402c8acd02fe01ec0f68ae1039e13cc1e08039037a2b640a482b5016e287414a82e915b906f601c80bf03da2b8404e8ad509e60164566817f01ca003412b825b15ae2b740d78ef105b60a540de84230d8a2b9c30b860715fe056a01cc1ed15c2027456a84f300b22b3401c8149014606fc56c403983da2b841e0809d15aa13cc02c8acd02fe01ec02b81cf0be617d469d8671016e07a456c8c090072003c08a835e83d30164566809d15aa06fc05b41ab852a3b9205bc1ed15c20f0402c8acd02fe073c03d80570bea19c42f98d3b013a2b5427986d103d2302400781ab15b20d64569837100d6113c50e40a383da2b8402c8acd01ca0074011800d018603041e483c515ce2b24571409d8052028c04e8149016e2b6204ec15301460bcc014837904be099456b8add013a0b9a1bcc0a307250bce0f68ae100b200740118029001a0edc1e083bf15d62b9c13381f701820a0c07c8407080a396a173c059159a01ec0bf81cf00ae0b9a051c15303da0164566801d004600341798267014603c61db80e98a9e0302051c05903da054c1798267034a13ec566817f00f62b8402b81cf01ca00ac00b801d004600a400680a319fa03c433f80e915ce108c1eb84bb080e3ab40f742f39cf2177c283857b01f10ba612d826115b22b5c0a4820318850ace02c8acd003a008c0068dcf01c62b746c9829515a907b600b81ed056601d450e42b380b22b34006812f15a203840d341ed80b207b2000c20b00021b420f6c38b071a2f720bbc5fb0e3903d612c80f180520f32050c651013b0a340f940678c1619746f24059839e039401580f1159e01ec04e817700ce2bac12e826904c6099c56c8add15ae2b540a482db00b2028407a8ae107422b9c2548ae30e760eec6a140f5813a019c575826715aa03d41318ad7035e073c00b80ab04ba2b640c18d8903c5060e101837881eb02740338aeb04ce2b5402c80f1159e09a456e826315ae0b6c12e8ad9029205dc05f807b039e039401586171abe181c30985ee814302740338aeb04ce2b541318ad7035e097456c814904d22b7405f80f1159e03d407981cf09ce13e45708ae9040a18ac30e81e280cf02740c18ad904ae096456b8ad503da185c03384e70cd62ddc0508a1c80cf07b430b809d03062b6412c8ad500b203c4567825715ae06bc0bb807b039e0acc6b882e915c200e45bb806714390ba604e818315b2096456a80f1159e096c56e825715ae0b6c07980bf00560dbc21f8ae715d216ec276897083db03c4567809d03062b6412d8add04ae2b5c16d825915aa06bc0bb80bf039e03940158d4b0c0e08a40ad8541074d060e04e80bf01ea03cc015802903062b540f68ae10a0a0dbc08c81f283db03940788acf013a060c56a826515ba097c56b82db02ee052403d81cf03da287402a83c1014618240ad84870cb60a3c13582f305d216ec1828ce315cd0bce0788acf01e603d40e78029054a16dc0f9428f84362ba20f6c09d015637520c1cc09029205dc04e80f1159e01ec0e7818315ce0f0c0f68a1d1d0e00545688059029217cc31e8c4315ae09841478adc856b05242798b0901a22b4a0f6c17700b203c4567807b039e17bc6ad85f31a7600340f68ae109e600e4368800f051a0d7c211812283db05dc04e80bf001a07541b88dc915d210ec1c18ae483ab07b457441838056005c014818307820ef41598ae115c6139c2228d050dba336c1b88adf143a2ba42b18df1056a17743578d8d0a75060e02c814902ee03c4567807b039e17cc31e818315ba) (ReplayFast.packedGroup 6 0xc042c6bd15c1000e1be800280cf005450e8007001a01a4033866f1a76371c08e406f8db603d202ec3031dd1005600a811715b1005606e808509ce0054570806f15d62ba436d805d000e00341e5807101822b7c133826304d20dd41848ad515ae2b743c582050cd62b9430f80870ce22b346e5835a810b037400a8ae115d2021456a84ef00de2bac36d805d000e003408b8ad9040a0f2c03880c115be098c134837515ae2b743c5866b15ca187c0438671159a372c3ba411780de2bac36d805d01eb003400e40f1808a33a2042c06f15d6339c733401581ba01bc57581a915b20f5457486db002a2b4402e800d01820904133826304d22b5456b8add040a06bc04284e703c6357c31c826f1b0a2b4a037cae900de139c275808515c103461198270810b0374195406f95d2358c038878b15ca01bc56a808515a607fc1b940859ac62b841e08ae900e22b7c1ba830906b219bc69d819900de2b5406e805d001a034456c808515ae2ddc33540859b2a095c078406f80de0d4c0cc8d6315c20f04574807115be0dd418483590ce2037402d86db002a2b440068e4f15ae093c042817b0bea052407a8ad8810b393c56b8ae9143e1e4456c8ad3041e08cc413406f9ac62b841e08ae900e22b7c1ba830906b2356c02d85470db60054568805d000e0034285806f008606cc01784cb0a0e0e742d08acd0da61e1c698817915b22b5c56e81491c5d01be2a38d630a16066457083c115d201c456f837506120d646ad80dd00b60054568805d001a2b4c736811700de1e1c0428ad907ba05242b1820f0e2205ec12485ee822f2ba403884d10332037436d800d104a03d66c9825901e30f7413c40e9800e0792072c04300e9037e0be8ad081b7061c0c485d881b300346c98007001a037c5688ee3016f051456d82a50375028e01a80c3028e01b4568820d01be2b62050c2eb15b9026e50e814915b2030c003800d017e097412c825715d62b5456b84ed041619ac30f867101362b841be805715760c34184842315c62b7c08f83af1c720e441f4409b943a052456c825915aa082c12e8aeb09da095c56b866b0c361a5412d8add00d20166003800d023e04742118445051a2b9c2dd84ab0cb2121c02c406981962b440a48ad9159a04d46614067801a030c36d814915b2066c57586bd01822b841e28057061a2b8a02ccd27159d015e1be8e2a8073003403085dd0c7a1b6c0608d9304ce2b6457581490436039a00ec0e30335001e0f68ae100722b3c00383bf07722b9c2408ae2800f0164566801d004600340038ae70136015c57583d701d1015e02c8acd002e019c56c805715a204bc6858a1c80af026c0038ae700ce2b6402b8059159a028456a8069039e07b457084f3001204c2033c1ed15c2028456a84f3000e2b9c04d806900ae016456681cf003a008c604806702f237cc568409b80ae028456a81ed15c2016456681cf0146026c05b8aeb09e6002456e825b04c22b6456b8c090cd6187c3388e43166a2b8c66e8ade813702fc02b80a115aa001c57381ed15c2016456680e50136052456c82b304ba095c08b8aeb15ae17f427980d8816f015c0508ad500b22b340e780e504d2098c56e8ad7030a0a546d140a380ae028456a800715ce00e45678059159a073c072848f15c601fc05180b715d609a456e81851b1d02de0518039159e001c573848f15c6121c02b80a115aa07b45708059159a073c2798009073e2b742a0826115ad028e05f8057000e2b9c02c8acd01ca026c0a48ad90566097412b811715d62b5c2fb867501e9015e0508ad5000e2b9c0f68ae1001a108c02b814900d22b6405f82b304ba095c2598aeb15ae13cc38e8bf101e9015e02c8acd0846001c573801d0046015c0bc8ad11be602fc3df405780b22b340508ad500ae0a4c56d80a315ba07b45708d89016e302410940b781422b540e78029188608ac56b405783da2b8421180a115aa001c02b8ae6814707b45708059159a108c0508ad5000e2b9c14a805780ae028c57580f107ae36240e780a115aa008c06d86d08147015c0508ad5000e2b9c01c8acf03da2b840e7801d09e6028c3688c091b6a2b62051c00715ce00e4567801d0046003403f8ae3079e123c72d80c080af001c5738039159e003405f805700fe02dc571405781462b6405580a115aa01645668057039e005c2f78d5f02ae2bac1318ad70306366a0abc1ed15c2073c2798c0903cd028e0508ad503da2b8402c8acd00ae073c12e825715d62b5c279807d03b61c72050c00715ce01645668057039e003405180bf04be099412c826715ae2b7456c8aeb00fa06140a485f50cf203d46cf815715a2005450e80a109ce016456680570146096456c8149039e097c56b807d04ca2b740c285ef1ab607b476f8ae082af028c050825f15ae01f40e7825915b2052402c8acd04ca2b740c28017025e1a5c50e85cf00e902860038ae70146097c56b826715d601f40e7825915b2052402c8acd00ae099456e81850bea19e407a80bf01ca00a40068d9f014103d601c8acf03da2b84243848f0d8e2b8a05bc48f0965028e0038ae700b22b3400e8023001a37cc1e48ad1018203747774069803a008c00680c31b49001e014800715aa01a413283cd000e2b54034826500b22b340c381ed15c210ac0e780e50146194403e835c814700a40514069800e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bba051cd031aa902866f1836a813f1484447409d8b8a26b204dca2d04120842043ca2d0422081c0fd8a92810b02140438a6f03fa3092043c20d03f229b2042cc1d14d6080c60d406f9c021382030c5c500c216ba034c32709a5019e2658e9e80c316144f5405d8396055202cc3610ea9015e02b8101020a1f4a02bc7fb01fe241a029c0530fea03fc47f4053820204143e5403980a600e42358471136900160028b2b162e08cc592403980a627540298465137100d668184b8806315dc2bf82b8800701840014015820e1dcc208400f866e1082006c223181d002e74c89fa8013035c0494007821a1b9a002c005196208dc6324005847208d462c4003836637ba000c0390002038c074800315c210ec5728015143a0004070814715a1000e56c800515aa091400a8a1d040603a421180070bae199c6a280031b12078c007835a8007001c2eb8ad9000a2b5412280e90846005450e837b15ca362421b800315cd001e003800d023a005450e8ad9000a2b5410180e90846000406180a7014a001c2d1800915ce110421b8ae506f6028c0368ad3006e015c67d8def15bd00261228015143a080c00083bf001205f431d40098002030c04e40058002005450e8007001a047405b863a80070efc33380010186005450e805506be002c07080df0d310006002800315c2018c000803515aa091400a8a1d0406052402a800d078e002457486db0182098c56b807d006217bc6218d4d09ce37c425a8ade806300240018ae100c60f1c00686db018209a4018400995d200245718aeb00062b841e38005000200d456a8245002a2874101814900aa00341c480311bfa18d4073403195ba0f1c006818503122b34573844509710026575800500062b84000803515aa091400a8a1d040605240188add00121dc43c2837107162ba471c8457088a06245734009806a000c570800115d600c456e800515aa005450e814909ce00241b881d502163422004c03500062b840008aeb00622b740028ad5048a005450e8203029233e42118009159a10ec2228ae515ce0624574838308ad015e00a8a1d000e00340a5811d053e2b6a018c00315c20f1c0028015143a000401a8ad5040602b2002c015143a001471c83b700062b84031800d054e2bac0188ae707762b8c1c58d4f0f0a155c1f64031854e2bac0028acd00062b8400a8435071614041e98216800b000c5708063002a2874000803515aa080c003800d023a047c1468443087611145728ae707860eec5758ae315d21b6c18c8d4f0706098c56b8d9b1a8a175c05c8df100622b7c64f8df90969000e003800d0006027c0024003802a28740008149006a2b5412282031b12000c57440058072372c01c805f00ae0ee41df8ae3000a2b9a02bc001006a2b541228015143a080c0a4809c800b0f2400a8a1d001a353c002837106ee2a6c1f44005800200d456a8245002a28741018149151a2bac574826309de2b5c335861f1a8a19c42eb835b000a02e201cc015143a2b3409a8adb05fe140201ac0590002005450e8035051e099c5758ef30482099c575825f15ae099456e8039017e052402b8d8100fa052400a8a1d00aa003431386610ce61a642a8818903020b945738acf096e08a42408487001e1b2c57140578482099c5758015143a05241e08ae1070a2ba456f85db1be100e600a8a1d02920dc42a08ae310da2b7c01b806d0bba18f47798272806b016412f8ad704ce2bac0008149002a2874574821b0ac600e45698227006a150431c8ae31a9a21b46f88ade8073000402c826715d62ba400a8a1d043601840a48007036600e43898adf1be2015c2ee40398366000400a8a1d0436016412f8ad704ce2bac05f80b100c2001c5718541007237c456f8051005e0c44570837d10c901660008015143a0174570828f00b10176030800d078e1b6c0604059802a287476e806115d200040a48015143a003436d80c107962bac5ca80578c7a039a01ac24301a1000656c800115d1007612b82788003005450e800d0db6000401a8ad500c203641e38ae109d60074575403580021b6c00684ed09de2bac570825d0c51000600a8a1d0002018456a820b0e1e0004031806100be1e3c01a85a10576017c566801500ba287201ac00100c2005450e8ad50416017c56680350df62b6a01ac00105ee005450e805f159a001c0068ed7026a3b8c2a98ada8003005450e80010416085410e8ad515a62b6c36980b70aa500060378aeb0db6005450e800d010a00d456a850b04a6019c6ca80c115ae026c12d807d0cd62b7430d8d5f0d2a015c02c8acd1c72061414a82a70001015e00a8a1d07020e0c56f8ae514ba0a9c5a08ae6806b01bc57586db002a2874003800d1b260edc0438ae1078a0f241488ae315ce015c3698ad3006a04740344057802a287418680570cda196c03f837d051a036c2e58069055e0282043c2590db6003435e40858db6005450e800d010e2b5406c82591c9a2b4c07a8035010903d600a8a1d000e0034065806915a236cc56d8e21023e052c2d18ae5086634940f84035802a287401a8b05078a2b8a043c06f15d61b6c00a8a1d001a094c0338d9501822b5c04d825b0cd62b7430d8d450d2a175c0438ae10782000a043c015143a392c00a8a1d00da00dc02c8adf1c720c441c3836880cf094c36d8015143a003405f83b700ce) (ReplayFast.packedGroup 6 0x16a43da883d01a221ca1c9c5a906f3041c6d0435986b20f021b2c85f10d50d8e30a850a86b314dc198434b8b7a0cce2e28950866316f42e2888e862b20f42e0883484f303ac6ce41eb8b4a120a0dbc4c50db632cc26e8e4103d606da08dc4db023509d619984dc84c713143aa83111c8106f61fc86db037a1c7c0dbc335036d097e1a084dc8007000c07a4229817602a413c41db81c609e20eac0ab017e0faa0dbc4c5068e0f5a001c003013f16f42e2809f1401039e0f88e671c4d000e00580030e3e0cfc1ee8c0d0b423b4c2d283df0db6039c1f2827505e207440db82b500b200e20dbc71f07ca37dc769810d067e30342d081d1056a1d546b78387091a33b43a48a1482f7168c766411b88261602033c57d00cd03060728ec709c9019e0db84de8063131c114401387c60f6c0604003800616f428f8eaa8007002c2d2871f181a014426285a10db6000c0098cb31c8207ac1eb40138026303418a81b71c59004e38f8c0d00a213142d083330ea63902001c71f181a014426286db0006004c65983f90725004e2d0834b062a12140ed806706c605ec22340038e3e0d0424286db0e3e3034028833306e613141bc85a102362924009800306b207542ab803107c603020ddc5c51401067e38383cf01d9058e0dd83310376097a076c3fb03da03b424b411b8aaa0d94283403182360bc42d087bb04c61cb4224840500620afc0b18503033e0c0c2b342758db609d46f480c087ff17140b543d9815239f2005c5bd0b8a002a1ebc35d07250f4e1ee83e501810ab625c8197092d05ee28184fb02f6046c15687351acd0f46657841a879b117c23889d6878b07ac62a439d88060e721e1cdb7078316f448f43bd8b82261a0e0c1c10461093e07f824e84bf097c4c840a78346116c05341a997ce06a21dbc2230a890e9e5f783a1831a048a1cfc45505270a4c6108137176d0a4e22a8a6a81ab035404b401380260a4a0d5c013035502c600980b080df004c03740e78026039a05bc013016d0e7600986688727004c7564389802638021c1c0130929076600981d886f7004c306437980263b2a1b9c013193d0d16009834486d3004c370435f80261c5a13ac01304e9030600980c0805f004c017435d80263362151c2a30ec1061e325818686b71bcc51043318a5a144c431425f8a42218212dc0990e0a011c20f422584be096a0d6caab0e4502361988418807700ec11b81ad011a179c112435983d63a821a9c0eb023d0a26734811e847f3944031c27b0511017e6398ac503fa329a010cb7d147607f45b9401f811608fa009c78306a6007c00986f517b5007e1a982d7003e018c02f870d0c32004c010849b0e7a11443ab87330e32100472e875a86a71d9c00943398a2e28e2195ce8d172d0ca652981f914a10c7e0428ba5028e04cc22a81f914a50c6e0fe8bd2861b28a45898137011105b63a2816d144d0bee08a8bc085e7083454f42ed85da0bcc507852f13310bce291851713290bb643488950a2a2262175c57d0af215fc2868e850bbd0ba613f827d11c50b9e1a0877685cb16cc16ec57509c10af62ba8e0485770ad40f942b99afe0a6a15ac4c90366137a159c5bd1b2d05ae4688b8e82cf1bb40b5816d02ce2bd2137ce6104de245a157c2af0a4a14cc4c9853711250abe157899d1426227a157c5310a6614a443442a78b7a1f02152c5bd11a908ce1198b0e853f16f43da41e98b1207a2149cb2d19150a462148427197d0a3e13381ee8303060417682db0cae181c0ac4273882e0432138c137185109be49284a5121909a668e85ae845308a467842659b0e20f40e481cb115d098e200844a84c31ac4000424393961194505407d80fa090c2f7425f8846397c22d898c80d30c9c666806884b7397c4bf846f13a909661ff810882cb34f42bd8e0682c3068c232821881ef058c0b0816501ee00ac05e836908a1095e0cb816082a311bc0a8424f8d9a35b2126c0910bc61742124c81108c61ff2122c133145d08ae59987fd01fe2422114ceb117e502c60588c9f0b46351c453422781fe0404474421d8ee61a4210bc9690a322592109cb6d1466086c5af421196da1c9c5e2405d84fa0172104c251049a31ea103c8a30403170444641fb886e123470d41ed81be125a0f4c58b0b0a251a0f3c5c113c107962e08982839f080c0e740678b3e019a0f0c1b90cc9076e2cf873883ab0f5c3b441cf84d608020dfc12d1d6906f61408e12837714ac65541af86220c6c20f41ab809a1b0a0d4c109021a013c70b40a18aea15f405041a584ca07d20cdc7250aee34820c4c59918561d54606826714b500d60c88034830f09fc341418586821c7a0c1c52303be32920bfc107082105ee2cf844c82f30af408e4177867213720adc9751cfe25dc22e89b481b7105c06d4157809e2a0a044c089150e2bba0aac4c51c05053622680eb1bad052645d85c11179051608a829a814f045405341318a3a13da08bc1cb0a2e38f4145410b984e2f540978a9681371884110403d807a0ca42f4808e810f026c04340f58b4a24b2074c4370e01039e2be828305021c5c26e40df82ba058c0cb849081b7013c651834e811302245438bc904722f8206cc089046a2c7a069ca2b020203fc48240d1820e2fda05cc3bb1c6902de0778c9c815b150c32a82dc812b034c0238094814f03fc162814d0a92)) (q (ReplayFast.packedGroup 6 0x10a62a18375070229da0a6c1cd1ba504c609886a70ddd03261b0859f029901f6064807c86370484091801715290a46660829117d210945f242458636091428781f909ea10a4529450f951610a452842458a1e08341018b868287050c5318137167106fe75b8af1048a06fc09f8a4e848b2bc41228a328a9331cc66081f9194d14ee22c845b10e10c6e29d842917960c6c52b431f863e0bca2a3ce250279151666a841a8a8730cc1be8a74865705041ac832b025a050c52b820514a50cae1958a9f040a2ac21acc359025a050c53245419462107229dc4f518b914ce3d887a10f521e6c3d18be30f3d14c601c852d86821392295c74d00710efe64883bf192d138602b822b0a96034a16ac35501162cba169c4e10f6907c616a82d28163046428080b103e114961a384e485a70b4c74e42d58b82171416a45018b4614021a2cdfb07110126049801700920d12290ce9d0b820b5645182cf125d0b4e16982d48143028443384dc8a3f170449444f789ee225a15bc5a1056d14664518517142d141e6898172840f081c28c8cca840f146474082cf040d103e283840e8a33167467f45138002098411c8b8a8867170441e42b188660ac20d7ce1d035d141e2e385bf111d14061418ebc89fb170411544fb92d216fc4b644e18b821eaa088ce1d0221134634e8e228783317c1e04495892a285a259c4b3142d0b5616a8834856f359407582b6881f103c450446b817602f42af42598c9e0964007446788d63992199c58b0665118e1ef892c881f170444543eb8c2205c21e9c00b0b7a2d8c2e285a50696223c6e2881487830c9c2074081868202021bfc2c307d502361fe808c857b0af469041b79da606da0d4c1a91c210bc6233840a849f16242d741bb84f609f441f40d181ba271204fc1cd104d00e606880390b4a093c17782f1125a1b6c1e94039849e0b3460680f501a206ec2d280390b46093c26f84e518a6039c2be833f057e04642de8bb1013d093e0dd8473078109261a38335080d06ee606800b0b7a3aec1248587037509262d285bd0b8a332c50a824f12d905fe5bd8b99041a292a0bdc3f91c120f4470e817b021103460bf80d105aa05fe1bf817f09c20dfc6068c5303e605fc12485bd0b9221cc4d187fd118e13444e4424986fe28640bfc17f08c614041bf800b0b7a172427d82488817041c205417f8a0213f4606800b02fe140e19084e4881715a462585ae82ff05fc36485af0ad6161c1bc87e082ff346c340817f08161e7c2b887b88a03345427ecb630b1603d400584fd0b5e1b2468d8759142913f623384630782002c1f284e51bee285427dc5bd11aa26b4447808b038e2c5a268c1df038e022c586437f859a134427d85c506fe11cc45d437f89f6002c1988c0d16c6169c2e281c706fe262449981df1bba09ec32286410c460a6c09b822086ff16f42e289ad09f62d8c198800b0b7a17142d2834b038e377432286230cf6203c606837f0442077c500437f86fe0eb227dcaa7181a0cc40058b630b8a13ec2d786c91a3637741a544fb8b0e162c4a644f99c3a03b227bc5c1110913d62878a9d03f22ab2270c5c51271134e467808b135113462e28e9a8997308c5e8812f152512ee07183e8813f0e2404f44b9817a057225bc1df044631fa259cc17134112ae472837d1445112e090803908fe3ada05bc02f016e03ac22544a98b362d7c53781291775002665480470011126e1308b7083ef02fc0fb4089811204a45144499897e13d470f84d4813b26c42de809c892b17044ff43cd8b7a0f320b0c87310ba223c44181610f6912061988206816702cc1f44359975e0d6456342a7854e0a5457c421184221ca2112c225144511c655f81fd0f010846108813b168505b60b6814088cb3b144e242018b7a080222fc8e514460ddc57d800108be05a45aa439d96520e74017429f853e1eca22fcb6506ee2d9a21fca3503f228da1aecc0102522eb2112c16703fa0a9a0a5c14b0449020620c808106b90c1622183048297397c21f4135826a325409b8bd4826b052c09a8bd888af16fc4db4447888e2a742758aa4888b31042228ac688a332141b142f385e62cec547820318c10bce64382f3189d0d3e027834e889b20ac2e08822889331cc660820d15890cae2248203065511265c2812917b1111e2768ac2877b221c2e0889a84a70ef44cb424b8496094c1288cb6888b04bc6014443815602ec0d34415882a16fc2e3898e88831704508443f88de11744ea443586820f9a20ac98b0b82267a208cd031859101e1c483730e6d0c4e1fd84030626125a201c3fb1d5e1c1a1f5c1cb1af50f6e262878887af07cc00c8074879f0484095439386ee2ada176c101020a1f1a018c4c50061058e0b182ec868b067c1a242b3856624aa13ac2c50de1067e263827482230ff474b40d984d60362067c0cf1c6d03b607683a3017a04440cf43178b020c5c20a8ece86b304a460142cd86761392153c83b15ee2a14605409f86be1372005c00b013d034616982cd1059002e1ac800b1da61c7c6068321067e07140e881b300b2000c0688d33079e0b2c15385bd115d0a9e15385bd118d0a9e153827b07250f3e2de88b481a316941e783d7059616f42d48ccb1bba191c34280d10ffa343c40440d181a22eaa1ebc0030b7a16ac2d4893b0fca034447340598b3e01621e7c5bd0b56) (q (ReplayFast.packedGroup 6 0x22dc123c35b06fd08262de896c83b7134c40341cf811220720e1c56504ba076a0dacc3d186a0ddc53f419388f6064c4f481b508f6203c23d83df199603fc66883fb04b626c404584f9000106d623d892c832711ec49683df032506863458e76832711ec0c98814832b022c283419388ea11ec0c989ab032a248c1cd89d51416163c252827d12d5065623d84bd098238144fc419388ea11ec2e089e108f6332c23d880f093a17040d180ff08f626c446e808b0c0610b20c7c15307d50636176814083170d542894181809a2d2a0becebf09bd05e60bc8d2b1bc105e66f084b5063a138a0b4c58d0b2627820acc4c709c504d624a887b06aa21a2085c1b5177d03be452882d1032073442540e384ca225c46c81c7125103862af8c6681af297c62640cf8592032a066c0cd058a032a066c0cb059220d2065c0cb040e21240658207059e238a065c5c1040e239c1678588803f18cc00f40c58b7e251a061c10101fe237a05ec5bf122501a63978069042a1d7205cc57b09b6107a03dc07b1189023e38f8c0d0312014433140378986153401b407b975601ec5e3893880f701ec4df8871011e25dc29789011b8a270a047c90110e201ec4df81c9138e35dc5e389b51272165c16481151c1a09ec31f864b05320b8c4ae407b92022eac03d808f175621c44bb8523015a2702047cbab015a21c45d58bc71272377432286230586071c4e08eb9011e08840358976815b2f1c2cc8db9098a303404a81891a562bf421c826680fb09c4536407b9aee26d4438807b0b0616642ce89c1127201f4480407b90e235dc4da85b5058202544e0859300f502562d98c0d0e3e131419f83870a1a024615a81d080f70b5c480807b1271023e6bb89b50b2e01f6161807b822a0ae203ccaab0e02153a036c833039222a202ac1bb050d00ee1ff855e806f088c13f80ac80670ab4258402f890e337200ec033184e00ec54b801d026a063401781a6803b00dc58d803b152e031402a80790066309c01781a719ca05d40c7818d192e32345ea806d06e20e2c1c88c91077e323c215830906ae356c2f78255048e082464d8c810aca0072036c03b152e00cc613802f034e110c01b8b1b1cf60ea41808c8100da1aec0488235188e343463d406d8066309c01781a700762a5c0c68bd502522dfc1808c81021a105c64785a70bc900ee3c58033184e00ec3168b7e807b043408480ef083100ee64a8033184e04b46778bd4806f00cc613802f034e00fc54b8055197a323c0198c2702ea062c0c8818f031a305464b8c8d17aa01ec0948b7f0602025464083a9076203341238c9306160eec2f680b8806700bc0198a97006e2f540938d6116fd00de0198a97006e2dfc09f8c95072e00bc03b403780662a5c01786b480670684032813b028e042c5bf8c9501d600cc01b843b0a1e047c15b80bd1bbd00de03281a1028e32540368c9702762dfc08580eb0196324401d8c15021a102420b8707191e1b9401b8309021238740238b1b02d2023c01e8c9307520e9201dc065034200cc09d8b7f021603ac0c9819502f100ce03281a1028e32540368c9702fa04ec5bf810b01d6032c02a857f0af215f40678b1b00f200cc061828d05560a046468571191e038401d8c91077e035c03e848d182901f664b817d019605a403e40d78176090414485ef0846356c6e6407d991a325c02a80d7045a31ec104807c807703ac21d811f0ef602bc60a8169011e324c18c8771035614246238b59007631ea070c0eb0ae201941b886e50876387468240c3819e2c6c03281a1028e32540368c9702fa04ec5bf810b01d6032c69687650a1e108c64883bf0186035e06b8571191d035e646807900aa37346ad8e2f0bde31ec12a87031935033e03281a102762dfc085804701d6042203ec2db00f6128c16d807b02b2060430484a680db309c13c8a96805f037454b805501ae2c6c019807901c2309c0718c81015202940a3810b0276167c64a8b7f06a603ac211843b086e32441df8c9702fa073c03685d71a9a199c067807d1b9a0d5c6468c7b191e0c1c15881c3009e00ba0e7c0dd152e03846138147192a042c054813b16fe0d4c21d80eb018715c4372406d8186073c0364279821604ec21b827916fd169e6a68df11931167e6138a97021604ec6a08b7e851f0ad4147459b839a166c26a423b847635aa2cdc6f31ad50b1e10383d3058d162e3d280ff1061141e07f82750346141a2c4c207107a0b14428458594aa2072176c2ed0f8e040447742ed85da03fc3f74245848a0bca047c30b075602e42f0808e8ae3105c7534513851a0454289456f86e22d5a289c37116ae2ffc1d087650ef230f45d4813b158106b60d68e1a8113022424dc513093515ae00c8dd88abf20a42af88b31d4622b22b1c27d04fe20b22afc8951166235a252c3f7094a356215cc27b03be0ae46ee4267898a16647208a5b017e099c1b38c2a8abb1c7c52e818887eb03fc0d183f4843f147413681df043e3772056c2e30159155e2ab89808ab7072c731862f0c861a7c729856f0915155e2e0897c88cf071c318424388ce090a2a9c34b12a91546086812a8a9f335424944279942109c5eb43b995720ee410d820b19050ee65548205153101fe26e84c714e5016e02d807f077217ba2a1c31b08f201dc03a80a9002e0472287c43b024113d6099813714fd) (ReplayFast.packedGroup 6 0x11c049814300ca0ba403e406588aa019454f813314a5018e09685b9008e345c1608093028604fc2b581f311c2077c031406580ca083403682f3060608fa036c137028e2ee41818bd280c7243c03680630fee313a09fc5b905fe345c2dc812d008e024c0a18225100624444ec80ff039604fa112cd170b720b0409680470126050c0df806500c6345c2dc82c1025a011c0498143037e0194112830701fe077c40087cf0f790896101813e82870a8c714876502420e8418d802903e608943f487c90fba200c400880903be072c1718c48812716cc2ba84df0b7204b468b8dfb02421e4406185b30aea0af408684dd00e2024c062c303037d024e086832a8043030c010804b84e216ca010c1d3008e04b406185b90582345c010806500c60104007809306060f7c02580c513ba276406982610ab5024e061802101260106086804104b1024e061812d1a2e16e4160802100ca018c101831b001e024c1ef80c48127034c09f406391c224444548e8b121d008668b85b90582030c096804700c600840498143066e0234398409382460f7c11440219a2e16e416080c3025a011c03180930eca0e8401040939a2e16e416080c3025a011c03182ff063d018e66b81f30f2207d450f83df003200a4055812119d20c34025c8cb00c622a2023c0c31a2e012c02381f303ea00640558092809716cc2ba81770b91011e01f80470d7e075c6ab812d1a2e04841954047807e04b4061804b048e050c007804704b1050e2dc810d037e0c0c0a142479a2e048409180170152024a025c03f048e012c2a342478b7200fc09680c31a2e091c174c3030279091e6c1873100560ba2096cd77018735d4096408581861f6c08287c280430084042413f96b62de40998b36804f0dac4338026825b155c17885231a2e01ac123830703be066407d8d17025a07cc014812106b104b654f813f025a29b41d08a52860f238407f87dc848f155c03582f10a4616e41608d1703320c1c2b581f31546077c47087dd127e11bc0d1824714f618041818d1b1c8e0bca183c06b0a46292a178c5570b720b0468b88031222250c13a80ff0c8e174c4e8824783460542110cec70e561082010c2f3027e00820a1c14305e5087e2e389f48407072c10140c580c603144a2824713b5031610f80c480c7233445888c90a3a077c13d8595097e072c245869b0d4a192c312864905360884094806285d304840df42cf822a0d5422e856f17f61d945d341a5834a07d450f83048593170442842b983be0b0c00e42b782d6038e2e080e283ef0dac1b6802d03ed0ad62e089de80c70b0c03142b1874607b205ec0bd12290ab62e080ac835f06bc1b34203838e2322088cd6d014100260888008828700840a182ad025a0ca2010c021087e08341018b6e855b050c52c407d80fa2ee2155c06b10fd0a661a082e702ca013401e42898b8a0282143c5c101410a0625f837f0396145c37c403d807a108213cc58b020204143ce42718aea05da133c83710720b5c28a83550a2620b20dac429036909962e08bc710a220f405387b484af14b40c082e6837b0af41b241b7837a06da10fc2c3043d095626683c482d3161c0b4423f80ca11c20dbc5a1036d03de12b80f68413170449a418b92ee17044bd418385e201ea056c183123a02b45b189230b322f0a056c183123a20d45b189231b72238c056807b1d1236ec486809511e2246c0b581d300d614bc08a8a930a862f42056c0a105d2238c44e8183123a22ac1118b63124602b448683f30b2e025448d84c10c1e194c6078924812b16646068095031334ac13340ad91c622740c1891d106a22ac0508b63124635dc4788925001a194c34f8709015a246a0c1cb63124622744558925178e238c01b80a082630dc4291806b01822a8a083c2c308cd028627d8bf90142215c10488eb020e35dc0c48dbb12be259c4b1807b04f2072c08283f307822562050c8570412041c4b28bf91aee02844af807b07e6082449888eb17f20ce40c58962820f2fe4098823f020e2594606818904ca34fa083c9570306139c0838857047e04c44ab806b04e203041328a92820f23ac0e28107047e255c60689650307148c42b4107826201ec3f58107047e255c0c1885701821e5a0c1c10d02632fe4098823f0dbe32cc5e38267014104c611f89690306345c4758857026236e44b24183847e060c262825f07cd060e4ab8477178e060a11fcbf9042f085c4b18bc704f1085e42b88eb041224c44ab8963042e2562104c209178e25aa10bc3230a5e072c61c837e826308fc098818b92620b0c0ef859509ce3a944af8115053619343af807b057a060c4ab413192621b7c03d8105058604c44b341838142085c4b289310316257a050c93112ca02844b1825510ad02864b28931057a1b7c4ab80a112be0d5442b87630305085e4b28969042e144428d896b12c60af44ab427991d624c442b83d312d63a94161828112ae14bc13c42819aee066c4af8a5500f509e642b89311b8a259a11fc5c312d506266dc8c0d0e3e06240e283870622099c36f823e84cf099c606427192ca215c4af895701822d5c5f6426580f607146bb8d7512ae114c07280cd11d604145fb83210e3e099211fc931019a35d4229807b0e3e0c844758105047e2ef2132c85700d62594291807b11d604140868a4a84bb072c268425591d6)))) (q (q (ReplayFast.packedGroup 6 0x3c021804116ae37440fa803d02b60044122830304ee009c03e40419a2e16e40108423001e010c01e87310732328c020805e80870484091802b0e6239ea013c8a502d6116c013403d809601b40728043057a1afc01e8e55083501b602585b30302345c2cc87910042108c6fd812100bf004404085b88097012c2a08d5d0096139404680210846345c3b2801100da06a402f80ef073d02362dc856b1c3a00842118d170eca004418184431a0607bc6dc836f0489017e01084231a2e02b4137845b180204543e181a3187e017c046404b8b720bf40258d170b6639542cc81f30ad6106a020cdb90081012e038804a818b05ac0d183b2818715245e7842b18d901f603e8bce80db28c4061800f08320c4c03640c382be0f44504841a810306fc181832a80f32c840ff8b85084a109a025c13d002101060fa80bf0ded00fe08a803f01a613840ef8bde807f2cf40fc8b38801f01e40208079007e00842118d17001e1c0402580ad08b6004404080c30152065c6a880f119d21d2400c8db905ca1f0c0f987d100fa348a061c00f0042108c76440818322352203cc021084616e468b800f0e0201e417f81be80f301e414c810c80f3012c05680210846345c0078701009601e42e088ae80f3074c010845b00f2038c1cf40798b72004468b83031a6a0bcc3c3830c801f003c68b8021084601e402580ad0352043401085b908b60bfc04084a1045632d43eb408d804216e4056845b0022108c181826f0891003e01085b9009602b422d80110846345c0078765021a15ac35c816500820234181844303de0bca046c45b073e0ecc45281a305f50106020872a801f008402580ad08b6108c68b800f0636017c1378081975a30040938c3e80bf00842dc80ad08b600442118d170606110c6d78ceb04de1d3c2a4400f804216e402580ad08b600442118d1700be02040df808d001e10841818d0306ce0d04137829103a62b141068c7280bf048409180291bf602ec13781ef00bd02060868021015a116c2118d1704de0d74061406d9aa60082025c0c500da012c0e9406d818a36e4040806d1c2a035c1ef8d170b72287c17b8021002203bc21182290246024c5bc8c69189e2f3c14a808481af0314040806d07be0084049801101da071c3db8b97041e2eba062c08100da004401084231a2e056c06280d71b7203f45bc808501a60bb41aa81df18da07dc62740fd838e1edc5cb820d03f2291c1eb8b8481df0ecc45280a711a103b65bc8c610f6e09b402b40d785fa16e2062c021084616e468b8dfb01ca04840628021084636e468b879101ca37ec090832b0021030e5238a61022a0212049c45908b601ea040c10d00db29042b5806d010201340b2406d948215ac01084231a2e1d940368221011a004435f8093073e071c4528c190291024e0088021084616e468b83030886340c0f78367048901b6518864e804f045411f8a60802300842dc82c11a2e04b4008845b08ba0d9415e8dbb0186009c70c80ad01262122013c0210022116c0568d170b720084096801108ba0d946dd80c3057a116c160806d004e024e13d87ab10fe221c44280ff0dde0fdc25f8dbc804f04b40768e108023004409680210846345c049854501ae20b407f80651b720af44268365004e301a06bcd170b720084211812d0022024c2a2811505fe2d1407f8bc1034602b204fc0a71045024e008812d0b7200842118d1701f61d942b58e1d0d7203f40778115179e024c1b28db9013d024e2b586b908461d9408a8bcf1c3a03f46dd80d7012620e206bc4230eca04542b58dbb03e62f6470e80fb01ae13bc2768bfb05423012077cd170b720084096801108461d942b58e1d0d7203f407d82c1105a206442580ef0516191435081031b7621340a68321081e1cc41f28d60820716e468b882d01f60b04010812d0022108c3b2856b1c3a1ae407e80ef05161914350884b06ca388c6dc884c81fb03ec2118db9057a05941b2836b1b0603f4421881905aa213207ec423022a0b3c3c98af2802304b401084231a2e1e7c08a801101f61d942b586b9179e0ecc6dc82bd0f5e0b3c1b240ed9c3a03b409640118b721e7468b879f04f600840968e110f5204dc08180fd0f5604542cb86d90dae108c1608e7707de0684347830f0baa1a0c14d82510362004469d81e309ce12fc27884e90f5a144c0de41379c221ea43cf811508462d143808bad093a1eaa096c0211a2e04b43cf879d0f561e9434487b4825b00842dc853b04f204341608d17025a04cc422877f107d04ce0538e9300f504b6211882d015a04540d18b4507422da208bca65028e2f1206bcc030eca2eba061c5930b2e213204fc423059e099c049c09f112101b668b806d109101f608a811301de2afc6108d61024e0192036cd17059101960e98b4516f2018e08a80ee804300846ba804790fa170443b40219b72024c0e980930042011c09680c30b720b0468b8143027e03ec03188031222250c4d289d90dde072c323861100ca14a44ee83e511963584045845502e501962dc82c11a2e04b40318943122204fc07d88030dde191c30886450d42024c4ec81cb004226942b581f3021a3874023814309b20c8470b8d5d08aa0e94149817306060eac06b4063827e03ec049812d0b720b0468b806300ca045c4a04065827e35740ef85b91a2e04fc2b581f3025a) (ReplayFast.packedGroup 6 0xf0c1b282810112170403f408987862f1c499407f978e24d2006c0cf1d5218fc31b800c80b7266c2e0898880930ab44794047963e030c1198b268087074c070400985ce06042958341001100de6b580a0804f03ec013402d87f634ac6fd80930972100a013c5c50085001e5e3802707be35dc04a80070b9200d415e810d001e03a43b183dd1d923b640cb802d021209e416982a70edd00b6013800f072235dc04a80071d9211ac1ef85cd00fe0f7407b810b02ea3b641c585c9006a0af408680e90ec60dc42d284cf0ac20844016811701a614e400086ab0d5a031c33380370416092c521805b148900de5c188bf170100b610880a5041602dc097812916b9009e003800f005a1574013803708d60bf42b3403799c2001a013c007001e00b401b847d085e04b42ae8de10ec6030407485b108a6012c0338561095a12bc2c0810d09922efc02383a907c60bfc04182fd07060124013824101120ed4247845f14d20b4a044c10d0642136c09e8279039e12a40448001049a2fdc40b404787d212ec7624037805a003c003847704ae0f6417e89c4805b001c2da80d719e9001e0478d77178e001c01680ec800f00dc04782bd060203b46d68047019e0bf400340ed811e03dc0074047811e0af46bb8bc7021203b40778e93008d023e0988103006e2f1c060800f04ae11dc13b85b50aea0fa426f84dd1a0637ec047413185fa00da081c03705fa2f6a052c447014903de1c884e4811f15c41e74037801e159c1e5878b00ce00dc1b883df08f635dc1c884e50e3e137403f80251a5637ec66985f10af615d40dc8eb308d606ac08f85b501ce0afc17f815d0922040c5348532806f2f1c0998037011e119201bc131026611f42b3828f0b62019c01b84c50872143201bc3e3026204cc23e816f0ace0a3c2d8878b079605e42f881ad021a012407b802708d6069c01b811d1bf604f413c849b1046208440e88191cba205a01bca6902c2222410884ab0f361e843d780370f3d04ce23b809504ae1192098c5b505be2f6c2ba825f08c904b600d8d2b1966067c4bc412780f60fcc08286fd1ad900ce436803281df03bc056411781a6043463e4111856a2742084c84704ca212205bcbd714a613ac05b8bde82071584267816d1446112c10882790b4a14fc00040fd815a280c469823b014103be132883281db01ec132886e81cb0cd40ac40d189be113c068409f8112205c40c879b013e207a040ce8100db2d8c1348288804301b42de80210b4a171446a8065056611cc1218b4d078500862d285c50006081c2de88d500ca0acc3c6806d051216bc2c38a01098a1c7c6068ec1102a088c65c8021010101b62e28003040e16f403640e3935e2304111895a81bb2e6409d8ab481b333141c98cc681af16d42bb857509be13746fd886d03d903367498948819724dc3fa81331365026e73789f300c3003c48c809b129639bc4f98061130a11e423d8e95139d026e7378bc713e501860668883013627cc29b80cb00c21b2434e80d713da24640e586e313e1035e0658883013627cc29b80cd1232035c406840b0a6226f206bc9191106026c4f98537019a032c03086c91a3607146b589608197026c4f98883040e0b2c4a5409b9106033c1b8891901ae026c5e3894b04f6003c38f8c0d0642062423b80cb1379035e4f688830a5e026c16f82d71232252c6e289f08137220c03580d713da220c4f78bc71296246416181df0a4609740e5809a81af035c4f7888303be0a3415d813081af2f1c4a540cd88de27aa065c4691d05030e58f80d9046e316a05bc20b0436070c5e94087810e103a059c78b001d02965518ac109e62b2a01ec0ad1d4a00f2049cd2b1bf60ac2046c2ff05bd02065248249090901f647c87d5011622b203cc1c7047901b61e6824f13ad01962e285bd111e0f4c0018a050dd21a943248207015a3aa4050405f85de0c12025c0cb058a0334067843280870444056404187a60aca01fc0a50165008e0118108807b0a140564023804604642d1803d070a1c8201ec391004700ac01e834f069a055c00b81190b461c840bd803f0056008c01480b7080a0a0c28282bf033a0be41778119002e01d40118013008235d41574041888a13d408b403f880a0a0c2828500807b046414185a3021a09cc1a08031062d009e0c6836480430cfc197837306c2131412a839c80231bac3db81c904f1003e6dc85b905fa0084007804108462c2c68b8027008633a400c81f30042004401e8093033235446b08041001e1524211831b071a0754061855900f200fc042404381ba009a020c0270332345c013804300820f94010803d0126108c18d8d6100ca004402585170dd5012e68b8027004200f4049804308460c6c6b080d300c9010e02180268083008401e80931a2e108c013831b0082045460140439c2a03041f28d508083074c010803d0126004468b88a518e9009e013800f1a2e01040ea81f48083003c01380430022010409e40439cb23912020c03d0042108c68b87911bf6048402540279a2e008401e80271c2a108c0168763021a017a016cdfb0241009e01e800f0042108c68b80270e1604847538043005a0102021c00f007a009c01084230e163a9c68b812106a20064020c1f300bd009e01e800f0042108c68b8043008237440fa802703ae012e719805e804f345c2dc80210846)) (q (ReplayFast.packedGroup 6 0x1ba440a402380de008c526406f87f21a3420f832100de023466582b3040e17040e680a500f902361598207015a02840e6827d00fb3a4440a406f8d1a2bb2036c327056501861cd80e280a3307c544812f179901162a98281017100ce1b78dbf0056006c037402d8d461a94308864902e20a2c03e40279a3e05cc013808b005900be5d0802f1736219c5ce803d1d8e28f2017c14916ae2e7200fc0fb0f6e09b406e8c2e802f007c00b8007027d005e00f8061002e0e446dc4017803e005c1e4802f082611dc019402f803e36e40304017803e005c36f8614802f007c030808d005e011465e801f00c2166400780170826105c04780c502cd005e20b8413003e1a4c00b80610b321b6c16f8bc705fa0bac047836901f2048c05d873f0efa0b4a022c01f0d26005c030859900e21b6c022402f803e1a4c00b80610b3201c436d802f008b1dec00782df178e104c1758369069a075c1d782fd038237ac04f80bb0e7e1df2017c07101d200bc0228051007a30dc2448c1080a3299c2448a78808b29f401e8c3a802738ec0094017803e2f1c00f80610b320cf41a18e7b002e1b7c1f385b3023e18546e8804500a2006c00c81ef0a1639042b28d110efa027a02cc06d0b82016200fc01f1259036609680f4803f0c8406c80ef0902030c0388cbd0076074c4078aed013a022c1d68a250cfa086c00f40ef81b20acc070c14d0901036624080611da632f41a08e7b181a13141a3807115fa07446fd81b301b2081410581b70f1203841b18ec9024a15945508a271566045a030c061020e03bc05c80f702a20cec15940ef80c2041c2e0815b06760acc28b80ee82b71704030810702a203ba030c15b00c2002e0af816100160ef20b0c00709ed057e0a8814d000e11044fa406180c204fc0ad8157081e0534506413f867610d2030c56102b6018409f83e70682087a0adc391001d0566004841a82af0544207403985a200dc24e8038807b0df401e41518a4600f20a6c52f007905261ba803c828f0e0401e414586aa00f20a1c535007904fe293803c8277121c1d240538926014a09bc49700a5013e20080528047013c01141358ac224b2001c00308fd0176067805c8267033c7544131805a23ec3a084bf0b35036e0da803c819b161440f409f83a632f406d809e804b03bc01283f5053d000e00180cc814b000c052412d8006079a07ec00301f9010e001804281c7000c071407d800601f208bc00303b5045600181928213000c09a410780061252081c003096503de001851881eb000c4ea40ef8006223205cc003114501b60018a0680cf000c4a740598006286a020c00312e500e600189e0806f000c505402d8006256a013c00311710096001885a8043000c3ea400b8a2a00f2004c3fb00a5000e0058009004a00843648d1b00063a0401680270a5500b600583f1004a000c6fd8d2b1bea00b420380f48013009401086c91a36000c74080370016002400140258006002c03680c300720cec04184dd01720cec26e804d0689002e2de85a5125a000c07784c500ce009438f8321001639ac14780588017002c74085a5079a010436485c517561a0468789d681df03dc03385a501de24b207bc06700060cc401c87911d82171405080f70b7a280207bc00b0b4a0a941a584b71029019e2d28067125902c60148017005602c2033c00300163a0407b83df00cd03de01086c91a363a0401bc039038a171401b40f581860fec0f58d3c8007169400182b2806f00dc05640ef87be0092032ce0f00a5000e2de800300ca236a001c3d300421b2434e8003099e0ffc37140ed8922014a074c70700a5019e033803c81b3033c00e803d0a6e148c24a8341068e036416c406b80d600f2070c335098a137c57e83db08a1036626281b70cc6315206bc1010e2a116469b40cd8326120a065c1cd0515031e11387e7020a1f12061c19b08c502de2cb8144814b24bc13e897281370b1c2904095807a0364040c3c7035d01b607a80259d0200f4012800b00cf16942e28ccb03062852020c5bd066616ba012c04100ce0094606800b038a0f6c0f483cd010100960208531004a37ec036857b1bda0e22036c0410a62024c00581c512a63a0401e825f138a09ac036846d014202b42de888f12a223540838a04812709dc762408f9bda14f2020c5a50081022600383e680ff0cd41a3837280c3146c01e405b864a00f2029ce73178e39c44f4805b007a003c229807f08ee018404780ad1016252403d80531d1e09ec02586450c8e0de4354868506420c9420689e30ada001c4f3887f0e3e14d404489e4811f170403040898a960f8203fc08900fe0182044c05b007a242c49e89cd0ffe09d40d180ff0096191c2e9815110e901fe2e0805b007a003c22980ad1016252407f804b04ea045432385d30556053a02dc00f08f611e404480cb0136016c03f4089855a026a03fc5c11399016e2e080cc809301ec08280ac807b0f0c5e383c3007a0224129403d8786003c01e847700b60d9402481cb099e01fc176810d011e07ec0cc81d3146a2dd459b82fd05fe04bc109408f80b601fc1e1836503960a2c3238685001e114c0c5869103ca026a01ec3650092072c267855700b601fc1e1808f131e24cc01e82170c7e0b8c0c3408f8412029c2e087f080ff2c0c1e1405b80b60f0c03f8089800e105203fc04904a6) (q (ReplayFast.packedGroup 6 0xebc5b580ed04320fd424f89088017000c0028279021a0b045e3800f08a602843d08853105e068c0dd8b6d1466051c1bc40018006001408682c1178e35dc0058013000202840d1821310a6215406b883e8003000c6bb801300162f1c0418005021a00040a0801b004205fc10d820f146900863c881d31bf606cc1af871e803705043c38b9914762e4c5c5821505b62dcc5a88dfb1a5e0572000c0031aee001408682c1001e114c18a800116be068c09388768003000c5e38563000a35dc08682c100aa033431f8637081e001c1ef83e503a6025c130800105c208e458040178426050414781d3018a1e52009c003000a0b045e380128017000c1608bc7000a002c009c085018e09e43db827f0456164417183b903ba0a5c3268d1b02660ab2005c003000a0b045e3800b0f9a001408682c104f61bbc31f864b00261fcc3d280b703ba0502009c00305821bbc32386850c7e192c13d8005021a003c2298569081a0fcc3d387e90282077414b82e31011002e3ed87c30fb21f7c08787dc800b000c010800f00360b5c005847b004618540418005015602ec05f8dd100260fb2002c003004a006c007847b00160b5c01080230c2a020c76380170b62105c209873f0a1600141bd8210804b000c00d82d70046048c05d813900090086001801b05ae008405d81f5000b000c00580a9016a02ec057800f08f6006c76385b10826005c0128b4905fa001409e844c804b37ec67d81d88043000c00d82d7001e008c091800b08f63b1c20b801705fe084200dc00d0096000c005800f00e2005c23d801b000e000c007847b03a6002c20b8023178e00bc55b8c67018a04a41d38c308037005c09f841103a630c40628c668017000c007878b0006003c23d8bc7003615dc2cc85b10096008c20f80950ad61ae400581f3010d006e001800f08f62f1c2da82ff0042009401383e70036097c27282e70af6013403e401b8036036a013c003001e11ec2da82ff178e008401280db000e006e0e980c50036132a012c02301010086011876519aa107a00dc051028e0524545400b8016000a00ccbc70005003616f80028013000c0448348800724b40018037001206140618815056612040a68ccb00ba0102004c009003600ec1598aed013a332c24080cf001a2052004c01b007600841598aed040e002413580fd1996203c0138066801300dc0018021003600ec0e98aed0b9200b4103803f003200940048481027a159c14e82a8804b00dc011803909fe332c63b8c631522086c0124019806e008c0788ce91ac200640328231007213fc58a8c63046a315a01fc3e5004100b6103805f045e011c1f28096801b0034609813304fa088c3228e9100a61acc1d583b68043006c15980e10036074c01d80370046120c0a58c748037000c01b8c0d1da6008c085871f0e0a13140be80911bf6098c1b185770aaa395c027803909fe0082001c0030302006c01b8023059a00b42418164805b006c01b82cd004603941b58003020e360c06c814515da120466581c700d22c42010c069102a2c8c0308b30800700fc00d892d006e000c016833b068e137c2648093177e01cc010403f925a006c01b8003005a0cec1a382e703c235cc0688021925a006c01b8003005a0cec1738093138a00dc1738cb30042002401f830105fa12340954021902a00dc0118020805b00dc1738cb300461394032810b102a008609d803909fe333c0308cba8007041c01b802d004213742bd841d006e008c0014021806e0cec010402d806e15ac35c82cd00430544240401b925a006c0228106803700dc40a81d30076008c08381690566008400d802d02c601d4549806b017204242a68498805b00dc01083fd065a010c01b402183a600ec08382b300da008428b820101ed00861038107097e135403b86a50c9200dc061881500460f940378a9300f2002401f81530ef62f44094828b005a008203cc13b073631c203bc037018604c2037c037004603c46b08065007213fc63b406d902a041c01b802302c60dac6378109020601ac2a68a9318f21d0c03b4067806e002440a80c3004601a4001807f101e056420c80fb06420cb426b803f031e1a8a02cc0bb1a3100de09a8058801b00dc033800d014101660868b1d00b2120403683df090a06640358461148d01b658e8aed1756027403480010e0a035404c809719a60064055822d1632140c036406995da203c045809c80a701e4099404f81be04da021c115083100fe09b8e7500a500c6027815480531304193806880471b7c01482b3007e038436f802305b21b7c014809b00521b7c021402980620fe420f803f00622ff401480170182028c1084029811a1b7c037803f00622ff401183f9087a047401480f30236096c57681f11ba2005c1168a7105fa0012046c03117fa00fc73d406f9c1200c60c0806f007e139420b803109bd01be011879901d614941c484de80830a1c020403f969a11d4704803f00dd01fe24081c915d901be36f8107004601161598ccb008a1704240828100cd00fe23a802307f20322011c02300de023419d8341027e00fc01183350b460fe403f84071c5a00a408c80b101ce0bd415f408d87f2168c011806f09ca01f667d81d080df008c29283f91bd9009e0d180ff004e344c06540238dbe008c159806f01f6081c6658aed019619143508481029a) (ReplayFast.packedGroup 5 0xc00780050f160002002c003178e0034002800701a609e4008808500260ae2003c0070846012c002810d001a004400480190026007436d8ba1001613bc2768b9d17460a841ea802b1a5604845ba803300c62cfa005c7af110e029c42640098006002c5e380088017000c0258005021a002c5ce800f002e001c211811308562e7c1ec803516c215441ca8d51002a006a004c0030096003c002810d00260074004800707e6114c20686870c0a108c59f814f024207f46fd8b74802700340d2400b8006003c0068005021a012c00b838f147a2f1c5d0821b04162e4450f801c8013000c003804b000a0434008807b178e00245cf84a10ffa029c49d400980062f1c002800d021a012c03d80070846016401a81f516c2068c00f40078006004c002800b137621bc004804b021a004446181c716ea074c0038456802700440828003004e008c00680131aee0444010804b000a04340088025178e16d45d085750a3a05dc4a289d3119a06544d340258006004c6bb80210096001408680250021009e00180131aee00840258005021a0044003802583a6080c5ba4023800600340098d77022200840258005021a008c40280071002145c5d040238006004c6bb85bf1011005e3c580168043000c20780070096001413c810d03a60adc5ba401f801a004400287db05721fe200dc0c516e9005e0358a3c802b000c16e85b48027000c0028bda8023005447b8003015a00440098920802302b40028bf5000622742608011001e114c1f98327055a005c2cb857304fe23b200bc003178e239a008c003009602b400280150022003c22988fd11ea005c003890f106622743e48101034600a200bc01101790056001801507be248200ac011000a11f40074013800e147a008c00b000202cc001400b8dfe000a004c0050092001427e400180062f1c00282f505fa0bfc000800b0012021406380130022007c02b40118006001c11581d300220b8c63540138006050c0a68057000e1baa004c00300160bd417e82ff000200140868bc70426005c2b38009014201ac0d18a4b02861fb2004c00305fa2f1c002810d05fe002c00b856705ea003c000847d0582114c00d801300d6002452580ad00f6083c0ab8143029a087451a89fd13ee2bf4018401380d6292c51f81430fc60b8c409400b8006001400782f505fa0bfc000810d05822f1c22982790016158c00a87a50f3a368402d80130f5900560018005001e0b042298009015a01ec00a805b110a004e003840e8013000c002800f08fa0b0422981a316da28cc0a3803d16ca2d9c004843114ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21643 : (runProg 6 (evenMask 217) (s21643,get4 s21643 0) p21643).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h94 h96 h104 h112 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s21643 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5023 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z975,(R (R Z5846 u112 112) u127 127),Z975,Z975⟩,⟨(R u121 Z2121 121),Z7287,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3433⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5167 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1276 121),Z6793,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2292 u76 76),Z7578,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3708⟩,⟨⟨(R u12 Z453 12),(R (R Z5375 u90 90) u112 112),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z6932,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,Z2657,(R Z4142 u84 84)⟩,⟨⟨(R u7 Z719 7),(R Z5679 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1834,Z7100,Z1834,Z1834⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4648 u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5065 u84 84) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z994,Z6715,Z994,Z994⟩,⟨(R (R Z2188 u110 110) u122 122),Z7407,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3509⟩,⟨⟨(R u7 Z316 7),(R (R Z5191 u84 84) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1372,Z6815,Z1372,Z1372⟩,⟨Z2407,Z7614,Z2407,Z2407⟩,Z3780⟩,⟨⟨(R Z543 u76 76),(R (R Z5400 u90 90) u112 112),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1712,Z6978,Z1712,Z1712⟩,Z2675,(R Z4278 u90 90)⟩,⟨⟨Z758,(R Z5707 u127 127),Z758,Z758⟩,⟨Z1919,(R Z7135 u116 116),Z1919,Z1919⟩,(R u121 Z3059 121),(R (R (R Z4907 u78 78) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5090 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1129,Z6740,Z1129,Z1129⟩,⟨Z2228,(R Z7484 u116 116),Z2228,Z2228⟩,Z3564⟩,⟨⟨(R u71 Z333 71),(R Z5266 u86 86),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1394,(R Z6867 u116 116),Z1394,Z1394⟩,⟨(R u57 Z2512 57),Z7727,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3833⟩,⟨⟨(R u12 Z560 12),Z5475,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1755,Z7044,Z1755,Z1755⟩,Z2735,(R Z4366 u127 127)⟩,⟨⟨(R u65 Z854 65),(R Z5769 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1996 7),Z7198,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u64 (R u62 Z3267 62) 64),(R (R (R Z4936 u78 78) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5132 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1169 71),Z6760,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2253,Z7518,Z2253,Z2253⟩,Z3620⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5318 u90 90),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6894,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R Z2610 u116 116) u122 122),(R Z4062 u78 78)⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z5565 u93 93) u127 127),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1799,Z7072,Z1799,Z1799⟩,Z2878,(R Z4510 u127 127)⟩,⟨⟨Z938,(R Z5816 u127 127),Z938,Z938⟩,⟨(R u104 Z2069 104),Z7227,(R u104 Z2069 104),(R u104 Z2069 104)⟩,Z3372,(R Z4961 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5028 u78 78) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z979,(R (R Z5851 u112 112) u127 127),Z979,Z979⟩,⟨Z2136,Z7293,Z2136,Z2136⟩,Z3446⟩,⟨⟨Z247,(R (R (R Z5174 u84 84) u112 112) u117 117),Z247,Z247⟩,⟨(R Z1312 u58 58),Z6798,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2310,Z7585,Z2310,Z2310⟩,Z3716⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z5381 u90 90) u127 127),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u1 Z1663 1),Z6939,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2661 u116 116),(R Z4156 u84 84)⟩,⟨⟨(R u7 Z725 7),(R Z5688 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1848,(R Z7105 u116 116),Z1848,Z1848⟩,(R u57 Z3021 57),(R Z4668 u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5071 u84 84) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1049,Z6719,Z1049,Z1049⟩,⟨Z2198,Z7419,Z2198,Z2198⟩,Z3519⟩,⟨⟨(R u71 Z320 71),(R (R Z5199 u86 86) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1377,Z6830,Z1377,Z1377⟩,⟨Z2425,(R Z7630 u116 116),Z2425,Z2425⟩,Z3789⟩,⟨⟨(R u12 Z548 12),(R (R Z5407 u90 90) u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1734,Z6988,Z1734,Z1734⟩,Z2679,(R Z4294 u90 90)⟩,⟨⟨Z811,Z5723,Z811,Z811⟩,⟨Z1924,(R Z7156 u116 116),Z1924,Z1924⟩,(R u64 Z3088 64),(R (R Z4913 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5095 u84 84) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1139 7),Z6745,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2237,Z7492,Z2237,Z2237⟩,Z3570⟩,⟨⟨(R u7 Z337 7),(R Z5279 u86 86),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u12 Z1402 12),(R Z6881 u116 116),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u121 Z2542 121),Z7767,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3859⟩,⟨⟨(R u12 Z565 12),(R Z5481 u112 112),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1759,(R Z7051 u116 116),Z1759,Z1759⟩,Z2826,(R Z4388 u93 93)⟩,⟨⟨Z877,(R Z5782 u127 127),Z877,Z877⟩,⟨(R u104 (R u71 Z2012 71) 104),Z7203,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3318,(R (R Z4943 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z5136 u84 84),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u71 Z1175 71),Z6775,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u12 Z2257 12),Z7535,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3644⟩,⟨⟨(R u1 Z398 1),(R (R Z5330 u90 90) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1577 u32 32),(R Z6899 u116 116),(R Z1577 u32 32),(R Z1577 u32 32)⟩,Z2617,(R Z4076 u78 78)⟩,⟨⟨Z654,(R (R Z5569 u93 93) u112 112),Z654,Z654⟩,⟨Z1814,Z7078,Z1814,Z1814⟩,(R u57 Z2940 57),Z4570⟩,⟨⟨Z943,(R Z5821 u112 112),Z943,Z943⟩,⟨(R (R u104 Z2078 104) u112 112),Z7245,(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,Z3380,(R (R Z4970 u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5041 u78 78) u112 112) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z984,(R Z5856 u127 127),Z984,Z984⟩,⟨(R (R Z2162 u46 46) u58 58),Z7300,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3456⟩,⟨⟨Z270,(R Z5178 u84 84),Z270,Z270⟩,⟨Z1347,Z6803,Z1347,Z1347⟩,⟨(R (R Z2342 u110 110) u125 125),Z7590,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3733⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z5385 u90 90),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1689 65),Z6952,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2667,(R Z4179 u84 84)⟩,⟨⟨(R u71 Z740 71),Z5693,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u104 Z1855 104),Z7118,(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u57 Z3031 57),Z4702⟩⟩,⟨⟨⟨Z35,(R (R Z5078 u84 84) u90 90),Z35,Z35⟩,⟨(R (R (R Z1074 u86 86) u93 93) u117 117),Z6732,(R (R (R Z1074 u86 86) u93 93) u117 117),(R (R (R Z1074 u86 86) u93 93) u117 117)⟩,⟨Z2217,(R Z7451 u116 116),Z2217,Z2217⟩,Z3531⟩,⟨⟨(R u71 Z325 71),(R Z5213 u86 86),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1386,Z6835,Z1386,Z1386⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z7641 u116 116),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3800⟩,⟨⟨(R u12 Z552 12),(R (R Z5424 u93 93) u112 112),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1743,Z7024,Z1743,Z1743⟩,Z2683,(R Z4316 u93 93)⟩,⟨⟨(R u1 Z827 1),(R Z5752 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 Z1954 104),(R Z7170 u116 116),(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3107,(R (R (R Z4917 u78 78) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5101 u84 84) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1146 7),Z6750,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2241,(R Z7499 u116 116),Z2241,Z2241⟩,Z3589⟩,⟨⟨(R u71 Z361 71),(R (R Z5292 u86 86) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1409,Z6886,Z1409,Z1409⟩,⟨Z2576,(R Z7849 u116 116),Z2576,Z2576⟩,Z3868⟩,⟨⟨(R u12 Z572 12),(R (R Z5493 u112 112) u127 127),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨Z1763,Z7057,Z1763,Z1763⟩,Z2849,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5797 u112 112),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u71 Z2019 71),(R Z7213 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3328,(R (R Z4947 u78 78) u90 90)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5150 u84 84) u112 112),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1205,Z6783,Z1205,Z1205⟩,⟨(R u12 Z2261 12),(R Z7555 u116 116),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3651⟩,⟨⟨(R u65 Z424 65),(R (R Z5356 u90 90) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1585 96),Z6906,(R u96 Z1585 96),(R u96 Z1585 96)⟩,Z2629,(R Z4092 u78 78)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5580 u93 93) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1818,Z7083,Z1818,Z1818⟩,(R u57 Z2947 57),(R Z4594 u112 112)⟩,⟨⟨(R Z966 u84 84),(R (R Z5834 u117 117) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2083,Z7256,Z2083,Z2083⟩,Z3386,(R (R Z5001 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5058 u84 84) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z988,(R (R Z5871 u117 117) u127 127),Z988,Z988⟩,⟨(R (R Z2183 u110 110) u122 122),Z7359,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3501⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z5185 u84 84),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1364,Z6809,Z1364,Z1364⟩,⟨(R Z2347 u125 125),(R Z7595 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3763⟩,⟨⟨Z535,(R (R Z5396 u90 90) u127 127),Z535,Z535⟩,⟨(R u65 Z1698 65),Z6960,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2671,(R Z4266 u90 90)⟩,⟨⟨(R u71 Z748 71),Z5700,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1868 u116 116),(R Z7126 u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u121 Z3046 121),(R Z4732 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5083 u84 84) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1088,Z6736,Z1088,Z1088⟩,⟨Z2223,Z7470,Z2223,Z2223⟩,Z3547⟩,⟨⟨(R u71 Z329 71),(R (R Z5233 u86 86) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1390,(R Z6854 u116 116),Z1390,Z1390⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z7683 u116 116),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3823⟩,⟨⟨(R u12 Z556 12),(R Z5466 u112 112),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1750,Z7040,Z1750,Z1750⟩,Z2687,Z4334⟩,⟨⟨(R u65 Z847 65),Z5759,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1990 7),Z7189,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R Z4922 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1161 71),Z6754,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u12 Z2246 12),(R Z7510 u116 116),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3609⟩,⟨⟨(R u71 Z365 71),(R (R Z5302 u86 86) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6890,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R (R Z2586 u54 54) u58 58),(R (R Z4051 u78 78) u84 84)⟩,⟨⟨Z623,(R (R Z5535 u93 93) u112 112),Z623,Z623⟩,⟨Z1788,Z7064,Z1788,Z1788⟩,(R Z2874 u117 117),Z4478⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z5802,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u104 Z2057 104),Z7223,(R u104 Z2057 104),(R u104 Z2057 104)⟩,Z3352,(R (R Z4952 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5159 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1231 u84 84) u86 86),Z6787,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2276,(R Z7566 u116 116),Z2276,Z2276⟩,Z3670⟩,⟨⟨Z436,(R Z5371 u90 90),Z436,Z436⟩,⟨(R u96 Z1638 96),Z6923,(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z2651,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R u7 Z710 7),Z5670,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1826,Z7091,Z1826,Z1826⟩,(R u121 Z2957 121),Z4614⟩,⟨⟨Z971,(R Z5841 u112 112),Z971,Z971⟩,⟨(R u121 Z2112 121),(R Z7270 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3425,(R Z5016 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5024 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z976,(R (R Z5848 u112 112) u117 117),Z976,Z976⟩,⟨(R u121 Z2123 121),(R Z7288 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3437⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5171 u84 84) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1277 121),Z6794,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2293 u76 76) u112 112),Z7579,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3710⟩,⟨⟨(R u12 Z454 12),(R Z5376 u90 90),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R u96 Z1649 96),Z6933,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2658,(R Z4150 u84 84)⟩,⟨⟨(R u7 Z720 7),(R Z5680 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1838,Z7101,Z1838,Z1838⟩,Z3018,(R Z4654 u112 112)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5066 u84 84) u86 86) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1032,Z6716,Z1032,Z1032⟩,⟨Z2189,(R Z7409 u116 116),Z2189,Z2189⟩,Z3512⟩,⟨⟨(R u7 Z317 7),(R (R Z5192 u84 84) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1373,(R Z6816 u116 116),Z1373,Z1373⟩,⟨Z2412,Z7615,Z2412,Z2412⟩,Z3782⟩,⟨⟨(R Z544 u76 76),(R (R Z5401 u90 90) u112 112),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1724,Z6979,Z1724,Z1724⟩,Z2676,(R Z4280 u90 90)⟩,⟨⟨(R u12 Z771 12),(R Z5716 u127 127),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1920 u117 117),Z7136,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z3060 121),(R (R Z4910 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5091 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1132 7),Z6741,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2230,(R Z7486 u116 116),Z2230,Z2230⟩,Z3566⟩,⟨⟨Z334,(R Z5268 u86 86),Z334,Z334⟩,⟨Z1396,Z6868,Z1396,Z1396⟩,⟨(R u57 Z2518 57),Z7738,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3837⟩,⟨⟨(R u12 Z561 12),Z5476,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1756,Z7046,Z1756,Z1756⟩,(R (R Z2741 u54 54) u61 61),(R Z4368 u127 127)⟩,⟨⟨(R u65 Z856 65),(R (R Z5770 u112 112) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1997 7),Z7199,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u64 (R u62 Z3275 62) 64),(R (R Z4937 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5133 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1171 71),Z6761,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2254,Z7519,Z2254,Z2254⟩,Z3633⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z5320 u90 90) u112 112),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1566,Z6895,Z1566,Z1566⟩,(R (R Z2611 u118 118) u122 122),(R Z4064 u78 78)⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z5566 u93 93) u112 112),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1805,Z7073,Z1805,Z1805⟩,Z2885,Z4554⟩,⟨⟨Z940,(R Z5817 u112 112),Z940,Z940⟩,⟨(R u104 Z2072 104),Z7232,(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3373,(R Z4963 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5029 u78 78) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z980,(R (R Z5852 u112 112) u127 127),Z980,Z980⟩,⟨(R (R Z2157 u46 46) u58 58),Z7294,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3447⟩,⟨⟨Z267,(R (R Z5175 u84 84) u112 112),Z267,Z267⟩,⟨(R (R Z1314 u30 30) u58 58),Z6799,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7586 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3719⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z5382 u90 90),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u1 Z1666 1),Z6942,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2662 u116 116),(R Z4160 u84 84)⟩,⟨⟨(R u71 Z733 71),(R Z5690 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u104 Z1849 104),Z7107,(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R u57 Z3022 57),(R (R Z4670 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5072 u84 84) u86 86) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1070 u86 86) u93 93),Z6720,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2207,Z7420,Z2207,Z2207⟩,Z3522⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5201 u86 86) u90 90) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1379,Z6831,Z1379,Z1379⟩,⟨Z2427,Z7631,Z2427,Z2427⟩,Z3793⟩,⟨⟨(R u12 Z549 12),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1736,(R Z6990 u116 116),Z1736,Z1736⟩,Z2680,(R Z4296 u90 90)⟩,⟨⟨(R u1 Z814 1),(R Z5736 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1931,(R Z7161 u116 116),Z1931,Z1931⟩,(R u64 Z3089 64),(R (R (R Z4914 u78 78) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5096 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),(R Z6746 u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2238,Z7494,Z2238,Z2238⟩,Z3572⟩,⟨⟨(R u7 Z339 7),(R Z5280 u86 86),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1403,(R Z6883 u116 116),Z1403,Z1403⟩,⟨(R u121 Z2547 121),(R Z7830 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3861⟩,⟨⟨(R u12 Z566 12),(R Z5487 u127 127),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1760,Z7053,Z1760,Z1760⟩,Z2830,(R Z4392 u93 93)⟩,⟨⟨Z879,(R Z5788 u127 127),Z879,Z879⟩,⟨(R u104 (R u71 Z2013 71) 104),Z7204,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3322,(R (R Z4944 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z5137 u84 84) u127 127),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1182,Z6779,Z1182,Z1182⟩,⟨(R u12 Z2258 12),(R Z7537 u116 116),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3645⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5333 u90 90) u93 93) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1578 u32 32),Z6900,(R Z1578 u32 32),(R Z1578 u32 32)⟩,Z2619,(R Z4082 u78 78)⟩,⟨⟨Z657,(R (R Z5570 u93 93) u112 112),Z657,Z657⟩,⟨Z1815,Z7079,Z1815,Z1815⟩,(R u57 Z2941 57),(R Z4586 u127 127)⟩,⟨⟨Z958,(R (R Z5822 u112 112) u127 127),Z958,Z958⟩,⟨(R (R u104 Z2080 104) u112 112),(R Z7246 u116 116),(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,Z3382,(R (R (R Z4972 u78 78) u93 93) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5055 u78 78) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z985,Z5860,Z985,Z985⟩,⟨Z2164,Z7303,Z2164,Z2164⟩,Z3489⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z5180 u84 84),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1349,(R Z6804 u116 116),Z1349,Z1349⟩,⟨(R (R Z2344 u110 110) u125 125),Z7591,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3737⟩,⟨⟨Z493,(R Z5387 u90 90),Z493,Z493⟩,⟨(R u65 Z1692 65),Z6955,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2668,(R (R Z4186 u84 84) u127 127)⟩,⟨⟨(R u71 Z742 71),Z5695,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u104 Z1857 104),Z7119,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u57 Z3032 57),(R Z4706 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5079 u84 84) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,Z6733,Z1077,Z1077⟩,⟨Z2219,Z7461,Z2219,Z2219⟩,Z3534⟩,⟨⟨(R u71 Z326 71),(R Z5216 u86 86),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1387,Z6836,Z1387,Z1387⟩,⟨(R Z2449 u112 112),(R Z7650 u116 116),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3806⟩,⟨⟨(R u12 Z553 12),(R Z5447 u112 112),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1744,Z7037,Z1744,Z1744⟩,Z2684,Z4322⟩,⟨⟨(R u65 Z840 65),Z5753,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1963 104),Z7175,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z4919 u78 78) u84 84)⟩⟩,⟨⟨⟨Z88,(R (R Z5105 u84 84) u93 93),Z88,Z88⟩,⟨(R u7 Z1148 7),Z6751,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2242,Z7502,Z2242,Z2242⟩,Z3593⟩,⟨⟨(R u71 Z362 71),(R (R Z5296 u86 86) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u12 Z1410 12),Z6887,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7852 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3875⟩,⟨⟨Z599,(R Z5502 u127 127),Z599,Z599⟩,⟨Z1764,Z7059,Z1764,Z1764⟩,Z2850,(R Z4416 u93 93)⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z5799 u112 112),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R u71 Z2021 71),Z7216,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3337,(R (R Z4949 u78 78) u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5156 u84 84) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1207 u32 32),Z6784,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u12 Z2262 12),Z7561,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3661⟩,⟨⟨(R u65 Z427 65),(R (R Z5362 u90 90) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6913,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,Z2632,(R (R Z4096 u78 78) u112 112)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5586 u93 93) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1820,Z7084,Z1820,Z1820⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4596 u112 112)⟩,⟨⟨(R Z967 u84 84),(R Z5837 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2086 57),Z7262,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3388,(R Z5012 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5059 u84 84) u86 86) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,(R Z5872 u127 127),Z989,Z989⟩,⟨(R (R Z2185 u110 110) u122 122),Z7398,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3503⟩,⟨⟨(R u7 Z304 7),(R (R Z5186 u84 84) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1365,Z6810,Z1365,Z1365⟩,⟨Z2401,Z7596,Z2401,Z2401⟩,Z3775⟩,⟨⟨Z538,(R (R Z5397 u90 90) u112 112),Z538,Z538⟩,⟨(R u65 Z1700 65),Z6961,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2672,(R Z4268 u90 90)⟩,⟨⟨(R u71 Z749 71),(R Z5701 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1879,Z7129,Z1879,Z1879⟩,(R u121 Z3047 121),(R (R (R Z4904 u78 78) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5086 u84 84) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6737,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2224,Z7471,Z2224,Z2224⟩,Z3548⟩,⟨⟨(R u71 Z330 71),(R (R Z5251 u86 86) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1391,(R Z6861 u116 116),Z1391,Z1391⟩,⟨(R Z2453 u127 127),(R Z7685 u116 116),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3824⟩,⟨⟨(R u12 Z557 12),(R Z5472 u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1752,Z7041,Z1752,Z1752⟩,Z2689,Z4340⟩,⟨⟨(R u65 Z849 65),(R Z5760 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1992 7),Z7191,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3231,(R (R Z4927 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5113 u84 84) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1163 71),Z6756,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u12 Z2249 12),Z7512,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3610⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5309 u86 86) u117 117) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1461,Z6891,Z1461,Z1461⟩,Z2596,(R (R Z4052 u78 78) u84 84)⟩,⟨⟨Z625,(R Z5540 u93 93),Z625,Z625⟩,⟨Z1789,Z7068,Z1789,Z1789⟩,(R (R Z2875 u117 117) u127 127),Z4482⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),Z5804,(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨(R u104 Z2059 104),Z7224,(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z3353,(R Z4956 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5163 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1239 57),Z6789,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2282,Z7568,Z2282,Z2282⟩,Z3675⟩,⟨⟨Z440,(R (R Z5372 u90 90) u127 127),Z440,Z440⟩,⟨(R u96 Z1640 96),Z6924,(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2652,(R Z4130 u84 84)⟩,⟨⟨(R u7 Z713 7),(R Z5671 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1827,(R Z7093 u116 116),Z1827,Z1827⟩,(R u121 Z2961 121),(R Z4618 u127 127)⟩,⟨⟨Z972,(R (R Z5842 u112 112) u127 127),Z972,Z972⟩,⟨(R u121 Z2115 121),Z7274,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3427,(R Z5018 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5026 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z977,(R (R (R Z5849 u112 112) u117 117) u127 127),Z977,Z977⟩,⟨(R u121 Z2125 121),Z7289,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3439⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5172 u84 84) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6795,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2294 u76 76) u112 112),Z7581,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3713⟩,⟨⟨(R u12 Z456 12),(R Z5377 u90 90),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R u96 Z1657 96) u128 128),Z6937,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,Z2659,(R Z4152 u84 84)⟩,⟨⟨(R u7 Z722 7),(R Z5686 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u104 Z1845 104),Z7103,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u57 Z3019 57),(R Z4655 u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5067 u84 84) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1044,Z6717,Z1044,Z1044⟩,⟨Z2194,Z7412,Z2194,Z2194⟩,Z3515⟩,⟨⟨(R u71 Z318 71),(R (R Z5193 u86 86) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1375,Z6817,Z1375,Z1375⟩,⟨Z2413,(R Z7616 u116 116),Z2413,Z2413⟩,Z3783⟩,⟨⟨Z545,(R (R (R Z5402 u90 90) u112 112) u127 127),Z545,Z545⟩,⟨Z1726,(R Z6980 u116 116),Z1726,Z1726⟩,Z2677,(R Z4284 u90 90)⟩,⟨⟨Z773,Z5720,Z773,Z773⟩,⟨(R Z1922 u117 117),(R Z7150 u116 116),(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3071,(R (R Z4911 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5092 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1135 7),Z6742,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2233,Z7490,Z2233,Z2233⟩,Z3568⟩,⟨⟨(R u7 Z335 7),(R (R Z5270 u86 86) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u12 Z1397 12),Z6878,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u121 Z2535 121),(R Z7746 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3840⟩,⟨⟨(R u12 Z563 12),Z5478,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1757,Z7049,Z1757,Z1757⟩,(R (R Z2744 u54 54) u61 61),(R Z4376 u93 93)⟩,⟨⟨Z864,(R Z5772 u112 112),Z864,Z864⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z7200 u116 116),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u64 (R u62 Z3276 62) 64),(R (R (R Z4938 u78 78) u90 90) u93 93)⟩⟩,⟨⟨⟨Z141,(R (R Z5134 u84 84) u117 117),Z141,Z141⟩,⟨(R u71 Z1172 71),(R Z6762 u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u12 Z2255 12),(R Z7520 u116 116),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3641⟩,⟨⟨Z387,(R Z5321 u90 90),Z387,Z387⟩,⟨Z1569,Z6897,Z1569,Z1569⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z4068 u78 78) u93 93)⟩,⟨⟨(R Z651 u93 93),(R (R Z5567 u93 93) u112 112),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1808,Z7074,Z1808,Z1808⟩,(R u104 Z2914 104),(R Z4562 u112 112)⟩,⟨⟨Z941,(R Z5818 u112 112),Z941,Z941⟩,⟨(R u104 Z2075 104),Z7241,(R u104 Z2075 104),(R u104 Z2075 104)⟩,Z3375,(R (R Z4965 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5035 u78 78) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z982,Z5854,Z982,Z982⟩,⟨(R (R Z2159 u46 46) u58 58),Z7298,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3451⟩,⟨⟨Z268,(R (R Z5176 u84 84) u112 112),Z268,Z268⟩,⟨Z1341,Z6800,Z1341,Z1341⟩,⟨Z2334,Z7588,Z2334,Z2334⟩,Z3722⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z5383 u90 90) u112 112),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u1 Z1672 1),Z6946,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2663 u116 116),(R (R Z4162 u84 84) u112 112)⟩,⟨⟨(R u71 Z736 71),(R Z5691 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u104 Z1851 104),Z7110,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u57 Z3029 57),(R (R Z4672 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5073 u84 84) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1072 u86 86) u117 117),(R Z6729 u116 116),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨Z2212,(R Z7421 u116 116),Z2212,Z2212⟩,Z3524⟩,⟨⟨(R u71 Z322 71),(R (R Z5206 u86 86) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1381,Z6832,Z1381,Z1381⟩,⟨Z2438,Z7633,Z2438,Z2438⟩,Z3795⟩,⟨⟨(R u12 Z550 12),(R (R Z5416 u90 90) u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1740,(R Z6999 u116 116),Z1740,Z1740⟩,Z2681,(R Z4306 u90 90)⟩,⟨⟨(R u1 Z817 1),(R (R Z5737 u112 112) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z7167,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,Z3091,(R (R Z4915 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5097 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1143 7),Z6748,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2239,Z7495,Z2239,Z2239⟩,Z3574⟩,⟨⟨(R u7 Z340 7),(R Z5282 u86 86),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u12 Z1404 12),Z6884,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u121 Z2548 121),Z7831,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3864⟩,⟨⟨(R u12 Z569 12),(R Z5489 u112 112),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1761,Z7054,Z1761,Z1761⟩,Z2836,(R (R Z4396 u93 93) u112 112)⟩,⟨⟨Z882,(R Z5789 u112 112),Z882,Z882⟩,⟨(R u71 Z2016 71),Z7207,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3325,(R (R (R Z4945 u78 78) u90 90) u112 112)⟩⟩,⟨⟨⟨Z164,(R Z5143 u84 84),Z164,Z164⟩,⟨Z1195,Z6780,Z1195,Z1195⟩,⟨Z2259,Z7548,Z2259,Z2259⟩,Z3647⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5339 u90 90) u93 93) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1579,Z6903,Z1579,Z1579⟩,Z2620,(R Z4084 u78 78)⟩,⟨⟨Z663,(R (R (R Z5571 u93 93) u112 112) u127 127),Z663,Z663⟩,⟨Z1816,(R Z7080 u116 116),Z1816,Z1816⟩,(R u57 Z2945 57),Z4590⟩,⟨⟨Z961,(R Z5827 u127 127),Z961,Z961⟩,⟨(R (R u104 Z2081 104) u112 112),Z7254,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,Z3384,(R (R Z4976 u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5056 u78 78) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z986,(R Z5862 u127 127),Z986,Z986⟩,⟨Z2171,Z7322,Z2171,Z2171⟩,Z3498⟩,⟨⟨(R Z295 u78 78),(R Z5181 u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1358,Z6807,Z1358,Z1358⟩,⟨(R (R Z2345 u110 110) u125 125),Z7593,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3754⟩,⟨⟨(R u12 Z503 12),(R (R Z5389 u90 90) u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u65 Z1694 65),Z6956,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2669,(R Z4256 u90 90)⟩,⟨⟨(R u71 Z745 71),Z5696,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1859,Z7120,Z1859,Z1859⟩,(R u57 Z3033 57),(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5081 u84 84) u90 90) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1079,Z6734,Z1079,Z1079⟩,⟨Z2220,(R Z7466 u116 116),Z2220,Z2220⟩,Z3545⟩,⟨⟨(R u71 Z327 71),(R (R Z5221 u86 86) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1388,(R Z6837 u116 116),Z1388,Z1388⟩,⟨(R (R Z2450 u112 112) u127 127),Z7654,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3818⟩,⟨⟨(R u12 Z554 12),(R Z5453 u127 127),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1746,Z7038,Z1746,Z1746⟩,Z2685,Z4324⟩,⟨⟨(R u65 Z843 65),(R Z5754 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7185,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z4920 u78 78) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5106 u84 84) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1149 7),Z6752,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2243,Z7508,Z2243,Z2243⟩,Z3594⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5297 u86 86) u112 112) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u12 Z1414 12),Z6888,(R u12 Z1414 12),(R u12 Z1414 12)⟩,(R (R Z2582 u54 54) u58 58),Z3881⟩,⟨⟨Z609,(R Z5508 u127 127),Z609,Z609⟩,⟨Z1773,Z7060,Z1773,Z1773⟩,Z2857,(R (R Z4420 u93 93) u127 127)⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5800 u112 112),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u71 Z2022 71),Z7217,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3339,(R (R Z4950 u78 78) u90 90)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5157 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u96 Z1217 96),Z6785,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2270,(R Z7562 u116 116),Z2270,Z2270⟩,Z3663⟩,⟨⟨(R u65 Z428 65),(R Z5364 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u94 Z1633 94) 96),Z6918,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,Z2634,(R (R Z4120 u78 78) u127 127)⟩,⟨⟨Z705,Z5663,Z705,Z705⟩,⟨Z1821,Z7085,Z1821,Z1821⟩,(R u121 Z2955 121),Z4598⟩,⟨⟨(R Z968 u84 84),(R Z5838 u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u57 Z2089 57),Z7264,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3390,(R Z5013 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5063 u84 84) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z990,Z6713,Z990,Z990⟩,⟨(R Z2186 u122 122),Z7400,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3505⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1369,Z6811,Z1369,Z1369⟩,⟨Z2402,Z7602,Z2402,Z2402⟩,Z3776⟩,⟨⟨(R Z540 u76 76),(R (R Z5398 u90 90) u112 112),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1701 65),(R Z6969 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2673,(R Z4274 u90 90)⟩,⟨⟨(R u71 Z751 71),Z5705,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1893,Z7130,Z1893,Z1893⟩,(R u121 Z3048 121),(R (R (R Z4905 u78 78) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6738,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2225,(R Z7472 u116 116),Z2225,Z2225⟩,Z3550⟩,⟨⟨(R u71 Z331 71),(R (R Z5257 u86 86) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1392,Z6862,Z1392,Z1392⟩,⟨Z2507,(R Z7703 u116 116),Z2507,Z2507⟩,Z3825⟩,⟨⟨(R u12 Z558 12),Z5473,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1753,Z7042,Z1753,Z1753⟩,Z2690,(R Z4342 u112 112)⟩,⟨⟨(R u65 Z851 65),(R Z5767 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1993 7),Z7192,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u64 (R u62 Z3265 62) 64),(R (R Z4928 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1165 71),Z6757,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u12 Z2251 12),Z7515,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3611⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5312 u86 86) u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6892,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z4058 u78 78) u90 90)⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z5544 u93 93) u112 112),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1790,Z7069,Z1790,Z1790⟩,(R Z2876 u127 127),Z4484⟩,⟨⟨Z917,Z5808,Z917,Z917⟩,⟨(R u104 Z2062 104),(R Z7225 u116 116),(R u104 Z2062 104),(R u104 Z2062 104)⟩,Z3357,(R Z4957 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5164 u84 84) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1242 57),Z6790,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2290 u76 76) u112 112),Z7572,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3679⟩,⟨⟨(R u12 Z443 12),(R Z5373 u90 90),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z6925,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,Z2655,(R Z4132 u84 84)⟩,⟨⟨(R u7 Z714 7),(R Z5673 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1828,Z7096,Z1828,Z1828⟩,(R u121 Z2962 121),(R Z4620 u127 127)⟩,⟨⟨Z973,(R Z5844 u112 112),Z973,Z973⟩,⟨(R u121 Z2117 121),Z7275,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3428,(R (R Z5020 u78 78) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5027 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z978,(R Z5850 u112 112),Z978,Z978⟩,⟨(R u121 Z2128 121),(R Z7290 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3443⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5173 u84 84) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6796,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2295,Z7584,Z2295,Z2295⟩,Z3715⟩,⟨⟨Z459,(R Z5379 u90 90),Z459,Z459⟩,⟨Z1659,Z6938,Z1659,Z1659⟩,(R Z2660 u116 116),(R Z4154 u84 84)⟩,⟨⟨(R u7 Z723 7),(R Z5687 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1846,Z7104,Z1846,Z1846⟩,(R u57 Z3020 57),(R Z4666 u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5068 u84 84) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1046,Z6718,Z1046,Z1046⟩,⟨Z2196,Z7413,Z2196,Z2196⟩,Z3517⟩,⟨⟨(R u71 Z319 71),(R (R Z5198 u86 86) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1376,Z6818,Z1376,Z1376⟩,⟨Z2418,Z7627,Z2418,Z2418⟩,Z3784⟩,⟨⟨(R u12 Z547 12),(R Z5406 u90 90),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1729,Z6982,Z1729,Z1729⟩,Z2678,(R (R Z4286 u90 90) u112 112)⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),Z5722,(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨(R Z1923 u117 117),Z7154,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u64 Z3077 64),(R (R Z4912 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5093 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1137 7),Z6744,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2236,Z7491,Z2236,Z2236⟩,Z3569⟩,⟨⟨(R u7 Z336 7),(R (R Z5276 u86 86) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1398,(R Z6879 u116 116),Z1398,Z1398⟩,⟨(R u121 Z2541 121),(R Z7752 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3854⟩,⟨⟨(R u12 Z564 12),(R Z5480 u127 127),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1758,Z7050,Z1758,Z1758⟩,Z2825,(R Z4384 u93 93)⟩,⟨⟨Z875,(R (R Z5773 u112 112) u127 127),Z875,Z875⟩,⟨(R u104 (R u71 Z2010 71) 104),Z7202,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u64 (R u62 Z3278 62) 64),(R (R Z4940 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z5135 u84 84),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u71 Z1174 71),Z6764,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2256,(R Z7529 u116 116),Z2256,Z2256⟩,Z3642⟩,⟨⟨(R u1 Z389 1),(R (R Z5326 u90 90) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1574 u32 32),Z6898,(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2613,(R Z4074 u78 78)⟩,⟨⟨Z653,(R (R (R Z5568 u93 93) u112 112) u117 117),Z653,Z653⟩,⟨Z1813,Z7075,Z1813,Z1813⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z4564 u112 112)⟩,⟨⟨Z942,(R Z5820 u112 112),Z942,Z942⟩,⟨(R (R u104 Z2077 104) u112 112),Z7244,(R (R u104 Z2077 104) u112 112),(R (R u104 Z2077 104) u112 112)⟩,Z3378,(R (R Z4969 u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5040 u78 78) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z983,Z5855,Z983,Z983⟩,⟨(R (R Z2161 u46 46) u58 58),Z7299,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3454⟩,⟨⟨Z269,(R (R (R Z5177 u84 84) u112 112) u127 127),Z269,Z269⟩,⟨Z1346,Z6802,Z1346,Z1346⟩,⟨Z2336,Z7589,Z2336,Z2336⟩,Z3724⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5384 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u1 Z1678 1),Z6949,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R Z2664 u116 116),(R Z4170 u84 84)⟩,⟨⟨(R u71 Z739 71),(R (R Z5692 u112 112) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1853,(R Z7116 u116 116),Z1853,Z1853⟩,(R u57 Z3030 57),Z4674⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1073 u86 86) u93 93) u117 117),Z6731,(R (R (R Z1073 u86 86) u93 93) u117 117),(R (R (R Z1073 u86 86) u93 93) u117 117)⟩,⟨Z2216,(R Z7442 u116 116),Z2216,Z2216⟩,Z3530⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5207 u86 86) u90 90) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1384,Z6833,Z1384,Z1384⟩,⟨Z2440,Z7639,Z2440,Z2440⟩,Z3799⟩,⟨⟨(R u12 Z551 12),(R (R Z5417 u90 90) u127 127),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1741,Z7018,Z1741,Z1741⟩,Z2682,(R (R Z4310 u90 90) u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z5748 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1951 104),(R Z7168 u116 116),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R Z3095 u58 58),(R (R Z4916 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5100 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1145 7),Z6749,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2240,Z7497,Z2240,Z2240⟩,Z3579⟩,⟨⟨(R u7 Z342 7),(R Z5283 u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u12 Z1408 12),Z6885,(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2560,(R Z7840 u116 116),Z2560,Z2560⟩,Z3866⟩,⟨⟨(R u12 Z570 12),(R Z5492 u112 112),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨Z1762,Z7055,Z1762,Z1762⟩,Z2848,(R Z4404 u93 93)⟩,⟨⟨Z887,(R Z5795 u127 127),Z887,Z887⟩,⟨(R u71 Z2018 71),Z7211,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3326,(R (R Z4946 u78 78) u90 90)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5148 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1203 u32 32),Z6782,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u12 Z2260 12),(R Z7550 u116 116),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3649⟩,⟨⟨(R u65 Z422 65),(R Z5353 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1584 96),Z6905,(R u96 Z1584 96),(R u96 Z1584 96)⟩,Z2623,(R Z4088 u78 78)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5576 u93 93) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1817,Z7082,Z1817,Z1817⟩,(R u57 Z2946 57),Z4592⟩,⟨⟨(R Z964 u84 84),(R Z5831 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R u104 Z2082 104) u112 112),(R Z7255 u116 116),(R (R u104 Z2082 104) u112 112),(R (R u104 Z2082 104) u112 112)⟩,Z3385,(R Z4992 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5057 u84 84) u86 86) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z987,(R Z5868 u127 127),Z987,Z987⟩,⟨Z2177,Z7329,Z2177,Z2177⟩,Z3500⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z5182 u84 84) u127 127),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1363,Z6808,Z1363,Z1363⟩,⟨(R (R Z2346 u110 110) u125 125),Z7594,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3756⟩,⟨⟨Z519,(R (R Z5390 u90 90) u112 112),Z519,Z519⟩,⟨(R u65 Z1695 65),(R Z6957 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2670,(R (R Z4260 u90 90) u93 93)⟩,⟨⟨(R u71 Z746 71),(R Z5697 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u104 Z1862 104),Z7124,(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u57 Z3034 57),(R Z4730 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5082 u84 84) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1082,Z6735,Z1082,Z1082⟩,⟨Z2222,Z7468,Z2222,Z2222⟩,Z3546⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5228 u86 86) u93 93) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1389,(R Z6846 u116 116),Z1389,Z1389⟩,⟨(R (R Z2451 u112 112) u127 127),Z7659,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3821⟩,⟨⟨(R u12 Z555 12),Z5465,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1749,Z7039,Z1749,Z1749⟩,Z2686,Z4332⟩,⟨⟨(R u65 Z845 65),Z5758,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1977,Z7188,Z1977,Z1977⟩,(R (R Z3120 u122 122) u128 128),(R (R (R Z4921 u78 78) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5108 u84 84) u93 93) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1158 71),Z6753,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2245,Z7509,Z2245,Z2245⟩,Z3608⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5301 u86 86),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u96 Z1427 96),Z6889,(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R (R Z2585 u54 54) u58 58),(R (R Z4049 u78 78) u84 84)⟩,⟨⟨Z621,(R (R Z5525 u93 93) u112 112),Z621,Z621⟩,⟨Z1787,Z7061,Z1787,Z1787⟩,Z2858,Z4474⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5801 u112 112) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),Z7220,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3351,(R (R (R Z4951 u78 78) u90 90) u127 127)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5158 u84 84) u112 112),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u96 Z1228 96),Z6786,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2271,(R Z7564 u116 116),Z2271,Z2271⟩,Z3666⟩,⟨⟨(R u65 Z431 65),(R (R Z5366 u90 90) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1637 96),Z6919,(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2635,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R u7 Z707 7),(R Z5665 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1822,Z7087,Z1822,Z1822⟩,(R u121 Z2956 121),Z4602⟩,⟨⟨Z969,(R Z5840 u112 112),Z969,Z969⟩,⟨(R u57 Z2095 57),Z7265,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3424,(R Z5015 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5064 u84 84) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z992,Z6714,Z992,Z992⟩,⟨(R (R Z2187 u110 110) u122 122),Z7403,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3506⟩,⟨⟨(R u7 Z315 7),(R Z5190 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1370,Z6814,Z1370,Z1370⟩,⟨Z2404,(R Z7603 u116 116),Z2404,Z2404⟩,Z3778⟩,⟨⟨(R Z541 u76 76),(R (R (R Z5399 u90 90) u112 112) u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u65 Z1704 65),Z6972,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2674,(R Z4276 u90 90)⟩,⟨⟨Z754,(R Z5706 u127 127),Z754,Z754⟩,⟨Z1897,Z7134,Z1897,Z1897⟩,(R u121 Z3058 121),(R (R Z4906 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5088 u84 84) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6739,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2226,Z7483,Z2226,Z2226⟩,Z3563⟩,⟨⟨(R u71 Z332 71),(R (R Z5261 u86 86) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1393,Z6866,Z1393,Z1393⟩,⟨(R u57 Z2509 57),Z7715,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3830⟩,⟨⟨(R u12 Z559 12),(R Z5474 u112 112),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1754,Z7043,Z1754,Z1754⟩,Z2692,(R Z4344 u112 112)⟩,⟨⟨(R u65 Z853 65),(R Z5768 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1995 7),Z7195,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u64 (R u62 Z3266 62) 64),(R (R Z4931 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5131 u84 84) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1167 71),Z6758,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u12 Z2252 12),Z7516,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3613⟩,⟨⟨(R u71 Z368 71),(R Z5317 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6893,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z4060 u78 78) u90 90)⟩,⟨⟨(R Z647 u78 78),(R (R Z5552 u93 93) u112 112),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1791,Z7071,Z1791,Z1791⟩,(R (R Z2877 u117 117) u127 127),(R Z4486 u112 112)⟩,⟨⟨Z926,(R Z5810 u127 127),Z926,Z926⟩,⟨(R u104 Z2068 104),Z7226,(R u104 Z2068 104),(R u104 Z2068 104)⟩,Z3359,(R (R Z4959 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5165 u84 84) u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1248 57),(R Z6791 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z7576 u116 116),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3707⟩,⟨⟨(R u12 Z452 12),(R Z5374 u90 90),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u96 (R u94 Z1644 94) 96),Z6928,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,Z2656,(R (R Z4136 u84 84) u93 93)⟩,⟨⟨(R u7 Z716 7),Z5678,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1833,Z7097,Z1833,Z1833⟩,(R u121 Z2963 121),(R Z4624 u112 112)⟩,⟨⟨Z974,(R Z5845 u112 112),Z974,Z974⟩,⟨(R u121 Z2119 121),(R Z7276 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3430,(R Z5021 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21643 ok21643)
