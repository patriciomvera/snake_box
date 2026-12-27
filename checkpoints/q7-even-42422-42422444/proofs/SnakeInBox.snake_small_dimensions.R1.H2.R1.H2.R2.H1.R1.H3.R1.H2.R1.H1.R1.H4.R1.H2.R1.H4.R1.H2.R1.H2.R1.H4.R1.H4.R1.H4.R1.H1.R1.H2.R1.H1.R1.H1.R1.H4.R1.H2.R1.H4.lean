import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s16495 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 128650914381878) (lf 548871) (lf 548871)) (node (lf 95119232770189) (lf 7674737328758622568468) (lf 95119232770189) (lf 95119232770189)) (lf 12765696389844703002698) (lf 3539325)) (node (node (lf 7527046286980976582794) (lf 1053965465221333064) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 532533) (lf 8191246171619522560036) (lf 532533) (lf 532533)) (lf 13208337187768711561254) (lf 6862963500321660567580)) (node (node (lf 14563844233) (lf 5460866824533992112136) (lf 14563844233) (lf 14563844233)) (node (lf 57729259987013) (lf 7674755370644922777670) (lf 57729259987013) (lf 57729259987013)) (lf 1085498367919587536) (lf 8265006130714777223212)) (node (node (lf 123708011454623) (lf 7305793433487435923464) (lf 123708011454623) (lf 123708011454623)) (lf 7449731147) (lf 3195211) (lf 918833288083767348))) (node (node (node (lf 1597587) (lf 1080966173204283450) (lf 1597587) (lf 1597587)) (node (lf 7449600047) (lf 7969849206241004863510) (lf 7449600047) (lf 7449600047)) (lf 15101305045) (lf 98965107179572)) (node (node (lf 1695903) (lf 112158239932492) (lf 1695903) (lf 1695903)) (node (lf 4094124085) (lf 7969849215037097885734) (lf 4094124085) (lf 4094124085)) (lf 109412288176133265261609002) (lf 85766739247132)) (node (node (lf 6862900449933387776138) (lf 5682272789415183171592) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 57729796874249) (lf 892989) (lf 981879284820557868)) (node (node (lf 3557138469) (lf 8560226073697495678984) (lf 3557138469) (lf 3557138469)) (lf 62127843418185) (lf 3408215) (lf 8855446060660679245876))) (node (node (node (lf 73735) (lf 1080969471202082880) (lf 73735) (lf 73735)) (node (lf 132503030849709) (lf 7453376403172240179226) (lf 132503030849709) (lf 132503030849709)) (lf 14967070879) (lf 131950724382774)) (node (node (lf 10805715081) (lf 1080980466855444564) (lf 10805715081) (lf 10805715081)) (node (lf 12819325103) (lf 7305703380186586021930) (lf 12819325103) (lf 12819325103)) (lf 1941739) (lf 918820090991411228)) (node (node (lf 121506840682651) (lf 6125039683181291503624) (lf 121506840682651) (lf 121506840682651)) (lf 129206509461699) (lf 3195149) (lf 1080962874132054068)) (node (node (lf 401447) (lf 7674539165976971395084) (lf 401447) (lf 401447)) (lf 1080978823360118928) (lf 3457383) (lf 1008911876090232886))) (node (node (node (lf 614411) (lf 112158239719496) (lf 614411) (lf 614411)) (node (lf 3557072917) (lf 7305793446681575456800) (lf 3557072917) (lf 3557072917)) (lf 1013431976714764448) (lf 116557292945492)) (node (node (lf 12147990677) (lf 1080992561483350122) (lf 12147990677) (lf 12147990677)) (node (lf 13624729795) (lf 7305793463174249873470) (lf 13624729795) (lf 13624729795)) (lf 16175194319) (lf 8633886968994110799916)) (node (node (lf 10805829783) (lf 7674593206973476683784) (lf 10805829783) (lf 10805829783)) (lf 121509793849541) (lf 3162411) (lf 864790092555223092)) (node (node (lf 102815948431523) (lf 7453376395475658784780) (lf 102815948431523) (lf 102815948431523)) (lf 12617996333166656897094) (lf 3506547) (lf 1053954470104891446)))) (node (node (node (node (lf 1138821) (lf 864793391090106426) (lf 1138821) (lf 1138821)) (node (lf 1062946280693907620) (lf 6125039690877872898070) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 122610379350171) (lf 85770967646236)) (node (node (lf 1187979) (lf 8053899336) (lf 1187979) (lf 1187979)) (node (lf 1531963) (lf 8560289139485441769508) (lf 1531963) (lf 1531963)) (lf 7584161895) (lf 774704905868115996)) (node (node (lf 118757323341960) (lf 6124949611188743929864) (lf 118757323341960) (lf 118757323341960)) (node (lf 44535120453641) (lf 8191291226307494019142) (lf 44535120453641) (lf 44535120453641)) (lf 1007699) (lf 1053936877918814252)) (node (node (lf 106113677893777) (lf 8191237149027105013768) (lf 106113677893777) (lf 106113677893777)) (lf 14027448519) (lf 3490125) (lf 8855392017465150701620))) (node (node (node (lf 4630585349) (lf 7822338327135587500096) (lf 4630585349) (lf 4630585349)) (node (lf 16040468655) (lf 7674737329858134196246) (lf 16040468655) (lf 16040468655)) (lf 14832803997) (lf 9060286518)) (node (node (lf 2214731789) (lf 981901273039814740) (lf 2214731789) (lf 2214731789)) (node (lf 4362575917) (lf 7674728331454972461094) (lf 4362575917) (lf 4362575917)) (lf 131407411765419) (lf 7084387479601361141788)) (node (node (lf 1286173) (lf 7231799291609604079624) (lf 1286173) (lf 1286173)) (lf 50032947060803) (lf 1958079) (lf 1053936878858616876)) (node (node (lf 12148121765) (lf 8560289124092278980616) (lf 12148121765) (lf 12148121765)) (lf 101553901283135817486237712) (lf 3391835) (lf 1053941276905127988))) (node (node (node (lf 1122439) (lf 8855419045659984740416) (lf 1122439) (lf 1122439)) (node (lf 132503030833297) (lf 7305649331493499338784) (lf 132503030833297) (lf 132503030833297)) (lf 1585320401457315920) (lf 105562444988480)) (node (node (lf 14027071633) (lf 123153356161110) (lf 14027071633) (lf 14027071633)) (node (lf 4362592305) (lf 8560262121186212380714) (lf 4362592305) (lf 4362592305)) (lf 16175177933) (lf 918820093944234012)) (node (node (lf 990879889489084556) (lf 8781370829800298774536) (lf 990879889489084556) (lf 990879889489084556)) (lf 8634004080183119200394) (lf 3260687) (lf 7822257255745224917044)) (node (node (lf 401445) (lf 7305631306099873546252) (lf 401445) (lf 401445)) (lf 5839167571) (lf 3457387) (lf 105561169854518))) (node (node (node (lf 1663115) (lf 1053958868151468104) (lf 1663115) (lf 1663115)) (node (lf 12148048020) (lf 8191246169420499304480) (lf 12148048020) (lf 12148048020)) (lf 7181492323) (lf 123154362794070)) (node (node (lf 14295670933) (lf 747674512212148236) (lf 14295670933) (lf 14295670933)) (node (lf 14295802051) (lf 8191246185913173721150) (lf 14295802051) (lf 14295802051)) (lf 1080995317913600174) (lf 864785690750533676)) (node (node (lf 12819095707) (lf 8781397851398063046664) (lf 12819095707) (lf 12819095707)) (lf 121509793800333) (lf 3457325) (lf 981883680853655604)) (node (node (lf 6862972516324592599178) (lf 8781587004781436207116) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 66526426882133) (lf 3424633) (lf 1053958868151468086)))) (node (node (node (node (lf 1138823) (lf 918836586618650682) (lf 1138823) (lf 1138823)) (node (lf 3288719403) (lf 6272640665065582018582) (lf 3288719403) (lf 3288719403)) (lf 122060556427418) (lf 94567329103916)) (node (node (lf 1695889) (lf 8634031101774372962380) (lf 1695889) (lf 1695889)) (node (lf 94905178124558541550600218) (lf 8560054953404329705510) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 66528037642313) (lf 7527082315773431414812)) (node (node (lf 50031738724379) (lf 7674476113383164837896) (lf 50031738724379) (lf 50031738724379)) (node (lf 48933703852101) (lf 8560262136579375169606) (lf 48933703852101) (lf 48933703852101)) (lf 991349) (lf 8043699245025388494892)) (node (node (lf 15101075617) (lf 7969885227341442498568) (lf 15101075617) (lf 15101075617)) (lf 14966972619) (lf 3342673) (lf 1080962874132316212))) (node (node (node (lf 11074084997) (lf 8043735284817523802176) (lf 11074084997) (lf 11074084997)) (node (lf 12819226791) (lf 7969714100451206758426) (lf 12819226791) (lf 12819226791)) (lf 53332690034775) (lf 116557561364534)) (node (node (lf 3288473609) (lf 116556286312532) (lf 3288473609) (lf 3288473609)) (node (lf 4094009373) (lf 8560181054193896308774) (lf 4094009373) (lf 4094009373)) (lf 129758144315562) (lf 837755300651417628)) (node (node (lf 15944730714125) (lf 8191029983444245594120) (lf 15944730714125) (lf 15944730714125)) (lf 99739700883462732043010058) (lf 3195139) (lf 98960878780468)) (node (node (lf 6912663591) (lf 6124985642184786214924) (lf 6912663591) (lf 6912663591)) (lf 132505178595533) (lf 3277151) (lf 981886979388424246))) (node (node (node (lf 1122313) (lf 1008911877701107776) (lf 1122313) (lf 1122313)) (node (lf 1080961229026328720) (lf 7453232291282698944544) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 123710025212113) (lf 9060401224)) (node (node (lf 10134659219) (lf 1008926171352268890) (lf 10134659219) (lf 10134659219)) (node (lf 106115624206496) (lf 7674737344151785357360) (lf 106115624206496) (lf 106115624206496)) (lf 15906480301) (lf 1008892086491807772)) (node (node (lf 2214846487) (lf 7674584199774221926408) (lf 2214846487) (lf 2214846487)) (lf 44535388921925) (lf 3277079) (lf 7527136372163099492404)) (node (node (lf 401417) (lf 7305658327697637818380) (lf 401417) (lf 401417)) (lf 12544308436063486623764) (lf 3375473) (lf 119852807815222))) (node (node (node (lf 80999653353768227677749252) (lf 6845808712) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3691307031) (lf 7305658340891777351716) (lf 3691307031) (lf 3691307031)) (lf 15839592644) (lf 123154631426144)) (node (node (lf 10256777031044682629126) (lf 1044926380867649574) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 56630687899719) (lf 7969885260326791331908) (lf 56630687899719) (lf 56630687899719)) (lf 13577312604388730732592) (lf 981879282806997036)) (node (node (lf 14966841503) (lf 7231916385199915925512) (lf 14966841503) (lf 14966841503)) (lf 8707854109071898132620) (lf 3359035) (lf 1080962874132201524)) (node (node (lf 8633913991695749628042) (lf 7969687075554907602964) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 53332287332425) (lf 3187075) (lf 1008926169741606966)))) (node (node (node (node (lf 1204363) (lf 981886981401952314) (lf 1204363) (lf 1204363)) (node (lf 3154468903) (lf 8560036930209727168534) (lf 3154468903) (lf 3154468903)) (lf 15101305051) (lf 918833289358835764)) (node (node (lf 1302663) (lf 8855419052257054507084) (lf 1302663) (lf 1302663)) (node (lf 12752216218) (lf 7969786164642314584102) (lf 12752216218) (lf 12752216218)) (lf 1966313) (lf 8633886960198017777692)) (node (node (lf 102814874558611) (lf 6124985639985762959368) (lf 102814874558611) (lf 102814874558611)) (node (lf 48933166948361) (lf 8191327260602071187536) (lf 48933166948361) (lf 48933166948361)) (lf 1007723) (lf 918828890037256236)) (node (node (lf 11476967587) (lf 7674755336560062316552) (lf 11476967587) (lf 11476967587)) (lf 16040845519) (lf 3473749) (lf 8855419039062914973748))) (node (node (node (lf 13221601413) (lf 8855392024062220468288) (lf 13221601413) (lf 13221601413)) (node (lf 4362477613) (lf 8560036932408750424090) (lf 4362477613) (lf 4362477613)) (lf 123710025195679) (lf 123154362794038)) (node (node (lf 9731940489) (lf 8855446078252865290324) (lf 9731940489) (lf 9731940489)) (node (lf 106115691405471) (lf 8191327237512327004198) (lf 106115691405471) (lf 106115691405471)) (lf 7584194637) (lf 8265006121918684200988)) (node (node (lf 10478020867438799962124) (lf 6272586614173472079880) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 120410416455883) (lf 3514795) (lf 981883680853508148)) (node (node (lf 95668720124038) (lf 6051225687487578062860) (lf 95668720124038) (lf 95668720124038)) (lf 132505178579089) (lf 3490145) (lf 918839882200645686))) (node (node (node (lf 1138699) (lf 1080969471739166784) (lf 1138699) (lf 1138699)) (node (lf 3959873587) (lf 8781397864592202580000) (lf 3959873587) (lf 3959873587)) (lf 123709890961617) (lf 9060679752)) (node (node (lf 46731190509587) (lf 123153356210272) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953452704) (lf 7969930285327948841008) (lf 12953452704) (lf 12953452704)) (lf 13503521126143666798638) (lf 810742494550982700)) (node (node (lf 6375596059) (lf 6494001586253917896712) (lf 6375596059) (lf 6375596059)) (lf 12249124497688531386436) (lf 3211553) (lf 8265006135112823734324)) (node (node (lf 32438613270563) (lf 7305676342096147333132) (lf 32438613270563) (lf 32438613270563)) (lf 120960776315028) (lf 3482023) (lf 8053653558))) (node (node (node (lf 112711552868493) (lf 119853613269064) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120623157) (lf 7305703376888051138596) (lf 8120623157) (lf 8120623157)) (lf 129757942939812) (lf 128652189565034)) (node (node (lf 14563860629) (lf 972881981371777086) (lf 14563860629) (lf 14563860629)) (node (lf 13826056326) (lf 7969930296323065118788) (lf 13826056326) (lf 13826056326)) (lf 132507057856721) (lf 7084387488397454164012)) (node (node (lf 10625756950164884652048) (lf 8560081958509419560968) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 5436465223) (lf 3350935) (lf 8043699249423435006004)) (node (node (lf 90673421238057828838834188) (lf 7969714097152671875092) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 15101272277) (lf 3416479) (lf 123153356161078))))) (node (node (node (node (node (lf 548899) (lf 131949449314358) (lf 548899) (lf 548899)) (node (lf 97318390243469) (lf 8191327227616722354196) (lf 97318390243469) (lf 97318390243469)) (lf 12765696389844703002650) (lf 3383707)) (node (node (lf 7527046286980775231620) (lf 123153356161096) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8120705077) (lf 8781541981979301953572) (lf 8120705077) (lf 8120705077)) (lf 1908841) (lf 7084324429206577840156)) (node (node (lf 14563942537) (lf 5534653800828964536328) (lf 14563942537) (lf 14563942537)) (node (lf 40136939708425) (lf 8191264204709729747014) (lf 40136939708425) (lf 40136939708425)) (lf 1085498367919587504) (lf 864785694508711980)) (node (node (lf 10805813393) (lf 7453367386077380771848) (lf 10805813393) (lf 10805813393)) (lf 6375989319) (lf 3391821) (lf 8265096207105371308084))) (node (node (node (lf 1597603) (lf 105558888218688) (lf 1597603) (lf 1597603)) (node (lf 11879702699) (lf 8560145016600784257046) (lf 11879702699) (lf 11879702699)) (lf 15101305037) (lf 98965375615028)) (node (node (lf 1695919) (lf 8855491109851092566092) (lf 1695919) (lf 1695919)) (node (lf 4094124077) (lf 8560145025396877279270) (lf 4094124077) (lf 4094124077)) (lf 109412288176133265261412394) (lf 918820090991263772)) (node (node (lf 8043492070650799079562) (lf 5903633718300100444168) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 57730333745161) (lf 1711434936395595836) (lf 8634085127377715462188)) (node (node (lf 11611185315) (lf 8781587002582412951560) (lf 11611185315) (lf 11611185315)) (lf 62128917192781) (lf 3424599) (lf 1008905280631341108))) (node (node (node (lf 188423) (lf 105561170034752) (lf 188423) (lf 188423)) (node (lf 132504104607919) (lf 7674737332057157451802) (lf 132504104607919) (lf 132504104607919)) (lf 1008928926708908190) (lf 9060679734)) (node (node (lf 11879456905) (lf 119854821228630) (lf 11879456905) (lf 11879456905)) (node (lf 12819325087) (lf 7453376411968333201450) (lf 12819325087) (lf 12819325087)) (lf 15906726093) (lf 85768752660508)) (node (node (lf 121506572230797) (lf 7231844327605877866504) (lf 121506572230797) (lf 121506572230797)) (lf 129207314800843) (lf 3162383) (lf 98964100005940)) (node (node (lf 3288653833) (lf 7969687071156861091852) (lf 3288653833) (lf 3288653833)) (lf 8855446076609906966672) (lf 3359083) (lf 105559961894966))) (node (node (node (lf 1155211) (lf 116554004594760) (lf 1155211) (lf 1155211)) (node (lf 93091568025196665124454420) (lf 7674728328156437577760) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1013431976714698912) (lf 1008922873824018516)) (node (node (lf 14295474325) (lf 720652914045222924) (lf 14295474325) (lf 14295474325)) (node (lf 1613893) (lf 7674728344649111994430) (lf 1613893) (lf 1613893)) (lf 16175194287) (lf 8855247897879028072492)) (node (node (lf 12819112095) (lf 7969741112153366380552) (lf 12819112095) (lf 12819112095)) (lf 121509793849485) (lf 3375405) (lf 918833285130944564)) (node (node (lf 102816082649251) (lf 7674737324360576057356) (lf 102816082649251) (lf 102816082649251)) (lf 1777753) (lf 3252619) (lf 112158239719478)))) (node (node (node (node (lf 1204357) (lf 918836583665827898) (lf 1204357) (lf 1204357)) (node (lf 1062946280693907596) (lf 7305631311597431685142) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 121510733373595) (lf 85771236081692)) (node (node (lf 1187975) (lf 1080992560946430024) (lf 1187975) (lf 1187975)) (node (lf 34638576050203) (lf 6494019617145101828134) (lf 34638576050203) (lf 34638576050203)) (lf 66527500755017) (lf 810733698457960476)) (node (node (lf 118757994446984) (lf 7231754255613330292744) (lf 118757994446984) (lf 118757994446984)) (node (lf 57730333745223) (lf 8560226107782356140102) (lf 57730333745223) (lf 57730333745223)) (lf 811091) (lf 1080958476085690412)) (node (node (lf 123708011454621) (lf 8560172030501967134728) (lf 123708011454621) (lf 123708011454621)) (lf 14966989007) (lf 3178833) (lf 954862085102796852))) (node (node (node (lf 4630618117) (lf 8265060184905422045248) (lf 4630618117) (lf 4630618117)) (node (lf 11745452199) (lf 6051252716781923729434) (lf 11745452199) (lf 11745452199)) (lf 14832738461) (lf 9328721974)) (node (node (lf 3288473613) (lf 1008922871206690900) (lf 3288473613) (lf 3288473613)) (node (lf 4362575901) (lf 7453376409769309945894) (lf 4362575901) (lf 4362575901)) (lf 130857723322570) (lf 7822257242551085383708)) (node (node (lf 18143888236565) (lf 7305586267904576503816) (lf 18143888236565) (lf 18143888236565)) (lf 58829979623499) (lf 1827007) (lf 1080958476622889004)) (node (node (lf 11611185285) (lf 8781650052977196253192) (lf 11611185285) (lf 11611185285)) (lf 101553901350691461298487312) (lf 3440987) (lf 1080962874669400116))) (node (node (node (lf 1237127) (lf 981890279936835648) (lf 1237127) (lf 1237127)) (node (lf 132504104607889) (lf 6272640670563140157472) (lf 132504104607889) (lf 132504104607889)) (lf 1585320401457315872) (lf 105562176946240)) (node (node (lf 14027202705) (lf 128650914381910) (lf 14027202705) (lf 14027202705)) (node (lf 35738356162593) (lf 7305793455477668479024) (lf 35738356162593) (lf 35738356162593)) (lf 16175177901) (lf 954848890963263516)) (node (node (lf 990878240020267148) (lf 6125057697579801018376) (lf 990878240020267148) (lf 990878240020267148)) (lf 8634058124478226456714) (lf 3293455) (lf 8043618184630142189620)) (node (node (lf 3288637449) (lf 7969714092754625363980) (lf 3288637449) (lf 3288637449)) (lf 6107603027) (lf 3506539) (lf 112155286896694))) (node (node (node (lf 24740957921293) (lf 116556286296136) (lf 24740957921293) (lf 24740957921293)) (node (lf 12148048020) (lf 8781541979780278698016) (lf 12148048020) (lf 12148048020)) (lf 15906709669) (lf 119855828107354)) (node (node (lf 117110136348821) (lf 972859991139221526) (lf 117110136348821) (lf 117110136348821)) (node (lf 14295867589) (lf 8560262132181328658494) (lf 14295867589) (lf 14295867589)) (lf 1974385) (lf 94562832269356)) (node (node (lf 14966579355) (lf 7305676339897124077576) (lf 14966579355) (lf 14966579355)) (lf 8707854109071898132676) (lf 3522861) (lf 1008905279020531764)) (node (node (lf 8633859947400709554314) (lf 6051225691885624573972) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 53332287348809) (lf 3449251) (lf 116556286296118)))) (node (node (node (node (lf 1204359) (lf 954865383637680186) (lf 1204359) (lf 1204359)) (node (lf 3288719399) (lf 7453232285785140805654) (lf 3288719399) (lf 3288719399)) (lf 999920078253801626) (lf 98965106638900)) (node (node (lf 1302667) (lf 954875279242330188) (lf 1302667) (lf 1302667)) (node (lf 94905178115550791936065562) (lf 7305703377987562766374) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 8121098345) (lf 7822230220953321111580)) (node (node (lf 50031738740763) (lf 8781280757807751200776) (lf 50031738740763) (lf 50031738740763)) (node (lf 57729796874309) (lf 8781650087062056714310) (lf 57729796874309) (lf 57729796874309)) (lf 958549) (lf 8265060173910305767468)) (node (node (lf 123708011454609) (lf 8191246156226359771144) (lf 123708011454609) (lf 123708011454609)) (lf 16040714443) (lf 3375445) (lf 98964100268084))) (node (node (node (lf 13221568645) (lf 8265096213702441074752) (lf 13221568645) (lf 13221568645)) (node (lf 16040452263) (lf 7231871359099246788634) (lf 16040452263) (lf 16040452263)) (lf 12913153249393756454942) (lf 9060401206)) (node (node (lf 5435957257) (lf 8634058127770183745620) (lf 5435957257) (lf 5435957257)) (node (lf 1564735) (lf 8781541983078813581350) (lf 1564735) (lf 1564735)) (lf 7584194667) (lf 7822284264148849655836)) (node (node (lf 33537051025429) (lf 8781325793804024987656) (lf 33537051025429) (lf 33537051025429)) (lf 99740291179273090748661770) (lf 3260675) (lf 918833285130797108)) (node (node (lf 95668720124038) (lf 7305577262904345001996) (lf 95668720124038) (lf 95668720124038)) (lf 132506252353743) (lf 3318163) (lf 1053944574500094006))) (node (node (node (lf 4899086345) (lf 1080969471202213952) (lf 4899086345) (lf 4899086345)) (node (lf 1080969475564863632) (lf 7674593220167616217120) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 123710025212065) (lf 9328967752)) (node (node (lf 10403094675) (lf 119854821326938) (lf 10403094675) (lf 10403094675)) (node (lf 12953567408) (lf 7969885249331675054128) (lf 12953567408) (lf 12953567408)) (lf 1957999) (lf 85769960865820)) (node (node (lf 4228128799) (lf 7969732104954111623176) (lf 4228128799) (lf 4228128799)) (lf 44535388921869) (lf 3490077) (lf 7822284277342989189172)) (node (node (lf 860209) (lf 7453232280287582666764) (lf 860209) (lf 860209)) (lf 12544308434414017740820) (lf 3408241) (lf 123151745351734))) (node (node (node (lf 81000833945388945089052676) (lf 128649974693960) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638307581975) (lf 7674593222366639472676) (lf 34638307581975) (lf 34638307581975)) (lf 15839592612) (lf 131950724382822)) (node (node (lf 86871553228934) (lf 1044926381270302758) (lf 86871553228934) (lf 86871553228934)) (node (lf 113263053914246) (lf 8191246189211708604484) (lf 113263053914246) (lf 113263053914246)) (lf 132507192074449) (lf 1008900880973873196)) (node (node (lf 1318945) (lf 7305703361494888349704) (lf 1318945) (lf 1318945)) (lf 8707854109071898083468) (lf 3440955) (lf 98964100153396)) (node (node (lf 1417261) (lf 6051252713483388846100) (lf 1417261) (lf 1417261)) (lf 66526963769429) (lf 3219847) (lf 119853613269046)))) (node (node (node (node (lf 1335435) (lf 1008908579166224442) (lf 1335435) (lf 1335435)) (node (lf 7449468971) (lf 8781397859094644441110) (lf 7449468971) (lf 7449468971)) (lf 14832853205) (lf 954862086377865268)) (node (node (lf 1433735) (lf 981896877006602316) (lf 1433735) (lf 1433735)) (node (lf 104466155389082) (lf 8191147093527231856678) (lf 104466155389082) (lf 104466155389082)) (lf 61030211084363) (lf 8855247889082935050268)) (node (node (lf 120409073885339) (lf 7231790284410349322248) (lf 120409073885339) (lf 120409073885339)) (node (lf 57729259970569) (lf 8560262142076933308496) (lf 57729259970569) (lf 57729259970569)) (lf 1007707) (lf 8634031084182186917932)) (node (node (lf 11476983971) (lf 8560199052099731406856) (lf 11476983971) (lf 11476983971)) (lf 8781650092566125297862) (lf 3490133) (lf 981883682867068980))) (node (node (node (lf 11074183301) (lf 954868682172563520) (lf 11074183301) (lf 11074183301)) (node (lf 7583703085) (lf 7453250302382673575962) (lf 7583703085) (lf 7583703085)) (lf 15101321423) (lf 123154631229494)) (node (node (lf 10805715085) (lf 1008922872817385556) (lf 10805715085) (lf 10805715085)) (node (lf 12953575611) (lf 8560262118987189125158) (lf 12953575611) (lf 12953575611)) (lf 7584194605) (lf 864776897207730204)) (node (node (lf 10478020865789331144716) (lf 7305604282303086018568) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 129206375243971) (lf 3227913) (lf 1008905279020384308)) (node (node (lf 3288653861) (lf 6125012663782550487052) (lf 3288653861) (lf 3288653861)) (lf 132506252353681) (lf 3514795) (lf 954868679756480566))) (node (node (node (lf 106507) (lf 981896874993221704) (lf 106507) (lf 106507)) (node (lf 3959840803) (lf 7305676353091263610912) (lf 3959840803) (lf 3959840803)) (lf 123709890961569) (lf 9329115208)) (node (node (lf 46731190509573) (lf 1053965466160939104) (lf 46731190509573) (lf 46731190509573)) (node (lf 5033730115) (lf 8191327243009885143088) (lf 5033730115) (lf 5033730115)) (lf 16175194347) (lf 7527082324569524437036)) (node (node (lf 4228112407) (lf 7231871349203642138632) (lf 4228112407) (lf 4228112407)) (lf 12249124497688531337228) (lf 3244321) (lf 864790091347263540)) (node (node (lf 58827831877675) (lf 7453250294686092181516) (lf 58827831877675) (lf 58827831877675)) (lf 120960574849172) (lf 3506545) (lf 981896874993221686))) (node (node (node (lf 6346382602072256233604) (lf 1053962166686400584) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 532535) (lf 8560081973902582349860) (lf 532535) (lf 532535)) (lf 61029808136231) (lf 131950456012912)) (node (node (lf 10805764233) (lf 972886379418288198) (lf 10805764233) (lf 10805764233)) (node (lf 113263053914246) (lf 8191291225207982391364) (lf 113263053914246) (lf 113263053914246)) (lf 132507057856689) (lf 837764095536480300)) (node (node (lf 10625756967207516225552) (lf 7231979435594699227144) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 6376005711) (lf 3547567) (lf 8265060178308352278580)) (node (node (lf 90673421238059478307602444) (lf 8560036929110215540756) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 15034163412) (lf 3441021) (lf 128649974825014))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7822284280641524072506) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577765) (lf 6125012669280108625942) (lf 130304007577765) (lf 130304007577765)) (lf 12765696388194831515674) (lf 9328574471)) (node (node (lf 253969) (lf 128649974825032) (lf 253969) (lf 253969)) (node (lf 991285) (lf 7969930278730879074340) (lf 991285) (lf 991285)) (lf 66528037642343) (lf 774704904660156444)) (node (node (lf 87970997764232) (lf 5682227753418909384712) (lf 87970997764232) (lf 87970997764232)) (node (lf 48933703852103) (lf 8781560015069509140550) (lf 48933703852103) (lf 48933703852103)) (lf 1085498367919390896) (lf 918828887084433452)) (node (node (lf 12953329821) (lf 7674728314962298044424) (lf 12953329821) (lf 12953329821)) (lf 7449862223) (lf 3440973) (lf 954862083894837300))) (node (node (node (lf 7158066364012550996100) (lf 1008911876090298432) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702695) (lf 7305793441184017317910) (lf 11879702695) (lf 11879702695)) (lf 15101304989) (lf 102263909990454)) (node (node (lf 7600842271574581133446) (lf 1053954471044661324) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4094124061) (lf 7305793449980110340134) (lf 4094124061) (lf 4094124061)) (lf 109412288167125515646877738) (lf 1053928081825644572)) (node (node (lf 8043618172539944263818) (lf 6051207670890045292552) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 99135754527527676485877828) (lf 1941725) (lf 1008900882584829996)) (node (node (lf 12148056227) (lf 8191327221019652587528) (lf 12148056227) (lf 12148056227)) (lf 62128917192777) (lf 3473751) (lf 98964100399156))) (node (node (node (lf 319495) (lf 8265123235300205346880) (lf 319495) (lf 319495)) (node (lf 106114751766673) (lf 8560262112390119358490) (lf 106114751766673) (lf 106114751766673)) (lf 1843297) (lf 9329115190)) (node (node (lf 14026940553) (lf 1053965465221333078) (lf 14026940553) (lf 14026940553)) (node (lf 864796144299262110) (lf 7674737340853250474026) (lf 864796144299262110) (lf 864796144299262110)) (lf 15906726061) (lf 1053928081825792028)) (node (node (lf 720662262378037388) (lf 7305631303900850290696) (lf 720662262378037388) (lf 720662262378037388)) (lf 129207314768067) (lf 3211535) (lf 837768491569725492)) (node (node (lf 319497) (lf 6051252709085342334988) (lf 319497) (lf 319497)) (lf 1080987069898670224) (lf 3391851) (lf 1053947873035026486))) (node (node (node (lf 1269899) (lf 981901273039798344) (lf 1269899) (lf 1269899)) (node (lf 1482916) (lf 7453376406470775062560) (lf 1482916) (lf 1482916)) (lf 1013431976446263456) (lf 116557293224020)) (node (node (lf 12147925125) (lf 720652914447876108) (lf 12147925125) (lf 12147925125)) (node (lf 46734412161093) (lf 7453376422963449479230) (lf 46734412161093) (lf 46734412161093)) (lf 16040943823) (lf 810742498980167724)) (node (node (lf 14966595743) (lf 8191102041038283653128) (lf 14966595743) (lf 14966595743)) (lf 121510062301381) (lf 3391789) (lf 954862082686779444)) (node (node (lf 129205167055019) (lf 7674755338759085572108) (lf 129205167055019) (lf 129205167055019)) (lf 53332287348821) (lf 3375481) (lf 1008922871206674486)))) (node (node (node (node (lf 1335429) (lf 102261427077178) (lf 1335429) (lf 1335429)) (node (lf 1062944631225090188) (lf 6125057705276382412822) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 122610245001371) (lf 94567328563244)) (node (node (lf 1302673) (lf 128650914381896) (lf 1302673) (lf 1302673)) (node (lf 94905178124558541550665770) (lf 7305676356389798494246) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 8121032807) (lf 7084360458003596869660)) (node (node (lf 118757994430600) (lf 7305541231908302716936) (lf 118757994430600) (lf 118757994430600)) (node (lf 48933166964745) (lf 8781587036667273412678) (lf 48933166964745) (lf 48933166964745)) (lf 811059) (lf 94566053642284)) (node (node (lf 12953329809) (lf 7453376393276635529224) (lf 12953329809) (lf 12953329809)) (lf 16040730831) (lf 3211601) (lf 1008905279020646452))) (node (node (node (lf 9463472261) (lf 918839885153534016) (lf 9463472261) (lf 9463472261)) (node (lf 12819226795) (lf 6125039693076896153626) (lf 12819226795) (lf 12819226795)) (lf 8265136760400524181660) (lf 112159514787894)) (node (node (lf 5435957261) (lf 1053958868151484500) (lf 5435957261) (lf 5435957261)) (node (lf 4094074925) (lf 7674737338654227218470) (lf 4094074925) (lf 4094074925)) (lf 130857723322538) (lf 837755299443458076)) (node (node (lf 18143888236557) (lf 7453160220494521352200) (lf 18143888236557) (lf 18143888236557)) (lf 58829979639883) (lf 16040845503) (lf 837768490630168628)) (node (node (lf 12148056197) (lf 8781695088973470040072) (lf 12148056197) (lf 12148056197)) (lf 101553901350691461298454544) (lf 3473755) (lf 864793387331960886))) (node (node (node (lf 1368199) (lf 8634085138372831739968) (lf 1368199) (lf 1368199)) (node (lf 864788446912544912) (lf 7231871362397781671968) (lf 864788446912544912) (lf 864788446912544912)) (lf 1585320401054597152) (lf 105562445381696)) (node (node (lf 1543675923) (lf 131949449314390) (lf 1543675923) (lf 1543675923)) (node (lf 4362477601) (lf 7674728336952530599984) (lf 4362477601) (lf 4362477601)) (lf 1941709) (lf 85769960734748)) (node (node (lf 990879889489035404) (lf 6493992579054663139336) (lf 990879889489035404) (lf 990879889489035404)) (lf 8634058123378647646346) (lf 3326223) (lf 837768494790950964)) (node (node (lf 303113) (lf 6494001588452941152268) (lf 303113) (lf 303113)) (lf 6107619411) (lf 3285391) (lf 116553870278710))) (node (node (node (lf 24740957888517) (lf 119852807929928) (lf 24740957888517) (lf 24740957888517)) (node (lf 4228309031) (lf 6494001601647080685604) (lf 4228309031) (lf 4228309031)) (lf 15637979301) (lf 119856096542810)) (node (node (lf 7822230220957683957892) (lf 765696606900404250) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 14295801989) (lf 7453376426261984362564) (lf 14295801989) (lf 14295801989)) (lf 13577312605488510992464) (lf 918828887084285996)) (node (node (lf 12819095703) (lf 8560054936911655288840) (lf 12819095703) (lf 12819095703)) (lf 8117504253868195217548) (lf 3424565) (lf 98962892193844)) (node (node (lf 8633913991695816810634) (lf 6125012668180596998164) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 66526963769431) (lf 3473785) (lf 128649974693942)))) (node (node (node (node (lf 1335431) (lf 102262635151418) (lf 1335431) (lf 1335431)) (node (lf 4228259887) (lf 7674593214670058078230) (lf 4228259887) (lf 4228259887)) (lf 120960977551514) (lf 98965375074356)) (node (node (lf 1433739) (lf 112158239801420) (lf 1433739) (lf 1433739)) (node (lf 105015911211163) (lf 7453277330577507614758) (lf 105015911211163) (lf 105015911211163)) (lf 7584161865) (lf 8043591149838238384156)) (node (node (lf 102815008792731) (lf 5682263782215928414216) (lf 102815008792731) (lf 102815008792731)) (node (lf 44535120437257) (lf 8191291228506517274698) (lf 44535120437257) (lf 44535120437257)) (lf 958517) (lf 8633995055385167888428)) (node (node (lf 8265006124671624773776) (lf 8560181037701221892104) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 14966972615) (lf 3391829) (lf 8265123228703135580212))) (node (node (node (lf 10000375941) (lf 954868680964603968) (lf 10000375941) (lf 10000375941)) (node (lf 16040583343) (lf 7453232287984164061210) (lf 16040583343) (lf 16040583343)) (lf 123710025195727) (lf 9328836662)) (node (node (lf 3288604689) (lf 981901275053113428) (lf 3288604689) (lf 3288604689)) (node (lf 35738356244535) (lf 8560199068592405823526) (lf 35738356244535) (lf 35738356244535)) (lf 7315742797) (lf 864776896133988380)) (node (node (lf 18143888187405) (lf 5903651732698609958920) (lf 18143888187405) (lf 18143888187405)) (lf 99740291233317385855918090) (lf 3350935) (lf 954862082686631988)) (node (node (lf 11208507526) (lf 7969660049559096819724) (lf 11208507526) (lf 11208507526)) (lf 132506252353741) (lf 3408225) (lf 102262634922038))) (node (node (node (lf 9740205138888510980100) (lf 105561170165824) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3691421747) (lf 8191102054232423186464) (lf 3691421747) (lf 3691421747)) (lf 123710025179345) (lf 128652189450312)) (node (node (lf 10403111059) (lf 1053962167626055770) (lf 10403111059) (lf 10403111059)) (node (lf 12953567392) (lf 8191246178216592326704) (lf 12953567392) (lf 12953567392)) (lf 62129856929895) (lf 1053928082765594652)) (node (node (lf 6375612447) (lf 8560027915313891016712) (lf 6375612447) (lf 6375612447)) (lf 42336231399437) (lf 3522845) (lf 864790090273521716)) (node (node (lf 860169) (lf 7674593209172499939340) (lf 860169) (lf 860169)) (lf 12544308436063486509076) (lf 3441009) (lf 6845694006))) (node (node (node (lf 81000834017446539126980612) (lf 8053768264) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362526773) (lf 8191102056431446442020) (lf 4362526773) (lf 4362526773)) (lf 15570862244) (lf 9060679782)) (node (node (lf 10805764245) (lf 909820591069544490) (lf 10805764245) (lf 10805764245)) (node (lf 113263053914246) (lf 8560181070686570725444) (lf 113263053914246) (lf 113263053914246)) (lf 132507192074417) (lf 1053936877918666796)) (node (node (lf 53330676293661) (lf 7674638242969750470664) (lf 53330676293661) (lf 53330676293661)) (lf 1695823) (lf 3506491) (lf 7822338320538517733428)) (node (node (lf 90673421238059478307651620) (lf 6125039689778361270292) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 66526426865737) (lf 3375485) (lf 1053962166686400566)))) (node (node (node (node (lf 1597579) (lf 102262635282490) (lf 1597579) (lf 1597579)) (node (lf 4228243495) (lf 7453250300183650320406) (lf 4228243495) (lf 4228243495)) (lf 14832853197) (lf 981883684142137396)) (node (node (lf 1695879) (lf 8634085144969901506636) (lf 1695879) (lf 1695879)) (node (lf 12550750362) (lf 8560081975002093977638) (lf 12550750362) (lf 12550750362)) (lf 61030076604459) (lf 810733702887145500)) (node (node (lf 120409073901723) (lf 7305577260705321746440) (lf 120409073901723) (lf 120409073901723)) (lf 57730333810761) (lf 1007675) (lf 954857687056285740)) (node (node (lf 93469629776035) (lf 7969930263337716285448) (lf 93469629776035) (lf 93469629776035)) (lf 1712209) (lf 3539285) (lf 1008905279423381556))) (node (node (node (lf 13221666949) (lf 981890277923536960) (lf 13221666949) (lf 13221666949)) (node (lf 7583834161) (lf 7305793443383040573466) (lf 7583834161) (lf 7583834161)) (lf 15101321375) (lf 128651921014838)) (node (node (lf 11879456909) (lf 116556286443604) (lf 11879456909) (lf 11879456909)) (node (lf 12953575599) (lf 8560289140584953397286) (lf 12953575599) (lf 12953575599)) (lf 7315497005) (lf 8855301932278463594524)) (node (node (lf 10478020867438799912972) (lf 7674539163777948139528) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 129207314784459) (lf 3326217) (lf 98962892046388)) (node (node (lf 319525) (lf 6272586616372495335436) (lf 319525) (lf 319525)) (lf 1080987069898670284) (lf 3359079) (lf 105558888153142))) (node (node (node (lf 221195) (lf 112157031759944) (lf 221195) (lf 221195)) (node (lf 3959840787) (lf 7305703374689027883040) (lf 3959840787) (lf 3959840787)) (lf 123709890896033) (lf 112159246712908)) (node (node (lf 46732801187861) (lf 1080987063925211232) (lf 46732801187861) (lf 46732801187861)) (node (lf 13356277955) (lf 8560262124484747264048) (lf 13356277955) (lf 13356277955)) (lf 132507192090831) (lf 810742496698466348)) (node (node (lf 6375596055) (lf 7305658325498614562824) (lf 6375596055) (lf 6375596055)) (lf 114912724082885) (lf 3277089) (lf 8633941016587685855284)) (node (node (lf 58827831894059) (lf 7305793435686459179020) (lf 58827831894059) (lf 58827831894059)) (lf 990910679573102740) (lf 3359091) (lf 1008918473160097846))) (node (node (node (lf 7526974222789667537028) (lf 1080983764853276744) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8120705079) (lf 7453376408669798318116) (lf 8120705079) (lf 8120705079)) (lf 13208364209916567371846) (lf 131950724448368)) (node (node (lf 10805747849) (lf 972891876976427088) (lf 10805747849) (lf 10805747849)) (node (lf 44535120453701) (lf 8560226106682844512324) (lf 44535120453701) (lf 44535120453701)) (lf 132507057660081) (lf 8633913990591875072044)) (node (node (lf 12953329823) (lf 7305766411889671651336) (lf 12953329823) (lf 12953329823)) (lf 7449747535) (lf 3408201) (lf 8633995059783214399540)) (node (node (lf 97318390292645) (lf 7305793440084505690132) (lf 97318390292645) (lf 97318390292645)) (lf 1794139) (lf 3473789) (lf 8053899318))))) (node (node (node (node (node (lf 1106053) (lf 8043645209526441345082) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 6272586621870053474326) (lf 130303739076749) (lf 130303739076749)) (lf 122610379350219) (lf 85771235541020)) (node (node (lf 81605370723245044590002182) (lf 131948912361544) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 991297) (lf 8191327236412815376420) (lf 991297) (lf 991297)) (lf 62129454243913) (lf 8633850931400998748188)) (node (node (lf 118757994446996) (lf 5903588682303826657288) (lf 118757994446996) (lf 118757994446996)) (node (lf 57729796874311) (lf 7969930297422576746566) (lf 57729796874311) (lf 57729796874311)) (lf 1085497268139327664) (lf 94564845682732)) (node (node (lf 15100813469) (lf 7969876220142187741192) (lf 15100813469) (lf 15100813469)) (lf 14027448523) (lf 3457357) (lf 8634031088580233429044))) (node (node (node (lf 872488965) (lf 105561169920064) (lf 872488965) (lf 872488965)) (node (lf 12819243183) (lf 7674728322658879438870) (lf 12819243183) (lf 12819243183)) (lf 14832804045) (lf 105562176487478)) (node (node (lf 1140957193) (lf 1080976068808933452) (lf 1140957193) (lf 1140957193)) (node (lf 4362575925) (lf 7453367402570055188518) (lf 4362575925) (lf 4362575925)) (lf 131407546245291) (lf 85769960472604)) (node (node (lf 8043618172539877081226) (lf 6124994647185017716744) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1663051) (lf 1933532) (lf 8855491092258906521644)) (node (node (lf 99517413499013) (lf 8560262102494514708488) (lf 99517413499013) (lf 99517413499013)) (lf 101553310987325458780586000) (lf 3359067) (lf 8855491096656953032756))) (node (node (node (lf 581639) (lf 8634058116775067467840) (lf 581639) (lf 581639)) (node (lf 132504104607917) (lf 8781650062872800903194) (lf 132504104607917) (lf 132504104607917)) (lf 53332690018337) (lf 102263910498362)) (node (node (lf 11879587985) (lf 1080987063388209238) (lf 11879587985) (lf 11879587985)) (node (lf 1581121) (lf 8781541985277836836906) (lf 1581121) (lf 1581121)) (lf 1974509) (lf 8633995046589074866204)) (node (node (lf 990879889489084564) (lf 7674566185375712411656) (lf 990879889489084564) (lf 990879889489084564)) (lf 8043708269824413548682) (lf 3244303) (lf 7527109350565335220276)) (node (node (lf 860199) (lf 6125039685380314759180) (lf 860199) (lf 860199)) (lf 1080987069898653840) (lf 3441003) (lf 1080969471201902646))) (node (node (node (lf 1400971) (lf 1008922871206674504) (lf 1400971) (lf 1400971)) (node (lf 1482900) (lf 7674737335355692335136) (lf 1482900) (lf 1482900)) (lf 1013430876934635680) (lf 116557561659476)) (node (node (lf 14295408773) (lf 738667312957390860) (lf 14295408773) (lf 14295408773)) (node (lf 13758931139) (lf 7674737351848366751806) (lf 13758931139) (lf 13758931139)) (lf 16040943791) (lf 837764092583657516)) (node (node (lf 10671579287) (lf 8560036922513145774088) (lf 10671579287) (lf 10671579287)) (lf 114912724033677) (lf 3440941) (lf 98961818452020)) (node (node (lf 129205167022243) (lf 8781559983183671934988) (lf 129205167022243) (lf 129205167022243)) (lf 48934106603593) (lf 3408249) (lf 116555078336566)))) (node (node (node (node (lf 1597573) (lf 102262635036730) (lf 1597573) (lf 1597573)) (node (lf 1062946280693858444) (lf 7010501420816051503126) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 122060556427466) (lf 94567060668460)) (node (node (lf 1433745) (lf 131949449314376) (lf 1433745) (lf 1433745)) (node (lf 94905178124558541550665754) (lf 7969759143044550311974) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7047274569) (lf 810733699665920028)) (node (node (lf 1269787) (lf 7453115184498247565320) (lf 1269787) (lf 1269787)) (node (lf 57729259986953) (lf 8191327255104513048646) (lf 57729259986953) (lf 57729259986953)) (lf 13651140117477859147826) (lf 7822338316140471222316)) (node (node (lf 15100813457) (lf 7674737322161552801800) (lf 15100813457) (lf 15100813457)) (lf 13893198023) (lf 3244369) (lf 1053941275965440052))) (node (node (node (lf 10000343173) (lf 954868679890862144) (lf 10000343173) (lf 10000343173)) (node (lf 16040452267) (lf 7305631313796454940698) (lf 16040452267) (lf 16040452267)) (lf 1826911) (lf 116557292929078)) (node (node (lf 2214731785) (lf 1080980466318360660) (lf 2214731785) (lf 2214731785)) (node (lf 4094074909) (lf 8191246172719034187814) (lf 4094074909) (lf 4094074909)) (lf 1071986469458493610) (lf 8633913981795782049820)) (node (node (lf 33537319477275) (lf 7674521149379438624776) (lf 33537319477275) (lf 33537319477275)) (lf 58829979607107) (lf 15973728446) (lf 864790088797044788)) (node (node (lf 810742502000967812) (lf 6051198665889813790732) (lf 810742502000967812) (lf 810742502000967812)) (lf 123709085573325) (lf 3490139) (lf 102259413696566))) (node (node (node (lf 1630343) (lf 8855446067257749012544) (lf 1630343) (lf 1630343)) (node (lf 1080969475564880044) (lf 7305658338692754096160) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 123710025212121) (lf 116557292929096)) (node (node (lf 1812127763) (lf 8634085152666482901082) (lf 1812127763) (lf 1812127763)) (node (lf 106115691323553) (lf 7453376415266868084784) (lf 106115691323553) (lf 106115691323553)) (lf 1941677) (lf 981870488727535644)) (node (node (lf 2214846491) (lf 7305649318299359805448) (lf 2214846491) (lf 2214846491)) (lf 8634058124478159274122) (lf 3227927) (lf 864790089333997620)) (node (node (lf 860197) (lf 7231871351402665394188) (lf 860197) (lf 860197)) (lf 12544308436063486623812) (lf 3309935) (lf 5771952182))) (node (node (node (lf 42334217805837) (lf 123151745466440) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228309015) (lf 7010510435711887654948) (lf 4228309015) (lf 4228309015)) (lf 15906414757) (lf 123154362990688)) (node (node (lf 10256632915856606773254) (lf 972868787232243750) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 954875284410613892) (lf 7674737355146901635140) (lf 954875284410613892) (lf 954875284410613892)) (lf 13577312605488510992432) (lf 954857684640120876)) (node (node (lf 14966579351) (lf 8781415865796572561416) (lf 14966579351) (lf 14966579351)) (lf 8707800064226900869260) (lf 3522869) (lf 1053941275965325364)) (node (node (lf 8633913990596238000266) (lf 7305604288900155785236) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 66526426882121) (lf 3506553) (lf 8053768246)))) (node (node (node (node (lf 1597575) (lf 8634058113476532584506) (lf 1597575) (lf 1597575)) (node (lf 7449485359) (lf 7969741119849947774998) (lf 7449485359) (lf 7449485359)) (lf 122060489179290) (lf 837768496066019380)) (node (node (lf 1695883) (lf 8634058123372137234508) (lf 1695883) (lf 1695883)) (node (lf 12752216234) (lf 7674638259462424887334) (lf 12752216234) (lf 12752216234)) (lf 8121032777) (lf 810733701679185948)) (node (node (lf 120407194837147) (lf 5903624711100845686792) (lf 120407194837147) (lf 120407194837147)) (node (lf 57730333745221) (lf 8781587038866296668234) (lf 57730333745221) (lf 57730333745221)) (lf 1693419988130267224) (lf 8855355984270085161004)) (node (node (lf 11208532131) (lf 8781541966586139164680) (lf 11208532131) (lf 11208532131)) (lf 16040714439) (lf 3424597) (lf 8634058110177997701172))) (node (node (node (lf 11074117765) (lf 8634031095177303195712) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 7674593216869081333786) (lf 1450033) (lf 1450033)) (lf 15101321435) (lf 119856096297014)) (node (node (lf 5436088337) (lf 8634085149367948017748) (lf 5436088337) (lf 5436088337)) (node (lf 106115691405487) (lf 8560226090190170095654) (lf 106115691405487) (lf 106115691405487)) (lf 7315742765) (lf 8043645193033766928412)) (node (node (lf 10478020867438799962132) (lf 6125012661583527231496) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 113813212455107) (lf 3482023) (lf 98961818304564)) (node (node (lf 11678310534) (lf 5682272791614206427148) (lf 11678310534) (lf 11678310534)) (lf 123709085556881) (lf 3440993) (lf 105557948629046))) (node (node (node (lf 79174032212100) (lf 1053947873974894656) (lf 79174032212100) (lf 79174032212100)) (node (lf 3959857203) (lf 8560036935707285307424) (lf 3959857203) (lf 3959857203)) (lf 123710025113761) (lf 131950724382792)) (node (node (lf 1220629) (lf 1080983765390327898) (lf 1220629) (lf 1220629)) (node (lf 106115624206496) (lf 8781541988576371720240) (lf 106115624206496) (lf 106115624206496)) (lf 62129856929839) (lf 1080949680529866780)) (node (node (lf 2080595991) (lf 6272640657369000624136) (lf 2080595991) (lf 2080595991)) (lf 44535388872717) (lf 3178785) (lf 8043645206227906461748)) (node (node (lf 1400875) (lf 8560036924712169029644) (lf 1400875) (lf 1400875)) (lf 120960776315076) (lf 3457393) (lf 128649974579254))) (node (node (node (lf 112710479126669) (lf 1008926169741606984) (lf 112710479126669) (lf 112710479126669)) (node (lf 450613) (lf 8560036937906308562980) (lf 450613) (lf 450613)) (lf 15839297700) (lf 9329115238)) (node (node (lf 10134659209) (lf 972874284790382640) (lf 10134659209) (lf 10134659209)) (node (lf 13356253318) (lf 8781541999571487998020) (lf 13356253318) (lf 13356253318)) (lf 132507191877809) (lf 94566053494828)) (node (node (lf 10625612834976808796176) (lf 7969786148149640167432) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 5436465227) (lf 3522875) (lf 918833285802065972)) (node (node (lf 90673421238059478307651596) (lf 7305631310497920057364) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 66526963769417) (lf 3391869) (lf 119854821228598)))) (node (node (node (node (lf 1335443) (lf 1053944575440011322) (lf 1335443) (lf 1335443)) (node (lf 7449468967) (lf 7674611229068567592982) (lf 7449468967) (lf 7449468967)) (lf 14832853149) (lf 1008905281906409524)) (node (node (lf 1433759) (lf 1008918474770874444) (lf 1433759) (lf 1433759)) (node (lf 4362575931) (lf 7305766428382346068006) (lf 4362575931) (lf 4362575931)) (lf 109412288176133265261609034) (lf 864776894657511452)) (node (node (lf 120409073868947) (lf 7674512142180183867400) (lf 120409073868947) (lf 120409073868947)) (lf 48933703852041) (lf 1007725) (lf 8634058105779951190060)) (node (node (lf 1351717) (lf 8191291192222633558024) (lf 1351717) (lf 1351717)) (lf 53331750395977) (lf 3359063) (lf 8634085131775761973300))) (node (node (node (lf 13221798021) (lf 1008911876090413120) (lf 13221798021) (lf 13221798021)) (node (lf 106114751783085) (lf 7674728324857902694426) (lf 106114751783085) (lf 106114751783085)) (lf 14967070927) (lf 128652189450294)) (node (node (lf 14026940557) (lf 1053958869091172436) (lf 14026940557) (lf 14026940557)) (node (lf 12953575583) (lf 8781695105466144456742) (lf 12953575583) (lf 12953575583)) (lf 16175177963) (lf 864776898415689756)) (node (node (lf 88521223397525) (lf 8781343808202534502408) (lf 88521223397525) (lf 88521223397525)) (lf 120410416439491) (lf 3178765) (lf 1053941275965177908)) (node (node (lf 2617548809) (lf 7305604284502109274124) (lf 2617548809) (lf 2617548809)) (lf 1008921229322190992) (lf 3424615) (lf 981890277923356726))) (node (node (node (lf 352267) (lf 1053954470104891464) (lf 352267) (lf 352267)) (node (lf 1482805) (lf 7674638256163890004000) (lf 1482805) (lf 1482805)) (lf 1013431976714764496) (lf 112159515148364)) (node (node (lf 12147925139) (lf 131949449314406) (lf 12147925139) (lf 12147925139)) (node (lf 13624713411) (lf 8560289146082511536176) (lf 13624713411) (lf 13624713411)) (lf 132507192090799) (lf 8043591158634331406380)) (node (node (lf 10805829787) (lf 7453232278088559411208) (lf 10805829787) (lf 10805829787)) (lf 121510062301387) (lf 3326241) (lf 8855301945472603127860)) (node (node (lf 90068884532267569981440010) (lf 7674728317161321299980) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 52232641372183) (lf 3424627) (lf 112157031759926))) (node (node (node (lf 7527046280383705464964) (lf 119854821228616) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 991287) (lf 7969885242734605287460) (lf 991287) (lf 991287)) (lf 13208364209916567371814) (lf 774704901438930972)) (node (node (lf 14563942549) (lf 999917872787210328) (lf 14563942549) (lf 14563942549)) (node (lf 48933166964805) (lf 8560262135479863541828) (lf 48933166964805) (lf 48933166964805)) (lf 132506789224625) (lf 7527136367765052981292)) (node (node (lf 15100813471) (lf 7674701293364533772296) (lf 15100813471) (lf 15100813471)) (lf 6375989323) (lf 3162443) (lf 8855355988668131672116)) (node (node (lf 97318390292621) (lf 7674728321559367811092) (lf 97318390292621) (lf 97318390292621)) (lf 52232909840411) (lf 3506557) (lf 1080992560946430006))))))
set_option maxRecDepth 524288 in
private def p16495 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x154e2a985f6979f16d42244bcd823610425e5c59707a12f260d48264978f10745cb4bc58832149a5e1c4231729151e2118bbe848309042a34bc189c602925dfc4c70a4d2ef612382d89777091c16b4b839706145a2d6c5870b592ee61238504976f08bc5dac19903d514ae295829897670f2c2024bb180c20e042a14541801606ba03bc42b00ee0294031814882ef107420a407182ee15040384baf807201f25d6c34b069e0b7c59f40ab81560d540158074975710940a64ba9845213dc1c684e8974f030c019c03316712e96069815f027e04825d1c4c109612e862078124973f094405183c0973b2e741bd838316012e7658a837916052e6e2148526973310ac03f4b8788562e5a4f3c37d13cd14f629e857907592d0e26184b09647136c2574b1f89fa149a411c4270a4d180e15c80a48c03089c0b8854c8bff132459545fd89ba02922acc0d101e515062a08558851b17e4146438f84ae0a32002c38f000913e627c85268bf315c42fa436b899a0daa0bcc54302f117ce1cb82f48be310942934207840e149a2f5c5f70b7211222f0c46b0a4d177e2c485f68bb30f2c17283ce80eb016c03a43a781660e9a2e7c483168517364118b1e819b05440664551863e154202ac04100a9128e28c84a2894b146425244a18a32128224fc519093d100628d840080e3016c038433380c20cca077c04301dd0cc60308330866b018419a407380b601ca2e4c3a31645098e28a826287ab144c1ea43d38a260f4a1e8c51307a1077e02f81de851b147414644058a361012201c51b08050a4e28e829285231474148428f8a3a0a3a1e7c513079d16fe2f585de8b7717ac2df45a38bd6168a2c1c5f90bc115fe2fc85828acb17e42b245438be2150a2bdc5f10afd15de2bd85768adf15ec2b7456b8af615aa2aac57b0aa916e62dd85b88b5f16ec2d7459b8b76166a2c4c5bb0b11154e2dd85528b8717642e445c18bb217022c3c5d90b0d16f630185c28b23180c2de45798af216422d9c5b30b9d16c62e685b08abb17342ae45318be614c2291c6010a4517de2ff85228bc317dc29145338bfa148a287c5e10a1d001629980048a6314c40024b73819e010c5b94b5f88522d7a5a8c51b170d2cee0338b50965f013c597434d81922cea1a3c069068d020e031808280ff018c03f434980d20d2217cc069069906d602681b4836701340d941b7809a06da0f8c06703e107a603381e883d7019c0f541ef80ce07ba079c04b01e501f6031807c80f7018c03d408180c60202091c06502450486032812085ef013c17b42f3809e0be2170c2e105e5066e026819a972f13342934b958986149a2b4c5d90ad12e4e01680b916710bee02782fa8a93136c29740cd819a03ba02bc03100ad021e2a480868d8f04b4363454d81960e2c05240758a9a01d25c2cb8502f516062f985809723019c11180a4869701a41a5454784920292078c0870a8e03c21a7c069069d2e3e026822501490e9e18a83a68b1f14ec2c745438a86021a5c6c4ff04a12dbe0438b6f02f52dc6002808716e214c22a6c54d010d2e2e0cc81ae8a8b15140434b89811a09325c3c3cd0862100a2ebc04d0bad2e162a7855a9703018c05e8203170114d629a85909707148c2f385f90bed14e629c859a8baf08942eb45a98bf216a22f4c5eb0bd1152e2a580868b2b17e42ca4b2783160b5a2fac5f50a45178e1c680a48ac317c42b0453b8bc614ea2b8c6030ae115062f985408bbb143c2918b270bb917ee2fd8522970300dc03d4b7f83160b622a6c5430be214fa29ac0870a6a15325bbc0cf16ed2df60188b3296f700c459c4b7980d20e1c0524b7796ee021a2a7c5e30a9d151e2a785e30a8d2dde2a4838f01dd2dd6171847696e7055c0774b718be615120bcc55702f12dbe5b78556824b019409241ed80ce07b22e2c5f90b8907b611681ec96df17c42a14b6d809a08c42ebc197036514de29b85d696d7003c01181ae96d300cc599412780ca049a03bc42b00ed14e629c85ee8917122c28b4137822204da5b3c0c903292d9617883e096c703841334b61889216542fc85b496bf060c071814696bb03a41334b5b883a149a2efc5df0a1d165e2f5859696b316bc2dd857496af164c2d3c6030b4d2d56063824c96a7143c2d585eb0bbd167e301859e8adb17ac2b641898496090c0524077831201dc0a44b51845a07a25a7c427099a0bac1b545b78a2e11241e3c5e90bd616da1dec3bd01220f1a5a6c51307ce0f241e74b4b801600841774b4985320a745a3c067033208b40f54b4585760a6259bc2e1166d2d0e5a1899d060e26425a1c55113420c2c4c74551863a0c144ca438f8b9a1542179c04f071e0bca1ccc5010a0e08a41cc80a496830ddc1d54b3f88460dca59ec4d10a4d2cee22b838b0789015e02480c300ad2ce60248056966f01a41c78346966b11442934b3180d20b7c59842f5809e0b7417a4b338092031402b4b3186ba0e1c1a34b2f87120bca596c1ad034a0092595c42b0a4d2ca629185a7164f180c2fa48c78a3612f40fa88b98a4615a42ec85fc915f108c293422b8a360cac20241b9837222e41f488c683730fb41f988ae8337066c11581b8964b146c21883cd08012c8e25c83589047208c1f683ef1049208e41183f7107d2c861f683ef0fa52c7e421885107d6209a28bc5110a2d2c761d083a5113d) (ReplayFast.packedGroup 6 0x245c480812d1229182e3058907026224d2305c13502562412302c309062a27f22fcc91d05fa246a2eec4c9104515d61e483ce8ad729c40e58a928aab027404583bf16b6027404583c509920efa2a2c2bb05ad14c620f85268a1f091c0d744d7809a135c0e881cd14d9135e026804912b207244a544af883e05321fec2df068d0a261fe812905120444092893c876f064c1db8462829305245d580d3024d0f0e2ba85af08050d6e25e8358865f1094231416382c62ffa148c2b105210cb60a48147006a01fa194c47308e200fc5f04291897a01bc12ec5330b0e0d6a12dc5df0b9105de26a8469093d056e0ad8177000907660ec8673091e195a0ecc4950912194a0bbc0db1849056e002813b8c8a036c60d40f18c4a03c413b861681e3001406dc06300ce133c0d4820c800b0014323862481b3086c078407784de29ba035c19105a9001603b861b00d60014308860b01b2108c06d861d0cd9036e30882910cfa12ec151861b0c1609640888c37182a19e206cc06900ce197c03789c100c6019c03289bd022230d4336407780d609640028c0f00d2019c3088077185a19b4066865f01b219e40ed832b143a23d428740d9800a01dc0668c2d0cda1844031806501b2182c21480e302950366088862b078503362138b9680ef0014308806b181e199c289807701b2036c33c867d0ce2025c04483c500ce03341d2865a827311a42ee40db80d2019c5a140d9800a01dc338861100d601a40318067099203641b8841d085619b430581110c3223b206cc4c90cce036c03480670cb60fc406c8ba30cf204ec09c84690ced04ee1e782e308e104e628982590a3a051206dc06900ca0f2c0bb866c81b3184404a806900ce006c27f84f3095e19e40ed81b3011200240338b390cee06c454581d112ad01de002806b181e01da066c25903b60a341378a1e80ef197c3338671012e0254044801d0012006c32d82ef077e06cc1cf82e5155209c4513406d874617aa035c0050c890166601844a80232f7c5f94005981e183403b801104fe181c31d815b000a30d431b40058c62308c30282a30a221474031805900ce019408883cb0a4617d42aa85a70b7a2ecc201806b0c5a01bc19489bd136e04ec09c81d901b6036400280cc80d70dfc0888c230c0a0a8c031805900ce01941488641186e18fc0ed832f137a281c2fc806b00da0574286825d04b6128429884d70a890a46211861e82b730b431b81111846181415185110a3a01a4031805900ce0194291856b0aee307430a8c21186e18fc0ed89bd052628ec503829103ea01ac036825d04b60cb4197821502b62dc2610c19f04c9307661182a300d2019c12b85f903b63082591c191020d18d60c882d88c5712fc591461984b20a8c25b8c148a1f09bc14640118c3618ec31a8010828b166c28740778c1a18ac13f8c1c8023025c04a80930022018c03281850292051403b841f01ae038413c8618983b111415185110a3a018c0328c230c0e18d460e86310bee166c0c28149028a107c06b8c2e8c6b018c0328429030a0522315c60d0546144428e862b04fe308c31885f5185a169c31b811116a218d261cc4430a5d30de0348067174518ae30683f3186e09fc04a801b036601a40338ba30546144428e8c230c7e148c0ed856b1872125c3154c39952207040de81f4986f0a8c288851d090609fc6118b82986b106430e460d84fe183230fc4c90c3d30ae0318067048e30aa30dc06300ca186a4d7c9f3025a26ba60ac1db0bf1187e0348063076a0dc230ec06900ca10dc209461b884a062c0a4461985461474288861f0c32186c30e84bd182930ce195840098630f2c1e84c2f87a20f2c31b4c2d80d2019420d84148b3b14745ef456f8ade16724e0c1db11db2e8c33c43c38cfa19c404b808900c6019432f83c3138117e628e806700ca0a4c47685f89857132c10549c1874601bc4e04c2983622a42146c51d05460a32591c06900ce2c8a613c0f505a9309613f82850c29308e0348067096e30865d1863e983f061416a4c1d8c620fcc31d464d8c8a09ec3264c1b84ee188a60cc53907a1305e04b8089078930561f983cb17972f2c2fd4c1397be0f3a608c4db0a09303e049801901e5191e13f8646939704c44e54c0d807201fa146c4b703b60a32605cb2507da10c42d485b5089530260cb81b2980f033c0784c0580c20dfc2a14a33946a0d5451949e982c602924f3c0c702cb059405249e5872e0bca4bcc22303fa15860cc81e8866b0cd44bc81c515390cd60e981c103a2259a198cbff014a019414e41df8a6e17b2001c00313d20e044f2411387fe0cc2001c37713cd00061c0849d043602b41a980730a7e15842bd8333066a00040018bb10226077a601c5b90bed300624e84d897ff019c11680a481e3010c078407980f2082a5fec16701aa03ca5fdc39505e52fe60b48295045a0b125fbc2951675094e05e807e849f094c047824e8c03180416c4be7832210845f346018c02119a5fac42517d1285e1378a1697e70f241f283d097e310842934bef81a604825f6c2e3079d2fae20f8bbe97d3133c2934be788ce118416c860105a92f96299853709e12f8e05f807e97c30b7c1774bdf8b3617da5eec41b07b12f6e0d4826a894717d42de84a297b3165c1ea4bd78a66170c2524bd583160b525e9c41d067a103a5e8c41f1799)) (q (ReplayFast.packedGroup 6 0x11823acc3c907a11ace13c86ec835f008c00781ae8897028c048824d06c50f5625b84b50db506be16f81ae87a70bbc23b4337806e01f20bbc789107501e603c852708160a72099c2750ff101e60eb80790a620c9c5e281ab02ee04cc41b878682671acc225851502660a0c3ac4133906a04cc414417782ee0cdc5b887a8866f05dc4e586ba82ef144c0eb832702ee0cdc1e983d50d910f4e1e984b5105a1e1613a87e2866f2ecc19b878082ef1e1414281768f0b075c193878507a612d4141878f84f21ee23c2c1d7064e1dd419b82ab04fe1cba3bac75104fa1cca3acc893026622f2225ca8b0eea04cc3c243d58d7e1b4c153813287a7144c15780dd14de142c1e94363870e2e6219bc4b50a2604cc28c85130bee166c537850b0f4a1e741f98bed0895092608f84108357149c2058b44832b0e1c1a44133896a2d5a06acbdf07a901e620e8bcd002f04cc14b82c302662d6c3ac852708460d7c1b1820b041a06ac14b81a30492005c0348079032a0cdc0128057053a281c06a81048f1309d43f5475b84f61d0a3acc2470412082c1b1820680f3090403c82350a0901e6120807901491d4e1c9852e8e7f179c2d48b248d7b0a94347444b8a2214642fd85e908e2120c28b43c788960f1c28b46bb8e7e1d72149cb5905250f4e28c85130bf629bc2b6859707a505260c581488d7316a45e74699850609e43dd4017802e1a62099cb2b02651ade3c586b58ea609f439a469b981e1d6234cc09d069d04ce099869903e208b4117852e8d33066423b850d86c2149a100c19908e504ce5ad82010265128e242851682eb124428b416782ce03540914133864e2f5c45786990a3204cc28a8175055e0a9c35c86b30d6e0f2c35a869f0d762c9412a846916a505d609985150d322f5c0eb832702ea143434d84b30946135414188348d372f5c14188388a1b230425984a309aa22f20bac1330a2a1a645eb81d7064e05d4286869b0966128c26a82830d751a6e5eb82830d79143609985150d3214640eb832701ba14340998175115e0a0c06e8bd7064e213c42483f307960f442c985a7164a2102346c2790f8d05d609985150d32075c19381750dae12cc25184d50da505d619381d717ae1a64099851502ea146406e85cb0a1b12cc2fd8a6f0ada165c28583d38a1a098c1e9819f16e9172e13a88028b8f03241e2417590b212cc25184d510a904ce34c8bd703ae0c9c545878f02661e2435984b3094613543c24133915e2f5c1938175147604cc0bbca310d1904ce15587590eae0fcc09981770eb504ce1e585c70b96165c2d7813282eb075c19381750d3612cc25184d50d2d05d619381d717ae22bc6018c0f02ea302c25984a309aa09f439e4c0b8f32302c3c84c0f84fa1cea603c27d0e81300e3af84b3094613543ad478f8f562ecc2598a6f08d21e9234ccbd7115e1a644e588af0d322f5c5b8469997ae0c9c3cf875d0d3205d43c74bd7857628725d9c69d05561d82099cbb302660f4209ec55302792eae2e285d309d92d5e2348a6e840308041d883930a4e0d84431cbd70a09173e1f683f710c515462e7855086e70f2c1b98bb289f309fc39d437396ae0f3a100cb5b069e0b7c5eb8bab16b60d3c16f847108ee08041b9835f0a0a14a414c437389f20dca5f0c2750fdd1e3e3cb879f0f52302c3c74bd783fa11da5d5cb5b069e0084091815f02ce023400780ed167204125ccc3930a09246e48d810a8b7f09d4321447d85e211f2252c5bf0b8e12925c6c3f107ca21ca4e5c28313952dc642b8ac784ea200251dc69b05561d7a41bca3b106d2a2e28885130f151ae615782a70d7129e646d8283109929be28c8bd694770a0c45f46b394760abc15386b294771a4c1558752915b0fac4564a3184fa1a2a50fc24705a5287648b852e940f034c07649fd82ea216243ac3f107e60f9443a473f84fa1cfa355c2a1055e1aaa4e5c2790f89270e3d4827f0e7d128e28c84a28cd30fc41f98772829310940a44657873a19a209bc2a5026d189618786248ca7194c32b49c181962e32206c41b179905ae0b5840c807302f401c4177896605da4dfc4c10955161628b85e90b0926de0c5832e933308940db4943832e06d248ec4c108e5246e2ac810c922f0e4c11784a909d1245601d80ec8cef0abc15886e48cdb19dc4e58a308cd30c24339462b8926122444445cf8c56173a323c29d03fa2d222a8c62b134215444d3462b8c8e18aa2b5c0ad06fa01d20ffc56b038619b203dc4c3067612aa01cc1ff007201ea331c6690cc60fb4330466987e60fa433449018116001c5cc807a91eb0bf44cf48ed87960f3a33ecc030899103620681228cf3116429341af835e11da038c0a900e119de09a812b138519ce339831506362c2a339caef06422bd21b8c41d06e119c610f8219158d19b60df8a788c83005c00384210c81199e4a1894705fa251232fc2fd125d1896183862483bf077c27645358a6a0eaa32dc5390a2d195e32b8af106462bd232bc31906362c42329c303061e0c3457f4647861a0c241878b1a8c83108c177463b8996149a31bc99906aa2442316ca610612298a315c62b063e0c84588462b960e0c8c58546258602261230fc09b011613ec26782508c3b054451646198c3228bc09889c88c3304d409589be8c2f0cf4255461182ae301a306c09900262cac091460b8c16) (ReplayFast.packedGroup 6 0x1bcc25e84b50de91bce3f084b70dd9176615686f30e49142e28585150bee166c13c87dd0fa617643f846ef855a1bbc38e46e18dc212f425a871a8dc3224425b870e87ab20d445d418387aa060c370471f8796100a38bc147029602ec03f437386560dca389c00d00460bba36ec5950b06146c28485190dba0f3a388c51b0a32233a371c71f096a12dc38846df8dbe12d425b87128dbf227425e87228dbb225c172887a8db709fc143872e8b9f146c28c88b286b7300c28a87f90e4a23641ad88db04aa0ab409c458987ee09e43e645858ff20fc43ec450b84f20fcc0f14491891a1db21adc8d1079622ea14dc29b0ee61e8c1f8878a85370a6c334876485371dac1fa878283c71f941fa87d2822b09dc5f340eb822a21d42e780ea822b0a6c0f18114853722ac45d83ef10cd078e1f483f510dd046602580490211045644183e7119103ae45883eb10d500560758bcf05d610a408c8bbf002a0b8c38a81e30db6162421480e30dc60454087835b0dbe1c0414d87a90f362fb43c9429b8852038c08a86df0e2a0a6c36e41e38f2a1e343bd879f0f461e843b581e306560fbc1d0858506b10466214811885370a6c248850a8e030e8c1d287628dc710a40718b5f181a052a1adc7790eee0f341ad46db8db60fdc1f587928db71dcc1f6876686b71df43c086db06b60f542888b288dbf1e443bf87990f4e1dc4195839f0e2d1ae65a884310d71103628b85ef0b7211241d187a70a32103445e46dd8b12145c45e85e7082a16a42e686dd164a0cac36dc6db05521d4236ec6df05521d5a2e6c6dd05521d522dfc46909aa12822c4c51b0a321e5a075c0eb04cd142e3b1876718261da2225c75b0ec1105637082a90eb9103637182a90ebd0d6e3be877916a208ac3bb42a78926125c3b8429b8f4e12443b741e38ed612443d04183897a1df200ac429179e005408cc40d023610fc5dc841480b30194033829a802b00542148bbf179e0bac38a82e30a2a038c08a88470b9a016408c8b2b1096215c42c81831059046608a8bbf1829045615d8185029a0b5c05e8c0c80b31c5428a844b108e2134422882b109e1c0441285f706560e842c4835a802b10a4071801507c60f6200ac429179e0bac0718015022a05cc08c842f177e0a9c38a85150506300c02c4115829a051c6068115033b0244221411988522efc1638bcf05d61c541718a790a32046413e8c1c82332ecc46840158852038c6108bbf179e0ba417582f9077a0bb45b8819d181e0464012801507b1067616385be83070cac12d4015833a2f3c1f1851505d610a45df83bd054e2dc40718c2105d20be438a801505320a5c17b810f022a2ff40eb81e3173214646118183014a0e6c2698c250bea169c2de84a10a1611a460588d297330b1c5cc8bcc984b0b1c5cc4c23829a303405c8104833b2f3c1758429177e2dc407182ed05d2308c0ce8295181d308e61082c705f20ef46118183181a052c08c80250b7f2e642df4c23984205340a38c0d0232022c012419d85822f3c214852708de06dc0ce4bcd98062f3446a84311195308603280630295307614187f896e30b1c5b84bcf88522f3a60ac2791829306e15d82d4982b1efc3dc87bd0f8e1f14609c3a317d92e6613c828313961edc3df87b90f7a1f1c1d2832b1731303e0718429029628ec5af800d00fd302e1158b511129300e28d851911a9211e28d8519108d2fb6195871697cf0a043e44bdf844607aa5ebc0a308852f3e07183da88970a9c2254bcd8e4e145447088a50e520e8c15685ea97730bac16f83489767145446e889f0e4a220c19582ad0742177c1ad4b9988622c5238bc4310d722c9238ac715096a12dc259871696ef010c5bb4b8387460e7c43e47278e4e12dc259872a96eb2dd425a84b70e312dd639484bd114928c60718a308e3f1c7c25e889696e304cc503c27905061f02451c51b140d1c9e47084bb0e511c5638a88a3097a1c9a5acc0ff05a92d5e16f82f88e2b12e425d87148b570f842d1c5a30b552bee5eb8838933f04fc091486395f62c24181899e90830fb41fb887288970ab438040178896210400b8a6f05f20d2c16f802107260e1c050812316ae132c431829c96af008c51d4b53855a1a22595c2a7055a1c0a099c13310a129be2148bbe94770a7414c822d03d522f62888b829083177400b430b863a0c5c1858aee8c8f0fe45f3444b802e106c5df41af898e06ba1a7c4c7108101e62658bb8802f005c03c834f098e112c537852706960be421280a106c6008416f81230c8e11da271c42509c51e261e583c91185138e091829c8897131c225434f89c6005e263807905760d3c297801707260d2a271c079098e138c00b844a89c7131c03c834b05f21e2405083630042003c16f847701e6015c1fd81fd147604221a7c2bb0a5e0a5c1c984e3117a0d3a537c4c9002d28ee05080f301da042c293814105391cfe39f8516946306140a647db84f21f6a424c3871091281e1e58828802f2cac00b46f384f21bca378c2790de122f601181ea90930ed41a5484186960be41c38393177206ba225c1af08960d3a03cc4c700f120e615d829680f32d6c03c483784f21ba241ac2790fc91d961fb87648023144c3e287bd096e0042414c513182506ae0c482d880f301e40d58789835e1e223cec27d0ea11e2622583488ddf09e437747878322))) (q (q (ReplayFast.packedGroup 6 0x1de601380548eef023405083c0851f0964147477580be01744de477181860b62077c151170a03ba3b7c26d14191db626084ac8ecf132c1044765883210dc20844f1846e13c21d4c37707511d8e01286ff81be099a2d6c5ad0dfd1d7e1c883468ebb2cec169436386c61374255475b868a103a24fcbab093d198e01f86e086f70dfc1bd8385162d18860af81208afb15f433182850af9184e26d84ac8afb184c13f86208a5716542be425b8972096a08dc11b0a562f42387c11116a11aee0b98c1a8d67095c150828e8d4b1304293466f86062bf2331c2770c8518fe20d85268917122c337463d879218e660c85168b53136c4df45398996091c281448b84fe18e222ac6630cca0f9433743d7885e1aea1b7c41b07ad0db61b7852506d9100618a802900a90f3e122823f01490dae20c870e82eb1f5c1e7880106d61fb41f7840108aa0fe43f4848b07660ebc3ff87e102ea14e4115448b8eb618fc31e848b0e9e032c16c448b85a22ea4297440190021fb41f7875b079e306c3d9836b0c7e18f43fd848b08020b52245c51d0eb610ec1d983af08c21ffc3f084250bb60a943524401857e1d3c062891a879f1d54400436b90021fb43ad83cf08ce119420c8421085e1fd43f486b3079a1f5c3f6836b0b422d943fd43cf8fda0f8c1fc87e90fae0f241b585e709150dae3ad85950b520f3c231842f086e1fd4476840105c60b94193836b0fc10f3e21183cf05ca1f82245c48b0ff51d6e40081910eab0a1c3e247518a3a0a942c144e189c22f022edc4850bb51d3e15f82bd0149064e0c982d68e5f0fe43c3470f886e118a359c7e907d21fb2329c70f04a1161632989870d66269a05cc0b900fd078e0f185848e47022c04e83be8e43137c38785048e3f076c0fa471d86961b9434d471b898e17c2174c2e907b51c5e13d86f68dbb0194033829c8bbf12dc4004359898e1b7213ac39f04ea0d6428485de8dc301a43704711835e0d22372c0a30dc91c3e111822909591bd619489be8de3088c0f44449811a1122377c03f08e11bb604f8b888dcb024412646e3833207ba2a0c01f0a81172e46185cb11951b8616f80248dbf0be416f84768dbb003401183d28db7091c10746bb86fe2e721c7c2a1071d1ade11681f08d1b1a3437246998a26231a0f1c1e307ee1a62308c3df0c211ad64ba8acd06062b42359c3011321045e08b84108d370d8c1a546998f9a1f4c1f987d88b7b123c61444a18b7a1282346c74d03b61ea233ec4b109be07a20b7c16f021519a611981b285172b24575828b1489196e1cf844c8b0b16143f54335866a07540e981c712b1180e3158887091a223a0bbc43102ed17961d085e488970e7c22545e589722f922edc4b9117904562e881148bb30e945c1885a88970b941f88af8822b045422545d1850a1b6a15bc2b70c05173e2e783f507d221b22e7c8a907de21922e6ca2712520c2451242dd85ba0bda2e5c32b112916b613e86ec8b4f0f2c1e4883c8b23135423e4183830617d22bdc3cb079a22c229fc57b0a7d16262cf85e48b0f16b41ac447f88d213540d8847e8a170cac1ac447584f61faa224c0a1077d00465b18010882b0664132440d84fe1ba2201c39106950f56594871e8307169c201417785ca0e7c1f88b6111d9052e2dc85da82670b94414410f89d208a416940158b221742008c015170e043c08d8beb0e2a004454581330f021e2c3d186e50f521eac1d18519168a19a43b082a90a1504ce00a810f02362e1c5f5801115161c5420f8133168a1ad41f98bd1085e1aec28c81830eea0e8c206850b0892120c2e685b5079216541e883cf01ae0b8c38b814b006e11d2099c10f02362d1434d8011821e046c5a28515002a2e1c0878beb00222dd4595813302ee0f5420a8857105a210c28c83a307ca142a20acb87021e00545f5801116ea2cac099851502ee0f543c283a3082a146428583e517c1142e2c185b50236107c224842f082110560088ac687ab172c42c4133802204ca141c39106910046087811b083e2e1c00a8bbf140e1a641418011055a20da008c3f30e2a1454346878f074609e44e585190cfa05cc0a386e901ae00421adc65b169908ae1728b4c8307301c3af413983322f7a087cb87021e060c00a829b04aa04e43c087730f161e6c3d483cb045504e60878b87002a095414d835b02721ce413e85cf0ead04e60c183d502721cc413e85cf0e9d04e61e582e50272228c19585cf08290f5639985cf0f390d6e08780150b9e1ada12ac73b04fe1e8a087cb87002a0f541ad810f0a420ab412a87210e521c6438683cb065609d61f8813985ca0e7c09c4255855a1bc41f982ad0a421acc13c83cb0dd61bd4115c2e5073e0cac09cc3cf06b2161c2cc410f802a0f541ad85150a162dd460185f70b36043c43f889b05ca2d34461410f96ea14542fb85af002a04e407583cb11460b943ec888d0456043c5a28275104d04e61e58b750a2a22943f1825502722282285c51507e6142c37186dd0bce09e41f987d109161fca285c50b0e1e0f2c28d83f30a2a228c2fb827905ca16bc3eb822b021e2d1414187b68a171f6c387851b07e614542c182790bce1f2c24587de86b7176436f835b0e221b7c28543d5802a1bbc00a83d50b121fac13a883b0b9f0aec60f45898dc2173c2c485150b06179c13c87cd09161f9a387c2790de7) (ReplayFast.packedGroup 6 0x35c32786290c5e125c31e41198afa227422a83fb09160134024827f0232035c3178bf30b3617bc28b81d5038e258a44ec27f0c6515f65ae857c8fbf099c07f8c1a840b08145df8250830710c415281828f5f131425644d78f5e071426b4661809a01240e887de8ca30c0c53341fb80de07ea12ec29f04b9193e32783f507de1982327c65107d2193a313c627050e189c13d86428fbf07044b047af8092135c0de86b983822532137c26f04da2862325c89d1545189e325827f0c4d13b625984d509d919be08886b886e30dc44d0866f1615195e54881c512d90dc632b837113291e0e13f87ae805b2ff40164103899a0bac23840c18182040c01983dc86fb0b4c08a412b8fbe1e0c09a812b13710c061be838507022c520ecc30103b121ae02b886b05b1237657f8b1105fa2c6a467c05d16ed232611c823d0e55017e02f805b00c2276a463c42107b90e0e02e83828f7b1ef413d827f10851ef63f782870f7920c61e6883082470a9409142b59006216415a8820917322e434f827f0d7d22e613d82870d4d0de61bc837d06ee2c123e3c27f0f8d03be06780ee8fcb24543f2847691670fa42ed436986d22eba455c0a1068d22a615282a10d3918761dd8504837306e446e88cd07ca23020abc61d029e055c504461d8c3a28123cbc797126a0544490407784e201da44ec2711445226e0b6816105aa1bb244cc0cb078914ae02f805b13b1111e05780a713910c961f38b4d0a560c921eac49912390f2e088825c82470f2c088851d07aa2f2c223812290d703045bd479587ea1cc23c7c4b313851626010800f01d90f0e1e1828e8b072d2c3f2425d856a0a3a06ac5830b6a144c172839f07e20354226813504b915be46e89fd0dad098e2b7826287ef1cec1fb873087c30f3421885170b120f82064c0c910d50dc618383708423017c1084363897e0d8a268c4d116b50ce620c83388ef302c43ca4767814e1de236dc2470ecd184e25f86128997132c36d43b788460eda0afc41b081d04fe09f815e8eeb1304238461180b61dd21b3c0bf06cd09d6289827487070e0c308467d897e19f21e9c4c707a5138e20c84e28e4312fc390458181762eba186c78f0b020c3418282ff13091e3e3c7889906320c444c7489995de0c7c4c0478f8f1e2bc2118c231036d225e20f8be8912b133c5cd489185760624169482b897220aa43ac51317950f662ac83d88c0310943008bd4830704440c1479f884a1e7a278c52109e20b62437c187065d21ae1c682348e5f1084397486788a22efa432c48f03622ac23c7c78f160d213e052843f09ca103c29284aa906f0ac403788b903f511fe244847e906b095c150826285d303a4174402d805a0412354c4c108ed1a0e41b88348d031aa4341829f0d011aa615482a30d51035628980d4909b26141a98982908f0e1c1a3411386fe044a422c1db0b7d20f6265863e826f06a440b4123854a04da069c0d30245057e069815f024517662ec8b83113120de0e3866c906b19b40e281bd12a9045e21c81168c2f130c30b41ef804607a40f7822f00f50fce1f988bc90570e8c27648298172149a2fec4cb048e141a26fc4df0bf9209601d80310211119e2108466826712e4099416580d20e440b2478f8b020c544c8413d91c6239409e4587896a0cac2c3878e8b7f12cc2df4817899e11da3ffc33d16851fee0af826701a6267a1eac51b0a260f52250c4bb09aa11a42504235846a27a23fac3ed07e620ba3f9c3c10fe22cf23f3c2230fcd1fc61e0842307891e161c087848fdb055460245e38196178a3f4c4d3137d178e11485e28fcf07f4128463b82da03ca2c6c0490186029210ac153042a150a254c52d05a1102e11783930952245c1a4834b0046102c31d81ea8b0316044c3830915f1160617e830313390ea628c83a8822f107c08b43a98a36147440b433386a20ea424e858d0b020cca3f2c03d01d90ea61a883a88f0b086c6004673823a0a62336c66d14ee07544a5466d839a073c4b34649853a05a414b459182fe11821b8c30905fa262a0ecc313160d04ee0ec813b06e2125c3244371850e04ea0ecc1d918561b74002434d83220b42031c06500d210742098063069a13341b84563874611322a9c66d0f0904de2a98136894316440ed84a10ac50c3e241830f0ce51f7e4d789ea8f072714515813113e5193609889c68277193409d80950112019c032824d053a056a326c64d0dba1f7a30cc6190f051f7e04a809302b60b12326c64d00c6019c02c8005099e082a3eec0950126001416247db92ae12744b447cd80b21e823e5c4cd08e51f16266847086730ce421a840e841b083405e807c8f5309dc3f747a7972604123d0cc2b000913e614284f88f3f062c230436786ce2eba200c0b308011e765c9810c8f332db41324407880e149a38fc2bb05a51646151871e806b00d40414047890e1642021c0410086011c495479782ae053c4914795816602bc52f4211808202c410880868b6f10c42db40b988321094091402d805a02e23c8c03717c51e3e1e68c328f1b04d409589ba83e308bc0f8438987120bca3c3c78703a6073c0e38a6c8f0f1e1c0de81c915391e1e53d81c114ed117e22f80c908c1160e28985828f071e0c4d9477f8efe26c23c2c9b513e204b44fc478393ee04b44f7477f93da04b44fa477d89762f923bdc39107f9)) (q (ReplayFast.packedGroup 6 0x246c0b6810a8bc70a1c3e345e1832204322edc10d01a2042a0d3c1a701ca09a22ecc77f0f1a193451645cf8b9e1a1415286fa8b9f0ac415186ac8b6b2fbc133459b8b360a8c15086d88b371b9c156872c8b2302dc29a443988720aa414f86e688731eb415186e88303060421c437382220dca278c265176a0a5a202c25908091236246849709e1147e3eb84b70dd513c613f87d48417147c10440bb8176082a187c42f09e100b621480e3030a0534016814685730c3c31289810626263a05fc0bf066d0ade15b888b096e1c2a15bc4b309761c22131c2af04c506ae15c82b7031a06aa2bec2d305aa05f40c44555813e2f5a248c2850921153617387c483270f3c0c94491892e124229cc493091a214a292c4970c56123444344398872118a1f4c7f5107e0fa4419444988922d9a28fc3370415032629c85fd0192287a1dcc3b907620292284c6810a120a9415886f880ff002c03f4107820e042c0178b3288cf0fe40c884668a130aac34044f1864e057a21ac17101490f4625e8836867310d42078339136e0cfc1a1819484c70f2406e826307a11386143827f0f6d134e2648b5a868b0d1425544a58316186c269879e852709640ed8292827b01bc09e440583b61292149c32b079a0444149840489bf10f42c8407d80fa135e31b835106ae243a14cc7dd08b5088e21e84e90a5d04fe0658b7e800f1f7c15d805910720a641328bfd0e3e306c13381fd104a0664111817d031a037c09f802503d60d14003412f886e04ba040c0bd0101001e003884e8193001c06444d3800e18020b2c00702c9129e00384de8917001c5bc4485800e198a23dc0070bc508d60038234879f001c1e7445b800e1d3a22ac0070ec5113600384e08857001c37042b7800e0ada0d5c0070355058e0038162884f001c5c84423800e2ffa198c0070661107600386468483001c1204413800e15320c4c00703110e6600383988817001c59640a5800e0292012c00700490f1621b8bd286cb136c30b42d7886e15243098bf90ec90a565d0841284f314dc278414588d20512139c2a10d79081615285da83bf1264194414b800e1d6c0124131883212fc29341198232047608e87b704fe209a08ec27b050e1f6208cc1190a32146c08e8131086e10ec0a5887a8263046428d813110fe306c5a287d10ff609e43b44131823a046421f81310297001c15d80590e3e306c4f381e5107104c6098811d085e046428c8881111a210435d83c68263047408c82bb0a32052c098888c8297001c08e8441087e046415d8059112214640988885090a222a098c1190982149c2048298823b046415d8131029604bc08e414b8a32146c43d887f10f21524242887c8263046415d813100d6046415d829703362d145fe852f13ca146428d81df023a21dc43d8549094e208c2ec411d82320aec29789e5168a2ff414b819b03be04740af814b15f5077e07583fb11fe23e447788fb11d60f7c13987ce8297001c08c82bb0a5e01641024131800e046415d852f09a62d1402c8131029604740ef820589c2092c0c682d683bf2bec207815f083a03ac1fd83bd11f9052e28c851f0a3621dc43d886d10fe15241f6814a8263046415d852f09a6146428f851b026204bc43d887f0a92173c0a5c87d03be145a097c2bb0a5e0a5c5a2811f023a1064207812f105104c608c82bb0a5e0a5c5a285190a36108429384a710f6057c097cafb0992102a08cc51d0f06203a082c14b1055027620e8b948137133459f409989922cfa045c295024901f6426890a80ef0c0c554404788d2011a027c0770ede283a026c5090c71012e1e48874809306a42678472802713344574007809e013402481050cb2001c245801301160cd426b804b00fa0e7c32e84270139012e08280130c4e022c16c81730092001c245865900960e743918555084e19ac33283f1089a16d42ca8c3101ae0fec084408b8026001c04580990e4613fc1b287c48133041432c804f009a026c04c81cd038a075418a8309154a29c42368ab08133001c24581050cb2004c04d839f0cba109c33283f108561824292841d0c1a189c045824712020134024809912c624dc4848131025a246407f8940813304140258049037a046404c89248233004c08280070916196404d839f0cba109c027804902320fec2a84119800e041432c804f0092027623683fb0619026e04581050cb2013c0268049013625844c781c7134213d44d1847b0ce9026e027804d039a07140ea81188117001c24581050cb20274045804f009a0f1433d83a5092a026c0e681c5023329cc55b8aad060611b4554409b820a196433d800709160e94045809d078a01340258049125e258404cc2710c8501f6330804d00922a5c0e28974802701340248013066a178426b40138136022c02680490a4e187c1028682800f189c003801303220462009c1050cb2001c33d849508aa182404e80990116013c0248013083202e4210864108461fc433586650cba0c3428d851307420b9425c845b0cc22f94531812f147d001e08284550c121964313808b009e01240038bbf0832108432084230cd6199432e807d0afa183c5de845b08ba0c322bec2e50a26146c02482b1097a01bc14888a3063e242a22ac627084a062c5df81198c4e0b6404d808b17d20942082c27f0c6615f408c8627032209fc024804b020a) (q (ReplayFast.packedGroup 6 0x147c158813680ab00f41238b49000211b41218bb50bae2e0427f84f509f60b1c08583fb0132015406781c5178a11143088bad06ea02a40d88885101a1c1c361887110ba173c1498878819f11141638527089e10645d68375019e255c4b4821b0c51033e0ab86110052293c5168a0914aa29644e38a4b019e0f7c05380d880ab00f408583fb05aa13fc27a84fb0496091c293844f07360a62021c37100fa217a014c0af02f6156c29d876700aa00a44e74001807a091c06f8243176a13ec31d800100060b3c14b862080070b54085816907f5000601e84f509fe175c123846d008613ec170852716921e845c0836d04862ed427582c7000205f40c88189085a0e5420b400180be0db408583fb088a113c20c8001008a07143cb821900fa000c4838949128e0c040568534800708643cb804500be000c138892d125e24c41bf85908007017c05486a300060c041bd812d148d00061b68157000203bc1b88941121224dc03e86c681df0db43208181014e05ec2af857902e209fc09686d50d961b2436782e506562a9a054c0450f2e08640548289124624d44a380ad119d02a63cb8907120a240c48880b7119d000600089411212249c49b80a901dd00060ab864100020606526831514a50006053802702f6156c2af854f0af205c45b9812d1422285450d8001142505c651a8a3714662d02021c03d08da037c2eb8b8109fe13d427d830d07f62d6407c804302d305a441440438186111402182cf048e090c5da82c7169218443d0826d0f2e18cc10c866705120dd40c4817103020e0c5d68300851302a45b742198432087c4b7426d838a030a113c227038207144bb422792c6074454c41fb83f609c41368a2083f7285c550403d807a1964435803c818701dc323409b859e05b201ec03d018600f4274849904ce037c32781fb0aa20b7404d41fb8fae09fc446409b85ce16143e2848d114a22fc22588da807b09941f184e9033e026c171803d087206a40d282270d8a1954445887310d21c2415b84550aea08ec158854d0b32217c2b481fa844f026c0d4843907c613a41fd863500d60644113826704a2037c044808d0122032c17a86370e2a001c1b582a30752197430b88e10daa229440f88d50cae0e84144443988da026e1f184e9013610e424683fb0c6a01ac113826701ae06a412880910196138c439863d10d1138e17982b888730f8c27481a90daa232c45f8727079210e4133409b87c613a4241866107f62f24235863500d62e042fe822704a22d1c133809b011a037c38a852709c6106415183a911791986274888d09d206a447086d5117e0fec3948635170217f404d88a507420b9403789de8cbb175c5b682d28b0b2bfc4d38585062a2c6c1de854d165d187e435865889d313a432c886b09d3099432e848d09d2126430f819101d6269c33081d115b919862eb81c51575193e1de8c170c6d187e0d482d182da193c16844e983520fec31a806b044e0944048819104ce2d1c06f8089093218dc2eb84e9044e094406580910c3d18ee31d8c268cbb099424c80490cba18d4035886b044e099c5a3825101be022431b85d70c6a01ac1138251012213a406581910c3f0dac1a5861e8cbb21ac1fd84990cba198419a879905a519860c683fb0092067c11b82cf04a21f9c14b80a311320bcc2a8888f11121c34250880e8cbb19740b682d08cbb0124327413983fa04e232cc26b005e03f43b88b388c9f042c44d891a8bfb06a44e085fd0146004c44c461f8c9e187a242c1a50909187e30f81c706e1195e0ea81c515620c2455b464f83aa071432b8abf093a2ad2326c1d1039a0714536464792c2256c17e895c8707244c499893f1346265c4d580ad0705190e0e2807780ee0c541848aa480ef01dc556464193aa0c544e746339216244417e890c8c5324244b080ad124e24dc4ae838312c90dc63ed895e82f702bc0bd42b985720dc201fc315060628a201ec03d007e09aa30fc99b12da12744d645fd81962e7a061c6350bfa015c061826b01ca2ce20a2cbf30792144c12c81448873035c5ae88bf0872001c40f44398a3a0a9443a42e785ce21cc43483e511010b9e1738b8d07ce2312173c8ad116d09a65e48726834f0c0c52141878042048209bc3ed1179038613f875504fe061c0d380e103c2123409b41a7896e0a1c37441378f7a13841f78136830f2f242e840e18ba2069c0c3842501c1069e14382690ba22f2413f81a70a3212343e086e9096e0fca134c5d104fe2d7414387ba834f069c5e481e0834f18cc0d341e18c52187a0d3c011087104de28c88bc81b706a406d81a704d2037c09b82e7004a13440f0460f976e14ba107cb93174e083a2d3c6e516aa163448d429d8b4e183a0f0c1e1029b0a7432480d281c303840a68147828e2ff43d346378a9a102c3e5463381c22f6a317c3570a6911e624c84788c572db40cd829689db0e94276462985560aa433f462785e20f820c0c41903010a6615d829887c30fb41f04197832e0d622dbc3ed0b6d022e0b4808a81330ed404c46258a32270a199c3770665127e259849e84eb0b9413a4215816a0852151c62505620a8c35746258dfa0a94343461f8d3e0ac43744617891a22f2198c2c305820cc2307c831105d180613f86008c1b14640ba46098a3a14643d94601850a1d02129c20304a517f60c8806b02db) (ReplayFast.packedGroup 6 0x2dd428482930e2e11d4289826d054607ac15b84c70e3a06d20f5c2390bea14cc2b882e70912088a021c26700860b5c0d540438982099c07482ff05a2010c309822d056a0a742a4404384ce0bfc0cf80e903d6010c0abc7170e05010e45c8157055208e413d847500861f8a0f5c26705fe067c0f58287081907ae28888b90bc607ac143827f04760f443dc42ff81be03a407286a907aa1c4c21585a884bb08ec26a84ef0ba617542e285bb108a11fc3da42238a6e088c27781db09aa2072111c5690b8607dc2df822284b31bdc3f587e30472010a106c20d1042200c46082590a260972106c2ff0e062154404820d10ad0bfe11e827b0dee1ff43da84a1100109c645c824f04e21ef413d83e50fd50aa615486be85eb178c25d84b90b590b0e2898474811f136c3b689bf056a0d0c04783bf0e410ad62b0835903d10aa641d8703101220b442c8513047614741e842718e4a1fe446c8271113d0a8e13d8800836b06d44a182a2836b131c1ac86df036a0a8a136c1570d9e1b2435886d30d4e1b542bd832b04d90a8e38b823908ea0a8c13d87d90fc61fbc3fb880105ca0f9c1b942a3903a1ed440c8811103e06c4195806f152a02044e9429d966a1c820c1c157109620ec35f88431012214414e851303050a7e11d8271836201bc4e6426d88d21012111c06f1141027e04f80a1057e088a117c2710e3212e4395420d84761282082c1050ac5060626d81a50eda0604136820c8303060411786130e421582146c2c30ce50976410872b056a0a34470417182ae05c2091c123053e0974404412382ae17ec29181230bed097615486be8247165c2d7857705ea097417f812305460c0212ec6cb0d9a2fcc368412385fe0c04091811104ba1fe2180c8c317e6234217fc8b1116a1c3c45d42f5902620545f9881a859323e416488f6827b069c36b88a7027a1caa0d5c437083206ac20842e7903a1b4c46983cb0ff90b4625884ab09ce1582149c1a70e061afc3e4882d10862024425829310ad04f62b7813c856f23844538803119a1cac36b88d705262082155c51d0a32207a154c84b10760a8e0918850853f0aac14f86b084fb003c00684e709ca07a41a384b0845b2cec11682c5004622aa138c4bd0976229a136c341049713942554169868e1dec0b44249895a019c1a28024830312fc26d81810a0a1bc430942438586108a117c3b50762184c106c5611676027c22185488303211c0c041eb8a3614743d8827d100d06ae5f78ba50eee0daa0a5c437083206ac0a541a7834e083438140d3947607ac069420d834e0832113c62d062a19420f5c09f03d6192210cc88d10c20cac43f4117822e02920b7c16f123507be21286a4826f07bc09b420d85561a220ecc1d90616083457e830515e9076646e81d915f20c1c578420d86220bfc585403f807e030a104c20d041101562618b4300aa12aa063cb1d018d06ae20c8248834f0ac415486be830319f44df41718f1221d20b4c4e50a5d055e28d851d1031042e0b3810a826f0cec5a1412b87462f9208cc5f30aa103fe07f81cd038a29ca07fc951037a258207cc42d177d03d624a848f11bd033e051809104a102a6054860a807b033c01e8323062e0c744c240a781ea029c181831515cd03d6571897b06122b82077c60513fe0c0c50040d98bf2247a067c03d019e0c6418889a0819f262c18f8afc81930c540d34003800607244bb8ad906122b4a01ec03d01920c4c18a89a68193267418d8b1a818f223c43083a3110500065b18000815304ac0df85d8814f25f417e897e80032d74000402980522ef204cc251057a0b5201fc2710b9a00fc32f892a8077030c0e0864312e61ad417e8970800f1aa42158ba28003187c000803b123a001c01d826701be000425f80a7031a05f404c8c37094d029e003803b04ce037c00084bf05b20b5404c84dd014e2e8c2428774814f019c0d58978813312b403386370de901f64d481c5157900ee000800704ca12fc04c818d02fa099c01d807d05a630dc25384ad06c6108a03ec4bf09ea12b40338199084e01f422a4099897e099c16c82d5007613d42568067033225e422a81ab00fb0d044df4007800e0992021c51307a1001e00380428093262447a899280871264021800100920694260807d0eba1dd42608ba30a1a0ca203ec0c70ca5015611781e880870b6402a85db093200044bc8c37098218dc0214055893200041fd8bc30c6a25e4260804386522e8a01ecaff15f20c844c3400392a62a141848a7e8003187c1328267000200f406f800302fa06340c8802900860b4c12184f10b6a1f340c48055098e2efc2058637073210b419f841680ab00f43e682d3048613c42da848b08260ee458f84170859010e0008003059e2db419a402998560322001c03d177a0b4416a8529007a0b641fd80010006131c280400389fa19e2000c61f04ca000431a83fb01d60b4c5b682268003099c01e85d709f6091c24180df000200a4021800301f20b42021c0f5015100a601e8247005203e407a82d0805300f41238b49000211b41218bb50bae2e0427f84f509f6120c27582c70152042c02a83fb05c2111404c8527083200a40e2807d10be1c1440586c110b6076c08889388053055c021802914a2293452c89c714a6292c16d80a7066502a608c8191059e03fc07581fb0fb21bac35087d30f9e))))) (q (q (q (ReplayFast.packedGroup 6 0x20413f84cf091a149c20f805480f309fc00384cf00de009424686a900f217c417181e3050a133c2f887330e761d0403d8516810729bc50f86db06b20aec35b407980de009403c85d08103001c26785f100dd001e0378007010200b40704081891a0094040800700de004413f82850b361824379873b07e61cd2003c06f010600942e8806f098214c42938007183605045a2408389822e6a040c083091a0094037808101c209fc25283e303161c54046859b0c1a22f2046cc1b01c1020e0f7806e81031c6c037407989822e6c03c407b8bda14dc2f3857f011901e6354891d098214c426d8083095601e40d780f7000d01be012808104fe01bc142873480df01bc1ea827f004a1804069848d050a1e5414289c30d161ccc072807b054a1cb406d84f9183605cc08284d50e79036e0c88c1a80f7189445e406f81b6034c13f8025050a1ccc345806f0db2132c5de8581102d01be0128285138612d428c848d056201bc1f984f9004a0a140c884b518361cdc39681db00f6159c2cb822b0e6101ee03d81f881b702041ac827f01a6009448e86a901f20a1426387330d161cc436c82b1097a136c06d84ab09f20c9c13a40f9848e132c1b3812281b7131c26d861301b612ac12386f1035e04c407bc2bb02d1039625984b90fc1037e139874480ab1cec3a087330e7a270c02a87388103034c04084cf01be132c5de858108ed037e01280df0102133c1de847905da08240cd827f050a1d0439980e5041e03fa040c0df01f202044cc80250212123413f82850e661a2c36c806f056203dc45e88e7037a23a207cc0df004a03e4084c28504fe0fda07cc285004a03e413f86d881f3034c012848d01ee09fc34582b10e3e1cb428e88bc81ef12f4074c27f0e6503961d087010ed5037e21080d301be119c1fc8191020e2da407b83dc81bf1cbc1fc819102dd036e1b184c1186e136c091861d0106116c21b854881a700942e8409d82fe063c253404d821a04240b080f2800f1304354871316960134273827d03d2001a046c5c910560c9c3f4408389e62cc44df407b839207da026c76d137e07a405183fc809702340ce402580020092021c38d071614ba01ac1ff12ba06ec4b940258086009408d8025178e010c36e802504ca06b40d4807b1692047c20580e10c56020c5ba809d006a11ac263824f01a6099c19a80d701fa0404025813c806b027402186dd004a09940d4807b16922ff41468035177e18fc20483fb009a0a5c160852901b6169c28240db8892041a026cb470c1d00d604e807b01c209940d481ad0106010c36e80251692047c205862b049e034c0268181119203d401a40d388360ba204ec07b04ca06a402186dd004a2d2408f840b0c5610dc5e2841908d6131c207824f067e027414b833108be0cd40808266813b2d1c50e407b804a02740128265035a069426080d30dfe01ea069c04304ca06b40d280250dba052c260863f0352020c315819f051a093c069804d04ce156406f82490a520fec0fd88b90f920b2412c404d849e06e40c0804d04e1034e13281a9008606b40d280250dba052c260863f0c56093c07583fb0a4a126401a81c11575031e294876c80f7136c124404d91920132025c0eb018d00965b18024806b0fec24c8adc804b009402180db0086099c0a6803500861b7402580250992149c2ee854704ce053426d81e5137e01ec1af836107f614143548b5500ae176c205404b804a010c13386dd009500965e4815704ce03a407c8267008605340128035882a034a012c04304ce05340cd803501ca037c0ab86dd177e12fc26d81e703ca05c401284ab0dda1b9421382df166e15642c683bb034e22e40c18827030609ec3ec4183807e1f8c37b86430305069e14388b909c209fc32187b90dd2060e037863282e3136c25f85050c3a0ecc228876d048615220abc043049e099c0a680e9006a075c0cd8171030209940cf815683031afc416885510b21f2414f870282af069c464815704f61f8c3f586990fed05c607482870f7a178c13f87b90f7e07843e181710f7503d607a860282e3146c45940c7877a031c56c823d0099051627384e5014900de01b825280ab11a402a413784f61ff2021cb630085048e25f8c10811f06f451c405589aa0cac1d1849e809b08ec381404b81be126431b4043979200045ae81230a12010c13380d7009a015407082ab011e03ac09b87bd04f6012c3f5413784f6177c37b408f81c20aac42887c910aa210c404883b028a215a02ac365011d013606b804d026e0154393820d02e22154381885910ae122412e41718e4e09ec0e788030ffa1bdc12e880080ab133402a413781ae0134284822f02e221444218809026e20ea0b8c0d7009a08bc28487bd04f61fac3da87f9026f144c2ce8bf2809b0384260804d00ab0cf43ff805509320802026c50905ea0a1c1f48539117a1474026880482472d7409185090086099c06b813703020384075818302ae12dc0b8418381c2200413d88568303131c26d85a903021aa41ae83fb0e4214143768b55174e246a09bc04316ba03e4091cb5d0086099c06b80df030604dc0708269024504de61b8137081609920c1cb5d0086099c06b81ab045e048e09182c3030506ae5ae80e1098209940ef82d082e305c423a818280870004009826701d2010c0da8419177e06aa0dac0e10556) (ReplayFast.packedGroup 6 0x17c40b3405f888a05a42a380e5000e03dc2368011002e00ac27984ff00be250c0208aab149e2a4c559806102aa085c5d881ab0aae04a40bd80bf047202ac4e8405f80822bb45798acb14c22bdc05a8155042e2ec42ab82cd02f500ae00b801101ee151c003846d01ca05a426384eb088a01dc0158505034e017c56581c31549017e3bc83d700be029c0e18ad0814f100418a853c80bf2aac0b88aac8057005c00880f70a8e001c236800d088a13d409c85d7005619c45558aad02e22a92015c4eb02d203dc2a3800708da004400b84f5001a04e401b844700be1114072807702aa00aa03bcaf3160605c4584405f844e29945308a5b14d6036c533402b81ca005c07b84f5005605a40088547000e00dc223800d0272017c020846d09d611142a1858b00ee089c1d68a6680ef05a40088547000e00dc2238041002e003409c805f01ca03dc27a802b0a86155c222817b058e06ba015c37907ae2c2200bc011008203dc2a3800708da040401880e502d20034263844510921a6c17c834b08c60cbc09c80370bae008c010800f0146024405083750a5606e412680b90352162400b8619058a065c053822700ee08740a981aa802303dc2a3800708da00c40728169001a131c4a289931302055400888490d360be41a5898f09ea04e401b85d70046003c0518091132e25ac486895d0372093410d802b06ae01140f9856a802305a4018894501ca264c0aa80f70a8e001c2368981001a13ac222898d0022018408584ff09ea04e401b85d7131e265c4b5890d09ae2574056821b02c5042e07280310022263407b8547000e11b44c0899302d2251426384eb088a25cc05a810b131e14141a881a7075625742c5804504261fb2085c547000e00c44c68169128a02d403984c70cf101ce0b48031128a03944c980f708da26042a3846508c20eec2128337121a00ac039810b1275040607281690201043636a86cf06561b2207bc0f707f2151c263847308e20434177818702d200045de8b6a8347097c08a410d8dde11ca07bc4c70a8e03940b48461084200c42128471004a160c0864031898e03dc0188472820310841fc84608063131c07b803100ae141c1dd8b3881ef03dc02b8025034503de07b84f3030503de072816908ca040413580f7174e068e31a811481ef131c23b40e5887a03dc0dd84c70876009412088670a0a113429680e5022903de0c381bb0346131c0e480f705a507260d18169095106ee0328187168a1e820dcc0010a1d0536112814c835f003407041a3887610f40c4418f84ee20020b4c191030d058e022853480ff01fc23b400d8a8e0032091c2850d2d027625e85fa801b003404e8bbf08b2048a04ec00d06c630dc0b481a3013a063c22f8163046a1db20d1c45d08a6068a0c7c549013b05a40068c37098e115c04e850482d3061c00682d88023264c1bf898c801b16a40c38247037213d40b4876d001a1bc415d801082d316a40128247035e131c0b484f50eda063c5c541b98b52131c5f883288017002c010854107a501a625f80690ed906d6012874280df020c037402d912a00b20c0c48d0b6e06041ce8327169d06b6262824a8133026416c417f82fe1e8a0b8c4010b1e05c2039c12d00e504de0d6813710a906b600087a504ee1ff20d5c0af02f1046608c803c834700940d141a7846630220d2c6a701ba1faa0d1c465032204520cfc2850e6d044e13b827f0f2501ce16d8355022614fc039419d871610d20ccc26f0c95047e08f86770d39047608e8001032f064c0cac2850315064e3b9827f0e61063e27a81fd0ed9062e3ec82770ee505ae3c082770fc5052e0d4811480d325e428140118296184c03485490022046e012837c802300940fe89790a8200440b58b45022901a60a584db030600943098549072201a4263847707fa110408d81890229046e0cd811a8307131c0c1847716d22e9c282418396fa015c282414b898e052c16f8183080e100a0c3c0250229060e263847708e200940c181a30a5e005c1c981f109ea0d2c44b84c7022a02ec5dd414b82960d220c1cb6b0e22052e14187528023066438d8011097e17fc0a58b3b177e009426d82bb0956107c5b58847068e1b94091414b8e36004426d8beb0bfe1c6c00889bf004a052c297401180221b8a0c0c3ed0e7d04ce1e483e7026504f625c813c82ff09dc3fc417186ee0d441d3416997e20f4a064c0c912790126024886282c30b3c05d404980920c2418a8af282af133c0d18476817702ec105414d832e06ca0a5c1af0ebd05265fd82e1081d05060b9865a81ab12f406a4015890e005209ec5eb061e096a098c2dd08e1049e0e08ade823f19dc5a9411b8236193435c894a823707240de81cd12b103be088879a81b303bc06c40fd8d5603f208bc8a90e9a0abc358401589da005402340a5819602941d98250820b038c3ce807a80f30e541cb852e80df01bc03c812681ff0d8c22d40f983221cbc07c846681fb1a4c152874881d30a1407440f987f20dbc5b4816e81ef187428283b3053101b625c806c81cb02240c940db85b60cca060c0fd0181034e0c38194811b1a443a887468107186c2128339022d02061fa835a806b07fc01a894e80ff0b745ab839a80f710a4518407980fe0522037c18b084a0cb202acbbf0931001e0378007112a00942e88285004a01bc00380790106)) (q (ReplayFast.packedGroup 6 0x240c6801b002205fc0b281ad002b003400a811c800b008c00d8025022a001416a82d3031a05f40678251045230e2011c02500d6045200fc025022a01ac01284f90036180408a800504fe0a14249873905aa05cc00483ed08620f1a00dc025022a307c0028a1f001201ac00f84f907da006a00fc025022a00140358c1f02fe002450f8025003600761f5818a8037001c012801b09f209fc24882850e621cf431387388037001c0128137023e05fc0c5848f05e2005c1e6843100de2d9419385a10b4a16a42b285c1001a11a40118481093612740e081b1037a07d437b4017802e1fda00cc7b504ee1d32008c01f006d00260898048800b00f424c818700e605f4002818d089a14bc21f857c800b006400e8093012e03cc17d81870112002459c8095003606cc02c8097003a00640088073004a061400287cd01da1fcc08e806305de00fc06c86070c2a0374318403d8022003c012811507f603ac01e806500ce04ec02c828b01e100f6008800f004a04541fd807302fa046c01e804300f210fc297811d00aa046201ec2f30312171c08e803d00ab2e9c0ec401180e6009408a817d031a30b402a8011028a113408740558836009408a814900e601540be818d018230b4007852f087e15f42e3811d0572046c2938b8f08de1a0a02ac41b00a901ce012807280ef01640ad407385aa0452037c431164a0f3417883eb0b5501a6077874c80c31e3c01b403d8aa20b7401e405f87ce1d6202ec191164617845fe8b930aa5016e0b78b69118e039c59940538842137c1ec84670322041a024c19f0fdd0116156809c8077097c0ca403981a218ea01bc6010f5500d602d8288806301a448e402b88da0da42654023891e11f200fc2771005003e0128115032200ac0118437025e10641b58031006a104429782bf053204841db801f001e2fdc3b64035806a14a41a6403586d600ac61a84f7019611ec04f83c5078100c61b5843700622c9c29782290196020a018c36b0056008c09f82988057008c21b812f0832028c04880a103220dac1c383af00de0a52011c41917d1008641a87b4802310fc1c9815e801f034c5d04007898e2f14003400d831e270a003c00d001e0384003800d000200c44e14007804203dc012871b001e1444080848301ca151c0b4800d0a2e179c0118521000e1d4415780e10022151415d84f50a5d004629085950afe03f406f808d0e960b94008402381ee120c00780250a32151c45e84b501d1001e00780250e36048c07b800f0a8e001c012871b020211b4011802b001a03841a7894300621a54348868b06560b940d88aa680630a14007402b850a1a3a011c2850d25005e13b879a801f009409b800f002e0bc43c98137001e005c17887a8804303dc01880e502d20f8c23284f302da14ba00bc0250315004625a850b11da0e741f18464801f039407b8011002e13fc2a389e5001a131c17b82f30046003c051809100fe06e40a5824c802f279426383890a09004607b80e50a8e003400883750696017c2798b9d07ae0ddc584401181ee004408080310a8e003400b84f509e6008410c802b0076069c1ac8668805711b43898669006900860b4803101ee005c27a8547098e003434d80e5088a2b3c4c68a65160601dc02e4017820203dc072854702d2003426384eb088a005c2318505029a00ac01c80370042021403b8b0316122d5c0538af2806f2ab455580b3014e2d5c5524021806e00842368b57037e29f2010c4450042299c53080b3014d00de10f8671160a04e436f4021815e01042228045014e2c0436f82f9069604e401b80210142278c29580b902f204b45214045888a2bb436f82f9069604e401b80210142277429580b902f204b451e40398056151c08084c7002e14140a6803101ca05a400684eb088a25144c98997131a263c4ae80770dbe2d5c05b8045043e04e401b8981121a14ac317402b8a8e040426380170a0a05340b480e5065e00c4275844500c200ac4a28993132e263c4ae8077016e011410f853506a60d444868981017a2eba015c00d0a8e03dc00882190202131c00b8505029a00c4072802b00922abc23681bf150100ae0b480f7002e151c08084c70a0a053400680110432014c01c80e5065e00c422280770055014e1138a4f08da06fc524403995662c340df8315150611b457b402b8432014c08684c70a0a0534241802b043e088410d80c3153e2a342368b4b0072022c01287e5015100ae02085cb00c213ac3f6854b010e155c2c585b30b6205ec21982c707fe1e1426c832b11260eac192852f01922fe4562401781ee004408084830a8e00341ce884909fe005c0398acf043200ac0cd81c5152500ae56b8ac1093a00aa039c1d1002d017602e81c3155501760cd8ac3042215740bd81cb059629f45b68ae4802f05a401880f709fe005c0068849073a004408084830a8e131c4cb898d043200ac24e896b033600d433c80728057229445f82e5064a172a00bc0ab128a02d44b9401181ee03940b48011002e00ac27984ff00be0174055c0b1015e297202fc05f06fe0e14582405f96060e04589405d8a8e001c00b802b00ba03dc27f8011008203940b484450156017c5348aaf15aa2db45748153059608542ab817a81570714008405d80b6018402e89e1148202fc3c88143040d01de0b484c702aa05640ae8a2f1416) (ReplayFast.packedGroup 5 0x1a414740038012003400b801d000606442528007005a1a9c02e803308ca00e408340338006001c08e800d003a129400b802d0d4e017406b80530fd6017c2c9859f079a10bc5b28136805b12941e68285054e1854345805d01ae18e420e87348007005c02a8003050a064c24b83e10b6e00b417e80810e69000e00b800d00aa10c400e818b036a000c02580570066269202bc0c516722dec0178a8704c2280a025c43116320e7c3f18033134a2e4c218813705e201bc587832705ba0db2019c1d1038a2b6c4cc8ab880070034322818b00aa007400b85550096001422d819d072a0e440198551061a026c2368002806706d40c58b9300660db402c87e308961faa00ec057164200740bf4057832204741f783e70fd61cbc02d8466801b0f8c00b805704ee0a14006805500120fec02cc4310076145428d800505761ed41508059002201b406687e280b310c41e68a6f026e1a9c5b285a30e1d015e02b800d801a001c24c4057802e0034241819304aa00241fd802d019a06d400b8431079a0162016c5b7030200b2021c2ad002708ec3be400d802e146c0048013001a0a14398849700860fe40c880070e6a00dc040806305c61f14074404380120fec27c81030b6e00b61cf80e8801b004c021800907c6005c0c5800505761ed400687f907f6040c3f1802d073e19bc353400d831600241fc80070fd6015c006880280c708ac1d0813304f21662009c043002e00241e6801307f6040c02cc005002e09fc13b82b305761d34016869d007f045c03483c2802709dc13f87730012010c00b83f9000e1e2c01b8057001b00fc2278527002613040b5800d07420b942c34057846201aa021c043009308c400240438086012202ac4f90ff10126023873d050a04da023c27f026d010e00b800908620f8c021825507f20644003811d05e2011c43282f3026202442678098808f123c00b80090862095400380370e6a06d425180810bda0b8c2e08775008e05d2021c017086210bc1f18277050a047432287f9091e0fe40c880050fd6306c15f82bd0f6a095c02186a7024a0444047826280872fd45bf80a510dd00fe02181c7037a00fc5444043957a073c0ea81d314ea259402b8a9a802f012413f80170002010a024c7f700860a1400087388087010c3df8281004a1ce2021c27b04ee00943ab403f80fa2af402b81268063136c018403d85760012011c6b3071e04440eb801709a202ea00dc151029e28645fe8a38802b0afc1228c37028a1eba002c025022a006c00f8011004605fc16a818d02fa002403b8137000a14bc0a28014800b009408a800505aa05f4169802300ee0f3c00f8137047e))) (q (q (ReplayFast.packedGroup 4 0x12f426980e8802712540c38001000601541d28011036a1444084801f05761cb428e80170db2166c0094017803e0aec396851d09a2225c074873d040a1a2a008c285001b097c0d1801d04ee068c12f8003001a1fac0c580210dee14541f88137091e001415d82b30f6a0a8400882d9030a1a9c0d284cf178e008c3f1857305ca2f62008c017046e091c00885e5178e1f8a00ec01d02fd008612f80210012068a010c25f005a05fc0d182770042200c1568017001a1fac0c584c70a621a9c06a84d30fc500b600e81a28043097c0d1801d02fe005c01d8515092a0e94021401d84be09dc0078002801b09dc20d800d0d4e061403d80e3028d003607c8b5d02fe0abc0c58277002e145420d800d07b62f7417182eb07c61f8c1cf82910dee20f409e8010801b2d7400680178a3a00f400c400d88362fa413b86f70342001406b8515002e1f8c0068044802f106c5cb400d8ada0aec0104009802e000c13b8009079a00b4019800d0012000c13b819304fe00e43c583e7002e00b434e805d01ae00746184039801a014c00b800304ee00b400483cd00670954218801704fe09dc34e800505760acc01f8018805b000c006827f04ee0614252802d020a1e2a016c1930012005c0168b870f0100b60bb8254803b164c2b88129000a0aec1598019022e) (ReplayFast.packedGroup 3 0x9fc13d8011000e00943b040078006003413f80110002188c2638009000a002c31f800680170aec2638531177a091c2688be9031a058401580ff02ae1ada003c0050462000c13f81370362131c00080090a62001c00784db09a6002c3f2818307f60132007c0010022000c13f829b000a0aec34681ed07f62a3a006c0290002000c13f80110316001415e82bb036e00c409b868d03da16f2001c025000600443984003804a004c007800d00061742006c00d0e85004e0c38011036a125c28880130002000c02a86010212131c00f82bb0a62145c396868b0bde17a428e82a50b7217ec00b84d1177a050407440178db2)) (q (ReplayFast.packedGroup 2 0x295c05788f111e601040f98203079e00544eb83751386018401381dd001d00060c38001001a259c004818d0ee1002600689671726275c0018011001209fc5bd8b39001600bc52b84af13f604d434e400f80e201d401a82a502550036003800304fe03d2005c6830f0e000c16780fb0332073c02740078006) (q (ReplayFast.packedGroup 1 0x40ea8051066a061c1678a570cda0744003800304fe09ec00880250576006c311801912f22a4400480c70d19002615d89791522009401b82bf059e) (ReplayFast.packedGroup 0 0x248001000e1262000c003000206c40234001800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16495 : (runProg 6 (evenMask 217) (s16495,get4 s16495 0) p16495).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h46 h64 h76 h84 h94 h100 h114 h123 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u127 (R u123 (R u121 Z3045 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3055 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3056 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3057 121) 123) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s16495 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5504 u91 91) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1108,Z7153,Z1108,Z1108⟩,(R Z2316 u46 46),Z3879⟩,⟨⟨Z297,(R Z5689 u100 100),Z297,Z297⟩,⟨(R u28 (R u20 Z1405 20) 28),Z7549,(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,(R Z2637 u59 59),Z4923⟩,⟨⟨(R u76 Z587 76),Z6713,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1821,Z7818,Z1821,Z1821⟩,(R Z2925 u128 128),Z5240⟩,⟨⟨Z794,Z6856,Z794,Z794⟩,(R u7 Z1993 7),Z3663,(R Z5371 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5584 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1149 7),Z7261,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u126 Z2386 126),(R Z4306 u124 124)⟩,⟨⟨(R u71 Z331 71),(R (R Z5745 u115 115) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 Z1507 62),Z7601,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2741,(R (R Z4954 u91 91) u100 100)⟩,⟨⟨Z646,Z6748,Z646,Z646⟩,Z1837,(R u62 Z3192 62),(R Z5290 u124 124)⟩,⟨⟨(R u20 Z875 20),Z6876,(R u20 Z875 20),(R u20 Z875 20)⟩,Z2042,Z3718,Z5400⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5622 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1212,Z7377,Z1212,Z1212⟩,(R u127 Z2443 127),(R Z4360 u91 91)⟩,⟨⟨(R u71 Z365 71),(R Z5786 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u127 Z1594 127),Z7636,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u126 (R u114 Z2803 114) 126),(R Z4991 u100 100)⟩,⟨⟨Z682,Z6780,Z682,Z682⟩,Z1909,Z3373,(R Z5324 u91 91)⟩,⟨⟨(R u28 (R u20 Z975 20) 28),Z6927,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,(R Z2079 u100 100),Z3789,(R Z5436 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5661 u100 100) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z1302 28),Z7461,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R Z2503 u128 128),(R Z4554 u107 107)⟩,⟨⟨(R u76 Z478 76),(R Z5869 u124 124),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u65 Z1698 65),Z7769,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u127 Z2859 127),Z5204⟩,⟨⟨(R u71 Z736 71),Z6813,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1955,Z3517,(R Z5350 u124 124)⟩,⟨⟨Z1054,Z7016,Z1054,Z1054⟩,(R Z2210 u59 59),Z3840,(R Z5460 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5519 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1124 u94 94),Z7189,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2325,(R Z4114 u124 124)⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5700 u100 100) u115 115) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1447,Z7564,Z1447,Z1447⟩,(R u20 Z2673 20),(R Z4935 u124 124)⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z6718,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1825,Z7824,Z1825,Z1825⟩,(R u57 Z2943 57),(R Z5254 u100 100)⟩,⟨⟨Z798,Z6860,Z798,Z798⟩,(R u71 Z2010 71),Z3677,Z5379⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5598,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1165 71),Z7273,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u126 Z2393 126),(R (R Z4322 u91 91) u100 100)⟩,⟨⟨(R u7 Z336 7),(R Z5753 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u62 Z1515 62),Z7607,(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2761,Z4966⟩,⟨⟨Z652,Z6756,Z652,Z652⟩,Z1876,(R u127 (R u123 Z3255 123) 127),(R Z5308 u124 124)⟩,⟨⟨(R u114 Z908 114),Z6881,(R u114 Z908 114),(R u114 Z908 114)⟩,Z2053,Z3735,(R Z5413 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5629,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1224,Z7404,Z1224,Z1224⟩,(R (R Z2475 u46 46) u64 64),(R Z4424 u100 100)⟩,⟨⟨(R u71 Z369 71),(R (R Z5800 u107 107) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 Z1611 28),Z7683,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R u126 Z2812 126),(R Z5010 u124 124)⟩,⟨⟨(R Z702 u94 94),Z6792,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1920,Z3386,Z5330⟩,⟨⟨(R u28 (R u20 Z981 20) 28),Z6939,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,(R u57 Z2086 57),Z3806,(R (R Z5441 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5668 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),Z7471,(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z1339 u89 89) u94 94) u122 122)⟩,(R u57 Z2518 57),(R Z4594 u107 107)⟩,⟨⟨(R u76 Z482 76),Z6051,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u114 Z1746 114),Z7779,(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R Z2874 u115 115),(R Z5209 u91 91)⟩,⟨⟨(R u71 Z745 71),Z6817,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1968,Z3531,(R Z5355 u100 100)⟩,⟨⟨Z1070,Z7030,Z1070,Z1070⟩,Z2245,Z3860,(R Z5469 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5540 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1132 7),Z7215,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2344 u105 105) u125 125),(R Z4248 u124 124)⟩,⟨⟨(R u71 Z322 71),Z5713,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1471,Z7576,Z1471,Z1471⟩,Z2683,Z4941⟩,⟨⟨Z609,Z6726,Z609,Z609⟩,⟨Z1829,Z7828,Z1829,Z1829⟩,(R u62 (R u57 Z2966 57) 62),Z5260⟩,⟨⟨(R u76 Z803 76),Z6865,(R u76 Z803 76),(R u76 Z803 76)⟩,(R u71 Z2018 71),Z3696,(R Z5387 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5609,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1172 71),Z7303,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2402,(R Z4332 u91 91)⟩,⟨⟨(R u7 Z340 7),(R (R Z5759 u107 107) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u62 Z1520 62),Z7616,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R (R Z2770 u113 113) u125 125),(R Z4977 u124 124)⟩,⟨⟨Z657,Z6761,Z657,Z657⟩,Z1893,Z3319,(R (R Z5315 u91 91) u100 100)⟩,⟨⟨(R u20 Z926 20),Z6888,(R u20 Z926 20),(R u20 Z926 20)⟩,Z2059,Z3754,(R Z5423 u91 91)⟩⟩,⟨⟨⟨Z141,(R Z5636 u124 124),Z141,Z141⟩,⟨(R Z1231 u84 84),Z7417,(R Z1231 u84 84),(R Z1231 u84 84)⟩,Z2482,(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R u65 Z415 65),(R Z5821 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1653 u92 92) u94 94),Z7713,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,(R u126 Z2818 126),(R Z5040 u124 124)⟩,⟨⟨(R u7 Z710 7),Z6801,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1925,Z3427,Z5341⟩,⟨⟨(R u28 (R u20 Z987 20) 28),Z6964,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,(R Z2159 u46 46),Z3826,(R (R Z5446 u91 91) u100 100)⟩⟩,⟨⟨⟨Z268,(R (R (R Z5675 u100 100) u107 107) u115 115),Z268,Z268⟩,⟨(R u28 Z1349 28),Z7494,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R (R u114 (R Z2607 u113 113) 114) u122 122),(R Z4668 u124 124)⟩,⟨⟨(R Z515 u12 12),Z6441,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1773,Z7799,Z1773,Z1773⟩,(R Z2904 u64 64),(R Z5214 u91 91)⟩,⟨⟨(R u71 Z751 71),Z6831,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1974,Z3589,(R Z5360 u100 100)⟩,⟨⟨Z1075,Z7064,Z1075,Z1075⟩,Z2253,Z3866,(R Z5481 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5564 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1141 7),Z7225,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 Z2377 126),Z4272⟩,⟨⟨(R u71 Z327 71),Z5729,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z7584,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,(R (R (R (R Z2717 u84 84) u100 100) u115 115) u124 124),Z4948⟩,⟨⟨Z631,Z6735,Z631,Z631⟩,⟨Z1833,Z7843,Z1833,Z1833⟩,(R u62 (R u57 Z3129 57) 62),(R Z5266 u124 124)⟩,⟨⟨(R u65 Z843 65),Z6869,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2023 71),Z3712,Z5394⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5614,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1193 20),Z7330,(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2431,(R Z4342 u91 91)⟩,⟨⟨(R u71 Z361 71),Z5771,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1582,Z7627,Z1582,Z1582⟩,(R u62 Z2786 62),Z4984⟩,⟨⟨(R Z676 u46 46),Z6767,(R Z676 u46 46),(R Z676 u46 46)⟩,Z1899,Z3337,(R Z5319 u91 91)⟩,⟨⟨(R (R Z969 u91 91) u115 115),Z6918,(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,Z2072,Z3762,(R Z5432 u91 91)⟩⟩,⟨⟨⟨Z194,(R Z5650 u124 124),Z194,Z194⟩,⟨(R u57 Z1248 57),Z7422,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2491,(R (R Z4506 u100 100) u124 124)⟩,⟨⟨Z447,(R (R Z5845 u115 115) u124 124),Z447,Z447⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z7723,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R Z2849 u63 63),(R Z5193 u91 91)⟩,⟨⟨(R u7 Z720 7),Z6807,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1945 u46 46),Z3470,Z5345⟩,⟨⟨Z1028,Z6975,Z1028,Z1028⟩,(R (R Z2185 u105 105) u122 122),Z3830,(R (R (R Z5452 u91 91) u100 100) u124 124)⟩⟩,⟨⟨⟨Z289,(R (R Z5682 u100 100) u115 115),Z289,Z289⟩,⟨(R u28 Z1398 28),Z7515,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R (R u114 Z2612 114) u122 122),(R Z4716 u124 124)⟩,⟨⟨(R u76 Z576 76),Z6587,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),Z7808,(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,Z2916,Z5222⟩,⟨⟨(R Z780 u12 12),Z6837,(R Z780 u12 12),(R Z780 u12 12)⟩,(R u7 Z1984 7),Z3613,Z5365⟩,⟨⟨Z1101,Z7078,Z1101,Z1101⟩,(R u76 Z2281 76),Z3875,(R (R Z5492 u91 91) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5506 u91 91) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1114,Z7167,Z1114,Z1114⟩,(R Z2318 u46 46),Z3881⟩,⟨⟨Z298,(R (R Z5691 u100 100) u124 124),Z298,Z298⟩,⟨(R u28 Z1407 28),Z7551,(R u28 Z1407 28),(R u28 Z1407 28)⟩,Z2666,Z4924⟩,⟨⟨(R u76 Z590 76),Z6714,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1822,Z7820,Z1822,Z1822⟩,(R Z2926 u128 128),(R Z5245 u124 124)⟩,⟨⟨(R u76 Z795 76),Z6857,(R u76 Z795 76),(R u76 Z795 76)⟩,(R u7 Z1995 7),Z3672,Z5375⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5589 u100 100) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1158 71),Z7263,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u126 Z2388 126),(R Z4308 u124 124)⟩,⟨⟨(R u71 Z332 71),Z5747,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u62 Z1509 62),Z7603,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2743,(R Z4955 u91 91)⟩,⟨⟨Z647,Z6749,Z647,Z647⟩,Z1838,(R (R u62 (R Z3194 u46 46) 62) u64 64),Z5294⟩,⟨⟨(R u114 Z897 114),Z6877,(R u114 Z897 114),(R u114 Z897 114)⟩,Z2044,Z3719,(R Z5401 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5623 u107 107) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1217,Z7378,Z1217,Z1217⟩,(R Z2449 u107 107),(R (R Z4362 u91 91) u124 124)⟩,⟨⟨(R u71 Z366 71),(R (R Z5794 u107 107) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u127 Z1595 127),Z7667,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u126 Z2806 126),(R (R Z4997 u100 100) u115 115)⟩,⟨⟨Z687,Z6785,Z687,Z687⟩,Z1911,Z3382,(R (R Z5325 u91 91) u124 124)⟩,⟨⟨(R u20 Z976 20),Z6928,(R u20 Z976 20),(R u20 Z976 20)⟩,Z2080,Z3801,(R (R Z5438 u91 91) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5663 u100 100) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1313,Z7463,Z1313,Z1313⟩,(R Z2504 u128 128),Z4562⟩,⟨⟨(R u76 Z479 76),Z6041,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1712,Z7771,Z1712,Z1712⟩,(R u127 Z2860 127),Z5205⟩,⟨⟨(R u71 Z739 71),Z6814,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1959,Z3527,(R Z5352 u100 100)⟩,⟨⟨Z1060,Z7017,Z1060,Z1060⟩,Z2242,Z3854,(R (R Z5462 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5521 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1126 u94 94),Z7195,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2330,(R Z4116 u124 124)⟩,⟨⟨(R u71 Z319 71),(R Z5702 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1461,Z7567,Z1461,Z1461⟩,Z2674,(R Z4937 u91 91)⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z6723,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1826,Z7825,Z1826,Z1826⟩,(R u57 Z2945 57),(R Z5255 u100 100)⟩,⟨⟨Z800,Z6861,Z800,Z800⟩,(R u71 Z2012 71),Z3689,(R Z5380 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5601,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1167 71),Z7293,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u126 Z2394 126),(R (R Z4324 u91 91) u100 100)⟩,⟨⟨(R u7 Z337 7),(R Z5754 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u62 Z1516 62),Z7612,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R (R Z2766 u113 113) u125 125),Z4969⟩,⟨⟨Z653,Z6757,Z653,Z653⟩,Z1879,(R u127 (R u123 Z3256 123) 127),(R Z5310 u124 124)⟩,⟨⟨(R u114 Z909 114),Z6882,(R u114 Z909 114),(R u114 Z909 114)⟩,Z2054,Z3737,(R Z5415 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5630 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1228,Z7411,Z1228,Z1228⟩,(R (R Z2477 u46 46) u64 64),(R Z4462 u124 124)⟩,⟨⟨(R u71 Z370 71),(R (R Z5812 u107 107) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1614,Z7705,Z1614,Z1614⟩,(R u126 Z2813 126),(R Z5019 u124 124)⟩,⟨⟨(R Z703 u94 94),Z6793,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1921,Z3388,Z5332⟩,⟨⟨(R u20 Z982 20),Z6942,(R u20 Z982 20),(R u20 Z982 20)⟩,(R u57 Z2089 57),Z3808,(R (R Z5443 u91 91) u100 100)⟩⟩,⟨⟨⟨Z261,(R (R Z5670 u100 100) u124 124),Z261,Z261⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z7473,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R u114 Z2599 114),(R Z4642 u124 124)⟩,⟨⟨Z485,Z6219,Z485,Z485⟩,⟨(R u114 Z1755 114),Z7792,(R u114 Z1755 114),(R u114 Z1755 114)⟩,Z2878,(R (R Z5210 u91 91) u100 100)⟩,⟨⟨(R u71 Z746 71),Z6822,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1971,Z3534,(R Z5356 u100 100)⟩,⟨⟨Z1072,Z7054,Z1072,Z1072⟩,Z2247,Z3861,(R (R Z5471 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5549 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1135 7),Z7221,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2345 u125 125),(R Z4254 u91 91)⟩,⟨⟨(R u71 Z324 71),(R Z5715 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1472,Z7581,Z1472,Z1472⟩,(R u20 Z2684 20),Z4942⟩,⟨⟨Z615,Z6730,Z615,Z615⟩,⟨Z1830,Z7831,Z1830,Z1830⟩,(R u62 (R u57 Z2971 57) 62),Z5261⟩,⟨⟨Z804,Z6866,Z804,Z804⟩,(R u71 Z2019 71),Z3707,(R (R Z5388 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5610,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1174 71),Z7324,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2425 u63 63),(R (R Z4334 u91 91) u107 107)⟩,⟨⟨(R u7 Z341 7),Z5764,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1553,Z7617,Z1553,Z1553⟩,(R u62 Z2774 62),Z4981⟩,⟨⟨Z658,Z6763,Z658,Z658⟩,Z1894,Z3323,(R Z5316 u91 91)⟩,⟨⟨(R (R Z966 u84 84) u115 115),Z6894,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,Z2064,Z3756,(R Z5427 u91 91)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z5644 u115 115),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1234 u84 84),Z7418,(R Z1234 u84 84),(R Z1234 u84 84)⟩,Z2484,(R (R Z4496 u100 100) u115 115)⟩,⟨⟨(R u65 Z418 65),(R (R Z5830 u115 115) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z7714,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2825,(R (R Z5049 u115 115) u124 124)⟩,⟨⟨(R u7 Z713 7),Z6802,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1928,Z3456,Z5342⟩,⟨⟨(R u28 (R u20 Z988 20) 28),Z6965,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,(R Z2161 u46 46),Z3827,(R (R Z5447 u91 91) u100 100)⟩⟩,⟨⟨⟨Z269,(R (R Z5676 u100 100) u107 107),Z269,Z269⟩,⟨Z1358,Z7496,Z1358,Z1358⟩,(R (R u114 (R Z2608 u113 113) 114) u122 122),(R Z4700 u115 115)⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z6443,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R (R Z1813 u100 100) u107 107),Z7800,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z2910,(R Z5215 u91 91)⟩,⟨⟨Z758,Z6832,Z758,Z758⟩,Z1976,Z3593,(R (R Z5361 u100 100) u124 124)⟩,⟨⟨Z1076,Z7068,Z1076,Z1076⟩,Z2254,Z3868,(R (R Z5483 u91 91) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5570 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1145 7),Z7226,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u126 Z2380 126),Z4276⟩,⟨⟨(R u71 Z328 71),(R Z5730 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7585,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2722,Z4949⟩,⟨⟨Z635,Z6740,Z635,Z635⟩,⟨Z1834,Z7844,Z1834,Z1834⟩,(R u62 (R u57 Z3130 57) 62),Z5273⟩,⟨⟨(R u65 Z849 65),Z6872,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2024,Z3713,(R Z5395 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5615 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1195 20),Z7337,(R u20 Z1195 20),(R u20 Z1195 20)⟩,(R u127 Z2435 127),(R Z4344 u91 91)⟩,⟨⟨(R u71 Z362 71),(R Z5772 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u127 Z1583 127),Z7628,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u62 Z2787 62),(R Z4986 u115 115)⟩,⟨⟨(R Z677 u46 46),Z6772,(R Z677 u46 46),(R Z677 u46 46)⟩,Z1903,Z3353,(R Z5320 u91 91)⟩,⟨⟨(R u20 Z971 20),Z6919,(R u20 Z971 20),(R u20 Z971 20)⟩,Z2076,Z3763,(R Z5433 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5655 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1253 57),Z7427,(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2493,(R (R Z4508 u100 100) u124 124)⟩,⟨⟨Z458,(R Z5848 u124 124),Z458,Z458⟩,⟨(R u1 Z1666 1),Z7727,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u127 Z2853 127),Z5197⟩,⟨⟨(R u7 Z722 7),Z6810,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1950 u46 46),Z3471,(R Z5347 u115 115)⟩,⟨⟨Z1032,Z6976,Z1032,Z1032⟩,(R (R Z2187 u105 105) u122 122),Z3831,(R Z5456 u91 91)⟩⟩,⟨⟨⟨Z294,(R Z5683 u100 100),Z294,Z294⟩,⟨(R u28 (R u20 Z1399 20) 28),Z7520,(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,Z2632,(R Z4722 u124 124)⟩,⟨⟨(R u76 Z577 76),Z6639,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1817 u107 107) u115 115),Z7809,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,Z2917,(R Z5230 u115 115)⟩,⟨⟨(R Z783 u12 12),Z6848,(R Z783 u12 12),(R Z783 u12 12)⟩,(R u7 Z1986 7),Z3620,Z5366⟩,⟨⟨Z1102,Z7105,Z1102,Z1102⟩,(R (R (R Z2289 u100 100) u107 107) u124 124),Z3876,(R (R Z5499 u91 91) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5511,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1115,Z7175,Z1115,Z1115⟩,(R Z2320 u46 46),(R Z3914 u91 91)⟩,⟨⟨(R u7 Z304 7),(R (R Z5698 u100 100) u115 115),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 (R u20 Z1409 20) 28),Z7557,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,Z2671,(R Z4932 u115 115)⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z6715,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1823,Z7822,Z1823,Z1823⟩,(R Z2928 u128 128),(R Z5247 u100 100)⟩,⟨⟨(R u76 Z796 76),Z6858,(R u76 Z796 76),(R u76 Z796 76)⟩,(R u7 Z1997 7),Z3674,(R Z5377 u115 115)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5591 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1161 71),Z7265,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u126 Z2390 126),(R Z4316 u91 91)⟩,⟨⟨(R u71 Z333 71),(R Z5748 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u62 Z1510 62),Z7605,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2744,(R Z4962 u91 91)⟩,⟨⟨Z649,Z6750,Z649,Z649⟩,Z1839,(R u126 Z3207 126),(R Z5296 u124 124)⟩,⟨⟨(R u114 Z899 114),Z6878,(R u114 Z899 114),(R u114 Z899 114)⟩,Z2047,Z3721,(R (R Z5410 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5625,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1222,Z7393,Z1222,Z1222⟩,Z2454,(R (R Z4364 u91 91) u124 124)⟩,⟨⟨(R u71 Z367 71),(R Z5798 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1600 u91 91),Z7668,(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R u126 Z2807 126),(R Z4998 u100 100)⟩,⟨⟨(R Z699 u94 94),Z6786,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1914,Z3384,(R Z5328 u100 100)⟩,⟨⟨(R u28 (R u20 Z978 20) 28),Z6932,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,(R Z2081 u100 100),Z3803,(R Z5439 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5664 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z7468,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122)⟩,(R Z2505 u128 128),(R Z4582 u124 124)⟩,⟨⟨(R u76 Z480 76),Z6043,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1723,Z7776,Z1723,Z1723⟩,(R u127 Z2865 127),(R Z5206 u124 124)⟩,⟨⟨(R u71 Z740 71),Z6815,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1961,Z3528,(R Z5353 u100 100)⟩,⟨⟨Z1064,Z7022,Z1064,Z1064⟩,Z2243,Z3858,(R Z5466 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5527 u100 100) u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1127 u94 94),Z7202,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2336,(R Z4196 u91 91)⟩,⟨⟨(R u71 Z320 71),(R (R Z5703 u100 100) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1469,Z7571,Z1469,Z1469⟩,(R u20 Z2675 20),Z4939⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z6724,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1827,Z7826,Z1827,Z1827⟩,(R u57 Z2946 57),(R (R Z5256 u100 100) u124 124)⟩,⟨⟨(R u76 Z801 76),Z6863,(R u76 Z801 76),(R u76 Z801 76)⟩,(R u71 Z2013 71),Z3690,(R Z5383 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5606 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1169 71),Z7294,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2396,(R Z4328 u91 91)⟩,⟨⟨(R u7 Z338 7),(R Z5757 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u62 Z1518 62),Z7613,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R (R Z2767 u113 113) u125 125),(R Z4974 u115 115)⟩,⟨⟨Z654,Z6758,Z654,Z654⟩,Z1885,(R u127 Z3257 127),(R Z5313 u91 91)⟩,⟨⟨(R u114 Z910 114),Z6883,(R u114 Z910 114),(R u114 Z910 114)⟩,Z2055,Z3738,(R Z5418 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5634,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1229 u84 84),Z7415,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R (R Z2480 u46 46) u64 64),(R Z4464 u124 124)⟩,⟨⟨(R u1 Z389 1),(R (R Z5814 u107 107) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1623 28),Z7707,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R u126 (R u114 Z2815 114) 126),(R (R Z5027 u107 107) u124 124)⟩,⟨⟨(R Z704 u94 94),Z6795,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1922,Z3390,(R Z5338 u124 124)⟩,⟨⟨(R u28 (R u20 Z984 20) 28),Z6960,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,(R u57 Z2095 57),Z3823,(R (R Z5444 u91 91) u100 100)⟩⟩,⟨⟨⟨Z264,(R (R Z5672 u100 100) u107 107),Z264,Z264⟩,⟨(R u28 Z1346 28),Z7490,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u114 Z2602 114),(R Z4644 u124 124)⟩,⟨⟨Z491,Z6245,Z491,Z491⟩,⟨(R u114 Z1758 114),Z7797,(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R Z2899 u64 64),(R Z5211 u91 91)⟩,⟨⟨(R u71 Z748 71),Z6827,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1972,Z3566,(R (R Z5358 u100 100) u115 115)⟩,⟨⟨Z1073,Z7055,Z1073,Z1073⟩,Z2248,Z3862,(R (R Z5477 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5557 u107 107) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1137 7),Z7222,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2346 u105 105) u125 125),(R Z4256 u91 91)⟩,⟨⟨(R u71 Z325 71),(R (R Z5723 u107 107) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1487,Z7582,Z1487,Z1487⟩,(R u20 Z2685 20),Z4944⟩,⟨⟨Z628,Z6732,Z628,Z628⟩,⟨Z1831,Z7834,Z1831,Z1831⟩,(R u62 (R u57 Z2972 57) 62),Z5264⟩,⟨⟨Z808,Z6867,Z808,Z808⟩,(R u71 Z2021 71),Z3708,Z5390⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5612 u115 115),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1175 71),Z7326,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2429,(R (R Z4336 u91 91) u107 107)⟩,⟨⟨(R u7 Z342 7),(R Z5766 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1554,Z7621,Z1554,Z1554⟩,(R u62 Z2780 62),(R Z4982 u107 107)⟩,⟨⟨Z663,Z6764,Z663,Z663⟩,Z1895,Z3328,(R Z5317 u91 91)⟩,⟨⟨(R (R (R Z967 u84 84) u91 91) u115 115),Z6897,(R (R (R Z967 u84 84) u91 91) u115 115),(R (R (R Z967 u84 84) u91 91) u115 115)⟩,Z2070,Z3759,(R (R Z5429 u91 91) u124 124)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5645 u115 115) u124 124),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u57 Z1239 57),Z7420,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2485,(R Z4500 u100 100)⟩,⟨⟨(R u65 Z424 65),(R Z5833 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z7715,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,Z2826,(R Z5052 u124 124)⟩,⟨⟨(R u7 Z714 7),Z6804,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1931,Z3458,(R Z5343 u107 107)⟩,⟨⟨(R u28 (R u20 Z990 20) 28),Z6966,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,(R Z2162 u46 46),Z3828,(R (R (R Z5449 u91 91) u100 100) u115 115)⟩⟩,⟨⟨⟨Z270,(R (R (R Z5678 u100 100) u107 107) u124 124),Z270,Z270⟩,⟨(R u28 Z1395 28),Z7498,(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R Z4702 u115 115) u124 124)⟩,⟨⟨(R u76 Z573 76),Z6469,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1814 u100 100) u115 115),Z7801,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,Z2911,(R Z5218 u91 91)⟩,⟨⟨Z774,Z6834,Z774,Z774⟩,Z1977,Z3595,Z5363⟩,⟨⟨Z1098,Z7069,Z1098,Z1098⟩,Z2256,Z3873,(R Z5484 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5579 u115 115) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1146 7),Z7232,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u126 Z2382 126),Z4284⟩,⟨⟨(R u71 Z329 71),Z5734,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z7586,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,Z2735,(R Z4950 u124 124)⟩,⟨⟨Z641,Z6741,Z641,Z641⟩,Z1835,(R u62 (R u57 Z3131 57) 62),(R Z5275 u124 124)⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z6874,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z2030,Z3715,(R Z5398 u115 115)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5617 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1200 20),Z7370,(R u20 Z1200 20),(R u20 Z1200 20)⟩,(R u127 Z2437 127),(R Z4354 u91 91)⟩,⟨⟨(R u71 Z363 71),(R (R Z5781 u115 115) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u127 Z1588 127),Z7630,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u62 Z2792 62),Z4988⟩,⟨⟨(R Z678 u46 46),Z6774,(R Z678 u46 46),(R Z678 u46 46)⟩,Z1905,Z3359,(R (R Z5322 u91 91) u115 115)⟩,⟨⟨(R u28 (R u20 Z972 20) 28),Z6920,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,(R Z2077 u100 100),Z3784,(R (R Z5434 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5658 u100 100) u115 115),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1254 57),Z7437,(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2495,(R Z4546 u124 124)⟩,⟨⟨Z459,(R Z5850 u124 124),Z459,Z459⟩,⟨(R u65 Z1689 65),Z7728,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2854,(R Z5199 u107 107)⟩,⟨⟨(R u7 Z723 7),Z6811,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1951,Z3472,Z5348⟩,⟨⟨Z1038,Z7009,Z1038,Z1038⟩,(R Z2188 u122 122),Z3833,(R Z5457 u91 91)⟩⟩,⟨⟨⟨Z295,(R Z5684 u100 100),Z295,Z295⟩,⟨(R u28 Z1401 28),Z7546,(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R Z2634 u59 59),(R Z4724 u124 124)⟩,⟨⟨(R u76 Z583 76),Z6675,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1819,Z7810,Z1819,Z1819⟩,Z2920,Z5231⟩,⟨⟨(R u76 Z790 76),Z6849,(R u76 Z790 76),(R u76 Z790 76)⟩,(R u7 Z1987 7),Z3653,Z5369⟩,⟨⟨Z1103,Z7145,Z1103,Z1103⟩,Z2295,Z3877,(R (R (R Z5501 u91 91) u115 115) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5513,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1121,Z7176,Z1121,Z1121⟩,Z2323,(R Z4064 u91 91)⟩,⟨⟨(R u7 Z317 7),(R (R Z5699 u100 100) u115 115),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 (R u20 Z1412 20) 28),Z7561,(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,Z2672,Z4933⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z6716,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1824,Z7823,Z1824,Z1824⟩,(R Z2930 u128 128),(R (R Z5253 u100 100) u115 115)⟩,⟨⟨(R u76 Z797 76),Z6859,(R u76 Z797 76),(R u76 Z797 76)⟩,(R u71 Z2007 71),Z3675,Z5378⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5596 u100 100) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1163 71),Z7267,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u126 Z2391 126),(R Z4318 u91 91)⟩,⟨⟨(R u7 Z335 7),(R Z5750 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u62 Z1513 62),Z7606,(R u62 Z1513 62),(R u62 Z1513 62)⟩,Z2749,(R (R Z4964 u91 91) u124 124)⟩,⟨⟨Z651,Z6751,Z651,Z651⟩,Z1871,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z5307⟩,⟨⟨Z907,Z6879,Z907,Z907⟩,Z2052,Z3733,Z5412⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5628,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1223,Z7396,Z1223,Z1223⟩,Z2461,(R Z4416 u124 124)⟩,⟨⟨(R u71 Z368 71),(R Z5799 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1606,Z7672,Z1606,Z1606⟩,(R u126 (R u114 Z2809 114) 126),Z5008⟩,⟨⟨(R Z701 u94 94),Z6788,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1919,Z3385,Z5329⟩,⟨⟨(R u28 (R u20 Z979 20) 28),Z6933,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,(R Z2082 u100 100),Z3805,(R Z5440 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5665 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z7469,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩,(R Z2506 u128 128),(R Z4584 u124 124)⟩,⟨⟨(R u76 Z481 76),Z6047,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u114 Z1744 114),Z7777,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u127 Z2866 127),(R Z5208 u91 91)⟩,⟨⟨(R u71 Z742 71),Z6816,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1963,Z3530,(R (R Z5354 u100 100) u107 107)⟩,⟨⟨Z1067,Z7026,Z1067,Z1067⟩,Z2244,Z3859,(R (R Z5468 u91 91) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5530 u100 100) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1128 u94 94),Z7206,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R (R Z2342 u105 105) u125 125),(R Z4246 u124 124)⟩,⟨⟨(R u71 Z321 71),(R (R Z5705 u100 100) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1470,Z7574,Z1470,Z1470⟩,(R u20 Z2676 20),(R Z4940 u100 100)⟩,⟨⟨Z599,Z6725,Z599,Z599⟩,⟨Z1828,Z7827,Z1828,Z1828⟩,(R (R u57 Z2948 57) u59 59),Z5258⟩,⟨⟨(R u76 Z802 76),Z6864,(R u76 Z802 76),(R u76 Z802 76)⟩,(R u71 Z2016 71),Z3691,(R Z5386 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5608 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1171 71),Z7300,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2401,(R Z4330 u91 91)⟩,⟨⟨(R u7 Z339 7),(R Z5758 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u62 Z1519 62),Z7615,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R Z2769 u125 125),Z4975⟩,⟨⟨Z655,Z6759,Z655,Z655⟩,Z1888,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z5314 u91 91)⟩,⟨⟨(R Z911 u84 84),Z6887,(R Z911 u84 84),(R Z911 u84 84)⟩,Z2058,Z3739,(R (R Z5419 u91 91) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5635,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1230 u84 84),Z7416,(R Z1230 u84 84),(R Z1230 u84 84)⟩,Z2481,(R Z4474 u100 100)⟩,⟨⟨(R u1 Z398 1),Z5819,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1640,Z7712,Z1640,Z1640⟩,(R u126 (R u114 Z2816 114) 126),(R Z5034 u124 124)⟩,⟨⟨(R u7 Z707 7),Z6799,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1923,Z3425,(R Z5340 u100 100)⟩,⟨⟨(R u28 (R u20 Z985 20) 28),Z6963,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,(R Z2157 u46 46),Z3824,(R (R (R Z5445 u91 91) u100 100) u107 107)⟩⟩,⟨⟨⟨Z267,(R (R Z5673 u100 100) u107 107),Z267,Z267⟩,⟨(R u28 Z1347 28),Z7492,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u114 Z2605 114),(R Z4666 u124 124)⟩,⟨⟨(R Z514 u12 12),Z6435,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1760 u100 100),Z7798,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R Z2900 u64 64),(R Z5212 u91 91)⟩,⟨⟨(R u71 Z749 71),Z6828,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1973,Z3570,(R Z5359 u100 100)⟩,⟨⟨Z1074,Z7061,Z1074,Z1074⟩,Z2250,Z3863,(R (R (R Z5479 u91 91) u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5562,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1139 7),Z7223,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2347 u105 105) u125 125),Z4260⟩,⟨⟨(R u71 Z326 71),Z5728,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z7583,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,(R u20 Z2686 20),(R Z4947 u115 115)⟩,⟨⟨Z629,Z6733,Z629,Z629⟩,⟨Z1832,Z7836,Z1832,Z1832⟩,(R (R Z3092 u59 59) u64 64),Z5265⟩,⟨⟨(R u65 Z840 65),Z6868,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2022 71),Z3710,Z5393⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5613,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1182,Z7327,Z1182,Z1182⟩,(R u127 Z2430 127),(R Z4340 u91 91)⟩,⟨⟨(R u7 Z343 7),Z5770,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1581,Z7625,Z1581,Z1581⟩,(R u62 Z2781 62),Z4983⟩,⟨⟨(R Z675 u46 46),Z6766,(R Z675 u46 46),(R Z675 u46 46)⟩,Z1898,Z3335,(R (R Z5318 u91 91) u107 107)⟩,⟨⟨(R (R (R Z968 u84 84) u91 91) u115 115),Z6901,(R (R (R Z968 u84 84) u91 91) u115 115),(R (R (R Z968 u84 84) u91 91) u115 115)⟩,Z2071,Z3760,(R (R Z5431 u91 91) u100 100)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5648 u124 124),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u57 Z1242 57),Z7421,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2489,(R Z4504 u100 100)⟩,⟨⟨Z440,(R Z5835 u124 124),Z440,Z440⟩,⟨(R (R Z1656 u94 94) u128 128),Z7717,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2829,(R Z5054 u124 124)⟩,⟨⟨(R u7 Z716 7),Z6806,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1937,Z3469,Z5344⟩,⟨⟨Z1023,Z6969,Z1023,Z1023⟩,(R (R Z2183 u105 105) u122 122),Z3829,(R (R Z5450 u91 91) u100 100)⟩⟩,⟨⟨⟨Z288,(R Z5680 u100 100),Z288,Z288⟩,⟨(R u28 (R u20 Z1396 20) 28),Z7499,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R Z4704 u115 115) u124 124)⟩,⟨⟨(R u76 Z574 76),Z6519,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),Z7802,(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,Z2914,(R (R Z5220 u91 91) u124 124)⟩,⟨⟨(R Z779 u12 12),Z6835,(R Z779 u12 12),(R Z779 u12 12)⟩,(R u7 Z1981 7),Z3596,(R Z5364 u107 107)⟩,⟨⟨Z1100,Z7075,Z1100,Z1100⟩,Z2259,Z3874,(R (R Z5486 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5582 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1148 7),Z7233,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u126 Z2384 126),Z4288⟩,⟨⟨(R u71 Z330 71),(R Z5736 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u62 Z1504 62),Z7598,(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2740,(R Z4953 u91 91)⟩,⟨⟨Z644,Z6743,Z644,Z644⟩,Z1836,(R u62 Z3181 62),Z5288⟩,⟨⟨Z864,Z6875,Z864,Z864⟩,Z2041,Z3716,Z5399⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5618 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1210,Z7372,Z1210,Z1210⟩,(R u127 Z2441 127),(R Z4356 u91 91)⟩,⟨⟨(R u71 Z364 71),(R Z5784 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u127 Z1589 127),Z7632,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u126 Z2800 126),(R Z4989 u124 124)⟩,⟨⟨Z679,Z6778,Z679,Z679⟩,Z1908,Z3372,(R Z5323 u91 91)⟩,⟨⟨(R u20 Z973 20),Z6925,(R u20 Z973 20),(R u20 Z973 20)⟩,(R Z2078 u100 100),Z3787,(R Z5435 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5659 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1288,Z7439,Z1288,Z1288⟩,(R Z2501 u128 128),(R Z4548 u124 124)⟩,⟨⟨(R u76 Z469 76),(R (R Z5866 u115 115) u124 124),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u65 Z1692 65),Z7730,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2855,Z5200⟩,⟨⟨(R u71 Z733 71),Z6812,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1952,Z3475,Z5349⟩,⟨⟨Z1049,Z7011,Z1049,Z1049⟩,Z2207,Z3837,(R (R Z5459 u91 91) u115 115)⟩⟩,⟨⟨⟨Z296,(R (R Z5685 u100 100) u124 124),Z296,Z296⟩,⟨(R u28 (R u20 Z1403 20) 28),Z7548,(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,(R Z2635 u59 59),(R Z4922 u91 91)⟩,⟨⟨(R u76 Z585 76),Z6691,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1820,Z7813,Z1820,Z1820⟩,Z2923,Z5236⟩,⟨⟨(R u76 Z791 76),Z6851,(R u76 Z791 76),(R u76 Z791 76)⟩,(R u7 Z1992 7),Z3661,Z5370⟩,⟨⟨Z1105,Z7147,Z1105,Z1105⟩,Z2310,Z3878,(R Z5503 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16495 ok16495)
