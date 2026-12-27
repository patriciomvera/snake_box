import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1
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
private def s34828 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162411) (lf 972891881070067792) (lf 90117)) (node (lf 88521223397517) (lf 8486529178191163850776) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819292335) (lf 9150666047623862812768) (lf 12819292335) (lf 12819292335)) (node (lf 123710025179345) (lf 8781587002582412951560) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1138699) (lf 3506539) (lf 1138699) (lf 1138699)) (node (lf 11476983971) (lf 9150638988642703196188) (lf 11476983971) (lf 11476983971)) (node (lf 58829979639883) (lf 134702523662358) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076801099) (lf 8191029990041315360788) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 10805715085) (lf 810742494416699403) (lf 10805715085) (lf 10805715085)) (node (lf 11745452195) (lf 981883680853590068) (lf 11745452195) (lf 11745452195)) (node (lf 16174948497) (lf 1103500669920936016) (lf 16174948497) (lf 16174948497)) (node (lf 132507191877809) (lf 7969759134248457289750) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10671562903) (lf 1035951068658057312) (lf 10671562903) (lf 10671562903)) (node (lf 12148170899) (lf 981901273039798336) (lf 12148170899) (lf 12148170899)) (node (lf 16711885013) (lf 7010483398720960593928) (lf 16711885013) (lf 16711885013)) (node (lf 140204310388927) (lf 7305766425083811184672) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1138823) (lf 3244351) (lf 8191291226307494019142) (lf 1138823)) (node (lf 6375612447) (lf 6715425576528734748700) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 9372026982006338224234) (lf 14161584323) (lf 14161584323)) (node (lf 15772459235) (lf 8191020978444014092300) (lf 15772459235) (lf 15772459235))) (node (node (lf 9731940485) (lf 3424633) (lf 9731940485) (lf 9731940485)) (node (lf 11611185285) (lf 7822239236948668891180) (lf 11611185285) (lf 11611185285)) (node (lf 15906463941) (lf 1103500666699710496) (lf 15906463941) (lf 15906463941)) (node (lf 16175177963) (lf 7674584206371291693076) (lf 16175177963) (lf 16175177963))) (node (node (lf 10134659219) (lf 1116987274916986924) (lf 10134659219) (lf 10134659219)) (node (lf 97318390243469) (lf 8265123228703135580212) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 7674476113383164837896) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007219) (lf 7674737329858134196246) (lf 2007219) (lf 2007219))) (node (node (lf 10330573015638421454856) (lf 6641530511643681980440) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1499191) (lf 1053965465221333056) (lf 1499191) (lf 1499191)) (node (lf 122610379350171) (lf 6494001586253917896712) (lf 122610379350171) (lf 122610379350171)) (node (lf 3350935) (lf 1071957877390688292) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3342667) (lf 1409392645) (lf 1409392645)) (node (lf 14966841503) (lf 1026906483658850332) (lf 14966841503) (lf 14966841503)) (node (lf 15369674949) (lf 1103492968507588616) (lf 15369674949) (lf 15369674949)) (node (lf 9003074083391570215076) (lf 7305604284502109274124) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 385031) (lf 702645114081869848) (lf 385031) (lf 385031)) (node (lf 12282290339) (lf 8412670155297269645356) (lf 12282290339) (lf 12282290339)) (node (lf 1062970472298741900) (lf 1103490771497566246) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 69826438324303) (lf 8191246162823429537812) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 83418980732527781374738436) (lf 1053941277911760948) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243495) (lf 9371972909123995729972) (lf 4228243495) (lf 4228243495)) (node (lf 14564352151) (lf 7969660047360073564168) (lf 14564352151) (lf 14564352151)) (node (lf 8523800679) (lf 7453232287984164061210) (lf 8523800679) (lf 8523800679))) (node (node (lf 119307280490633) (lf 6715425574329711493144) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361651925142) (lf 1117024657037197376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 7231916385199915925512) (lf 15101304989) (lf 15101304989)) (node (lf 3244303) (lf 972878685722574886) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1105927) (lf 3342687) (lf 1105927) (lf 1105927)) (node (lf 123705863938201) (lf 8855419025868775440412) (lf 123705863938201) (lf 123705863938201)) (node (lf 5436399625) (lf 1103503963892465676) (lf 5436399625) (lf 5436399625)) (node (lf 1108016365720846502) (lf 8781415867995595816972) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1433759) (lf 774704900767711243) (lf 1433759) (lf 1433759)) (node (lf 12416589961) (lf 8855473077860397006892) (lf 12416589961) (lf 12416589961)) (node (lf 13893198023) (lf 134703731900490) (lf 13893198023) (lf 13893198023)) (node (lf 131407411994831) (lf 7674566193072293806102) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 117110136348821) (lf 125353654517824) (lf 117110136348821) (lf 117110136348821)) (node (lf 11215908654132681342992) (lf 8412670160794827784246) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1108007568621060246) (lf 8781325793804024987656) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 136905708437720) (lf 8191291202118238208026) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10537361555) (lf 1080947480969347096) (lf 10537361555) (lf 10537361555)) (node (lf 12752142506) (lf 9150639019429028773972) (lf 12752142506) (lf 12752142506)) (node (lf 14967070879) (lf 7305793433487435923464) (lf 14967070879) (lf 14967070879)) (node (lf 3195163) (lf 1071957878195994672) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 155659) (lf 3309867) (lf 7969930293024530235454) (lf 155659)) (node (lf 88521223348365) (lf 8855473066865280729112) (lf 88521223348365) (lf 88521223348365)) (node (lf 17114325151) (lf 9371981942711529554020) (lf 17114325151) (lf 17114325151)) (node (lf 123709890896033) (lf 5903624713299868942348) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 614411) (lf 3285391) (lf 614411) (lf 614411)) (node (lf 15235113123) (lf 6715425585324827770924) (lf 15235113123) (lf 15235113123)) (node (lf 14698537163) (lf 1103500666028621846) (lf 14698537163) (lf 14698537163)) (node (lf 1630363545428901930) (lf 7305604288900155785236) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 11879456905) (lf 94567328645164) (lf 11879456905) (lf 11879456905)) (node (lf 1417261) (lf 1053941275965259828) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 5460866824533992112136) (lf 6107603027) (lf 6107603027)) (node (lf 1085498367919390896) (lf 7969786155846221561878) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 6715326495144419672198) (lf 1035953267949748324) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1466531) (lf 1053958868151468096) (lf 1466531) (lf 1466531)) (node (lf 16711884953) (lf 7674566185375712411656) (lf 16711884953) (lf 16711884953)) (node (lf 140204243271870) (lf 7674728328156437577760) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1204363) (lf 3408193) (lf 1204363) (lf 1204363)) (node (lf 4228112407) (lf 8264952078723155656732) (lf 4228112407) (lf 4228112407)) (node (lf 15235342531) (lf 1103463281693196296) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 6272568601973985820684) (lf 15504007363) (lf 15504007363))) (node (node (lf 95118293049477) (lf 3187075) (lf 95118293049477) (lf 95118293049477)) (node (lf 15369281669) (lf 9150404810258172526636) (lf 15369281669) (lf 15369281669)) (node (lf 14832771269) (lf 1103475378200330276) (lf 14832771269) (lf 14832771269)) (node (lf 16175177957) (lf 7674611227969055965204) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403111059) (lf 98960341893131) (lf 10403111059) (lf 10403111059)) (node (lf 1062946280693907620) (lf 8855419039062914973748) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1531272257522401300) (lf 5534689829625983565832) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1859795) (lf 7969903249436533407766) (lf 1859795) (lf 1859795))) (node (node (lf 101715094462613) (lf 8043483061248158040088) (lf 101715094462613) (lf 101715094462613)) (node (lf 11437512784544503578646) (lf 1035953265466703936) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 120410684874907) (lf 7453232278088559411208) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178761) (lf 7674737337554715590692) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 4630683653) (lf 4630683653)) (node (lf 18143888220177) (lf 1116978477548437532) (lf 18143888220177) (lf 18143888220177)) (node (lf 1026937276495052932) (lf 1103512759717183496) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449927719) (lf 8781343810401557757964) (lf 7449927719) (lf 7449927719))) (node (node (lf 81605370723245044590002182) (lf 83571943931928) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15503646887) (lf 8412697176895033917484) (lf 15503646887) (lf 15503646887)) (node (lf 6376005711) (lf 1103478677137915946) (lf 6376005711) (lf 6376005711)) (node (lf 110621361578709332299202606) (lf 7969930269934786052116) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 117108257235091) (lf 1116991672695062580) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702695) (lf 9371981916323250487348) (lf 11879702695) (lf 11879702695)) (node (lf 16577667271) (lf 5903633718300100444168) (lf 16577667271) (lf 16577667271)) (node (lf 16712130791) (lf 7674611231267590848538) (lf 16712130791) (lf 16712130791))) (node (node (lf 119309428072601) (lf 8264952076524132401176) (lf 119309428072601) (lf 119309428072601)) (node (lf 12416639157) (lf 8412724220483030745172) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 7969786148149640167432) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 7453367402570055188518) (lf 3178773) (lf 3178773)))) (node (node (node (lf 581639) (lf 3490145) (lf 581639) (lf 581639)) (node (lf 1008894837821505688) (lf 8634085118581622439964) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 5973352517) (lf 1103473178103300116) (lf 5973352517) (lf 5973352517)) (node (lf 7584145509) (lf 1071957875780075532) (lf 7584145509) (lf 7584145509))) (node (node (lf 1187857) (lf 85770967187484) (lf 1187857) (lf 1187857)) (node (lf 101166882275464) (lf 9372026947921477763116) (lf 101166882275464) (lf 101166882275464)) (node (lf 16040714439) (lf 134706147819630) (lf 16040714439) (lf 16040714439)) (node (lf 140203773452495) (lf 6493992586751244533782) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7822230220957885309074) (lf 128652189450304) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 132503030849709) (lf 9150593966940080570422) (lf 132503030849709) (lf 132503030849709)) (node (lf 1777753) (lf 6272586614173472079880) (lf 1777753) (lf 1777753)) (node (lf 136905573990584) (lf 7969732118148251156512) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 14698143899) (lf 8265096191712208519192) (lf 14698143899) (lf 14698143899)) (node (lf 104465551409306) (lf 9150612001129799385178) (lf 104465551409306) (lf 104465551409306)) (node (lf 1843297) (lf 8191237149027105013768) (lf 1843297) (lf 1843297)) (node (lf 3178785) (lf 7674755358550294872112) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548883) (lf 3309873) (lf 7969885260326791331908) (lf 548883)) (node (lf 990879889489084564) (lf 6715389547731715719196) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1441187619047604256) (lf 9372026978707803340900) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1013431976714698912) (lf 6493920523659648335884) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1663115) (lf 3359091) (lf 1663115) (lf 1663115)) (node (lf 10773132750418740527108) (lf 8264952087519248678956) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15772377291) (lf 134702523695130) (lf 15772377291) (lf 15772377291)) (node (lf 131407411962027) (lf 7231844334202947633172) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14027202705) (lf 1026915279751708683) (lf 14027202705) (lf 14027202705)) (node (lf 24741897609229) (lf 8043735278220454035508) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916691) (lf 6051162634893771505672) (lf 14295916691) (lf 14295916691)) (node (lf 974931) (lf 936849887629803542) (lf 974931) (lf 974931))) (node (node (lf 48929945346069) (lf 1053968765970890854) (lf 48929945346069) (lf 48929945346069)) (node (lf 1387137825643986964) (lf 1008926169741606976) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1794139) (lf 6493992579054663139336) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 8191246169420499304480) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (node (lf 10805829783) (lf 8855247889082935050268) (lf 10805829783) (lf 10805829783)) (node (lf 1613893) (lf 1103472077786349576) (lf 1613893) (lf 1613893)) (node (lf 8634112179769926238370) (lf 7453160222693544607756) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 6346382602072256233604) (lf 3383707) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8412526040113556504708) (lf 1008900880973955116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15906513037) (lf 1103490771363348516) (lf 15906513037) (lf 15906513037)) (node (lf 15906676909) (lf 7969786154746709934100) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161240211) (lf 981883680853491723) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 8634085131775761973300) (lf 1433647) (lf 1433647)) (node (lf 121510599237781) (lf 6272559592575707807752) (lf 121510599237781) (lf 121510599237781)) (node (lf 2040053) (lf 7231844337501482516506) (lf 2040053) (lf 2040053))) (node (node (lf 119307817394327) (lf 9150287705672744402968) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015777091735) (lf 1144039658134208576) (lf 105015777091735) (lf 105015777091735)) (node (lf 990912328639266970) (lf 8781397851398063046664) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293449) (lf 828759099599880230) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 11074084997) (lf 11074084997)) (node (lf 53330676293657) (lf 8412670146501176623132) (lf 53330676293657) (lf 53330676293657)) (node (lf 15503843527) (lf 1103472078054785036) (lf 15503843527) (lf 15503843527)) (node (lf 131407143526599) (lf 7969714092754625363980) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433745) (lf 981868290979348504) (lf 1433745) (lf 1433745)) (node (lf 12416508069) (lf 8412724198492798189612) (lf 12416508069) (lf 12416508069)) (node (lf 7449731147) (lf 1103489672657010736) (lf 7449731147) (lf 7449731147)) (node (lf 132507192090831) (lf 6493947550754970746902) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 86321931657349) (lf 1008906381149601846) (lf 86321931657349) (lf 86321931657349)) (node (lf 12819226795) (lf 9150666023434607001652) (lf 12819226795) (lf 12819226795)) (node (lf 14967005335) (lf 6493929528659879837704) (lf 14967005335) (lf 14967005335)) (node (lf 2089207) (lf 7969786158045244817434) (lf 2089207) (lf 2089207))) (node (node (lf 7969822190145161576584) (lf 9150395792063801491480) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416622745) (lf 8486529211176512684116) (lf 12416622745) (lf 12416622745)) (node (lf 12913288357382577569822) (lf 909828288926007304) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211543) (lf 7969903258232626429990) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1630343) (lf 3424613) (lf 1630343) (lf 1630343)) (node (lf 1335331) (lf 8486529180390187106332) (lf 1335331) (lf 1335331)) (node (lf 5973254153) (lf 1103486372243030036) (lf 5973254153) (lf 5973254153)) (node (lf 925799) (lf 5682272796012252938260) (lf 925799) (lf 925799))) (node (node (lf 5435957261) (lf 981870486713761803) (lf 5435957261) (lf 5435957261)) (node (lf 10994466657705893576714) (lf 8043600170231632674868) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7583965263) (lf 1103496271069052996) (lf 7583965263) (lf 7583965263)) (node (lf 9372026984762365821102) (lf 6272640665065582018582) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1237015) (lf 1035944471588290644) (lf 1237015) (lf 1237015)) (node (lf 132503030833297) (lf 9150611981338590085174) (lf 132503030833297) (lf 132503030833297)) (node (lf 8120901717) (lf 7305604282303086018568) (lf 8120901717) (lf 8120901717)) (node (lf 16376496348) (lf 7305676353091263610912) (lf 16376496348) (lf 16376496348))) (node (node (lf 18143888236565) (lf 9150539907251877609496) (lf 18143888236565) (lf 18143888236565)) (node (lf 434221) (lf 9150666044325327929434) (lf 434221) (lf 434221)) (node (lf 53332287299617) (lf 7969885227341442498568) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195173) (lf 891820490707484740) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138821) (lf 3506485) (lf 8191291225207982391364) (lf 1138821)) (node (lf 1302559) (lf 8486276978811053899804) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 9150666050922397696102) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 7305577262904345001996) (lf 6913040483) (lf 6913040483))) (node (node (lf 9887652990688889487364) (lf 3539315) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12148056227) (lf 8855247897879028072492) (lf 12148056227) (lf 12148056227)) (node (lf 14832771275) (lf 134702523744288) (lf 14832771275) (lf 14832771275)) (node (lf 1071986469458690218) (lf 8191075026037589147668) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1812111379) (lf 1053936880133685292) (lf 1812111379) (lf 1812111379)) (node (lf 97318390292645) (lf 8634031088580233429044) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 828739306377019400) (lf 14698569923) (lf 14698569923)) (node (lf 1666396739890462770) (lf 7453367393773962166294) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 18143619751945) (lf 1117021359777448042) (lf 18143619751945) (lf 18143619751945)) (node (lf 1098979476296319140) (lf 1117012562409111616) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1558297154224209946) (lf 7969732104954111623176) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260675) (lf 7453250307880231714852) (lf 3260675) (lf 3260675)))) (node (node (node (lf 872488965) (lf 3408201) (lf 872488965) (lf 872488965)) (node (lf 12819095707) (lf 7822239228152575868956) (lf 12819095707) (lf 12819095707)) (node (lf 6778691653) (lf 134702523547656) (lf 6778691653) (lf 6778691653)) (node (lf 125909316706469) (lf 6125012663782550487052) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 647185) (lf 3506559) (lf 647185) (lf 647185)) (node (lf 10846928735012479320070) (lf 1080958476085624876) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 990906280788394124) (lf 1103512761596231716) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 69826572574827) (lf 7305793440084505690132) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 46731190542357) (lf 1026919680415924276) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449485359) (lf 8486529193584326639668) (lf 7449485359) (lf 7449485359)) (node (lf 9002984002601856041108) (lf 7231790284410349322248) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023543) (lf 7674584209669826576410) (lf 2023543) (lf 2023543))) (node (node (lf 88520954912905) (lf 7822194189957278826520) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015642742935) (lf 1144040757645852736) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810651) (lf 7305676339897124077576) (lf 1810651) (lf 1810651)) (node (lf 3260685) (lf 882806693175001126) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221601413) (lf 3490139) (lf 13221601413) (lf 13221601413)) (node (lf 88521357631641) (lf 9150539909450900865052) (lf 88521357631641) (lf 88521357631641)) (node (lf 581701) (lf 134702523580428) (lf 581701) (lf 581701)) (node (lf 135805726941351) (lf 7674593209172499939340) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695883) (lf 1035911486507892760) (lf 1695883) (lf 1695883)) (node (lf 12416508041) (lf 8634103141776224976940) (lf 12416508041) (lf 12416508041)) (node (lf 14027448523) (lf 1103503966308384816) (lf 14027448523) (lf 14027448523)) (node (lf 132507192058031) (lf 8781343815899115896854) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108257235077) (lf 116557292929088) (lf 117108257235077) (lf 117108257235077)) (node (lf 16040583343) (lf 1026920777310011446) (lf 16040583343) (lf 16040583343)) (node (lf 16577716375) (lf 7453160220494521352200) (lf 16577716375) (lf 16577716375)) (node (lf 2023607) (lf 7674728324857902694426) (lf 2023607) (lf 2023607))) (node (node (lf 85232590831888008332066826) (lf 954846689523925016) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1116994424628740248) (lf 8855473099850629562452) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 15101321375) (lf 1071957875511640072) (lf 15101321375) (lf 15101321375)) (node (lf 3326231) (lf 7969786166841337839658) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9731907717) (lf 3359083) (lf 9731907717) (lf 9731907717)) (node (lf 11208532131) (lf 9371972895929856196636) (lf 11208532131) (lf 11208532131)) (node (lf 663561) (lf 1103500665894404116) (lf 663561) (lf 663561)) (node (lf 991333) (lf 7231799298206673846292) (lf 991333) (lf 991333))) (node (node (lf 3288604689) (lf 1035913683047514123) (lf 3288604689) (lf 3288604689)) (node (lf 11745468587) (lf 8855256909476329340980) (lf 11745468587) (lf 11745468587)) (node (lf 15101206735) (lf 1103496271203270726) (lf 15101206735) (lf 15101206735)) (node (lf 7584211025) (lf 7969741119849947774998) (lf 7584211025) (lf 7584211025))) (node (node (lf 10256632915856673923078) (lf 1026940568519524363) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 3691421747) (lf 8855491097756464660534) (lf 3691421747) (lf 3691421747)) (node (lf 6510288921) (lf 6125039683181291503624) (lf 6510288921) (lf 6510288921)) (node (lf 1720444884563640382) (lf 891813892027105312) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1946378261) (lf 8486511163792654336024) (lf 1946378261) (lf 1946378261)) (node (lf 69823350956087) (lf 8855473106447699329120) (lf 69823350956087) (lf 69823350956087)) (node (lf 1585320401054597152) (lf 7969903241739952013320) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227943) (lf 936857586492899398) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 155653) (lf 3195179) (lf 999917876880851032) (lf 155653)) (node (lf 86322065875085) (lf 8855464059666025971736) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819292319) (lf 9372063005305799114848) (lf 12819292319) (lf 12819292319)) (node (lf 123710025179297) (lf 8191327221019652587528) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 106507) (lf 3162479) (lf 106507) (lf 106507)) (node (lf 12013854883) (lf 9150666010240467468316) (lf 12013854883) (lf 12013854883)) (node (lf 12175256455500754599946) (lf 1103489670912180246) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 61030076604459) (lf 8781325800401094754324) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879456909) (lf 810742500255236140) (lf 11879456909) (lf 11879456909)) (node (lf 15772016811) (lf 1008905279020466228) (lf 15772016811) (lf 15772016811)) (node (lf 132506252353681) (lf 1103512764549021776) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057660081) (lf 7305703369191469744150) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12282175639) (lf 1035951068926492768) (lf 12282175639) (lf 12282175639)) (node (lf 1499315) (lf 1008922871206674496) (lf 1499315) (lf 1499315)) (node (lf 14564368537) (lf 7231844327605877866504) (lf 14564368537) (lf 14564368537)) (node (lf 140204310257855) (lf 7674701306558673305632) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1204359) (lf 3277119) (lf 8191327255104513048646) (lf 1204359)) (node (lf 2080595991) (lf 810733699129049116) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 9372063010803357253738) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 8781316788803793485836) (lf 15369789635) (lf 15369789635))) (node (node (lf 95118293082253) (lf 3449251) (lf 95118293082253) (lf 95118293082253)) (node (lf 15369347237) (lf 8264961094718503436332) (lf 15369347237) (lf 15369347237)) (node (lf 13624713357) (lf 1103503965234642976) (lf 13624713357) (lf 13624713357)) (node (lf 15906726117) (lf 828753600833699860) (lf 15906726117) (lf 15906726117))) (node (node (lf 10403094675) (lf 1144008871808172043) (lf 10403094675) (lf 10403094675)) (node (lf 130304007577741) (lf 8412697181293080428596) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531272257522516036) (lf 7969624018563054534664) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023651) (lf 7969885235038023893014) (lf 2023651) (lf 2023651))) (node (node (lf 10330573015638421438472) (lf 6715317487938654404632) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 34638307581975) (lf 1080987063388209216) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510733373595) (lf 828753600028393480) (lf 121510733373595) (lf 121510733373595)) (node (lf 3514795) (lf 7674701308757696561188) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 3342673) (lf 2483134469) (lf 2483134469)) (node (lf 8191210140627843104918) (lf 1035913683047809052) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14295801989) (lf 1103496267042521096) (lf 14295801989) (lf 14295801989)) (node (lf 1099008066820014244) (lf 7453178237092054122508) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 385055) (lf 774702708119928856) (lf 385055) (lf 385055)) (node (lf 15503515811) (lf 8855392013067104190508) (lf 15503515811) (lf 15503515811)) (node (lf 1695823) (lf 1103496269055787046) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332567834670) (lf 7674755343157132083220) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 83418980840616371454885892) (lf 1053941278180196404) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449468967) (lf 8634112153373526245428) (lf 7449468967) (lf 7449468967)) (node (lf 14967054535) (lf 8191020976244990836744) (lf 14967054535) (lf 14967054535)) (node (lf 8523800631) (lf 7674593216869081333786) (lf 8523800631) (lf 8523800631))) (node (node (lf 119309428007061) (lf 810731500105793560) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076626847213796245654) (lf 1144046255204073536) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810645) (lf 7305703361494888349704) (lf 1810645) (lf 1810645)) (node (lf 3260687) (lf 999900283486847014) (lf 3260687) (lf 3260687)))) (node (node (node (lf 73735) (lf 3375457) (lf 73735) (lf 73735)) (node (lf 123705863938193) (lf 9150566931048665137180) (lf 123705863938193) (lf 123705863938193)) (node (lf 729159) (lf 1103464382010146836) (lf 729159) (lf 729159)) (node (lf 1071983720075411622) (lf 7674638245168773726220) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1695903) (lf 810733703893778460) (lf 1695903) (lf 1695903)) (node (lf 101166882275492) (lf 9150620983040286703660) (lf 101166882275492) (lf 101166882275492)) (node (lf 14966972619) (lf 134704134553680) (lf 14966972619) (lf 14966972619)) (node (lf 131407411994799) (lf 7969714098252183502870) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117110136283269) (lf 126452897726528) (lf 117110136283269) (lf 117110136283269)) (node (lf 11216124826914795126800) (lf 8486457137089800208438) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1108004269683425430) (lf 5903651732698609958920) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 136905708437688) (lf 8781587012478017601562) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 120407060603027) (lf 1116976278525181976) (lf 120407060603027) (lf 120407060603027)) (node (lf 12752142490) (lf 9150666041026793046100) (lf 12752142490) (lf 12752142490)) (node (lf 17114587343) (lf 7453367386077380771848) (lf 17114587343) (lf 17114587343)) (node (lf 3244315) (lf 7674728336952530599984) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 286731) (lf 3178801) (lf 8191291221909447508030) (lf 286731)) (node (lf 121506840682645) (lf 9150638986443679940632) (lf 121506840682645) (lf 121506840682645)) (node (lf 140200551833759) (lf 8855491123045232099428) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709622460577) (lf 6051198665889813790732) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1155211) (lf 3309935) (lf 1155211) (lf 1155211)) (node (lf 8338730055520019054755) (lf 810742495222071340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15772278987) (lf 1103503964563554326) (lf 15772278987) (lf 15772278987)) (node (lf 1630361895557480490) (lf 7674539170375017906196) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14026940553) (lf 954857684640038923) (lf 14026940553) (lf 14026940553)) (node (lf 26941055131685) (lf 1080962874132135988) (lf 26941055131685) (lf 26941055131685)) (node (lf 1745107) (lf 5534653800828964536328) (lf 1745107) (lf 1745107)) (node (lf 132507124760752) (lf 8781442895090918227990) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1253401) (lf 1080989264223535204) (lf 1253401) (lf 1253401)) (node (lf 1466515) (lf 1080980466318344256) (lf 1466515) (lf 1466515)) (node (lf 136904298930389) (lf 7969714090555602108424) (lf 136904298930389) (lf 136904298930389)) (node (lf 140204243140798) (lf 7969876233336327274528) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1335435) (lf 3506497) (lf 1335435) (lf 1335435)) (node (lf 6375596055) (lf 8412526031313100505116) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 1103464381204840456) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 6493929530858903093260) (lf 15504007331) (lf 15504007331))) (node (node (lf 10537246853) (lf 3219847) (lf 10537246853) (lf 10537246853)) (node (lf 99517413499013) (lf 9371765739143089799212) (lf 99517413499013) (lf 99517413499013)) (node (lf 15906513093) (lf 1103478676735262756) (lf 15906513093) (lf 15906513093)) (node (lf 1974509) (lf 8781415872393642328084) (lf 1974509) (lf 1974509))) (node (node (lf 12013723795) (lf 98965375156276) (lf 12013723795) (lf 12013723795)) (node (lf 1062946280693907596) (lf 9150566944242804670516) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307530389) (lf 5682263782215928414216) (lf 119311307530389) (lf 119311307530389)) (node (lf 1859763) (lf 8781559988681230073878) (lf 1859763) (lf 1859763))) (node (node (lf 119307280507029) (lf 8412417942723020161048) (lf 119307280507029) (lf 119307280507029)) (node (lf 11437512784544503480342) (lf 1053967664244621376) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 999920078253867210) (lf 7674593206973476683784) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211529) (lf 8191246171619522560036) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630814725) (lf 3473749) (lf 4630814725) (lf 4630814725)) (node (lf 35736342732825) (lf 1144000075715313692) (lf 35736342732825) (lf 35736342732825)) (node (lf 1630279) (lf 1103463281961631756) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 7231844329804901122060) (lf 6912794663) (lf 6912794663))) (node (node (lf 1187979) (lf 83572212367384) (lf 1187979) (lf 1187979)) (node (lf 127005875298467) (lf 8855419034664868462636) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449747535) (lf 134702523826218) (lf 7449747535) (lf 7449747535)) (node (lf 110621361574202983892762670) (lf 8191291198819703324692) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 99516339626131) (lf 1116991671687872523) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819243183) (lf 8855491096656953032756) (lf 12819243183) (lf 12819243183)) (node (lf 14564253847) (lf 6051207670890045292552) (lf 14564253847) (lf 14564253847)) (node (lf 2040055) (lf 7969759136447480545306) (lf 2040055) (lf 2040055))) (node (node (lf 119309428007049) (lf 8412526029114077249560) (lf 119309428007049) (lf 119309428007049)) (node (lf 12416639129) (lf 8634085149367948017748) (lf 12416639129) (lf 12416639129)) (node (lf 69825498701915) (lf 8781442887394336833544) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195157) (lf 7674737338654227218470) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1122439) (lf 3514795) (lf 1122439) (lf 1122439)) (node (lf 1008894837821505680) (lf 8855446047466539712540) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 663621) (lf 1103475377126588436) (lf 663621) (lf 663621)) (node (lf 8121016421) (lf 7305793435686459179020) (lf 8121016421) (lf 8121016421))) (node (node (lf 1140957193) (lf 85766202163211) (lf 1140957193) (lf 1140957193)) (node (lf 101166882259080) (lf 9372062976718496792620) (lf 101166882259080) (lf 101166882259080)) (node (lf 16040845519) (lf 1103489673596534846) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762366017742) (lf 7453223278585886048278) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7822230218758660702340) (lf 136347495432203) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16174686383) (lf 8486529194683838267446) (lf 16174686383) (lf 16174686383)) (node (lf 6510288981) (lf 6493947543058389352456) (lf 6510288981) (lf 6510288981)) (node (lf 2007277) (lf 828753601639006240) (lf 2007277) (lf 2007277))) (node (node (lf 14698111123) (lf 8412670144302153367576) (lf 14698111123) (lf 14698111123)) (node (lf 532533) (lf 8855473103149164445786) (lf 532533) (lf 532533)) (node (lf 53332690018385) (lf 8781532959386884407304) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211553) (lf 7969930285327948841008) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548899) (lf 3326257) (lf 8191246189211708604484) (lf 548899)) (node (lf 990879889489084556) (lf 774704902110019612) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1597507) (lf 9372063007504822370404) (lf 1597507) (lf 1597507)) (node (lf 1013431976446263456) (lf 828743704692031500) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1155085) (lf 3391859) (lf 1155085) (lf 1155085)) (node (lf 10773348923200854310916) (lf 8412526040109193527340) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129207314768067) (lf 1103490770692259866) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411765419) (lf 7305631310497920057364) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7674638256168252833928) (lf 1026915282369413164) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288703013) (lf 8265096207105371308084) (lf 3288703013) (lf 3288703013)) (node (lf 1794259) (lf 6124949611188743929864) (lf 1794259) (lf 1794259)) (node (lf 974899) (lf 972878684648833046) (lf 974899) (lf 974899))) (node (node (lf 18143619768329) (lf 1080990363735162982) (lf 18143619768329) (lf 18143619768329)) (node (lf 101716973740181) (lf 1026940568519524416) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232909840411) (lf 7231862342004387381256) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195139) (lf 8191291205416773091360) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597603) (lf 3260743) (lf 1597603) (lf 1597603)) (node (lf 12819112095) (lf 9150395794262824747036) (lf 12819112095) (lf 12819112095)) (node (lf 5704818755) (lf 1103473177297993736) (lf 5704818755) (lf 5704818755)) (node (lf 1876069) (lf 7674521151578461880332) (lf 1876069) (lf 1876069))) (node (node (lf 139275) (lf 3408255) (lf 139275) (lf 139275)) (node (lf 1368103) (lf 1026915279751872556) (lf 1368103) (lf 1368103)) (node (lf 14832672909) (lf 1103496268921569316) (lf 14832672909) (lf 14832672909)) (node (lf 1941677) (lf 891813891221798932) (lf 1941677) (lf 1941677))) (node (node (lf 7748434236364146507923) (lf 1008905281637974068) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719403) (lf 8855446060660679245876) (lf 3288719403) (lf 3288719403)) (node (lf 119311307415701) (lf 6493920521460625080328) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007269) (lf 7305631313796454940698) (lf 2007269) (lf 2007269))) (node (node (lf 101715094462601) (lf 9371648634557661675544) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107859607) (lf 1053968763756265536) (lf 101717107859607) (lf 101717107859607)) (node (lf 999919527894007962) (lf 6494019600652427411464) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178765) (lf 7674638259462424887334) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 13221568645) (lf 13221568645)) (node (lf 87045020344130017658339344) (lf 8486457122796149047324) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1035941177349128326) (lf 1103473177566429196) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143526567) (lf 7453223273088327909388) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695889) (lf 1008889888475185176) (lf 1695889) (lf 1695889)) (node (lf 11208532105) (lf 8855446056262632734764) (lf 11208532105) (lf 11208532105)) (node (lf 6375989319) (lf 1103490772168654896) (lf 6375989319) (lf 6375989319)) (node (lf 132507192090799) (lf 7453178242589612261398) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516339658901) (lf 1026920779927552054) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 9372026952319524274228) (lf 16040452267) (lf 16040452267)) (node (lf 14161600663) (lf 828744803935240200) (lf 14161600663) (lf 14161600663)) (node (lf 17114783927) (lf 891813891624452122) (lf 17114783927) (lf 17114783927))) (node (node (lf 7969822190145161560200) (lf 9371756720948718764056) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16711622837) (lf 8855464092651374805076) (lf 16711622837) (lf 16711622837)) (node (lf 15101321435) (lf 936849886690279432) (lf 15101321435) (lf 15101321435)) (node (lf 3227927) (lf 7969930279830390702118) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1122313) (lf 3506533) (lf 1122313) (lf 1122313)) (node (lf 2617548835) (lf 8634103132980131954716) (lf 2617548835) (lf 2617548835)) (node (lf 565257) (lf 1103489670777962516) (lf 565257) (lf 565257)) (node (lf 991335) (lf 6124994653782087483412) (lf 991335) (lf 991335))) (node (node (lf 2214731785) (lf 1008892087498440732) (lf 2214731785) (lf 2214731785)) (node (lf 90068884478223274941366282) (lf 8412535051706494795828) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7584096337) (lf 1103500669115629636) (lf 7584096337) (lf 7584096337)) (node (lf 9372026984762097385646) (lf 6494001593950499291158) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 30238650343447) (lf 1117009264881107028) (lf 30238650343447) (lf 30238650343447)) (node (lf 16174686353) (lf 9371972910223507357750) (lf 16174686353) (lf 16174686353)) (node (lf 5973385241) (lf 7453178234893030866952) (lf 5973385241) (lf 5973385241)) (node (lf 2089087) (lf 7305703374689027883040) (lf 2089087) (lf 2089087))) (node (node (lf 18143888236557) (lf 9371900836136794882072) (lf 18143888236557) (lf 18143888236557)) (node (lf 434205) (lf 9372063002007264231514) (lf 434205) (lf 434205)) (node (lf 1585320401457315920) (lf 8191246156226359771144) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227941) (lf 936856486981271620) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 8191327254005001420868) (lf 1204357)) (node (lf 2214846491) (lf 8855211860285916020764) (lf 2214846491) (lf 2214846491)) (node (lf 5570650179) (lf 9372026979807314968678) (lf 5570650179) (lf 5570650179)) (node (lf 7181475939) (lf 7453151215494289850380) (lf 7181475939) (lf 7181475939))) (node (node (lf 9887652997286160605194) (lf 3252619) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 15369281699) (lf 9150395803058917769260) (lf 15369281699) (lf 15369281699)) (node (lf 15906513099) (lf 1103489671583268896) (lf 15906513099) (lf 15906513099)) (node (lf 1071986469458493610) (lf 8781370836397368541204) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1812127763) (lf 1080958476085461003) (lf 1812127763) (lf 1812127763)) (node (lf 97318390292621) (lf 8855392017465150701620) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 7231754255613330292744) (lf 14698569875) (lf 14698569875)) (node (lf 2023669) (lf 7674728322658879438870) (lf 2023669) (lf 2023669))) (node (node (lf 48930482233365) (lf 1117024658312331376) (lf 48930482233365) (lf 48930482233365)) (node (lf 1098979476296319124) (lf 1144034160575987776) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1558295504352788506) (lf 8191093033839028895752) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293443) (lf 7674611236765148987428) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3162443) (lf 1409359877) (lf 1409359877)) (node (lf 14966579355) (lf 954848888547180572) (lf 14966579355) (lf 14966579355)) (node (lf 14295802051) (lf 1103486371437723656) (lf 14295802051) (lf 14295802051)) (node (lf 1099008066820260036) (lf 6272586616372495335436) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 253963) (lf 123154362793995) (lf 253963) (lf 253963)) (node (lf 10847144907794593103878) (lf 1116987273641459756) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1062963874826322060) (lf 1103478676869480486) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 69826572574823) (lf 7674728321559367811092) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 46732801155093) (lf 1035926879402246196) (lf 46732801155093) (lf 46732801155093)) (node (lf 3154468903) (lf 8634103146174271488052) (lf 3154468903) (lf 3154468903)) (node (lf 9003002017000365523092) (lf 7305577260705321746440) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523817079) (lf 7969732114849716273178) (lf 8523817079) (lf 8523817079))) (node (node (lf 101715631349909) (lf 8412490000317058220056) (lf 101715631349909) (lf 101715631349909)) (node (lf 135802505322647) (lf 1080992560946430016) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832853149) (lf 7453250292487068925960) (lf 14832853149) (lf 14832853149)) (node (lf 3293453) (lf 891813892429758502) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074183301) (lf 3211615) (lf 11074183301) (lf 11074183301)) (node (lf 123705863954589) (lf 9371900838335818137628) (lf 123705863954589) (lf 123705863954589)) (node (lf 4765294601) (lf 1103490769752735756) (lf 4765294601) (lf 4765294601)) (node (lf 131407143297191) (lf 7969741114352389636108) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302663) (lf 1080947482513244184) (lf 1302663) (lf 1302663)) (node (lf 12416589989) (lf 8855464070661142249516) (lf 12416589989) (lf 12416589989)) (node (lf 14027448519) (lf 134702926594110) (lf 14027448519) (lf 14027448519)) (node (lf 140203907735759) (lf 828750302432985110) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117110136316053) (lf 123154631229504) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 1080963973643763766) (lf 1450033) (lf 1450033)) (node (lf 16577519767) (lf 7674521149379438624776) (lf 16577519767) (lf 16577519767)) (node (lf 2039929) (lf 7674737332057157451802) (lf 2039929) (lf 2039929))) (node (node (lf 10404368996933625331722) (lf 1026904284635594776) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12819259563) (lf 9150621005030519259220) (lf 12819259563) (lf 12819259563)) (node (lf 140202833862863) (lf 7231979435594699227144) (lf 140202833862863) (lf 140202833862863)) (node (lf 3490073) (lf 1071957877793341482) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10268778629) (lf 3391851) (lf 10268778629) (lf 10268778629)) (node (lf 11476967587) (lf 8855473069064303984668) (lf 11476967587) (lf 11476967587)) (node (lf 729097) (lf 1103472078725873686) (lf 729097) (lf 729097)) (node (lf 991345) (lf 7305586274501646270484) (lf 991345) (lf 991345))) (node (node (lf 5436088337) (lf 1080949681804935196) (lf 5436088337) (lf 5436088337)) (node (lf 11611234467) (lf 9150404814656219037748) (lf 11611234467) (lf 11611234467)) (node (lf 16174948559) (lf 1103500669249847366) (lf 16174948559) (lf 16174948559)) (node (lf 7584210993) (lf 8781397859094644441110) (lf 7584210993) (lf 7584210993))) (node (node (lf 10256632915856606773254) (lf 1026940571136852058) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282405043) (lf 9150639002936354357302) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769369) (lf 6272613635771236352008) (lf 66526963769369) (lf 66526963769369)) (node (lf 1720444884563509310) (lf 936849888300892192) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 18143888187405) (lf 8855446045267516456984) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732417495893667069982) (lf 9150621011627589025888) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025212121) (lf 8191264170624869285896) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260711) (lf 972886383511928902) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 286725) (lf 3244331) (lf 7674728344649111994430) (lf 286725)) (node (lf 121506572230805) (lf 9150611964845915668504) (lf 121506572230805) (lf 121506572230805)) (node (lf 17114325175) (lf 8855473108646722584676) (lf 17114325175) (lf 17114325175)) (node (lf 123710025113761) (lf 5534689831825006821388) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 221195) (lf 3244399) (lf 221195) (lf 221195)) (node (lf 15235080355) (lf 9372026939125384740892) (lf 15235080355) (lf 15235080355)) (node (lf 12175328513094792527882) (lf 1103490770423824406) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1630363545429098570) (lf 6272586620770541846548) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14026940557) (lf 819749699509993516) (lf 14026940557) (lf 14026940557)) (node (lf 15771984035) (lf 1026919677798383668) (lf 15771984035) (lf 15771984035)) (node (lf 1080987069898670224) (lf 1103503968992739416) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507124990160) (lf 7453277321781414592534) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 12282159251) (lf 1117015861950873696) (lf 12282159251) (lf 12282159251)) (node (lf 12282388643) (lf 1026937269984591936) (lf 12282388643) (lf 12282388643)) (node (lf 16711950553) (lf 7305631303900850290696) (lf 16711950553) (lf 16711950553)) (node (lf 140203773386943) (lf 8191210140623480274976) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1335431) (lf 3309887) (lf 8191327260602071187536) (lf 1335431)) (node (lf 4228112411) (lf 7822230220953321111580) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 9372063014101892137072) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 6051207673089068548108) (lf 15369789603) (lf 15369789603))) (node (node (lf 10537279629) (lf 3506553) (lf 10537279629) (lf 10537279629)) (node (lf 12148056197) (lf 8412535047308448284716) (lf 12148056197) (lf 12148056197)) (node (lf 14832722061) (lf 1103512761327796256) (lf 14832722061) (lf 14832722061)) (node (lf 1941739) (lf 7674593213570546450452) (lf 1941739) (lf 1941739))) (node (node (lf 12013707411) (lf 819754091852234763) (lf 12013707411) (lf 12013707411)) (node (lf 130303739076749) (lf 8486484157588052852788) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531272257522515988) (lf 8190984947447971807240) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023635) (lf 8191246163922941165590) (lf 2023635) (lf 2023635))) (node (node (lf 88520954929301) (lf 702645109048705048) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437260579116744491030) (lf 1117015860944044096) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610245066907) (lf 7231871349203642138632) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 7305793448880598712356) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3375445) (lf 4630618117) (lf 4630618117)) (node (lf 1318945) (lf 1053928081825726492) (lf 1318945) (lf 1318945)) (node (lf 15369543813) (lf 1103500665089097736) (lf 15369543813) (lf 15369543813)) (node (lf 1892455) (lf 7674539165976971395084) (lf 1892455) (lf 1892455))) (node (node (lf 647199) (lf 810731504870522904) (lf 647199) (lf 647199)) (node (lf 12282355879) (lf 9150539918246993887276) (lf 12282355879) (lf 12282355879)) (node (lf 5436465227) (lf 1103500667102363686) (lf 5436465227) (lf 5436465227)) (node (lf 110620845065368920025317422) (lf 8191264177221939052564) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 86321931657363) (lf 1080962874132037643) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449600047) (lf 8855473082258443518004) (lf 7449600047) (lf 7449600047)) (node (lf 16577716441) (lf 8781316786604770230280) (lf 16577716441) (lf 16577716441)) (node (lf 7986798647) (lf 8781397861293667696666) (lf 7986798647) (lf 7986798647))) (node (node (lf 101715631349897) (lf 7822230218754297856024) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076653869361651826838) (lf 1144050653250650176) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832803997) (lf 7453277314084833198088) (lf 14832803997) (lf 14832803997)) (node (lf 3293455) (lf 1071957877524906022) (lf 3293455) (lf 3293455)))) (node (node (node (lf 188423) (lf 3408225) (lf 188423) (lf 188423)) (node (lf 725166411895472272) (lf 8412724189696705167388) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 5973270537) (lf 1103469879568367636) (lf 5973270537) (lf 5973270537)) (node (lf 1108012517094375590) (lf 7969786150348663422988) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695919) (lf 810733698323546123) (lf 1695919) (lf 1695919)) (node (lf 96768164659336) (lf 9150638997438796218412) (lf 96768164659336) (lf 96768164659336)) (node (lf 16040714443) (lf 134704671424600) (lf 16040714443) (lf 16040714443)) (node (lf 140203773485263) (lf 6125057705276382412822) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 6641530511650192507012) (lf 126450682822667) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11216124835161333678096) (lf 9150539923744552026166) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1108007568620961942) (lf 6051225685288554807304) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 1121531563521802424) (lf 8781623041275036631066) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14698127515) (lf 1143997876692058136) (lf 14698127515) (lf 14698127515)) (node (lf 12752076954) (lf 9372062998708729348180) (lf 12752076954) (lf 12752076954)) (node (lf 17114587295) (lf 7674728314962298044424) (lf 17114587295) (lf 17114587295)) (node (lf 3277083) (lf 7674737344151785357360) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548875) (lf 3211569) (lf 8781587032269226901566) (lf 548875)) (node (lf 121506840682637) (lf 9150666008041444212760) (lf 121506840682637) (lf 121506840682637)) (node (lf 1144019320927797406) (lf 9150639028225121796196) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1013431976714764496) (lf 6124985642184786214924) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1269899) (lf 3342703) (lf 1269899) (lf 1269899)) (node (lf 1351717) (lf 7822230229749414133804) (lf 1351717) (lf 1351717)) (node (lf 14698504387) (lf 1103512760656707606) (lf 14698504387) (lf 14698504387)) (node (lf 131407546245347) (lf 7969687075554907602964) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 11879587985) (lf 981879282806915083) (lf 11879587985) (lf 11879587985)) (node (lf 3288703019) (lf 1116991671687970868) (lf 3288703019) (lf 3288703019)) (node (lf 14698586323) (lf 5682227753418909384712) (lf 14698586323) (lf 14698586323)) (node (lf 132506990543024) (lf 882806692101259286) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 18143619768341) (lf 1117018060974129252) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482805) (lf 1117009263874179136) (lf 1482805) (lf 1482805)) (node (lf 123709622493337) (lf 8191075019440519381000) (lf 123709622493337) (lf 123709622493337)) (node (lf 140203706269886) (lf 8191237162221244547104) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1597579) (lf 3547567) (lf 1597579) (lf 1597579)) (node (lf 6375858207) (lf 8486313007608072929308) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 1103466580228128776) (lf 15235375299) (lf 15235375299)) (node (lf 15772442819) (lf 7231799293808627335180) (lf 15772442819) (lf 15772442819))) (node (node (lf 11610988677) (lf 3416479) (lf 11610988677) (lf 11610988677)) (node (lf 125906229502117) (lf 954857684640202796) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027366541) (lf 134702523777060) (lf 14027366541) (lf 14027366541)) (node (lf 16175177901) (lf 7305703368091958116372) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161207443) (lf 954862082686615563) (lf 14161207443) (lf 14161207443)) (node (lf 1062944631225090188) (lf 8412724202890844700724) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 117112149942421) (lf 5903624711100845686792) (lf 117112149942421) (lf 117112149942421)) (node (lf 1728691) (lf 7969930271034297679894) (lf 1728691) (lf 1728691))) (node (node (lf 88520954929289) (lf 8486204919017992585240) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717107957911) (lf 1080989262411497536) (lf 101717107957911) (lf 101717107957911)) (node (lf 999920078253867162) (lf 7969741112153366380552) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227913) (lf 7969930278730879074340) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9463472261) (lf 3490133) (lf 9463472261) (lf 9463472261)) (node (lf 53328528777241) (lf 8043735265026314502172) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736546106338197510) (lf 1103466580496564236) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029808365607) (lf 7305631306099873546252) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1187975) (lf 954846692946640920) (lf 1187975) (lf 1187975)) (node (lf 8486322024707295297670) (lf 9150566939844758159404) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 1103500667370799146) (lf 5302214727) (lf 5302214727)) (node (lf 132507192090855) (lf 8781587009179482718228) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 117108525670547) (lf 1116991672963498036) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040468655) (lf 9150639001836842729524) (lf 16040468655) (lf 16040468655)) (node (lf 16577667223) (lf 6124994647185017716744) (lf 16577667223) (lf 16577667223)) (node (lf 16712130743) (lf 7231916395095520575514) (lf 16712130743) (lf 16712130743))) (node (node (lf 7969714099905612644488) (lf 8486313005409049673752) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16711622839) (lf 9150593983432754987092) (lf 16711622839) (lf 16711622839)) (node (lf 12913153249393756454942) (lf 882806691161735176) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227925) (lf 7969885243834116915238) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1237127) (lf 3539297) (lf 1237127) (lf 1237127)) (node (lf 1008894837821472912) (lf 9150593952646429409308) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5436383241) (lf 1103478675661520916) (lf 5436383241) (lf 5436383241)) (node (lf 843877) (lf 7969885229540465754124) (lf 843877) (lf 843877))) (node (node (lf 2214731789) (lf 85771235622940) (lf 2214731789) (lf 2214731789)) (node (lf 1400875) (lf 819754092523339828) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 1103500668712976446) (lf 1712209) (lf 1712209)) (node (lf 9372026984762366017710) (lf 7674584207470803320854) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7822230220957683957892) (lf 136348770959424) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879686289) (lf 8634103147273783115830) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769429) (lf 828747002958528520) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007261) (lf 7305658338692754096160) (lf 2007261) (lf 2007261))) (node (node (lf 8043492070650799079562) (lf 8486457120597125791768) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 532525) (lf 9150621008329054142554) (lf 532525) (lf 532525)) (node (lf 53332690018337) (lf 7453376393276635529224) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244321) (lf 8781587024572645507120) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 7674755369545411149892) (lf 77978150488493595035746308)) (node (lf 990878240020267148) (lf 7822194192156302082076) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4765294659) (lf 9150639029324633423974) (lf 4765294659) (lf 4765294659)) (node (lf 1013430876934635680) (lf 7010429357724455305228) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 80999653353768227677749252) (lf 3424627) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10773348927598900822020) (lf 8486313016404165951532) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8634058124478159274122) (lf 1103472079396962336) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 129207851638955) (lf 7674566191972782178324) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1204243) (lf 1035922479140667403) (lf 1204243) (lf 1204243)) (node (lf 26941055082509) (lf 8412670159695316156468) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728707) (lf 6272523563778688778248) (lf 1728707) (lf 1728707)) (node (lf 811091) (lf 7674701301061115166742) (lf 811091) (lf 811091))) (node (node (lf 48930482233367) (lf 1117019160485757030) (lf 48930482233367) (lf 48930482233367)) (node (lf 99517816152213) (lf 1053962166686400576) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558297154224275530) (lf 7305649318299359805448) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227907) (lf 828753601907441700) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 14966595743) (lf 9371756723147742019612) (lf 14966595743) (lf 14966595743)) (node (lf 6778560579) (lf 1103475376321282056) (lf 6778560579) (lf 6778560579)) (node (lf 6778560549) (lf 7969669056758351577100) (lf 6778560549) (lf 6778560549))) (node (node (lf 253969) (lf 3441023) (lf 253969) (lf 253969)) (node (lf 30239724199971) (lf 1035922479140831276) (lf 30239724199971) (lf 30239724199971)) (node (lf 15906414733) (lf 1103500666968145956) (lf 15906414733) (lf 15906414733)) (node (lf 1957999) (lf 936849887495585812) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 1008905281906409524) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 9150593965840568942644) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834406084) (lf 828743704423596040) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007253) (lf 7969714100451206758426) (lf 2007253) (lf 2007253))) (node (node (lf 119307280507017) (lf 6641602569237720039448) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015642841255) (lf 1080990361923141696) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305051) (lf 828755799051681800) (lf 15101305051) (lf 15101305051)) (node (lf 3195149) (lf 8781442903887011250214) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000375941) (lf 3440987) (lf 10000375941) (lf 10000375941)) (node (lf 87046200935750735069642768) (lf 8634031075386093895708) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5436399685) (lf 1103475376589717516) (lf 5436399685) (lf 5436399685)) (node (lf 127008828350631) (lf 6272640659568023879692) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302667) (lf 1026904286984699928) (lf 1302667) (lf 1302667)) (node (lf 12416589991) (lf 9150593961442522431532) (lf 12416589991) (lf 12416589991)) (node (lf 7449731143) (lf 1103496269726875696) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735783) (lf 7674539171474529533974) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117108525703317) (lf 1035927978913873974) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 9372062981116543303732) (lf 12819226791) (lf 12819226791)) (node (lf 16577716423) (lf 7231799291609604079624) (lf 16577716423) (lf 16577716423)) (node (lf 2023655) (lf 7674701303260138422298) (lf 2023655) (lf 2023655))) (node (node (lf 1269787) (lf 7822239225953552613400) (lf 1269787) (lf 1269787)) (node (lf 136901614280857) (lf 9150611997831264501844) (lf 136901614280857) (lf 136901614280857)) (node (lf 15101321423) (lf 972878683709308936) (lf 15101321423) (lf 15101321423)) (node (lf 3277079) (lf 828759099868315690) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1677860873) (lf 3228009) (lf 1677860873) (lf 1677860873)) (node (lf 2885984291) (lf 8855464061865049227292) (lf 2885984291) (lf 2885984291)) (node (lf 729169) (lf 1103490770289606676) (lf 729169) (lf 729169)) (node (lf 8121098341) (lf 6272568606372032331796) (lf 8121098341) (lf 8121098341))) (node (node (lf 3288473609) (lf 1026906486007955484) (lf 3288473609) (lf 3288473609)) (node (lf 10994736874783114616842) (lf 8486322028001467220020) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 6510223377) (lf 1103503967650562116) (lf 6510223377) (lf 6510223377)) (node (lf 9372022478413690945710) (lf 828753600967917590) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 84022336846697872777953286) (lf 1117009265149542484) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1080961229026328720) (lf 8855473083357955145782) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526426865689) (lf 7674539163777948139528) (lf 66526426865689) (lf 66526426865689)) (node (lf 69826438225983) (lf 7969786161343779700768) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214830107) (lf 8486484142194890063896) (lf 2214830107) (lf 2214830107)) (node (lf 368669) (lf 8855464099248444571744) (lf 368669) (lf 368669)) (node (lf 1585320401457315872) (lf 8781541966586139164680) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162407) (lf 972885284000301124) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 7969903275824812474438) (lf 1335429)) (node (lf 2214846487) (lf 9150359765465805717532) (lf 2214846487) (lf 2214846487)) (node (lf 13356277955) (lf 9372063008604333998182) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 7674512144379207122956) (lf 7181492323) (lf 7181492323))) (node (node (lf 9887652997285959254020) (lf 3375481) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 125905692565667) (lf 9371756731943835041836) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027415693) (lf 1103490771094913056) (lf 14027415693) (lf 14027415693)) (node (lf 1062978719843958954) (lf 6272631656766815633428) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 5570224147) (lf 1080958477897957420) (lf 5570224147) (lf 5570224147)) (node (lf 130304007577771) (lf 9150539922645040398388) (lf 130304007577771) (lf 130304007577771)) (node (lf 1744981) (lf 7305541231908302716936) (lf 1744981) (lf 1744981)) (node (lf 2007267) (lf 8191237156723686408214) (lf 2007267) (lf 2007267))) (node (node (lf 48929945329673) (lf 1144046255204073483) (lf 48929945329673) (lf 48929945329673)) (node (lf 1098977826827436180) (lf 1026943867054456896) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610379350227) (lf 8781388844198808289288) (lf 122610379350227) (lf 122610379350227)) (node (lf 3318163) (lf 7453277329477995986980) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 3195211) (lf 2483101701) (lf 2483101701)) (node (lf 12819095703) (lf 981870486714056732) (lf 12819095703) (lf 12819095703)) (node (lf 15369543875) (lf 1103489669972656136) (lf 15369543875) (lf 15369543875)) (node (lf 1099008066820260004) (lf 6493947545257412608012) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 385035) (lf 131950455947275) (lf 385035) (lf 385035)) (node (lf 10847144912193109417990) (lf 1144008871808335916) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1062970472298791052) (lf 134702523793446) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 69826438324327) (lf 7674737328758622568468) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 46732801187861) (lf 1035926877187244043) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243499) (lf 8855464075059188760628) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834291348) (lf 7453151213295266594824) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8121147495) (lf 6272640667264605274138) (lf 8121147495) (lf 8121147495))) (node (node (lf 119307817394325) (lf 8855211858086892765208) (lf 119307817394325) (lf 119307817394325)) (node (lf 7010591510958326464662) (lf 1117021358502264896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305045) (lf 7674611221371986198536) (lf 15101305045) (lf 15101305045)) (node (lf 3162383) (lf 909828290939273254) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221666949) (lf 3277151) (lf 13221666949) (lf 13221666949)) (node (lf 123705863954585) (lf 8412697168098940895260) (lf 123705863954585) (lf 123705863954585)) (node (lf 5973352519) (lf 1103496267310956556) (lf 5973352519) (lf 5973352519)) (node (lf 135805189808295) (lf 828755799320117260) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433735) (lf 1116976279532273688) (lf 1433735) (lf 1433735)) (node (lf 11879620745) (lf 9150611975841031946284) (lf 11879620745) (lf 11879620745)) (node (lf 14966989007) (lf 134703329247300) (lf 14966989007) (lf 14966989007)) (node (lf 140203907735727) (lf 7231844335302459260950) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 99516339626117) (lf 125353386082368) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737416622125) (lf 1116992771199598646) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108007568621060294) (lf 7969669054559328321544) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 206716307161176) (lf 7674755346455666966554) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10404368998033136959498) (lf 1035911484024553496) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819259547) (lf 9371981933915436531796) (lf 12819259547) (lf 12819259547)) (node (lf 14967070927) (lf 7305766411889671651336) (lf 14967070927) (lf 14967070927)) (node (lf 3522841) (lf 7969930282029413957674) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10268844169) (lf 3441003) (lf 10268844169) (lf 10268844169)) (node (lf 12013838499) (lf 9150620974244193681436) (lf 12013838499) (lf 12013838499)) (node (lf 12101460473105837752328) (lf 1103473178237517846) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 1621361844068073572) (lf 7674521155976508391444) (lf 1621361844068073572) (lf 1621361844068073572))) (node (node (lf 5436219409) (lf 1116978478555529244) (lf 5436219409) (lf 5436219409)) (node (lf 129204227498147) (lf 9371765743541136310324) (lf 129204227498147) (lf 129204227498147)) (node (lf 16175079633) (lf 1103503967784779846) (lf 16175079633) (lf 16175079633)) (node (lf 62129856716849) (lf 6494019608349008805910) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100615582834835) (lf 1117012563684425818) (lf 100615582834835) (lf 100615582834835)) (node (lf 1482931) (lf 9371999931821271629878) (lf 1482931) (lf 1482931)) (node (lf 8120901657) (lf 6493974564656153624584) (lf 8120901657) (lf 8120901657)) (node (lf 14093884494345342271550) (lf 972878685319921696) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1946329101) (lf 9150593950447406153752) (lf 1946329101) (lf 1946329101)) (node (lf 96114251527134608588390430) (lf 9150639026026098540640) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025212113) (lf 7969930263337716285448) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309863) (lf 999907981276201030) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 548869) (lf 3260715) (lf 7674737351848366751806) (lf 548869)) (node (lf 121506572230797) (lf 9371972893730832941080) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325167) (lf 9150621013826612281444) (lf 17114325167) (lf 17114325167)) (node (lf 123709890961617) (lf 5682263784414951669772) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 352267) (lf 3260783) (lf 352267) (lf 352267)) (node (lf 12013887651) (lf 9372062967922403770396) (lf 12013887651) (lf 12013887651)) (node (lf 13893198019) (lf 1103496267982045206) (lf 13893198019) (lf 13893198019)) (node (lf 1630363545429098538) (lf 7231817312605183361044) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10805715081) (lf 94562295316491) (lf 10805715081) (lf 10805715081)) (node (lf 8633859947400709554314) (lf 1035926877187342388) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728595) (lf 1103512765085892696) (lf 1728595) (lf 1728595)) (node (lf 132507124990128) (lf 7674638250666331865110) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 12282224791) (lf 1035953267681312868) (lf 12282224791) (lf 12282224791)) (node (lf 12282388627) (lf 1035944469373550656) (lf 12282388627) (lf 12282388627)) (node (lf 15101272217) (lf 7453205256490795139080) (lf 15101272217) (lf 15101272217)) (node (lf 140204243271902) (lf 7305793446681575456800) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 6375596059) (lf 8043591149838238384156) (lf 6375596059) (lf 6375596059)) (node (lf 14161600707) (lf 1103458883646619656) (lf 14161600707) (lf 14161600707)) (node (lf 15772475619) (lf 6124994649384040972300) (lf 15772475619) (lf 15772475619))) (node (node (lf 11611021453) (lf 3539321) (lf 11611021453) (lf 11611021453)) (node (lf 15369412773) (lf 8855256905078282829868) (lf 15369412773) (lf 15369412773)) (node (lf 15906463885) (lf 1103473179177041956) (lf 15906463885) (lf 15906463885)) (node (lf 15906726061) (lf 6494019607249497178132) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161191059) (lf 98965106720820) (lf 14161191059) (lf 14161191059)) (node (lf 792728653582860428) (lf 8634058110177997701172) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531270608053633044) (lf 8781280757807751200776) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023603) (lf 7674755344256643710998) (lf 2023603) (lf 2023603))) (node (node (lf 84122774184073) (lf 7822122132363240767512) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437512784544503578662) (lf 1144037459110920256) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245001371) (lf 7305658325498614562824) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 7674728330355460833316) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483200005) (lf 3391829) (lf 2483200005) (lf 2483200005)) (node (lf 35736342749209) (lf 1080949679992602652) (lf 35736342749209) (lf 35736342749209)) (node (lf 125908377182341) (lf 1103503963624030216) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449927751) (lf 7969687071156861091852) (lf 7449927751) (lf 7449927751))) (node (node (lf 647215) (lf 810731505138958360) (lf 647215) (lf 647215)) (node (lf 15503581351) (lf 9371900847131911159852) (lf 15503581351) (lf 15503581351)) (node (lf 5436465223) (lf 1103512761730449446) (lf 5436465223) (lf 5436465223)) (node (lf 110621361578709332567638062) (lf 8781559987581718446100) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 99516071190675) (lf 1080962875944468532) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702699) (lf 9150620987438333214772) (lf 11879702699) (lf 11879702699)) (node (lf 14967054487) (lf 5682272789415183171592) (lf 14967054487) (lf 14967054487)) (node (lf 17114800375) (lf 7231889373497756303386) (lf 17114800375) (lf 17114800375))) (node (node (lf 119307817394313) (lf 8043591147639215128600) (lf 119307817394313) (lf 119307817394313)) (node (lf 9076653868811560468630) (lf 9150566961834990714964) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810589) (lf 7674638242969750470664) (lf 1810589) (lf 1810589)) (node (lf 3326223) (lf 7674701309857208188966) (lf 3326223) (lf 3326223)))) (node (node (node (lf 319495) (lf 3440993) (lf 319495) (lf 319495)) (node (lf 8264866511433774596240) (lf 8486511165991677591580) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 581641) (lf 1103472078591655956) (lf 581641) (lf 581641)) (node (lf 1108016365720617126) (lf 891813890684928012) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7600842271574581133446) (lf 810733704162213916) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101166211170440) (lf 9150666019036560490540) (lf 101166211170440) (lf 101166211170440)) (node (lf 14966972615) (lf 134705074077790) (lf 14966972615) (lf 14966972615)) (node (lf 140203773485231) (lf 6272631657866327261206) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7822122132367603810436) (lf 126453166161984) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702701) (lf 9150566945342316298294) (lf 11879702701) (lf 11879702701)) (node (lf 1108007568218308758) (lf 6125012661583527231496) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1121531563521802424) (lf 7305649331493499338784) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10671579283) (lf 8043735262827291246616) (lf 10671579283) (lf 10671579283)) (node (lf 11946770586) (lf 8855464095949909688410) (lf 11946770586) (lf 11946770586)) (node (lf 9371954918371161129118) (lf 7969876220142187741192) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326235) (lf 7969885249331675054128) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 286739) (lf 3244337) (lf 7674737355146901635140) (lf 286739)) (node (lf 720662262378037388) (lf 6641602571436743295004) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356162593) (lf 9150666049822886068324) (lf 35738356162593) (lf 35738356162593)) (node (lf 1013431976714764448) (lf 6272559594774731063308) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1400971) (lf 3482023) (lf 1400971) (lf 1400971)) (node (lf 55528894341157) (lf 8043591158634331406380) (lf 55528894341157) (lf 55528894341157)) (node (lf 15772246211) (lf 1103469879971020826) (lf 15772246211) (lf 15772246211)) (node (lf 131407411962059) (lf 7010483405318030360596) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14027071633) (lf 1026915282100977708) (lf 14027071633) (lf 14027071633)) (node (lf 26941055131661) (lf 1144013269854847028) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 5903588682303826657288) (lf 14295916739) (lf 14295916739)) (node (lf 974947) (lf 891813891356016662) (lf 974947) (lf 974947))) (node (node (lf 13745439023113) (lf 1117018061242564708) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557072917) (lf 1144030862041055296) (lf 3557072917) (lf 3557072917)) (node (lf 1117015867454554264) (lf 6272631650169745866760) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 1148553160883421374) (lf 7674737335355692335136) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1335443) (lf 3211591) (lf 1335443) (lf 1335443)) (node (lf 10805829787) (lf 8633886960198017777692) (lf 10805829787) (lf 10805829787)) (node (lf 8338874188302428700867) (lf 1103469878763061256) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442787) (lf 7305586270103599759372) (lf 15772442787) (lf 15772442787))) (node (node (lf 11611119757) (lf 3359103) (lf 11611119757) (lf 11611119757)) (node (lf 125906229436549) (lf 981879282807078956) (lf 125906229436549) (lf 125906229436549)) (node (lf 14832771213) (lf 1103489671851704356) (lf 14832771213) (lf 14832771213)) (node (lf 1941733) (lf 7674638249566820237332) (lf 1941733) (lf 1941733))) (node (node (lf 12013756563) (lf 954862086377865268) (lf 12013756563) (lf 12013756563)) (node (lf 1062946280693858444) (lf 8486511179185817124916) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510599237829) (lf 6124985639985762959368) (lf 121510599237829) (lf 121510599237829)) (node (lf 1108019663920054450) (lf 8191291199919214952470) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 101715631349911) (lf 8855139800492854706200) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015777091751) (lf 1117018059967332416) (lf 105015777091751) (lf 105015777091751)) (node (lf 999920078253801626) (lf 8191102041038283653128) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260681) (lf 828755801064947750) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000343173) (lf 3539285) (lf 10000343173) (lf 10000343173)) (node (lf 53330676293661) (lf 8265096193911231774748) (lf 53330676293661) (lf 53330676293661)) (node (lf 15503777987) (lf 1103469879031496716) (lf 15503777987) (lf 15503777987)) (node (lf 61029808136231) (lf 7453205258689818394636) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302673) (lf 954846693215076376) (lf 1302673) (lf 1302673)) (node (lf 11879637157) (lf 9371927868729675431980) (lf 11879637157) (lf 11879637157)) (node (lf 6375989323) (lf 134702523875376) (lf 6375989323) (lf 6375989323)) (node (lf 140203907735787) (lf 6272586621870053474326) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117110136283283) (lf 100064618348598) (lf 117110136283283) (lf 117110136283283)) (node (lf 11745452199) (lf 9371999930721760002100) (lf 11745452199) (lf 11745452199)) (node (lf 14967005383) (lf 6272568599774962565128) (lf 14967005383) (lf 14967005383)) (node (lf 17114783975) (lf 7674638252865355120666) (lf 17114783975) (lf 17114783975))) (node (node (lf 7969822190145161576596) (lf 8855247886883911794712) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 136901614297241) (lf 9371954912317672259668) (lf 136901614297241) (lf 136901614297241)) (node (lf 12913288357932668928030) (lf 891813890416492552) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3162391) (lf 7674755353052736733222) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1368199) (lf 3375461) (lf 1368199) (lf 1368199)) (node (lf 1008894837687255184) (lf 9371954881531346681884) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 729157) (lf 134702523645972) (lf 729157) (lf 729157)) (node (lf 8121098343) (lf 8781587004781436207116) (lf 8121098343) (lf 8121098343))) (node (node (lf 3288473613) (lf 954848892238331932) (lf 3288473613) (lf 3288473613)) (node (lf 58826892337187) (lf 7822239241346715402292) (lf 58826892337187) (lf 58826892337187)) (node (lf 6510223439) (lf 1103490773510832196) (lf 6510223439) (lf 6510223439)) (node (lf 8855513644349823500462) (lf 7969732112650693017622) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7822230220957885309060) (lf 1008922873824018516) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16174686381) (lf 8855464076158700388406) (lf 16174686381) (lf 16174686381)) (node (lf 53332287332377) (lf 7231817306008113594376) (lf 53332287332377) (lf 53332287332377)) (node (lf 1941725) (lf 7674593220167616217120) (lf 1941725) (lf 1941725))) (node (node (lf 1286173) (lf 8855392002071987912728) (lf 1286173) (lf 1286173)) (node (lf 532509) (lf 8855491117547673960538) (lf 532509) (lf 532509)) (node (lf 53332689952801) (lf 7674737322161552801800) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277089) (lf 8781623053369664536624) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1106053) (lf 3391797) (lf 7969930296323065118788) (lf 1106053)) (node (lf 990879889489035404) (lf 8412490002516081475612) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5033730115) (lf 9371999958209550696550) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 7231790286609372577804) (lf 1859683) (lf 1859683))) (node (node (lf 9887580933094851559428) (lf 3506547) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11611185315) (lf 8633886968994110799916) (lf 11611185315) (lf 11611185315)) (node (lf 14027415749) (lf 1103473178908606496) (lf 14027415749) (lf 14027415749)) (node (lf 1071986469458690250) (lf 7969714097152671875092) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1543675923) (lf 1035922481624170540) (lf 1543675923) (lf 1543675923)) (node (lf 3288702989) (lf 8486457135990288580660) (lf 3288702989) (lf 3288702989)) (node (lf 1728659) (lf 6493884492663606050824) (lf 1728659) (lf 1728659)) (node (lf 679987) (lf 7305793441184017317910) (lf 679987) (lf 679987))) (node (node (lf 48929945346057) (lf 1117019160754192486) (lf 48929945346057) (lf 48929945346057)) (node (lf 101716973625493) (lf 1080983764853276736) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558297154224275482) (lf 7453223270889304653832) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3252619) (lf 828755800930730020) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1089541) (lf 3342663) (lf 1089541) (lf 1089541)) (node (lf 10671579287) (lf 819740898383806492) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021443) (lf 1103478674856214536) (lf 55531042021443) (lf 55531042021443)) (node (lf 1603336999258325028) (lf 8781325796003048243212) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 385041) (lf 3473791) (lf 385041) (lf 385041)) (node (lf 56628540203047) (lf 1053936877918748716) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062970472298791108) (lf 1103503965503078436) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 62129856929895) (lf 7674701299961603538964) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 29139004497941) (lf 1026919677798285323) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 9371954894725486215220) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834406036) (lf 7010429355525432049672) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007221) (lf 6125057707475405668378) (lf 2007221) (lf 2007221))) (node (node (lf 119309428007063) (lf 774702703086764056) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015642841239) (lf 1117019159478976576) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832853205) (lf 7231889363602151653384) (lf 14832853205) (lf 14832853205)) (node (lf 3244301) (lf 855785095410728998) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074117765) (lf 3473755) (lf 11074117765) (lf 11074117765)) (node (lf 87046201075363972919787536) (lf 8855392004271011168284) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5973270597) (lf 1103478675124649996) (lf 5973270597) (lf 5973270597)) (node (lf 135805726941383) (lf 828753600296828940) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433739) (lf 1035911486239457304) (lf 1433739) (lf 1433739)) (node (lf 11879637129) (lf 8486529189186280128556) (lf 11879637129) (lf 11879637129)) (node (lf 7449862223) (lf 1103500667773452336) (lf 7449862223) (lf 7449862223)) (node (lf 132507192058063) (lf 7969687076654419230742) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 99516071190661) (lf 1035927979182309430) (lf 99516071190661) (lf 99516071190661)) (node (lf 16040452263) (lf 1008906378532094006) (lf 16040452263) (lf 16040452263)) (node (lf 14966907031) (lf 7305586267904576503816) (lf 14966907031) (lf 14966907031)) (node (lf 16577781943) (lf 7305793443383040573466) (lf 16577781943) (lf 16577781943))) (node (node (lf 10404098780955983101962) (lf 8412535036313332006936) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 16711622809) (lf 9371972926716181774420) (lf 16711622809) (lf 16711622809)) (node (lf 17114603743) (lf 999900281473581064) (lf 17114603743) (lf 17114603743)) (node (lf 3293463) (lf 7674638261661448142890) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9739988966106397196292) (lf 3342697) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 2886000675) (lf 9150611967044938924060) (lf 2886000675) (lf 2886000675)) (node (lf 5973352457) (lf 1103496267847827476) (lf 5973352457) (lf 5973352457)) (node (lf 925797) (lf 6493929535256949604372) (lf 925797) (lf 925797))) (node (node (lf 5435957257) (lf 1035913685262712860) (lf 5435957257) (lf 5435957257)) (node (lf 10994736874783047434250) (lf 8633895980591412068404) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12396716473473078771728) (lf 1103512763743715396) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1974385) (lf 7674593214670058078230) (lf 1974385) (lf 1974385))) (node (node (lf 10256524826167014998022) (lf 1008926172358901850) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1466419) (lf 9371981917422762115126) (lf 1466419) (lf 1466419)) (node (lf 8120967257) (lf 8781343808202534502408) (lf 8120967257) (lf 8120967257)) (node (lf 1720444884563640414) (lf 882806692772347936) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 15944730714125) (lf 8412724187497681911832) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 9150612004428334268512) (lf 1564735) (lf 1564735)) (node (lf 1585320401457250336) (lf 7674755336560062316552) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211559) (lf 909835988728627270) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 7969930297422576746566) (lf 1597573)) (node (lf 4228128799) (lf 9371720694350722990108) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 9150666053121420951658) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 7969660049559096819724) (lf 15504023779) (lf 15504023779))) (node (node (lf 95117487743109) (lf 3408249) (lf 95117487743109) (lf 95117487743109)) (node (lf 12148121765) (lf 819749694476828716) (lf 12148121765) (lf 12148121765)) (node (lf 14832722117) (lf 1103496268653133856) (lf 14832722117) (lf 14832722117)) (node (lf 1071985919098699946) (lf 6493992585651732906004) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5570256915) (lf 1116987274648551468) (lf 5570256915) (lf 5570256915)) (node (lf 95119232770189) (lf 9371900851529957670964) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972369429) (lf 7453115184498247565320) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007251) (lf 8781532967083465801750) (lf 2007251) (lf 2007251))) (node (node (lf 48930482233353) (lf 6346382606463792283672) (lf 48930482233353) (lf 48930482233353)) (node (lf 1098979476296204436) (lf 1035951066443415616) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122610379350219) (lf 6272640657369000624136) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326211) (lf 909828290805055524) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3244363) (lf 4630585349) (lf 4630585349)) (node (lf 14966579351) (lf 1008892084880932892) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182403) (lf 1103490769484300296) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099004218327990436) (lf 7231817308207136849932) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 647179) (lf 702645113813434392) (lf 647179) (lf 647179)) (node (lf 88859811120685952352403462) (lf 8265096202707324796972) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062970471896088716) (lf 1103489671985922086) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 61030076833871) (lf 7969885233938512265236) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 83417800140907063963435012) (lf 1035926879670681652) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468971) (lf 9150611980239078457396) (lf 7449468971) (lf 7449468971)) (node (lf 14564352199) (lf 7674512142180183867400) (lf 14564352199) (lf 14564352199)) (node (lf 8121147447) (lf 828753601236353050) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715094446217) (lf 9150359763266782461976) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651925158) (lf 1144042956669141056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843421) (lf 8191120055436793167880) (lf 1843421) (lf 1843421)) (node (lf 3211535) (lf 936849888703545382) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 88521223381137) (lf 8486484144393913319452) (lf 88521223381137) (lf 88521223381137)) (node (lf 663623) (lf 1103500665357533196) (lf 663623) (lf 663623)) (node (lf 1108016365720846534) (lf 7674611223571009454092) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1695879) (lf 1143997877296545816) (lf 1695879) (lf 1695879)) (node (lf 12416491657) (lf 9371972904725949218860) (lf 12416491657) (lf 12416491657)) (node (lf 16040730831) (lf 134703463465030) (lf 16040730831) (lf 16040730831)) (node (lf 140203773485287) (lf 7305631311597431685142) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 117108525670533) (lf 125351036977163) (lf 117108525670533) (lf 117108525670533)) (node (lf 62126769446957) (lf 8265096208204882935862) (lf 62126769446957) (lf 62126769446957)) (node (lf 999917878626533526) (lf 8191029983444245594120) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 136905775325369) (lf 7969930273233320935450) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10671595675) (lf 1053925882802470936) (lf 10671595675) (lf 10671595675)) (node (lf 12819194011) (lf 8855491114249139077204) (lf 12819194011) (lf 12819194011)) (node (lf 17114587355) (lf 7674701293364533772296) (lf 17114587355) (lf 17114587355)) (node (lf 3162395) (lf 909828291610361904) (lf 3162395) (lf 3162395)))) (node (node (node (lf 684626317392527492) (lf 3457387) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15235063971) (lf 8855491083462813499420) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 1103478675795738646) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 7969669061156398088212) (lf 1925227) (lf 1925227))) (node (node (lf 9731940489) (lf 1116978478823964700) (lf 9731940489) (lf 9731940489)) (node (lf 15772000427) (lf 954862082686713908) (lf 15772000427) (lf 15772000427)) (node (lf 15101206673) (lf 1103512763877933126) (lf 15101206673) (lf 15101206673)) (node (lf 7583965233) (lf 7674611229068567592982) (lf 7583965233) (lf 7583965233))) (node (node (lf 10268893331) (lf 1026943869403299936) (lf 10268893331) (lf 10268893331)) (node (lf 12148170915) (lf 9150666024534118629430) (lf 12148170915) (lf 12148170915)) (node (lf 15101272277) (lf 828750301493461000) (lf 15101272277) (lf 15101272277)) (node (lf 140204310388959) (lf 999900283084193824) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 88521223397525) (lf 9371954879332323426328) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732696719070564040734) (lf 9371999954911015813216) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123710025212065) (lf 8191291192222633558024) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326247) (lf 1071965575314260038) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p34828 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cdc1cd439f8e6e0e7a1ccc73707311d963988764a063023481841ed811a07b288dc1a9223546163a48760a0eb1cdc83a518380a64182813c06f204d46062588770a2ff0d64885517d8d5e1dc28bdc19f04a945e60368231035e0622129c25300ed435e118806d034a435a8bbc085023207c40eb51758c5a00d23e9c0f50fa545ce0368231035a06228b8c6b30651203619b80f9081e0d82401c80d100545be35984b6a227089403383a3222545b60c590c1809a01ac860516b804600c422951698c1614128b3c2350c06099a8b2c10f0a09458e8748820a2c3179c8afc5130b61443e353832a8fcb443c3f2482590be2092420c827108145763d987df91521f7a3fec08301de0c5402180948f3700543cd87fca2b7045c0c68174a2b3023411d9146a2af00c400d8448a2ab08c4073515380a6410a8a8c3530de90aee03382baa29f041c03fc06b00fd1f0e035914e81931f0c064514f8b0e01fa8a6c067074643928a5c1112293136c07351478222451626e80e6a1ff43fc04c514386d6039a8a0c0870f2d44fe3f0882e8f7f032441e87bea223444412b50e5a1ca0322865c33b219544f60889138a27720bc41ec8ab107944e6047834701cd0dc61b880e6a26f07cc46044958122125289ac06f0692039a897c225010a44ba899c29107d60d82898c3a321a944be08d83a30f2d44b601c8098a2571eb440247c78f8e03221ffc77507fd4336031819302ed1ef63de80c8915b433415d4893915a224c38c512780c6449a894c7ad101d449e01e8076a24b064c079833521a9448e03190c6a243103c1b250d580c643cc42f87fd0572003c00290d4a1e7018c3d887d721e5439687282bca23f018c0c9817890472224411511da1d21f8a86ec015019243743c9480990be202288dc121221120de4138836a1ff43fc06451198f7e032286fc0c921be075a88bc34d0e09094e8828252a22b1eb43db5113823605d2178c08705e1444687487eca21f222440351039012217c3dd48438116040c19091028f431e84421479b90be1e6a886c5090aea42f23d1c7a31099214e45688529143228c45047c58f8a0322423c8ad108d431608090c4915f22c445790b4a217137c07350fb81fe43ea884c06d047a0ec40c44801915220023fcc89b0ff144163f687ad91361eb23e9c06722091e5e03287968f83043c305826c8f2f03243e087970fa605ea883c803101a0d8a882c03b00ed1ed645587b4a19343241b1510380ae02c2880c8ab1005439687287f8a1ef019c87b50ff8f7a22a43d950fd81de0c541b150fb8116013405847a181921e843e350f98f820322418c89b106143de13b82baa1eb106422641b9809e06e2879c077000605d2878c09506c243be3da880d91562032876c09121d7136407350e7a1ce0322408c811019143a644d87d2a1cf1f4c872c89b0f8120463e1907702e91e763ce8810a18b022c10490c48f9f22a43e750db80ca436a863c0770192431c3d450e391121f92870c22302e91fd645487f48fc322ac3f050df8fc2437645587be8fd31fa412a50db8236436606487c10f2e1f4c0bb50d7824206223eac7d511121fea86ac17500ee434e3e788a90f511f2e45587caa0e3024483850d18f3a1ff2867c8b310f722b443d50cd8ffa03243ce87c4a19709dc15c50c98192202c863c8a90f79431602a80b0a18714cc0b550c181fe01fa40fc6d50f111e963d2881e850b0a0c142872ea17f13cc2f950bd8a4a42ee426875d0f471e8c45247a78f4e22ba85cc183078542de05284c0a16b1cec3bd4817915a205a859c73721651e9e3d3889d0eb942ce1bd839a8ec71cc43b147618e621d82858c73b0eb942be13e8034a15b212429250a98e62142c2c090a8a1571d0c3bd43d582a60f52854c1610a6d0f56398837d07aa0e6a853c5f3214b211c4568864a1471cd428585830b8a055429b50a18e6a0df40ad839aa13f16e43b84895912a1c62424c8a3109142763a38788a13704c4097872e8fb71e8c3ed5099908a21464588850a12f2144458889ca12b1c6442a88a31129424e1f183e507120c1a848c02f006218c2847c34f060d219e2f988a11146219a846c3e307ce023c13d8351060d422e2ab854f026542262df8268a10f0e540928164a10b024427084250929420e8418dfd08be37c2841c47508c637ba840c36320ff1fd4454880aa0fb033c06985e70ea2158a83dc0710eaa114a0dcc06b020e06e403f5079906641de44487d4a0eb0df41cc5073811e0f9a13fc0d901be00d213ec27d04fe1cba2afc7550abe01c42708452a0e3138c24a506f8e961d82836c1c90b1d41ae382870d069a41a627580e6a0cf16fc25e50658e461ca42b047678e921d9a2fbc5cb0bed418e0838231035a099a830c10700d6071c03f505f8242059a137c5bf098109a613780cf04d1417635987708ed31cc43b4505b8c0a416626e8504a0af038413545658aca1c942af50558c121dc2829c5fd0ee1414639b82a70c85413e2b0855f0eaa413626d904b80e21074229504989b61412823c2350c0a13742f3504580d6136c229504380d6042c03f50418b8e1dc281fc71f207b1acc81dc5bf0ee140e632d9026a06f1de481ac89d206722c44575031826207b2817c73f0eb940b65c583ed158540ae1f783f5157140a652383ed1435144628785110069409e140834f0599) (ReplayFast.packedGroup 6 0x60c1e052838e6e1dc2940c2ff07cd49fe35c8688a4fb188434b527b8e421dc293cc5b9092216aa93bc8650be549d63ac81830b061582939c625006916662e58598a4e31424856d0ad10a949be2dc917d8e6645f2936c5bb24d707942d6526984a217e2933c6250c4600d2932c4ed0be5498e2b685250a4604d42189261842e130412284ed0bf1497e28685aa86e30da41b8525d8e361dc292dc6dd01cd4966131825b01cd495e450902ea4ab05841ce525386b21bba928c7510f15493e17f8698927b070c10849158c4218f247cc8f9122a24f24b2c2ff07c124f63b88737127a0fac4b248f9a49e171c47c524f87de2592926c37d07c1492e1a9924984f60c1a48ac6b3122a0fb44b25247914221f23c1c78307c54916450875ca487137428180e6a483186c345523f82c214da91ec5090b3548ee03388351062434487c800b057548e6045810101cd48de2dc85b0a46b125420f826e9daf072423b8ed6a3e7043c8f9523381ee03ac07a8e62a28b08d40879144a0f30194451907902f548c63e787b2a45f07ec04a43fb866e103c1fd522d8c4e1a5a915c337081e1f1441283faa453170410b4e4fa452361c0758e4ea45303cc0768d1ea44f177428985aaa44b1acc25f45a58b4a40c28f2c229074605d28dfc33b04ee46fa8a5c0f5067609dc8a54fc988ee11c47e451d38a2616d42e985aaa32f1a8c8e94437861609d48cb41438f9a1fcc3ca843702850c8e118826c86434314104805506460c8413491e50e6a4152911c23304d948863038770a43f1c0428251758c5e45d290ec6510cae1cba90dc5c324331cd43b852178b8a1dc28efc22723bd48561a58374a42710a4213872ea423021c19e90dea2270e8c88987d50571483e1068770a41b136c229520b8a1614d20d2c2090349482636d8786a40f181413652058ea2175c3c55203847e0622900c1af04c947c61a691f0a3ff1a9434e51fd8c4218ea8fdc6a123f31b3c34d41a5834a09928aac06d22a947de3818770a3eb03ac01c8076a3e7181413551f186ea47be3558770a3db10341c183e6a3d71ab419651e9869609048a351e78d564102834c24120d147960b3816f024a0e628f1c6f30de2189c34e51e18da2039a8efc4d3115945fe11e806d22fd47763228452a3b709548ecc0970f6a1faa8ebd0ff0891472e27591caa3ab0cd432486fb0d8941a61ac9068a3a7188434e4437886e0a528e8c7cd0f6d473e3ea82bca39b1a8434e5105a20a09528e5c7852375472622486af20cd471e03b87a9238b1f3c8cd51c3a35601da8e0c17720ee1e628c4d1890f5146fe3e987a910020c328dec7310ee1420619a86490df6420415d47e98f7a1fa28ddc3590de546e601782b0a36f052c14c8034a36b14840a051b382ee44740ec518fa3521f22762c4c31d8613242658ec51d8e09048c7430d861a0bca8a5c30f0072452a3f2c1d70fca0bda192c3250ee146c62e18770a35f09f415851ad89d2412a8d5c7a923531f3c0bb51a7896a1dc28adc0f506660c2c8ad51a58e6e1cc41ec51a380a201fa148c27706660c2c02382f3100a1fcc14851a18ea21e1a8cfc23d233b04840c4519b8446046c0bb519989d2039a8cbc333220e0bca8cac6a50ee1464e3c2835908194646017812b07360ac28c7c35901cd0a461c78290a31b046c10d87b30fbe075a8c5c7ad00ed46263e7888ca30f1074224515b84ea00f48a5c2f3225744ac03b512fa2060bca896d0e902ed44968698076a24316fc13550ff884610843974fcf80ee434c8704fc99f9212b47e750f58ea2175c3c350f190d217ca872c16b0b8a084a837c0ef00860c5483750cd8ff641dc0bd5089832643821e2c759077d0ef61de8727078941ce08d817aa0df020c878502b810643fa456c067115940a603390e49163013c03f455f8abe1582455c337224122a61a0912e9147133c87a489b8e6241ba44cc5c72111225e0469072912b08748ad488f80e2452a446c21d2199222e10e91249113020c896407780c601da0ebc08503ad0ae603382b88133020c04c409d81060272179c08705e5076604281d883bb02140ee409581060252242c08909091136034844c857f019c15f42bd80ce0af20bdc06502f505de032817682f301940bc417580ca05d2241c0890905025e04180968137020c04d42f7810e0bda17ac08705e9076e04281da910740ac81448759146225240ec8a3103921c645188708f2b226c3ca486b913621d23f9c89b0fe51f3644d87cc8f7b22a43de479191521e4241dc8a9110520b6454883a8fbb20b43ee486990d621a242cc86b10b12136435884c90ff223c43f479f91621e7a43cc8b110f1209e413888c90ef209c43b4861904e218242fc85f11152176444885c8fdf22243f7479391561e4a3f8c8ab0fe11c6644c87189123225c38c479f91221c6200ac79f00291e663cc80148f2b1e5400a47938f2600523c8c7910029094e079806304a5432e03390caa1c3046c03290e0a2ef086c8bb50a98b8a42a2847c08f211d1d9e3988766a10f016c84350498216412282dc10f20b518f6399863c873b1cdc1ce503980de40e2166c06f05990c1e04783068a6f1cd429b445380e2114a0c4c06d031102c604580b08c771ccc31d46438e66190a31fc7330c7d190639986408a7b1cd429e45398e6a14e229ac7350a6914ee39a853a8737)) (q (ReplayFast.packedGroup 6 0x21c13b830b05e220143f98795086a0a4a449c07109ce48e4198818b01ea129c7558605112601dc3d4880112d209dc178830b1e7211dc79d49699e9611c47a348939e7a3d147a08f370d06456a3c8cd6b1ea211c47a647459c7638f47038d0d1c9238e486f91be85230e8411991930e56103407385d707b60df41ee809104d61a7c0f782910bff045c08d8e068523024496b8e3b1c9225a4721411f874208cc39681c90e4e06bc2b0919305ea158c03884e703761cac08f82910bfe38dc715834b01ce0f6c1be8e608bff0bd4393872d039206bc2b180710ac2139c0e2823324720d2c6a885ff01ee3c1c38cc2330a3e1c848c0464d80ae1c84396872704fa022c119838b05e517fe0d781c50e4e1cb40e4856300e208cc2b084e724720d2c6a8803b06a23bf41aa8ef30662062c1ee8ed10837046420d451f8bfe0834135441b810e09dc03380770f521fd43c890f708264772148c2331cee38141a59238823f0e84119872d03921c9c0d7856123260bd42b1807109ce06ec0e2818b0e420ddc1fb8e2706620d541a882911ce6381473a8d291d0603d420d826b0bfe0f7408f441b874208cc8c98e8309ce1c841bb83f70402083408fce71023e106c3b8411f80ee047c3d5441b807e12d473c411f810e09dc03380770f521fd487b86450e8a19341d4881b1126047c3c9841308a50a461d082f505210c3601d80630fa609dc3d487ab10021fd43e590f70e8a0ea43d2830d010e19fc30e90850a3e1a0c76c87190232106c3c8451f9da63ca438c81190a3e0502148c1af0e5a072439385610466464c1484e278466464c39583db06fa3a12148c38907160f741be83db0e4e1cb40e481af0ac601c42b084e7037607140c5872b04663a1406b833106aa101c71382911a9e3b3c77881191c621f4c13585e70f5207bc2c887df03b538c6780860508ee3bfa148c72d0e4e15842b182f303163ac414842f380e2139c3908035084a3aac13085ff20ba02c2148c7270e5a158c2b084e70e56015c17988050f5a38c475586051d8635341488d4a9c6338c425386989d871f4c77b84771df10bce17b82f304ee3b92758c7270e5a158c2b084e703161c8433f8e311d56098430285ff0ee214dc04384b50d661aac058803700ae3ac43418d611df63b6478f80630fa609dc08c84170f261eaa758cf2b1e523bac7938f1906161bf42908ac29d5709ac10691609c6301c42129085006a174c055826a9c4f342c71b8e291c4e1f4c13b87a910020bdc33f86831c6242142cf85d3042a09aa742c2332472039c71b8e619c52024434f8e3112d31a0c4b483eb12850bd639681c90e4e06bc2b085c90ac606ec0e2818b04660e8406580d101d2043c080810d081a1dcc2ef878507b60f741c583891d62398417a8e051c52342c7198e3706664b6c37e84cb0f5220ec363867f0d06421471842f5889601c4742804105ea3bfc6ad8f2d1daa0ccc18781f7012a11c43d98f1b10021074969803500be3bb217ac2f51e0211dc6a742f580820ccc1878eab05ea201440487ad0f7601dc04a81f71a8d3aae187867f210a3aac6b086831ab13aae02080770f561ed44444e859cf639f423b8d289cc3398488380831d0a3aa47458ecd06660c3c111811b02ee43643e884d122024b747614e8581063b1c7428eab0446046c19c8f5e9d8f020c199830f1d8e3a3423b8d2a9d8f088c08d817721b21f4426584c522023b1c96ec2f50cfe4212883ce0f1c46381c70e80870666088c08d8f5f89964362730c1171ebe441c7308e5f1c760ce4265808504464362883c117010e0ccc883822302ee436483b87af25b634842658d26a5b700ec03b5107866634347228e49007601dc37e84cb0f5220ec36390df8cfe1a0c8428e429ebf3d7c86f92d91ad235dc199830f0dfa441c8aed2d305e2359413b82d11acd436603290d8a1bf010408b8dbd22ba35d27afc041022e437c23d8f5f1fba45760fb8223061e075c8ae8094a1bf010408b80770f521ec43e7879d02ee030c11184771ec93fbe1878fd984ee0bc27b2cf651e961bf418783629d633ac496e806325b63fbc7848fd91cca3fac7a884cb067e045c04381f70446437a96ecd6b1a2e371c6a88dcb1b6602140fb811904460194265833f21bd4b6e23b8e631e0e3d3c96cc11703ee4b5e111912d0fc6075a96ac05f00694b4e13a831105e13ac66998eb108ee3aba968c1c506fa226c1ec52cf8c521d5c39752cd81a603443c286f0a55b029c195480386660d8440182f085e70ccc13a830b05e53a0627092ac9cf739fc74085431cf5439e10e90e702f14b2e2f98865108e1164294477d8d7a187481988790efa4b2634383f705da0f82963c8591172215c43f86b90d0a1c3c3bb52c58b8e02bc10b52c38bea4b0643488b8a57f0a7c1cc52bd82a60f441cd52bb8b7a1dc295cc5bd0a694ade39d910c82df144c2d6416982de006c0b452b58d721de2959c35108194ac639891eea55f1a843b852ad884a114a955c6b10ee14aa6354870ca54f170c94452a58b9617d2951c5b70a1a14da950c37d07cd4a7e4238522a53b1ccc3b8529b855a0e7294cc37d073949860579260a52f16e4057929583ca0852946c5b90e76188424885ab251a1a5a949c4410a754a460c1928f8eb2159a946c6b50b921dda945c87f0d154a262858536a50f110432052858eb2) (q (ReplayFast.packedGroup 6 0x150c1864d2588f23d3a186c47908ce3d6a17ac3a10e4e047c186409b87421cb4393811f06fa0f641c591790f760f74365823301360bd4686810112070bcc13647bb846604341a5826d081a16142eb8560886b034413642f5810a1b2c393823307b60df417a826d04d203a4087810103de342c68b8d151a4201941118d310666438c06484c9099634948c98d268137047c39383a1061a0e8408f84350d961c9c396823304da09a406580cd01d204340f783db06fa0e2c1c483d922f21eec481809b1aa23704698804521c6076e3dc8096813703a418783330136076c17892d30f6609dc3ef8d311a960b446a649038196033407481ef0f76240c01b805f012e1ecc40087df1a6235446a5833325a534c6111811b03ad240e06580cd07420f640ea8093006a10742b1858102d6147a3ddcd4f1b66088c08d81d721c61ee404d809706120c5401b8041008a363c01a82b11a6236dc21f816a83b703a406680cb100e202487187bb012a00dc0018041008a00d40ed81d70b22088c1138d291aaa357c0b5841d0b0241f221ac4350d9708cc08392d104da16141be83d8886b10d4119826d04d203a408681ef07b60f746b48d6b061e0ccc04d910322b910d6393830d86fa0bd61ec82f38b0a1d8208fc72b0e4e1cb411983a1038a07240dd81af0ac2158c273807105ea464c1ee8805023e024c21a879105e60c346b98d2b1ad235dc020833f0d0638c41aa834b1ace35ac13b80ef061e44bc04c430d831607140e481bb035e1cb439385610ac60bd41d0823323260f7408f8093086a1cac2738071100a1e4417986cb0466139c03888050742464c18692d91a790c3696c8223023605dc3e8883d220234c46a2833f0d06134418646cb8466139c03888051ab235746948d611a9e351c020811903ee0cfc34184d10c9a356c82387730d96025c04e80ef0622354416d8d4a8d971edc3d987cd1076050436585210c8a41346aa464d89a21a0c19f80f1012e1ecc400882d061b121400982f685e71c9c39681c9035e158c1d0856105ea06ec08f844b0b92062c01c80eb05e6193418680770f561ed40758039012e07dc23b8e7a8e33242420dc3eb12050c3611982f50e5a072439381af0ac20e842b183dd023e06ec049843505e6193471380eb00720e84119919309ce01c440281af037607240c5837707ee0cc41aa834b061a39dc779841b1df90c360c5830d0e3247ca186ce7d1dfe3bdc0fb830c8e3303ac01c818b03de1c648c587b68e3303ac01c8095061e0a4477f464d8e561c9c39681c9035e158c11985612326139c038880503760f7404984350f22062c32681af07ba3b5a179c11f01d600e404982330e4e1cb40e481af0ac61584273807105ea20141d083dd2326062c17987191c620cc41a580770f621e7423b8f651ea138c60dd872d03921c9c0d7856104660f74713c40d0bae147c13547198742062c0e481bb0e5a1c9c0d785610ac60bd408f82f30e5608cc8c984e700e220141ee8093086a1e44326c64d0e3125a688a80948e3308cc8c9826b23e6175c7ae8f491ec61034341835506963d0c8a58f4e8c9b024c0dd851f8b8e085221ac23308690bce01c80eb238d0a46075803923e607bc04b411f84661c9c39681c9035e158c2b084e700e20bd440283a107ba464c0dd81c50316047c14880850446046c0bb87d10fc20bcc91c833103ba16444b4864d1c6e147c71380f521b2134438c8ecc9c4f01c411984e724720d2c38c8eae8a3f062c038823309ce48e41988e37069605dc83b87af0fae434428f87d31c4e38c47f584711fc538de07b84c521b138c620e80710466139c91c834b0662201438c8fd723ba43da28fc03b00e208cc273923906960d54198818b02ee43a403291930a3e3ed426890f901ee1c647d9451f82ee41dc3d7851e8c9b25a4393872d039206bc2b183a104661584273807105ea2014148811f0446046c0c581770fa21f840ee8591037607141ee82f30e5608cc8c984e700e220143c8923906960d54198808b0316046c111817720ee1ebc04284070c9a411c71b80f521b23b143e98e311fa138de7ce8fe901ee449a718c7d31f9125a61d082330e5a072439381af0ac2464c2b184e700e20bd4402872b0522047c111811b031605dc3e887e103ba16443c881bb038a0f74179923906960d5419887d710be440487489691b8a36ec6d48277080e0bc4326830b1b2d25a6038823309ce48e41a583550662088c0428065100a0e848c981c512d236846d98dcb04ee380634182f692d301c411984e724720d541988805232607144b490f901fa389c6d58dbd1c021a0c8ea4e2780e208cc2739239080e411a4b4c2332326134426287191c01224e02491b4900b023c1a880e685e7062c08d8223010a0bcc0f792d68f2342143a2c6a50d31147e07a807685e708cc8c9826b23e6175c206833106aa0d2c1798e651cc611dc68b42f382ee41dc3d782f31a4e348407e8f5e85e748cc88387d31cb611dc72c4291823e08cc39681c90e4e06bc2b082f50ac601c427381bb038a062c179835524720a42179c3db074208cc1ee919300e2139c0c582f3086a1d141a58290886b174c13585bb04290bce1c4838b07b608cc1ee919300e2139c390808b2472147c198834b080e1934179803700b21e4421a88930ee110d60328d2b1ad2359c6b78d65022e) (ReplayFast.packedGroup 6 0x1d1c3b14fd791b619dc46a4fd180e201bc7e4c61f0cc93ed67fc845b1fe50fee10f83fa9f67434c0bc4f9b866a22b27c5c7290e5a0a2a7b7c38307c53d961398f6386860aea7afc27f08a53d7627484529eb73db42308f6e9ea304640fb81d89e9f0ce407790f89e9b41040584f4b8b2607721ffc22d068a0ffa6a5c3331a953d2611190729e8f019411587c49e8b040410080b09e871454216872e9e830334065841f00ba00d279ec33b057d3cee114817a9e7316e424492269da3088c08d81f1031a46ca739c73720b90ede2eb90f5240a15fc7618e731da2183486b83b70a161cd42ae8535209a19443974f3789fe3cae92c8f049e533ca479589ab02762942795c137027a27aa794c9cb145604e458a4f27917e233409e88c49e3f1b5478cc74f0f0d3c2e2858f078eb21cba782c5c10c213c0e28985ab1d02159a780c23310091c562e58f010e2a1c4434290cf0eed3c062e592c71ded3bfe24884be9df71d642ae4ef98702053c1ce4ef78b961652779c6b70c3a1a12778c6b3015e0caa776cda31f723bae22d8fba9dcb3ebc7de86831f893b66048808b005a00648e484b89daf036406b8091011e1c8c3a487471d8d207e3a7881e91ff253409e88fe9cbb0c5472e4ed58e961d8a769c5850ed13ac62df8eb09da3142c2eb87510ac139d63508e749123224442685229d9f171c25e4ec78d3a1a7c35086f29d631aac7584ec585460c9a761c5bd0afe4a22758c091011613f425e4eab8e7e4432497c56f11df142429248cf812202342db8eaa9183230447788c7027a233a477c139026e24ba460c8c111ce04ec4774ead811600a400c808d21ca083a755c50d0b613a163b782129d070f5c3b44e798d5a0caa73bc091011a144c2ef85b29ceb024404791f88f4b0a7c19643a98e7e0ea43ae87a5114d39ce2eb860e9ce3172c2cb4e6f812202348af4e6583ee3942143c28705121cba731c72f05120f9a730c08706661f1272fc4d10832193c2264e5b892a39662dc816e9cab022426787bc9c930d0411690f89c8b03bc07c8d0e82af055c1cf4e438bd6173a71ece3d0bd617c47c64e3da03617bc7c54bdd8e821de2571c10d0fcb08cc073477d821a08d407347138e2608cc13682650fca1df48d0823307b20df420680d701ba0d541a5835107ce07fc0f0839d054a0a6414f82a7006a2f745718e3b8d561c1a5d5c3ed17552b8e57186730cf219ec6024e3797520fb456b4e3197860fb45744aeb95b60fb45d64ae395d62edc1f68ae297bb1d54314866095d719c43368c0e959f0fb4573477d87b234941be873704660fdc2e485d30bae1814301840d01ae03741a583510e160f9c0ea81ff03c20e748bc828d054a0a6414f82a7006a145421485630e461ce43aa8acf0efa2f745ed867117c51df63be85710ce61d7457588af915e2272575cc090cee306a3becaeb0efa301c33b8c1895d72b941f68bbc8efb2bac30e877d0d7a1dec43788b310a621ec342847f085e10c431b8be91aef14242cb4acf8d3e11fc6bb8acf1c622bae57583ed178938c63bd88b310a648f43ddc7bb17312b3e2b8875d113e22744299033247a1dec5cd83ed159d35de6bb8bdd97ba15f44f6866d13d535de56283ed17192f763ae889d20661dec5ee866d17ad10a628a855508521cba28fc06d0a3d1f96119826504da1c4c1ec8d250fc93586289926a9a4b17042bf850b247d1f96119871307b20df4132826d0b821cdc3b886ab0fc92b3630d86368fcb08cc1ac840d0ea2170439b877123262b3435886a3054e0dd43f2839d120607fc0dc86e907ce409c1724acd8b8208cc1ac840d0ea21cdc3b891930d4a1acc8f887e51206139426f86e9159a0f9c8469027073a06e41724acd8e6e07fc100839d0972017c8eb4903900a039c04683e68fcb01b4037807101be159c37787290cc91eee1f68acc8e2708cc365c26d05e71d2c17946bf9c3e065c702451f80e215921d5c4e90f0d0e9608781011c390bd61d287130755047e2a184290f0e1944229409b84660e84393811f06fa0f6404d82f50a3e240a326c30b05e1147e04280630e5a1c9c1be83d9071645e43dd838907ba0f6c365872b04660344074810f020210346bb8d610a3e464c2eb85df04d207bc3268f071f663fb47eb8223023634c419d82770fc6438c06487e50ff21afc87b464d8c9a046c69892d71a4a438c0cb87b91c62150c7328e338072025a718c5630b020b9418684611d59193677e8e2b1e1600e43268f050f2211847814e278b26120a6bbc40d0e4e1cb416687611aee159c32d87869aef1cac39391930a86197a6b0c3d9046603442068101021e03a48bc8d772326175c13481ef08f235841118e269ac33bdc7198eff066a35826a5c30f1a95389e031811b1a624b5c69290e3032e1ee471380391c61389e69887e30ff2438c08d80851cde396472f8e2704ee43dc06486bf0fc938c604a830f062a3f747548f9b0b020c32713c333066a3952692c1191a4935de1ec810122f21eec28fc5610b0a160413482e5061a147a692c18f25ad0c3602d816a85eb026c1d0872d0e4e047c1be83d9071645e43dd838907ba0f6c11982f504da09a406880e9021e04040f7840d061a159c3c38d3d1a4a35dc23c8f429aef11e419a8e451e92358601c830f04ee352e04a910305e135163da80969a7b196c166430d8ec2)))) (q (q (ReplayFast.packedGroup 6 0x14c6462815b0a61258e35a807100de191c33188d704a2258a298c4f50cce36347fd8dd5118a01ac6cc91b30b1e14c44a48d29243146c622c8dea9b3301ac0118dfd188a3664694839723620c327fdcdd50cce13d446280df019a01bc03581c31bfa380c6d6850508b2192c6f384971bf23fec4ca92cb130e11044b84dd580d6199c27a8dd500de368c013801708b2192c6e6853308923b44919d2cb12e13fae46e875d0ce61ce446b86791fd536363338d8ca277187c31e4d8d9b1a34a4146806f00d60b9c462913b244f070c2c787351a6d261e3398679130d44ee035913b0ee2118c622513b8046005c2e185c722763f8a8afc7290e46158a7f1c023002e05ac0b38e678e6e41026c6c07100d6420c03584f51ba623148d9894988b2379247ec3412261056e2bb856b0af225cc46e815b02aa25241f988fc8ccf199c73384f500e2119c23d84731b1a33ec8088fe3203d363646280712366070c677900f1b1a163a89dc3d102d940068d8858e8ccf119c3334ffb8832133406f80db0c8a41cc2f385911feb44ec226466789ea01c475e8c751a5211cc7f68eb88cc7199c39186629eef036c066915e9ccf01c473384671d65399e7338ff5037a3dda7fac4f500e2489c6728ffb2002116c6948fed1fe9489e03884f508ca11c47fc8cdf1fe23f8e6948fec9eef231403892269ccf23140368e67031615e47f1845b2466163c2998f0d03263dda919cf1303263df2913c58f0a663c3e23984671fe1399e27a846700e201b47fc8f0f1ef203cc9138f530236223483b87af00ee00e401f8e67095a3fc2913cd2900e2337c8ad80df019a1414038806f19be01ac2dc91f9a3ee0ba227ac07100d6117c27a8f3388f2373a464c1fb119139067208f3303ee3932720c1fb03e2390227ac47909e947c60c98f86a3ab01c40368edf031e3a4a8e8c03b022e4496892888ca38f142c2e192929da31d547e848bd8e761dda27ac45f118a01c403584f50ad215dc2b585790be225cc46e8d850b8606ec94444f589e6117c03580711be622f427784f51be2471c0c581c3039234ec6c2806b00e201b46ab821d022e01bc6d380df01b643641a1833b068237d46dc8ddd0f0a179c2c883df1da235c245ec06b00e230fc0448085117a37b46b886ab0b4e456a8e3c07108be01ac06d80cd238e47261368d84a38f2314038845f00d637c42c7806d1aae11ac6f091b31a76063446e8679088223528dfc6b3015e13028dac2731f3546ce0e185330b1d41ce3a79072a2bf0724136513ba276120a8aec4190905436e11190daa2b7036c011904103d9452e2848523108a21448bb8596931b1cb42b349558ea2255248fc91f12920a3c4c6512f87462042883d1031a5a34240f98d2aa207440c68781f71ac5440e0fd81f11a19005600a88370899232604b91d10281231644d88c9118a160406d80cd031609b4011801708f2433486f818d21ca05ac1e990f180e201ac22f8dcea1cb01c4035845f1a75253e1e6894ea1bf01c4036806b08be355a866c07100d6117c6c248c59daa0f5c462507d8d5218ea80dc5b925053f5e0388fd708c211b475c4fd780e201ac69d84551a713da6230846d1fe13d6e09d8528856f449c3d482b70f7923263a588c90ec13bbe7778d9903263da24aac07100da142c2b1493b9baa06546a948c9919224ec4aa4f27a19a0afa47bd04111ed3c466ad818d1a7d24ee06f80db0bce151439887630b721dc406e86ab019a1acc1ba806f00d60f4c49d82e49cf7063c78849558b0225526c6cd291a6f14c43b84d2981be0334355850492ab1d2c3b18955031601ac39880df019a008c00b8d371b1a37fc694850523ce059a6c6c18b0046005c73d89591b1939ee038806d08ce3c926c6c18f03263a62694c06d00d6357c6948d8c9a6f062c06d80cd04d934a60c68d4292b30f4c0b549558b1223124a8c9510ef523164628ed492a343c445c494f8e9a1d8a462c3d3118923262c48fdd07a62324462493b802e009435786b3056124ce2dd81e5042123264aa88c91fba0f343a383d30b1201c4037806b0046005c4a78d2904a224cc73d858102d6256469b8951027624ec6a187850ccd39ee037806d00d6008c00b8d4d031a34bc2c0816a9a533f744aa88c907a61624037806b0046005c4938d2912c616040b58959203634de038806b0046005c0b589590276192c69d4d299fba0f4c3a38927079a25544a788c90b1201c4037806b0046005c333858102d6256409d8d431a5e1e144a8c06d00d6008c00b816b12b204ec69483a31a6d253e4a88251129d255646480db0b1203343a38fdd04da0f3406f807100de01ac6bc8d891b0a192c73d895520e6141273dc7470b123f7406d80cd04da23240358d8d00e236140378d790c9601b46a483d3074636043c28667127523260118589002e3f741e9858102d6036c066874704da15a40368fd712763c9c73d88c591920fac4624e7b832606642338e7a9e4f3d6c011801702d601c4036846708e63b7c7498f87031e3c9c25684a9042d3d6e038806f1eb6192c7c74fd781be03340368027002e3f4483984490a0a3f5c83e90cf8326066473e507d88e63e2249dc96307d624ea839c07100de1b54333501b827634ba7f6c4a90ee13fae7e888d49fd30e0c1e34959919a25bc12889589fc701c4036806b1e1e373c0c98f789fbb) (ReplayFast.packedGroup 6 0x1414038806f00da01ac26984591a7236946aa81c3037608ac3258d8324d6370438086632362258c4c0526b8c960cd407c923b089a00340098f9a9a6b070c69a523f9a86163a91cc58b037a3f5e038806b1fad48ce0de858b244f01c4035920b9292482c6f050018ace1c9c1f149558b1606f480f807100d625548008de11b0a182c905c46b1bdd400603584591b06182c4a449558b1606f4038806b12aa3f5e6e68dce92ab40042c581bd203e056c87b8fd712aa01c40358de1244e347402280ed044209142e4920b0c21489e12285c92302184290cd1811a39482e3b880dd00e201ac03080250d661a9424d83071bda36e4267833b205647c618783111b860b6c6ca4955a03e15fc0de858b00d6255422c8d3892ab40040de901f02b617240118017038605ac1cb864b07a635b431f8955231301c403787550cc93f5e01180170c0e16f42e08fd70386059a882c06d00d6355422a8d5a9293117c4a44fd780d63f5c69f50f780d6008c00b87370e6a30a40e1816aa1cb01b4035900f88b23552800c58b037a01c4037806b1b4e11646d2458b88e6162a7fbc5c70a753f8e1d1888a9d731ea403b4099862a0262759c60b1a51162e23381bd00e2162c69bc479201d162e03881bd08ce3fc480f8eb90b1634a403881c319de34d669b8fe28b1701c40de84671fe2407c75c81c300da3c5c01180170c163e1c0c988db11ba162c4ac48db8ce619ec33c88d711b623544bbc6a90f43187c31d41bb83761dc2298c52f12ed06f60de901f0a621e8469a846700d6375c7d38d3e8f43117c69a44f78f4213da69ac07100d634d47598ebd1f4b11e469d4f698f8e3d4e43085cc9d6b09cc15c4eb3837a14c480f4d6d80e201b439487230acd34d62548d6c8a63070c7b441bd9bae06f42988d349adb12ac4bb4d35a03e01c40358d6d0a6634d475984611d6935b60de900092ef375c3b841bd9bae407c0ad80710ede14bc2df84a90b72127c8ad8d6d08ce3acc7fc8ff71ea63e942c981bd12ee17bc7bc4d6d80d61dbc2978dd70b72456c24f84a90b7e374c69a8dd11ada3e942c981bd12ee17bc6bf47a38e4e159a105c7a30a4506ee06d80cd041606ec133501f82b6172428f501381ea0cd4808c7bd21b21ea400180769f5701ac7d4cc450ee125fe038806b08ce420a2c6c47308f640420adc58d08ce056a2fec2771159056e0ad858d00e226544bf815b0b1a3ea403885fd1f5633ec239853120213ff63248f649ff70cec87b4fb58bfa14c27d5c47b0b193ea6038902319fa11c423b901320423e9e25485308b1b056c038806b0b1a420a7d2c027002e407a7c8c6ad0ee116360ad807100d616347c88ebf9d7e37c27c8c58d00e201ac7bfc46308de3782760cc4508c630fa2c6c97f02b616342558dd720a5380e3a387609baf009c00b87350e6611222c6c07100d6380c6f9845d08ae37fc6f484a900d601c46f98e0308ae37a422e8dff188e14c6255877082b725fc298807100d6009c00b815b0b1a18046eb8df3038611647604f698a663da2760d1891bd11636298815b1d8216327bdcf8d0ee13da67f185331f193b060358027002e117c22c8de521ca374a2c6c15b0a6201c40358027002e37bc6e781c308d646246f0415b92fe14c40ad858d0afe3b02792c49b0ee13b0622d846d086201c40368ec10c02182c3038ffd1e4a3e4467e81c3032623343b884390d5e2352760c07100da008c00b8fb520423c840e1860302d6059c7c7839703de03cc0c9821d1ff63ea22c6c97f0a62056c0388027002e3dfc30085fb1d82070c2c68f6908923e3494e4ec192fe056c2988f7f0c0201c401380171d8246247b4cf691fe53b06298897f02b63dfc30086031ef617ec760857f01e601c40368023002e05ac0b38737072e07bc3b88f8d1f4e118478b8fab1f493e9e079806d1e363e9c7d5c21d1ff53e3601380170d5e11227bdc071004e005c7c690e51ef611847bc4f8d9f0e11847c44f7f804e005c7d5910508c23e347bf91898a66407e80f84489eff070c0de8f7e9f1b40643058f8ca20b01c4013801720263ff4872c5330892070c80fc6af1fc53eae760807100da008c00b80f308ce404c7fe8f250a66070c10e816b02ce0e5c0f78ffb1f554006013801722fa11227fdd105224d3b060138023002e062c76085330892059c7f4c7330d5e4102760c07100da3b0423090131e2e180c8f84ec19d82406478d860303263e22760c6010c163c740c98f8c9b9b11646e64ebf88b2379a6eac7591fd125fe0ad897e9b33170c905499588f211ec80f45318a6201c40358d3b132a11e475e4d8d908e14a24cac15b0a6226526a1c5c30a1614ea4cac06b00e234ec760847b1d7e18044bfc8c5130a19cc4bf453188ce14c2333d189224d14c629882f3118914c6035806f1a5e350c0ad85310cce2614325897f8cf22604768897e8ccf01b403586670b0e0732298c46300d635044ca86010a6126560358d41132a14c2333c6030c0a350422e8d3e8a63439469f415b80d617a427a8667118a056c2988d3f1a8226540358d4100de34bc6a180711a76009c00b85830a8a11643258d3908923f4491949959a5201ac614900092ab261c4ca453182b617a4462866709ea01c403585311bde373c69492271be1056e2f488c501be036c038806d0ad215dc2b589730aca25542f3815b2545)) (q (ReplayFast.packedGroup 6 0x12cc8d3479580d626043ca90f11ba51e560358981012a3734035898100de30e406f80cd0952324c8fc8504856b01040418117043a081c07687b70f6643a43ca87bd056a05d2649c15b00d626042568d19008201b46a98117192635fc735c21d040e38be89687b69927182c28f498188ce02523e9c21d0523045c0bb4141845605da04ac071012a0504787809500e2050466f84791f4e3fe20a0c141012a01c47358981052211ec7f342919302324c0a0815b012a1f4c148431386260a4a3e9c0711c5d0a467918071132a39b424b847b031e03d406d807100de01847e6901d066a1f4c3d487ab0f6a0a447ab90229cdb11ec7364f5784563952791c07100da11ec79149819926375c0ad809502823acc4c04f1787da0d8a4c0ce6b00e201bc4c0818f022e3ddc30184791f963f9481087d3045646aa4c0c07100da2602649c141012a01c4649858d1d6634da28fc6050a3d3ace06d80cd03923acc305904104cd39ae78b8c931cd534de2398d369e2f037406686ab0d660dd276fc2db0c7939ae3b88e4d81b603342e391209c5f2654256858c992701c46eb84f0828302540ad807102823de47178f73192601c47354c9380e200ec72680eb1dbe324c3db8096992701c472680eb026a47546494edf80e23934075806d1dbe01bc7b6813523aa00ec7208f171f0208a447e4f1780e20f7c7b88f1706220b6c7b34f1780de01c47b68277067603ac89582f09c5f056c038806d02823b7c08b806f1eda04d404a91d50fa60cd43d488010f9e47947c08e2f1e2e393472083df1fde3dc278bc15b012a05040388e2f03de04d48ea806f1eda1f4c3d8879d066a03d4066801701620c241f783609cd711e42398f8f095a3e1a717c071026a47540378f6d0fa61eac3da80f5007611e47c78e2f08e63e1a717c071095a025c726498188f23c820a0c981028113d62f484f48283050404a815b00da01c4790811703323216079803b2249260623c809491eb16e425e48f389ea23ca0a0c141043a02540ad806d00e20664079803b08e63c5c03b84ad0f5638bc3da8206828302540ad819901e600ec06d807100460504694898111ea1dc42e385b9095207b472084731909324e01d918a990b01c40368e6b1e2e3d5c8c6820691eb04d4038806d0e661db46eb8c8519de316c10b811703f6232421c88f4930334a403884ad095e1dc4278c47319dd050604a815b033203cc01d84f1028122ee303918089e3462c3f641418bd202540ad819901e6095406d81ef004601c40ad8095028239040f685b503f613c425584731cd513c60388c5b0ee105060f881ef00e2036c01185bf095a05040f684f119de4602278c49d0b7e01c423884f10e3e33ec30085aa89e316fc8c0414180e2324c8c0409580e201ac0ad806d187e373c6ab8117012a37c40a08d85031a08740bb90e90fda13c445d8def0c0e260407692189303181c2f4806b00e201b46ab821d031a30fc12a81fb243122ee2f4806b00e201b46ab821d022e06340bb90e90fda30fc066801701f609540f781fb1a3a40f405844f180d601c40368d5702b6373c0a08d85043a045c0c6817721d21fb43eb879d20ee1f444c08def01f613d412a81ef03f613c468e44f58bde13d2278c0fb00d601c40368d57043a045c0c681770fae1e7483b806f1b4e0334030801701620c247ec8db91ef60c6c27984f11b8622ec19a80c89fb301ac038806d1aae087408b818d02ee1f44880806f1b4e0cec7ec498180d601c46c280df019a34a428286f71302407c02080491a3a12b46f0501f8f6a01ac038806d1aae045c0378da700c2081c68e84ad1bc212747bd8ded1b72105c4b94f7b819a005c058830900de01c40358da70636370c19a80f906c5081e0fd820693031f2c3da806b00e201b46ab8d85031a045c0378da7026a03740308017004a07bc96284b51a3a12b424e8de11bda012420b813f12e602243cc838d1b7209cc1838d9523fa0ac24b9c08704ee1e4a25ac041040f03b404b414180e201ac04a8df102823dda0ddc59f23dd0506038806b012a37c430581410b8215fc0358071187e26020a0c1c901b60334132409580d601c406d80cd012a14742b585211bc206ec10391210281081e035807100da355c0c88569026a036c01181cd096a234c6b885650ba607b20a0cf8d028106ee04a851d00e201ac2908de11f1a171c0a0c06b00e206ea04ac06b00e201b46ab81910ad204d406d802312e6025468e81411ae207b41038201039a4a24466414180d601c40368d57032204d44b980951a3a30fc0668017028202c4359877100e201ac25784b31bde11a46f044b580d601c40368d57032215a409a8d85039a07c445f414180d601c40368d570322045c11181770fa21f2c04a8d1d0ad204d40f781410092378425a81cd119a171494444b5896a01ac0388c3f241d0256035807100da355c08b80951ae2088c8c78d38812b0104035807100da355c08b806f1b4e036c01181ed03de05043e487cd0f9e1edc8f281771bba02d41ef809523e236e24b9c56900e201b495185650b92174c462896f92de15dc4b94d39808207dc0a04d358f9a1f8a4c0cf7b244d258e2df91ee92ab07ec8ed458b808203b446441bd8e5214ea0ddcc3f0ee1056e038806b02b6407c0de858b12aa48cc694923921ee06ec69a8d3a837743dc69480df019a) (q (ReplayFast.packedGroup 6 0x1fce3aa865e8ddb09e416646eb8dd60394376479585fe0ca23afd11d03b90ad602c80b082b7021408d822321b9050e0248142812b014c03f40618c9e3d8a00bc15b012a005c030846700da01ac09a8c2b1aba117422b8d5b1aaa12ac81d896e80c301b403580170f2a025403084671856352475990df1ab5018604a846702b6005c036806b00c2342c0fd80411856091415a8135040e1ecc3ef853111e6356c694875f0b72456c6a381190436075a3afc06b00da30ac3b845318b8e085a030c06b002e01b461580950a62324c030453180d601b4256900e856b005c04a815b056a14c422d875f0076181c300860b0bd201b43b888bb09563b7478e8e2d01e6066411089548ebf01b46eb8c828a630ad4036806b002e025461592210956439215ac017012a056c09a80611b9a005c04a82b500c1147e3db87f305250186036910508b6118478d40179302005c030851f02b61e5404a806b0a6206343af88bf0c1636b245fc017244d1d7e09a923f00d61cc42c088c5129217242768d291ada46243af4531802e018428f809502b614c4466858f118a22fc2e48d6c919b04d46a148c98b8614ea45fc06b1292462469488d70c7619b446a453180c2147c298858511b914c6030801711b512d63578733207512ce08b803b01e6470a105c5090a45005e25a851f0f2a02540ad820b0966063c00b813500d614c42558d891d863dda298c18f0a62005e6eb8027002e11247c68ed10ebf01bc035875f0c9636ac7598d788ebf25c409c88f68967147c25985810f2a147c259875f041612d421880610ad201c403688cd0b0a234c46285c90ace141c291884710ca17e2259c0610966147c6eb858f1f1a40ea259c061041612d428f85691192234c7f589851149082e030851f02b604d40c6820b0bd212cc2c788dd238e19e446a44b3841617a40ad818d048a375c030851f0f2a01c4036875f118a17242c085671f1a144c8ad87710966321445f420b82b60634030851f11a616140ad818d00c2234c10e84310a3e15a408b8095004e005c46e88c9089223340bb87d910c225cc46f875d09a6082c2e649738e721cf47e888d691bf018428f815b031a237446488cd086215a404a807100de1d7444f889d108e40cc4b988df0eee1ad4331864711ad25ce038806d0ea2175c2b385070a4523260ad81351d851e9e3d3877689eb01044aa44b588be025215acdd72075018604a815b0f2a147c4c082b5096a117c0e4818b00d6343c0308d1b1b1101866878dd7086207240c584a91b4a01042b4811700de01ac0308d791b5203b446440618082024c08b806b1a3635f46c38e45066a133420c8d53044608a46b18d8100c220bc27a406180d601844b983df1af5354e0308d1b0082024c041811700d620446c983a30f6a25cc6c080971af60f7c8814d1b8082045c7354d0f8392062c08b806f00d6354c2568d1f1a1e344c04484cd1b82346c68b4dc18952375c6d2d1f71c8d354e0e4818b022e01bc0358df71b5636242668419043a05dc3ec883709eb192c22644b58a3e0ad424b89810f2a07240c5815b022e01ac2518d5309ea362410e84b489eb056c02089810a3e1e540e4818b01e2433410e84f512a9354e4c0809500d6117c6904d1b866a25fa4c3c5a703d90ad64c0851f0f2a07240c5815b022e02540358987056a37e410e849d08b2346c25ac1fb1c5e12d2698c07100da1c0e38f871b0acd0ad604a851f1302261c78787030f2a07240c5815b022e01bc0358061056a34c426684591b4a360c6e08ddb066a087407c912e9a6301ac22c8de2856b025428f89810f2a07240c5815b022e01bc0358061056a361c6d48de3043a10540248d930fc225cc6dd83df1ae607c4698497f843a25fa15ac095083213343ca851f1302261c78787030392062c0ad8d5308b201bc03580611b4a360c15a8d1a9aa7133408b806f00d639b430088bb188e30bc6198c370456354a736cd29095e01ac73687709e1f3c3c044806b095e12742588c410ee13c3e044808300d6309c68f8f0d89323c926c9c7d102ed20963eb83fb904a0fea4c3c981244d247e17888091cc11c0e4c0851f0f2a0254913806b1cda391c380806f00e2198c38183d706de0b6c1e8864300d611644c3891f1b25391e06f80cd0a0a391c73dc60720b939b622c8c3c9c8f037406683749bf301ac6d6c4591b05232610388c9099a10643db87b321d21f7c41681412296120a642c15b022e3212105c509041534660fd81f11c8d147e4c0851e930b21a42fc451f8a3e118c04a496f80e201b42b292a70b9223144b7856b0ae2261245fc13500d6440c10788be8a3f056c08b809500d6346428f8d8b043a36b426384cd1bfa05dc6fc87d1092e1ed46f38049040e12746914dad9a3201ac0ad851f1b1601bc6d6809500c239b422c8de7092e12b46fc8d2308320ad2736c06b02b604d403681cd1b1637f427a88d31c9b16fc30a4d53866a25fe07c90d88a3f02544bf806b0a3e39346948fa8905721a44154d1980d602540ad80db019a062c0c68d8b1a32379c22a8dfd0a3e09b268cc06b02b606346c5818b01b6033413685bf02b604d47d592891f191e560ad879500d602540368d191aa6320422d84611e1a3e9c73d4d1982b61e540c78fd700d61e540ad818f18723e9c68c8dd29b9b3b0c7c64d198f2a056c0c790f09927) (ReplayFast.packedGroup 6 0x11fc2728781092a44ac215842d083e029c7c2876d09820444197828d07e60fac4388a40a25b3f9433b867b167d44ae24a8027100944968728fd8a2430fdc0ea83e2a23b145c0908566a227187c87b4f4f8be2090c39881f508fe1dc42df8f4ea1bf49c484c4f4fa1be23a25c4c3eb171123a67a788e8a20b1d0435d8776a1e32c6c38a8b12a177186c34583f3110242ec53050dfa1e23ea47ec8fe521be1c54881c3ef160143de3a4865ea1e33eac87283f307d628f438a8a46a1cf0b841974bdf87e60fac5234a7f94fe04f45ef50e587e60fac52550df944e1c5451850dd949a296c38a8a56a19b0fcc52a5079827a04ec4d942438e621d1c3c384e5092a10ac216824283eb41e40fa50bb90b242662848ef6a12f00d4847c38b2107145c397507989ca13ec815c36f0e11408e5938b31169a2d3c284856d1dee42642915021a4ba482280fc517030a4a3a512c13d027626922fbc05f089107d61b781f484871d1c7c241f58be2125420f842d0c7617c424a85f70856009c8428091048607d474c8a249f0b1cbc1ed878a944b0be451280e683eb0c7c8418e9903ea0fac84741f5a04240f48418f8508fe0bb404882f9092a009c073903d0062007c0b6900120f207d2800c4091f193e1658c8b27145e2c245988b3b169a1424127856d0e1a13b42fc886508724a7a74cc5010e19090e2f884950bee10ac01382f9210a024419780a701ce090c512cf0104624002121c47f0be21254013841f0062007c0b685f721060cbc24e84a501220be405380e7203e090c2048403144a3d3c1f58f8506f20fcc51b4a2585da23a40fa90bb07de289c5198a3514422894493c9270a1240bc84b8ef684870bb41f18f6f1f1a090c1bb81711d323d3c1f58f859f563dc41f98a3d1492292c52085090e76186c84a8ef69d332bdc0fa8e991f520fbc4938a249d33408c30d868b07de21f45199257144107d65808a2316062c3c81585cb03ea07e474c4af7964e28bc5848b3115ee3e145a7501f8c221dc4780901ea1770fbc514502396822cfc57983f9075117de1b785f120460cbc2fb82a307d6420c847c3f3149219e45205083a04246f22fbc49507be075420f842d05da11fc2fb870d093246f431d902b20f30fbc519867914553e162e5824f07f23e12815d02b15fd17de81e8495083e11fc58c8b27145e2c24598923d10a621942fb503d89fa48d22fbc24f204213047c684ed0bee2d3a811c5f1092a00c40f6822f07be075420f842d05da11fc18f849d094a18fc8118f8d0c223d3c1f983eb1f5628f45258a4110ae1662811c2ed11d23dc481583ef144e408c515502b96022c14811d23d10af186c9458856a0431264386501f8e420f8a79bc3511e6e201280ed0bb0a51403e070826c915f22bc3ae45f18be216e47f7c5ad1fd71c7c3b84fe780be13027f2ca3107de2c2a7ecca3507de2c3a7ebc6bb17b93f3611780e69f570fcc1f58a3e9f5328a41f78b029f1b49743c54f8987d62e827c0c06521cd3dee15186409ef30a8c32148718c361a2c43e887108722b327bbc2a3065d3dce12689da9ee33db41f983eb14753db651283ef15fd23a651783ef1611238e47488e29ec709444d04f3d8f1a1e2c3a78c849a631d1c3c545f19a6216a42dc8489091a02440f582fb0ee23cf42f880351ec60444150832e9ecf135c8154f638982017c7abc36d065d3cf638d806d00e2159a698c5b9091a02b46984a6987e629a22f8c2f903d2039a2f5cf3d0bd617c46514d3183d634c2474c3f307d623a2698cd310ee13d3e1f583f3148934c60488d309c7b0d4c3784d3185f634c401a49278ad2249c2f585f11c7a148474c4927924e40642f68f889e7b32842f78d04924f148476585ed1d29238e47183ef124d047e2a4811e9e6b1a949464f23854a46da78ec22524213c6e090919089eb03b427a4d4b81de352a787c0831e9d39260338e489e1703cc8bd4e438992390a77fc22b20f13b661a091129da3042c45847958d4e1e52759c10d064534e608c8d388133010c04c494988ce25222c6c4670b191c5635c87149cdb16fc76c4e6b844e3d2a732c5b91dfd391e39a8f0a95c70d2c5714e4582364b5a717c041245d22ae07c88aa914701a445148df8b6e237a469c23b11a5261e11d8986840f01041034e2d8b8e46fa1dbc751076d37e607a8e449a7b0d5c69e4ddb87f242aa6ebc241232535862dd8d609b9b08d48f949158d52245244ac0651129222607588889b831a8c93e45a5847616926d6c2e10e1536960f28d938b5a360639683e6928b0d4c073491192222512483c3eb07e2241a48dc72707c1237e0f288de92231abc48d86b307e2244248dc6770d661aac1f8891a9af70e0c1df49459af61aac4a24d7b8cee1abc49b4d798ea21e226b6c121003600c46b1d2a70891354e923875c9a531cac3324d1b8c421a8c31e48fd832623f268cc37d07c5343e185880c990b13941a986930ddd301e27582410f0a179a4cac2771e79260602d816c92e70fcc1fa8a9a92e3269c2b889b092df34647328f3492d319dc338867b180d25564aa908286330f9c18c908c92ab119c4ca48d58072235247bc7d502f123ce13983410571237e28685ac91bb1cbc87f88db8c5600d246bc281211d2356075896900ed069611881010349234e27185a70bcd2336352862d091e1a5a45fc5c11f21))))) (q (q (q (ReplayFast.packedGroup 6 0xfdc10a8213170e3dbc3aa90d70acd2cae39d80af08fe171c593c57115e12c9627e860c95e3142485d4a7982764432539ca7307d62e3a539c47f04b229a61f5868b0c362ec2505c5c7237a282c53483eb171929a658c847f04b249042e391bd08fe29a46108bf694d314242e5909910aa214c42488650ad629a2505c3eb178922e617c8b191de622e45058a7307d62e02539c73b17be0bb423f83eb17222e4c2b6861b1aa61a2a505c3eb173522e62e391bd10a30fac5cc44878be207d417c85c7015e3e3429388a117122c6477980af0b8e421423f8509117240f427e84871c5a183421885690a461124422805d10a208540ea923c917314242e380af08fe22e4505873b0ae242ea505c0af17fe15b47c2902f16fa1d7439e8b27182d22e628485c7237a11fc5fe8c230b963bdc42a885910a62ef442488b910ca376c5bd8a0b14d317d42928245026a4b12505c5690ade29e450548a18a4e0fac5ca487d86de0cba43ac4d909fe29ca293cef30a4d215e8118e2d09b212542168f7a8a4f0be4176847f10ae228443a852715e221f412c8a6890fb1a2c30d8b4124fe2cf2293c5c72379096628480af0b8e024423f887d1102212442c923d03aa085409a8527086238b426c8495004e00c400f825896431d0c1fc877890eb171c59d8b4b237a21d2450c85705da11fc12188a114c20ea45788a5514d202bc5908509164a2bcc81f8b2c964b171c30d868b10fa2204424886924c64602590c509015e171c59f861b0d1621f4440884910b248f40ea8215026a10e42934af196462cac33a8b2894c30be405785c70122139424a80270062007c20f8e2d04b20f7c79e4259842a084c0b5810f04b2039a450c857048644ba43ac6751699215e17c80af0b8e4214176847f237a3e345308b1910ae2c545888b1f163a186c3458aff110221fc42c88b710ea308458948758b96166485a8ddb03aa0fdc7b78aee90af30842e391bd015e11fc450850910ae2bc439d8bef165a186c345887d1102212443a885906ee48f40ea821504260f8c09a82330a4a4adc206856914f22722578c5c716822cdc30d868b10fa22044248f4e90af2cfc5aa8857166922862e391bd08fe2c8c5958b210c3615b4345887d114240bc3358af1164a2c9e1648662963302bc2e3809109ca1254013841f1c5a1404073877103be1c84109823307c5298659d8b27163229845984f8d9f1a408480083df092a44ac10a82130062007c12fc25f02d542ee3ae889f108e214c292923d026a075410a40df81be125281fc56d1f0a40ba1d4c40507513e162e38f84a047171c048843d088a125401a80d301c6078410a8213028a09b27c2c89f114a211c7a7c86924c53bce2e3929c984313f43824bef8a12171c84c885510a6212443292629663171c23f91bd16622f7e27e902a96632d345a785c71662408c2b69099231210c4429813510ca4982539c1df01cd298605785c708fe139437891bd207a10e48114a55a0761c6c3c34a4f8b7e46f21d4c7530f1d07e6426887283eb17c423f81f51e9e07e439983a914c240ec53983f3149e2952539cb1121e22c62530ca610e6619ec5394a85945a0fbc5834a7fa206289a539ca7307e62a048c5903b14d929ce5a6915b20762cd2530c73314fe29cc1f98a8514c21cec2b8924510aa426481d8a6a94e740ec5394a7f94fe2d4253cc1830ac929ce5a98b331652298e2b685cb2132142442a885310922194291846b0be5294611b812903d91a2633d8b4a87531ccc23f903b0d120fcc1f58fab1ee2292451e8a630f1a14242b683f7080a28dc1bc873f07521d7444f884710a61494528923c94c7139464284950c3e297620f863a8e2f1c5c292468991d21c547b8873320764214176847f1fca298c514856d0ea24214176847f0d121e3c2028a21205e227c43d8ef30d16297451646898e660bb423f86b509ca321434484950c3e21f421588a10e5e40bc1c18a2094c70fbc5818b010ada298c77986890d162c1c35a8a5d8c2e2972531c50910fa2204424885922f529763a7865e94a304ec72241f99e9e07d42f8908508fe3e140fc487187e60fac524471594660fbc586438f97be3f920fcc2ed0e2a16fc81f87710e421c6c0fc8a7317be0e3c1f98a590cea29421c7c71b071e0fcc52e8a7924fe1cec6a9438f8e360fcc5318a77150e142493f887d109215742b48525071e21c253fc3f3150529ce866903f14e630845f78a7f183e1cec2848a5d217907e638a912f03f229a658d8b1d0cea2c520fcd03f14d207e45198675145507e681f81f92176437493f86b90e76220443f8859116e48f48908778a1bb19d45a050bb8cea2c8a0fccb2b16aa14240fc927e94d32ca45188b3d0a12186c34581f990fa22044248859247a07e42928a5d8ad2157238ad14b14d21c541f98a4fa1ba293a38ac71507e629b4532867514d51c5685d83f32316297438a8a798cea29e252ec67514b9462e5318715150d42ee1f98a85217629d2534d0cd14d2462c539c3f3150219d4539518b98422fbc53f8c1f23134264284856d2159452e897914b162243c68788b1ea297452c5968b35230319d4599514ba296456c33a8b230e2a2d028bdd23d03f214928adcb2b0e2a2d528a5cb2916a62cf442bc857213144be5a68b3b0cea2d2a896cf4309293e167b891a1225a23a479e840905da) (ReplayFast.packedGroup 6 0xf82527c625053618f248dc7550e5d1c561f88ac68a4f1cc41c1874d0e5d07d620683e081bf07d41f580df0d560fc46c98aac83eb037c57f81f5085b0fb454641f58d5a364a06fc42d03ea037c5318b27085a037c0fa83eb14c512263558a4e81bf246c06f84fd085a1aac2df81f50c223cdc2df86ab2041037e06f891b0d52297206fc42d0d5607d406f873120820dde539837681bf1c5448d842d03ea3d1406f84950066107c29386dd060e1224539c3eb07e62dea3c6c3f31655122635590410b8e12243909001120614045bc4527892a00cc2934715923610b453981f50d563c7c06f809116321254019841f0f1a1b7418384890812039c280871516f3171c85b47158e2a19ac542478d92361254019842d03ea149e35580df01221e343c3840708121c9c38d80e7060e410429383e6963310b40fa86ab24121c6c820837796322de20fac6ab1236037c048837703ea4004810837094e729cc78f847f165a2cfc59c8af30ada18743a887870d6a40bc44f887b0d093d163a89208885b1aac2164f3d87e628625aac85f10692c261f88ad694c72c2454b442d94c6246c2168499237910b684287050e1a2e6c27286f5092a1d24216876305aa19921bbc5c706ed2c0e1f58f3c94c72c0c531891b0b7e13f43088b551e6f037c0488495246a007c0808f4d1e8a02c439083e707c6096c79b4b0394c6246c27e902b09ca48d4057837695232a445814aaf87e22b72531cd93123611fc7788aaf14c53cf61f88aba94c72a3c79e8b0d14c62c0a557caaf07d60fc45588a6315752abe1f583f1155d3cf65488a631df70fb454d4a9187da2a42547cb0107da2a3a778cef11de70fac1f88abc9de32a741f68b0e83eb0ddc0fa8ef09b4b0fac5ce4d9386ee07d41b78ef09aa70c1c1f04c17820202c24e9c13913a52ffe38d871d0cbd22e65cd88b8964b16fc5924a5d8e6629743b8849509322d5248dc6ab12352fd61f68b0497df0fd45164bdf87ea28aa5e2c3730e192efe321863d088a49ca435c86b21f12e6e88b870c94c31d5c1e149738b12226a48dc5b9253a246a493c5131df516a62d4872e923729844b9891b0b72249c5cd4bbd87e22c325cdc5b917360fc48de8a1c973746f45194b8f87d628aa530cb8f14c225cc2dc891b124e2dea5cac37301cd2e461f88ab2971f0fac5304b0987da2c22530c9730cf22984515425f87da2a4a052c0a50426097c10a4b898eb2060c2b0497392360fcc4b94b3789fa1842427c84f0fba068a4b9cb370b7219e44b94b878d6a1c1a5c0c37322852df63a3878696f70fc45094b79941e0fb45114b6d8b7636925aac4e50e092d2e30e86bd0d0925ce8de8972966f0fd45494b1987de2c62598c3eb07e22ab2595c3f1142d2c9e1f88ab696330fd45454af7974a0fbc5364a5d885a2972578c3eb148529fe28d81eb0b5929ce20287530f1529a61b7870c94c316ec493c1e51fdd246e2dc81f51b4a0dda45cc4e50de90dde0fa88b9253a07d41bb88b9894a29ca3d1c72707cd122648d878a86ef07d424480df01220ddc27e86110ee2249c39083e1117229821bbcf711632122480091bd08fe1e8c1bb4927845e08cc1f247a387d62bc47d545998706100c1f0437789122c6407184950062007c0b6842b03ea42141bb8239047a1e8c1f34377a002038c24a841f237a11fc1f083e506ee1c841c1859914d22bdc7d489270c361c5453f8fd90e76142484a9098924f2c8c59f8b41124e2bca58cc1f5163249ec1f34b1983ea122484281ed00620e2c24a83e101ca408480f840c95e30fcc8728a4914c628f2539c36f065529a624e91f7065529861b88a6106b21c22244c09103ea123424485b91b2607a40f588e306e20ca419580ad052e00d2530c371255a039a472c8e507de24a252ac3eb11d5277e2528770917313948154527819e149a450c7510e5d21c626c850490af093c12589f690a321c438a470f892a1364260468b9ee629022f8c0e308191666117826b0a4f07b406980310929121e0c0856484b3214c93b42438062007c0b541f583ea17c429384870486096433d83eb1715096612185990a4e0be42e382ed0d164a7405780df08fe277c12c92410e1e49fc45b470f88fe49042e388a110a21cec53c8af1140615a413088b88d17090c2cc852705f202bc2e382ed08fe298452a885713be0964345870f164d277e4ef83eb0cea2e4a4efc3eb172d21465fa8bef1821090e29385c704860fac8de8b8c8487090c399903b10ad090e2cc852705f20bb423f824310a20964534927f07d649045d648b787d62ec2450c3eb178521461f58b970cee2e4a121c2f905da11fc121885104b21a2c30d83eb175d21d61bc83908b33149c5c485c7253a149c2cc82f9015e171c06f809108fe22845398b191f1222dc39d8a7913be098410988751e09277e1f589de96332fbc45b4a73914214242938599015e29841d48a551f1215b47c28a730cea40bc5b64a73a05e2de2505c73b14f122e62e38091042621d4309485785f602bc42b80df804e037a2ccc5270b8e46f42cc48b787d62efa440c515006916661f58bbc890f17c40fa852705f202bc2e3908505da11fc7798f8d1632121c45c8a0b14e62cac2cc885987d62e122ccc0af0b8e0bb430d868b07d6220443f8859116e16646108b828b33172c77b8599117a42d428381d50d7a)) (q (ReplayFast.packedGroup 6 0x7e60fc820a91bb42dc286c3ed0cee2f0227fc2f3004d13e6130871284bf1aac7338bf282a710240ef83e282a3101c36e878881bb101c7bd83e0814b13fc27c80e6804f2b4c12f8ad31fd2009c5d58ad8804f2b4c7f4919315a63fa490c80a502c20e6c1e480a502c20e7428585c50a76017c5bb90a32126077c94485690736143439a8ac302a605445698fe901ba009c87f88dd0e721d7444f889d246621ec8198ac107da2a945f78ade95832ec45ee8ba8814b054c0a88ad31fd22b040f285131fde029458c83e70eb21cdc1434ac1a4322c9c91983ed1582346456f4b27970a2ec468c8b9282a7054c7f48ad32325054e7f48ad317222b4c7f48b2715862ddc0a98161073a05842e280171aed237e3aa872f11b718a446d450d91be177c39a850d03ca398c3ac8feea17707941f140a5814a3fba46ec75511b92ba633d8ae8915f1cec45740a5958607946b085bb07c62c642f085dd0802007401280a512053fbe0f28fef1ac142de33b8ae6a15319dc5a84fef8bc246aa06ec299054a0f2406e4e31887614ea6bbc2a505321cdc56885110a761d4487f4ad185320a9401a47158e2a2c7a566c40d06b20d543314ac98eb2463a4aec515259d243e1e4907482a72b4c0a9825f9fd22b420a9c15115a63fa45de815304be3fa4566837d0ada2a94817889f108e214c8bd8ac90a12149409a875107360e7484681d51aee17247f785c9121e38c20a9c1511fd22b4c5de815307da2572800c3eb15e525761f88b0482a70fb47f48acd06fa15b45ac873f22f62e4c922885502a642340ea8d770b921d444ae8fefa49a492c3c7495d86fa15b45ac873f0a12491442a8153211a07546bb85c912ba1d7444f88470a4a04d41cd8e3187a20df45618b770e6e442414c82a5200214546bdd2130acd054e1be839d026a054c88689da977b495c5c24acd880a1d4c566415195a63fa40a88b8b95ba2c0e1f68bae95a719e40a88ad317162c0c54d4b8b82a22b4c1f68bbc96571b5478f870723d21c12416c82d0f652b4e33c873702a22b4c33b91e715cd2b4e0a887370cee0fb48f38bc0923f0ccc48f4acd87922caa0fcc1f9159905460a88fe915a62b4656883ed17392cae1c18b2b1af52b4e2e392b102a22e2c33b8ad297170fb433b8ba2958700bc7f74ab1815614c2548cab115211dee961877a9377016c8dc492f8b8e4ac21eac3f115c105467f485c725622b0c5758fe91586054490c425f97222a4a0a8cac31fd2171c12f815107aa42a4497922f24ae0f541be92630b960fb493589ba925f0df45d88b9313b62e142e5856f09e617cc43283d3108e24ba561c5c7256219dc56192410b8e4ac49304ac384be05442e392b10cee38c485d85cb06fa0f548548b8b137a2ae49358ac297170fb42e392b121520f5412f81510cee38c485d85cb13c22e2c2b7837d08720f4c91390b7073124be8f8892ea4d709442b785f510ca211c429892f1ce204d40ea903ea4c70fb456f526187d64252920d2411615464e1be9218a127084408080e10466424a21ac61b0d0d05462dd81e504be1cc43a58e6f1ac2144c2f085c9246e23142468e6307063f64055919302a210d41094e639cc62c620a8c1510156085292ec3eb175948e61f5924084bf097c1f5825f0e624104355923924830fc455c523984be3fa41f8924090db1f74436425f8e6241043558fe9248e48e484a867704bd495e1f68ac0a48f0f4c7ee52418cee2aca91ccb050cee2c2a919cb93245f0fb4564519980e24662913d1c31aed2e461f58b90a43348641f5825ea4332e44582521187ae3f72547c3eb151d483e108821323f301540b55037a06e1d728fbc515114147ce153863ea16b14543974d198b961cec2b6924510aa22d473890b503aa0fdc68c51f1826a0e6a85dcb9707da2b2a06ec37d16ee00d485d80dd081a4932157c15d055e0e728f7c3d30ec54756853820aa3872154424820aa37f0f5c3b151b78d722c828d8c7270ec546ae1f392b307c524f60e4893ca34f1ae43a18776a3271034849519185da1a1a8c7c3cb2171463630f863ea3171aa489d4ef78d52190a12cc5cb04b23bda433c8670eb9462602982e49ce3142473851818552190a8bdc5df1ac1456e2b9912097e72c0c5f9442d966210b457f4bcf8aee2f3a8a5c56b16d1450e1bc873f074d44be2bb8b82a25744ac59a856b163944ae2bb857116252d7e2b88b5ea24327f42b589f0a22f3f641f050bba17640025bbc08d00562c6239ec73b0e7e1cf45bb50f183c2423286ec37d02c20a9c1ce50d78c3a1adc34350cd95da42f61f68a88a177037418350b783aa423284aca9907da2c2a81fc10107c640f61198210a0570f8c1f2808f1fb1408e046808f07c9408628588a0a0033f6401a8fef83c22c627ecc389071600d27c6c08d01160852080c211042a0404136470f8e1e12fa7c4c347060d3dee1a987889ee70fc45734f6f8e660e24312872e9e9f0b443b14bdd8c3a1af49648bdc9e9b1d5c164861f0cc13d162e28f378d524a72558c3f107d62ac22cdc1d50b353bee01a838911b9302e33d86791815364e02a80b0914f229c8174bf587d62ea25f9cefb16192d9e5b38b9907f22fca5f7c5cb1bb52dee02a810301612de65f78a949657235c1f04b2797ea2a4a58cc3e707c60d4418340df81be2b1e355921a94c70e0c7234a5d8e56) (q (ReplayFast.packedGroup 6 0x4f454182610c2a48a424e84ad245e3dca46ec7330e621cd446e536f8e661cd42b886790cf62f4a506ca0d26db15c4399873526d715f433c89ea941b1ccc3988735141a4dac46ec8dd17a94dae09d936a941b1ccc3988a05940a19dc506536b8e621cdc2b989d0a6d31c6c38f8235046215829b3ca59027628ca9b2c3eb168d2d761f58b5ca6c71b7438349758e361c7c0c08561046a073247fc1350eda1cc439a87371f1a23fc4ba53618e42225a036c71b0e3e01b40388562a6bf4bcc38252f98db24be29aec5d920d54d6e2288564a6b31d5c1e3509d8d421b3c382909d0e0d485e39a9216a6af0a1c18353558dbe197a9a9cfd90e5d4d46151934f8d6218f29a6c5c3088214d2971d2e300694bce27592f2a6971d442f2878aa6931aa4382529384764a4a9a3c74f0dbe19829a2c5b90b554d0e031806500d2355a837c40f066e41ba012c0330056009400e9116a25344a4893509d96fa47a484e48bd8b9622f29a0c5b50b8207b293ac50b24e94cfe76185bd0afe017429a46878d721a1a2d4c5a907cd44ce3fb87f90fe2203c899533d8d5e190a798c123024e16b274bc6cd24593a4e3b682109c7307ec0f88e389c970d0415e4c8f8d260c1a627c6eb0dde13ac3c54c4d989e323c0fd8c4c989f07dc0f88c4e9c7f38fc0fb81f11c9538fe71f81fb1e613a267448e189d1b387c74681f31d2d3a1e74381f31d213a2674981f31d113c4e4c78921051e253228fc043062a147c04c4f0986b21bc249dc93b033e064c7894dc99b92067c0c98f089b9335440ca8dc8a677046c0ec53399be6164c6f653378b2207b2894d12906c14cd63f087ea900709d41858802a22308748888174a66706347094a6794ce26b41288a42a66319dc53d4323820e0c8a997c04f02d529be083826c93ff00344f2c013115926ce4d98ba713ca093452549b3936629bc12589fe9367094412789b296ab191c2268b550d894c263519308a65b124491b50b9a64a456c85c532b858e039a994d263006a051c1cd5327827214a2992c629089e1992427c84f0a514c8e39687270ac14c862e681d90fc2216a98fc6270cc14c7633c8a649abb017c6ae4e5385da0c44729531ba28a136c2ae531986060be401350eb845e023408790eaa62f105c0258798802b031c06080bd00294c561158290a627046410d81d89e1717b41108f0aa62304a44c3530f845605ea986c20724622252985c6931c794c263108698a60f1b3c38353058d9e1a62981c627249d1e0e98183c68e4b1c9c39281e50f0649b2981c3f7115d047608e81170a494c062db85aaa50f493c17f8a5ca49f1a9c927479b84e61e6c47947d3831a1f4a917c0af245d3dee2dd8f7a9ef31ac47bc522b8d5e4a1a04cc0ef013139963528e649c5f03b4717416f8b6a05ba14ec6b105390ade03382b69023019440844bb843e48aa25cc4bb0ede12e297fc7fb0f5e01dc00282baa1b7021486d405180a242ba97ed193004d4bee3a3878706b234c297cc10f22154bde14f9074a5eb1aa431e525b8db6496a979c34d0ef90ede2de83b68beb093c2fa4bcb8ba615c42bb8bcaa5e3172c85552ef81a2034c37852ed81c2038c37852eb8116024425f4ebf8b1a3afa974ce81241a12da973c1850ac64a2c2b052e5830a0f0a1e0c3c105a20f1a971d15b24ed4b861708954a5bf114436b87f2a3031aa42229180a5bb1ccc8f350999fb200d40a281e10a2e426296dc623087e18ea96cc94d07d625b296bc72b0e460f02969c2c105154b463f087aaa59f196439752cb8386070417452c98eae1992963d12b07d6300a14ec625053a18f2961c12704294ace068900ea55b085c109812306194a7e02e816aa387152490950b5806a0784815442f8a2a10ba84cc17f0265420e1c190b89fab1d6485a4f9da38642620b7c5d302dd3e663398b489f2f1d548414e539ca63e741878f989cbb3f5472e8f969abb02446ae529384820f8a948c1e102960852783d15b0a263c1a771d1610b5d39fe1be839a9b1708dc09481889abb107c01a4d419aba3a5c6a081931cfd35766c58d5d03323b8a6c5c18d031e362a5afc57716bd4a3e0c383c2a51b0d6437a528b89ce114a93fc37b1e0d49f69068f5d0e153f463938fd11fb13cce22f8f32a4ef1d6484152738c7a1cac1cc52718c7a1cac3118625073a49ae0a58034a4c70dfc1c08034a2b70e148ad4ad595aa15ac562526181c6114a920c54d0a821cba8adc387006940de39d90368f4f1cec3d3501380ce404a080d241020144868ad91210af22f325e7c7590a2e0e1c3974b99973215c45e750b98eb242e2767c0af1d9d495e0c183bca2974a442c7512fa2962d92601cc03171a15ac5d24c038ae244ba5cccbe50ad6300a45acb990b962e9240ec81d116949362e091bca4970494093872ea48b034c071826ca48308d4108522f8b8e48928f8c2a3065946e639986a72081464e2e08770a31f2b142b989bea12715c42be89b8958300a45604fa18eaa19827cfc563240615727bdc1e50b6135de06880cf0819346630686150bb64962342cf971f421a0c7cf461b8c361a125f7c2e923460b8a5d5c66d18312dde1a5840c964f1cdc8f34adfa4c2490212fc67904bd2b66568839895a710149024ac38bae3c7a560c01902d63e3227fc5d31ac1097e27f825e954b19dc60f48dd8cee2f8a12fc25f11b9) (ReplayFast.packedGroup 6 0x35c01582cd0122023c1dc85511b5200846d88647131226448fd86771325154632589971c06192c4c48091005a006404785810892116433b8db71bc637ac19d84cd08321a0c5aa43b98772192c4cb864b1fba0f4c4b383eb127d0ee606b802b059a02346b380d500520ee46a681890aa2046469781a91b45154606b802b059a02346b380911b52408c3c28daf0b26089c2a843b981ae00ac1668773077234ec6d7459d8b0211222a8c0911b521064266808d1ace07743f3884109050ee60468d67044602446d48419099a164c2e8885b107a120a1dac0d901ae02440478ec68043367c3418db0802b023c04687a3002a244c1dc8171131a225a00ac091011e023400a8d810b65005600a90230aa2036406b80d50042032c048808d22c24e042ce8755011e02344a980d50cca1cbc1da8acc8aa30244047808d0b6a36042d843b983ae00b400c83b90aa2244c467845908923552489c01501b203544894551802a036406a855112f6244e2f3891312fa263a4c1c1f304a925f67588d2692f7024404692368773408c00a8091011e02344bd8d691b76353c6df8593077125ee4bd8015204603544c18acd01220ec46e843b981aa2b34048808d0eae0ec41dc92c90e5216cc3b1897c9307075c20c84cd204600543228ff50832133432280d5011a113441a90d1159a0e841dc89951ace164c6d7497b8c8a075c048808d1a8e357c6ac859309a610647fa491381b2035417985e6920b0fac4a64015811e02341f288d9002a3f744cc8091011e36d46e889050d063762482c0151fba36744c7415b811e0234950401583ae260c6a5873111b21d3c322808b011e0234482801502b60b4416a832712261e1487b87290e56398a489c00f011a25ec13a8d651226366a4bdc08f011a35a46df8913914644fc73549059c06056c16a83d71187035404588c31a2e37e407e87c11a41230e07780f101da371c3e08d7c82b71d3c4bd4015811e352c0ad808d1ad2230c0458d15083213343a7864500d20354014897b05a2363c1eb8043031200546a748c38c8a0e841d783b10cc6353c3c2811b1dfe36fa0adcd4b0832133446c874f0c8a056c4bd42478e56225a0adc06901aa022c014808f011a0ebc16883d705aa062419382471ad6345c6c88d510086005608d801502b5091e0458247061e0c2c688424781aa00a40c480cb118624244828913123e097c123817304ca35226a5ce0311b2035406580910116023c68f8dbb1b9635cc1688d9707ae0b54021827506220c9c6e288c31212244c6a5824b04be09946c34d73811e02446dd808d1ae619140408da90cc60cec13b878523be37ea6e5c0910116347c06a80f11c9e37dc0e487c0930723644c789991306367636a8d278cee266a4c1c08b011e198c16882d5064e24844c18d270d06365668a8d8f062a36ca693cd271b960c546ce49838122022c0478d1f1ca636ea46cc74f0c4e4d520ebc1d711b2260c6e74d3b8f0a408a4c1c7550116023c44b872b06fa199416882d51b2a0c9c78948d98e921d8c3a4808f1b72022c1eb897b05aa0b4446c8dc3064e365418588c292f70234047866512a71cac1f348d981aa00a41e683d70312355c1e9808f1b72032c04582d505a2370c1938d950616244c31a8de105e6254c8e441d783ae255c33688d892a700a400c818d032a34ec8618df091b323640468d7101ae0354048802900560f5c1e68189059a254c6ab8da7074619246ee8df5081a39dc6eb933912f5255e336898e91b33f743b180d901ae00ac76b874d0dea0b346fa86491b4d075e4cb808d1ae2023c6dc80d701aa032c014802b129e0b344ab8da71ff61fdc3f08dcf07ae23640c48d570746046c1118ddd0e260bcc6c28983049a075a5dfc6af177d4e26740920d09794e1e357863a837b170c22081bd24554e1618d834b07ce08e407353838d66410294ec6b12539465e0478091232d445614f832893ab1db42c386149113445444449c1820e468a4d1c9c113aa04f44d153818eda458404680e6a6ff1ccc39b86790ce62ce29bed1350cc14dee1399379866a0aea9bbc22109e936966d28b2c94ef1ccc3988737167e04f453b537584520a429b9c3eb17054dbe13d8d5ca6d71db412e85d90c1d4da606f85aaa6bb1c6c38f8560a637178c904406da6d201b438d871f2636039a895c7370e621cd4895873315aa0a3c897cbd50ad62fda506c571225d23fe47f8a0d26b941ae3b58705173601b438d871f20d6039c274855ca6bb1ccc39a85710cf244be2bb8bc8941b28342b4872109fa225c036876d0ed618347b9cb9b0c2a1c342ea877c99d715c49b548ff941a1cc439a846308ea11ec2378ceb11fe13f489048ff99d615a47b9935d11fd33ae399873519e2310c67c897580a6461a47fc8ff0ad201b409a871b0e621cd43b5871f12ea01ec9b7937126ea4dcc2b081cf19060f2c16c82e1225e32fc38383a320d233aa9bac1c519b94dce0d98cdca6e31ccc39a9186a6df15a438d871f0ac606cc66f497580da1dac4ba8c3d187e136c82680e70db20dac383535d80fa14046214f739ee601f42818c429ee723fc036876d0ed613f49ae860c96a3038c3b584dd20d528369b788dd141a15a409a876d0e661cc439b856b16a22cfc5fb813d14ee098430a9229093a12b49178aae96a3237409a876d0e621cdc33b8b511802)))) (q (q (ReplayFast.packedGroup 6 0x1f662a5818f190105b602e816c87730ee4196477d8efa19243258cfe8efb331c3238cc08ed301649b847638d9a4c7a2cec3e704720f8212ec25d0c2512be4d68a53027628b2010c7310b3a1a843b884af00421d8c17f832a8ec71d2c3b183d3125e0dda368d07913a628d2010c6a10042167439890530ee2137438085b90932179c34b872b252517ee395869107cd165628490ad0b29075e2f381d701cd1676350877d0e1a1da4454859d0212014c2c4807e8b3b1a8438286cd0efa17ec2ce82411186119c22f8ddf0e1a2e6c3b488a9047635d42c088071b56192c1a083a31e921f5c3ec90d1106e265415f8dbd00261a4c22684cd1bed167635087050efa1c343b488a90b3a1b445cd80171729230e461877d0bf6119c22f8d5a91871a84386877d0a8e1da2454c77d0bf62524350870d0efa17ec170845908be3fca3b4d2e10ed11df62a185550ec1167600c802d232e16722fdc6a10e1a17ec4b9810900fe0b840298ff108d63fe22fdc0170d421c143688b9b0e1a00543be86cd004225544618def1b0a11ac6f091bd01f614bc2fd849f100e37b46d384c50b72179c603823f047637746ab88a91ae1230e00b86a10e0a1b445cd870d002a1df436680210e6234dc23c8f8f01e61dc429785fb100e3f2c2dc85e7180e086411f900711fa3c82403c2cf1a36253c16682f1803a091e019844880431a847018e750d9e42745be87050b9218044624015802a0bc4354824700420a9c1e892728043005417892dd00420dda38cc50b1235005600a867902b624e41f5896085e30bc4461441b85920ba2178c807083624740ad83f10e3100861b78020848f056c17882470e31231e357890485e3056c1788ead118d24261e490b28f4b022c04787a4918f091c17880150eb6022c0148019011a3ac4355815b118e239c0b289350af624244898939120a163a489c679002924264b78e8c91f70a9c8c5424787e60bc4045808d11f6083c12348fb871a0bc4014801911f524162e1844125d523ee756816485e300540ad82f10e32201c47d86731326187c9a883f1123923ee17888c3900e005433c898a900f19ec00a4719802a19ec4a342f181aa032c136815b100e0bc41dc87190116023c8f543b9803200ac1dc480785e2056c00c802b1186201c15848c382b6022c04783270e331c641f883ed12550bc6354873301aa032c8c98264802b005417848c18116023c88743b986de0ac20ebc0d901aa02440468ee2802b005400c802d005600a47af87490ec6230c06581d7003203543a491bf04da022c046820f0052226c2c0895883af1d248df874903ae16043b041d783ae005446180d701aa241446091850a863c7c1dc48c181aa00a40c480cb04d61d2406c850523de00640148167019601fc045808d118223ec23c8e1d1d163a54867913691f7022c0468d2b1a5a34246998d3f03e61bfc47d49058196005406b80d50116023c811840d1fba380c16d85431e3e0dd4359832c91db0c441878e9e91870bcc178486b86de1c1a178c96d02b6241200ac15b002a0bc496c48078116023c73c46cba3c61a6a178c97305e1154606b80d5011e02340eb840d07c90bc61788ead01aa032c365448188ce34da178c0d50196099400c802902ca022c04682f106bf119c1ae42f191ce091e1f588ec802b075c00a82f1048e187c9a880d701960dd48c582cf1225091e81180150196035c24082f106ea1aa406a840d06be0b6c123435f802a0bc41af80d700560b347ee89971b46192c6e74481802a106e358808b011e47c21afc08b011e0d7c35891f086bf0b840ad835e848f091c31e435f811e02341f391b112410bc681182f102b6035c06a80cb003210342a892d886bb390474442f19212056c48280150042106c49f890901ae00ac166919701aa02440408029011e023470192110312230c2408917100e0bc46e18dc51b6635ac6d08d51099a0cec13b822311590bc69a18015232e18cc0488081011e02341ae830f06be0bc46b48dbb1a9e19f411184cd10d5201e048808b0102023c0468d151a3e34746868d171a26342c13b84cd04463e6a240c08b100e120468e864b1a25201e6e1864b1b4112069a180d901ae0244040808f011a0bc4323864b1b3e36a46b38d4d1b620c3c19984cd04461bbc37b90c885e34d0c048808f011a37b46dc8d711b4e355c19d8277061e088c08d891905e2247c403848121c60772484c01502b624ac01083f1121124fe49f90228837005420d89130042056c4a9896712ae24864a683f11241259e4b689091fba0b444b34913811e023448983e692a7023c04682d907ce46c44b6441b802a187c81180d701aa10343a786650042106c16c8fdd12a5106e00a902301ae0354206861f0e9e1994010815b17e63f74168841b12cf022c0478d9512ce34441858d1692cf0c3c1888d9092af465c06c80d72226255c35486f092af187c3a486651e9e44ea4a9c3ed12410086045808f1d89005600a81d70042263c047808d0cda265c33b899b204624fc3a786d512a6197a49fc0d701aa1032489c7271a51216e065801900fd154670185511fb91e8e1858e108ecb382c31a8e1680431d2c3b18021019600642a8c1cb00fd008606580190eca0f5c03f4015804200542a8894f12ad15464a7899683af0e0c44b4021802a075c06b80d500420ee620690228043) (ReplayFast.packedGroup 6 0x38242cf8d0887671bb410c80e11c260b641688d091c16018c1d98d470f6238843ce885f1c2a0cdc72a8e1b07f638141188e09081e343c40683651c1e0c247118281191d0fee70982d910be351c71086ed0f9e0fec704822f0bfe050242fc6ed0f9e086411e82391c0a17fc0bb46ed8f520ecc6a5436586720d921d9cd650766038407a912708f6119c7058e1f1c321bb432d8e230a96217c70243b392aa0eca6aac07701ee11cc2338e1d1a9b385c8268e188767382c1d98d64933708c41178e0521c2381a1d9c7a31a1200f41d080f500ee1ea43e78d4d1c260ecc7028fcf07f6266c7034d4d846608f411c8e091aaa38126a4c9991c29351e11f8241046a38141fd8e088d93387c35f819f0462382215ec2bd09ae35a4710823f0d7d0af610c80e3019e351c70683430c92352470286bf0326382411782350466381c7108e15010a1dd41d182bd20521ffc07b88271c3a1b2430586f70a0935261188e09033e357c70f4d4780c601cc10c885f1a8e35247028e15046e08c47038e09010a03cc3de8e13101635326b4c4d509ae38646b3c5431c41357e233854b1c31217e42f82331c12357c0c98d4b8f46342242fc7a31a12217c0428e07045e38240c983fa90bf342470a83451a96064c7098e0905aa08d47088e2101ea1bec26b87751e8e217c233847308f21b2470c8e171c3a19148264d4b9a1238541a283fb1c1208bc11a8e071c42135c6b3803d1c160b3c6a580f51c21359e11a8e2109ae0d140328219218e03d46b2cd4f1c21357e3d182411c42135c11c8e071a1203cc6a390da87f7353c1fd4d55a112381a1fdcd551c4634240798e15043238446ad83a107f643ca6adcd091c2a103c19b80f312aa382c894830b1c1e40e46acc4671c31355668480f31c2a353c70886fb1156203c4aa87ad1aa3449c7054d4f85aa384a6a6c2d51c22103c1b2c6fb06c9352e04282191a6f34dc8914d49846608f411c8e091c0a381c079819321b5351e07180cf01b6342405b833f068a0ce47078e151c223c0411e82391c1238142ff8193059e199c7054d3b80c60d0c32488ad0f7a001475c4d37807a349a5f0c337068a3844711811109be44d2566c10d22a9167e2cf87a385b2384a2cfc1071c1a2f845668e1f038e460c69b8e190b3e41848d18e0f003e00dc705876504ee1e8a69bcacd1c3e460c4d64acd959a11bc70b47a39eba19147fd87f70fe2384c14982e10f452f865f08acd959a014c8a74be19c2e2f845fec46f1c3d2f867118be11c2e383432481c717fa382c3b28f6508d61ffc70e88770c1619f43ad923e97fb071c4e04be18df6294a443d1cf02f11e462398453083a385a2cfc4e9020e01ac0478f0106a638540739155068208bc7028e0707463d243eb90d11d6a347a07ece230dfa132c07e8645066203944438e0500ca08a415f8e0d069e19547078e6110be1b1436486830eea386c71087910a86167a15fc22900ca0e8c4e990f90f2e1fe400782be93a700240058f2692df1bf407e833106aa0d447068e0f12de382c7fd907f13a5221e22788869797021c13b8f9a8b3f0bb43608e230aae381432285a71c0e2f84708859f1c3e021c1988c4b17963c9470e4be186620d241a58e0d1c2a09dc5ccc3a317312f2e11180650dfa03f427b857921b52e6615f87d51e911b0671184d509ae134470c8e211c36150c70f86c10c4e1d12360c543210a4a9c2e985df230a2e643608bcb17fa15ac5f04d3388ee3422697c4611c3934ae0c581931a530624702464d86661932693ce1305a2382a690c5431c3d34761a1810b1a3a386426d89390c92348249cc06b0fee1fec880907702f205dc1d185ff1c26385404682df0472201470580e71c1e0d2c49c4d219eca347e4b68e0a9a3b0d0c3278835082b397c20a8d179326386a41ac833106a41dc86881771a2b003c15d4d1380d60424073421f843e0cdc3de4d11835e384a686c3350676384489e8e0e9a1743fc96a4997843a265a663c5471c3d2f260da8e1e973727cc1d24b95801e0ae25aac3371c292b360e28e1294a7384451ac2e11c2527ce230845d08aa342470f91831c2d274e185836293730ecc70949ad88b2385a4cdc22f1c1126661d78e128bfb021c2fe49978a8e38124b7c46112dd264e24b8e16932301ac085898f802a41a24c6c5a72109262e37d864912f62626043808512fb383c1ef8e0692f70cd403388ad0f8a4324138827710be0c2470786c507be19fc1ed8b1892df34244b6c2df1c25259e70289598aae38824abce050d7e44c24aac2d11c25254e11e89530312151c00d8e1f08ba119470e90431a11254e70981b3036e34244a4c4651c3d08964a48e0922f206bc09581291c0e089c1128e211c2a1c4c6bb85d704d225362e3903e9293086c1108e071c42362c0d981b70aae342470f84651c3124e649c8e10927f018470c4887868a132c22985570a9619147108e1f0eea08b43648e4310ba221a20ac64f082a1354226493984ea193249ad1210ae215f42bb89e88aeb15d42bd8bc8925f1ab41b791149243152429f872e923f153c2aa8284923b1bb417549199efa35fc0cb8eda922f40bc5b9491392260c441858e2a922738941878ee8920b1b444f948c58ab61cba461c1870eb21582454c8a91186285409d8a0e918704dc09c8a8c915326e44cf813d1369201e65a88ff18cd)) (q (ReplayFast.packedGroup 6 0x8c014804b01d203dc07384df1c3923ce4f2844c904304a41fb812b07c51f0e095812909ae1354710908b1c311b264dc812d025600bc62582cd063238641a1c6550cba1cba18cc7a31021030e01483310046012c18c83431c4600bc06187c3059a1b8407386c91c32117c70e810b1023119c68447c38186353c70883371a911b2618c80c318961b2470d87c30686388a3e1c02f1a7a1a3c5e743438686030a364c0c30d9235241c3831918960d1419e8e231c1e1a4493b46f5804600a408591488d9311fc18c80c3066200bc1668d3d0d4a48b218cc0c30632388c1a1c3391ac90c6618c84df09d2387419dc45f1c310c6601483310046012c07380c30062006c0178c4b1fb2145c14982cd0dde1bd41b9840516aa3842149c653259d030e05b8331022a00c400d8023005200bc0258e0d06860d0419a833b1c4638547088e0f0cfa38741498ae301ce344c7048d091fb20f7c70380c3060e0c641b88e0b259a1bbc71086c9025a146c70284950326386c89392d11cd51b26625921d018f118470c40c39c1a0cec70783411c2a0f7c01880290046006c7ec83431c4600bc62586910186388428b90970ab204ca061ce0d0676383c1a18e230d26386c1a08e1507be381c19a8e1100520a4c0118ae31c1219f470e80c7018604542f785931cd63d4c3f342939c1a0d0c71184e91c32008c149867d8686388c02584df1a1917363c387230d2d0ff63b98e09043a0e8407480cb1c22012c03981930226384c1d78e1517c2103c1fe88210f5a0b446a844ef8b3e382427480110c8a114c12bc41d04ad004619a80f9043a09cc15d87fb21a221742a18e2109923d1c2f785fd0112383c70d8693210a16442e6400d9c1a09cc70c80610ff61ffc8689077106e13541a1864f0316019c2cf8e09089a003400884ef1c420a5470e80f708ba1f144cb8e1e89df062c0a08e05036a118c70f44c5869a442a1fdc1b10f810d6e70780870616432214aca53052a137408583fb1c3e180428286ab06b61c1a14ac06b09ba042c025801501ce0cc41fd8e1f0b3e38244cb80fb1c320d5c1a98e0d1c1e192c7fd854705290fee33e80fb81f6107470b854317f903ee273806b00964a2c2a18e1f01f6383400a84751c3a042c99540fb87f603ec70e84e70b3e38240258015098a0cc419a8d131c21131694586450aae381410e81791c2a03dc2fe90db12f90fee07d8e1d0b3e38242ab8e05043a153c945864500d6312c26584c51c46386c90e809102f2385483480791fb105e61d188f71c9503ee2cf8e0909ce155c702821d25161914035804b021603ec71189911c2a00541d180e702f20d4c3eb8e0f076743444ca40fb8b3e3824702821d1a39012e10c83b31c1a012c70e80f711e634242cf8e0901f6388411f82410476381470a8e070bfe0d041d1808507f6204427787c287f703ec710823f1c0a23cc684859f1c121b2470c81951a4103ee4798d090096387406780fb031601fc029825788d6385a07dc04b1c3a23cc684859f1c1217bc26480f707663834033821901f6381411e82371c2a381c1a0808501921fbc1fd825681f7012c70e84c911e634242cf8e0901ee1b2470c83b31c1a23f411c8e1506820e8c07d86451d02386c0448f8091fb23cc68483b31c1a23f419a8a5291fb381c0258e1d099203dc86d48f3809621de23c8e1c8f870fec8884765803e01fa1fdc40f14a503ee1d98e0d0096387407b80fb04320d048a640fb8096387407b83b31c1a021405e8e07046e08e470282bf1c2903de07b80fb07f51b26025829388be387206dc7c30a09012e0258e1101b628d4684404b81b634241d98e0d01c6033c02585050b7e0a4c36487651c2a384c16f81b31c1638143efc3a311e51d961208e130b3e072c30746c983160ecc70683350432038c0678e1303660a5649c8e048527038c067804b0a0a16fc1d98e0d066a036c68480e122a601fc8d18765267a007400f80371c1609cc14a82bb0fee1fc414983090616383c18386a5097e1a4c34a8e231f421bec60242958c8a192c14a404b81b634244b6804a852b411470c404b8dee0d6c06d8d0907660b8c0259153052a072c8c58e1f209a19f62318e1880971d940254295a2a6014c0e58e1f08c6386420e8d6280970ecc7068e0b04e60d6c17180db1a12167c7048335019e385c025845908de386470f81cb00fe007c822864505761fdc3ff87f90fe221dc40782950cfa22ac1c6875b1c2a100c1ec42bda0ee223206dc3b31c1a036c0798e09046208bc1198e051c0e38541d182bd13363b643eb9077000a43443d78d550c8a392a15ec0db01e6382407a8e1101c6033c15e86c91c46182c90f40db9ab20ecc70688fd1c42352c10c8c8f1c36022406d86c90fbe385472487f91a76152c7024d3b86820e8c15c800f0f2d1f7e119823d1c12064c70240db991e386c04483b31c1a23f47108d4b0432036c06a8c4b1a76388c23d8e1f0fbe11cc03b8e17006e107482687550a7e19449a947df81120ecc70682190f521eb43ef8e491c2a08f411c8e051c0e17fc7a54d4b817223f471084cf1a8f386c647c473132523f61d98e0d043208fc12082351c0a385447e8e0890bf3a0470d43b38766217c704859f1a120af471184791c3a11cc2338e171c32196c826485f9a960ecc0c986c91abe38121d9cd6507661bb607c80f507f7) (q (ReplayFast.packedGroup 6 0x1bb41ddc0131c0a08ac0088e1901860d9632580fa844b021c0448e0f1c36139434981eb092903ee91d89ff089902e6014802300260754018801b1fb21b22008cc4b07760044706865d0caa423a008c0b91a12004c7028011045638842a18224802300c401480230036004c70283650746385406183bb0c8a004407d804b0d2a38447ec888f1c3a03dc2fe8e0f07be1b2628b81328d2b0eec36486510cae1a52364c6ed0022004c7028365074638544c58e228d2b00c400d8023005200bc625909681f70d2c1a88e111c1e1bb42fe40b986ca004c70286950bf6012c1dd8011002638142cf8e09043a02e437a8e1d01ee19146258e1305c20b7c7088e0b236a262c0428e231c0e195c328909a817319141a582c706a238447068e0f0dda2f2a008c0b91a120d940098e05002203ec34ace15074617ee3d18e0c81f702e468484c30776008c014804b01f6039c40283590d8103ee08580fb1c3a13247104011817234242cf8e09077619140098e050036062c0ca933300fe387c17082d905be042c6b48e111c1a382c70e80111c4502e61dd80130062006c0118029005e312c05c86bf1ad2388c32b8651212d02e605c80c5077619140098e05018604540bb907725fe383432d8e231ad208922e8ce15100a383a26cc0131c0a008c014804b09b10eee01883bb08a513668f481111c2a44d41d18e0c87770d941d080131c0a030c08a801b005e039406984c309ce138426d82cd1c42386c70e8e0d0456022407b83a31c2a384c86c818b00fe1c4c68481931c110d960098e05018604541b284c309ce138426d8e211c363874115808901ee1e5a1b2c0131c0a030c018801b0096114c32283bb1c3a0d94684859f0dea042c704807f043a0b1c0c588871c190d961b28e1107763874018851708a6004c70281150096312c11285431c4208ac0bd907709b2062c0c98e09074a182c28291e704cd13663768645002638140618c4b25fe38341a1865b025e388c70384d721b50eee0098e05077638842a18e1f1a66167c07d81951c11132e71083e98a8611dc70f43bb81ee00c422986450a2e004c70280c3022a312c11584c90f2e02144e98e071c1a04bc1a143658026381408a803106ca0d241a583471c1a385470784530c8a3cec3ea899486cb00a4025888f1a2638740ddc4791a1105f66a78e0c825b139c2708e210b26386a030c3a30571004e09680131c460d4c1ac812902560fa2009c12d002638441a383491c1e383403087f702fa19147fd417d80c21fdc09680131c220d2470683471c1e09dc49f812d01ca45aa030c1291c0e04b40098e11068e383c1a48e0d04ee06ec07280c3022a00c488087e105ee077433f86830b22125470d401380c238640098e0d025a039401882c708a501860098e0d00c2342403181291c0e04b41aa8e15069e383c37681bb01a202140618115009613543e28f1d0f3a07bc0be840f1c124804709417d8dda0d92030c12d002638341aa834f1c1e38542cf8e09081e1bb440182d31c15004e37681bb025a03940948e07010a00c40be8e2109ae004c68483bb1c324774376806087771bb43278061a36a347a009c1bb00ce04a47038085018643e441887c521a2092470c864f00260182124c54b044b11ec70f417d82fa135447e417d80ce1bb40dd812d0252381c04280c30f8a1e7486882251c2a05f4684859f1c121bec455422586a2383c13b806111f906ee0948e07044e086c7108e090b3e34240bec5571c321194663412d8252381c1248e19025a089c4ac412d8052008c025817d01ce04b470483a50376388c5668e110dfa132c07488211c2a1b2470681291c0e0214112897a825b06ec71187c3025908961248e1902fa00c48ee412d8252381c10d817d0492386401891dd0d92383403381291c0e021406180290046012c0be80e701d2032487182491c32089470d812d025604540188c4b0bfa383c0ee8591092a1a5446242498376388c0148023009605f407380e90d9238340948e07010a030c32784d51736382410d923b11e5004e009844c844b06ec71184d10052008c025817d01ce03a43648e0d00ce04a470380850256030c08a82491c32422c1128e20849306ec71186c91c1a193c26c41bb825204b40958c4b037609242fd872e8493092402588211c2a0eec20641bb849205f44108e15025a04ac094803118964a343788645243a386426c8e1b127206ec24a44d98052008c025817d01ce03a44108e150d9238340948e070186045426684d91c42174410d8b9b1c11174604290290742254a26cc067010a0892124c0290046012c0be80e701d2208470a86c91c1a019c0948e07010a04b409580c30062312c3b987810f0a1cbc71082270492386c2678593019221742e842498d1e24e2112c2270192438c735417d82fa1b24094812d009603dc47b8e1d09b6137426c8e190b66089468480f31c120fec4a442259c0e03dc70e84d91c361374710859309b6388c2cf820f0cc6167c70480f91c22383407b8e1d09b638643278a5f04920b744fa800d1c1505f64108e1502fa384c1d8822482fb006c0be84e109b2386470e80d308c211746848bc900fd05f60948e07010a030c26186c91c1a019c06490e301a6208470a81150036386c7358e2109ce137470c8e1d08c234244a9817d00fd24e624a85b90b5923f62ab8e1891ef) (ReplayFast.packedGroup 6 0x73670a8229045a259a0bdc2951c323a04322806f052a386405a817b1c2a004c7068335001a342437682bf049238120bdc2951c32136c0098071001a342405a806f1c1a1bb402588051c1e3a0432284971796385c2388e1f0a96150c702822b1c41004e14a8e19039a004c71184d110bd004e02582951c3201c40e684c3016a01bc70683350dda00346848351002605ec70a88050d8107360e68e21016a01bc70683350dda00346848351002605ec70a82951c3201c44c741cd816a01bc70683350dda00346848351002605ec70a82951c3201c402584c909ae133c70e8e231c360d64876401386a2381426182951c3201c405a800d1a12012c6b48e23039a388426484cf1c3a386c8768e8100261b648b48e08839b0a540e64351852a386400682491a1105ce1d080110096062c0b98d28869f133470d845f1c3a0034684845b13250d1e2d081ec80df01bc18cc1bb1c3901be037834f1c1e0d5c71180b50dda003468486fb12aa382c21b86831a8d01be03782951c3101be0dd8e1d00de012c26d801501cd0a560068810837700340dd40b5816a38420f1c0c3244905f66958e08816b05f405a8015009619243258e231c320d348cc40b5801a342405a80711ab102d60f18e23002a00340258319068e383433182952272039c70780b50696021c7fd8e150ff20034684847b1c3e150c6b48e491c410d1e18c8015001a3424025913508a2356219dc18b03110c660068d09052a356400687911a110a5600a800d1a12012c07284671c32223c43b41e3802a0034684804b017221da006ca5312da0a54711801500d6078c70e810b0096003426d80e71c1617ec37d83310dda167c704864904e60aec84087f90616203c70788ab06a2385214ac01500d6078c70e810b0096003426d80e70dda167c704835306b2383c70a840f12da200c705400d83c6387408580150b3e3824035804b1c320a540068e2309be039c1ab835306b238347078e151ff61fe44078d0f1a3d003670c81e31c3a25b470589ad22a61e8c006429582160054035804b0c96191c7068e2306ae442a0f1c5fb03c63814112c45f1c32152c23a8e1e83c70cec2cf8e09043a0cd403386ff0dda078c23a8e1f044a1f143ce88ab1c2a384c4c582df1c4613bc70542258992359a0f1c0891c36021470380871c1e02fc19a86ed1d02191415f83df1c2907362a18e1882f73814114895682f311942388d4c81f7413470b40f78c421902061c5bf0a0902d66848d591a121bb470883491c1a0d347118649068e383c7fd87fb10460d2c70a80f31c1202d46888011009606242ab83a107fe388205ac0f31c1203dc70e804b1c0a02d40c587c10d7d02d63768e11069238341a58e15069a388c32480b502f102e608884c48047005c00a804b00460d348a340239c12342470880130986012c07380b91c1a008c07d83fd0186490c379865b1ab1030e1d08e091a12004c0b880c50986012c2f380c30b2217fc703875f223d03ee68481931ab5030e261804b189603ec2f340239c12342405c8e0d002605c462587850186301c01180fb91a6386c2668e190cb6150c48f82cd1c3e0734951894f1269008e2ff80231c0d030e02580a48173222c7f183a11bae3852011c0c5180e16443af888c80270d5c1ac8e0d1fc63852008c04b189600a40118031002638140088e190172381c09781310186130c26a84d3099a131c7118e211c3638742d384950d1e1cbc3bf904711a6382430080a51c3e0d5c1a68359032a38347088e15052a3f8c68440c38172381c0098e0501860454011802900960c64710817b01f6388c11284eb01ce078c70e83a522b2042c7048e111a12064c4bf41e382f60c6471083bb03c638340088e190026381406183b31c1208741b243b3802227cc70c40fb802238640f18e0d0c9e0c64710817b0776004c70280c3004600a407d821d1c12167c8a28d2f1a1105ee0f18e0d002238640098e05018605ec34a8e230c9e0afc70a834b06a23844707896f1ff638743ff8837082905ee07281e31c1a0c6471080111c32004c7028115016a03dc3768e1d1c2213641a6834702f6388c70787d70c9e0eca34ac1e31c1a004c70280c3022a0d641a98e151c1e08a41d1914083c71a541a78e0f010e030c1a48e110dda004c702806506aa385411490f921d204540f18e0921b2223499982d91a11078e2cf8d090d2a0d2470886ed002638141aa8e1504520d3c707808706ae034418c8e210172381c0088e190186045486c818b0d7e459c23081e31c3a35e482346958d2a004419d4695863238841dd80131c0a008c014804b1c3a451426e8e0901ce08740858d090326004470c80131c0a030c08a90d90112116c68b43bb804600a402580e901ee039c26e8e1c86330eec7068011063238621ddc3bb1c121a5470880111c321bd4711864f002638140618e130e2603cc3644713845603ea1ddc6f51c461a5470880b91c0e004c702811503c20eec1a58e1507460ffc8b1930e87771a54708810d0022386437a8e230c9e004c702822b0172381c061802300960eec07b8e1d21d6386c4518265031620d237ac6951c22004c702822b0172381c061811500960d3447b822521b21bd40c58e09021a078413242258172381c01882248deb1a54708834d11ee004c702822b0186045486c819326661b261708d088d2b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c3d487cf0fea3a043228d151119003e1a88e05001a1344267800e804738240098e0d06a238140068d090326012c0028113004600041a78e1901d201dc01f80031c2e413432282bd25fd004e69383511c0a003468481930096384400280e9224e1ea4400806f0026383a037c7b10f3a1ea441d804b1c22008c000834f1c32001407490272072191471186fb06c622ac1848e151aee235c3b9867f0d85012e00080050222004470e402380020e840118e0d00961324710834f1c3203141a88e05000a03a40068d0921aa150c35f404b86a23814002800d1a1238741d281111c12222c7084023874203141a88e05000a03a40068d0912aa382c00883a51c12064c7d9912680230d3c70c800d1a121324265400f9c46008c7104001801e38341a88e05000a003468480110326384c70482d1253200045cd8e18800301bc000800f1c1a0044025800506a238140068d09032638240868e111c260ebc6bb82d11c160e940c580e900c60f645be90390dfe0d6a037c011000a0d44702800d1a12064c70483a5016a1afa025c00d1a120d447028005032638241d280c7000a0e941a880711c0900460378010802709d432640118002003c7068989000a03a40068d371a11003e0068d090022382c139800501d2000400987a90fea0ae40258801001e38443268e0f05760d44702898907be0adc1118e0680970044705827300261ea43fa82b900020014074800d1a12018c0b989890f79004e0088e0b001a342401e83511c0a001407480770326382423c83a480230d447028005019a003468480110096064c70483a508da385c00990d101f6021c0448e0f26de386a07dc00d1a1200141a88e05032638241d286bf01d23d1c71080b58a86031a009c00506a238140068d090096064c70483a508da385c02f80b5021a384400080e905760ae43228173002638644c582571eba388a05ac00d1a1211b470b8005019a032c0088271006a118420e8e18809700044c4806f009501c61158e21001a0fa4684406f800a0d44702821d1c120e941158e21001a34244f984771a423862025c00f1c220d44702800d20263422007c00113120d447028005021a382410e80e9001a3424031901080030014074800d1a12018c1a88e051c2a08a400090f90ff243a40258e0d074601840078f3a809701bc1a88e051c2a08a40068d0900c6001407480010f7a1ea401f8e17009600dc01e8e0b04f2001406680cb001a34240088035083a3562025c06f06a2381470a8229001a3424031800501d20004008804b218e34ac05a403f801a342401f80fa800301bc70a83511c0a00140668011010e0224000800b1c1e386c0388e0b04f6357470b80fb0f521fd403089551c1903ee00280e9001a3424008804b08da01dc1d2817c80e3001403880b59c1206ec1d24071801a342400483511c0a001407481930ccd01be1a88e051c2a08a400280e9019a00346848011074201bc7068071010e02240048e0f1c360a0405a8e171aba382c0dd83a51c12064c0ba90d3224d02d6002800d1a1202d4708811108da387205ac07100120e841a88e05045200140068d09016a0e947048193104a05d205ac00d08da3422038c3a1001a342423c800501d2003468480631c3a0e940888e0909763842037c35105663752009c00501d20d92002c013000a387414a8e19001a34240378e050456132a037c005044a3872009c0051c3a0034684801308da385a009c0fb1c1e023c0028e1d00260a5470c8071016a01bc7068335001a342437680630096107409690f90112386c270880501ce38541a980fd052a38640448e1b09c2412a096c0fb1c1e023c0028e1d052a386403880b5009604b4229880501ce38541a980fc825b1fe40068d0900c602d4376801300de383419a82951c32138470d808922321f8407280fb1c1e012c0bc8e1502f61dcc20683a107be0ae4703800f025a07720bdc0b500de383419a86ed001a34240318013052a38642708e1b01121f1c4138861000a38742748e230dfa432418484e71c42039407d8e0f1896390c3638e1f0cfe14fc2a4935682f302d40378e0d066a1bb40068d0900c6004c14a8e1909c2386c04487c710c2139c7108e551016001470e84e91c461bf43ba88ab1c86173c7098e091c3e17a40e4924481f7001470e8013052a386405a806f1c1a0cd40068d090dda018c13b85fd1cc21914404846d1c2e10747408f5d1c363804711400580260a5470c8071016a01bc7068335001a3424376804b09b6001400a80e706a6383c0bc85fd0c8a11cc07d4179800a0a5470c807109b6012c00a80e706b20732002c2951c32136c038800d1a1202d40378e0d0dda012c00281cd100a383c0bc8645209a385c01f817b107e1eb43fc807702e6432a0bdc2951c32136c0bc864508a6104c0bd8e1b1c46012c0388005039a20147078683002612120bcc17b1c36388c14a8e1909b6012c0388005039a2014707868300de383413b80b5066a3fec3fb910105ed00160bd8e1b01120a5470c84db002601c405a806f1c1a0cd4376804b02f217f400285d082f302d40378e0d066a1bb40bd8e1b01120034684806300260a5470c804b0c8a41340bc8e171c3e00fc2a590c71c0a062c0c987c11c11001600980b500de383419a800d1a121bb40318011009622b4814800507420e8c863833b1c09) (ReplayFast.packedGroup 6 0x27c0f6480f8dc61b4c3a6c5271fc91666066837705fe1a9c395862707c21674293840d1fca0d641b4869b11e6127438440cd86ee0bfc35388e711c60e0c2cc83e1080203343ca82ab0206039c2d486270a4e3f9412b874d0d3516a607d84e5249d03361bb82ff07060f8420085990d4e238c40780fb249e139448185a91fca001406682a3145516a61bb88e711c60dc42d4480f8c42189c5158a2d0cd6253c428474d8f2a122c1b845278a4e28b22d4c0a711e5149e1bb86690a4d03361bb8627019a19d442845a386ee0a8c15584a301ed149e4088a2a819b0334398924f01f60bfc353928107c216741ac8771081a168c3a390310e5d033639880fb05fe149c3a683830b3216a48189280813f0db4479809f0f2a03340658493106e3f640f59280901b0fcc59e46c78746203419b86c7101d23de3e292d10c9d23ce17f910e91db07ac28d8132919341947d048c5819e038c28248ada05e40d459040df81be1ec241fc83f20c9228e2898560912b05e44d7813d139d2236476800091173f648d5464f807603cc0cc8076810f021c19990f88c9b044428244bd8c9e193215ac5bf09fa1c3425e81030569221e17f93088e4f1c9c3958660856b12f415a84b685fb0bf431792d28ad715ac2bc8573162515ae4e4856b13892206229856690fb06bc13448778ea210741d584528133026487790fc90c3137c282485f854621761b78ef7255212b419746d18da2241452d8137163d210633c8b92907f4a2c8af483b810a164c2678f68906f0a5c150803482eb05d44f3813d138d20d628592b89063142c82792b8904b211c477482390464d9c09c81371639208e4f889b1027a2742410c679215117d62fa8dda902318849a8433d86820cf47d7480993f6278412789ae900b2eb41f58b3c8dd319e453a43ab8bc60eaa0acc14902b200d210dc21b0dd1008e08780228d8313bc36040618682018238cc7350e31200e11a92068f031e0440f4801899a4572319c1110c651ffe359901a845b1d5411647fb838222c2006c11100190fee11883fa8fcf170c71847e58c4e4d1a3f0c58726d50c8e0d683228fab1d5499247c789ca4c2a3e2c1f126251f0e35093048f6316dc92f434f83fe0d3a3d1c6a323f91e6e3a8931a8f2f1a8474b47918a164cfa028c06b00a113e613184f88f0b45ec7f74781a0e62caa3bfc01b1e351dd639b927e8e271a5c34e84e912891c4648e82e88dfb3d4469a8d388deb142c851930103d91bb602d90ae8dd303b44c146c9837e3b42363d0e90ff22e548f2434784722012102c23b024608141a346bf8b4e41c2244c6bf09122d3235fc6bf11d11b0e35692168d834e0c01345f5a58217d235fc7310b8e1afa35bc139109d1a563a1867d8b962542244c695091219f433986b68d7f122482e867c891312241798b4c8d6f00fc5a1468984c23c12244c4890d11008e26f80228913122435b8b4c891312242c28b248d6f23a496e86958cf22cea15bc29b056d1a3e2df8b36891313f4355870509122d342e486b50d6e1a3c2b485d70d291ade2e088e88d2b1e9c5a7468f8d5625044a18f728cfb2a5c1fa8027145d0d561aa902707c1091e02f82470561199e7ed8e69061e3f82327c64f18321af460f464f8d721aec60a464d983a309435b8c228c67137c90f45ff84e6010e18a80ef008644ca2fed35f0e1917ee2e18534886f10dc4898e288bb70f2c1e481688ba3187c48d45cf821a09b22dec56302423e7a2d0c3050515167e7b58ef50326368a1aac3550599152611c840c89df1a9482040f78d4603da273c5df09b3144c93c404b80961982265d1752399131e0c981951a45131610e8254898704dc09d8a3a89771d3c2ed84af8dd21e1a0ddc4e30375120e02e8243089110de04989131dce0c5477e4435803a00bc0b34415805e00cc5df8448882705740a588da87ff01748eb43fd872e0c321f4c4af07d204e409e89cc87d327b409b8b16877f13042dc849509710eee35c843487671d3c3c543af899e389a1d2c05b00ae08521b2c12711010bde1e582f686b7454494683e086a3048c0f6434f824608bc0f6433b936609a47be43198e6e498c39742f78592420a15fc6a10d4e0dd215ec969057a19e43398c04857b25a4607863312d22eaa15cc1c11da10ade933863e85571a9c17f832c82fb05740be42958d5a0a8443e42818d9e1e2213cc36b26c509de366930284af1b4c8f0424988862322116c629089e197a114c36f0d5a089627e870c83bb1c4429241d9853e243a0e6c6b3065d06ee20f849482fb0aac94c417b8b7a18520bcc179027204ec518417994ae04dc58d417582ea293409b8b1082eb04e409d8a2682e72fe42e58c1a825b24ec48c41138a164d3207ec583251103ee35382ff0d39031e732843b006a18bc18280c5892247fa05ac6a50d66009a038c105016101be3598ece80971cac39183be807f1ac4151913a80470d643f2401383f641ba008c11707461e6a007c3a3112a1f547254007899203c42c981d90fce438c42087b90906001c04b400d869a1c041ba40058dd61bcc272869c800300047068d4f001a3424708800f1ab100060008005019a19f418c400f80020cdc70a83331c1e0ce471183351c1a266481c4001800a000400780110749003e000800d00960014089800f1c3638241a78e1906a2381468480131c1a)) (q (ReplayFast.packedGroup 6 0x12e3ab834b069a012a42cc859162920364068b4f12130054484890f05921f544a94b4f8cf62cf433d925c901b19ec53a880d03b20fd456d480d8cf620325a6cb8f14812d0e1fa8ad696770fbc1f98b048eff41d415281d90e6e0e0c00a875705920f0c3bf88e711b6484c9644b3796722cae1f98a70901b203453a4b1d94ca0fcc596491b86ca246a58bc51511bd2c46152908d1cfe2b9e091816695c71cdc277459b8b8e166a410c6270e3119560f2837d0caa208412091aa844b1aac1124ad98afe20d22e9c5d311452b4627e8e4c959b02bc2e38212954b16fc73944998b8e1262370c6e10dc6039a54cc6cf0e092a5e356921a94bf313c3c44a5d8a16237a52dc76f065d295e09982490069294e1b3836d01cd29360688357146b01fc1724a2f81a2415a515c5e301cd286e26f84b8895f1d442f184ae93ff058473f468386fa1a0a4fdcdc91ee927d61618f8a93e749848ce49f1847a159a3c7c6ef0f1d27b611c903c93cf10d41ce48398b8220e22afc02706ed005e00b855e8b47005c2d142cb802e0b2a2d4c0170b51149e00b85268a33005c28c4599802e1662142c01705091bb600b86ec906f005c41b4159802e0562445c01711151c4e00b87128047005c0114347802e0d1a2fec0170bf9279600b8b80882b005c20a4365802e0d924e9c0171e55236e00b88da91bf005c46f4413802e104a4e4c01721710c6600b831884af005c12b49c7802e43b24e2c0171a1502e600b80b89373005c9c249b3802e499a0ebc01703ad26be00b9096935b005c5a8499b802e4be24ccc017222d265e00b90ea932b005c9944993802e496a4c8c01725e5263e00b90b49317005c84c4989802e49c24c1c0171e0d260600b9262814b005c052497d802e456a4bdc01715a125be00b8fd892db005c8154969802e3bea4b3c017177d240e00b890292b3005c5714371802e0dc24abc01724b1255600b924292a7005c7914949802e41a24a2c017228d039e00b80e6806b005c01a4511802e14424a1c6ad0f01250639b8962927f1cc4360493b8c5a47da48fc37d07a24afa47ac0b51ccd21ae489924e9073005c68c459ba0ba13bc12f4499815e48bc10a847f0b350a0636786ab0502126438245cd8d6602bc196454f8d5a21aa140c0170d421b3c38288391cea173434b91e90e460a02265c54f101d028600b932d03d649e424886a107be132c34d90690a02028447a491d85fe297407d40c7802e031c2218e6492330f4483a40c5818a0f7c99640c58d4a1244062869b0c4e472a2d7d2790e5216e424880c507be16ba489c01722e924160a388e691fb1b7c981482182fa2082473c01715b1238e05188f290731a84983482b8d4a23d215bc017056d10ae17d85c7015e20ac210842b244920ae00b90b5006a0f7c9614821802e2db493682fb0a31203e36f8f1884df1aac13747c3845e07fc13245fb887617ea3a6c01702ba49aa34fc0170d4e23cc17f80fb0d361cac2ce80b8855b0ab435892728d0b064c0c68c288d070a7c92a4667815e073232ec82b082119561be90ba8c831ab4941455f8e5a146418283e68ab71a9c93d928088fb1e345ef8a92859b286c1f98a98850b1ccc7b7909684bb102c9a5406b80d6196c16b8e3a8293161c12e407b8ed61c12035c06b00f60b0c142808b058e01f432a865d0292114407382cd212e1dac3b687e1209212da166c28500d601ec161808b00fa0b1c22880e70cba1954166428585860b1c03e807b0caa19740358451002a039c14282cd80d600d428b817f0716425c0f382c1252607042af428585a6196c16b8015058601ec32a865d00d60a14166922d0ed6425a166c8d7212e1dac19742858caa0b64169865b05ae0a140a4918d0d3e11f41668679064e19ec56d86850cce3974185855a859b0b4c0a4918d05b20a1432d86550d3e0b5c23e8327059a303c56e86671cba1bec2adc6831fbd0b361698149231a0b64142865b0caa1a7c03d82d705860054035847d006a0b344108677064e2b9c147868488fb302c5528c0c859b051c931839a859702347e642c18e3e1c8409942858b121d9a141cbe90b962fda0a4c2830292014c9b8841d08a6156c2a980e501a601fc0c1828505990a0e029841d05a601ac16082cb0292409c94584531d02036407280e3059a00bc14184150dea0f9a0a4c2cb00a60b4c035841d089619749b8850b0b0611f40a48285002a00d2165c053083a01ac03f80cb01a6114c16182ca88fb4a9c225c44907531abc89d42cb883a114c32a907b26e2425a160c053059601fc02982c1083a0b247af838705ae46b428b927d08a64a2c218844b00e62e2493a8569038216242c381331e72075432083a908fa20e4423874d0cf62f6a3a6c20b0cf62fb223ec47d0cf613cc5fd43a997b22fac91383a902e51906338867318022f8c5f892270b960ea461242cb883a014c9b8806b0196034c8ad8453059619542cc45a98eb2158c8af872d0b31168e288853a8b333f5497145278e5e146628d8519006907764c0816d0c81033642381dc813f0ddc353809f019a189c2938fe50d9e21aa066c09f06ee0bfc92787c30dbe1d3204fc37705fe239c471859901f6027c2ce838b019a0dbc3ca848f106d03361bb859901f63f9433b85a31455027e1bb8599249e203c06685a901f60bfc47388e3081a039c1f083e50716) (q (ReplayFast.packedGroup 6 0x218435888ae90c3060c1e5863d080a4b5a2c1c6af0b05097612e81128783044c56983c101be1ac438bc5c510ce18ee33989c88783037c321863b0e56188c00a88c302261d4c0c284050781171606f87330c3e2f3c16487d50d5e21820afc5d70c21044e0af811301be210438b85b58cf616d215ac3f11e79057e33d815e82e70e341f882cc829b171435791c7267a053415a415f8ce605cc06f8441022622e40b9850b01be00541f98a7b1fee05340af89b314c522e6089871701bd05ce33d80df022605cc38b88410b6b19cc5a241738cf60e3445c80df02e6044c38b83f10ce61ccc4c18ae10b6a4aaa4f5ca9507ea009c51649c987e20fcc0138a18930b0fd45184983968a2f6460d8beb1416282245cc0df02e6044c38b875b002a163c45c87290c4620344a9c8c312cd22e606f81130e2e4d4445c82a7115d22e606f935102261c5c48788ae90cf1d6439980150d46346c3d18867149e0e0c4e241738226037c0b982a3054e1c5c457c67b0ce60f545a2417381be1abc1e5818301be18f496b83f702261c5c40f85870ad222e433d867318362fac0b988ae9173037c399909e8e2f1d6439980150c3e0b247a68fc90faa11445e7871710c2230c35188b90de1230e154829b006922e61a6918d08362932430c015102f44ec52782a900691c5e3ac82c91f9211447a680150796495c4e48f090552346a1c8c75d113e211c40b87170721210e093929e8c4b188c31281a0875b4bbc43042b5a5b61ccc00a863b0e521c8c5d8411381be1aa442f811284f34b741bb411381be044c96e82b50e6616fc9578278856b25dc21e918b0d5213f43868843067625dc02f87590c3e0eb43998015130648d415a48678e6618845e74841854e243a406c75925cd16a6533824b049e27e22ccc0151019044e089859901be1aa400a8a4f230216a40c2880d806a26cc21e907c8b5346043548a4f0e66005440f85a920fa10744204583802a190c21e89668227044c2cc875b01be4b7435480150ad2163c96d84410b86471c3ac933d0c764ba402d90870c4a26cc0d08185203e17241e083f7115e20341f58f98858b13ec386411381be0b142c18112858b037c2cc81830d521ccc00a82c5103e41f421e8445149e21042d4481f8c4620fa162c0df0b321d643ad86a9002a207c21e844512fa293c56483cb006a0b1494285171082452c12084fb269213ac9468621050921068268f5d0e09207e0c187590b32037c354875b002a4cf431d87a30e521cac3118ac907820b14167927d2296090427d870b09d64a3227dc50109f6039a406c6731771166606f89772316017c00a843d12fa017c30f8733002a0a6c2cc47dba122492a3c1c5fd17011dfe3398ba884f3219c35584fd11720ad212ec6ab04f2005412e879b13ca3a6407344dd89ba1c1236ac9e505c9037e33980de8bfb0fbc1f68a168af727dc2b689ea81bf19e406f8bf51672076471b45378a3216ca287c3f51569110e2858566877b19cc60443ad8dae114432f433b8d421b3438242f78802100c07342258ed61c320d0c16312a505662e181a10a6e14d421d81588343170c287851102b2110c29e40df901a0bdc16483ad0efe24241de85fd044a2e6c12880df0d6a1b545ca90b1206e22941fb87db10d20e0c9ac8171034211e42fc40df901a1dfc1d6822517360bdc2fe83bd12121d5c1648763002a1c9c331833b01be1e0c5ca85038d561e0206fc2511e3e2e5485888a510d2037c952867916450cee16486630e4e20343bf83ad077a24243ab801506761e0c5ca878107da1ab433c8a928677203417b82250eb6163c3bf83ad0592198c2288fa10e5217f44848b9b04a20ef400a8f1f11860cec4f290b10e1622942768984844b0ef41d6880d0efe0b2400a8ac3172a1cec858889d2066140c35a86d70ef20fdc1c1822526b2061c4f24503901a1d5c164866308a21c9c3bf83ad15862e541de857b0a960f1c201880d002a279438585030802039a2fec679139515ee3ab82c90cc61c9c3c18b24877b1dfc1d683bd0aee2e6a1dec569101a00542fe43ad901a0bdc00a83ad0ad20fac1de857b171e17f635584fd164a17f456843ad901a0eb4202881e875b20341c683eb075a2104433c6ab184121061c683eb075a203417b83bd17121cec16487d50eae005435a87a70b92219c4208a7917561cd428587910afe20d44be88df1ada15825d5c6791709219e36c86d70b6a05bc27e8611044a0dcc16543ad9712203417b875705921d8c3ad8b8f075a1c9c331878310ce163c2a583c707ee22bc2e580df1081219e3ab82c9101a0eb439386630f0611447d08729171e1d8c00a88c313ca1c2c276886717562102433c73b0b96219a5d5c9270e524da2493c76f0e0d0ef633c89da875b2e3c40682f721622274819873b0eb61ad43bc87a7117a0fdc2e48841075a2eac2c743ad8a261b5c16487d50db21d5c00a856111862794073892712fa0eb41de47838b92155c3c149278a26249c90e876b1d312ec6376853a97570b243ab876301bd106e02f9188877b1b6436b82c9002a0ef40c380e713ca01e420d49098cf22c1219dcb9512120cea5cdc67916592e5633c8b4086770f2419d4b8f8cf22e725c4c67917612e065208b6d87ea2aca3bfc3c90efd2d561f589e0901b19e44064b5187e629ea406c75b101a0af24a9c14f0069) (ReplayFast.packedGroup 6 0x1d441d5480381a6250a2ffc10f10050ede31183b680cf0cd42ff401180ce00424aec08b1371233e1139320882b007420a421f81f2087a003c227000d031e46780c680db043c036495581124c5a47dc8fb15a9250e06c89ac925f408c4cc490f87e22a7a484ca4113560944532490587de3d8c51448fb8ae215dc55f437b86f6243a374c41302961ba247bc9a507ea26da476ca3707ea2a7a45fcaad07ea28ea45cc6b3014e3d5a45bc58f20c9130691084c0915f0b0c14546e992361ba446f41f58b3a07d2124c72d07260922433c7370a163b0c3c8814f11bd1d5e0ad837d1cfe053c2fe43c98c5247da1e1ce6f0a26237a1bdc37b0eae0f2416483c30e6e06144ae897a837742140dd85668fcf141425c42498fce09221bfc37d0e6e475c1ff82a5253109261bf81a104922602203c409080e240a430cb1120e9217e2049293076521761e8898110b920161618804893310c424c485d932a00bc473483587a2241473f480585f60a2a3ffc6e90a211e3612685f88e2f481492990f48adb2ccc2b68b1a8de32a141f98af08dd30bec4fa46c396aa273a35fc4df0de1166635f85988b6b164c47b429581520a5229bcb3b169907a60f485368b334a4c8d543d588124d2a1c0c38107a9143e2878a1907da290a287c3ef0a1d15ee1c588ec8aeb0df45ee45498aea15ea27fc549054a0a6427f454987320e7c0ae898089ff1d344c0839a888f090411e856487030fbc1c043d594960fd455e438187da287a15ac37d20ea0ad42a4908c856b0df483a924907c10abe1bf89e6855b0fc44cf429d87e228420a3c147055e1d6c15e82b501be005433d867316ea0e04358829d055a4d4482883d10e56188c2188a09253615f481781350342227c6c68bd88703051c157867b0ce62b841f68bb4855f051c15a8447002a0e041ea86a9054e262497a872b055d0f5633c81470ce60ad422383d515ad111e06f843f8d5a24bc14f836f204e0cbc17282e307a243021eac3ed0efd0e0615a83d50d561cdc8c082a7149e166497a83810e521c8c1ce81231cc50f563398679028e2d0c53842b587aa051c33c8673056a16d459c8f450cf219cc59c843d0ce62de215ac6730cf619e41ea8147056a301421f814d8882053221fc1470ce619ec5a882b587aa10fc36182b4887f10fc0a384fe887f0f5439a843f0d524aec223443f8cf21e321eac3d5028e19e433d8673087e30145a28bd90d620a7415193510ae2190c30b86230862037c5ba83790e7e2f6400a8b5111221d74284889f17d6211c2dd8f5b0a52282409a898b01524a5227fc6ad10be19cc33c8b2a887f0f543398679028e10fc27f8b3906de0a8c33344ff89fe1956399938289ff19cc33c814717e910fe0a3843f087a0f563398679028e0f5459c937f0b6a1aa497e8a2d0ce60fd454a43d58ce619ec0a383d5056b19cc33c8147088e0ad42e08f3716110ad633981470569111e0a38673139227aa21fc6730cf22cda13cc6b51179051e13c8147050b1acc90d4279888e051c00a82790c3e1d54285857f0f2220d421f8284888f13fc01f84470cf6009c44144ff888e19ec33c814709fe2eb41f58b3d0d06219a27fc4470cf619e456d802709fd17f639a8a5c890312049054447888e2a5c0a345039e66374c2338ff8888f09e40a38977088e1aa496d861f002a3f4438c4279828e09e42818d250b89140e01382798cf209e450b83ed148109e633c85fd16d9051e0a3803f04f2051c153850287530a9c1d4427984f219ec91c82790cf642522c1c1690001140e1d48146859b082c5944173859a05cc4c24279828e00fc0a388fb04f2051a27fc3f50dd1051e27f867b0cf2037c281858317a62dbc39f8805053e051c5019299026a44343ff8be68b0700544a145038cf619e42818aea828f00540a3450389fe005428144ff89fe1cdc38b80150b06195414f86790cf63044356885c8cab19e42c184ff0e2e037c00a867b10c2280c5e9829f25322eb409a92b717ce1954433c3ef0dd121862c184ff0e6e1c5c00a86ad053e21761b7832f21820b94161837d253201541b282930e0d160e38b891f09ff219c2c18ceb0b061c5c33c8b4f09fe2c541f58baa89ff22bc1b786ad09fe217458244ff87d60fcc39d89db148229e45c9886109fe2e72457c0df06de1ab439d875b15e6275c5b0813b07220a3419790c107b20baa2c1c58310cf2e5433c88b68b07160c33c88670ae20fac58a48678ae22e122c1c679169e19e438b85830d5a0dbc42e871706de1ab433c8015170a24241f98a4110c22e7445f858704c217043f089d50c1e1c1c36c895490c342c439d8667015e0a347c283910a1204d494b8b928b07037c2c1485d970e22b238bc5c50cf21c5c42e8ab3101a17f242ec3ed101a0fd4520480d9282009a38bc67b15d51b5e4bd9298828f0f4439b837d20ea39fc14c82a5028e236c48d45c58cf248622c1d00116b114be36b84510cc510f615186b110b90f060698374876f10f49c3425da496059a089c23f078d037e12e85c501be044c42085b48227037c00a85c50b06142c1e08447087e25f472389b3101a14bc94e81130b060edc38b80de8c77177c2db8f028b07044c56983c101be17141c6825d0c76160c15188ae8b071d6c2c780df087a160c28b880c8c77037c43385c510c20a8c31d486184ba17141c680df0226)))) (q (q (ReplayFast.packedGroup 6 0xa6414f82a5143209a42c78935211a362c243cd4105d110be01883d307a224d42c787370d820df494c89f506ca292c2c689f90c9a231426d82e5235641ec1a1812303da1694451442982c617f2213c2a71a350d964fa89f6856b014c8a98bc500fd016e317805a816321c425f405b9226016c0478a0a806302c44a0803120ea02c41538ed3057900c6018873702b60df483a8e7f09fe0a940a58b16850708cc537420581ca17c20e8cbbd11de48ca058c8f5006101f606880d30de5016e37589130d221a3406b8a3c80631cdc02d815b06fa247c40f8031091a01f42df9195056a0384388407d86fa1cdc0ad805b103e01f49098427091a00c448f80b1119a0ad40708a4d0b7215542d540b180fa056c02d881f06fa1cdc214815b00b6207c03e8427091a4d1402d891f02b6207c03e873706fa39fc90986570d6a02c439c813512324284741862503a107a6506912e83a3400c3ab863d0efe10e41418c1281630df439b91c280fb12340ad805b103e00c41be807d0b0e474c2438a4c80fb056c39b805b02ae39fc40f803306ca00c41be88df091a04d4850891f01621c8c3a5842f086207440e0807d034e121c2b291ab149a17241028f3903ae07a431281470bea14a4425884510fe40cc28789d683d30c0c51d41d180b6055c48f815b103e02c473f803306ca1234018837d03d2121c52685b90b5615640e88a2f182e373441582b4890f4a4c24341e9891a056c02d881f02ae247c0588723085e10c43a587391cfe00cc1b2803106fa15a42a281e9268a29320f4c15b00b6207c019848d1cfe04d4850891f02ae03840f482b5119a1ad43bf901d0a551dfe31e8529108a40cc1c087790eee2d9c45a85cb16422da231ecbcd0bea2f1c2e58be4891b056c02d881f0062247c1be815710ba123415a80e1149902c60ad8e7f00660d941be873721fe18f439792930c5a46ac15a820501a21dc405886ab20b228c23abc6730cf21dfc60488ad16d5189647d83ed180517d65e68a59171a2f942fa8b648bf70fbc5434157854a055a295c909117d0e7e54183ef178105ee126824b174904b64fe824f13c5016e295839f019e01e42fd805b0a5627041cf810b02f614ac1cf80cf00f204b42fdc37d1cfe2b9c8d54447888e2812295c37d1cfe292c83a82a502b6016c31285fb02ce27d409191ab07c64a4c119852b0c2517ee73f815b20ea0a6431282a50a2217ec0d04711a3a62932312c37d1cfe41d41528299257e056c02d8737025a059c091908d235628644b180e114ba1c42295c737264641942b288e71f2e4832223c67b0cf2280a096c57f00b7056c97b805b025a0df4430412d80b609a4295837d1cfe0ad452580d113de111c09682e8888f0df415a907501a227bc1b58299088e28aa295c05b06fa41d473f82b505320a940a781a101a2038407285110162293428285fb0a66123425c44478eaa14aa02dd2f700b5031e76a858e80b741d422382a5018e0a6439b874b00b618944c080350736286428b81232356038c94988808c4b0a945084447a0ea0a94063858f05321cdc5088981006a0e6c50c812307c6222c930844680b70df402d42e98c4a23da063c0c70d42486a063d07505320a944f3803106fa0ba41cf90c1019e031a174d07505320a941be8e7f0eae279c1aa803105d22dec52e80c7818e293252ec0e1019e0dd2526c1ed2355292e6c5919f07c5291e2d489dc947b18b4505827f0de528ee24791fe8cdf19bc8178b6a873f468c03f804f073d28c67a184b8945b42dc56e47e78116024406580d90fcd1e7e284879e8c7b18f42b34a2b86aa0ba231ec1ab0ab90926124839c8c4718f489d8622945324842404a2593f211ec23784751bc9163675f858d1efd287e87a84df0e2d25c64b885730afa296250cc6271429285e3aa86271242199250acf97162e00d24f9d093231d188e394872b0e46188c1a4839d13e616f2500c4b71d0212024e0c9c11401131e71a84c71ca127e64fc846b08e637f2230c4611b45279e4c089e690bb0244247885c832f3f040cb8ef4942300c40b38e7e8c8f191c324864b1ffd191e7dd86471f8911867dd84611f7d0016002869894171a6434d8091122528060dc839e93f3405c23c8de693ef017422449f58062007c0b345278e6e056c1be85268c9b136c32649efa34601fc0b1839e80cf09cc033937893d712ac90d452b8e6e056c1be8e7f0a561cac314862b13cf06841cd43998ce2280202dc3990736016c82f49d795020fd4572452b8a561cba436c86d03451266477820b026a12624eac08f01160cb24e7cb0107e628f21dcc6ad011e022c1dc832a92330a9c48c49c993ca1c224dcc0cb01ae0dd24d6c3f3147526ae1c482fb133f0f9c2ce83509333187c9c3499587da0fac4da498b87de0fac4d0498987d62c4a4c2c61f0e31250e90e856691db092c41a44c3944a130c4ec48c7918e23b2487c943121e2bb24c1d09111411f6e3ed8166912b0a9c0de4575912a05e44f7450f8a1e15d41c049678bca28aa4a1c3eb217924261f783ed1429231e1f783ed1421215e1f78a208c4b0fbc1f6899e837b48ac4638625037920d6523825114d51a2e48488570d162e7208fc3ab023d207e1be88348693187c40f404b8692012a418c57f10611056015841490870edc4b345d98a5a210a137c4fd04dd05262ec81488757) (ReplayFast.packedGroup 6 0xc41e8807104ba109c0f3425d86fa0d6c07280e306861394275850d005e131c15741e781861a8490d80c312820df401883d10a560f4c0f3929905be0a520f3c03107a201c41be80c30da607d434981bd204e0e5c1b281e705ca18cc5bd84b883cf43ec36484b880e306f41be815b018600c40f38071054e1aa468d8a4f04b901c601883d300e20e0214ac269126a163c243425d86aa0d0c1a786d480e300c406181e7128201c20f3c2df1b5a1b2494c407181861a840de803107a20df4295815b07a609741cb8299054a0b6c493870b00e20a542d18511092e1a5c34d862d12260c0c52b81e709f50a562c789270d4223349c484490b19097606186a102b64a6414a929900620f4c06186a1037a0df41e8825c8513267c14482e996320d3c1a842959df2058c5058913060a1a5c24781a08527278c0bd8a4884bb14ac4fa858f107e1a5c74085652526234c8d541bd86fa056c061873704ba06f414f82950aaa4a64209891a837b097406181bd10190976061837d02b600c41e8873705d20e7414f836f0d5a0cbc94c90c100aa0b9432c82930ca61ffc12e439d837a00c41e98381828e0dd2174c0c30e6e0ba41b789271f210d3e07083070b390ba6061894106fa06f426083a9097a00c41e980c306fa06f42608663028e0f44295815b0faa3e842858985091a185c31585690a8606843d89299051a0b6c493870b0a7613b421887830c6e21bc439903310d20d3c1c082e9118e1eec0bd839d07f24bc4536439d828e0e7225ec03107a20f4c061837d037a1304295858f091b0df40ad87370eaa14bc3ea8fa111921ca431592931cc627942f381eb12f600d494c804f05c90ea60618663037a00c41e8837d0a560f4c8428fa1084a25042dc862b0b3222dc53f848c86eb143c1f6839c837b00c406187370d9a189c7d082d5124e4aba061c3a900620f4c2d0814701862f046128b7f183e12f460c8b210c3a22cc43d8acf23221512061c0c3037a0a9c0ad92990296210a0dec5590b42051c01883d30bf6156406182a725320df42d0803107a20f4c1d481bd00ba11041ba455585f615121bac14715ce0f8c1f383f705da0dd47eb88b310f6435c2aa4375828e0fbc53e41bd81860a9c0de803107520df406182a707a20abc1aa803107a2030c15382af25320df42d0873723e6414439487230d62398c573804f06e90ea61d480c28ab316840a3803107a615643388bb68ab3030c153929906fa056c39b918d00ba156486e814b162e112a2acc5a1028e00c41e980c3007e2aec0a385588b43109c061455987ea29222a2c29f06fa07d41b3917083a315240e8452b9b1646ac11e83e28a2b18ac402450da49207d21bac2e51f120dd41f044c78f622932260c2c711ae07d21e1c15b0e9a078e31381e2873b29241fa8aba86eb35dc90a434f8bf22bda061c03107a6030c15e428b9d0246b434b42638d4e4452061c3c300620f4406182df05b20a2c1319299009e01fc06592ef08263e82131c5c121820d3c10b839d1f1a096c13186e10e4d0d3e2e0873703720e4c3648a170c290a2e01880c305be4a6401883d10786030c027839300fe032c06791ab10ce2b9a061c3c301863494145875506fd0a2e145829f253200c4061828b053e05741c9873702b61ba2145c0c3051600c41e9814704bf097c5c5428b8b6e00c4061815d0e6e189c1c987550e5e14540ad8559058626ba061c28b053e4a64061803107260dd41e1428b869e030c1e1803107a21d54761857f0a161e442de83970726053c14543c187f2304a1dfca5305c90d0e07282051aa50a2e20e873702b625a4246834311b641ec145830107820b921bac15b10cd0d3e1e18ad90185078e16185a08187131c01883d301864a6414f8a2d0a1a2c0a061c37d02b600c41e983d1098e0f0c39b839706ca0dd43aa84c1069e39ec3aa8a4b086a27d42c685d308a2125406183e315ce0d4402a80cf03c5030e6bb80c30d664894829805520ca246a1a7c4351632048c1a792210936474c52680e10472354a1a7cae700aa048c52585d3149a0d3c52e83bf088d130601883d307a2131c1b28375072e0df40ad83c30e6e156416a84470f2a189c52584351236015435284c120aa0efe2a2852a86eb00c41e8837d086a0d944fa839707861cdc51284810b4a114429f83430c4e0b941be837507c60f8409183bf1f110dd651284810a8635dc1a5840d04720dd472d895d0971131e26381470b6f1cdc0ad837d25320a641528a18898f051c018839310421cdc0a3862700620f444fa836507a60f0c1c985b70b1a169426d907b04ba00641cb855905aa131a2dbc5a50c0e4652263c1470f2a292c31383650b4a10d450c80550d4a4154223867b0cf215f42638ada8b4b28a4512455982b60e4c1cb873705ca15641a68a170b1a2894447800d05fe16722acc6271f410efe3598e6d077e02b401a44c18b7e1a94260455587de2a02263c4c71dde0c544fd454592e215cc1f78b8c8a573bbc26389fb062a143e50e83ef157510be2df9194878700c41e983c3057904b609689b0878700c41e8842f05be1cdc1be9299009e01fc06791ab0d82048c06781ed15ce16dc1e1442f885e0df428786831042009a287c37d02b610bc38c862b0c52068494c829f0f0619dc441448d82b6068436b442f80620f4c1e8873702b60df4360842f072e)) (q (ReplayFast.packedGroup 6 0xffe00b8b4687eb3ca433c882287df1ee41f88e2e87a7105c1d7882d012d04ce394872b02650f46299929e855f2c1c4e68251165d05ee157817a87932abc59f43c382320e9e2c988ce827b04f454d43618e860e9c40e90aa849703e418a87fd04960d821dec2170426048c99743a58ede439a13dc18b14ce16a41268b9e815720d412688ed1745015e05585c11e6e09ec02f805704dd02ae98c808f0b8e02ac27d8f3703be0e9413d40ab8d5602ac96e827a870b0e1422c84731b0909ee13d801705610ea6940872b01f50e76147801715f50e4e5ae8afa870f08cc11a8d3080fb491403e900f0de50e167c384671b050e0e922916487030d3c0f68b1886ff3a546c4818f1dc10df6220933c86f700bc00d82b086eb3eec2698fc2859f0b3c5be43658b96429c477435ba54a429447742cd8eb20b321aac5191e690d4614a8e2c86871224182c4310f450c063a0877a85fb2c1412889ca85f7107446142e98d42095c382413d958a04f450e406f9c5a01bc218847f1f390abe000888d062a3a9a0b1c38306de1ab4479896525020bfc051840305d2058a002c38312ca0abc940840105d200141b688e285d318b40f08913106e02a415542cd870e4b9214bc385052d0ade9b28bb6855f0e0c2028964852f0a5c17e42ad85922982153c6e10e89009617d8024805b006401642a580a6112214fc44913ee2ac2055c5c701563f9a14ac0af0b8e4b1414a8212853b07841f34299891e00d2144c6a50b8e3fac144429582464a7a149c243253e1c3a144c4911ef5089e113898e84ff362c0c4838b07c5097e17f810303d6078c1c58836814f1a9417f82ab015a029c0f1808b12de24bc2ce84070186122c34d410385fe1e5415581e3011602b44b7892f040a040a12ec3770d6a1aec98186f08493215c57641f585fe07d2113c305125d028624880fb123a1ca405041eb85fe4c0c37181f4813f0fbc04f41e78cf20ef2015c01d0055078e3168a3a818b005c8d74047844e20ea008c0470021028605080c50b5d00ae01582b68207040c4ae40058d4e0bfc927859d0dc200120ecc0170abd05d60ba89a883430b3458d417d87e60a720afc15f07e60ab20afc9b507ea26820adc88923e9055e139851e82a706dc2b3414ba06229442b040c38dce1b9407340318f46051a00bc01702b60dec018924700620df40ad80170e6e0f240a5815f01860a7c28a874d2531030e39b801706fa00c41e4815b0296057c0a980c325320f0c209874d004e22bc18085d7097602944e940c382b613fc1be801712f6030c878414b8062177c72c803102961cdc1be85131142177c00b874f02b6362c0f5817d02ae10a445b415f8e6e005c1be803102960f240ad815f1496076414f85150342078c4cf82f90b1e22e44b383b326b6217c48141e3954a07661be8737002e052c3a782890c4e1b7c39784cb0fe5055e3a790f50bae250a0a5c0170e9e0df40ad873707a2247c40f92bd02ae39fc01986290296149c174417da5320a9414c815b002e149c314825c82bf4a6414f81e2802f005c4a7801707a63f74018415d814a419a00bc15d1082076400b873702be13bc12f415f802e05740ec837482bb0df40ad8737006205748f386ab158e1dc42dc875107aa1e6c0a889e509f60d4489680e725520a4c1bf81ed09720f9c053924920ea0f4414a415d80620df40ad87370ea20abc2e392bd02a6057414f817d117202bc33385cd257e4a64155929106ce294c17d842b0492259c6bd827e82bb0abc2e382a700620df439b8ae303ce009c1cd89ff02ba057a157c0310ea20a9c1be815b0e6e078c14f891f0d6622e494c8a4b055e0d0c3ed80ad00ba0cbc196836712ce297c3c384091206321450d4343855e1d44285863b114226ac4cf863105f2484c4b38442855f139c17f899e852b0df439b9299055e27d41a18294854f0a9c48c86af112a12d42c7862282bf1d4450f871702be475c1d581b909010d4635586cf1cea13ec4e443438a2618c445042b5856a0b92167d2fb0ddd0a261449021052b10d417442938a2e260a140ce3f1d0e0002131d0cf1e21097694c857b12f5079e0f380268493467488d812124060384071878e83cf48142eb8a1f09f23c120a7d203029d078e00b8374829f44243c54017802e07640a3803111fa005c14f9075029e005c0ec814700620a0432041d1815e0aaa0a7c737002e07640a386a7006240ec1e8829f03a21e943a8814f03c60b8494c83930eb624d42c783ff13f219342c641e3802e0a7c0ec88b9028e1a9c1978263015a409c51a414f829e092200bc01703a30a9c0decd1b028d05ee4468e9c82c7095c34c4161859e1c1a016c02d08924baa00bc0df002d053e28587370726053c0b189131141005e0a38737085e00c400b873705024aba00bc37d02b600c439b817b002e24ec27f414b8c5a1d3c36f92130cbd005e0bd801706fa4af494c815b00621cdc49d897b03c2253200bc37d02f64af40ad80310e6e04d40b0814b02ba244c00b81bd205a07441f689bd154e3aac56541d196b627847558b96837b05ec39b803102b60df40ae814b1226005c0b08397026a4af433a837d02b61cdc0e88549109a229433781e31429005e39281e5002e1cba0bdc7830cea220a061c2d10fc901c60bd829304a229b2018c031018606f421f403180622c9c0614031837a) (q (ReplayFast.packedGroup 6 0x368a069c1451f763f040ce805d019601fc06980171f823a0c963426d895a395a0a2c05d01a632f48c3826d1e7e051417d8115024a048477a831d0643187c7cb431d844610740038e8125163ef47e1919b0b261d7a17dc01702d9051600a80d300ba461c20e86550d5e032c65e82fb028a18e4925907b01c613843898026828b032c0a288b105cd0bee069805d230e107401a82fb082909b606981dd80ba461c04681231366107435781dd0b8e080c40b938883bb01748c386af002e0772069c0d31f7e09b407f4319a3363bd2136c0d31f7e14cc7dc825b819611b43fd8da2833f0c540ad419d88ca368a0cbc1a722a5034e06989eb1b31034e2998fb90572012e2398da2800f032c0c5819f1ed6012c6d1825b032e08c41368017033e3dac0038fbf04b6012c6d181971f82067475180cb031608c40908265197a415418c81ef0f8618147e18f3f01a6395c01c80eb253e3ee41e98f0d1f790c662558ad884b7067c7b5818b000e3efc3058269033e3dac0038fbf197a0592025c0071f7e067c7b5818b197a012c09381658c161b02093c60b04d1012e0038fbf0316454c0cf8f6b02ca1824025825b0a7a013c00b812684b7012c0b28fc1000e3efc0c58ed11d46005c2be8ed31045012e0cf8f6b000e3efc0b28fc10316454c7dc80cb04b60e5475181911dea216c03f801b003e0624106904509b6255c0258bee857f0c544f9420d9f82115c7dd4165800e3efc0c5820d1da23a8a093c16902ca049c29a420d833e3dac7e0819106463bd2069c0071f7e12c40cf8f6b01a608340d2ccbd0ee1034e0038fbf033e3dac0c580cb22da368c06982670c163f040cb819d034a3a8a069d16d1b46018c0038fbf095a3ee40cf8f6b031608641178235046608c479f8fc31f6e3bd4042818f1d460c847d8849d01ea0cdc7de8417099e1efc1d74007863a001c0c590c1000e13b40cf8f6b031632f415f80d31d46431435989df218a22648b740d381a6368a15fc007050f32f464940d3831e06740698ef4800f062c65e846b1f720a1c77a800701aa038c15f8da3032e063c751805d0a660c7420e89f720f6114c29f861f0632492c1e8431d857e13b423042bf88d63ee40c580cb0129001e1438ef5033e3dac1e2846b1f7211041438ef51cae067c7b5818b019632f404a8da3031e3a8c02e82bf04ca173c3e181ef0c063cfc7e1811b000e3ef420f896c857f0d2c00b82650b9e1f0c1e89193005e049415f831d07cd0f167e081970322368c0dc8ea2863b0c747c44287833e3dac118818b01960a1c0c4919d00363a8c1e2854b1f82067403f8da2878b067c7b5823103160a1c0c4801b09da032c03f8460850f11ac7dc82871d4613b40c580cb012a368c0ce82cd9f82152c230428788d63ee4166844109da067c7b5818b019632f400a82870842108c3ba843b253d0a1e02e82cd0eb208c401a83c506963acc00b82650f86110c2ec8839050e47b2221c12107a111060c580cb17dd067e0c580cb033e368c2208ef5031a110a243c0cb012a3ee42a584551f7511060c5819f1b46032c220818b033e368c0658fc10336110e4588ea28883152c04a8fbb087f11647dc43958316032c458419f848a01cc0cf4317802e05a20b5c01702d5061622a8fbe829711b47dc40d38a963f02065c0cb1f7e034c07fc4751f81034e0658fbf01a632f40a5847908d6368c7dc810901fe041c20e85431f62395c7b584530a9614fc7e186ff0bde088477a8065030a0cdc19c83331f6e3f147d783db243906160658fbf0992020c07484f68297032c088cfbf08be3eea065c1050216395c6d1839523ea052c7e2810b1b46043c7b581051cae04447d880cb197a11ec7e083171d4610ac0c2843588e63ee20c2c533209a107402e86570ca2112c29f81848857368c2338fba862f1eac3da83171c5d0e560858da3021e3dac0cfc19f1f82167c0c581991d46152c0908eed0a66005c94f414b8216052c77683951f8210ac217c5431f8510ae1ca8fc1029604447d883390216368c0828e570072020c0878f6b01d2135c1108eed2246042c087854b0b3d0e560a58fb9021611c46d1427d87be3eba0c2d24b0dd9052e0858da302963eec0c2824b88ca3f020c2c10f1ed60614110821d1f86151c77a418582963eec26a81111f620ce40858da300c6041472b80390106043c7b580e9019e032c65e8f0f22321ef43d687b51016448c327818b0b3e10ac1258ea30a8215340c28f950a6609f44e28395253d052e0888fb10672042c6d181051cae00e4041810f1ed603a40a585430a963f0c2cf84d70442448a0a5c0d3083a41ec0888fb10672042c6d181051cae00e4041810f1ed63f040cf814b0aae3bd421784d1092e3ef2217c21d01d2448a0a5c10b1b46043c7b58fc1033e04447d8833900c6041472b808301d2033c7e185ed09ae08843f48f6903de07cc2c8814b1e7d10ae7b58da30b3e06648ce8ea2849f27a412789a6885307942ad44278512009a209c6610cca13a471e4405876e254a1bec7330d620a8c99e844506fa195421e803f0ee212d445c84a9080a01fc00b816904d2109c3388575082602ae0558808884f05a413483e9082609ee13d8a4688273a5423c8d2c880b0a8c9a88723037a46fc00b865510a1100e0c7815a8803062c0ad43c592fa0f121ffc1c904d10ade1ff838d056d) (ReplayFast.packedGroup 6 0x3cfc11781ff084a138483d8209130e228c0f64209884a138483d8e81012200bc00d8131025e158450c898c8407109404880031d4632f424b805300523a0495384a103ee461c79f88170c3e00bc0978a1483fb08347dc849703f9034e7e080cb035a01fc02980d283fb000c75181fd005107fe117931120c604a49a0860c83e706b47e08003019632f4740807f0aa6014c3b385391f7224d42348fbf09364152076c0031d4601047e0800701da08840fd85ed23b507760018ea31f8232f406584971f72148424d842509c241ec7408093000e07747e188a303e614142f4905526ee3daa0f9cfc300063a8c7e08fb90a424a9c137918512ee24d40f48679179a11c42f68da3035a3daa0eec59100063a8c00385570b4e3bd479f82230df903ae2e480450fa21ed40ee80eb02aa3daa075c22f093a395c0758da3038e1f020eec42509c241ec7408e5b02aa3dac305876322c9076e014816b997a3e9a014c16b00523f020bfc557039d05ae7df80f100063a8c02080cb02d6076c7dd84551f72460c04a8f6b036a3bd40bf87d283b703c40018ea30082065e2a18fc3008a05fe6a287d082d73efc6d180f108c2150c7e18e330f6e43a4022c0031d46001c2a5804480ab03f402a84ed1f76000c75180cb08ba11847e084a32306025472b8f6b036a081c77a87b721d21f4a07ec0fd0a863f0424b802881fb3a0420f809100063a8c00380cb1f86065c79f816b092e128424f84a300a63efc72b807f008207dc07880fd012e11243db881721d205fc18c41979d02138420f80910006125c250849f09463efc72b80f10992020c77a854b032e04a49448053102e1122041c08300063a8c00380cb022e08ac86c829106621f4416587b5040e3daa0b5cda300063a8c01d80071e7e125c2518fbf032e395c0788ef503ee05ac04b41a78a6229420b7cef5027f000c751811703f6010400387d30fa241dc3e583ef027d059e0018ea3093a055472b87b70f721ed404180ed0f9a43a43f781671e7e05bc2a581a682cf03b40018ea303f6059c0038d390a3a466c77a81b5018d05be0018ea302de151c0d3c7d31de905be7dd806900063a8c00380cb1f860dd4110911905220cc477a8237138d059e00385e90c0209541108fc282b3000c3278ea2824b000c75181f10232001c7e08893024905560018ea3093a081c72b414b80063a8c3f19176824b125c7dc4115a38a1f22011c0cb011e25247e180031d46001c01184df1ed60d1c07c82211e7e07c42c98255266a1f12022d3151de9000e0018fb9008a11bc7e040d388ae3ee2001c0d30b7e000c7dd8045018b118c7e04055892e3efa001c0451f82000c014c4751f7d000e02a8da300ba032c03f81a70052000c17d80d3197a3ed4418405580aa395c014805d008a000c0038cbd00e604547df904d0eaa0bec296934d02b60c2406282e680ab01147e084ad1f7e015408dc4771b450156256804501a606e430a4029883a0174022800301a6032c017802900aa395c6c984ad0236368c03f81b902b2184c224803f2515046e2568fbf022b011423b8fc080ab048477a81231e7e088c08a80451f82034c2f4800702ee43a43f6821b1ed606e423d8da2808b000c0698cbd008a015408d8fb900ba14cc20e82fb230e04942df86af06424e2208dc0d304b63efc30080450006161c2a58831062d015606580d3000632f46c986b300aa48847df405581a615fc06587fb1b46052c08d800300aa011420e82fb022a04840918ef51e7e112c18e411b81a6032c00185bf1b2632f4192404581961fec23080d3008a3ee42c38003095a395c299805d01a618047e1860b1ed6181c0038ae702ce125c79f8f311f7a07cc2c989a8808b032c3fd8eeb1b45000e08d80031cae082406985c10c2a01147dc811b04b63efa08dc0451f72000c72b80d3197a046c6d1847111763f0208dc0031cae080c79f805503de034c065807f034e3bd408d85e9197a12742588fbd20a63f0c2c984cf119d01160018e57095a0112023c45d1f8101160018e570412034c2e080cb0072368c1ca8614807311e47df400381a6000c0238155008e3dac0018da3008a3ee40698cbd00723f042559220807307bc01c80eb197a12ac04b90530f723f0c3f78f0a82ab170430a8f050a861182023c0031b4601147dc81ef01a607fc79f81551dea05bc02381979f7e368c23b82cc808f098407580630bd2001c302860b092e3f0c7e08fbd08ca011c2c98fbb0662234426d895682ab046c11180072352368c01c80eb0f66025a001c1db00063efc06980451f72032c1ca8fc101261704122821302aa11747dd415580ba07740aa807e800701147dc81971dea07bc00380d30bd20f140dc8f6b098a1fac3da87ed21d208740bb8003012d0f1607880ed1f7e3dac1309152808b011407580ed1b46076e0dc8f6a808b034c06581db1f820f4477a87fb008a07bc2f480071b4611b47df860b07890f460ed8fc1008a034c0f785e9000e032c2a38fc30ff6368c2368fbf0c163dac11091da83b710c406981db1dea11c46d18ad9009d076e02281ef03b607bc06985e9000e41dc3f7919b098a3cfc0ff8f6a878b3dac8ec84c482d748c48cd404f8242013c0d3816a81a7032c1e287fb1b46034c21a43c581a605167e0846f1f71034e06580d3028a0e560e08094828b0514215432388ce))))) (q (q (q (ReplayFast.packedGroup 6 0x3c639891e71f5103be077866d165903be1be8a9081db182c1c140db81b64cc453840db8cda19c453a40d3937e2a6c09d8ac481a3130c51140c3818621aa05bc0b71551032e00b83f3008d01261f58017008f012433c89d10e62011c4e140c98e62166a063cd85031a355a062c5bf1e6d030639985d081731dc439083e0816f0e745b8409da5821de204bc01715f1024e411858280ab04e409b8aee80a34304458820e809b43041de404b8096014404988110911012e028809309121a8c02680550e6605cc8c9856d0096227c42383050341024e33f814680ab16e48be80518cf22cf2026c051167a013439a859a80a30534026c5c30e6a41740b9404ba05e037c57c404993963fa41be815e808f166c4c540458a12126200fc033003e0ac201dc0a9065500e65c18017131100a62dd84288047062c00b856b0af215cc9b9400781a20d349be40038006368c21a80031b4605ac01c400380063efc07f800300463dac02581c72306430425c400380463dac00180070c16071c8c180c6800f001c0118f6b000632f40a2904d00a6454c3aa81ad254e461c25583490cc2293c00a8a15264608d44cd905a800f008c7b58cbd1f7600a40038111085605940694007800e3efc0118f6b00523eec01d81ad090e034a01dc461000f00a47dd80231ed600ec30586050c123f047e18045000e06b40ce400780463dac118804b1f7a000c75180070312362c94491d302563cfc1cd859302e901160118f6b019600a41188265030600a201dc0231ed600a41188fbb0196418c1338da30362092a014c42b00063a8c77a811700963ef47dd8419099a01a40118f6b011200ec3e8883d0f6a200424285910cfe00a47e185931e7e01140f782011cae010404b80ef013a1e4c7d8830904e20bbc7c48fae808b008c7b5822f03da006c83080c480533eec77a803b0fa21ed4014804503de01240238f3e809307bc0118f6b00063a8c04682011322395c7d8804101de025a023c0071c8900a67dd804b1f7a10642668ef50052191c226404580463dac11a80cb04d6373430180471f7d00ee0258fbd1f763bd40148419099a11340018ea3022e001c065814123364dd47e18f3f1f6e02344a486468053000c751811700963ef420c84cd000e032c4178833107a41dc242814123364dd47e18f3f1f6e02344a483df1dc9008e01180291cae00ec1438fb88077008c2358fbe8047014402a80031d46008c72b82070f6e43a405b80451f75008e01180b71f75008e028802300963ef401d8fb9082e000c751804900aa133c1108089000e032c26d854b008a3bd43e8907700ca045c41e80c90f3225fc0798fb11b46024c026836b01b502de01d843e80a300ec0a240238076008c77a8051016e152c77640b79b463ee42388fc080a3008c77a80031d46014408c8f3f046e03c2028c0231dea01447d882dd1f2a030405b803b1f720154110804b1f7a000c7518007019602e47d7833d067e09d47db8fc512aa45fc31987ef011a022c2f48e3904a902e60118ef500a23ec4198803b1f72023c05c8fc5068a3edc11e888f08b23eea05cc04b1f7a015426780031d4602e431982370bd23cfc0f883a680a3032c19b833306723edc7d78fc5011e45fa011c0c10662012c7de803b1f72105c0018ea30092015426782210112001c08b87d323821f4441e80511b4604fc72b80931f620ccc0118faf05c60c7c02b90fa812709c40258fbd05ba3e5413a8faf06360c1c33f84848047012c7de80cb066e0ccc19c8fb71f5e3f1401184df0bd21412028d0770f5e056201dc0ed00963ef402a84cf044202240018ea3000e01446d1803b01e6024c79f8237224603c604680cb0662039c26f8fc5068a0cfc13e8fb68127368c0018ea300963ef42da805480a3024c0258fbd00aa133c0018ea322a606d47e085ed00a20f0c79f4051a2a6014c02a85c9009632f40468237025203c47dd84db083a41ec01a86f50aa6014420a40f1a2a606d406240ed82de09b2049c0031d4607ec1364055812601540a2409380063a8c04984ad1cae07ec0ed409380aa3f047df811b1f863efc02a80291cae09147e0800308ba43040bf8fba80ab3f0c2a18fbb00aa117c7df40839156087c40540559f86150c7dd843f1f86032c2a18fbb095a395c1918095036a05ba014c0031d4607ec014404b8126012c041842e809703b472b804b1ed6000c75181fb0052015404981671dd9020e0258f6b01da395c0018ea303f600a404980450fa21ed40aa404b8096395c24e80831f7d03ae2c88494810701547dc809308da368c0e3804b2182395a025c0551f72024c001804b01063eec0c281c70c16031e6a180c68107024c2a18fc3010603c40758fbe8107012c04981c70a963bd42a18fc309c2000c75180fd03de07dc0938f3f1f7e1324041404b80aa012c7dc40fd80063a8c02a8fb90092065c049c0931cae03b625384a50349024e7e080031d46001c04980fd1ed607ec07680291f86045479f84971f7214840928ef5022e162a092c5a7034d045607e8f6b00063a8c0fd802902961f3409240fd822a368c7e080fd08ca3eea07ec1151b463f0423880fd1f7104567e080031d46001c06581fd084a080c7dc852103fe41140ee81f31dea082479f81151a7108268428627012208bc4cb8303054d07fe0fe80031d4632f401481ef03ee) (ReplayFast.packedGroup 6 0xe001801f8e661cc415e4003802a013c001836b13ca200c03d87028007013c00f8109033a1c74398876b06d60b840d08cdf0006192c15b814704ae0ba44e38696809f0dbc39987370b8a013a02bc3f50289013e0ce801f05c2015c16e80e30e620adc1b7876d0e661cc465680030c96192466f8ce9001a338c05b804f19020e8c66d8dd712b2339c64c86110bde19b45fb404f8e6a013c2a580bc80af1c6c390928e803f04dc0ce8731003e005415b808100ae0a3417391a506d605246198195034e279403dc88f09d201ea0d3c71b0e42038c0c383c718fa25640c98c96832b119c6604149826e0674398801f002a0adc0408057051a0b9c8d2837306d60dbc32586490292061c4f28195034233fc006847919f106862a5888f20d5065661f84e918910526398801f056e1924325819d026e0dcc00a808100ae0a3417391a50e361c841e381a1032a052462441a199fe2524381419586de0654646800d08f2321a0cac19d0e421c6c09b8731003e005415b808100ae0a3417391a5078e0dac3b58193032a1c146528233111d06560ce87210e3604dc398801f002a0adc0408057051a0b9c8d283c706e6052627482f680af0dbc38d872100ae469416d8c31194e192c3248cb1197213a44f2818718f60f1c0c982331929015e3b687330e6a1dac39b82e71872000c1bd864b061a337c05e87d90289007e0ce8731026e0dbc02b80df0222007a02bc73506e61cc41b7876d0e661dac39b807b002a037c0a3811104ae0b9c1bd830d028a0fd402b89ed017104de09b8701033a0dbc00f82db0e3a1cc43b581950292125c82686970efa051c15b41958e661cdc2398c310c6a48620a4c71d0e621dac61e8cf7197e119c3248cef056e3a0434b8146803f1ccc39a873705ce30e400f847308ce48342fb8ff0826f06841b787310e6e04dc1b98bf300f61ad4399871d0e621cd40a383b504ae052433c81e903ce19cc81b8b6b07f22ea209bc01506e61e6c03d876b0eda1c6c38f8137032a46b4500405d80ba461a0d2c36f0e6e1cc45f941a1833a1c84564419d85ae0b5461c847308f2119c66e8ce3209a337a0cbcc2b0d0a30ba0c2c76b13aa26e20b5c56f00dd030e1f580c880df172c03740a3a49a009a046d0c1116248a2045c1470eb6022c046808b002e20441bb40918eb6023600b8152811719e40458147002e13bc39992188117051c17f86a701160cb4479836d054202341d4809102d5023617f86a701160cb415088f306da0234061408b8116028c054816b018707840ef80c2810715c404141418bee05020b2c0c502ca3b5416d843d122a07620b7d24522a9059600b843d018a05943d1855e82cb1aa438684a92561056635893510e561c8c44b818502b21e2c204840706e24aa40828f7682b3225c358815925260dc40b741138ea6102c089878a8193065c0b28b85033a03245c6416586fa05920cec14702ca005c33c8b8523723dc20cbc017135a2bfa0cac5e513e24d2a0c2c6db09ba4822041c577007100260048082802300240084183801225fa0a1c009028505fe00490f882ef002486440bd817a33920bac239047634c20b7c6ab0589059e00b8a8e82cb005c21641598dba0da4383410387d6273a07dc025131d02fe05f8311062a332205fcca9061e32aa05ec8ff18dd02ee1fe8397137501060cc8040816706dc1d89109234a04ac920404183f6010411088d507da094a053c1b71b1502261288038810b48340858764810301244f1406f808a01bc432926480170a140b480af255900260ac80df02b219ec00480fb002e0222004c0851166206c0b2815901f602041fc8b210d6a002432480a72286221c1f681828013021444f80fb02b240bc414881b02ca19fc059800b001202fc05d80bd0d8a221441390e90ff2204c15d82f502ee065478b8410814f0564042881b0cd619248a18184810305640cb81650102267400b88fd15bd02060b280fb01021a8413b878102dd0286053810281130fac4924085802e05d414281a102fe214c0ac8085011248f40b380a10cf225e20b3c17f01120214429923d0caa02840b3819c8143059404080a082ff05fc07d83ed030602240428853247a24340b283f3051223820bfc90b07e205fa0d0c0fb07d605fa0cec017126105d60ba80fa832f19cc47c4185802e24da07dc15901f6051a0b2c14702b103ee0ac80fb0cf2257a07dc0fb02ca23ac8dc89068307005c48041598306056400b88e483070fcc0ac8a5482ff005c496416587e603ea0acc16502b205941f5896a82cb059449f417587d60fb4480416f87da248a0b5d28105fe0e2c1f28409018503ee00b892880b7016c07d4165802e05920b3c3f311e10596488924c82bf04e40234159802e252a06cc7350b1e24d4672408f811e024406b80d90d950556131837e82a7214433c85368297230416d89d4825b024414c407180e204b2012c025004d051663787708283112402c81cc80ab268c02a8a390276288209fc513206104de4c980e70f120d2c3844129870e1f02093c86524d104961c38a6e82373b746c1818f1d21046612789d8822b1ab45344111802e0f6207fd297084d03f6111933a805f1a8454c402b805e00aa078c1530b1d016e313805a81df03c459980ef165e2a4401f8677165901164238853008903c654880ef165e09dc07881471669)) (q (ReplayFast.packedGroup 6 0x31041e58d3d099e30cc19a817e80af013c398873500ae017c622858f09fa002a02fc003186e1cc439a876b0e6e23fc614812123f20c34613832f057e30c202bcc39036e06a462288ff1851013e005801380060892005c01300060b94399873500ae013c61e800b188617dc20e845f187d013e005804f00af002c23c805f00ae33c202fc00b08f2017c39987350016004c66180d70eda1dac20e87690bee4e2462e8cb30c8a019a06bc00b0006335423c8c3680e31ccc398873514ee2f52009c013003d003639987310e6e00345d740138006004c61b800b08f23352009c00b00e2004c37d86ff1a06196c005805f88ce33e2009c07100161ccc39a805708ce11e467c8cf1230e196c3b4805f1a0631740098cb280e3002c399873518861bfc02b845f187a30fc3b491870cb6309c02f8c491862004e19c80988017004c00580030e661c74398876b057a0b94071818b01da039424b84ad01ae1a5c32d807101c23b02076c46f08e63112072cc3d08f633ca06bc76b00060cbc06b40e38016000c398873305ca0af4164844700261c6c39a871f01c6196c03d91571f3d038e3998731057a004c00580030e3a1c6c3b5865f01ca23740718573065e31143b4808081cb1c743b5857d028e311434b84970101038e009800b00061ccc39888dd145a15cc65a8c4519ae0c5404084ad18bd004e00580030e661cc415e82eb05ca0b24009807b234a070c052c7330e620af432d84db058e0b0c05d80150e3a1dac39b80a5020a1274073869701c64b140a940e38e420d3a052c76d042e1dac001832f0e661cdc0528679169d029639987310e6e0e7c33b83c88027002c00187310e660b9415e82c905d602ec38e876b092e12b419780a5234a062c0e180130cb61a5c06bc14711ae02fc06b4013800601c407280e1186e30ec6188013185d0386001846702b6334c18a8cb0814b1ccc39a84ad0176002c001873105d60b9415e82c9058e005438d871f01c2062c0e180e317fe01c46eb80f10bd2029410c80e509ea30bc2338c9c81cb31d42338c2881c71c6c32d85430b0e1e1c462840c81c31ccc39882bd0592469205fc003017e315c628830b18a9035e39987311459035632d8d3d0066114a05dc7310e6a182c05d81b10b1d02f639887350c1641b205dc10f20b6182c28284db0e0500d639887350b1e1804381400f8e6a020c895400d851e2c32005c00b00be4dc401a82d10e621c6c38e86650e660af2005c07b017a136c01a80030e661cc423982bd08de03541688645188a30cc2a58c2b00160f2c96581c9185230bc0078c3b06b2161c4628505081a0414045853111ba10e453b400b806a1db439987310e6a1cdc223858f0c16003400580ba817b00d405e8c3c81ab1ccc38e871b0e620af41688660817b1ccc398847b057a33cc16886450a96320c05e844701da064c64d40bd8006334465f833508f633cc07a818b2596072497f8c73193641dc3e94035817a30e466e805f26e200d205ec473187102e666e84ad18b102de039807a810311cc679407b80f613c461f407b88b2119c61e407198b6119c613405788e6013e2358c42806b119c66f400d801a11cc0cb400d823630f40cc8c72800f1db439987310e6a1dac39b816900ad000e001871d0e361cdc003800d06de0dac1b992df002a039c01a82d5234a1d8c3f0855e806b000c006871b006a051c3cb876306760b5c61c8473092e337201ac1a5001b003439b8adf0e661cc433b867b1715003600380030eda1ccc39887350ed61cdc0069361006a08cc11c823d00e2044464c8c81088e0634566804e80e3000c006800726c200d4120823d0e06113c38d871f0ac208e411982190eda1ccc39a876b0fc2193403d808119c6051423580708103090411c82330eda1ccc398813513da339c64c8c910102338a03dc18b0eda1ccc39882e1127a070c03d8c2d188630bc6238c29010317bc0f8931d14d901ee23c8c9f18ee12cc643407193ee337201ac36714a612bc206400d801a000c38e871b0e420b5416d8fa10cca06142288a5326962594976400d86ce0db4001800d076600544b3400d8006001c0068cdb06121db4390876b006a07ac1f180b90636316403d808100e202dc61c87310802036205bc71d0e360b5c20940718006001c39081eb00e10206399873107822eba03dc7310e6a2e341fc8be480e31db439987310e6a1dac39b843919ba455c038816d017a05142c3882280e31c8444b8367000e1c6c3b5871f0f0a077c52980a502ba17543448d8b037500d63908034801b1c84006803592ca051a006c7310e6e0e4a003c007030e038c07080d50742000c3b687330e3a1c6c39087310e6a1cdc38f82c9055a2b249ac811305c2256412082390faa3e842b0858f0c221c0400686bf159a0a5c2ed82c1006a02b4038808100f60fd463240818e661cc439a873707ea318a03dc7330e62064c2234071984e30bc615930d1851001e001871d0e3601c406b80e5000d01c6001876d0e3a1c6c39087350e6e01c408682c91592099456080e708a21992038c0df0e42000c1648ac90eda1c7438d87310e6a01c42c7807b014a18442a1866480f71cc439b92d880e31db439987350ed601c43078615005a2512038c0030eda1ccc38e871b0e621cd43b580d9126a0b84650802d0cca1f54038888f053e2892027c1690289) (q (ReplayFast.packedGroup 6 0x1dac3b6802c801b00240e580408017002c004801b039606fc0068c7908c611bc63a801318e5003600d800b0012003c3b58003001a0b641948309037e06cc0e5818b003a0044398873711fe328466b8c89198a1b1c67683df1d262142007c2df00110036004800b003606fc0e5801d0022000c39987310e6a00cc0068add158a10e400788ff19e6015c516400f8eda319c63c8c73001e12b430a400d803a0024005801b037e1db401990fb04220044001804d18ce31b4632800d0616103c63583df18e1013600e80090016006c0df876d006643ec10881cb0022201c00688ff0006335c027830b07be3332019c0090016006c0df81b303960074008876d042e00cc05f804d00a623fc65a40538012002c00d81bf003a1db410b801100e2072c0d980330e621cdc1478a33161a31341ef88ff009d01360018c6718da0c54000403380121ccc38d87310e6a1cdc38f8add158a04f421c8c7300a6461c2b1401b803a0044005800900061db439987310e6a1dac39b82df21820134197882300ba024c6338c6d062a0b6400d82b514590076008800b0012000c3b687310e6a1dac39b8107038a0b7c0dc807f21820074029832f0036034c05f8353060e1a4c25f401b8ed6000c19787330e62319c6368c73000218d418a8adc8023002c0048033048a071400887350116002403987330e6e037c33c936d17ae281c5a08b730276068c3ee88a680231ad40058067206e002401982df038a041c0dc807f2182006c01b805305b2037c8b986790cf619cc02f8011196a32bc05e846b19650046001806919a231fc6368cbb08660042034c33700d20264629406984e64de43fb87f10625013e0018ced19ae103c6504033809e00cc2e4808b0d6a1ccc47f87a70cf6051c33c81e70d9a3042027c00b0012013c0e581bf18f2019e2b8805f8e661cd433d81470cf219cc5e986cd17a1013e00480030eda1cd439b90c105be013402e8c6d0002319c16c8c690cf60cd404c4041837e31e2019c04100661cd400580090eda1c6c39b871f00be013c026405d80121cd439b81bf02d10106019873500160024399871b0e3e020c020805f00ba33cc02991870ab9017e00487310e6a072c2c7405d8e6a020c39987371a0217ac01c84391639010639a80830016002438d871f0d9201040e5804f83661582020c7330e621cd439b858f07ea31e2019c7350116002c00480030eda1dac39b86110c1e042c0e587fb05be0b64860808d012a0cbc34784bf0f8e02fc4548c6d18e6319c63480010c6a055a016ce81096d002e005873101b200243b6876b005a337c231845908be339466e8ce30572460c0da81451932320405c87d32462081a016c00b0e6203640018ccf00121db43b5801319ba11bc2358ce519c60ae42a181c7036a41240a28ce71932320437b80f9044201943e987d10fae43a441e87b50f3a081c62c849d19c222ac20b84cf19b60ebc0438c9107be332a009c0090e661cd44ba400b80121ccc39a800b19c611ac22f8cdd12ea337a005c7350e661dac3b680090216137c005802d0bd21c7438d8731057a004c66e80b900a6454c9b8818b19be1994231835719ca039c15c80bb0432051427a8c9880271cc40058733057a0024085800308b211bc66f8ce50cb6161c5f7400b89fa004a004c00908f600240058c2b00be23fc61481a91871002e004856902e2002c0768c3c801700242b487330e361cd438f88ff0ac60174614400980823114027807b00821cd4399876b0eda00b4622804f187e01a40018c370066002c37b870d0e0e125c2808c411292133461d8009187202f46174057895a0892020c03300061ccc39a804108e6013c66b8cf30ed210742ab8c5f13ee17dc6448c7900ce32d2027c5430065010605b803300061ccc39887350e6e119c67d8cd3009e1804256858f18b6062c0ad8309062a091c65840338e361c7c06b855d009e002c27e803301ae010423d80808083038406b80570066013c00586f700061db439987350ed612b420e802d13ee17dc0a08807001e317c63c809900820cc40368ca081c3035c019800308f6335a06bc7350e66038406b871f0e361cc4027800b09fa03c420e84ad092e41343cb9187003a000c0a091570eda16ac39080bd2366085c1c040e18066002c02780d708e602f4001871b0e621cd438f8cd1193603d427e80f10b1e152c0c581c319064744639405781ae00cc027800b0e361cc439a871f00ae322c0708d050a9613f407840e188f600ca02bc00319b21ccc39a847b08ce11cc6828cfd19ea02f43b4841d194631842fb819300ad035e0708c9919ce035c019804f0016038c27e82210006333c07a80630eda1cc43b580d90356152c0c09361028a337c22d8cdd092e02e427d8ce1040e0cc472a87b281c70384019876d0e661cc439a8ce50c1e11c423280d919ba337c02e81d281c3013c01980d707f611ec67240d7806611cc381803300061db439987350ed632046678cdd0ed210742fb8c5913ee32b40a28067862a100a02bc19f196d00ce38d871f00ae158402b8c47009e002c38184fd18561cc439a858f1872062c1158065000630dc05e81c3185e30a407c82910fae43a43ce90d1000630dc00586f70ed61c1c01986450d9a1b6432d8c33066a4dec7fd8363186230d418492488067002c001876b0e0e30dc93e8e810066) (ReplayFast.packedGroup 6 0x7541fb85e90ee6081457780bd0e86172c06c92f112a222cc2b488530e96158428385968293004408783d70bd2011c0a69245029202f20a6c04707be043c0aa814d04a2430416f82e1064e2a2c0bd818d086d05362b781d50bf221944298e710179052e0088145002e04b42f4810f1eda04940238269029a288c1e6814a8137049400b809b1eda051409685e9008e09a409081518296288c0a6c24d02723a520a5c017025a3db4023856f028a17a448292691d2a092404f837710c6122408a9033236e05e204dc145002e04b42f487730136011c0a58149017202dc004c101001105262f487730b9603640a4414b8022043c1e6820482933b2c797818d031e3e4c1418dfe813700440f78145002e04b42f48773021e062c1e782050136172c06c8f2f1c8a3d8204dc0110ee60f3c2a885e9017227b410a8211127a46ac39680090292026c05490cc82930044102824122c21d2c05b8563084a222a0a0c1410021051600b8145031605a4040812c828f0d94577812b0d29051600880170283043c09ec3d7008d04de05e83e481f7089c07d413390da17e205ac10d016904b600b812701dd04ae06483f915dd049e1798010824b25cc0084121929e004208dc47f21bd0466140845906b9044e2e485cb01e302e407840ed8226117c0764113822637ca015c4150055044e6f685931ae104462e580b6821f3b54008409580221d2c2e485cb0ace02e4740809482130424501866d1411042633b839880d70424035810f08e603b60768d74821f40542c98f5880d711e4235806a8213042423c846b1bd104266ff84732031041e05e83e2811311e4093402f8192022408c4011805e004206cc24101b1030605b80c0815b0bfc1f0838907162474056812c820714ac095818881e302f4004400581e2005c00240ff9a7e11ec76440f99a7e119c75e40f18b02226a076cdf70b2637fa002c285000900be007802e818b02fc06281d681cf02dc04a40e581ca3e3c2338d8881cb117c23c8d84818f11e422f80c681c70d7c88340e19aee081428240df802e2c1a06cc5910bcd00262d6800881af16c400440d58b660022069c493001103162ee8008817f178400440bd83ca002205dc51b001102e62dd8008816f144c00440b5a56605ba058c6a70295027e1f5809e812701c4092409180520b3a045c4e901a9021e038893e80a71e348529326809717242e580b4806317242e58086805f005c0024011802e0042014c02f00520452017c029005e005c029855e80530f54014875102a100a627d8053002e39d42af801702b20ee200ec5df0011006e1c5829c800b00145f94011800a2142006c6b3015e199c71688b906de02c2002c00501be00a2002c00d06fa02440a3804b07d6003433c89610022058c002400d801a2cc4025400d8ae2051c00d873f0eba012c1f883a10172022c0068ae9113a40cc44f8847003a0aa414d80b7232e0d5200dc0bb0172012c045814701be00c40de8431051a0fc40be8aa115562a8c04980bd0722006c09a80ff001102f606f8b5f017712d405cc0170b89012e025809106fa012c00b8376816f002410584310061012e01c80170cf6012a05ac4d9001102962e381e103ca0a4a04ac5ab0011024e39d873f155502361448008810f358400440858d5e1acc05a847c810724cc00440818bd2017203fc4ab003d01ee09989b280e31614701406d837e4cba035cd6f0b26378a034c0af05fe0aac479800503c60a841b3896f03e9019e2b7813b06c9000e0018f0c80bf000c7a1405d80061b0202bc00320b9014e0018962809f000c490404d800626ba022c003249501060018e628073000c8f3403580063e42019c003114100b6001872e8053007400882a3001a00a400b867b02e500a60a68010803f000c3b8401d837a0042009c5b9001100360a380110c424d440088d1b002600443d18621158e031404186a9002e0a2c00e800d0d6a022c39e87a308620314937875d0012227c44e88472066007a006c6210d52346c3858edf0019007e045820b007222f438a401d80061e8c3548fec80373e74105847f108a3704819827880271a8c31086cd02c23e82008c679002e486414280170eb6022c0a3885902a648642b8802900220024022889e802342c448b400f80064e0a006c2dd0a0500260078003001a2e4c2cd8008801f3fa4004400d800600249c181668017000c2cd4009802e00241f991028013040c5134007802e2d02001c00d0006002c00487330e3a1c6c39882bd05b21982001c003000e118c66f40078006004c2378cdc8007002c001876b0e0e001c00587330e62003c2a58bff0579003e00580090e661c7438d8731001d001e00580090e661c7438d8731000e0034007c2bd0cc20b64672400d8016000c3b58706800f001c0058bff00061dac383801e800f150c00580090e3a001c007800d26ba00d416c8fa101090036007800b000600240c581cb038a00346838cd71912341465081170672135c0c1400f803600440038009001e073c00580030ed61c1c00487330e3a1c6c39882bd0cbe198416980a48037002c001876b0e0e001c004876d0e661cc46728c81057202ec2238145031a3262008c00903823392007c1c719c9001e9ae800b00121db438e871b0e621cd4381800f089e1984228806b10b6163c30882c705b2255c003400f8026)))) (q (q (ReplayFast.packedGroup 6 0x194008802d0006011400b80ff0a0a042c04380370206026c08f8385005e10e43458f7906ed000e00e80130006039a022c005002e3dc400b802d0022019407f85050fce15a4082837700063de434f88b900ae14dc474828d03f2004a016c065002e013c04090c1025200b402f8045041e0ddc0a1805680c700147b84045800a005c01b806d008a047c88e405f800a00b40278129218204c404080170b92007402f820f1d0a04d4197842d00ca15a400b88ef108e219403180110219018e2f984f315bd017e002806b00ca150c00e85e3005a013c8608017006e05a403c84b900be03ac03180c680f3004400b804f025203dc06a402d80d60194008804f10b604a486081310242005c01b81d5014e00b4394811f0ace01e409180b30c4203567bc855e81670014032801d0b9243040408569002e024c284859710aa21242928523087214c47944093800a04a48608081002e10b47b88143077901e6002801d0116020400b8037266e0ef406e876f14b6259c0498079122500b601b802d0136040c05b406b80ca013c09e8129006e1cb4395863f00d6199402280b3003a031c04d8102818f43040408119041e036a059c03724a202cc2b34045800a005c01b804500d901ae00b80650022013c094872b0e5a43040988543018e0394193806b0abe013c86081290262031c1938081002e1a74742837680d701942a183ab01a9013e0328481075614fc2a1811f009e039403580d5884a3a04031893880d701ac06a40e587ba4942063c065023e013c2a183db24a1027e1f589a480c3018408b815480c3039406382628077094432e92688043005c01d80210d762c2c048866d160900ee35a86bb0d7a008400b83a10ee6122404f80610a9e1a9c04f8947250e0bfc927801b0e56244c0fa834b0075018601c8ade804319240104043800a10e4064402187d60fc4087861906f21af435d87410d6a00140648439024e00845dd81451746012c1b04021808601842a7856911222adc1f985070a1200840788a12828b0fdc5dd92871571043e1f886bd0d761ad41f5810f175a153c559410f81222eec4088ab880db01b408740a7814e043a059c0b3021d02c6058810e82870e940874141829e043a09ec2d9021d04c6170810e825b0b6c087412985be043a04cc09906ed0476000811788be3e92031c8d90a86203a01ec03d00c6045a088c047132a044208bc10f007a01741ff411187e226da086c017152101d68d084df00e9040e0458077266d03fe2f184df234103f600b8ade81f300fc77840f59de2195489240f3817200d2076cb6302762bd2074c0170d8500361c180af052a4ab400640958222025206cc3f307d628da05ac6d100aa0fe426180d102be0322051cd772445026e098812f005902660059218807b00f4030402b853600aa038c2510ade0322008c0710021024e051801081230594008408b82ea0042043c12900210206049801080ef021c008407581220042010c02100210196701801080c7161400840618ec20042021c74b002100f63a48010806f1d1c00840018022043c1eb803d1d5e00dc16c82df1d4a3a8419a827321820004021937b0ce2026201bc011007a3abc69f80f500c6019407c8005021e0f3407f84730a96150c75d8e7d1d9610748c382f1045617dc01b8059083634f475080011d9a0c5419c8f66807b00441798011021e005416a8ea505b63a8413982e1079a00f43d487cf0fea3ff4766874b01f213a40408e7d00c23adc4ac815523363a2c11c8b770ec20f74019c11f0a7e00ca01ec03d0022043c00a82d51d4a0b6c750827305c234fc1eb80e901e63a5405a92452566488c1658e7d1d6e3a2c03a8ed8807b004408782d51d4a0b6c750827305c234fc01e83d708e601dc07f80f91d76152c20e8e7d02aa043492292b324460b2c2298eb71d1619141a08b9880cb0194040c0f90a9603fa032c0ff01f2004473e810f079a3abc69f80f500c6150c765822b00ca3a94168808b1d42346c76683390df6135c0bb83090616235c7544065802234fc2398ebb083a1d2c00a82b305ca106c14d863900990146008810f079a00260a28017025a17a4087805100ca04ac04d80ed10ca211c00483f9024a03f404083ff01b103f608780471e5a3b2408e8f3b01fa063c3eb8fd31bfa43443ef82df1f59002604d800881fb043c023818f05b237f2004c0110bd2043c0048b0502ca2c2c09280fd0a5210c43388999160d03f602381391fd2288a004c0110872148c294820b0a0e0f5c0238139144602e405e800881db00443a5812d002e051402880650256026c2fc85f3048a17242e580b7010615842c480d881370044087856f0279019600880510136051400b812d021e3adc78a813d00ca045c2f4810f031606440c7818d2012377c7c1918305be0b641348a6f200a3e8c7e381ef046a08bc139814320163d543f185cb01f9014604d810f00a206bc067c23104fd0146081809b028a005c0968149029604ac04185090282062c2b78d8b04fe051c12c80cf047e11fc7c990250332152c02880ec8297043c75b8f832016151c804819b008e06cc6ef85472012155c23290068293172c0414103802204b42f4810f10fa0f5c06cc0171eda05140968151008d026e008810f01361dcc1d8823d07ae040a04dc011025a005c0a2809b0296052408783cd0022) (q (ReplayFast.packedGroup 5 0x97c8dd401f91e60bfc353869b094a007a00ec0170132005c001801901fa048400e8127000a03bc01184f324d22194431884720660fb45448a8d153a46dc1a18528803b00140908019000603f4064892b161e15cc09380ef09e601440a38405003619c4583401b81761abc00980c10f4204bc24b80d68033049c1f5801b00320074010812116b6001409080c90ade0364013802b07ee041c39593510cee2d62015c005019202dc08984f3217e25440668864804f00140b580c8804300641c68121121d00761f5801902422d5a00dc3eb003500661f580190037062c093800317862e9c279838d1de6449400d85c70019006e0028003224a000407a84831c590036002800c803300141f580c9003220544228573000a0fac064812710ea0a341f9838d11de3d6c218843900361dbc05c86431481006e00280c90872021400f4019824e00641f5838d003a006c5398adf004e023400280c909e60d9200dc3eb003a0fc41f9801920660e341bc8003003600ac01880050aa240cc3a180c921561ddc1fb86b5005e00840a28bb5007a08b407d80a9005a1654340879e805f001406491a7220a2ecc01e822d01f602a40b5802d817a02e4109402b90f240cc1c78a450d72469c2e485cb005611fc00980e680572d2c30d8a43007e14da00dc0050e8603241c6801b071e09740258776803702c435382ff00360744150883700b6046c069401d80320fac1c680031746256c7d58a91003a01a45d0401d800a0e345488fab10f240cc3a180c9256a0fdc00e828d054621d46d288190776213417688ef026d007654888790b9a0bb434383bb0c2e4d3c6d24019800a0fac2b980c8802304ec0614003824a004403b8003086201942b4801703aa022c09f80190b920074913806280330484053803701ca00cc2b34011800a005c03b800300ca00ac00883ab0a8621dc20e918724a2468432d82a50bee006420483bf06ed00460158065002201dc00184310ad200b40178073027a024c3ea804102121adc06d404181561a2c334827a805f001401780110006048401b802b22ae050403b8269002e05a4030804707e60102016c0050056004403b8269002e05a400182a508920164071802d0083001409080370006455c0a0801100ee09a400b8169023a01844c580d0805f00b4001402b800611141db837d006e00ac394872b0c420102015c005005600dc00a804c805b12a403f4003802201740028065002200b407f850502161f9c043801702d20114001802f00c610e40278f290d1611cc696404f8f46266403a402f800a005c0b480650022150c2a38385005e10e4345933d055201ec9c34003800a) (ReplayFast.packedGroup 4 0x2415782fd0cfa006c20240078002001c002818b0aea19c433b83e91e5200fc1bb4007800a008c077800d0006000409a801909e619dc2fc88632066001c33880df169200ac5904007800603bc27985f910c640cc00e80f9000d007607792f10105006609a8b530e8605243bd400d8002000c0938121000a03bc09a818b15f22bf4576805515de09442b783ed1512003418080ed007a4b12006c00501de172c05c84f3001a0022000c127002e0064001801f024200740138025224a000404b83f91615000600280030032005c00f848901de009c00e80250042062c1348169224a1ae474d84f3075a0002012c01701de0484019856f07ee062c012802d005e0d6c0188b52806700140958b1e8063062c090801707ee0094017802d01de13cc00280ef0bf2051c4328825163d00be00280b9020e04dc05e872d07160be407880d7241e02fc06281010bfe138c7a0803d14de090c2298480805b0014077818b048a09440388b0f005e020c0168107071647e2017c005019201bc0774027800a062c0908003004e028c00c801701de0074070835102d200042798fe480571bec37c803a804f006400b8027001e0072013c00501de062c0b482691d1e0086128824d1445007e00e8121003e04b4050401f803a000c00f88f30d4e023c09080ad040a))) (q (ReplayFast.packedGroup 3 0xa4587804300a6288c07985cb23a9001e0488000800713b408a8001824a005c000804707d6000c0008017008e001c1f986551349001e00080170221000e0008017022200140048001001a276c3598007015e232c001801700d219a44ee803d258a0294566400d80020122004c00101d1001e0008017008e027c0658001802e001400380110001001e00281270006001c090818b0002017405a4007824e001400683a10316000c0778023000e091401e80a304d201f41c1800916a62d1418080cf0129002600284f3001240340158b0e800f001401180ef031600341d08003002a001c1288b0b161e13cc33886770e86) (q (ReplayFast.packedGroup 2 0xe40004003800a000c0928047024e03bc128856b1eda0024006847308d604ca006c2510a52213c4238088801300147b68003024a011c09380ef0ad6000401481210da2015409c80b507da1d0c50781150a9e13b435a809d24d1000e00180070131000e000800501920494023812701de15bc0038b050006) (ReplayFast.packedGroup 1 0x17000e000c1f58009000a0324001800100520fcc1bb90e50452045401a8125147e13b400980671349002600580031722003c29b40038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34828 : (runProg 6 (evenMask 217) (s34828,get4 s34828 0) p34828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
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
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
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
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h84 h93 h96 h100 h102 h107 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s34828 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3517,(R Z7759 u28 28),(R u1 Z4 1)⟩,⟨Z680,Z4889,Z680,Z680⟩,⟨(R u93 Z1590 93),Z5850,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2485,Z6877,Z2485,Z2485⟩⟩,⟨⟨Z194,Z3808,Z194,Z194⟩,⟨(R u65 Z849 65),Z5052,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1885,(R Z6194 u28 28),Z1885,Z1885⟩,⟨Z2731,Z7050,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z362 71),Z4191,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u93 Z1060 93),(R Z5344 u96 96),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u102 Z2072 102),Z6674,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2914,Z7234,Z2914,Z2914⟩⟩,⟨⟨(R u107 Z526 107),Z4654,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u121 Z1271 121),(R Z5609 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u107 Z2271 107),Z6784,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3255,Z7454,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3609,Z7824,(R u65 Z24 65)⟩,⟨(R u7 Z714 7),Z4937,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),Z5870,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2538 121),Z6898,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u102 Z286 102),Z3860,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u84 Z902 84),Z5212,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1956 102),Z6334,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u126 Z2800 126),Z7090,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4248,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1114,Z5390,Z1114,Z1114⟩,⟨Z2151,Z6726,Z2151,Z2151⟩,⟨(R u121 Z2953 121),Z7273,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z571 u28 28),Z4735,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1341,(R Z5634 u96 96),Z1341,Z1341⟩,⟨Z2325,Z6807,Z2325,Z2325⟩,⟨Z3328,(R Z7530 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3670,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z751 71),(R Z4985 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u102 Z1755 102),Z6006,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2611,Z6925,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z312 7),Z3976,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z945 84),Z5271,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u102 Z1976 102),Z6422,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2839,Z7155,Z2839,Z2839⟩⟩,⟨⟨Z462,Z4298,Z462,Z462⟩,⟨(R u7 Z1146 7),Z5407,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2219 107),Z6744,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u57 Z3029 57),Z7326,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z587,Z4784,Z587,Z587⟩,⟨Z1390,(R Z5650 u96 96),Z1390,Z1390⟩,⟨(R u126 Z2390 126),Z6831,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3385,(R Z7593 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z88,Z3757,Z88,Z88⟩,⟨Z797,Z5033,Z797,Z797⟩,⟨(R u36 Z1825 36),Z6090,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2661 u116 116),Z6981,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4055,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1013 84),Z5304,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2016 71),(R Z6546 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2863,Z7197,Z2863,Z2863⟩⟩,⟨⟨Z485,(R Z4448 u96 96),Z485,Z485⟩,⟨(R Z1203 u20 20),Z5467,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2238 107),Z6763,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7389,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4835 u96 96),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5784,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u107 Z2440 107),Z6856,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3443,(R Z7696 u28 28),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3524,Z7787,(R u1 Z12 1)⟩,⟨Z689,Z4895,Z689,Z689⟩,⟨(R u93 Z1595 93),Z5856,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2495,Z6886,Z2495,Z2495⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3823,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z856 65),Z5193,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1899 102),Z6218,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7061,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4204 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1076,(R Z5348 u96 96),Z1076,Z1076⟩,⟨(R u57 Z2089 57),Z6713,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2928 u128 128),Z7244,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z540,Z4676,Z540,Z540⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5613 u96 96),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u107 Z2278 107),Z6788,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7463,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3615,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z722 7),Z4945,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1701 65),Z5958,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),Z6905,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z290,Z3866,Z290,Z290⟩,⟨(R u84 Z906 84),Z5220,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u102 Z1961 102),Z6354,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u126 Z2809 126),Z7113,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4263 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1124 u94 94),Z5394,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6731,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),Z7279,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z575,Z4743,Z575,Z575⟩,⟨(R Z1364 u28 28),(R Z5638 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2339,Z6812,Z2339,Z2339⟩,⟨Z3351,Z7547,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z769,(R Z4989 u96 96),Z769,Z769⟩,⟨(R Z1762 u100 100),Z6026,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u52 Z2620 52),Z6931,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 Z317 7),(R Z3998 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z952 84),Z5286,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1986 7),Z6450,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2850,Z7163,Z2850,Z2850⟩⟩,⟨⟨Z470,Z4306,Z470,Z470⟩,⟨(R u71 Z1161 71),Z5411,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2223 107),Z6749,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u121 Z3046 121),Z7338,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z591,Z4792,Z591,Z591⟩,⟨(R u84 Z1422 84),Z5768,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2401,Z6835,Z2401,Z2401⟩,⟨Z3412,Z7606,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3762,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z807 u96 96),Z5038,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u36 Z1829 36),Z6118,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u52 Z2667 52),(R Z7000 u28 28),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z334,(R Z4070 u96 96),Z334,Z334⟩,⟨(R (R u84 Z1021 84) u116 116),Z5311,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u71 Z2022 71),(R Z6566 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2868,Z7204,Z2868,Z2868⟩⟩,⟨⟨Z489,(R Z4456 u96 96),Z489,Z489⟩,⟨Z1212,Z5492,Z1212,Z1212⟩,⟨Z2242,Z6767,Z2242,Z2242⟩,⟨(R (R Z3123 u116 116) u128 128),Z7407,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u93 Z641 93),Z4861,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5826,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2454,Z6860,Z2454,Z2454⟩,⟨Z3469,Z7718,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3550,Z7799,(R u1 Z16 1)⟩,⟨(R Z701 u94 94),Z4922,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5861,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2504 u128 128),Z6890,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3833,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z885 u20 20),Z5201,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 Z1905 102),(R Z6254 u28 28),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2758,Z7074,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z370 71),Z4231,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1082,Z5374,Z1082,Z1082⟩,⟨(R u121 Z2119 121),Z6717,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2940 57),(R Z7252 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z550,Z4696,Z550,Z550⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5625 u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2295,Z6795,Z2295,Z2295⟩,⟨Z3317,Z7471,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z736 71),Z4949,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1712,Z5974,Z1712,Z1712⟩,⟨Z2556,Z6911,Z2556,Z2556⟩⟩,⟨⟨Z294,Z3881,Z294,Z294⟩,⟨Z915,(R Z5240 u96 96),Z915,Z915⟩,⟨(R u102 Z1966 102),Z6374,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u126 Z2816 126),Z7124,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4283,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1129,Z5399,Z1129,Z1129⟩,⟨Z2175,Z6736,Z2175,Z2175⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7299,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z579,Z4749,Z579,Z579⟩,⟨Z1373,(R Z5642 u96 96),Z1373,Z1373⟩,⟨(R Z2346 u125 125),Z6817,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3357,(R Z7578 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z777,Z5015,Z777,Z777⟩,⟨(R u107 Z1808 107),Z6046,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2651,Z6942,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z321 71),Z4020,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z998 84),Z5292,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1993 7),Z6502,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2854,Z7177,Z2854,Z2854⟩⟩,⟨⟨Z477,Z4342,Z477,Z477⟩,⟨(R u71 Z1169 71),Z5415,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2228 107),Z6753,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7349,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z597,Z4797,Z597,Z597⟩,⟨(R u84 Z1434 84),Z5774,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2427 u43 43),(R Z6842 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3424,Z7619,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3778,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z811,Z5042,Z811,Z811⟩,⟨(R u36 Z1833 36),Z6134,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u52 (R u36 Z2672 36) 52),Z7037,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩⟩,⟨⟨(R u7 Z338 7),Z4091,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1044 u29 29),Z5319,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u36 Z2036 36),Z6610,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2875,Z7215,Z2875,Z2875⟩⟩,⟨⟨Z493,Z4570,Z493,Z493⟩,⟨Z1224,Z5497,Z1224,Z1224⟩,⟨(R u36 Z2256 36),Z6772,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7427,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z653,Z4866,Z653,Z653⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5835,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2472,Z6865,Z2472,Z2472⟩,⟨Z3489,(R Z7741 u28 28),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3569,Z7809,(R u65 Z20 65)⟩,⟨Z705,Z4932,Z705,Z705⟩,⟨(R u1 Z1672 1),Z5866,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),Z6894,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z270 u38 38),Z3841,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z892 84),Z5205,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z1952 102),(R Z6310 u28 28),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R Z2767 u125 125),Z7079,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4240,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1103,Z5378,Z1103,Z1103⟩,⟨(R u121 Z2126 121),(R Z6721 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7266,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z557,Z4716,Z557,Z557⟩,⟨(R Z1336 u94 94),(R Z5630 u96 96),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6802,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3323,Z7506,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3653,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z745 71),Z4956,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1726 36),(R Z5990 u28 28),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2596,Z6919,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z306 7),Z3885,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z938 u20 20),(R Z5244 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1972 102),Z6398,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2827,Z7145,Z2827,Z2827⟩⟩,⟨⟨Z453,Z4292,Z453,Z453⟩,⟨(R u7 Z1139 7),Z5403,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2186,Z6740,Z2186,Z2186⟩,⟨Z3018,Z7315,Z3018,Z3018⟩⟩,⟨⟨Z583,Z4774,Z583,Z583⟩,⟨Z1384,(R Z5646 u96 96),Z1384,Z1384⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6822,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3376,(R Z7589 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z785,Z5019,Z785,Z785⟩,⟨(R u52 (R u36 Z1821 36) 52),(R Z6062 u28 28),(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨Z2657,Z6966,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z326 71),Z4032,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1004 84),Z5299,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2007 71),Z6522,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2858,Z7187,Z2858,Z2858⟩⟩,⟨⟨Z481,(R Z4430 u96 96),Z481,Z481⟩,⟨(R u71 Z1175 71),(R Z5437 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2234 107),Z6758,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7372,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z621,(R Z4828 u96 96),Z621,Z621⟩,⟨(R Z1443 u96 96),Z5780,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u107 Z2434 107),(R Z6847 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3430,Z7639,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3801,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u65 Z840 65),Z5046,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u52 (R u36 Z1837 36) 52),Z6154,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R u52 (R u36 Z2680 36) 52),Z7045,(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩⟩,⟨⟨(R u7 Z342 7),Z4103,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u93 Z1051 93),Z5324,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u102 Z2058 102),Z6634,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u52 Z2884 52),Z7223,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R Z518 u43 43),Z4627,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u57 Z1239 57),Z5503,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z2260 36),Z6780,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7446 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u30 Z658 30),Z4884,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1560,Z5844,Z1560,Z1560⟩,⟨(R (R Z2480 u46 46) u64 64),Z6870,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3501,(R Z7749 u28 28),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3519,(R Z7763 u28 28),(R u1 Z5 1)⟩,⟨Z683,Z4891,Z683,Z683⟩,⟨(R u93 Z1591 93),Z5852,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2487,Z6878,Z2487,Z2487⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3818,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z851 65),Z5054,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1893 u38 38),Z6202,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2735,Z7052,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z363 71),Z4192,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u93 Z1064 93),(R Z5345 u96 96),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2076,Z6686,Z2076,Z2076⟩,⟨Z2920,Z7241,Z2920,Z2920⟩⟩,⟨⟨(R u107 Z529 107),Z4656,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5610 u96 96),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u107 Z2272 107),Z6785,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3256,Z7456,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3610,Z7827,(R u65 Z25 65)⟩,⟨(R u7 Z716 7),(R Z4939 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),Z5871,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),Z6900,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z287,Z3861,Z287,Z287⟩,⟨(R u84 Z903 84),Z5215,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u102 Z1957 102),Z6338,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u126 Z2803 126),(R Z7097 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4251,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1118,Z5391,Z1118,Z1118⟩,⟨(R (R Z2157 u46 46) u58 58),Z6727,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2955 121),Z7274,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z572 u28 28),Z4736,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1358,(R Z5635 u96 96),Z1358,Z1358⟩,⟨Z2330,(R Z6808 u28 28),Z2330,Z2330⟩,⟨Z3337,Z7534,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3696,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z754,(R Z4986 u96 96),Z754,Z754⟩,⟨(R u102 Z1756 102),Z6010,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2612 u116 116),Z6926,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3984,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z947 84),Z5274,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1977,Z6430,Z1977,Z1977⟩,⟨Z2847,Z7158,Z2847,Z2847⟩⟩,⟨⟨Z465,Z4300,Z465,Z465⟩,⟨(R u7 Z1148 7),Z5408,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2220 107),Z6745,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u57 Z3031 57),Z7327,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z588,(R Z4786 u96 96),Z588,Z588⟩,⟨Z1391,(R Z5651 u96 96),Z1391,Z1391⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6832,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3386,(R Z7594 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3758,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z799,Z5034,Z799,Z799⟩,⟨(R u52 (R u36 Z1826 36) 52),Z6102,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨(R Z2662 u116 116),Z6987,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4058,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5305,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u71 Z2018 71),(R Z6550 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2864,Z7198,Z2864,Z2864⟩⟩,⟨⟨Z486,(R Z4450 u96 96),Z486,Z486⟩,⟨(R Z1205 u20 20),Z5468,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 Z2239 107),Z6764,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7391,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z632,(R Z4836 u96 96),Z632,Z632⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5786,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u107 Z2444 107),Z6857,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3445,Z7707,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3545,Z7788,(R u1 Z13 1)⟩,⟨Z691,Z4899,Z691,Z691⟩,⟨Z1598,Z5857,Z1598,Z1598⟩,⟨Z2498,Z6887,Z2498,Z2498⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3824,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z859,(R Z5195 u96 96),Z859,Z859⟩,⟨(R u102 Z1900 102),Z6222,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7063,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),Z4215,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1077,(R Z5349 u96 96),Z1077,Z1077⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6714,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z2929 u116 116) u128 128),Z7247,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z546,Z4684,Z546,Z546⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5614 u96 96),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2280,Z6789,Z2280,Z2280⟩,⟨(R (R Z3260 u125 125) u128 128),Z7464,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3618,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z723 7),Z4946,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),Z5962,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),Z6906,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u102 Z291 102),Z3868,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z907,Z5221,Z907,Z907⟩,⟨(R u102 Z1962 102),Z6358,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7117,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4264 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1126 u94 94),Z5395,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2166,Z6732,Z2166,Z2166⟩,⟨(R u121 Z2962 121),Z7282,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z576,Z4745,Z576,Z576⟩,⟨(R Z1366 u28 28),(R Z5639 u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2342 u125 125),Z6813,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3352,Z7549,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3712,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z770,(R Z4990 u96 96),Z770,Z770⟩,⟨Z1765,Z6030,Z1765,Z1765⟩,⟨(R u52 Z2623 52),Z6938,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4000 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z958,Z5289,Z958,Z958⟩,⟨(R u7 Z1987 7),(R Z6454 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2851,Z7164,Z2851,Z2851⟩⟩,⟨⟨Z472,Z4307,Z472,Z472⟩,⟨(R u71 Z1163 71),Z5412,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2224 107),Z6750,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7339,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z592,Z4793,Z592,Z592⟩,⟨(R u84 Z1428 84),Z5770,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2404,Z6838,Z2404,Z2404⟩,⟨Z3413,Z7613,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3763,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z808 u96 96),Z5039,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u52 (R u36 Z1830 36) 52),Z6122,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R u52 Z2668 52),Z7009,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4071 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5312,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u71 Z2023 71),Z6570,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2872,Z7209,Z2872,Z2872⟩⟩,⟨⟨Z490,(R Z4463 u96 96),Z490,Z490⟩,⟨(R u84 Z1215 84),Z5494,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u36 Z2253 36),Z6768,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u126 Z3204 126),(R Z7413 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u93 Z644 93),Z4862,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5829,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2459,Z6862,Z2459,Z2459⟩,⟨Z3470,Z7723,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3551,Z7800,(R u1 Z17 1)⟩,⟨(R Z702 u94 94),(R Z4924 u96 96),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1659,Z5862,Z1659,Z1659⟩,⟨(R Z2505 u128 128),(R Z6891 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z247,Z3835,Z247,Z247⟩,⟨(R Z887 u20 20),Z5202,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1914,Z6266,Z1914,Z1914⟩,⟨Z2761,Z7075,Z2761,Z2761⟩⟩,⟨⟨Z386,Z4232,Z386,Z386⟩,⟨(R u30 Z1087 30),Z5375,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6718,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z2941 57),(R Z7253 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z551,Z4700,Z551,Z551⟩,⟨Z1317,(R Z5626 u96 96),Z1317,Z1317⟩,⟨Z2310,Z6798,Z2310,Z2310⟩,⟨Z3319,Z7480,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3647,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z739 71),Z4950,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 Z1714 36),Z5978,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2560,Z6912,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z302 7),Z3882,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z917,(R Z5241 u96 96),Z917,Z917⟩,⟨(R u102 Z1968 102),Z6382,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7130 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z436,Z4286,Z436,Z436⟩,⟨(R u7 Z1132 7),Z5400,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2177,Z6737,Z2177,Z2177⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7300,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z580,Z4750,Z580,Z580⟩,⟨Z1375,(R Z5643 u96 96),Z1375,Z1375⟩,⟨(R Z2347 u125 125),Z6818,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3372,Z7583,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z779,Z5016,Z779,Z779⟩,⟨(R Z1814 u100 100),Z6050,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2652,Z6953,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z322 71),Z4022,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z999 84),Z5295,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1995 7),Z6506,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2855,Z7182,Z2855,Z2855⟩⟩,⟨⟨Z478,Z4348,Z478,Z478⟩,⟨(R u71 Z1171 71),Z5416,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2230 107),(R Z6754 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u121 Z3057 121),(R Z7355 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z598,Z4798,Z598,Z598⟩,⟨(R u84 Z1435 84),Z5776,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u107 Z2428 107),(R Z6843 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3425,Z7623,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z141,Z3782,Z141,Z141⟩,⟨(R u1 Z814 1),Z5043,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z6138,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R u52 (R u36 Z2674 36) 52),Z7040,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩⟩,⟨⟨(R u7 Z339 7),Z4094,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1046,Z5321,Z1046,Z1046⟩,⟨(R u36 Z2047 36),Z6614,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2876,Z7216,Z2876,Z2876⟩⟩,⟨⟨Z499,Z4582,Z499,Z499⟩,⟨(R u84 Z1227 84),Z5498,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u36 Z2257 36),Z6773,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3211,Z7437,Z3211,Z3211⟩⟩,⟨⟨Z654,Z4867,Z654,Z654⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5837,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6866,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3491,(R Z7743 u28 28),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,Z7812,(R u65 Z21 65)⟩,⟨(R u7 Z707 7),Z4934,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1677 1),Z5867,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2512 57),Z6895,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z271 u38 38),Z3854,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u84 Z894 84),Z5206,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z1953 102),Z6318,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R Z2769 u125 125),Z7081,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4243,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1105,Z5379,Z1105,Z1105⟩,⟨(R u121 Z2128 121),Z6723,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2949 121),Z7267,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z559,Z4724,Z559,Z559⟩,⟨(R Z1337 u94 94),(R Z5631 u96 96),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6803,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3325,Z7507,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3661,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z746 71),(R Z4981 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1743 102),Z5994,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2607 u116 116),Z6920,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z308 7),Z3947,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z940 u20 20),(R Z5245 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1973 102),Z6406,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2830,Z7147,Z2830,Z2830⟩⟩,⟨⟨Z456,Z4294,Z456,Z456⟩,⟨(R u7 Z1141 7),Z5404,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2187,Z6741,Z2187,Z2187⟩,⟨(R u57 Z3019 57),Z7316,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z584,Z4778,Z584,Z584⟩,⟨Z1386,(R Z5647 u96 96),Z1386,Z1386⟩,⟨(R u126 Z2384 126),Z6823,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3378,(R Z7590 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3752,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z788,Z5020,Z788,Z788⟩,⟨(R u36 Z1822 36),Z6074,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2658,Z6967,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z327 71),Z4038,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1007 84),Z5300,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2010 71),(R Z6534 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2859,(R Z7192 u28 28),Z2859,Z2859⟩⟩,⟨⟨Z482,(R Z4444 u96 96),Z482,Z482⟩,⟨Z1182,(R Z5440 u96 96),Z1182,Z1182⟩,⟨(R u107 Z2235 107),Z6759,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3071,Z7378,Z3071,Z3071⟩⟩,⟨⟨(R Z624 u29 29),(R Z4832 u96 96),(R Z624 u29 29),(R Z624 u29 29)⟩,⟨(R u93 Z1484 93),Z5781,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2435,Z6848,Z2435,Z2435⟩,⟨Z3437,(R Z7651 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3803,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u65 Z843 65),Z5048,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z6178,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨(R u52 (R u36 Z2683 36) 52),Z7046,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩⟩,⟨⟨(R u7 Z343 7),Z4112,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u93 Z1054 93),Z5325,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u102 Z2059 102),Z6638,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u52 Z2885 52),Z7226,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R Z519 u43 43),Z4628,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u121 Z1265 121),Z5504,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2261,Z6781,Z2261,Z2261⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7448 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z663,Z4886,Z663,Z663⟩,⟨(R Z1574 u29 29),Z5845,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2481,Z6871,Z2481,Z2481⟩,⟨Z3503,(R Z7750 u28 28),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3521,Z7771,(R u1 Z6 1)⟩,⟨Z685,Z4892,Z685,Z685⟩,⟨(R u93 Z1592 93),Z5854,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2489,Z6884,Z2489,Z2489⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3821,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z853 65),Z5055,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1894 u38 38),Z6206,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7056,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),Z4196,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u93 Z1067 93),(R Z5346 u96 96),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z2081 u100 100),Z6690,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z2925 u116 116) u128 128),Z7242,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u107 Z535 107),Z4666,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u121 Z1276 121),(R Z5611 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2274 107),Z6786,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3257,Z7458,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3611,Z7843,(R u65 Z26 65)⟩,⟨(R u7 Z719 7),Z4942,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),Z5872,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),Z6903,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u102 Z288 102),Z3863,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u84 Z904 84),Z5216,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1959 102),Z6346,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7102,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4255,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1121,Z5392,Z1121,Z1121⟩,⟨(R (R Z2159 u46 46) u58 58),Z6728,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2956 121),Z7275,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z573,(R Z4738 u96 96),Z573,Z573⟩,⟨(R Z1362 u28 28),(R Z5636 u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2334,Z6810,Z2334,Z2334⟩,⟨Z3339,Z7539,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z758,(R Z4987 u96 96),Z758,Z758⟩,⟨(R u102 Z1757 102),Z6014,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2613,Z6927,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z315 7),Z3986,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z948 84),Z5275,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1981 7),Z6434,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2848,Z7160,Z2848,Z2848⟩⟩,⟨⟨Z467,Z4303,Z467,Z467⟩,⟨(R u7 Z1149 7),Z5409,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2221 107),Z6747,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u57 Z3033 57),Z7331,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z589,Z4789,Z589,Z589⟩,⟨Z1392,(R Z5652 u96 96),Z1392,Z1392⟩,⟨(R u126 Z2393 126),Z6833,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3388,(R Z7596 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3759,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z805 u96 96),Z5036,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u36 Z1827 36),Z6110,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2663 u116 116),Z6988,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4059,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5308,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2019 71),(R Z6554 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2865,Z7202,Z2865,Z2865⟩⟩,⟨⟨Z487,(R Z4451 u96 96),Z487,Z487⟩,⟨(R Z1207 u20 20),Z5471,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u107 Z2240 107),Z6765,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3120 u128 128),Z7394,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4837 u96 96),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5788,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u107 Z2446 107),Z6858,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3446,Z7713,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3546,Z7790,(R u1 Z14 1)⟩,⟨Z693,Z4901,Z693,Z693⟩,⟨(R Z1604 u96 96),Z5858,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R Z2501 u128 128),Z6888,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3825,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z864,Z5198,Z864,Z864⟩,⟨(R u102 Z1902 102),Z6230,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2746,Z7064,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z368 71),Z4223,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u30 Z1078 30),(R Z5350 u96 96),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 Z2115 121),Z6715,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z7249 u28 28),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z547,Z4686,Z547,Z547⟩,⟨Z1288,(R Z5615 u96 96),Z1288,Z1288⟩,⟨Z2281,Z6790,Z2281,Z2281⟩,⟨(R (R Z3261 u125 125) u128 128),Z7465,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z725 7),Z4947,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),Z5966,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2550 121),Z6909,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u102 Z292 102),Z3875,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z908,(R Z5237 u96 96),Z908,Z908⟩,⟨(R u102 Z1963 102),(R Z6362 u28 28),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u126 Z2813 126),Z7121,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4275,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1127 u94 94),Z5397,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2171,Z6733,Z2171,Z2171⟩,⟨(R u121 Z2963 121),Z7283,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z577,Z4746,Z577,Z577⟩,⟨Z1370,(R Z5640 u96 96),Z1370,Z1370⟩,⟨(R Z2344 u125 125),Z6814,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3353,Z7557,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z771,Z5013,Z771,Z771⟩,⟨(R Z1791 u43 43),Z6038,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2626,Z6939,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z319 71),Z4010,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z969,Z5290,Z969,Z969⟩,⟨(R u7 Z1990 7),Z6478,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2852,Z7166,Z2852,Z2852⟩⟩,⟨⟨Z473,Z4308,Z473,Z473⟩,⟨(R u71 Z1165 71),Z5413,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2225 107),Z6751,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u121 Z3048 121),Z7345,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z594,Z4794,Z594,Z594⟩,⟨(R u84 Z1429 84),Z5772,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2423 u43 43),(R Z6840 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3415,Z7614,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3764,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z809 u96 96),Z5040,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u36 Z1831 36),Z6126,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u52 (R u36 Z2669 36) 52),Z7018,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4072 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1023,(R Z5314 u96 96),Z1023,Z1023⟩,⟨Z2030,Z6586,Z2030,Z2030⟩,⟨Z2873,Z7210,Z2873,Z2873⟩⟩,⟨⟨Z491,(R Z4464 u96 96),Z491,Z491⟩,⟨(R u84 Z1220 84),Z5495,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2254,(R Z6769 u28 28),Z2254,Z2254⟩,⟨(R u126 Z3205 126),Z7416,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z647,Z4863,Z647,Z647⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5830,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2461,Z6863,Z2461,Z2461⟩,⟨Z3471,Z7726,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3563,Z7803,(R u1 Z18 1)⟩,⟨(R Z703 u94 94),Z4927,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1663 1),Z5864,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2506 u128 128),Z6892,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z268,Z3837,Z268,Z268⟩,⟨(R Z888 u20 20),Z5203,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1923,Z6294,Z1923,Z1923⟩,⟨Z2764,Z7077,Z2764,Z2764⟩⟩,⟨⟨Z387,Z4235,Z387,Z387⟩,⟨Z1088,Z5376,Z1088,Z1088⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6719,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z2945 57),Z7260,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z553,Z4702,Z553,Z553⟩,⟨Z1322,(R Z5628 u96 96),Z1322,Z1322⟩,⟨(R (R Z2316 u46 46) u61 61),Z6799,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3321,(R Z7491 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z740 71),Z4951,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u36 Z1715 36),Z5982,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u52 Z2576 52),Z6913,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u7 Z304 7),Z3883,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z928,(R Z5242 u96 96),Z928,Z928⟩,⟨(R u102 Z1969 102),Z6386,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2825,(R Z7132 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z440,Z4288,Z440,Z440⟩,⟨(R u7 Z1135 7),Z5401,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2183,(R Z6738 u28 28),Z2183,Z2183⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7303,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z581,Z4768,Z581,Z581⟩,⟨Z1378,(R Z5644 u96 96),Z1378,Z1378⟩,⟨(R u126 Z2377 126),(R Z6819 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3373,Z7587,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3737,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z780,Z5017,Z780,Z780⟩,⟨(R u36 Z1819 36),Z6054,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2655,Z6959,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z324 71),Z4026,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1001 84),Z5296,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1996 7),Z6514,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2856,Z7183,Z2856,Z2856⟩⟩,⟨⟨Z479,Z4350,Z479,Z479⟩,⟨(R u71 Z1172 71),Z5417,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2232 107),Z6756,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7365,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z599,Z4803,Z599,Z599⟩,⟨Z1436,Z5777,Z1436,Z1436⟩,⟨(R u107 Z2432 107),(R Z6844 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3427,(R Z7633 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3795,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u1 Z817 1),Z5044,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u52 (R u36 Z1835 36) 52),Z6142,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨(R u52 Z2677 52),Z7041,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z340 7),Z4098,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1047 u29 29),Z5322,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u36 Z2048 36),Z6618,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2877,(R Z7217 u28 28),Z2877,Z2877⟩⟩,⟨⟨Z514,Z4584,Z514,Z514⟩,⟨(R Z1232 u96 96),Z5500,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2258,Z6774,Z2258,Z2258⟩,⟨Z3231,Z7440,Z3231,Z3231⟩⟩,⟨⟨(R u30 Z655 30),Z4878,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5840,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6868,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3498,(R Z7744 u28 28),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,Z7819,(R u65 Z22 65)⟩,⟨(R u7 Z710 7),Z4935,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1689 65),Z5868,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),Z6896,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R Z272 u38 38),Z3858,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z897,Z5207,Z897,Z897⟩,⟨(R u102 Z1954 102),Z6322,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2770 u125 125),Z7083,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u1 Z402 1),Z4244,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1106,Z5380,Z1106,Z1106⟩,⟨Z2136,Z6724,Z2136,Z2136⟩,⟨(R u121 Z2951 121),Z7269,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z561,Z4727,Z561,Z561⟩,⟨(R Z1339 u94 94),(R Z5632 u96 96),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2322,Z6805,Z2322,Z2322⟩,⟨Z3326,Z7516,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3663,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z748 71),(R Z4983 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1744 102),Z5998,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2608 u116 116),Z6921,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),Z3963,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z942 u20 20),(R Z5246 u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u102 Z1974 102),(R Z6410 u28 28),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2836,Z7153,Z2836,Z2836⟩⟩,⟨⟨Z459,Z4295,Z459,Z459⟩,⟨(R u7 Z1143 7),Z5405,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2188,Z6742,Z2188,Z2188⟩,⟨(R u57 Z3020 57),Z7320,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z585,Z4781,Z585,Z585⟩,⟨Z1388,(R Z5648 u96 96),Z1388,Z1388⟩,⟨(R u126 Z2386 126),Z6824,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3382,(R Z7591 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3754,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z791,Z5030,Z791,Z791⟩,⟨(R u36 Z1823 36),Z6082,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2659,(R Z6972 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z328 71),Z4042,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1008 84),Z5301,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2012 71),(R Z6538 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2860,Z7194,Z2860,Z2860⟩⟩,⟨⟨Z483,(R Z4446 u96 96),Z483,Z483⟩,⟨Z1184,(R Z5441 u96 96),Z1184,Z1184⟩,⟨(R u107 Z2236 107),Z6760,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7383,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4833 u96 96),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1485 93),Z5782,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u107 Z2438 107),Z6849,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3439,Z7678,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3805,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u65 Z845 65),Z5049,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1840 36),Z6182,(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R u52 (R Z2688 u20 20) 52),Z7048,(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩⟩,⟨⟨(R u7 Z344 7),Z4114,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1056,Z5326,Z1056,Z1056⟩,⟨(R u102 Z2070 102),Z6642,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2888,Z7227,Z2888,Z2888⟩⟩,⟨⟨Z522,Z4644,Z522,Z522⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5505,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u36 Z2262 36),Z6782,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R Z3237 u61 61),(R Z7449 u28 28),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u30 Z669 30),Z4887,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1578,Z5848,Z1578,Z1578⟩,⟨Z2482,Z6874,Z2482,Z2482⟩,⟨Z3505,(R Z7751 u28 28),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3522,Z7777,(R u1 Z7 1)⟩,⟨Z687,Z4893,Z687,Z687⟩,⟨(R u93 Z1594 93),Z5855,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2491,Z6885,Z2491,Z2491⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3822,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z854 65),Z5056,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1898 102),Z6214,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7060,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4203 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1072,(R Z5347 u96 96),Z1072,Z1072⟩,⟨Z2083,Z6698,Z2083,Z2083⟩,⟨(R (R Z2926 u116 116) u128 128),Z7243,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u107 Z538 107),Z4674,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u121 Z1277 121),(R Z5612 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2275 107),Z6787,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7461,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z720 7),Z4944,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),Z5954,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2544 121),Z6904,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u102 Z289 102),Z3864,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 Z905 84),Z5219,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u102 Z1960 102),Z6350,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u126 Z2807 126),Z7107,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4262 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1123 u94 94),Z5393,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6730,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2957 121),Z7278,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z574,Z4741,Z574,Z574⟩,⟨(R Z1363 u28 28),(R Z5637 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2336,Z6811,Z2336,Z2336⟩,⟨Z3341,Z7541,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z764,(R Z4988 u96 96),Z764,Z764⟩,⟨Z1758,Z6018,Z1758,Z1758⟩,⟨(R u52 Z2619 52),Z6928,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u7 Z316 7),Z3988,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z950 84),Z5276,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1984 7),Z6446,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2849,Z7162,Z2849,Z2849⟩⟩,⟨⟨Z469,Z4304,Z469,Z469⟩,⟨(R u71 Z1158 71),Z5410,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2222 107),Z6748,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 Z3045 121),Z7335,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z590,Z4791,Z590,Z590⟩,⟨Z1393,Z5766,Z1393,Z1393⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6834,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3390,Z7600,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3760,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z806,Z5037,Z806,Z806⟩,⟨(R u52 (R u36 Z1828 36) 52),Z6114,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R Z2664 u116 116),(R Z6994 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4060,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5310,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u71 Z2021 71),(R Z6558 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2866,Z7203,Z2866,Z2866⟩⟩,⟨⟨Z488,(R Z4452 u96 96),Z488,Z488⟩,⟨(R u84 Z1209 84),Z5486,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u107 Z2241 107),Z6766,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3121 u116 116),Z7404,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u93 Z637 93),Z4860,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5825,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2451,Z6859,Z2451,Z2451⟩,⟨Z3449,Z7714,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3547,Z7798,(R u1 Z15 1)⟩,⟨(R Z699 u94 94),Z4921,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1614,Z5860,Z1614,Z1614⟩,⟨(R Z2503 u128 128),Z6889,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3830,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z882,Z5200,Z882,Z882⟩,⟨(R u102 Z1903 102),Z6234,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2757,Z7073,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z369 71),Z4230,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1079,(R Z5351 u96 96),Z1079,Z1079⟩,⟨(R u121 Z2117 121),Z6716,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2939 57),(R Z7250 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z548,Z4688,Z548,Z548⟩,⟨(R u30 Z1305 30),(R Z5616 u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2294 u100 100),Z6794,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R Z3263 u125 125),Z7469,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z733 71),Z4948,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1706,Z5970,Z1706,Z1706⟩,⟨(R u121 Z2551 121),Z6910,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u102 Z293 102),Z3880,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z910,(R Z5239 u96 96),Z910,Z910⟩,⟨(R u102 Z1965 102),Z6370,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7123,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4276,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1128 u94 94),Z5398,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2173,Z6735,Z2173,Z2173⟩,⟨(R (R u121 Z2964 121) u125 125),Z7284,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z578,Z4748,Z578,Z578⟩,⟨Z1372,(R Z5641 u96 96),Z1372,Z1372⟩,⟨(R Z2345 u125 125),Z6815,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3355,(R Z7568 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z774,Z5014,Z774,Z774⟩,⟨(R u107 Z1805 107),Z6042,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2632,Z6940,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z320 71),Z4012,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z997 84),Z5291,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1992 7),(R Z6494 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2853,Z7176,Z2853,Z2853⟩⟩,⟨⟨Z476,(R Z4318 u96 96),Z476,Z476⟩,⟨(R u71 Z1167 71),Z5414,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2226 107),Z6752,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u121 Z3055 121),Z7348,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z595,Z4796,Z595,Z595⟩,⟨Z1430,Z5773,Z1430,Z1430⟩,⟨(R Z2426 u43 43),(R Z6841 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3422,Z7618,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3775,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z810 u96 96),Z5041,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u52 (R u36 Z1832 36) 52),(R Z6130 u28 28),(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨(R u52 Z2671 52),Z7030,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u7 Z337 7),Z4084,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1030,Z5317,Z1030,Z1030⟩,⟨(R u36 Z2035 36),Z6602,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2874,Z7211,Z2874,Z2874⟩⟩,⟨⟨Z492,Z4562,Z492,Z492⟩,⟨(R u84 Z1221 84),Z5496,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2255,Z6771,Z2255,Z2255⟩,⟨(R u126 Z3207 126),Z7418,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z652,Z4865,Z652,Z652⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5832,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2463,Z6864,Z2463,Z2463⟩,⟨Z3472,Z7729,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3564,Z7808,(R u65 Z19 65)⟩,⟨(R Z704 u94 94),Z4931,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u1 Z1666 1),Z5865,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z6893,Z2507,Z2507⟩⟩,⟨⟨(R Z269 u38 38),Z3840,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z891 84),Z5204,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z1951 102),Z6298,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2766 u125 125),Z7078,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4236,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u30 Z1090 30),Z5377,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6720,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z2947 57),Z7265,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z555,Z4704,Z555,Z555⟩,⟨Z1328,(R Z5629 u96 96),Z1328,Z1328⟩,⟨(R (R Z2318 u46 46) u61 61),Z6800,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3322,(R Z7502 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z35,Z35⟩,⟨(R u71 Z742 71),(R Z4953 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1720,Z5986,Z1720,Z1720⟩,⟨(R (R Z2585 u54 54) u58 58),Z6916,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z305 7),Z3884,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z935,(R Z5243 u96 96),Z935,Z935⟩,⟨(R u102 Z1971 102),Z6390,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2826,Z7140,Z2826,Z2826⟩⟩,⟨⟨Z452,Z4291,Z452,Z452⟩,⟨(R u7 Z1137 7),Z5402,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2185,Z6739,Z2185,Z2185⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7307,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z582,(R Z4771 u96 96),Z582,Z582⟩,⟨Z1379,(R Z5645 u96 96),Z1379,Z1379⟩,⟨(R u126 Z2380 126),Z6821,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3375,(R Z7588 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3738,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z783,Z5018,Z783,Z783⟩,⟨(R u36 Z1820 36),Z6058,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2656,(R Z6961 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z325 71),Z4030,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1002 84),Z5298,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1997 7),Z6518,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2857,Z7184,Z2857,Z2857⟩⟩,⟨⟨Z480,Z4352,Z480,Z480⟩,⟨(R u71 Z1174 71),(R Z5436 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2233 107),Z6757,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 Z3059 121),Z7370,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z620 u29 29),Z4807,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u84 Z1440 84),Z5778,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u107 Z2433 107),(R Z6845 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3428,Z7638,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3800,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u1 Z823 1),Z5045,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1836 36),Z6150,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u52 (R u36 Z2678 36) 52),Z7042,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩⟩,⟨⟨(R u7 Z341 7),Z4102,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1049 u29 29),Z5323,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z2054 u38 38),Z6626,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2878,Z7222,Z2878,Z2878⟩⟩,⟨⟨(R Z515 u43 43),Z4622,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1235,Z5502,Z1235,Z1235⟩,⟨(R u36 Z2259 36),Z6778,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7445 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z657,Z4883,Z657,Z657⟩,⟨Z1553,Z5841,Z1553,Z1553⟩,⟨(R (R Z2478 u46 46) u64 64),Z6869,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3500,(R Z7748 u28 28),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,Z7823,(R u65 Z23 65)⟩,⟨(R u7 Z713 7),Z4936,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),Z5869,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),Z6897,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z285,Z3859,Z285,Z285⟩,⟨(R u84 Z901 84),(R Z5209 u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u102 Z1955 102),Z6330,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2771 u125 125),Z7084,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z405 1),Z4246,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1108,Z5381,Z1108,Z1108⟩,⟨Z2140,Z6725,Z2140,Z2140⟩,⟨(R u121 Z2952 121),Z7271,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z564,Z4734,Z564,Z564⟩,⟨(R Z1340 u94 94),(R Z5633 u96 96),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2323,Z6806,Z2323,Z2323⟩,⟨Z3327,(R Z7525 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z749 71),(R Z4984 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1746,Z6002,Z1746,Z1746⟩,⟨(R Z2610 u116 116),Z6924,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z310 7),Z3974,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z943,Z5270,Z943,Z943⟩,⟨(R u102 Z1975 102),Z6418,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2837,Z7154,Z2837,Z2837⟩⟩,⟨⟨Z461,Z4296,Z461,Z461⟩,⟨(R u7 Z1145 7),Z5406,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2217 107),Z6743,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u57 Z3022 57),(R Z7322 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z586,Z4782,Z586,Z586⟩,⟨Z1389,(R Z5649 u96 96),Z1389,Z1389⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6826,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3384,(R Z7592 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z795,Z5031,Z795,Z795⟩,⟨(R u52 (R u36 Z1824 36) 52),Z6086,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R Z2660 u116 116),Z6977,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4046,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1010 84),Z5302,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2013 71),(R Z6542 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2862,Z7195,Z2862,Z2862⟩⟩,⟨⟨Z484,(R Z4447 u96 96),Z484,Z484⟩,⟨Z1197,Z5466,Z1197,Z1197⟩,⟨(R u107 Z2237 107),Z6761,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3107,Z7388,Z3107,Z3107⟩⟩,⟨⟨(R u93 Z628 93),(R Z4834 u96 96),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1487 93),Z5783,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u107 Z2439 107),Z6851,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3441,(R Z7691 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3806,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u65 Z847 65),Z5051,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,Z6190,Z1871,Z1871⟩,⟨Z2719,Z7049,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z361 71),Z4116,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u93 Z1058 93),(R Z5342 u96 96),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u102 Z2071 102),Z6650,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u52 Z2897 52),Z7233,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u107 Z523 107),Z4650,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u121 Z1270 121),Z5506,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u107 Z2269 107),(R Z6783 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3254,(R Z7450 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z679,Z4888,Z679,Z679⟩,⟨(R Z1579 u29 29),Z5849,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2484,Z6875,Z2484,Z2484⟩,⟨Z3506,(R Z7753 u28 28),Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34828 ok34828)
