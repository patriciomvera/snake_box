import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s35152 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195163) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 1116991671687872523) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874311) (lf 8855446047466539712540) (lf 57729796874311) (lf 57729796874311)) (node (lf 123710025212113) (lf 9150593983432754987092) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 614411) (lf 3342667) (lf 614411) (lf 614411)) (node (lf 33538393350187) (lf 136348502523976) (lf 33538393350187) (lf 33538393350187)) (node (lf 7449747535) (lf 8634112148975479734316) (lf 7449747535) (lf 7449747535)) (node (lf 9076870067985174806694) (lf 7969660047360073564168) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013723795) (lf 3375481) (lf 12013723795) (lf 12013723795)) (node (lf 3959840787) (lf 1053968763756265483) (lf 3959840787) (lf 3959840787)) (node (lf 990910679573217476) (lf 981886985562701882) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 132507192090855) (lf 8781397857995132813332) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 85232590831888008332066826) (lf 981870490002604060) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 174826577149998) (lf 8855446045267516456984) (lf 174826577149998) (lf 174826577149998)) (node (lf 136903762026649) (lf 8265096210403906191418) (lf 136903762026649) (lf 136903762026649)) (lf 16712130791))) (node (node (node (lf 1138823) (lf 3326247) (lf 1138823) (lf 1138823)) (node (lf 12148121765) (lf 119858981978123) (lf 12148121765) (lf 12148121765)) (node (lf 99135754527527676485861384) (lf 9150395803058917769260) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15772475619) (lf 8634112174264247173210) (lf 15772475619) (lf 15772475619))) (node (node (lf 253969) (lf 3490133) (lf 253969) (lf 253969)) (node (lf 1062946280693907596) (lf 963886877550231636) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040845519) (lf 837768491569725492) (lf 16040845519) (lf 16040845519)) (node (lf 16712016103) (lf 7674737322161552801800) (lf 16712016103) (lf 16712016103))) (node (node (lf 117110136316053) (lf 98965106622475) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148162724) (lf 702645109585575960) (lf 12148162724) (lf 12148162724)) (node (lf 122610110881991) (lf 963882482657837132) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129856913457) (lf 6272586621870053474326) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1279055281468424212) (lf 94567060275244) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1556656) (lf 9150359765465805717532) (lf 1556656) (lf 1556656)) (node (lf 122610379350171) (lf 1117004865827602504) (lf 122610379350171) (lf 122610379350171)) (lf 16712122584))) (node (node (node (lf 4630814725) (lf 3522869) (lf 4630814725) (lf 4630814725)) (node (lf 11208532105) (lf 102263641669690) (lf 11208532105) (lf 11208532105)) (node (lf 8634058124478226456714) (lf 8855274919476792344620) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 129757540286628) (lf 909808496844292116) (lf 129757540286628) (lf 129757540286628))) (node (node (lf 1695883) (lf 3440993) (lf 1695883) (lf 1695883)) (node (lf 12819243183) (lf 981902375571374166) (lf 12819243183) (lf 12819243183)) (node (lf 1080987069898670284) (lf 8265060178308352278580) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 131407411765419) (lf 7453151215494289850380) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10256777031044682629126) (lf 83572212432920) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8120606745) (lf 8264952076524132401176) (lf 8120606745) (lf 8120606745)) (node (lf 9076798002144061472918) (lf 1053959972763549782) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1085498367650955440) (lf 7969786163542802956324) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 6375596055) (lf 1035922481624170540) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 1053942378832674844) (lf 1613893) (lf 1613893)) (node (lf 15101304989) (lf 1080987063388209224) (lf 15101304989) (lf 15101304989)) (lf 16510730430))) (node (node (node (lf 1237127) (lf 3195205) (lf 1237127) (lf 1237127)) (node (lf 58827831877675) (lf 1116994970222805003) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871749) (lf 9150503889449974857772) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407277777063) (lf 1044949471014486096) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11879456909) (lf 3539307) (lf 11879456909) (lf 11879456909)) (node (lf 11879702701) (lf 1035947767908483083) (lf 11879702701) (lf 11879702701)) (node (lf 14430134419) (lf 8634058110177997701172) (lf 14430134419) (lf 14430134419)) (node (lf 15906726093) (lf 7969759128750899150860) (lf 15906726093) (lf 15906726093))) (node (node (lf 48929945346057) (lf 1116976279800709144) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015911276715) (lf 8043618169236979400728) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526426865737) (lf 1117024661198012528) (lf 66526426865737) (lf 66526426865737)) (node (lf 111830139851395718072385586) (lf 7969885260326791331908) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 15100780697) (lf 918833289358835764) (lf 15100780697) (lf 15100780697)) (node (lf 98531217821735768226848774) (lf 8265060165114212745244) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025162911) (lf 8855419052257054507084) (lf 123710025162911) (lf 123710025162911)) (lf 3293449)))) (node (node (node (node (lf 155659) (lf 3375389) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 102266796335162) (lf 15235113123) (lf 15235113123)) (node (lf 57729259986953) (lf 9150666010240467468316) (lf 57729259986953) (lf 57729259986953)) (node (lf 15101321425) (lf 8265123247394833252438) (lf 15101321425) (lf 15101321425))) (node (node (lf 1663115) (lf 3457357) (lf 1663115) (lf 1663115)) (node (lf 33538393350157) (lf 963882479772155980) (lf 33538393350157) (lf 33538393350157)) (node (lf 6375989319) (lf 9150666019036560490540) (lf 6375989319) (lf 6375989319)) (node (lf 66527500755017) (lf 7969669054559328321544) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7748434236364146507923) (lf 3473785) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 1117019159478976523) (lf 12148170899) (lf 12148170899)) (node (lf 990910679573102740) (lf 1080966177365033018) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16175194319) (lf 7453367392674450538516) (lf 16175194319) (lf 16175194319))) (node (node (lf 102814874558611) (lf 1080949681536499740) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325103) (lf 6641602571436743295004) (lf 12819325103) (lf 12819325103)) (node (lf 9150593986187843240088) (lf 9150548933142830039098) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 2023639))) (node (node (node (lf 1204363) (lf 3375405) (lf 1204363) (lf 1204363)) (node (lf 10847144907794593103878) (lf 123157517262944) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979607107) (lf 954863188104085548) (lf 58829979607107) (lf 58829979607107)) (node (lf 15772442787) (lf 9150666047623862812768) (lf 15772442787) (lf 15772442787))) (node (node (lf 385031) (lf 3342681) (lf 385031) (lf 385031)) (node (lf 3288719403) (lf 981901276328181844) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192781) (lf 8633913994989921583156) (lf 62128917192781) (lf 62128917192781)) (node (lf 1925227) (lf 7969930263337716285448) (lf 1925227) (lf 1925227))) (node (node (lf 6641530511650192507012) (lf 702645113813434392) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015642841255) (lf 6641602569237720039448) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804250415255) (lf 1053954475205410892) (lf 135804250415255) (lf 135804250415255)) (node (lf 13577312605488510992464) (lf 7969885235038023893014) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10537361557) (lf 918828891312324652) (lf 10537361557) (lf 10537361557)) (node (lf 5033746499) (lf 7527082315773431414812) (lf 5033746499) (lf 5033746499)) (node (lf 122610245001371) (lf 1080980466318344264) (lf 122610245001371) (lf 122610245001371)) (lf 1007707))) (node (node (node (lf 13221568645) (lf 3359035) (lf 13221568645) (lf 13221568645)) (node (lf 15637733513) (lf 954865384644313146) (lf 15637733513) (lf 15637733513)) (node (lf 44535388921925) (lf 963864884029227052) (lf 44535388921925) (lf 44535388921925)) (node (lf 61029942616135) (lf 909811794976522266) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433759) (lf 3359079) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 1008923970718318603) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069898670224) (lf 9150503893848021368884) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1071986469458493610) (lf 8559955859918876213260) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 118208171548823) (lf 954846689523597323) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638710399019) (lf 100065759264792) (lf 34638710399019) (lf 34638710399019)) (node (lf 48934106603593) (lf 1053962171786805338) (lf 48934106603593) (lf 48934106603593)) (node (lf 958547) (lf 8560226089090658467876) (lf 958547) (lf 958547))) (node (node (lf 1564831) (lf 1080958477897957420) (lf 1564831) (lf 1564831)) (node (lf 13758931139) (lf 7822257242551085383708) (lf 13758931139) (lf 13758931139)) (node (lf 8265136760400524181660) (lf 1080992560946430024) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3187075))) (node (node (node (lf 40133852209157) (lf 3227975) (lf 40133852209157) (lf 40133852209157)) (node (lf 102816082665643) (lf 117656804573256) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724033677) (lf 8634031084182186917932) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407143526599) (lf 5460866824533992112136) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14026940553) (lf 3285391) (lf 14026940553) (lf 14026940553)) (node (lf 1450157) (lf 1080983766665396314) (lf 1450157) (lf 1450157)) (node (lf 1744981) (lf 8855446060660679245876) (lf 1744981) (lf 1744981)) (node (lf 16175177901) (lf 7674737324360576057356) (lf 16175177901) (lf 16175177901))) (node (node (lf 5972893705) (lf 810733698323546123) (lf 5972893705) (lf 5972893705)) (node (lf 104466155454618) (lf 981868287690866712) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332287234073) (lf 981886979388538938) (lf 53332287234073) (lf 53332287234073)) (node (lf 1859795) (lf 8191291225207982391364) (lf 1859795) (lf 1859795))) (node (node (lf 1253521) (lf 981883680853491723) (lf 1253521) (lf 1253521)) (node (lf 127008023044291) (lf 7896161312436369653788) (lf 127008023044291) (lf 127008023044291)) (node (lf 122610245099679) (lf 9150593979034708475980) (lf 122610245099679) (lf 122610245099679)) (lf 3211535)))) (node (node (node (node (lf 548883) (lf 3522845) (lf 548883) (lf 548883)) (node (lf 11611185315) (lf 112162400952396) (lf 11611185315) (lf 11611185315)) (node (lf 57730333745221) (lf 7527082324569524437036) (lf 57730333745221) (lf 57730333745221)) (node (lf 15101272273) (lf 8855446079352376918102) (lf 15101272273) (lf 15101272273))) (node (node (lf 80999653353768227677749252) (lf 3211601) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90673421238059478307651596) (lf 1035940071326973963) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027448519) (lf 954863188640956468) (lf 14027448519) (lf 14027448519)) (node (lf 1621361843598311496) (lf 7231862342004387381256) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 46732801155093) (lf 3375485) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550824099) (lf 1117021358502264843) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 117659958689864) (lf 48934106488855) (lf 48934106488855)) (node (lf 131407411994799) (lf 7969885233938512265236) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 120409073868947) (lf 1116978478823964700) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564855) (lf 7527046286976412385308) (lf 1564855) (lf 1564855)) (node (lf 1794139) (lf 9150593969139103825978) (lf 1794139) (lf 1794139)) (lf 16577650871))) (node (node (node (lf 1597587) (lf 3522861) (lf 1597587) (lf 1597587)) (node (lf 15503515811) (lf 128655075369066) (lf 15503515811) (lf 15503515811)) (node (lf 99740291233317385788735498) (lf 1035927981396901932) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15235326117) (lf 972852294557827080) (lf 15235326117) (lf 15235326117))) (node (node (lf 81605370723245044590002182) (lf 3473755) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 1035944471856726100) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461298487312) (lf 954862082686779444) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 109412288176133265261609034) (lf 5682263784414951669772) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 7822230220957683957892) (lf 810731504870522904) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802505322663) (lf 7822194189957278826520) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068487) (lf 1008922876978135124) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507192074449) (lf 7010528444612839030810) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10537312397) (lf 963864887317676076) (lf 10537312397) (lf 10537312397)) (node (lf 14161584323) (lf 8855247889082935050268) (lf 14161584323) (lf 14161584323)) (node (lf 990912328639266970) (lf 1053959967663112264) (lf 990912328639266970) (lf 990912328639266970)) (lf 1711434936395595836))) (node (node (node (lf 11074183301) (lf 3506491) (lf 11074183301) (lf 11074183301)) (node (lf 15637815433) (lf 981886979388424203) (lf 15637815433) (lf 15637815433)) (node (lf 44535388872717) (lf 1116987273641525292) (lf 44535388872717) (lf 44535388872717)) (node (lf 56631493189671) (lf 936857581996605510) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1187857) (lf 3228009) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 1053959967663112203) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 8634031088580233429044) (lf 6107603027) (lf 6107603027)) (node (lf 7584194667) (lf 7674521151578461880332) (lf 7584194667) (lf 7584194667))) (node (node (lf 6715326495144419672198) (lf 981868290979348504) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638576115739) (lf 981884784526180376) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526963769431) (lf 1053965470321688672) (lf 66526963769431) (lf 66526963769431)) (node (lf 974931) (lf 8560081977201117233194) (lf 974931) (lf 974931))) (node (node (lf 14966579355) (lf 100067638149131) (lf 14966579355) (lf 14966579355)) (node (lf 14295801989) (lf 9150422815860589019164) (lf 14295801989) (lf 14295801989)) (node (lf 53332690001951) (lf 8265096220299510841420) (lf 53332690001951) (lf 53332690001951)) (lf 3318163))) (node (node (node (lf 9740205143286557491204) (lf 3408201) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 129205167022243) (lf 123154631229512) (lf 129205167022243) (lf 129205167022243)) (node (lf 8707800064226900869260) (lf 9150548925446248644652) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 135805726941351) (lf 7674476113383164837896) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1204243) (lf 3408241) (lf 1204243) (lf 1204243)) (node (lf 16174686381) (lf 1035951066443415563) (lf 16174686381) (lf 16174686381)) (node (lf 12544308436063486509076) (lf 9150620987438333214772) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1957999) (lf 8560226075896518934540) (lf 1957999) (lf 1957999))) (node (node (lf 119307280507017) (lf 837755296490422283) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094124085) (lf 7896161310237346398232) (lf 4094124085) (lf 4094124085)) (node (lf 123709622509781) (lf 1080966172667084858) (lf 123709622509781) (lf 123709622509781)) (node (lf 991349) (lf 8560226107782356140102) (lf 991349) (lf 991349))) (node (node (lf 1335331) (lf 1035926877187244043) (lf 1335331) (lf 1335331)) (node (lf 1035945575395639430) (lf 9150539909450900865052) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 14967038111) (lf 8043744303011894837332) (lf 14967038111) (lf 14967038111)) (lf 3326223)))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 1138821) (lf 1138821)) (node (lf 11611185285) (lf 116560447496276) (lf 11611185285) (lf 11611185285)) (node (lf 48933703852041) (lf 8264952087519248678956) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892579) (lf 9150639020528540401750) (lf 1892579) (lf 1892579))) (node (node (lf 7526974222789667537028) (lf 3375445) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739125925) (lf 1080976068271767559) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966972619) (lf 1035927981933772852) (lf 14966972619) (lf 14966972619)) (node (lf 16712016103) (lf 7453367386077380771848) (lf 16712016103) (lf 16712016103))) (node (node (lf 117110136283283) (lf 3473789) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094074901) (lf 6346382606463792283672) (lf 4094074901) (lf 4094074901)) (node (lf 103367511432038939215151174) (lf 128655075131464) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16040911023) (lf 7969930269934786052116) (lf 16040911023) (lf 16040911023))) (node (node (lf 8043618171440365453450) (lf 100067101212683) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325103) (lf 8264916049926136627228) (lf 12819325103) (lf 12819325103)) (node (lf 12765696389844702937114) (lf 9150666026733141884986) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 8121032793))) (node (node (node (lf 872488965) (lf 3260721) (lf 872488965) (lf 872488965)) (node (lf 127005875298467) (lf 131953610063883) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314800843) (lf 837764093523214380) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906414757) (lf 936825696159399948) (lf 15906414757) (lf 15906414757))) (node (node (lf 1433745) (lf 3318163) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 1080980468130512980) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353741) (lf 1035926877187407924) (lf 132506252353741) (lf 132506252353741)) (node (lf 131407546245323) (lf 6493920523659648335884) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10256524826167014998022) (lf 100065759813656) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1107989974220161174) (lf 819754098428903448) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798002144061571270) (lf 1117009268035223636) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132506789224625) (lf 7674755346455666966554) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2080595991) (lf 981879286095626284) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 918834390011314204) (lf 15235342531) (lf 15235342531)) (node (lf 14832853197) (lf 1053962166686400584) (lf 14832853197) (lf 14832853197)) (lf 16577847487))) (node (node (node (lf 188423) (lf 3277119) (lf 188423) (lf 188423)) (node (lf 127554490237064) (lf 1053944574500093963) (lf 127554490237064) (lf 127554490237064)) (node (lf 12249124497688531337228) (lf 8265060173910305767468) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 108203214782563847118798886) (lf 972888578441543754) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5435957257) (lf 3391851) (lf 5435957257) (lf 5435957257)) (node (lf 11216124826914795126800) (lf 1117010363385823243) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916739) (lf 8855401024664405458996) (lf 14295916739) (lf 14295916739)) (node (lf 7584194605) (lf 7969687071156861091852) (lf 7584194605) (lf 7584194605))) (node (node (lf 7896026205551422750854) (lf 1053925882802143243) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 94905178124558541550665754) (lf 1080963976328511512) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426882073) (lf 1080990366620844134) (lf 66526426882073) (lf 66526426882073)) (node (lf 1007667) (lf 8560262121186212380714) (lf 1007667) (lf 1007667))) (node (node (lf 1302685) (lf 98965106786356) (lf 1302685) (lf 1302685)) (node (lf 56630687883331) (lf 1080949679992668188) (lf 56630687883331) (lf 56630687883331)) (node (lf 123710025195735) (lf 8265105227498765598796) (lf 123710025195735) (lf 123710025195735)) (lf 3178761))) (node (node (node (lf 1138699) (lf 3195211) (lf 1138699) (lf 1138699)) (node (lf 8633913990596238000266) (lf 128649974579211) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1695823) (lf 9150566939844758159404) (lf 1695823) (lf 1695823)) (node (lf 9076870068535266394278) (lf 5682263782215928414216) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403094675) (lf 3506545) (lf 10403094675) (lf 10403094675)) (node (lf 16174686353) (lf 1080987065200279648) (lf 16174686353) (lf 16174686353)) (node (lf 121510599237829) (lf 102266795786298) (lf 121510599237829) (lf 121510599237829)) (node (lf 110620845065368920025317422) (lf 7969669061156398088212) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 972861642219094152) (lf 918820090991050763) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094074909) (lf 8265105198911463276568) (lf 4094074909) (lf 4094074909)) (node (lf 123709622509721) (lf 8265060181606887161914) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121147495) (lf 8560226109981379395658) (lf 8121147495) (lf 8121147495))) (node (node (lf 11208532131) (lf 1053941278180196404) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 8265123215508996046876) (lf 48933166964805) (lf 48933166964805)) (node (lf 1585320401457315920) (lf 8634058127770183745620) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3277079))))) (node (node (node (node (node (lf 155653) (lf 3244315) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 1116991672963498036) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 9150593952646429409308) (lf 44535120453641) (lf 44535120453641)) (node (lf 15101321437) (lf 9150621005030519259220) (lf 15101321437) (lf 15101321437))) (node (node (lf 1155211) (lf 3375437) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 136348770959432) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 8855473077860397006892) (lf 5302214727) (lf 5302214727)) (node (lf 1908841) (lf 8559955857719852957704) (lf 1908841) (lf 1908841))) (node (node (lf 14161207443) (lf 3408249) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 1053968765970890854) (lf 12282405043) (lf 12282405043)) (node (lf 990910679573217428) (lf 1008908583326974010) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16175194347) (lf 7969759133148945661972) (lf 16175194347) (lf 16175194347))) (node (node (lf 85232590957989897410068490) (lf 1008892087766876188) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 174826577051678) (lf 9150593950447406153752) (lf 174826577051678) (lf 174826577051678)) (node (lf 136904298930329) (lf 8634031091878768312378) (lf 136904298930329) (lf 136904298930329)) (lf 16712130775))) (node (node (node (lf 1204359) (lf 3162411) (lf 1204359) (lf 1204359)) (node (lf 11611185285) (lf 119858982379610) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 837769597792239660) (lf 1663051) (lf 1663051)) (node (lf 15504007363) (lf 8855491117547673960538) (lf 15504007363) (lf 15504007363))) (node (node (lf 385041) (lf 3539285) (lf 385041) (lf 385041)) (node (lf 1062944631225090188) (lf 963886874261880843) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 7822257255745224917044) (lf 1712209) (lf 1712209)) (node (lf 16712081641) (lf 7969885227341442498568) (lf 16712081641) (lf 16712081641))) (node (node (lf 99516339626117) (lf 12214951943) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148162708) (lf 7895909108658213191704) (lf 12148162708) (lf 12148162708)) (node (lf 122610110881943) (lf 981896881167351884) (lf 122610110881943) (lf 122610110881943)) (node (lf 62129856716849) (lf 7453367393773962166294) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1279055281468424204) (lf 94567328710700) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1597507) (lf 819754098697338908) (lf 1597507) (lf 1597507)) (node (lf 121510733373595) (lf 963886874261880904) (lf 121510733373595) (lf 121510733373595)) (lf 136905708339416))) (node (node (node (lf 9463472261) (lf 3178809) (lf 9463472261) (lf 9463472261)) (node (lf 15637733541) (lf 102259413696523) (lf 15637733541) (lf 15637733541)) (node (lf 8634058123378647646346) (lf 9150422824656682041388) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 129757942939812) (lf 972858891627593748) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 1302663) (lf 3473761) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 981902372551442443) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322190992) (lf 8486421107193269551156) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 129207851638955) (lf 7674512144379207122956) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 100615582834835) (lf 918817891967762443) (lf 100615582834835) (lf 100615582834835)) (node (lf 20938391576) (lf 8633886957998994522136) (lf 20938391576) (lf 20938391576)) (node (lf 9076798001593970114710) (lf 1117010367546851414) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1085497268139327664) (lf 7305793448880598712356) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 6375858207) (lf 1053936877918584843) (lf 6375858207) (lf 6375858207)) (node (lf 46734412161093) (lf 1080963976596946972) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832804045) (lf 1117015860944044104) (lf 14832804045) (lf 14832804045)) (lf 16510599358))) (node (node (node (lf 1368199) (lf 3227973) (lf 1368199) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 1116994971498381370) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 7896161321232462676012) (lf 112713566560397) (lf 112713566560397)) (node (lf 135805324288199) (lf 1071971068778758224) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 14026940557) (lf 3162479) (lf 14026940557) (lf 14026940557)) (node (lf 1450159) (lf 1035947770391609434) (lf 1450159) (lf 1450159)) (node (lf 14698569923) (lf 8855419039062914973748) (lf 14698569923) (lf 14698569923)) (node (lf 15906726061) (lf 8560054939110678544396) (lf 15906726061) (lf 15906726061))) (node (node (lf 5972893719) (lf 774704900767711243) (lf 5972893719) (lf 5972893719)) (node (lf 105015911276699) (lf 8264979098121896673304) (lf 105015911276699) (lf 105015911276699)) (node (lf 48933972287513) (lf 918836583665827898) (lf 48933972287513) (lf 48933972287513)) (node (lf 2023651) (lf 8560181070686570725444) (lf 2023651) (lf 2023651))) (node (node (lf 1286289) (lf 954862086109429812) (lf 1286289) (lf 1286289)) (node (lf 98531217821735768159698950) (lf 8633995046589074866204) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15101321423) (lf 9150566957436944203852) (lf 15101321423) (lf 15101321423)) (lf 3326217)))) (node (node (node (node (lf 286731) (lf 3391773) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 12214919240) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852101) (lf 819754099771080748) (lf 48933703852101) (lf 48933703852101)) (node (lf 123709890961617) (lf 8486484176279750525014) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 24740957921293) (lf 3490125) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403915789) (lf 981896874993221643) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731143) (lf 837769598329110580) (lf 7449731143) (lf 7449731143)) (node (lf 66528037642313) (lf 8559964864919107715080) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1220629) (lf 3506553) (lf 1220629) (lf 1220629)) (node (lf 12550856883) (lf 1117019160754192486) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 1116994974384062522) (lf 1761367) (lf 1761367)) (node (lf 16175194287) (lf 7674728321559367811092) (lf 16175194287) (lf 16175194287))) (node (node (lf 120407060603027) (lf 1080949681804935196) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325087) (lf 819749700650762268) (lf 12819325087) (lf 12819325087)) (node (lf 1117012018962530456) (lf 8265123232001670463546) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 2023607))) (node (node (node (lf 1335435) (lf 3391789) (lf 1335435) (lf 1335435)) (node (lf 1324114368157466630) (lf 126456052113510) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 99739700883462732043010058) (lf 963870387358842924) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638225061) (lf 8855491124144743727206) (lf 15638225061) (lf 15638225061))) (node (node (lf 385055) (lf 3359067) (lf 385055) (lf 385055)) (node (lf 3288719399) (lf 1008922873824018516) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192777) (lf 8855274923874838855732) (lf 62128917192777) (lf 62128917192777)) (node (lf 59930564976683) (lf 8560226073697495678984) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 7822122132367603810436) (lf 702645106632753163) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015642841239) (lf 819749700382326808) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976631495) (lf 1080976072969683020) (lf 122609976631495) (lf 122609976631495)) (node (lf 13577312605488510992432) (lf 7674755344256643710998) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10537361549) (lf 954857688062918700) (lf 10537361549) (lf 10537361549)) (node (lf 6644359235) (lf 8264952078723155656732) (lf 6644359235) (lf 6644359235)) (node (lf 999920078253867210) (lf 1117009263874179144) (lf 999920078253867210) (lf 999920078253867210)) (lf 1007675))) (node (node (node (lf 10000375941) (lf 3391803) (lf 10000375941) (lf 10000375941)) (node (lf 11879620745) (lf 954865381221548043) (lf 11879620745) (lf 11879620745)) (node (lf 59928820162635) (lf 1008900880974020652) (lf 59928820162635) (lf 59928820162635)) (node (lf 61029942616103) (lf 909811795379175450) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695903) (lf 3424615) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 1008923973604081750) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069898653840) (lf 7896161325630509187124) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1062978719843958954) (lf 8781316788803793485836) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 118209782161559) (lf 963853892201398296) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638710399003) (lf 918834389742878744) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526426882133) (lf 1080983769551077466) (lf 66526426882133) (lf 66526426882133)) (node (lf 958515) (lf 7969930279830390702118) (lf 958515) (lf 958515))) (node (node (lf 1826975) (lf 1116987274648551468) (lf 1826975) (lf 1826975)) (node (lf 14295802051) (lf 7896044218846057807900) (lf 14295802051) (lf 14295802051)) (node (lf 1826911) (lf 1117021358502264904) (lf 1826911) (lf 1826911)) (lf 3195139))) (node (node (node (lf 9739988966106397196292) (lf 3260743) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129204227498147) (lf 119852807815179) (lf 129204227498147) (lf 129204227498147)) (node (lf 121509793800333) (lf 8855392013067104190508) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407143526567) (lf 5534653800828964536328) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1450129) (lf 3309935) (lf 1450129) (lf 1450129)) (node (lf 11879686289) (lf 1117012563415990362) (lf 11879686289) (lf 11879686289)) (node (lf 12544308436063486623812) (lf 9150593965840568942644) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1941709) (lf 7674755338759085572108) (lf 1941709) (lf 1941709))) (node (node (lf 10268893333) (lf 810733704162213916) (lf 10268893333) (lf 10268893333)) (node (lf 104466155389082) (lf 1008889885857742872) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526963769369) (lf 1008908577555415098) (lf 66526963769369) (lf 66526963769369)) (node (lf 1859763) (lf 8560226106682844512324) (lf 1859763) (lf 1859763))) (node (node (lf 1843353) (lf 981883684142137396) (lf 1843353) (lf 1843353)) (node (lf 127008023109831) (lf 8265096193911231774748) (lf 127008023109831) (lf 127008023109831)) (node (lf 14967070927) (lf 8855491109851092566092) (lf 14967070927) (lf 14967070927)) (lf 3244303)))) (node (node (node (node (lf 548899) (lf 3195173) (lf 548899) (lf 548899)) (node (lf 1351843) (lf 112162400985164) (lf 1351843) (lf 1351843)) (node (lf 48933166948361) (lf 7822230229749414133804) (lf 48933166948361) (lf 48933166948361)) (node (lf 1013431976714764496) (lf 9150593984532266614870) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 95117487743109) (lf 3244369) (lf 95117487743109) (lf 95117487743109)) (node (lf 90673421238057828838834188) (lf 1035940073810214988) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966989007) (lf 963870387895713844) (lf 14966989007) (lf 14966989007)) (node (lf 13282196226605860044872) (lf 7305649318299359805448) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 46731190509573) (lf 3391869) (lf 46731190509573) (lf 46731190509573)) (node (lf 12550824083) (lf 1117021359777448042) (lf 12550824083) (lf 12550824083)) (node (lf 52232641470535) (lf 119858981978184) (lf 52232641470535) (lf 52232641470535)) (node (lf 16040943823) (lf 8560181044298291658772) (lf 16040943823) (lf 16040943823))) (node (node (lf 6862900449933387776138) (lf 810742494416699403) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564847) (lf 7822194192156302082076) (lf 1564847) (lf 1564847)) (node (lf 52232909840411) (lf 8634112156672061128762) (lf 52232909840411) (lf 52232909840411)) (lf 2039929))) (node (node (node (lf 1597603) (lf 3178801) (lf 1597603) (lf 1597603)) (node (lf 12282355879) (lf 128655075131403) (lf 12282355879) (lf 12282355879)) (node (lf 129206509478091) (lf 1053942379906416684) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906709701) (lf 666609718516678668) (lf 15906709701) (lf 15906709701))) (node (node (lf 1187979) (lf 3490139) (lf 1187979) (lf 1187979)) (node (lf 4228243499) (lf 1053958868151468043) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461298454544) (lf 963869282075738164) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 109412288176133265261609002) (lf 6051198665889813790732) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 7822230220957885309060) (lf 810731505138958360) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135801968320663) (lf 7895981166252251250712) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976533143) (lf 1035944474742407252) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507191877809) (lf 7453250302382673575962) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14832345237) (lf 963864884028997643) (lf 14832345237) (lf 14832345237)) (node (lf 15235326147) (lf 9150395794262824747036) (lf 15235326147) (lf 15235326147)) (node (lf 999919527894007962) (lf 1117010363385823304) (lf 999919527894007962) (lf 999919527894007962)) (lf 1941725))) (node (node (node (lf 13221666949) (lf 3522875) (lf 13221666949) (lf 13221666949)) (node (lf 96768164659336) (lf 981886982677020730) (lf 96768164659336) (lf 96768164659336)) (node (lf 12249124497688531386436) (lf 7822338316140471222316) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 61029808136231) (lf 936857582399258694) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1140957193) (lf 3309929) (lf 1140957193) (lf 1140957193)) (node (lf 62125695688749) (lf 1080981567373705302) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107619411) (lf 9150539922645040398388) (lf 6107619411) (lf 6107619411)) (node (lf 7315742797) (lf 7969669056758351577100) (lf 7315742797) (lf 7315742797))) (node (node (lf 7895918115861830975622) (lf 1008889888475185176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638576050203) (lf 1008906382290452504) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348761) (lf 1080987068085960800) (lf 53332287348761) (lf 53332287348761)) (node (lf 974899) (lf 7674755355251759988778) (lf 974899) (lf 974899))) (node (node (lf 12819095703) (lf 100067638861876) (lf 12819095703) (lf 12819095703)) (node (lf 954875284410613892) (lf 918820090991411228) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 12913153249393756454942) (lf 8634031101774372962380) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3350935))) (node (node (node (lf 9740205143287027277830) (lf 3424585) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 6862972516324592599178) (lf 126452897726536) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898132620) (lf 8486484153190006341676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407143297191) (lf 7969624018563054534664) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1543675923) (lf 3441009) (lf 1543675923) (lf 1543675923)) (node (lf 1450129) (lf 1035951068926492768) (lf 1450129) (lf 1450129)) (node (lf 119311307530437) (lf 8855491096656953032756) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856929895) (lf 8560262104693537964044) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10268876937) (lf 837755301926486044) (lf 10268876937) (lf 10268876937)) (node (lf 4094124077) (lf 8265096191712208519192) (lf 4094124077) (lf 4094124077)) (node (lf 136903762043093) (lf 1116994970222919738) (lf 136903762043093) (lf 136903762043093)) (node (lf 958549) (lf 8191327255104513048646) (lf 958549) (lf 958549))) (node (node (lf 2617548835) (lf 1035926879670681652) (lf 2617548835) (lf 2617548835)) (node (lf 1035945575865442438) (lf 8265105201110486532124) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8265145767599913156766) (lf 8265105231896812109908) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3162391)))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 1204357) (lf 1204357)) (node (lf 1417381) (lf 117659959091286) (lf 1417381) (lf 1417381)) (node (lf 57729796874249) (lf 8486313016404165951532) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925347) (lf 9150666042126304673878) (lf 1925347) (lf 1925347))) (node (node (lf 7527046280383705464964) (lf 3391829) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577765) (lf 1080976068271767563) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714443) (lf 1053942380443287604) (lf 16040714443) (lf 16040714443)) (node (lf 1908967) (lf 7674728314962298044424) (lf 1908967) (lf 1908967))) (node (node (lf 99516339658901) (lf 3506557) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557072917) (lf 6641530511643681980440) (lf 3557072917) (lf 3557072917)) (node (lf 103367511432038939215151126) (lf 131953610063944) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8855513644349823500462) (lf 8560226080294565445652) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 8043618172539877081226) (lf 100067101990956) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325087) (lf 8486276978811053899804) (lf 12819325087) (lf 12819325087)) (node (lf 12765696388194831515674) (lf 954875276826345544) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 13872496543863466164312))) (node (node (node (lf 1409359877) (lf 3309873) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 131953610285168) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314768067) (lf 7527109346167288709164) (lf 129207314768067) (lf 129207314768067)) (node (lf 129757943185604) (lf 936825696562053132) (lf 129757943185604) (lf 129757943185604))) (node (node (lf 1695889) (lf 3342687) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 1117009264881107028) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 1053941275965325364) (lf 123709085556881) (lf 123709085556881)) (node (lf 131407546245291) (lf 7010429357724455305228) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 84023517438318590189256710) (lf 837753097467133963) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1107986125593821334) (lf 6862999526919656341528) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8191327264458147414166) (lf 981902378725490774) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1085498367919587536) (lf 7969930273233320935450) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 4228112411) (lf 1008900880973791243) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 954863187030343708) (lf 14161633475) (lf 14161633475)) (node (lf 14832853149) (lf 1080983764853276744) (lf 14832853149) (lf 14832853149)) (lf 16577716415))) (node (node (node (lf 319495) (lf 3309887) (lf 319495) (lf 319495)) (node (lf 127555161342088) (lf 1053944576715079738) (lf 127555161342088) (lf 127555161342088)) (node (lf 114912724082885) (lf 8486421102795223040044) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108608643271) (lf 972891876573773904) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 5436219409) (lf 3441003) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914795126800) (lf 1117010364661170262) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916691) (lf 9150548929844295155764) (lf 14295916691) (lf 14295916691)) (node (lf 7315497005) (lf 7674584201973245181964) (lf 7315497005) (lf 7315497005))) (node (node (lf 1253401) (lf 1053925885017407512) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 1116992773347541016) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332287332425) (lf 1117019163639873638) (lf 53332287332425) (lf 53332287332425)) (node (lf 811091) (lf 8560226095687728234544) (lf 811091) (lf 811091))) (node (node (lf 1302681) (lf 98960878764043) (lf 1302681) (lf 1302681)) (node (lf 98530627489893313900199942) (lf 1116978477548503068) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025195727) (lf 8855401037858544992332) (lf 123710025195727) (lf 123710025195727)) (lf 3211529))) (node (node (node (lf 106507) (lf 3244363) (lf 106507) (lf 106507)) (node (lf 8633913991695749628042) (lf 128652189450312) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465227) (lf 8634085127377715462188) (lf 5436465227) (lf 5436465227)) (node (lf 8781695141208057757862) (lf 7231790284410349322248) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 12013707411) (lf 3359091) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 1117015861950873696) (lf 1466419) (lf 1466419)) (node (lf 121510599237781) (lf 918836590779400250) (lf 121510599237781) (lf 121510599237781)) (node (lf 13503521126143666798638) (lf 6272586620770541846548) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1269787) (lf 954848891969896476) (lf 1269787) (lf 1269787)) (node (lf 4094009373) (lf 9150548914451132366872) (lf 4094009373) (lf 4094009373)) (node (lf 136903762043033) (lf 8633995063081749282874) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121147479) (lf 8560262142076933308496) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476967587) (lf 1080962874132037643) (lf 11476967587) (lf 11476967587)) (node (lf 57729259987013) (lf 8486484144393913319452) (lf 57729259987013) (lf 57729259987013)) (node (lf 193520556818520) (lf 9150566961834990714964) (lf 193520556818520) (lf 193520556818520)) (lf 3293463))))) (node (node (node (node (node (lf 286725) (lf 3277083) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 102266796302394) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745223) (lf 8855473069064303984668) (lf 57730333745223) (lf 57730333745223)) (node (lf 123710025179345) (lf 9150639019429028773972) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1269899) (lf 3391821) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 954875280517398604) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 8855491092258906521644) (lf 6375989323) (lf 6375989323)) (node (lf 66528037642343) (lf 6124994647185017716744) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12013756563) (lf 3424633) (lf 12013756563) (lf 12013756563)) (node (lf 12550840499) (lf 1080990361923141643) (lf 12550840499) (lf 12550840499)) (node (lf 972894631594852500) (lf 1035930181091246138) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16175194343) (lf 7969786154746709934100) (lf 16175194343) (lf 16175194343))) (node (node (lf 102815008792731) (lf 1035913683047514123) (lf 102815008792731) (lf 102815008792731)) (node (lf 1432179320012783646) (lf 9150620972045170425880) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1117015867454570708) (lf 9150539925943575281722) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 16712130743))) (node (node (node (lf 1335431) (lf 3195179) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 123157517230176) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 100067101442092) (lf 58829979623499) (lf 58829979623499)) (node (lf 15504007331) (lf 9150639022727563657306) (lf 15504007331) (lf 15504007331))) (node (node (lf 647185) (lf 3359063) (lf 647185) (lf 647185)) (node (lf 1062946280693858444) (lf 963886877818667092) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53331750395977) (lf 8043618184630142189620) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974505) (lf 8560181037701221892104) (lf 1974505) (lf 1974505))) (node (node (lf 117110136348821) (lf 9060286475) (lf 117110136348821) (lf 117110136348821)) (node (lf 99517749035156) (lf 8633778871607937433624) (lf 99517749035156) (lf 99517749035156)) (node (lf 135804250415303) (lf 1008918478931624012) (lf 135804250415303) (lf 135804250415303)) (node (lf 62129722695761) (lf 7674728322658879438870) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10478020865789331144716) (lf 918828891043889196) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4765294659) (lf 6862999529118679597084) (lf 4765294659) (lf 4765294659)) (node (lf 122610245066955) (lf 981901273039798344) (lf 122610245066955) (lf 122610245066955)) (lf 16712007896))) (node (node (node (lf 10000343173) (lf 3277113) (lf 10000343173) (lf 10000343173)) (node (lf 11879637129) (lf 102263910105146) (lf 11879637129) (lf 11879637129)) (node (lf 8634058124478159274122) (lf 918828887084433452) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1892455) (lf 972859991139221526) (lf 1892455) (lf 1892455))) (node (node (lf 1433735) (lf 3490145) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 981902375839809622) (lf 11745452199) (lf 11745452199)) (node (lf 1080978823360118928) (lf 8633995059783214399540) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1071986469458690250) (lf 7969660049559096819724) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 118207768879251) (lf 918817896196046872) (lf 118207768879251) (lf 118207768879251)) (node (lf 20938948632) (lf 9150395792063801491480) (lf 20938948632) (lf 20938948632)) (node (lf 1777753) (lf 1008926175513018458) (lf 1777753) (lf 1777753)) (node (lf 974965) (lf 7674728330355460833316) (lf 974965) (lf 974965))) (node (node (lf 1302683) (lf 1053936880133685292) (lf 1302683) (lf 1302683)) (node (lf 11953832472922519257092) (lf 1116992773615976476) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 14832803997) (lf 1053968763756265544) (lf 14832803997) (lf 14832803997)) (lf 15973728446))) (node (node (node (lf 1630343) (lf 3162439) (lf 1630343) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 112159514787912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510062301381) (lf 8265096202707324796972) (lf 121510062301381) (lf 121510062301381)) (node (lf 135805324288167) (lf 999917872787210328) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1187977) (lf 3244399) (lf 1187977) (lf 1187977)) (node (lf 16174686383) (lf 1053962166686400523) (lf 16174686383) (lf 16174686383)) (node (lf 14698569875) (lf 9150566944242804670516) (lf 14698569875) (lf 14698569875)) (node (lf 1974509) (lf 7674638245168773726220) (lf 1974509) (lf 1974509))) (node (node (lf 1677893641) (lf 774704907143184412) (lf 1677893641) (lf 1677893641)) (node (lf 105015911211163) (lf 954846689523990552) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426865689) (lf 954865381221662778) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023635) (lf 7674755369545411149892) (lf 2023635) (lf 2023635))) (node (node (lf 15100780689) (lf 954862082686615563) (lf 15100780689) (lf 15100780689)) (node (lf 118211393151171) (lf 8855355975473992138780) (lf 118211393151171) (lf 118211393151171)) (node (lf 15101321375) (lf 8634085144969901506636) (lf 15101321375) (lf 15101321375)) (lf 3195149)))) (node (node (node (node (lf 548875) (lf 3440925) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 12214403083) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 6862999537914772619308) (lf 57729796874309) (lf 57729796874309)) (node (lf 15101305049) (lf 8634058128869695373398) (lf 15101305049) (lf 15101305049))) (node (node (lf 24740957888517) (lf 3539277) (lf 24740957888517) (lf 24740957888517)) (node (lf 90673421238059478307651620) (lf 981896878281670732) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449862223) (lf 100067638313012) (lf 7449862223) (lf 7449862223)) (node (lf 1621361844068098150) (lf 8781325793804024987656) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 29139004497941) (lf 3187075) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388643) (lf 1080992560946429963) (lf 12282388643) (lf 12282388643)) (node (lf 52232775721031) (lf 112162400469064) (lf 52232775721031) (lf 52232775721031)) (node (lf 16040943847) (lf 7453376399873705295892) (lf 16040943847) (lf 16040943847))) (node (node (lf 120409073885339) (lf 1116978478555529244) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564859) (lf 6862963500321660567580) (lf 1564859) (lf 1564859)) (node (lf 1117015867454570648) (lf 8634058113476532584506) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 16577781975))) (node (node (node (lf 1597579) (lf 3457325) (lf 1597579) (lf 1597579)) (node (lf 1324114368627269638) (lf 126456051843083) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 99740291179273090748661770) (lf 981884785868357676) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906660549) (lf 9150666053121420951658) (lf 15906660549) (lf 15906660549))) (node (node (lf 647199) (lf 3391835) (lf 647199) (lf 647199)) (node (lf 4228259887) (lf 1008922874092453972) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 9150422829054728552500) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 61030076604459) (lf 8560262102494514708488) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7822230220957885309074) (lf 702645114081869848) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 100617327796375) (lf 774702703623634968) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976631447) (lf 1117004869988712524) (lf 122609976631447) (lf 122609976631447)) (node (lf 13577312604388730732592) (lf 7969930271034297679894) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14832345243) (lf 954857684640038923) (lf 14832345243) (lf 14832345243)) (node (lf 13356277955) (lf 8486313007608072929308) (lf 13356277955) (lf 13356277955)) (node (lf 999920078253867162) (lf 981902372551442504) (lf 999920078253867162) (lf 999920078253867162)) (lf 1007725))) (node (node (node (lf 11074117765) (lf 3440955) (lf 11074117765) (lf 11074117765)) (node (lf 15637815461) (lf 954865384912748602) (lf 15637815461) (lf 15637815461)) (node (lf 44535388921869) (lf 1053936877918814252) (lf 44535388921869) (lf 44535388921869)) (node (lf 65427989127239) (lf 999883787524096026) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 1695919) (lf 3457383) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 1035945568885194763) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 8265096207105371308084) (lf 1728595) (lf 1728595)) (node (lf 1071985919098699946) (lf 7231799293808627335180) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 118209782145171) (lf 963853888912556043) (lf 118209782145171) (lf 118209782145171)) (node (lf 33539064422427) (lf 954863186761908248) (lf 33539064422427) (lf 33539064422427)) (node (lf 48934106603545) (lf 1117012566570106970) (lf 48934106603545) (lf 48934106603545)) (node (lf 1007735) (lf 7453277332776530870314) (lf 1007735) (lf 1007735))) (node (node (lf 10671579287) (lf 1116987274916986924) (lf 10671579287) (lf 10671579287)) (node (lf 14295867589) (lf 8633913981795782049820) (lf 14295867589) (lf 14295867589)) (node (lf 53332690034775) (lf 1117024657037197384) (lf 53332690034775) (lf 53332690034775)) (lf 3227907))) (node (node (node (lf 79791760533807327459983364) (lf 3293511) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129205167038635) (lf 119856096297032) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898132676) (lf 9150539918246993887276) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 127008828350631) (lf 7231754255613330292744) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1712273) (lf 3342703) (lf 1712273) (lf 1712273)) (node (lf 16174686381) (lf 1117012562409111563) (lf 16174686381) (lf 16174686381)) (node (lf 12544308436063486623764) (lf 8634112153373526245428) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1941677) (lf 7969903243938975268876) (lf 1941677) (lf 1941677))) (node (node (lf 10268893321) (lf 100066028216348) (lf 10268893321) (lf 10268893321)) (node (lf 102816283967642) (lf 1116976278525247512) (lf 102816283967642) (lf 102816283967642)) (node (lf 66526426767385) (lf 1035930175722291258) (lf 66526426767385) (lf 66526426767385)) (node (lf 1728691) (lf 8560262135479863541828) (lf 1728691) (lf 1728691))) (node (node (lf 1843345) (lf 1008905279020367883) (lf 1843345) (lf 1843345)) (node (lf 963883583311200390) (lf 8486457122796149047324) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 14967070879) (lf 9150639015030982262860) (lf 14967070879) (lf 14967070879)) (lf 3260687)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185315) (lf 116560447463508) (lf 11611185315) (lf 11611185315)) (node (lf 57729259970569) (lf 7896017206044386557996) (lf 57729259970569) (lf 57729259970569)) (node (lf 1859683) (lf 9150621006130030886998) (lf 1859683) (lf 1859683))) (node (node (lf 112711552966797) (lf 3293521) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292645) (lf 1053954470104891403) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730831) (lf 981884786405228596) (lf 16040730831) (lf 16040730831)) (node (lf 1621361844068098120) (lf 7674584199774221926408) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 46732801187861) (lf 3416479) (lf 46732801187861) (lf 46732801187861)) (node (lf 6863008549520194945170) (lf 1117024658043895920) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 65427317907527) (lf 123157516910664) (lf 65427317907527) (lf 65427317907527)) (node (lf 16040943791) (lf 7674755343157132083220) (lf 16040943791) (lf 16040943791))) (node (node (lf 8043492070650799079562) (lf 810742500255236140) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564831) (lf 7895981168451274506268) (lf 1564831) (lf 1564831)) (node (lf 12765696389844703002698) (lf 8855491099955487916090) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 8121147497))) (node (node (node (lf 7158066364012550996100) (lf 3211569) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 128655075401834) (lf 15503581351) (lf 15503581351)) (node (lf 129206375243971) (lf 1080963977670688812) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906709669) (lf 666609718919331852) (lf 15906709669) (lf 15906709669))) (node (node (lf 1187975) (lf 3539291) (lf 1187975) (lf 1187975)) (node (lf 7449468971) (lf 1053958870366240852) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573325) (lf 981883680853655604) (lf 123709085573325) (lf 123709085573325)) (node (lf 109412288176133265261412394) (lf 6124985642184786214924) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1237015) (lf 100065759780888) (lf 1237015) (lf 1237015)) (node (lf 855784546461073558) (lf 8264916047727113371672) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 135804653068439) (lf 1053958873251922004) (lf 135804653068439) (lf 135804653068439)) (node (lf 132507057856721) (lf 7969759136447480545306) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 990878240020267148) (lf 963864887586111532) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13624729795) (lf 837769596718497820) (lf 13624729795) (lf 13624729795)) (node (lf 15101305051) (lf 1008926169741606984) (lf 15101305051) (lf 15101305051)) (lf 1933532))) (node (node (node (lf 13221798021) (lf 3162431) (lf 13221798021) (lf 13221798021)) (node (lf 127555161342116) (lf 1008908580441292858) (lf 127555161342116) (lf 127555161342116)) (node (lf 12249124497688531386380) (lf 7896125292435443646508) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 65427854647335) (lf 972886379418288198) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 3288473613) (lf 3342697) (lf 3288473613) (lf 3288473613)) (node (lf 1369121227842879504) (lf 1080981567642140758) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430150867) (lf 8265105214304626065460) (lf 14430150867) (lf 14430150867)) (node (lf 7315742765) (lf 6272586616372495335436) (lf 7315742765) (lf 7315742765))) (node (node (lf 7896026202252887867526) (lf 1008889885857349643) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 32439015923739) (lf 1035927980054724632) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426882121) (lf 1117015865104990304) (lf 66526426882121) (lf 66526426882121)) (node (lf 1007715) (lf 7969930282029413957674) (lf 1007715) (lf 1007715))) (node (node (lf 14966579351) (lf 837768490630152203) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 981870486714122268) (lf 1630279) (lf 1630279)) (node (lf 12913153249393488019486) (lf 8855392030659290234956) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3482023))) (node (node (node (lf 10268844169) (lf 3457353) (lf 10268844169) (lf 10268844169)) (node (lf 8633859947400709554314) (lf 126450682888203) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854107422429315212) (lf 8634058105779951190060) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 135805189808295) (lf 8559919828922833928200) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812127763) (lf 3457393) (lf 1812127763) (lf 1812127763)) (node (lf 1974449) (lf 1053965465221333003) (lf 1974449) (lf 1974449)) (node (lf 119311307530389) (lf 9150639001836842729524) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856929839) (lf 5682272796012252938260) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14563877013) (lf 85770967253020) (lf 14563877013) (lf 14563877013)) (node (lf 4094124061) (lf 8634031073187070640152) (lf 4094124061) (lf 4094124061)) (node (lf 119311441764505) (lf 7896125300132025040954) (lf 119311441764505) (lf 119311441764505)) (node (lf 958517) (lf 8560262136579375169606) (lf 958517) (lf 958517))) (node (node (lf 2885984291) (lf 1053941277911760948) (lf 2885984291) (lf 2885984291)) (node (lf 8486466157489704943750) (lf 8855401011470265925660) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1843297) (lf 8855401042256591503444) (lf 1843297) (lf 1843297)) (lf 3211543)))) (node (node (node (node (lf 1335429) (lf 3260711) (lf 1335429) (lf 1335429)) (node (lf 1482917) (lf 117659959124054) (lf 1482917) (lf 1482917)) (node (lf 57730333745161) (lf 8633886968994110799916) (lf 57730333745161) (lf 57730333745161)) (node (lf 1859779) (lf 8486511200076538052698) (lf 1859779) (lf 1859779))) (node (node (lf 7527046286980976582794) (lf 3424597) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 792728653582860428) (lf 1080976070084001868) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972615) (lf 1080963978207559732) (lf 14966972615) (lf 14966972615)) (node (lf 136905372803303) (lf 7969876220142187741192) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 117108525703317) (lf 3539325) (lf 117108525703317) (lf 117108525703317)) (node (lf 93091568025196665124454420) (lf 819740904289173528) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441748167) (lf 136351656640584) (lf 119311441748167) (lf 119311441748167)) (node (lf 1974385) (lf 8560262109091584475156) (lf 1974385) (lf 1974385))) (node (node (lf 1286173) (lf 837764092583575563) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 8633850931400998748188) (lf 12819292335) (lf 12819292335)) (node (lf 122610379350227) (lf 981896874993221704) (lf 122610379350227) (lf 122610379350227)) (lf 136905708339416))) (node (node (node (lf 2483101701) (lf 3375413) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 136351656763512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8043708269824413548682) (lf 8486340038001930223660) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 129757943185572) (lf 972854493581082636) (lf 129757943185572) (lf 129757943185572))) (node (node (lf 1302667) (lf 3375457) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 1117009263874179083) (lf 11879702699) (lf 11879702699)) (node (lf 132505178579089) (lf 1080962874132201524) (lf 132505178579089) (lf 132505178579089)) (node (lf 131407411962059) (lf 7231790286609372577804) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10256777027746147745798) (lf 837753102903230488) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1107989974220062870) (lf 810731500642664472) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798002144061571222) (lf 1008923976489762902) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1085498367919587504) (lf 8560226083593100328986) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 6375596059) (lf 1008900883859898412) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 1008906382558887964) (lf 15235375299) (lf 15235375299)) (node (lf 15101305045) (lf 1117012562409111624) (lf 15101305045) (lf 15101305045)) (lf 16040845503))) (node (node (node (lf 581639) (lf 3350935) (lf 581639) (lf 581639)) (node (lf 127555161325704) (lf 1080966174210916410) (lf 127555161325704) (lf 127555161325704)) (node (lf 130306155323595) (lf 8633995055385167888428) (lf 130306155323595) (lf 130306155323595)) (node (lf 128108608643239) (lf 972891876976427088) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 9731940489) (lf 3457387) (lf 9731940489) (lf 9731940489)) (node (lf 1369155862660497424) (lf 1008926169741606923) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14698602707) (lf 8265123228703135580212) (lf 14698602707) (lf 14698602707)) (node (lf 16175177963) (lf 7969732107153134878732) (lf 16175177963) (lf 16175177963))) (node (node (lf 1677910037) (lf 1080947482781679640) (lf 1677910037) (lf 1677910037)) (node (lf 94905178115550791936065562) (lf 837753098406936600) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526963769429) (lf 1080992565644099690) (lf 66526963769429) (lf 66526963769429)) (node (lf 811059) (lf 7969930293024530235454) (lf 811059) (lf 811059))) (node (node (lf 1843359) (lf 98965375221812) (lf 1843359) (lf 1843359)) (node (lf 98531217785703672605851654) (lf 7896125283639350624284) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101321435) (lf 9150548943038434689100) (lf 15101321435) (lf 15101321435)) (lf 3227913))) (node (node (node (lf 221195) (lf 3260747) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 131950455947336) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 8855446056262632734764) (lf 5436465223) (lf 5436465223)) (node (lf 9076843046387410583718) (lf 7305577260705321746440) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14161191059) (lf 3473779) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 1117015860944044043) (lf 3959857203) (lf 3959857203)) (node (lf 119311307415701) (lf 954865387798429754) (lf 119311307415701) (lf 119311307415701)) (node (lf 13503521126143398363182) (lf 7453178241490100633620) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 50031738724379) (lf 963856091224653852) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 8265123213309972791320) (lf 1564735) (lf 1564735)) (node (lf 136904298930389) (lf 8855355991966666555450) (lf 136904298930389) (lf 136904298930389)) (node (lf 7986798679) (lf 8781623070961850581072) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013838499) (lf 1080962875944468532) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 8634058096983858167836) (lf 40136939708425) (lf 40136939708425)) (node (lf 193520556818512) (lf 8486511196778003169364) (lf 193520556818512) (lf 193520556818512)) (lf 3326231))))) (node (node (node (node (node (lf 548869) (lf 3293467) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 102266795671563) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 9150638988642703196188) (lf 48933166964745) (lf 48933166964745)) (node (lf 15101321433) (lf 9150666041026793046100) (lf 15101321433) (lf 15101321433))) (node (node (lf 1400971) (lf 3440973) (lf 1400971) (lf 1400971)) (node (lf 26941055082509) (lf 963882476215304203) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 9150638997438796218412) (lf 7449731147) (lf 7449731147)) (node (lf 62129454243913) (lf 7674521149379438624776) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14161240211) (lf 3449251) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 1080990363735162982) (lf 12148170915) (lf 12148170915)) (node (lf 990909030104334484) (lf 1053944579600760890) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507192058031) (lf 7305793440084505690132) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 120407194837147) (lf 1053928081825431563) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325111) (lf 9150666008041444212760) (lf 12819325111) (lf 12819325111)) (node (lf 1008925627905638552) (lf 8634040099078023069754) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 2023655))) (node (node (node (lf 1597575) (lf 3309867) (lf 1597575) (lf 1597575)) (node (lf 1324083581831888902) (lf 123157516910603) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 58829979639883) (lf 918834391085056044) (lf 58829979639883) (lf 58829979639883)) (node (lf 15772442819) (lf 9150666044325327929434) (lf 15772442819) (lf 15772442819))) (node (node (lf 385035) (lf 3424599) (lf 385035) (lf 385035)) (node (lf 1433647) (lf 981901273039798283) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 8486340042399976734772) (lf 62127843418185) (lf 62127843418185)) (node (lf 2040041) (lf 7674755336560062316552) (lf 2040041) (lf 2040041))) (node (node (lf 117110136283269) (lf 126452897726475) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148048020) (lf 9150287705672744402968) (lf 12148048020) (lf 12148048020)) (node (lf 119311441649815) (lf 1035940076695896140) (lf 119311441649815) (lf 119311441649815)) (node (lf 62129454063665) (lf 8560172038198548529174) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1279055281468375052) (lf 918828887084204043) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 5033730115) (lf 810733699665920028) (lf 5033730115) (lf 5033730115)) (node (lf 122610245066907) (lf 1008922871206674504) (lf 122610245066907) (lf 122610245066907)) (lf 1007723))) (node (node (node (lf 11074084997) (lf 3309881) (lf 11074084997) (lf 11074084997)) (node (lf 15637815463) (lf 918836583665713163) (lf 15637815463) (lf 15637815463)) (node (lf 1679437) (lf 954857684640268332) (lf 1679437) (lf 1679437)) (node (lf 57731273482311) (lf 765696606900404250) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1695879) (lf 3514795) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 1008923973335646294) (lf 12819226795) (lf 12819226795)) (node (lf 8855446076609906966672) (lf 8855355988668131672116) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1071986469458690218) (lf 8191020978444014092300) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 100615985504407) (lf 954846692946640920) (lf 100615985504407) (lf 100615985504407)) (node (lf 1531963) (lf 837769596450062360) (lf 1531963) (lf 1531963)) (node (lf 53332287348821) (lf 1035947773277290586) (lf 53332287348821) (lf 53332287348821)) (node (lf 958563) (lf 7674737337554715590692) (lf 958563) (lf 958563))) (node (node (lf 1302679) (lf 1080958476085461003) (lf 1302679) (lf 1302679)) (node (lf 117111747289283) (lf 837755297430192156) (lf 117111747289283) (lf 117111747289283)) (node (lf 14832738461) (lf 1117019159478976584) (lf 14832738461) (lf 14832738461)) (lf 135255903944894))) (node (node (node (lf 1122313) (lf 3211591) (lf 1122313) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 116557561364552) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306155323589) (lf 8486457131592242069548) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108608413863) (lf 1044953869060997208) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11879456905) (lf 3260783) (lf 11879456905) (lf 11879456905)) (node (lf 16174686383) (lf 1053962168901124186) (lf 16174686383) (lf 16174686383)) (node (lf 8043744303020015894674) (lf 8634085131775761973300) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175177933) (lf 7969786150348663422988) (lf 16175177933) (lf 16175177933))) (node (node (lf 5972893717) (lf 810733703893778460) (lf 5972893717) (lf 5972893717)) (node (lf 104466155454634) (lf 963853888912949272) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526963769417) (lf 963872580610621498) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023603) (lf 7969930296323065118788) (lf 2023603) (lf 2023603))) (node (node (lf 1843357) (lf 963869282075574283) (lf 1843357) (lf 1843357)) (node (lf 127007486173379) (lf 9150503880653881835548) (lf 127007486173379) (lf 127007486173379)) (node (lf 14967070935) (lf 8855446073854818779212) (lf 14967070935) (lf 14967070935)) (lf 3162383)))) (node (node (node (node (lf 286739) (lf 3490077) (lf 286739) (lf 286739)) (node (lf 1315075282931302404) (lf 12214952008) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 44535120437257) (lf 810742495758942252) (lf 44535120437257) (lf 44535120437257)) (node (lf 15101305041) (lf 9150566962934502342742) (lf 15101305041) (lf 15101305041))) (node (node (lf 42334217805837) (lf 3178833) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421184014633310388236) (lf 1008918476045942860) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14027448523) (lf 918834391621926964) (lf 14027448523) (lf 14027448523)) (node (lf 1621357445551800392) (lf 7969687068957837836296) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 46731190542357) (lf 3219847) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388627) (lf 1080992562758418538) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 116560447045704) (lf 52232775720983) (lf 52232775720983)) (node (lf 131407411994831) (lf 7674737328758622568468) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 120409073901723) (lf 1116978477548142603) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292335) (lf 774704902646890524) (lf 12819292335) (lf 12819292335)) (node (lf 1117015867454554264) (lf 8855419042361449857082) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 16577781943))) (node (node (node (lf 1335443) (lf 3506477) (lf 1335443) (lf 1335443)) (node (lf 10847144907794593103878) (lf 126456052146278) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385855918090) (lf 1008906383632629804) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906660517) (lf 936823497538797576) (lf 15906660517) (lf 15906660517))) (node (node (lf 647215) (lf 3440987) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 1035944469373550603) (lf 7449485359) (lf 7449485359)) (node (lf 101553901283135817486237712) (lf 918833285130944564) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 58830516477995) (lf 5534689831825006821388) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 7822230218758660702340) (lf 774702701744422923) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015642742935) (lf 7527046284777389129752) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 963886880704348244) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507192107241) (lf 8560226081394077073430) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 86322065875085) (lf 954857688331354156) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 8633886960198017777692) (lf 13624713411) (lf 13624713411)) (node (lf 999920078253801626) (lf 1008923970718318664) (lf 999920078253801626) (lf 999920078253801626)) (lf 892989))) (node (node (node (lf 13221601413) (lf 3473723) (lf 13221601413) (lf 13221601413)) (node (lf 15637717129) (lf 963872580610506763) (lf 15637717129) (lf 15637717129)) (node (lf 42336231399437) (lf 1080958476085690412) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731273252903) (lf 936839990213214246) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7600842271574581133446) (lf 3178857) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 1035945571368353878) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 8486457135990288580660) (lf 5839167571) (lf 5839167571)) (node (lf 1941613) (lf 7453160222693544607756) (lf 1941613) (lf 1941613))) (node (node (lf 118209782210711) (lf 981868287690473483) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638576115755) (lf 963870386016665624) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332287348809) (lf 1035951071812173920) (lf 53332287348809) (lf 53332287348809)) (node (lf 974947) (lf 7969786166841337839658) (lf 974947) (lf 974947))) (node (node (lf 12819095707) (lf 100067638829108) (lf 12819095707) (lf 12819095707)) (node (lf 13758931077) (lf 8855274910680699322396) (lf 13758931077) (lf 13758931077)) (node (lf 53332690034719) (lf 7896161338824648720460) (lf 53332690034719) (lf 53332690034719)) (lf 3252619))) (node (node (node (lf 9740205138888510980100) (lf 3342663) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129205167055019) (lf 123154362794056) (lf 129205167055019) (lf 129205167055019)) (node (lf 8117504253868195217548) (lf 8855401020266358947884) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 135805726941383) (lf 7453115184498247565320) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14027202705) (lf 3375473) (lf 14027202705) (lf 14027202705)) (node (lf 11879686289) (lf 1117012563684425818) (lf 11879686289) (lf 11879686289)) (node (lf 12544308434414017740820) (lf 8855473082258443518004) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 15906480301) (lf 7969930265536739541004) (lf 15906480301) (lf 15906480301))) (node (node (lf 14563877015) (lf 100066028249116) (lf 14563877015) (lf 14563877015)) (node (lf 855786745484361882) (lf 8265060162915189489688) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 103972048137830297584074776) (lf 1053944574500208698) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 135255098540210) (lf 7969930297422576746566) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1008893188419813520) (lf 1008905281906409524) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 1035941177349128326) (lf 8634031075386093895708) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 14967038159) (lf 9150666036628746534988) (lf 14967038159) (lf 14967038159)) (lf 3293455)))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 1106053) (lf 1106053)) (node (lf 12148121765) (lf 116560447045643) (lf 12148121765) (lf 12148121765)) (node (lf 57730333810761) (lf 8043591158634331406380) (lf 57730333810761) (lf 57730333810761)) (node (lf 7181492323) (lf 8855491115348650704982) (lf 7181492323) (lf 7181492323))) (node (node (lf 6346382602072256233604) (lf 3342673) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 1053954472319729740) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 1008906384169500724) (lf 13893198023) (lf 13893198023)) (node (lf 16175145191) (lf 7305793433487435923464) (lf 16175145191) (lf 16175145191))) (node (node (lf 117108257235091) (lf 3441021) (lf 117108257235091) (lf 117108257235091)) (node (lf 1482805) (lf 1117024658312331376) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 126456051843144) (lf 52232641372183) (lf 52232641372183)) (node (lf 16040911055) (lf 7969903248337021779988) (lf 16040911055) (lf 16040911055))) (node (node (lf 8043618172539944263818) (lf 100067101958188) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325111) (lf 8043555121041219354652) (lf 12819325111) (lf 12819325111)) (node (lf 12765696389844703002650) (lf 9150639005135377612858) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 8121147481))) (node (node (node (lf 1089541) (lf 3244337) (lf 1089541) (lf 1089541)) (node (lf 15503646887) (lf 131953610252400) (lf 15503646887) (lf 15503646887)) (node (lf 129207314784459) (lf 1116992774689718316) (lf 129207314784459) (lf 129207314784459)) (node (lf 15637979301) (lf 909804098797781004) (lf 15637979301) (lf 15637979301))) (node (node (lf 1302673) (lf 3277151) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 1080980467862077524) (lf 4228243495) (lf 4228243495)) (node (lf 132505178595533) (lf 1008905279020531764) (lf 132505178595533) (lf 132505178595533)) (node (lf 109412288167125515646877738) (lf 6272559594774731063308) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 47830836387863) (lf 100065758871563) (lf 47830836387863) (lf 47830836387863)) (node (lf 1107989974220161190) (lf 9150359763266782461976) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 135804116066455) (lf 1080980471016194132) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507057660081) (lf 8781541976481743814682) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1302559) (lf 981879282806915083) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 100066027700252) (lf 14161600707) (lf 14161600707)) (node (lf 14832853205) (lf 1035947767908483144) (lf 14832853205) (lf 14832853205)) (lf 16577847519))) (node (node (node (lf 73735) (lf 3244351) (lf 73735) (lf 73735)) (node (lf 1044931881714614408) (lf 1035930175722176523) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12249124496039062568972) (lf 8043699245025388494892) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 108203214782563847118798918) (lf 1044943973456347206) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3288473609) (lf 3359083) (lf 3288473609) (lf 3288473609)) (node (lf 1369155862660497452) (lf 1117010364392734806) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14698586323) (lf 8634040095779488186420) (lf 14698586323) (lf 14698586323)) (node (lf 7584194637) (lf 7453178237092054122508) (lf 7584194637) (lf 7584194637))) (node (node (lf 7896026205551489900678) (lf 1008889888743620632) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 94905178124558541550665770) (lf 1053942378564239384) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 48934106505241) (lf 1053968768856572006) (lf 48934106505241) (lf 48934106505241)) (node (lf 1007699) (lf 8560226092389193351210) (lf 1007699) (lf 1007699))) (node (node (lf 14966841503) (lf 837768496066019380) (lf 14966841503) (lf 14966841503)) (node (lf 56630687899719) (lf 1008892084880998428) (lf 56630687899719) (lf 56630687899719)) (node (lf 12913148743045081579550) (lf 9150539935839179931724) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3514795))) (node (node (node (lf 684626317392527492) (lf 3162443) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8633913991695816810634) (lf 126453166161992) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8707854109071898083468) (lf 8855419034664868462636) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9076870068535266394310) (lf 5534689829625983565832) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (node (lf 16174686353) (lf 1053965467436007520) (lf 16174686353) (lf 16174686353)) (node (lf 121510330785989) (lf 9150666023434607001652) (lf 121510330785989) (lf 121510330785989)) (node (lf 13503521126143666995246) (lf 7674521155976508391444) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14563877001) (lf 85771235688476) (lf 14563877001) (lf 14563877001)) (node (lf 4094074925) (lf 9150539907251877609496) (lf 4094074925) (lf 4094074925)) (node (lf 136904298930391) (lf 8043699252721969889338) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023543) (lf 7969930299621600002122) (lf 2023543) (lf 2023543))) (node (node (lf 2886000675) (lf 1053941275965161483) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453701) (lf 9150548916650155622428) (lf 44535120453701) (lf 44535120453701)) (node (lf 53332690018385) (lf 9150548947436481200212) (lf 53332690018385) (lf 53332690018385)) (lf 3227927)))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 1597573) (lf 1597573)) (node (lf 1351813) (lf 119858982346842) (lf 1351813) (lf 1351813)) (node (lf 99135754527527676485877828) (lf 8855247897879028072492) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1859747) (lf 8634085152666482901082) (lf 1859747) (lf 1859747))) (node (node (lf 7527046286980775231620) (lf 3473749) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062946280693907620) (lf 1117004867103031372) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714439) (lf 1116992775226589236) (lf 16040714439) (lf 16040714439)) (node (lf 16175145191) (lf 8560172030501967134728) (lf 16175145191) (lf 16175145191))) (node (node (lf 117108257235077) (lf 3383707) (lf 117108257235077) (lf 117108257235077)) (node (lf 99517816152213) (lf 6862891440528599253016) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748119) (lf 954875283403079756) (lf 119311441748119) (lf 119311441748119)) (node (lf 62129856913489) (lf 8781623037976501747732) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 15944730714125) (lf 837764098019508268) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564849) (lf 8855211860285916020764) (lf 1564849) (lf 1564849)) (node (lf 122610379350219) (lf 1080976068271767624) (lf 122610379350219) (lf 122610379350219)) (lf 16712122600))) (node (node (node (lf 4630585349) (lf 3424565) (lf 4630585349) (lf 4630585349)) (node (lf 11879637157) (lf 136351656796280) (lf 11879637157) (lf 11879637157)) (node (lf 8634004080183119200394) (lf 8633913990591875072044) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 127558517031076) (lf 1044912087619141644) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 1433739) (lf 3408225) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 1117009265149542484) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353681) (lf 1116991671688036404) (lf 132506252353681) (lf 132506252353681)) (node (lf 131407411962027) (lf 7305577262904345001996) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10256777031044749778950) (lf 83571943997464) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 9076653868811560468630) (lf 7896017195049270280216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076770979996205891734) (lf 1035945574254035030) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1085498367919390896) (lf 7969759141945038684196) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 4228112407) (lf 1035922479140667403) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 1035927980323160092) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305037) (lf 1053965465221333064) (lf 15101305037) (lf 15101305037)) (lf 16510730462))) (node (node (node (lf 1122439) (lf 3547567) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 1080966174479351866) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 8855355984270085161004) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407277777095) (lf 1044949470611832912) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1187981) (lf 3506539) (lf 1187981) (lf 1187981)) (node (lf 1369155862660481040) (lf 1008926172627337306) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 14430134467) (lf 8486484157588052852788) (lf 14430134467) (lf 14430134467)) (node (lf 1941739) (lf 7453250294686092181516) (lf 1941739) (lf 1941739))) (node (node (lf 1677910025) (lf 1116976278524854283) (lf 1677910025) (lf 1677910025)) (node (lf 94905178124557991190806554) (lf 7822257240352062128152) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332287332377) (lf 1117021362663129194) (lf 53332287332377) (lf 53332287332377)) (node (lf 679987) (lf 7674737355146901635140) (lf 679987) (lf 679987))) (node (node (lf 1286297) (lf 918833285130780683) (lf 1286297) (lf 1286297)) (node (lf 98531217821732469624815622) (lf 8043699236229295472668) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101321431) (lf 8634058123372137234508) (lf 15101321431) (lf 15101321431)) (lf 3260681))) (node (node (node (lf 352267) (lf 3293515) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 131950724382792) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 9150593961442522431532) (lf 6376005711) (lf 6376005711)) (node (lf 9076870068535266164902) (lf 7674512142180183867400) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403111059) (lf 3252619) (lf 10403111059) (lf 10403111059)) (node (lf 3959840803) (lf 1117015862219309152) (lf 3959840803) (lf 3959840803)) (node (lf 121510330671253) (lf 963872587053187130) (lf 121510330671253) (lf 121510330671253)) (node (lf 13503516619794991923246) (lf 7969687075554907602964) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 50031738740763) (lf 981870486713761803) (lf 50031738740763) (lf 50031738740763)) (node (lf 1432179320012783646) (lf 8634085116382599184408) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 123709622493337) (lf 9150503897146556252218) (lf 123709622493337) (lf 123709622493337)) (lf 2040055)) (node (node (lf 15235063971) (lf 1116991672695062580) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852103) (lf 9150566931048665137180) (lf 48933703852103) (lf 48933703852103)) (node (lf 193520556769360) (lf 8855446078252865290324) (lf 193520556769360) (lf 193520556769360)) (lf 3162395))))))
set_option maxRecDepth 524288 in
private def p35152 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8ba3f6c0e500ed02c63f680b0a1a703bc24880cea1a303bc867c493019d433639184aea197181c29f50c980fe4242863c8650fb1431602b80810fa242ca861c80110cd0d461d48350a0f341e405850c18562417285fc86710f3243c43c50bd810e0af40674441811211023f3c05701621f9c48687d900de001411450bb81d607ba83dc0b120f604ea222c089088942e603182bf019d42b68568444a16f17d42ea50a981ae120c85450b388f6015c1d490b2a16b015c859c40307b91fae3f580b0a163223c25750af8e3a0b72856c027019d419683280b08fd71fac3ee806e8fe31fc405843518d5a10c21a5c351069623ea855c3af0c7542a620487cf80ae1f3a830c7e7016108a68308228a14f057c83550a1a14202c2852c057007a01aa851c7dd106d41ae02b87e51172207c113800f000a41aa3f2c0570fc21fec3f25079a0f208b2850c7ed10b323a442c506f802a02c483787ca904f22e4413509f80c20754291815290c723fc431486f90ba21ba403c8b9100d1fa63f480b09f7f02c42598fbf0fcd427607a813884c70d4c1314bef89a617342cb4b7580fe098a425c91510952c965928b4319a2043c5d74b25964a04340888bee964b2dd408a8b249ff31ec4481891512251f5e3eb88a0915b24544564905920e24123f7c7ef0161226e48a889a9047208c7fc82d48363037c0d8491192221ec284dc495019d1f4e06e87d2a13302c48378824a12f2434411509583ee194c117509391fe206a3eec8ff0fb9424602c80b120f60502424c91f10913e8e412883505b123ee3b087b11f4623ea48bc9170f61421e03f805b03ee421c1328819211f243c4125079a0f2206a846c05b210d4166352873c902f086c14f47d38106010c04b47d190de02c43e987f08f93205c40f87c90fa21f64436905890d31fac05847cf81621f9c3f587c90f9e1f644349059a0b201ba845c8ff10d1422640f88b910d9421e0fb8228a10b0ea428b83e2a107057c82d4fed808a3fb2840c05901ae057c3fbc0b10fce1fac3e487cf0fb21fdc3f2c06b000604e216dc2db0161024604882d50fca20d64878834a0ff022424780cea0ef41dc058507d91fe1fda83dc7f720f323fc3f550778fda3fa409c42db8fde0b6c41dc7d11075416600383dc8363020c0d890588fe724343f9505b80d602c482d87d8900b23a44025067a0ce205a83ac1b9027101de02f8076a0e7243440b4801921e2002432c90d10c941c6058880120df243c3f45065a0ca1fba0cbc085032d41b607b81508ff31fe4474881ca0d704e403590698fe6419e48687d8a0bf021c82f5065844e418e3e8881e91b3245446c5061903e02c43e887eea0bf0b1c13b505d83ee089a82dc90d0fcd41660258096a0af1a9c3cf48f58e561f563ea88f4a0ab128c2365053843a0c820cdc0850335414638287c0a027159c255868b2025413e2e18500a09b15cc3d0504b840608143b747d78fae242a824c1e9019d411e25585f8a08b052c19d50438ef21a243cd504182fa068281fc6cf0f6940f63be83d70a3140ee1818322a06b1ec42fe9035122540e60ff80348af71e0c2bd87a0a06f17e444d9035922a22fa7f0c4d50aea171408e8502907f1ec47f0883ea067048419150318b721ed2817c80d113b241c44e48ab9156247c404502d8efe1f02815c7810f3d40a645988c710a1409e44c879d923e22aa34ec69d0f39409628c8899114b247c452502386d20dac1888274a043241c41f501f85f20b9c067501d84120b2413a501b858e09ca80cc2c504e9405e2e186eb079a11b280ac6e10b7210dc23650138f3617e4265c905120e2302260c4c10176132a808c63b0f661402807c7730a92133c275500d803600c41e9500b83fa07ec1b6500986d20db404381fb058e09d2803c38d06d14016299852b0211400e18f80fb025115061da8540a003022424b83b508893ffe7ff8ea908023a8a7ffcff11d5610147504ffd85b23fee40b8ff9921a20ca7fbc49d03aa14cc2f94ff5921a21527f9c0bb019607ba7f8c41707fe3a927f2cfd51fca14fa7f7c06507de1e341f64fed80be03940b980769fd721ac7f4c8e90ff1198e1f7865b8cb6198c3b74fe7860a0c827f2c7891fa93f8e06080c700693f86483891683ff07f40ff876e9fbf019424b83ec9f97017c0768fca9fbb12840674fdb8b7e11ca7ecc7630ed214f27ebc4931fab072c2f94fd38f021e8a7e8c7891c2512c623d84b09f9f03940e3816d03dd3f36072805f1f9705dc03b4fc982ea163a7e3c6ef0f693f163bf87a09f8718247e0c49309913efe486888e8a83022424b843c8a7715043b2853a8c1f183c3da4fbd8a7a14ec3c68fba9f6302241d78fb09f7712447dcc065075a0fba7dbc49109913ed602f849107dd3ece02f80e900ed3ec622d848f08793ebe24883ec9f5b1bbc7d5c5c70f693ea63d484250da63e9e2ca8fa58f6222ac7d1c91f12213e8616482769f3f08041394f9d8f521b4c21286b49f371ec441688f712313e663778f978b7e1ed27cac7a9084a166a7c9c6731f153e4608381949beb37d46ff854b1c2137d62a8855d1be93e3e26c84db00693e367c686d5043a33ca7c6c21b043a307a7c5c201058a08f27c4c7a90b9a134c2ca4f878dae114a7c2cf831a22159c69e4f838aa2155468a479b8ee21e6a7c0c4a7095637a27bfc3d7083d) (ReplayFast.packedGroup 6 0x418c434800b045d465e0408487118d465604180df019d464e2dc85b0a32319643b0c8cd0ec1463e02780989dcb036406980d71dc946361d4840923170f74863806e83cb12740e2852b0f02169c0f285f2a313072c07690cea30f016428b89071fd605028c2c03f01ae105403751838c421b128c0c04301311cce1618733092a1c6a8bfc0ff106945f60e680ff03251e062d38780a2f717cc8bcc7890f8145de30e8034a2eb03e40e281a9032545ce20b91718f321a4a872c6df21c945be0c98197020e16aa7d1c27f03ea3e8a8b6c07d00b60adc0dd9064a2d7143c0a050e98c5243a2337c6690cde1dba8b4c5c50f69459e2ef8612a2cb0ee41db876ea2c721bc1ed509980fe0acc1a99098a2c3419c117509da13a1fe4113515f89220fba8aec4d50a01456e38487bea2b3127c1f7515786060c828aac5c720d9454e24e83f4907f20fc18e515180c2074c067514f8fb241cc83a514d8f12452e2ef87c2a2931f8c44b84b2a28f07540a851458dc21b2a8a1c6e11f55450638987bea27f1c7437c513d8c3618ea89dc6dd22731c0c364513790b60e0a86cc06121b11cde39b87b4a26b170c3da429b85364392899c2c103ae4342898c6e71f553f760eb8fdca25f1884365512d81ce01da895c6e70f6944a642e8820a1d7074c03090eaa24f19141f7512582a600c41f65123803601da890d11106ad447e1d683eca23b0aac32587210df13f761678fdca233127488c511b8e461bea88cc53307e5445e17e8356a22b14cc1f651138922130a888c8491221443e1d6852107d944361d683d2a213231c3f887d910de4422885c41900e54426037800707b53ff6155864b0e423ff411751078a2e0502858c8c7216144161d683f4a2071f740375101893e3ee287fc5c10f6943f639182dca1f71e243df50f981ee054287bc2cf21eb127c0674fa385523e8c13250f3a0ea1fe482650f18dc60a82411c07f04fe208a869c0470fd9208e0fa882287630ecc1d8876ea18b01ac834904ca16b1e242ef87bea153244c46285f8a12b03b426150878c6a1ed2842c88b122541e626883c309d50cf60238076866b0cd43b3833ca0c308b47ffd08907b93fc63cc83449f0f216486048238552208a048c07b0121247e02d8228923b016c83c466380ca198a022c04500ed246e04090a89233120c86247c980ba1f22131c07f04c5245615682dc86a302041a8490f891a175a486c05d2129241e242908491ff1a0c7ff48fd80ca434a47bc47d216923b6158908691d710647f8406f80ae01ba035c05700d501c602b807080db015c036407380ae01ca35ac7a70d691ade3d386b68d671e9c35946b18f4e1ac22ccc7a90b3116563d48594844f016c113426580fe09920c0c07d0301060e03e818287bf01741ef43dd80ba0f72216c08108590f6e02e83da87c701741f143e180ba0f82115c05b045508b602d822c828301640a0413b80b204ea09ec059027904fe02c813e8273016409c442b810210aa217c081085d23a62548f86863b1dd418e44f18ee613c2277c77309dd13b63b984ec84cf01fc1334431810210c21abc7ab06ad166e3d4859a8b2f1ea42cb435f8f560d7a1aec7ab06b90d6e3d5835a86b31eac1ac44eb8ee613aa465c9071195229e48388a690e7241c43948e3922a23f2442c915110920ae48a882a90172454405401591fe0052468c8ff11a1205647f8814918f24348304877921a238a42fc90d10ed214e42f88529083217c420483190be20c2408c85f1021231646388c49167231c45948a1918e2282445c8c71115203e463880e91bb23dc46e48cd91ee2332444c8f7111121d647b887491af247c46b48c9923e232242ec85d11d9235642e88d49177217445d48a990ba22a244bc85d112d22e645c88ea91a722e446948479172211a45bc8e9116d211647488448f97243c3e54861921e2182409c90f10251ec648e87b09227246c3d848fd92261ec23e6c9190f611d8647e8760802b1f3400a47cb8f960052860c35303760acc1bf507580b64302826c0f500b241d25f7c7a917dd40763c1904ca037021c80e5019810e4062801c08720353f0e02890029f5f01947d74fb781d23eda7cfc0ed1f8510f6044843c813f020c04f409b8106026a7c9c0631f2510fe044843e88870224221423d80c608f213dc08704f509ce043827284eb021c13a4277810e09da7c8c0871f3d09e6043827887df01941f7415180c205420abc06102ad056603081588133020c04c40978106025a04ec08301390556030815482a701840a94781810a3e420cac0850329064e0428192833302140cc43f180ca0fc21f9c06507e50fb603283ec8d3b1e0434e4fdf876a3f7a877c0491f993e2e0318f8aa1db010c06e8076a1d70b3c84d506d8dd61ed20b5c1c700c205ac83650e98c4e00d242ac90d10aa0e0a873c6e10f6920b647b882ca1cb186c365483580c2071c0b681509047208c1324825906a209284ec1bb00b642727ebc6091fad438e011803107dd42868508384a1c3184426450df8396181c0f743f580ca0fd282ec7030f89216e45c885a903f035c853481b856e016c40d4807900e207a40dc1bb06a641741c2881b11fe215a440c85d11011ffe48687fea1bb02140e890d0a1b70bf41b888faa1b3071c0675099a132099a7d0c0871f41435e0248fb2a1ab1274340422f80b6)) (q (ReplayFast.packedGroup 6 0x5860b0813ea44b17dc2ea5223839e0d940c9522181d6487e0e480cea43b03ac90dc1cb019d486624f83f2a42f1ce424884c4a42b0af414a921383f609ca908c44d08923af2907c7d51211483676281611d5d482e36686e10879482624f87bea40f03b406f8ec29e030aac1578f00a40b14841dc87bf0cd20fba901c6ad1f454806339823ca3ff231448951fd8d5a1bea8fdc087058e033a8fcc6e10d8d47de2dd81b4a3eb03cc07a8eb0a0f7016483d51f385520b544128b7484cb0aa40fa827f04c947c6245864907b947be0e680ff02b147b629091eb893a0fca8eac49723a947a61b29002a3cf06cc3da51e5870e0c2c1b351e38b82474a8f0c4cf0a8e13b28efc5bd0f6947762de8500a3b713742d6413381f2064a096c133003604b28ecd02f09d9475e26b8500a3ab0ed41f751d38dda1ed28e8c6e50e85473e3e687d50e5947361d783d2a3971dac32051c99142244a8e3c5b709ae140a8e2c30506d9470e44d84eaa383135c28351bf879a141a8dec885117d46e636a891111ae1ad28dbc7910a8546d63c88338a3670bd439e51ab89aa14128d3c21d064d46867cd8292a33f1f3446e86b6a32b13542815177879a1902584c79102960ce2582c61b0d892c062dc84370b552abe2dd8aae95e3203c4894ae1917e17e2557c18d0b592a4630f803494af01f4040919b09a222bc516c89d09d92246430889093e316e483649bf89521b5c22a49278c3e45da3a4c8d712211ae626b85aa8b3b27c45168749116a214c458882d00f601fc367859d16021b8c4df829105a246e41d0459d8e9222c446e86e50d9e1674578892715c216d42ee808100fe1ad437886b90f7e1d942d54a2d8b3a2bc44938ae10b6a17743a488b111ba27c43728b050d7216ac3b287bf23561bc45668b0093e31674578892715c226162da87b4924f249c516919e924f249c58287a90e9222c446e879d0b3a2bc43788acd1602465454886d7161217042de8985155e1dcc488837514ae0e344f84b098e9222c446e8927160a1bc45668b0116121ed48d586bb0dc61d9c3dc8367137e0dcc52b51958b3a2bc42df90e696131d2445a88110b3a2bc403e807b03ce068c4c24acd810201fc36886b4924f1d2445888dd0b3a2bc44939195152216fc7244927959a39242ce8af10bc61794372892700f2180480f873e959b1d2445888dd0dca22bc2ce8af11c9216fc2de8a91155e13448ca87bf0ec61ddc3c4877f159a2c242a591a0a32b01fc37887031f3a2c0253ac70b019d1d262ce8af10e9229d4724c6e50f6929d6582859d15e21d24040807b00fe392457085dd20da2a4436b86b90b5e16ac3b287c30f7e1bc48ca8a75160146560e782cf124e020403d807f0e261ed435d91951dbd1ae68368a910b3a2bc42ee91a7145a1ae43df51ad822a06928d3cb050dae020403d807f1602469c3788a758d6a237c4458a74a34f28b43df4ed788aa1c7c35a4a7588aa129c53a46b98d721ed2724c59d15e21d2403e8081233616642cd8aaf0b9613342698acd0f1215c429c86131f7614023a4c07d010216d42de8e488b3b16748db874910a222cc76b89850f5e01ec407807d03453b5e03e80810b8a16ec7244749a36e16743d791a7145a01f403f8749130a171c54886d70da61b6c5828b01137e186c38187c10d8e0df413691b49c932b848cd8aae8e971a8c3cf4749a36e16743d78a2d124e01f4040807b00fe46e43e187c10b9612843a488090f3a166457085a10b3e17b47998ed7059246523a4c7af00fa01ec0d1459da34e1ed4516807d010201fc2ce88e111be214c44588b31c922b842cc859b0b961d7c3e1837d235916763a4874b160228b403e808100fe1ad435b86f10c2a1d743df87c10b960df42ce8ae10b3222d442991ad86be46b22cec07d010201fc2dd859d0b42167c4c2876f1e660dd41b08a568e931d2c58087a7145a020403f91b723661d2448888d70d6a1bc48dc87c08e9301f4040807f0ee61d1c3a48aaf0d6e16dc46f8ae11166166a8ddc91105fa21241ae4ff99ff21e6a8dcc07d00fe0df41ad91ac8e971d2c8dbd1a70f6946d61ad8a569c93020403d85b9152211542528a748e9728b403e80810e96295c1c687c30f82172c3818b05236a26144f891b715c216e42d0859f1522392c7249085234946de03e80810f52166445888b31112244c8d287731522170c55751b580fa02042e285bb0b8e2abc5708a912336469444488b093e30dec1bc89bf13e209b418283668e97469c03e808100f61d2c1b98375137e26142e285bb0b8e2abc5708a91233622c444491a508aa2c14251870305e21cfa3a5c7ab145a01f4040807f23660d6c1ae837d0e961f0c3e087cd1222172c38188890f3a16645828ae1234a16e454851b380fa0204428885311661ec43b98749155e166c2db8ae0a3630bf41ae51a7a34e1b9458251af83f609d28d3c6cf145a469c8d791a50dd62a428d2c08100f646928d7c6cf010201fc44486ed0dbe26fc58087a70d6a1adc37887470f821f341b991ad871a295a8d5c6e3137e0dcc1bb8a5713e20c141c687c10d760d9a8d3c6cf010201ec46f888b0dd6469a46dc90511b546a617483a0a34f2a448d2c4a908a9468e3dd8368a343241444e879b09d61a0c1e0863a945b1e2c516519f8f820e44516519d8dc61ed28cdc4d10b35466602d886d2116) (q (ReplayFast.packedGroup 6 0x23a684288e89e431bcc30b86b09deb05a42ff4ed18dde02541504ecd809e027a73cc089010e44ba504c08d042f020c04386ed042d02360468a089c9b15141e085049c8f238c3ab84ec945f45840374a298f4e44e452d4a1d821e49a24cdc5c320d9248e3c390508fd315147e247cb8efe1d2a214c4a70e510c061808ed108923b32180c44d089e3c9217fc4ab2221034e25490a8811b02343d580d30112021451f899b06e6493417f8a290602288c9318a190ee6244c4509255143a10a48f085cb021616bc2d985bb0eda25bc191811513a510a63d5924d06e61dcc2a386f4860328a44cd924d06e61eac0418085060225bc21485c5203a06d450e81df024a173449c89d30aa61dd437ad1ff0bf510a6180896f1452266c92683730f56020c0428a190ee610a450e86f5036a042c8e491e08deb28a450e85cd0b22030405e85f3143202cc01680190b8e284c50784c307a612941e18f688853286451480c1016600b400c857b1272283c03b84290b8e284c26183d3094a0f0c792815f1d3510a63b9924d06e61eac0418085036a042c8e4926c860302f4059819d02fa0c042bd81ee860328a42c8899b249a0dcc3d580c1017a02142f98a1d17de17344598e4d12250bfe0468a3f01a60bfc180857d1f890c0650c81e712de05f40598029003202143bf87a10b0624e40958077021e39e40af8ef4811b034c4cd8a2f1e6a25bc5148f33011a0bfe9398a22811b286492683730ee21eac0be84d10f622444408879d11ae466c2cb808d1426023c0d1408d890a05f4926892306e6020c03c8087010a41bc51d8efb146a09842148ed51e42391c045808d03821d7418082ff0d661f2c37a87e8a0df16fc93a4f33a4c6288c0be924d12460dcc3b887ab0112020c03c8087010a1ec4408883110a6491c4e992891df628d41308ed506ba3ccc790835b051a022c046830105fe109c21482ad037e41ba944c17d06e60834190832705f6042c72382850349491e92683730112021c17e8e4704c2491a928c4d50bbe1e2429e524383d604aa89cc6dd22713cd60f38a28945f266c0698a2f1e690d0e36d83429e6b17d41b987710f5649344b78f352486286448988a1118a49440ef8938a4a3022404185ff0bf6172c92885c70b76284c51184d124da13ac228844902ba3b3a928c089010602140da85af021649b45114f35810602142e281b503be049476cc9390682274a517c99b06e61dc43d58087010a28bc9268a191222498c3ce8a2302fa2fbc50e9251251215d476c8f3504c228d2944c19d0bea02f405981ee9db3020c04285751db2023c50992878b86439a942d17b0f8949fe09091a69df7022404390e4945f266c2ae927f114213a40ce8089010600a400c8087010a43945178317022a04c427684cd146a3bec13091931d6e023c50952838de20df43e04a2f8aba0dcc3d592830ee2493434d88e3141e28bc4819042a507157493f88a113a6469c10e810b064213c43b583c10c7d4a063b58320a4ff0dcc3b887ab249a244a939c5b524e549d63739274938b022404386d321ca271293ec6f10f8149ee10d829ca4bf020c04382f124bd49e62de8571232949de24386fd11721fba93ac089010612e42395273811202142ee85ae9df7021c042896f1432288c51a89d302fa04541308efa8687022404386d5068549c621286b0a4df10942ca526d8abe49ae26884eca4c7022404285b724c549a6267854d09d9499e21286b6a4cb2104451526389ae16c2798c2611e61034e06980bd005205640a8857b147d49862e587c2a2231f343ea87289c8f1eac043808506ba391c888525f8dd20a82920c6d504c20d7435988f591ba213a14dc8f50f99034e9208a090536034c92f896f017a00a40ac83750f120df43e086f10f86172c8a687710f560e841688a3b133628a436c87cd12261f54462872b0f3217ea92fc29b06fa497617a83a081a7020c06987b3010e0a8417680bd00520564069829b06fa1e243e187c10a5a49728c6c483231949763d9808701060a8c06080bf011200a401590e504421c6c18a925b8c321dba92cc7490d650a6e920829b12dd495e17482a0a2431eac1b99120853705ac14d4a978112021c36886d70687439454b429b94120a6c01480bd0686056492a83750ee21eac3d8885306b205f4511525581120214747429b8536034a929cb030daa270289cc089010e44e277fceff161e1b644e24eff8da21b544e4429b8f6602240418087249a266c15082a305e228ec14d86d11469085e10b82a29d1f13742f385b281a700a405e815102de034a1a1c2fb05fa0c8c4e940d3817a00a40ac9249144602f4014815103d6034a089c6d71225034e05e802902b205ac8ca9241141205440ad8083010a20d44b7817d1432490c77f8ed91d1e045408980d3068601ac42387e0a4a3159c507524f843a0962926c089010e1b54923524b899211ca924c089010a13742d85247a1ca28d2922caa90aba2b7a921ca190aba28a2920c029017a077c0a8523f8fae13b2516ca2d122d48f68e484eaa4771ea447152398e061cfa91bc74f0eb6146291ac53d0a7e12747dc51218daa09848904207840e08243b7523380fe0aa43f750bf89060ea41f190bf086148c624383a90ca60f8a917c65307c148b607a907aa45710fc22285b923b548a60408485118d489e15b81c310d1) (ReplayFast.packedGroup 6 0x20bc36788df13da1b7c53c8545010201ec25383c308aa221c44e84f1201e0444568857912b1270e37686df138527b636f8ab291bf0a442be857f0dbe237a3a4c7490f35237e588834112b11d2648288868d6b1b7c57a42918e920dc4367882f0522020403f86ed133a0e344f689fb11be27dc93e86b493f7172c03e8081111622cc8d28599137617744db49f78f1626624f6d1cd133124860c6932891c31d9c80347498d9e20bc1488775010201fc3a486b51e421adc378859d0eb64a242e587a70d9e1bb43e68fa9111226dc8d285dd13751d2636787a70eea1d22148c7a70eea020403f83772372020403d807f1f360a4439187cd11121152417c7750d9e020403f86df0dda1b943758a951536269c3d383770e921ad479086b70de216743ae87870f820df4890882e90630c2c19b482f871a291a414c8290dd6277a414c08100f61b3c4ed86e513f6129c22a888311ae1e7403e807f0dbe27dc79086b70b3a1d6c34d8f9513d21b944fd88290d9e020403d807f0d6a3c8437887230b3a115494487871112172c2ee85e70f3e230c4f689e7140215442fc482990521b944fd482992421b3c03c808100f601fc36f89f7105220bc2ce88310d6a1adc37886150f0e4a24376869b0cf219dc3e08235203212740eb80cf1ea203847714831905e167441486cf00fa020446f88d9116623c4418872b0de21e1c94487c10b9616644f485dd13da4d4c4ef86ef13260dcc1c689d49063238441886cf00f601fc1489350905f20a436f89f70d9e020437993471e4120a636f89f70d9e01ec03f86830dda1bac4c989df10520a441478373041a2754417859d0d0e276a417c6eb13be1b3c040807b00fe186431f83c108ae220c46b86b50de24d32414c6cf010201ec03f8829105e235c4458ed6a6a712a48d2872d111623e29a8c6ed13254d3e2ce86998d324b3a9a6c78726970e343e0534987224aa29a3c8d911e21caa9a2c8c7001a0f6a9a1c76b0cf94d0630d86df0c79482e90586c6a66f0e9401f93370fb2219483983dd015e08b299fc22d20ce01aa99ec76d06754cee1828368a6730e941ef518b89360b24360871a8f93462c3e4533782be01c299ac1f3044d4cce2f391daa663014409852f786f20dec6104e778b7a140a0b3c1671ced4ba6201930691ff4ba447f500986da0a5480448eba5d23aac4758eaca5d34bdc97452a7820e4a9a997c0af015a089c996c7f9027d4cae0f982b7044d460606e9180a653135c2d6532783a204ca992c76f0762189401a5323875a3eba215c3a7089210aa990c65f22b140661009018a63f0adc48e531d808210341e2531b8dc2189c21a86c4a63307e411e531784da0a7a7dfc2ad01b61c9c7df4ef99d02057c77c4ac78a9a154c2ac8e009557012403b4aa1958e2aac2a88aa0958f15742a58ac6a567194c959531589a213aa8e1c4d123854b260f992ba88c3031c0138461259147fe8ff85fea6271814988c5910be54c3e2d481948c17182c3da530d96ea209c919530b8382145c09d530988b63ec48e383d2a60f4c1c20784151ee14c1e7af841b1ec54c162dc8472a5e7009c00b85bd25e54c0e31d93018ed2141a97fc58f0b1a170c26a8506a5cf100497352fda41e1ca23ebc7d70f354bee3b687670a854be606b82ab118e41ec3ec800300d54bde203840308123dea97ac1f7123d4236158908ca5e716fc1e952f180220f8a977c6e90f694bb63bf87a29ce33a9c2278e70a46f48dc32b52eb804e005c37583d2a5d34ba420c841b1ee94ba67b7841d1ee14b9e1fd8e9aa5cb186431e52e38ed21d8c29f52e190f2206233fc2b720d519ee33f87630cf54b7e2e19194a5bb13548dfc5c3237d4b6e34b878d25854b6621b86c4a5af031c01392d6a45b06e491652cd8f124b3296bc6e70dba10fa968d2d11449462e009800523154b56267903ca5a701949698f078806103c78352d380ca017c73ece7d07ee39ea968c4ab146d4b3e3bf879e94df1e0c3cf4a69822213c24a9c4cf09d5252e4a58953158e15a453449538aa6155c537494b92a624fc2a7894aa59b019403084d50a7d4b2e11787f902814b2636f843e92cf1e143cf492992ce24a2963c5bb0f6940de81b84eaa397472c19052c580c60184181833aa0af1dfc82b52c380ca018c960c6190cf922f6267903d0bf2229445e52bf80c601841c88334a57b07cc436906304554aee155891e8f931f2411752b984f60c2c1b452b7874a0fe41ed52b583e64ace15c822ea207440c44952b190c621ea957cfe307dd4ab631086cc88c7118c955c3af08794aa63c587c0a54f169c0cd52a58b26060a951c1c305760e12950c1b901ea050294fc05903821fba94ec0df0356025a94dc3bd0edd4a662d48540a52f0ac41175295820614bc0ac5293837e0502928c3d100a219024f1c3912299251e24d86bd077a10fa334c5df216a45342b8927924a2184c0b5832b09aa14e42808fbb0cd21dba498c1ed019d24a64948947022a24c24b3c9e312ce04444bd49e3821e04344f1529180c2054c01480cea51f2cac0478b1ca51b22ac0d1528b8e0a4a263c387bea4eb1de43cd524d89aa491e3c8876ea39b1e2c1c887c2a2c313742d591d50a8544be26b86090c2216b48ba91c6a10b07248fd4f3586f63cd2828c43708e93da631e863b00aa473279ac6db011e3cce3e6888908b1)))) (q (q (ReplayFast.packedGroup 6 0xe3426a942aa85b0e34811836b27eb0b243e0433f86160e5c3c593f5067d50ae3b6876506d207442f984a10f8127de1b389f70edd50a63b29427871a1f0aa12c9110f3a3e52a11cc850eea38b46f68c8709520ddc8545421879a507e1d7843ea83b3f4c6aa541b8622187c3b7502b8d0640aaa0cc5cd15c23e2262ecc5d0da61b543688c5ea82f12a42528dbaa82b12942b385f8990b321436a86d11911504ea0986d30daa3182a09cc870db637b2a08c6d50da230d2a07c78f046e186434d867898eb31d436d8dde89e71d9427987a2a81b187c30c92aea8171254264540989aa15cc28054078cfa19e4a02c49f07d93f4e1a08b528d431a847e953d78f524f5a418c30b072e1e2c41854038952023c22a4deb8ef2355a642ce2d0db2321a62ecc5d1bd61b6c6424c5d8dae1b6462e537789aa4dda9e5c519114e22ba952d2a5279550060258096a7ff05442a153fd86ee2e729fdc80d102240843d88759063936c62a885671b614dde2b99376a7f30ddc5d0483190620d9a9fbc5c51c914fd680c8366a7e70db41b482c704e94fc625285f8a49b0c2c9264ff98ee23fe29f7c417082210147af53ed8d4a190a9f5c61f042618f29f4c6e50c321a5c31d53e78f1a1dba9f2c78f26494f8e2a28502a7c316dc26b805500a2141a9d3c6e5274d4d369a68274a7bf0b9c1d04c6389a6318a1b7c30b06dd4f7626893db899e383a9ecc683259d4d3630f934ca7af134491e53d58aba36d29e9c19527a300bc13a53cf81be025a9dec5bf27794f3628b8ec6a7970e344c353c991a621b29e3c75f06390e6e0c7839b0b5a1d943e153c58ef23262548c6430c7a0f3c54853c38ace32c29e0c6a50e850cee3c7833a94df1a8c537539f8c321e3c9cf523d8ee648f29b3d36706394efe3c8814b0a7906860bd81a0a77b12e43094831a03220c29ddc77f0f7d4ee63df86f10d614ede026809ea76b1d9c3cf529b87764a6a9d9c6a50e754ec636a86d318214ebe0478456a75b0ddc5c5438786160e1c1b453ab811e46829d4c08f1226222c22b53a7877a0ebc9d2c6a50c754e8e1e98640a743013404c539f846e19f29cec2ed102d4e6e30c86970c794e661cb878b0f854e5e8e484f0a72b04545165393894a47fa9c8c3b5092e10fa4c3c9870f852fce2a58bf2a71f045452b538da05e47829c5c7890edd4e2624784c8a70f123c30948db9536236c9b65385888a123c23b44cb8bf6132c3cd53838b9a404a9c0c0f902514dfe3b8877513fd40a6814835ca6fb032c0a84ae1915a2b829bdc2e905494de610d8640a61f0ef42225205a61e48129bbc7830a714dd63c386190d014dce3c38680a1570ef4855537188be1ed29b7c20903f618f29b6c68524e937062ae85611b814dae3b487630a714da6345879aa6c718649b153678ebe13b29b2c0ed09914d8e34d8676a54b0e349524319913a0c64276536182f60da29afc4ab23fd4d7646c88f10e514d4e1749352a6b712ac65d53598aa2159c6d15357806a0c4c47fc4e10edd23ae47f88eaa04f13448cd902709d54d5606d90b0a6a7086c15251b186e246c29a8c3d70cad4d360fd864084470f3c1118640a68f302408a8e06a66f1dc43b98cd2a62f0714067519f8f4e467a987c37106f22f32974c55b0aba372a973c2f107414a9e10082c504f54a963e287c30f0e462a93ec77f0f85490607c8130a45f156c2ae85471b65489e08a8a14a3770dc43d591baa44b1eac3d38ca8a44315742a38cdaa42f156c2ae8cbea40b32a41ba8baea133149490240d583764262048c0d5012148061fe9336a3730dcc92050fd81b643f28d2c05b244d461e23f9224a2d707048c3509d856e427240fc2ab103d246606c8918a25f128c974504186ea4102887c6e3262d414620492e6a03706f49524f9b8b7241427c8c5bd225d3d460e0916a9e43122c9174ed781de485a71bc2c124412c460df8138961b1b5c8d242638566098a1a8c48306a1243e0e1890e921b0ad4486490780ba241a490c5b7124110ae23d842a960b074498746698f1219a254dc6d11e4129e6166920085230dc41484a598dbe2c12523c1d1254d271636d89c494531eac514478183a21e024fbc6bf203527b61628f9083571b7c0d549c78d3e0fba4acc16f1fe5223632987c8910f16b43b6836c852301f403f91b0835706ac14886e5161920be25082c9019d0a4641481ab0dca1dd441782910dda1e9c36789c70f9a020403d807f105a222446e829308ae1adc10683c10c2a185c31f869b0b391ad624e910e85230ddc37686e5138d06ae41481ab0dbe221c444829100fa02042e586b50b322b9444688c30b9620bc25485fc91bf12a42fc4887852201f404085cb0d6a1664572882f0d9e256235ac291105e1b3c03e807b116222d44448811234a1ad40f3888711bd25668d2888d8bba1ad22bcc49b0f7d06ae41482910e3a20bc3ba86cf010201ec2bc86b5234a2234444881112b227b4376838d0f8a1f0c3b3878713ee401c1b383770356462c71b87cc93db1b3c4fd89ed0dc629624fdc7750f560dc43e649ed93da0dc41bb899c93db1dd436787cd0f561b7c52c49598522221c36f8958930f1d9c1b3495980fa01ec46fc1a3130d221e1bc8377130e1b8c4b1457990520a4441787b30d9e01f4040807b0af2184c25181e708aa223440886df130e0de40d145798522) (ReplayFast.packedGroup 6 0x1f12631c4d118c54fd626884d31bed12ee1cc93f506cd12d625d84b5019d512e30b86b288a70f04229537da8964df2a12c7a7284951a61e385069ba7172c6e950458f224112a33c5ef0f7d4c36154930ca8cb1bc435950ad811242b2a04c5c52811518e25491fea8c30ddc4714e238f521e9c711545fa05a128493e50f580ca43d28ded1bd08a551762128452a8b745941fa5459859209d2a2bc4a708a55156025812ea8a715a46d554518196130a0c2c3050309513e06682c9250951360818154860b0c1482944df89be4e2a82ac42320a9512e24c8440a893087431f4fa59f4a50daa23c79d0b2d510e3cf87a50f06161aa1fc7a90f4e377a47cc8c511f150ae1e1923ca763109454d4185a0ae0612477c8c911dd06160c2818d27070e34a154e478bf222fc44d8e46a6b3126421f52e98786403a936c7a711c5374e37887be9b5f04449364c698c3218fa614c6e5273520c63728642830b30a48aa81851062325c65b8c69192a13cc6478c8d09a236bc2128c9a98eb16549c1859a98d330a40c28831192130a64189155030a30a46348c750f5e0ddc6e98c79190e31846288de389a210942ad8daf878612946d74dd386ee30b42ae83770f5e309c2688c2518660f0c25284251b5f13ac2298c7b9112227a63ac185185231a43ba8c75282650d44718913117e228463d8dbd1bc6156c1e184a5201e17e470785cb198f1e24a134c7ba8261dd448988b3030a13446968c7b0c5a4ba43c4943f1f5131ee268877527ae0f0c6638dca98eb1dd42ae8c7b1b5e31d49ac88bf1206157468984a5208617e49d88d469b5f31ec83c84d10f5215743ba93d712260f0c4598d19198f3e549c18fa898f7348c83c87a90aba1dd448988e327ae23144818d0d0782410c693878727d234ac255944298d3374c6aa8e1f18f6331a614c185185206146988c691b5e36ac6eb84a5288e15a40ef8b76a88f37ec3ba8df9122622cc6eb8e05084a3e246fb8789118a510e2fc943f8b96509a6d7cc691bf2347c6d7877511c6240c48988c51a1e129482185f91a664ec62e58787284d41e683c86db0da630ca83ccd290daa309a6e9c377185d331e6638775122622846928d1520f23512614c377185131a66e986db0da631a26e9cdd30daa314a279d3b109e63072a1bc4d10b2d06d60da80df013550a62688f94a847007401983d2a6b3226c47187a90eae1e9c9ac84ea9c3f1ea43d38e1ea83b1d4491e4c7598ea1b4c36a8c5698f731ec36986d518b131ee6f286db18f54f0e352821f0c854d666ef83c31b71492e3458ff899d333a465a522f8aba15842b28b6a9bfb159c6fe4df98f521e9c6fc52178db23fe27dec7791a6537ce30f82130c8136be2b38d0e99d3157c2b18dc299cb35542ad8d1c998f15746604cbf82d63ef265bccb7197e33ac2ad8cd2996f32dc90b93c2996f32dc2b08ccc998334c42b08d14996b2e0c5b6855b16ed18ce041808901660304925462d8c6648bc9ac862c967f50bc1b34ac78c6648bca1e8b77158e37da319ccb5167e18ca65acdf31c0215546d34b3f8a9615846d7494b87da19ea3a4c06100be05e2319cdc30a92384a316cdf70a9e36aa0c4c05f00c6096a0c2c5c5030a50fca144185967e50a41e883cb0b8a252ca1483cd0b8a062472484c118ba0f2c22183c1030a18b40ef858d0f6a18cca0e8cc728463ddc7bd874919ea33242128ce48e9332d4663462d99ba33546608ce719d633a465b862d084a1dec2aa84a70e92114a0c4c5c5031132d6490868b1969508e25484ab195d5076a0e85670a9e336aa0eccbf0aa232ca663ccd9198e338c6798cbd084a1294a0c4ae197de1734570538382f6511a976c6170de61aca961c7a90f4e3382678c77b192532e6345868719e12cfe182812506452cf659f8b3d0aa632ca59fc5690a9e2cfa65accaf196650dc65a4b518d1632e2490ccf30d1632ea316ccb70d1633a2279c6db198906162e29429030a062626b8921031a17aca1085b0830b50a41e883cb0b8a39240c2877f0f6a18cc31692ed09e61dbc27e857328360c4ca168fe303123f5496193ba830b50a41e883cb0b8a06144a5c4d50f12506c4a58189010a0e345a8494b8f123924063838d22f21ed431992c2830b50740ef942907960f3422185c51c920f442c6838d288606144a581a916a30da41b58087285d06160c2858d09822d44a1a8c5d0eea508c9c1837711c622fc0d485fb288f172ca1c538398f23184a238c8896a30d045a78b5116924e0c5ac5447884a12a47bb53838ef64e0aa0ec1df28520f2c1e885c51c920e343da86330c5a507426a8789271645e4a1384a1258650bca22c085010e0daa961c0c525861c6aa0ec1852839510e1c685c50a061d94a1394418f8212847ea543f8f6a18cc967543d8ad615442b38b6696f313549c54189a85e00d40c493f2830b0e1c0c48184867f0cfc2ac856d1b5d0cfe5b5855516f106161c3833f030a054aa1dc0bb0be5508ea1a94231c4a173470c542f86220c4c01a542d810a020c0da54298b8a50bca1485c50a0e0e340d4942b86d60da4043942ca85350aca149438a6fb4004220937d0a8550e64709426a8531714a1481a90a0d50de2549432a86b1ea43d38e24a8671094a0c54318f521e9c6a45385a70a11d2a17c4d724c624840c685eb0b62455421f803327e650b63b3942ca857)) (q (ReplayFast.packedGroup 6 0x53bc51294e90f12172c3c3878b29fa53fc2a885cd29e6240c44d8a1f29ea28542db92d70eca030c01185b70b5616b43da8193023a118428352d78eca16ac3da92d7254953fe3c58a1aa9fb1e2ca7dc34112690d6617e837106b153cea798a2aa9f30bd4352825aa9ef1aa438d54f5a3c204540ef896ca9e7410c50554f18dbe1ed2a77c78b139d53b60ef898ca9d70ff47b554e98efe1e2c51e54e78b6e1ed2a72c023002e535aa71c11509e1535ea6b8178a9c31d9c82954df8f12019403094dd89ba5372962c791258953762f38542a9b708741294a25a57e2892a6cc30320a5535e0ef8130a47f48fc3cd54d58dd20bc439e54d381320a92a68c2d107412bee2858aa11576151c57d54bf8592081c95c50fd855e43f2a3cc783297d3d0636e8f40a4ef16eca3c42238dde088a8bbc6eb22ed3e6e3708f9a989316ec62451d78b6e475a334c5bd0cd141de040927688e3016483b446f88e21ecc23754cf855a1fbc41d8914a99b194c91894cba11208b27ffc6531ffe4acaa64c40f007e01b2a63c81d0fbe01ac002822ea45b01f491654c5808e40e2a61c21b25c953062df903ea97f15dc3d154bd8f0e1c643e054bba5161c14491869722661cf251ac05307a51e86076909a8343068451a87a10f8528d60d08a351462178c9efc1ed297112ee3e082c909760dac0828194a49707b4a5947d78dca1a9431e42998afe39da0d0c7a10f1235043bf8d5f03d62d5c2ac81e7178207740f687871aae1d9c3eb8a35146206842e585dd0bc63524a1880cf09a60a649ef8d5c85331dc49b687b512061b3c45688e30b2e0dd40bd83691a0d06863c48d410efe357c0f58b570ab2079c5e081dd03da1e1c6ab87770ece1d943eb8a3514621f1453a8d5d0d0a4db448187b50d9e492c8c585ab28623fe40d0837b06f2341c6198c9b28720a640ca80f90649492e3bf8d5f0ee21d9c36783671a0e37ae3d5837511c529d63848a748faf16f42e086031a6a2f040f58deb16ae043c3d0914d0f861f1493e8d410eee1e1c3848d5f0a9649a46ab8d5d0d0a1f5a5b8c68516e137ae2e08bc10b7a34d42da8d490c0628d451881ed03ba07aca5980cf16ae45343e282c91a82261c2a68deb1a0d1e860f38bc103d62d5c0f68a3514620e34a598d070bc61e843b287770f0e1e243bf8d571a82357c0d0c55906ea1eac9258d35021e37ac9348d49114616d42d688110341492e2de87b51a321b3c2ac86891ff11e860f38bc1071a341c1ba87ab146228d40f694b30bc607ac5ab81dd22b61efc6ae8717093612546ab87a122de184c2d785451a9237ac69a86690afa1ed46a08d191abe1b3c3be924a9bd7134408784ed205e41023d0cd570b7a16fc3068d351a521e8436b8d5f0aca37ac3428ff8a97352cc3e087c3296f0e84a5ac2c3243952ce1ca8393019d38b624a87be9bdb52cc71686d71bd952ce36886d31bdd52c636389ed0d0152be041808908e94efe29f94990a7946d60a593bf0eda46d2a56c7650ece04229e1c6e5079e4f0aa55c78f046e501a04dc0dd013552a630e83cb0c75529e321863d0c3a0f4aa51c6e507a24f0a9cdc5bb294519c6338876ea21b13442774027802e009c1e94ce58d4a1b949cd8619046e339410f910c99cb1e3c33e4cc199823392a52c053025d528e924947f00693b8630f8ee0851b098414653a38dca43fa9c9c3cd08ed3d3e1e584d90a0d3d0638086c69e7f1d4c1ac4ee7810a021c1b64ee18dca4e8a76ec6db272536060448d8085070a0c7a78ee7050a3d02141c28304fe0a1c77042839dba0a0c79f5247861a491a624c18b189151ee15e8276a48f1374923494ba8f6252a9d3d3a70889528615e8272a93f09841ab5451816e51420e6c1cd02a53be60fd82789d133be40b2815d1d1152760e680ff02a136061d780349acb35946b585611b0135962ae8d64a747007401993a2a22f0dc488b549b858e09eaa47d48f184152561dd843c998333042b39494a66f1dd499b5499893a0fbaa3fc5bb09ca062ca3f9497a6b216c2a3fc5bb28fe16b421f818b1fc54f6e9fa93db1bf5061e0c385aca92b343c68a855d1a39522e3a1948b0e79524e1d69488a87b0bf4890433fa87a0cfa6b2c5671ac95246081876ea91f32b41308cf491ff1e4447f5281a50218f2623cc4b0aba311aa44c307061200d2186c30d291131466288c7f0ab631b2a46c4dd28fd522e24a84c2a9130c3c01a54538926130a6d3d45316ca15ac6d354538aca15745b552f980b64be2674c4a50bfd32d66748cb528a638026f1c6d31bc5521e0a583348237046c19351bb8eea46ea672cce51a7152162538f7ea9070c543b7548181f603f43b74e478ee6391aa3fc5bb0b553676080853e81ab07dc06a4c4989ca16b25b8c6d71ff1221e30d86e304da1b1c5b8818d0b76221c3de836a96e345545b84b7b8956505c6ce4b718c361b8c13686c70d96126c21e83af26f12db6271843e8ac72dec5b685630a9a36ca599c5610ada2dc2596cb2d189215b45994b2d8aaa1564596547d805251ba6f8cdf10ac2152c6d64df19be215546d2547b8f1a19e25bdcdf716ee155c6d54b6d96da15245bd51478a7e451c29c5479831a16c2a3bc3ad07e142b624d90aca8eb096c19e8254a8e71e3c33c547183ce0612a37c019025e50b29a8c6f326a151b61c6914ca88f511c488546b8bc6) (q (ReplayFast.packedGroup 6 0x21c95655958ece1dac33b5589a9b228268e28a08a73f1a0cac4939f1617562458593d987224972585d3d916150a1e1748286ab271b44ac8cefb16254c1e04784588f471a0c20493068f0b1e143d146338dd618caac7c39107412c2e5858b170d0e2a0aac4d3432b11562e1c69444a4af1bb4041808724ad4d0e9a19584ab13562cac4958d871a0232ac5c083010e511493dd27b01195626041808724f54d0e1c682e901193b9e3b3934286170c2c7735587a88a549aac2d44523520232ac1c84906b1471604380852389430e48390c32035297e4e48b0f04c2297a182c7870c420c12ac0c4dd0b652a463758a90aaff00cc0188314aafb1bac31d53018b860f349809176aaf71e9c36988e2a21f09b488782a301c20262abcc61f042a45da87dc5e721f519661128658aaef2ce45a68115163955ce21986c4aad7127c86c5527a4be0232a5bc49b0b5552ae2d48fd4a8f707cc115545f8fb201aa234c469231d4e1e2f7915a95af300c08a8e0095432a8456b524d97e204445d9524782a200bc11e50118e161cf27b2d4b50e753d6e8ac85429eaf072c0e294389e930e34a2f927d296e40b2730c6f32a4e2a6a5c0c5211fbd2dfe2cf87b487770eec2d2844496fb0e448d44b6f871a0e825b5d193264e16aa146c37305192d8e1038274966b1aa421284431ec90c1638686768087255c512861929762e0434d80430db255da021c0430d361864375863b079a2dcc1e783c9078255d459a830516c61a645c14b6392ae289491793d716a62df492394aa808728944ab94bb17021a6c5b580430d162d8a021c69b00862d8e9678b828087010c5b78a2512ae52ec5c08b6b094e130434d8f5b0c3255d459a87870f2639842c6858f16a64e1c926870d16c651ec5bf82611ead39865b58957144a3dec917956b16e61dbc80883d1079652241868e608087010c512895729762e0434d87870f3e2e0c3458b6a9cc33f4c5a0404380862daa182c37706e62d041828b62850f086c37682a4808728944ab94bb17021a6c1688b6f0dae129c26095730faa398472f8043043a086c5a08b3506ee1f32021c2d10c3218f47a486ed166a0a1c778804304b955de59a957584361bb431e5573944a255ca5d8b6f1702129c36b869b0c321e1c39486f10cee1a645c1940f1fa62d04a24821d234e1efc1d683a104ba28d409281d72ae303940f7556f8b860f3428054bb8e0a1a5c37294bb0e7555b61c891cd26920e84a5ac4a1296955ae2b0833f09aa2dcaab4c7890be21f0aab3c4a10932460a9a8c68726a154d606b87272a69559685190a4a56316d42e08194878b1ecc150409b874e10b495883c48087010c04d556380a61402812c953099e4092a61c6ed29855586371826d06d60d9c3b58105160a1b2a7a0c6211e81557e3758642aabb17142834e15810e0b243d04b859c2a2e142a68e02aab70adc11650618c9e0adc830488d89162232aacc71b09421f0aaabc2c904f5555624883f2aaa71a949a05551a9661f0aaa7c0ed0c2555363b988e2871f07541c792a8aa9700f40365549840e09caaa3c499255555162c88194aa8720ec16a5541840e400a851d0a305a954fe3bd8d109dfb109477e541f891e507aa9ec1d1032507560ea8156aa770f2c01a51f383ea09fc8f955399d723acc4118eb6aa6f00cc0188315076154d615482dcaa6707cc11741cd81fe0732a98c497076a0fd2a92c64b256a208446a868ea57b193c95e83dcaa1346641ee9473801a004c48f43bd877a16c42d6863f276b0ebc9ac50598dca41629c3c2370d3651ca672c6df2a11317e30c952498b7123437f4c45a1da094a597c437232505562da85dd0b5903de07b81548bb7176c9c385aa935316dc999467d82420c9a311d3d918c219f49ec8c610c461a0c622868918b61b949f48619184e52aca548ce4934b1c1433b46238c461e446134623a7b231849da8c110d0626944d48c450d121a2c62d8c5f1852087c6138341046e2cbc311830d208954be23d84aea76b1a0ca978c61043a4ed4190552f8d0654bc62d868518be4a0610e86e5250154be10e8c290cfb317c3458c448c47188c1f4867c877b1da42d685b1077a4d62a96c499087954ae3b687670a7954a63b38320aa4f11243944761846e0cd232bc7610cad416617a9058aa4b1a6c31e552389c214faa90c36b038a1e82a8fc6990d4e259c9aecf8b04a91ac69ae86b0aa3b01546c0551b8bce5232a8cc7ab06ea47faa8bc1c50325433606d90cc8fd7015c3f555158cce3ee2a89c4492639544624492b6a19f03a402f81d7219d543e04382c5019d543624183a907b5082613b827304121b12883c1c1220d542e074860528a5542630d86c6aa0f1c0c39e54d7a0ae535ca81d2bf147953e625585fea9af540ca6b94f3023a53e451255058e061b1aa7cc77b00c6017c95f81df1416541480994f9146d541606180230b961734a138a1f03264ca62db9328aa074afc50d54d7a0ae53cc030805f0046005ca6b55018b023f12a7fc39f24c217eaa6bc58529ad53f644d8870a9e753cca7ad2bf139d53ce95f94fb20ae28f2a74c0d700dd23a636b88e8a3471d9c3b2818d23462aba7ffc48b03e63ffa96bc4230d891186360843e823b53a4512878925ae047423054ef82fa2fba230c7870f16118296bc78b144a154450d4461a9e6242c46285fa823b) (ReplayFast.packedGroup 6 0x188a18cc021063206cc72443198042042c01480190262498c31989eb24be26041bc8a8d061626e41a1808f034e20445118771010e479451487b08043131c010925f138a11cc92a831888e711cc1bc893c88e725ac1bd899486330c2c93184730632008492f89c5134a26f41a18771011202144b78efb13f21e9c49985cb0b661d944ee496fa4c625bc4f989e11266172c8e68a1893e71dc4043811513e62a248f08a1311424794514891292df278449985cb239a25ba4f9c089022a27cc8f084ed136a1d5c578896093e7228c450889b1022244c45f81a71c8211342ff49bd93de2ab45658a8f130626f4267811523b22582499c7710de90c6601085b51c910086239862306163bec18c89fd03d62a7458786d30f4e498c55c877115f215740108ad5099e077c4c583792729008654e8b0f0da61e9c0108089005a0064015808509ba4e6c2d9898b0b960de437a4319a4aa49cc2398a9706161a1477d92630ee2269449989f315622c0c5678af315261e9c26784a90bfe47fc18c88c092670c2c9319273134a11cc54b8efb0c461dc434186190f0e24cc5298ab5155a2a143d3946294a73bec3b889dd13de2bdc54787a72aea244c4de880f12c2077c4c149dd9df6562c4ee87c30b961bd43d587a714b527760418087073e0e4493d4933938a562c49949c5810602148fb49a5934a152c2ae8aca934b2a942a88aac926724cc1bc837b24ae2652499c96b06e225ca239c473010a02242dc85af01063e7c375930488e7021404485b90b5e172c8c984dd099a498c1858793010600b4341906f0dce4c147d7862d134a24cc3448a6708e629c24d2c7690eca2692499cab108e62bca263c62306161dc434189eb138a131c83786331552491477d8ae70f4e29b43448ae30c324fa4aba83c113720ddc36a9397022a24ca263c623098e24ce0ef8980898f271492f89eb06f22714185834313ba24cc26389e1ab1628a2263cadf0ee21bd42638a2293bb07ac31149c592ae0c2a4cfc4a90bfd25861bb808f022a069a4aec237290d256e2f991cc92af2ba43458a6c9283272452f8941153918ce375863292a3134408784ec928b40ec50449418112020c0438085011e3b7c76a842502fa296a10bd1c506f60dd410b899e927b0ddc4b249338f320c2a319c5c3079a52ba311c30b2b12258449689332b122584311892d0c660c2c341868b0d0a3bec4a08a7714f629b430c86d12afa55d41e083cd1346299c1bb856527ad24b6496830a8c472584ac4830b0c4624b64fe868b13b9188e31195890c660c2c04480290032021c04281e702523bec4ab8ed906824794496893d12a225144ad817d1df9255e4b0830b12ae1a2c4a0810d12ed255e4ae810d1315188e92b862292670d044ae4623861656240428623068618cc4b0830b2b120234499883f13c227141a0895693c31ea43d58a52938b1dc41a0895d128a12a4263903492671dc44f7893313fa27ac4f0899513ae15ac3d484a906e647fa4b0d58b24be4f64046483f86e20ddc4cf4623870e3b621a1c343138a188a39bcaf1208118ce0598633017a49cc0f74633810a02242dd85b10eda1d9405e80292492054c931863328dd0c2e05e80b3011200a40428f3120561cdc1858aef24c607bc2dd92490b6251bc0a987650eda18ce8e28217011a0e4419c44c78b964732185d02b0616131c10b94d90119131e8158f310e6e2a0c1858a6314060dc43ba899115fe1ea44b080c1016602240438b13107e0ba44e686d504c2244c4508daf157e171417a8633162e2a7c263842509523d4a41fcb130d5240ac54189910616298c501837105fa1dd43d48083010e39e4768925f078a0a746f6942d041a042c41f4e79a0560c2cac7808c966b47340464b13a0565642585c083010e43c2185c30b147d2a0e39b8f31017a02cc0ce81ee8e6f40ac39b8ea70b8a26443d98b0b153e498c5778f3115fe4e7c06080b30112020c016808515060fbc1f684c3094a39e42ba8b13084a3ce47bb8eeb0822067c59a84ff1e293a9e8158b0b153e1cdc9318aef1e622bfc9cf80c1011200b479d8a8307da12942ba91951df62c4c2128f77083a05cc7534f3b8166444a585c7371616170c79880c1016644ac2644b0b8112405a39bd02b1e624e7c0448085157e3bec39b8b0b1e762bbc2dc85ae9e7740ac77d8b130f4e3cc457f8abf0ee64e7c0608089010600b434184d11e7611bc1e08a8307de156c94586eb0c664b942758b170b8e2284ac9899112260de410e8a029e773cc49cf80c1016600b41f7928b09912c2e5898a9f15fe03040168b0b15de49541f64b0b9bc62a0a39bcb0b20563bec5898abf1e622bfc9cf80c1016600b404380850d061cdc33987050f7a2c5c54183ed0992156c25585211eaa3cec7ae881b1e951cde2328b1715fe03040598089005a021c54183ed0992156c25585211eaa3df43568f7688cb02cc9f486e50e761cf488984650e6d40de060802d07d911ce044808308e652bc25183c1206d40ae9cf802d00520064015902b255d3cc69cf80c1005a1a0c798947907d9565e08a8ec0a81b03040168705216a0fb2798cf3124ae2732798d39f1e620df4acb4f3183ce2644043940d23ca298c5858085269249cc1c8870d15de2c4c0be8f30ab2f0304016914d07d950369cf802d00520064341940d2aea5634ac252ad8112))))) (q (q (q (ReplayFast.packedGroup 6 0x8bc1b282c704fa208413b885d0d521be244ac2ab00b6247c3f782db03e207dc45c827d1d6e1be48f490030d520d849f94541836e02b42a084a3240e0cae1da849700ca1c8432586f100420aac8fd8eb703ee42347fe881d104241cc13f8fe910ba1f6475986f90d524e4422d8ebd230a39a47d7833d06563fbc28584dd02b63abca6280f102791506390864b015a06dc1558ec3132a3afc0328497076a150444a8ebb138a47ec75b908d1042225c42e90cd0df2111c354843e912b070c0dd8ec70b523ac22a0c3b5092e1c842a08445088e1aa4257911d117222524e2c2d1044a0394341825a937b00040058a2e92ef19140e5849d00ca19cc32f8eb51d920aac01089772312033c76180e51cd2106c4e089bd1d812706040847b0fcd26f624e81cb00ca197c764802112ee033c0728e690ce63ad47ef8533103f207c75749778cbe3b243398eb50c8a0b3c16487071d763adc8469093106e3e7c76187271229239606d8f9f1d85223e757920d20d5220e23e897711ca21dc845888f07ba43341d18013074a111c4418ebc92ef0abc391847d0df9220e24c8089055e1c8c23e954726b216a43548eb1037606e475d8eaf11063ad432986f9225208ba441c061036e265476482cb019e03941d5c9771cd10a0600682af0e46036c23e805d0fe242c442e86fb07520e941d5800d01b611f402e8e331c6a1b4c22b88831112235c3e686b705020b6a4dcc3dd135f260443649a591721bf24cac723055e192423e89951347239437e49958e46192420088d10d1d260e75c872301b6100c4bb8ec91306262e43687e123e2001c03749838c922606469868e92ef0abc06d8403111a3ad4391847d04863acc01e806f0fb21f8443b883b05b209f413f8eb720321aa437d4945855e1c8c06d8249049e3ad47598653256a424c41b82dc83a7074c4a2815702a2148c00d8ec507fe101c7618fb31cd125164a2816d1cd12516203869d82de3b122eac2bb09020fb41f7850b0a66149c3228ec71d8a070c37e9187116e239a195cecb01d23ebc2488fb50a1614cc29386451d8e3b14246832b1d760aec0e186fd11ce22dc2ea85f50992130c34e92df02da2512195cfaf0a5e12444bb86630656040441a49779d96074c074849100c247ec75b82b51f5e14cc763848d0a4e3b147da86450a5e3fbc7648021019e0b2c75a894b03ee1884117882110ba1be43568ec124564e4407f845b298a3af475984112a4925ce32983a509160f8a4b7c50b0a66271c76384c9091a070c85b496b89020364391914900e52596865854292af255c74e84031ecd255e1fb83fd1d51188e3d38622928b32d44a0cda7245e15b42b38b72927b13547ad49338a4a14743b745318a5614c4825492da632097241fc5370edd053e0a787910a7920b6416883f172604445c4483f821a043c609482d96622c6408a8b28830f16ec0c346238f521eac6c645b3a4223c2a2cac5951e2a113c761459588a21124760457f855a1faa277c0d9220611ca263c053026111ce224952e88cb0ad48fe436d86da073c1b3445383a216840cb4387820a064a1a1c40307ee3a7a18cc40d1edd0a3622f859f2a8d095e146825686171b4ca12428d8c321c143c3940d0ced095e30c87050f0e119433b421789aa4f9a041cc29047a095a010c08324be085c146868301060bd48e884a30c46416492f86e51df600843d4859106161dc4060808729b2479427791cd07221c142e581eb1fae052c584876d0ed618ec7dd8fe5063240d492986d50d1229ea18cc08723ca1bc48e687050c0a077c4f78a5515e62bdc4c182fd0c2e05f48dc428d81064164041925f06161c144e086891345085eac69586810700843118efb068624f41c38447042e2c3c21280831282255a041c9c91572022404180290032471426389fd0262262c0479596842f3bec49e8217010a4e0a10bc0210f520c2c77d893d1dfe0e1c3b882170f9a2224416891111ae1e7418c842506861a0c2bf859505a211cc130828d1f3a467c106871f0c2a114c31f447388e626ba2cac30b0d16165413089a28b2b00842128089010e3e743908f4c8aff3bec77f87a90ee224443ce8a4d08e713442ca85cb1669085e49e8efb0c4611cc27781df042d13be41f89d706e62652239d1c508e6131e0f0818486330c6418543879df60c2c2d984c7127a0e1c0468623061600b43418a7f0d122c1c11b86190f1e501c1c89486870f02141c344c79df624f477f834300421ea4311830b0ee21a0c345868509de24cc2bf8a45238a24b40ef8377122622842638a768aff1a0c185868b0d0a15fc10680210f52188c3b8837304c224443e6884911ae20b414687210d661d741ae817d03be25da499c30b0d1629922bfc6eb25ca29da277c30b0d16268a263c61912ee55f453383c109a204542774343927a24cc2638623128a077c77d8a7b004218cc532842513460c2c1a187a90ee211cc3e6888912ee188c18580890106023ca018a710f3215fc776494594fe24ce3198efb0042188c185868b126625144abc1df131525160428941070f0e1c51d493d86161a0c4998a7f0d0a530c53b493386161a0c344868b29862c1a263c4c70c4516ce58783198d160c62263c12112890086ac4802086333bec53d4217a38a085c4b9837312c90086010830b0052006418c84c70262498c4ab44c783be) (ReplayFast.packedGroup 6 0xfdc23e83a500ba017c7e6833d0032006c759909f00823abc76483ab04a209247658eb91fba218406d8a651d760cd41ed8a0d037e1f42547d50b22623f02546d1ed0a421a642c64a898e462a0a542c32f1d692a0e3de8eca94ff1ef475d4a65855622422bfc1f30556126c2bf8ec082e305c4762457f88fa220c2bf886d20c6089a2bfc3a914ca0f743278ec88503220c75c80db007a01bc3ec907305023ad415593348503220c75c80db007a01bc3f188970fb2219423c82810c8a260c76584a109363b1c76080812a1a142c28b850d1d5e3b140b79247039a0cbc7588ebb037615fa140c47901b642cc760849b1d961c8c14084b294f703949038e69110600f452f4a77807a46324e2c1591d5d26e624489c51d8d25164a28eb502c629ec53b82a7014602ac05782a9055a0abc09f8eb71d763b2c7f482010fbe429473489b91d860ffca8683e11d821914360823d072e4a9a53dc06310d621bc7f487e3254204f409f8eb1000602840df81c1010a01ac75d8ec71cd20b2c0728249219e3f74764856f1d8529de4a28eb502c629dc73480d7080e42943ec87f3027a04fc00880ad07b529de53b824907b23b2253bc1631d8626e4056848b091204fc7658ec70ff60b344e2885b14db0e0c75d49b98a8a4adc75e804904923b24202950d07b63b041d19308928b058c1558a6d03e64cd4765932f103a20848398fe910de1f64950813d027e3ac40088003014206fc0e0808507b601ac75d8ec7110639a416790cf1d850eae378894513723abc1288eb90756056c4488a6d855e122c329822d103a20847f4886f25e204f21d5ca6d1f660eac7614a6d81ca2aac75e8945008e3acc536889094e31aa41328eb694db25cc329886d20c64ad24dccecb128a03940b68aab1d7a093c759825104923ae475a8f0112e6422499a49458a1625145368eae928b145c4dc8ec704a2124c75c89451d8529b60e3816d02a6006c7d98ec30756299e1288eb894cb0ea4241950d07ba218476586531123092475a48618a1621844dc8eaf038e22424dcc50b01ca144428b8ec51d8e05dc877860721be3f542c385c523812246072816d02a60734948801b1d620b0c16782c9059a3ecc75c8ebb1d6e3ad476180db03ee45b2430c50b01961284763850d0a2e3b14757817702a6006c7e64041874a220c23e80210ade294c75c80db0e4e26e43278eb5059a01041ed85d109363b0423988912a251746072805f21b2033c75781cb2799010602083a510ce2184a89931d1d82111c43787e310da234c4418a5f1cd215bc529849b1d721c9c2e8868e94bf036403745d18c923b2c3278eb5059a018c43787e32116008423e805d01b646142e88e6901ca033c0db81c910d2296e1568eba94a70f6476290ef1d7a0e94441847d04963acc95e88a9848a3ad22b7c3d91d8a43bc75e83a50add0f661ec8ebd074a296a2b7cecb0e3e26ba1ecc02101ca220c02f847d00ba296c006801307523b045328a530936299c32783d91d6a0b3486c80cf1d5e06dc0e581c91d8e3aec2fb8fbf1d72297c3fe879902c622a42b74a6781ca220c02f847d07c2142c288850d1d5e3b1c0e3816d039a4a44a5a8fdd1d620b3475c8ebb03763ad406d92ba94cb296c1d48ec10a8a1a0c441847d07aa3b2c4ca86491d721e6453283e10a1614442868eaf1d8e071c0b681d502a60a343c282450206140c33d8b8494cb1c7c324886d11a645ca52dc88314b63b2c32491f10e3e21b4469917094b70394441847d14a60f741ed864f0a1614442868eb51d5e3b1c16681c702da12849484a5380420394441805f08fa21ac436908b1fd2418c4498a5b14be3ae45298a5494bf039402f82c3296a033c86c8ec7038a3abc8fa910694b7422c449886d20c621ac45b888308fa1284763850d0bee295475c824b1d66091475a864f03e608bc055918694ab036c39384b294a717dc76381cb019e0a9c16482cd1d6e3ad40fb864f045d25164ca83ab1d91220e20183ff07ee27f473443ab928a0eaa220c2c909361b048c5843f088200cc2d192ef04e91746322807d1d620204760807f1d6e26543278ecb1d6a126c360918b088240642d192ee85b309fc16c42818806122c47b90b307c20a0476085d111063b1a526c491091e125475f8ec11d96091475c8a4d04923b22526c3a90e4243bc4d7c6491d7a0fec4d791f0947719241d486ad06a242fc43d85170a1a422c7578ec523e20fec2048ebd1cd205c486b4a2f9fbe3afa514c07f25e92866116891d20e60004a2f49a3849e3b244d183fb080a27f675e90ef1d89268e1278ec90e420ae424586531346194c245908b21260f744f9c013256527be4ca8ec913c227ae1278e6893c3036c15c89dd880622324ebc45b283d23b613f88ec938b120c23e8ec11d86022486748e588b63af213bc6f10d060b4424e89c504ee036c761860911ca4254373873c938b12740eb87210c960aac4e28eb103723abc299816d224927164e28eb7211a208442e86f90d521ab476089c98b5240022a0c0a10c964234410885d0dee1aa43568ec10a8240024e3c7210c960aac0f8800b002600140fb8eb7058e09d413d827d06ca0b64758883721161f748f8806f1d7e39a44e28ec7091a06f444a49c580ca12740eb80e523f51bde390864b05561bda13bc7210c960aac44a807f00fa002c75b8eb11ffa)) (q (ReplayFast.packedGroup 6 0xd1675d813502c606fc19a8345027e143c7c186091d8d0d2612483491d690a761d58ecb008e3ad412782511d663ae414e84950afe3b0a023c04705960724072805f048209141248eb31d723b240108695019e3afc2b784951d86010602083d913f915be010805f1d9615bc32487211d8646247e5848f1d8e3b147608799080a1434a8693c90d25011e16581c900be006402380491d663af412282491d723b2434a8ebf074a010476188d18f423b2c39089ae8d2b017c07281c900420b2c06784911d86127c765871f092e3b0424e8ec708f21a0c1228eb90e82036c34a8ec521de3af42379211081a367a34ac799082e17dc259889311a21a52215c42b0539039e16081c901ce017c12582511d663b240f98021160e08ac71b88fd1042127c76188d51d961c7c8b949b5a1de092c1288c6890c747547604857882a20561f783ad1d791f960df82ad102a39a406b815f226e1f9240ac1bf01ca05dc877833d00ee3af4759801f102a215c4304815a0fa424c43188152656142c75a8fdf1f5e09247608ec31d920e9ca89481580ca06fc02c92a1027e4a4c758815b02be0024001800f1cd20714072833d1d6626d442b885b102a424c9958eb5048a3ae4156820f04fe3adca87847909221fbc06d8ec2936b057c73481bf10c23ae41228eb5056e0e0a430c2ad070517462888163027d173e24f80e500be021c84282c91d76033c86c82b7036e072c0e28eaf1d8e3ac48fa84b1226e1fea258d2a11ea2142c7628fcd003e50121a4c24f1d664cac8498837103a3fa440c908f04a23ae415b81f307563b2c1a48eb7010e0b2425880cb038a071c2e88ab51d6112c6164808701ca017c70a8ec30afe033a1a4c3ab049e3acc3418e331c6a09fc1328b7505ae0b541a486d101b6444214ec0e5049e3acc0f9805f0392421475b82b104a23ae414e827f044e206440e908f1fd22dd41a384b11d7e0eac76582cf1372033c4308085003202344da8eb100ee052c55a44b180be03948428eb7049e3acc1288eb9056207cc0e482271032423c1328b091d961ab4760869b23a910ae44884970922127423c805f01ca07245848ecb14ce0ae41278eb303e6016c76080811d8e3b0c06d872315563af49088227103220848498879112e21a421585cf09612aae75981f301ca2aac0b68eaf044e418c94f4b09859e4c8424f802d019d2c1e010864f0c963afc87b8eca906b3abc41a816d22452696051822c8bab3b2c391848101b6191415380cd0a1617547578059037e2a5c75a82c51d6e26949194a97837e016458188692122424c54b4b038012002c96549c98e46036c15382cb058e3ad475b89ef1d6642347fd82d88bab0fa42ea48ed80fe07dc95d4711854e0afc75a81f70bb308bc3fc92a08a7f1c8c9aa42779d96033405c8481091612342438ec31d7e3b1c76083e904ee18847a0920b0bb2132213bc5e720010586322850b1d6a07dc7628eaf02c23aec167878d03823b1c06287690a561a02062ceaf03823b1c0dc8eb1015a191428581f71d8a058475d82c11d720b3c765878d019a031405f853f07d21c444e48ec10d5a23b475981ff006a04143318ec904ee150420e8e6882c30a9c05c81bf045e20747f4813f02c2056c03b8e688e23097c3888ce495ff191476282a7009201547348eb3241a036420c954b0fb241cc57f8eb7058a54cc75a4aff9d66191457482351d692be67578af7865e3aea3edc7db01ca39a23edc1f50ce63afc3308ec901a200f4204806f0fb603ac4098eb904fe083a579c51715e31ef47634aef865e0564080949095d307d494b4ae7a0ce01ba571c2a904fe55924e2c50b0a2e271256fc1c1037a3abc758917f15ab0a047344acb90ca1fcc565832f1d5e2b3e0af813e95973e4c7c58ebf0c8a19841f08ab988123b2255ad2a11d5d2ac62998ec6955b429c75a4aa98d5209ea552cec301b6299a09dc2b904590046008801302761fe41174a9d90d621b47f4906302762a5e007822e9527017c07380ce951f100c2038ec30c0a3b12546c403240d28be20483dd218e01ca11dc07f056621a20a3c14700c2056c23c816d1cd22a347628a9704763afc241848b15263b047658eb501120b34067423b829611e41f98061029605b45468a9d1d863b1473480a5028e056c5478ecb090e12347608ec7011228bc8c4823b1d692a3e3228e150ce6197c75b8eb51d92423420e8a8e953b0294056847d08f611fc2408ebf1d823b1c76580892a6252d44bb8eb8951b05b473480a5015e11e40a5815b151a3b0c23e847b09023afc7608ecb223e54c475e86450ce6532475a87d920e608b2546c16d1cd2029405784790296051c030815b154a3afc54e84890906122c7638ec11d96181454680890be63ad43c585a5065a0b343b780cf128e1af433584bd2ab12a9688f955507da3af4322878f22ca00fc196933f1d6928be0a58aa51d8e28bc546c4a30286051c0ad8061151a481c5498ec4954b12245174a9d8912122c5418ec6952f052c05280ad240e03ac23e847b08fe120475c8ebf1d823b1c76589772a612a4e05280af08f2101c241848b1d823b2c04480cf05923adc0fb8227151f419c0394a8d82de427a1d8c063214a01ac759803703f200fc01a83b11d7929960ad8169213e3b12454c3dd0c9e22a23e8d0ef1d7a05dc3038a8d1d7e039486f8a8f1d86) (q (ReplayFast.packedGroup 6 0x3bc85c88fd092a123c75f8ecb1d8219241228e69047e29dc75941cd865e3abc0af8a2e82ef08fc759416d81d643620b0c03d0836297c3f088d302c23b2c38f86490d1d0586065847d007a106c52f87e3112e1f643ff886501b20afc24d84a11d823b1c859950d0a1a145c28986450c9a191c2858ec51d5e05b4257844b02c105b632280cb007a106c52f87d90ffe0afc392816182de38cc71a8153248e0734078832f1d62406c1a58eba81b70b342518249048e090c3308e691d723acc01e80db1d7e100c23e8a5f0fb21f8484b8ff510ca1fcc42f883b0276032c140413b9cd23b9475c82cd0e361aa41328eb71f16462c76083a92a1a10c42c8813b1d5e0cbc75d82ad07020b541a3827d13d904ee2858eb91cd2057c0bb8517209a3b147638eb103a2181c2f940db807a1984251849f1f72036c75e86a9081e297c3ec909710be099475b918b1d82165423d83a70859039e1238eb881b70b3424f871a808f09141248eb9132a3b22020c0e5053a3b2406d80e71d7e090475980411d8605b40238ec5149a1844aaf84c2808f036c1208eb302da3af40738ebf02c20a7476480411d86011c75d802101ca017c09d883482db036c1228eb904823acc0738ebf21de10ac762816d1d5e05de288894482c3039c75f829d1d92036c1208eb300823b0c023802100be08cc8c48ec702c243bc2158ec50f0a46d420287990a1a36ca0b0c0db0466039c75f829d1d92090475980411d86091475c802100be3af41d281611d5e071c468416181b609047598ebd01ce3afc1d2829d1d920fec02f80411d86008411991891d8e12240238ebb0386091475c82ad0a2e0f6c4358859070504ee0df85110ba225143fe8eb910de0afca8891891d8d039e06d80e7048a3ae2073c0e5053a3b2401080db01ce04ec765816d0856011c75d872102c23b247658721055a0b4475e8479093a124424b8ec71d861d04760846f0b2a070c2068081153214fa0b0c0db04823acc0238ebb055a071c14e8ec90042039402f80cf2a1e08cc75b917f04fe07d475882d7104a098a09dc2cd2ad5039e14e8ec91d5e039c76387d1093a3b1409d80db00be03940e5829d1d92008406782a7008e3aec4218ff5037e0e0a073c0db008e3aec75781bf01ce3b2c15d816110aa210a073c0e70ff6211c0b0c0db008e3aec14e8ec9048a3ae43f28ec50277058c7f840e781b60a74764802101ca017c166849f019e071475891f50961036e0728eb50276039c762817701b63afc2e78fcd067a3adc00f80371d6607dc8ac8645211a2064409820f04fe26d475c40db81ce3b143e88ec721de3af409d8eb5053a3b2401080e500be193c1fd83a509120f74436908b20c6224c8468eb70592058475781c721b21e8424d8ec31d82294c75c80db0e4e11ca0b0ceb5053a3b2432780e71d8a43bc75e83fb074a1f44763848907ba21b4831886b1fd208ac007910681cf04ec75a829d1d920084072805f01ce3af420883491d8612540b08ebf074a0d1475b908505923aec8c48ec7091241821a2ceb5053a3b240b08ebf0c9e04ec1a48ec301ce3af4208802100be0f6416782c31d763ae41a2850f211a3abc410886f2672142c0e683aa8a1f41d4410886f0a224ce21ecceb50a1e1e821a4c13b1d6a0a74764802101ca017c1ec8ebf093e173c75b8349019e143e0e481c51d760eae40d8eb0869304ec75a829d1d920b3c1618ebb1d72036c39389151ff641d20b0c13b093e0a74764802101ca0584757816d21b20cf4161825482c304ec14e80e701ca058419e8077003e31a48ac41619d6a04ec2e78eb7093e0a74764802102b60d1475c90f305863ac40e28a9281cf151409d8eb5053a3b24215879902c23b0c1ec84171d7e173c1d68eb722b250141a286a11d723474073948682c30a74764842b0f323ad40b68eaf0a8a1e940b08ebf0c9e10142888dc71a3a36cc773904482c304ec215816d1d5e056c02485451d6a0a7476480210b9e3eec9918eb70c8a142c1a2908d265a3ae40db816111f904ee75a829d1d92008402f8ecb0c960d2487780491d8a10ac0ad816d1d5e0eac09d8417080a20747618ebf1fd23eec9918491075a1e344a5850b0ed21dac09e80f126490eae14e8ec9069243bc76287991d6a3b2c32583ab1d664ad441088d50d2110ae02487ec87570d248778ec5053a3b2475a8ecb0c960ae41258eb90e42143a1a4c29d1d923ad4765864b05723af41d5842b1d8a10441a4824b1d72143e3cc8693119e41cc43b955b045e269475d89c70d521bda215cecb07563af414e8ec91d6a192c072817708563acc1a492b507f610344108ebf1d86235424886110d1a130c3c992fe885705dc86943ab9d7a0a747648eb50c961c7438f87211d863ae41258eb3256a208443788d507563b143e886111d8e3edc2468ebf07f60e9445443ab88221e643484349aa4a3aca1a2c1f705560a74764815b044e20744228ff0853b0d1475f829d06923aea1a2c89101ca093c759822508563aec15b82511d724cac40e90931fd2211441b83ab1d96173c9908eb7003e09fc03b8fcd05aa05b47628aa5068a3aba1d5c24f1d6610ac75d932b212620dc40e88451fd2094475c822521fa3b0c1d58eaf0fca0d1476243ab81ca093c759842b1d764cac849883704a23ae487e8ec30922207445b81c702da449403b801f12dd) (ReplayFast.packedGroup 6 0xd1c55440a7815201047348ecb09160174322807d014e092215dc83b053907d60818101005e08f40548ecb004600a407a80cf03ea39a402380e91d8507d6014802301ea033c0688103020200bc11e80a91d96122c02e864501fe3ac403e8015014e07d4124c7cf20b6102401e8784840b090c75941f58052008c07a80cf037a3b1c903921d1305029e0548ecb0916191403e80f502b6055c3c6876f0cba3b2420487cf037a3b1c2918204802b0a9c05382bb1d9600bc00a81f50e1a08f20fac30f05763b2c1758ebf014e005405580a301e207d475c82a9055a3adc75d86bf065e0cc43b78eaf020e3ac41cb8e69049209049a0439782be04e48628fe9007a1f7c17bceb300e6090c55c41f581ea08fc12282471d6639a4764872503ea3b0a15dc2eb1d7e005405780a3054e00bc37882bb055e3aec75c82f71d820ea4182832f1d5e09141238e691d92057c3248a2e860b3afc11e823f0c8a19341238eb31cd229dc76442f7855e3ae417580a7002a0a9c01782f7047a091c18242f7814e0ad475b86c3055e3ae415d8ebb002a028c187832f06621dbc75781071d6208fc1228eb31cd200f40af90c485d7029c00a82eb1d820bdc1cb8eca85ef00c40178a790ce61af418782f6872f00a4153802301ea0bac7608497019e0abc1b7c2f31d710bde47f820e85d70054211803105d63b2c339915885d7029c14ac6f114b1029e00a82a701e2008c01480f5014e3b2c15d82b5055e3aec75b8eb9254e40641b28347052a3ac4759824705d6091476480cf1cd207d401e8ec30836058452f8ebf0fb2127424b87ff1d8e406c76042b385ee0502053c0f1014e125424f84a109363b0c75f8ec71d82220c1598eaf0a2e441c17bcfeb2a190ace0178015054e0bdc11e80ff02060ccc1978ebb297e0aca17bc717014f00541538023005200bc07a80cf014e09ec75b82a91d720bdc3ed817685ef0bdc38d40a780520a9c01180f5019e0054018801b005e50bc05380a9047a1c6c17b839714b63ae2054c66b0ce1029e01880290046006ca178347002a0a9c078802f020613940838eaf088a3ac476080a70c8a19cc75f836921862bc2053c23d072e4ae41b74015804600a475a82b705563aec75c8e371d6a0ae4765849b1d82127c75f83a909423b1c1588eb705563ae415b8ebb0152029c15380f1005e1c4c13a827b052a0d1c1b28eb31d6207cc80d8803002a00f420247e58f721afc3b746258f7e1d8c362453189361af4915420582d23b12101c6250a623b1c101820512663b14100803307de3b2c75b84971d821b3435687e5049239a23f2c5f7083242d46df462580660fc2115c64b057208bc410885d045508a631286450de200cc01780f501b208a4757815902a24a541f5878d02b6081c0ff904b12963adc7598eb504a239a43f68ae88453191411482311d6908a63f2802b004a03d4114807f01023adc76082bd092e204e07580ce8fdb41cc3ec90a484530ae402c848101b207c411447e5805600940e081bf1d8e3aec24e8e368bb30ae428b86530bb11f4602c805b150a3aba3c2ceb304863b22392c0f5048e3b2401087250e5f0bcc85c42b385663ada392c49f02c23afa37bc481057621a2350d14f1d6d1a560108ec88d270b0c84d468d904241cc43787d907ba001c038464d84a2091433d46479d9205847594609848e3ad22e8c2b700c23abc0df90a6877702e424c872f0d820eec3db8207054a09d22e7c07f04fe0b6a2a0d32d2ab511ce831908c81b30364202444b803e01da07ac40501ea11ca0dbcecb036e3b021a4c24d1d6503d607a81c71d5d06de1da932081eb0d2422587fb20c603d475a85411d9206dc33f932b01ae3acc1268eb88a8303d475a81c7038a07247578eb11d760d24225909d0ff63fa400290630fbe1504322955a88e7072475d40f581ea01040e383451cd103d623980f48adf032c05b84c88963035c20240f58fb203d4202c0411cd10a76157829c81eb03d4764824704863ae475980d7214903d62028eb9047e3acc01e854100e210240e38ebf1d5e19cc07a8eca880b101406580c901ae461403990a51d7a10742048eb31d8a3afc98c8673223e3b2c29380f51d5d101611b80411cd2101411f82431d723b2406b856f0fb246140398ebd083610242588ec28adf101411f8eb9036e3fd40e488611d7510160208e69046e3acc01e84051d72091c764854108e61f622a0c06b00e2036420a84091d86143e75e84b19f763afa239c7f30897071c0e28eaf209a3ac2202c0411cd200f40db80d700d61f647fa81c91d76035c156956506fe09f413f8eb7068e27b21ecc3f31d7d0eae0af8e68870300f4759434b916e21aa1a4c1c7068b057c757432b891612342438ebf1d8e2e0476042d78a2e0f8207ac1c9008203d403e81c51d6103d6734815f1cd23aec15d81c503963ac4763848d05ae00f4759823f01ea035c75c42d783963b1c24681c523ea3ac415d8059036e032c05b905b01ae036475c8ec3048e3b2458887fb1fd2216c3ef90c1254601c475b8347083a0804a508ec505da438214ec72105b903d607a807d036e11c2131d11f1d7908ce0328021019e47ec15382cb05823adc75a8eb900fe07dc583822f01ae4aec410854110ba105420d911d1d7a3b0c3568ec106563ec2115c2b908f21bf2107c49f07e907d601080a3054e)))) (q (q (ReplayFast.packedGroup 6 0x12c406a80a701fe3ac403e80150fde418c0a68ebb01aa03fc758807d014e033401891150c9905361638143a0ea3ada06ac0a7019a02e407f8eb10206040400a8031004600a405080ad037a06ec7638ebb1fba01041658ecb1cd23ad406a8ebf111a101c762852302de0e3a06ac0f5046614cc764865b07e9029e07f8eb10062050c0e98ebf014e06f488a8ec6814f00a401180f50286033c903814d1d9605b475c87230902034406a8ebb014e3ad407f8eb100fa092444a43338a663eba124c1d31d7e050c018912683a705347658029004603d40a180cf014e3ad400a81d2841f1aa437f41d381a20104903817191062234734414d8052008c07a8143019e034406a8ebb014e3ad402d80ff1d6201f40818101002a03c4018802f0f721ef43b78ec7037a053476084852452164c05887f11066201445b88812036175c1a3850b02e209ec75b8a290c8a1c6c38e901f05ba3ae20b8c6a90c4210c410783a91d7d053635e86748287029c75a814d02863adc23c805b01fe3ac403e801502e23afc24e8ec7037a1fbc831907482e3074c76180a71d6a05340a18eb703ee11e402d80ff1d6201f400a80f11c6638d40b88ecb0942126c7638ec1037a164c44183a9016221a43f8891f100a422c44086510caa406ca868431069a0d5428986ab11f505c60fb847901fe3ac400a801b2566194c4108a2910de06f40b88ec70752126476041d3829a050c75b84790176035475d80a71d6a03fc75880150052124487584931d7e3b2c7638653037a28a20a6c0d51d76010473480d7073e3ae20a1c479014e3ad407f8eb1002a050c0de8ec70942127424980411d963afc7618e690ca6220c3e4414388f2029c75a805b01fe3ac403e8015003602c43f788690fe22014831908b110205347658143092e123c75f8ec30ca627cc0b8c47901760f7447b83ff1cd205c403b414381fe3ac403e801508f2029c75a805b016220143f88881029a3b2c434908b0176035475d80f1003600bc7608a5904f60d1c80d8ec7093a124c75f8ec30ca60ea485983dd1cd2074c0a18076829b11e4078802f093e128424d8ebf1d8e3b042c9901b0752092206ac0a71d6a016c07f8eb100fa040400a80f1005e0df40dd814d03020d2c40280d508f2127c250849b0fe23afc7638ec11102164c80d83a906a60dfc21840d5869620140a6818101fe3ac41be80a71d6a040c080802f01aa19143378ebf0cda0ccc75b466d83760054078803103ee0d4c514908d0306120c40c85911d82423c22286a904cd0cce386833281ab00c40a68671030203fc75880a71d6a04040818029004603d4067866d069621641be802f01aa0ccc8608eb681ab016c35487b70ede1afc06a4671829a060407f8eb100fa00540dd80a71d6a016c0188101020600a401180f5019e19b43f88881069620141be80f1005e3b1c3388ec10b26406c1a98eb706661afc354876f08620ea475f8537041d19c675886710ceb111421f85b90b5919c602d86a90d82035606a8eb68cdb19b47638489090a3afc7608531841e14c441f466d872e3afc23e8ec30cda120c760466d8cda12f43819358872f14cc107434b829a060407f8eb10376029c75a805b00fa040c0808015006202c41cb8ec7069611f423d8ebf1d8214cc3379530869700c40808103029a03fc75881bb00fa00540538eb500b606040588029004603d423c83971d8e20e440e837d005e3b0c8688eb905ba1c741a58ebf09063b043368645211a3adc36083328cdb1c6c335c6bd0ba71edc3b7439789123afc1a5c66f22b10606011802901ea034406c80cf092a3b0a0a6c0ff1d6206ec1be80a71d6a040400a80f1004600a401780f51d96053406880d9019e3b0c2488493091e3afc7638ec10ca6164c1a5850d1d8a0604473887d18b60d441bfc6a906663ada0c0c0d91d86124c763848f1d82164c0528805116e06042e9819d0bea25621a5d2310696243a0a6cecb01fe3ac40dd80a71d6a016c03e801506fe0e5c3f780b110d2418c45b908b029a142c3358ebf0ca60f8c009822e8cd7142c07f8eb1037600c429985271d8e3b148c3915f1d85053607f8eb100fa00540dd80a71d6a016c1cb87ef117200c43358ec7029a194c1f88ebe829b005462d86a9029919ae0538eb501fe3ac403e81bb072e00c48a9864d9d7e194c98f4397820203fc246848b090e3b1c75f8ec1200a54c21bfc78706fd053607f8eb106fa029c75a8101005e0ccc0a68eb686ff040c080925a86670da413d414da11a3e1c40e40a7814e0cbc1998023005203d40a680d101b2033c761849509261f1a0a6c14d1d7e017407f8eb1014e0cbc75d81bb0202040c199876f00fa00541cb8ecb0c9a3b0c23e87ef10b606ec00a802f21820dfc75b83470d7e555a326c0ff1d62029c1978ebb029a3afc1cb8ecb004600a407a87a0872f01740dd807d002a122c3f7885b037600541c142eb8916011c73489830806091c3e786491d910536053832f0202040c199876f029a00c4336820f07ea12743e340a782060404017823d014e3afc0fac66d0cea1dba053c103020200bc11e80a91d96191407f8eb1002a0f540fa80411cd20bac05381bd1d8e12642498ec11d860c144c142eb891603c401780d901ae3b0c75c848f0926091c7608ec71d920ea42c9840907ba28ec4338eb7100221e480d82498862) (ReplayFast.packedGroup 6 0x3afc078805b1d5e441c3fe886f20fa05b475a81c10a2e029c758810500b2005401790910476003475b83e3058a191411e81838f160ce20b6c1831d7204f475f83851d96194c0b6805b1d5e070428b801501e2083c581909082db04f475f805b1d5e03c415e8eb702da441a1c2c1831d72016c75781c1027a3afc28b801501e20b0c0c0824921210d4e1cf8eba8493029c7588031005e01fc0408eb704923b020c1c18308090c3e32980b0830712c40c1424989361b0413d81910889060e02d8eaf002a070485340b1a33251cc1f140a7814e092476580b11d6a016c75781b9002a00a407a82c30302060c54990a71cd1060e1248ecb00b63abc0dc807d027a3afc02c801508f2126c25084950fe23b047638ec310de0ea428b888307b5029e75c80a7027a3afc011802901ea14c475c81831d7612c41248ecb00b63abc0dc807d027a3afc00a80f115e642420c1c0a70962016c75781b900fa016400a8183226e1fba0c1c13d1d7e008c01480f50a61029e25882491d9602c475a805b1d5e06e409e8ebf002a03c401880cd059e0b2475d8eb706a6029c2c98183090616447608715088909261878eb909620922187c30f019a04f475f80b11d6a194c02d8eaf037203c407a82bd05823adc75d81f70e220d4c2ec850b0a2224341248ec71d8a206406c88011d864c4c0c1430f827a3afc0588eb50ca6083c124c13d1d7e122c02d8eaf0372005403e80b104923ad2107c13d1d7e016c75780f1004600a407a80d101b2033c7618493091e3b1c8b58ec0816304f475f805b1d5e03c4011802901ea02c406880d909623b0c75c82bf21721a4c868848f1d963b1c1238ec11d9219248b540b1870a02c416282cb1d6e164c75d40b187563b2c03e805b1d5e06e400a805902f6083c1c280b11fd204f475f80f1005e03d411e830f05d6424488381091d86142c2888ec709ca3b1424986050be50eae03e805b1d5e06e400a805902f6083c1c280b11fd252b409e8ebf01e200bc166823d061e441c76387bd06710e1609e8ebf004600a407a848b08fa3b2c76182cd0f41083e0bd820f05960e1402d8eaf037201f409e8ebf00b200542188ecb0756010424582431cd2231c75987d902be4292218c5d71d86083c1658023005203d424a84308baf05ec10782cb070a191402d8eaf037201f409e8ebf00b2005423e82eb0fe23b2c43786611d92100416b8af0870b04f402d84b103023ae412383aa841f0e14764820f0962039a107c05b1d5e191475d83851d9219847658059027a3afc24581b9002a01f43f788b90b263adc2eb8347041e4a9a2ebc05b1d5e01f40dc801500b242822c9c05b1d5e01f40dc801500b21fbc42d90c0870b3aec0bd813d1d7e016c011802901ea1a0c1d582cd070a14c623c847d0863481c067438580b604f40bd868307560b340c086451d5e06e403e8ebf00b200540788023005203d43f787f10162216c4378fe9220e3b1c25080cf240e10041ee83a91d8243041c28eb7068e1b0495343aba95a565433b876902110e5e2488ec2829b00fc06c84ef095e3b042239298827b04f424e8ec700b63abc23c81c109223b0c06c80f1002a125c760808108e2056c05d801b00ee0eaa09ec405029a3ae401883ed09c2142c1f7805b1d5e03c409e85211d8e07040a08fe902be12c4322805b1d5e0054a638eb503ea19cc0828ecb1d621234916413d829a3ae4258803107de19141f684e11fde016c00a8ec50a7a483409e8fe90fbe531c75a86671d921074039438f896201ca1bfd5151d910d561a5806e869b53a41a5c005044d04f602d8eaf01e2142c290920d02790cce4de891c829b016c75780f10062053415f82c1057a3ad475d8eb707da0fbc2858645252605b63fc908c829b008c01480f5102503fe0fa83ee81ab0fd428592a0814f200c84981f7044d016e00a80f1006203fc08081031d6201f405380d5029a3b2c16182cf05920b3475c8ebb1d6e3ad4258835300b60ccc0b68ebf072e3b1c2988ec120361214838416d814e053476582cd1d6a0b2475b9075014e053476582cd1d6a016c07f8eb1059e3aec1648eb706a607dc1618eb909620354066807d002a03c401888192126423c400886904ce060c24186a902d90cce053814d1d960b3475a82c91d6e07dc1618eb909620b3c75d80cd01fe3ac40818101002a19143378ebf0cda201c117414d814e053475c82bd057e3adc75a833310320d2c322908c86970ccc40c80a7029a3ae415f8eb5057a3adc1a5890d1d7d0d2e05380cd21c50cce07f8eb1014e053475c82c11d760af475b8353057e3ad40fb80d5019a00540788031211e200413381830d521ab40b6c591088a3b020a6c16d1d7e053475a80a7019a00c411a83ee82db03fc75880a7029a3ad41658ebb058a3adc1a980d5096201f400a816d1cd2015c24590a082db03fc75880a7029a3ad41658ebb058a3adc1a984b123e60904759414d8962035405380cd01fe3ac403e801500620534763848d02da39a41998ebf224e12c45148eb7058e4c7c75d43338962194c96489a31d6505b606a80ff1d6201f400a816d1d7e0926329891c82db035407f8eb100fa005405380cd0206040401880f502da074c33191251d92149c20e8ec483a71f9c3f58645037700fc40a416d806205141f6414d80620534240848b1d860ccc75f414d80b6)) (q (ReplayFast.packedGroup 6 0x5061a28eaf004212c475c80d91d8603d403380f111fa3afc20480a50282039c16b80630c9e3ad20a0c40910d621bc7f487e32616000c0384107804212c475c80d91d8603d403380f111fa3afc05280d1073e3aec0838eb500c61a4c86887c4820f1024327868d2ab503c673484b11d72036476180a501a2003407a80cd05860afc15e8ecb1d6a3adc325908d104221bc0788ebf0812011c790868d07520e94285815b1d823af40a9845b241a184426140f19cd212c475c82bf1d6a0b0c765864b057a3adc846882111aa207445b885905823aec083813d02de03c209ec00d01ea054c28585331d8e4a8c487881b068e164402c41079d5e12c475c82bf1d6a0b0c765864b057a3adc84690730fb220747f482c11d76036476180a102be1504588850b000601c420a93231d79029e73480a71d6a00842588eb901b23b0c06880f500c21a4c765864b2ab6208443782e301cd03c67628799083a1a42073c0f501a20364761802109623ae43498ecb11fa033c75f848f008e0ea476040a7804212c475c80d91d86028c06880f500c60afc12290b90d26434447e8e69091e3b2c7638ebf1d8219241d4804710da22e462d86a90d5a3adc10082e904e901b64c087e080b7425c036805b1d6d01b624380e70402021c165808105a212c403682431f160cbc3e88eaf118e06e4758836523d209ec37182a480db0b2c031886501ea1914333865d0cca3afc1d483e307ba142c5778eaf120e3b1c441818080b71ab40738265040901660cd8eb0808f10248f8402b81ea018ca878eb70fb221dc01080cf21720b3475c8ecb0e42121c232401981de1a4a00ac00d00560064016808900423b0476484831d7e197c957400d806204f475f80a71d620414083800d08f2122c24484831d963b1c76085a90cd61112006c023005203d40068ec700da011c76584a1019e481c09e8ebf1106011c765800d1d8e0104734805b1d5e005402c814300da05b412481832211011e036800d1d8e008c0538eb101e23ae486e8ec3027a3afc0238eb502da0054020817081e304f475f80471d6a0034763806d004600a402091891cd22784761406d8286011c75a813d1d7e016c757801500da03c40c58ecb0ca62a5c75d82c1058e3ae475b89c9211a3b0c410886f246225cc7608fb11d7903c60a180471d6a04f475f805b1d5e03c405084b11d720b0c15e81411d963adc3fd865308e5062e0a1805b1d5e005407882cf05923aec75b81bf219101b60a1800d1d8e029c758805b1d5e005407885a91d820204036818b1d960b3c75d81bf2121062e03680a71d62003476385a91d8216440a180471d6a04f475f805b1d5e00543298a97217e3aec35682c71d6d01b60a1800d1d8e016c75780f1014212c475c82c3057a05047658eb70fea21e40364143808e3ad40068ec7027a3afc02d8eaf01ea142c2888ec502860364258816d1d863ae4066860505860af42f98ecb1d6e194c84692e100d9050e09e8ebf00b63abc0238eb5001a3b1c00a80230052050c0df8ebb00821ef47348ecb0726462476188831119050e0a18ebb001a3b1c0c58a82828704f475f805b1d5e011c75a8059002a050c0c58ecb049221a43ee9093039a193c1eb8ec926560d544f58eb2839b0054023891d1d69062e0238eb5027a3afc00a8653123a04f475f80471d6a194c378800d1d8e029c758803100fe02042ce8eb71d8212642d484450d864dca0a1c0471d6a003476380a71d6204f475f8031019a050c03f80811d6e3b0416485a9088a3b2c361865326e616720a1c0471d6a016c7578059002a21a4849818b1d960b240a1418b827a3afc00a8653045901b60538eb1027a3afc2c885a906a23b02023c047058a3adc03f8015057e3ae4258805b1d5e01641658ebb037e1fc444082cd1d9603340068ec7014e3ac409e8ebf00da142c2888ec50c0e08ec7ea8ec10b220d42036c0411cd2011c15f8eb90962016c75782cb1d7606fc1628eb700fe0b3406680b9001a3b1c0538eb1002a03c407a907b02b6483486f8607031645ea023c00d1d8e016c757801501e205b403680471d9609248488183837e29fa023c20f001a011c76340a982be01ca023c0471cd204f475f80230052260c11f82470c8e4872036c20f001a3b1c0b680a71d6204f475f805b1d5e005428585111d8a01b409b80a91d96181c11d8ec101020baa054c05b001a3b1c0538eb1020e041401780a9047a1ef40c1406d80da1012023c13d008e3afa036c13d1d7e016c75785111d8a142c107800d1d8e05b40538eb1002a03c40368471037e3aec303823b1d821ef40068ec7014e3ac40838105005e1eec3b781cd269208f20e6cecb027a3afc1d4820f001a3b1c0b6802f0c8a197476481cd132a0c1475c423b893252aa036c13d1d7e100c0068ec7014e3ac401880f501020004760806d093216a421e87e30be6111c44b85f50959083e0068ec7004600a40c0d1891d8505b6011802901ea034406c80cf09263b0a006c16d1d6a08ec165805b1d5e070409e8ebf0a2e029c7588107020a0054078802f220e1ff44378181212201fc040800d1d6e3b041f183650c8a4a9c11e86c306621dba0c0c13d1d7e12c40c0820f1d720e14765423b82da3ad409e8ebf004600a407a823b01a203642588ec31d721a4c15f8ecb041e0e163248339848e3b2211dcebb027a) (q (ReplayFast.packedGroup 6 0x3b1c7608081073e3aec8d290932655041e00880191d6a0b8c0388ec3008239a4764824d1d6600f42018a5f0fb241cc995835281e3056c073c2651d5d029e20c85f72292297a04dc6ad0946121c01f840f0b2a026a023c065008e033a038c64501ea028c76586531d7e124447e8047805a0fba00cc3390023010473480f50042004432280471d6a018c1a2823f1d6601c475f86491d9600640b04071808239a409f8396808f004401080f50c96193c7658ebf058643d2008c011008239a40328ebf081229cc008806500c601843418ee70676011a036d47b007a2b9a023c01100ca01047348ebf0812282a008c3551d96008434180411cd203d405380111d6a19ec15c80e7217a033c75b80f1058201fc8468ebb103a424c8398859116e1f64023807302b604f4757920d037e0cac1994047808239a420a841d1d7a3b1435a832b234a3b1a008c0a706aa3b2c01080411cd2003407a90b900da3afc20481071d86123c76083a9008e21bc3f18237047e3acc01e81f300e200440ad8150820f03640f9817680db0afc010800d01ea23f41f38ec300da00dc7f18239045101b60208e69057e008407a88fd1d86106c38f806d14bd029e01080411cd203d40dd8eb5068a0afc11f8eb3014e07cc75f88fd027e3b0a053c0411cd203d4008810702b6491c19780a71d7507ce0208e69007a4634760848f02c3058476141bb86aa3b2c01080411cd203d415c80e7217a033c75b80f1211a41cc3ec81bb1d7e122c1b041bb808239a442b80411cd206ec03740e7857200840208e6901ea033423c80e706c23afc47e849d092e3b0c7638ec10e3e106c4e0822b037a070c0fb8eb11d763adc1b2921503e63aca1b0c4090f91039e0208e692996039a1aac021008239a407a801905863b0c06780d908f2127c24d84a11d7e3b0476390b3010221b48459063231a00f4759823f1d6a46948468ebb1d6e1c4c90a836506c240221a7cab11d5d0996293815280bb3afc75a805d1d6607cc1328ecb2566424c41b90fc80bb0aac02e80d908f227bc765849b09423b04763808111060d3ca8487ef118e193c83187d91d920d544f5434f83823abc02080a11cd25434436886f20c61f8c1aa426585a2033407a857f15a907c61688ecb09363b042508ec711060ea404081f100ba036423c800d01ea38cc71a822503f208047598eb7055209fc1c085cf0fde21a49868727104e422c13283db07ba1abc4e285150a26145c8c88eaf069e2bda1c0c0cd01ea092456f43519d721c9c258849f092e3b2c760835103f2080475992031d6d0d4624b8ec1093a3b1c24f8ecb0962003411e8249080a053620d814c849307040e18af8829b015c04082af08f214fc3f59211006e0eb47f1413f81aa3b1c23f80d9047e3acc01e813f093e125c7658ec1048e3b2420d871f00de13bc3ec87e31d7a1fcc44b83ad096617dc76283f10a16149c75781c1159d035624e80d5027f0d14123869481ab47b47628419093a018c02b80f51d7209241fa850b0a663abc906838f0fb21f8c3ee87f3112e0d4406a8eb1027e021405681bf019e3aec09d8a891d920534a8a8ebc86a3036416582c5059a3aec75b8ecb037e01fc37b4249875a3af401f83b51d8247b47628419093a036403784ef0e463b2c1668248868b03d4397430595c63ada09dc13b0fbe21140b48ff0827703440b4807280cf101c76482431d660d443ec8865080e3b241218eb306a21f8441d87d910be1fcc7fa909701463b0c23e806701a202ec0598381060a0d1475d8eb9055a42bc09d4381880e3b241218eb306a21f8c44b87d9212e028c761847d2a1a0f6c76083a3048e3acc05d80b91d720e0438d918b14e10e0675c8eb301a202ec38e84b3095e17dc2238ec7087e0eec5384351807a03440374345859a018c2868ec709424872182c00d01ea142c2888eaf065e0562175c2ab0fba424c1a642d7875a12c452a84b31d921c8c9908eca85ab3af401f8419151213bc43142bd9d5e06fc44742498fc6225c3ec885f08f63ee475e9211007e13bc1d390cd085a1c74a7b8eca848b101c209850e841f3eec75e41cd8c3619020c5c03d055e12c4446806f1d6a1f64031909701ea0abc132888d1d6e543c75a41838cbe3ee4990871b07721b7c32041419d6e488c75840a381463b2425192070281060631b825282833ae4398849501ea0604762818b0282033c0438eb703063ad43308efb0e35060e7629075055612c40c1418b89620a9c16482cd1d6e3ad483a8183a12641cc41b87d905aa09fc759824f1cd205a40398413080e3af475f83ad26410606398849521c105b640f8e6881473b24398849501de028c32282510cc2197c7348eb51d7e1314264816d02e31844762416d880e05a40b68ebd08b63b0424183a907ba21bc3f18071049a0e020b6c03f074a03d40b4920100e23abc3ec806110ca006400a83dc828713142df84c881473b2424a80ef0e661cc405184c509921b8430540a38146050602f80611cd205e490680a5a57e24d2051c73301ea3bec00c40a1801a03d4285850d0d3a054a008c02109623ae406c8ec301ea019c07888fd1d7e102405280a31d5e0d1400885171d8e43440318eb50c9e1a341164011868a3abc01084b11d72036476180f500ce03c447e8ebf0812029405080a302823b1c86880631d6a193c0088a9d07b9) (ReplayFast.packedGroup 6 0x3d4035800707c6142c06d8eaf03823b1c7cf871d0df9036e0b7815281b3000c75a802b1d8602c400882ab008239a4258800d01ea0174050850b02a6056c50c40b18ca60362050c05d00c202c424184891d82028476340b180563b0c00880031d6a0aac25880b1061e036632780a31d9502860158ec30926010473480f520fe02841fe8a8f11ca130a050c02b1d8600440018eb50556010473484b1111a3b2c05182c90c9e3adc846882120e621bc3ec83df000e53a202ec01100063ad4020816c80570f5400880031d6a0aac0208e69096203d44f0805d080611f4765802b1d6e021c16480cf00c23abc050892500ae21a43f59093069502860df80d91d7500ae0018eb5008239a400889e11d960f5402e802b1d760b3c05080d91d5e45440428eb1037a2bc206cc1c115e102860018eb503ee01fc23e80411cd2004415584b100ae4192015c0031d6a07dc03f847d008239a400882ab0962015c015906480db054c757402b88fa010473484030022000c75a82ab0962003407a81bf1d5e089c41090730fb253a4039800702b6054c28591628007010473480110962000c15382cd1d960b1475b806d1d8600ac75f840301423acc4ca8ec90c6e3af401f809b80820364734402b80da3b0c00182c51d6e0b3476580cd008239a401595150cce3af48ea809b1d8100ae001801100da3b0c1628eb7054e12c40208e691d92106c05082351d66475401540d9820e1f8441d90fc814300f413f90a300dd01b600182c51d6e0b34765801109620104734806d1d921c840508eb31f46036435486ad106e3b043ee89d7230a3af2050c011000601b4764802b008239a41668ecb096208d48ea8ebf053a102441d898a805707e400880411cd2000c1628eb7059a3b2c06680bf00c6003476086ad0056461475e8055006a0eb41d98ebf0d9a102432482351b8901b600182c51d6e0b34765801100da3afc33391d51d821ab41218eb70962208c759406d80060b14166806d01423b0467289d68143000c1628eb7059a3b2c356806d002212c416886372a7101b600182c51d6e0a9c00880411cd23af401f83fd09620104734824300de3acc3f0827f2a85009609f8f4113ad000e03180f500063b0c83f8ec100da009475f406d80063b0c03180f50922033c01680211d92199c8af402580063b0c031801101ea009476384932a1e033c75b802101463b2c356806d0042028c7658ec9092600440208e6909922a3c0c5820480db00847648eb709621c747d18204804b000c7618011008239a400680f5004a102420380a31d8a3b2c036824903823abc0b7815080db0abc1d48483010212c40208e6900ae003407a88690fde422c42d806d120e0f8c75789c5065e29b2036c2af096202040208e6900ae1fc444091971066016e157861105ba1c7437984c1088e10b2012c4830102000c7618063002212c40208e69004a3b240518ecb055e016c3f5803d0409016e0208e69001a03d412481c303823aec757805b02a21f640ad8072804b004425880411cd203d401080cf092a3b2c15d898a8007018c00884b105a20104734805701ea01b476480210e4e106c0678479004a0d4475f89951d9607c4250849b047a3b1c76082490102000c757832f299e3aea001c51705665434001886f0fc6041a012c0411cd23b2400884b1001a03d40508ebf0ce6127424b83eb1d963b1c760823704620564012814c814319140208e6900221c9c25889951d96126c3878ec1216621b441d953505be3adc13e901880db01b475f801105a2090c75980411cd200f408387e11076260c76584b101b61c7406c80a11d6d036615482d88143018c00882d1008239a407a82812a1d01b600884b1008239a402b800d01ea199c12180d51d663b1c01e847f00da3b2c10182af0e4608f405382491d8a47547608081210203c482d406d8cce03d424f8046804b07047574019807e103c277401180da3b0c75c802500ca00640088ec901ea09341238eb31d6a02843ec907315d24ad475b8ecb093e42f2050c0411cd200f406c800d01ea297c852841902b6057c0738ec480db3ae40088ec90e72009424880a31d9603d403290bd1d6e0ad40a18ed7088e00643da845d08ce3b0475e84870d5a0e9c216887f11721bfa012c0111d9218240088ec9004a1ce40368ebf008239a40508ec1027e3af41fe8ebf00223b2403680250e720284760813f1d7a0e94051813d1d9504fe22d84c481433afc008802501463b2c764873900da0ea4050813d9ffe0d22050c0411cd2101c0b884c8804b01b475f801901ea3b0c0128ec101423adc04390bd21723ad40308eaf008239a409e8919056e0d4a09ec1bf06a502860128ec11d7e3b0c0088ec90c1200640208e69216611cc43640259d8601b407a808921723ad475f80d90032010473480a11d960b0c0678025027a3adc360827b071a174475d413d88fa0104734840301b20ac43e4406d9d7e0064008806c81430ae40208e6901b22772036c0cd018e030476480411cd203d412682471d663ad401e806d1d964ad4410907310de1f640838ec321a2123c7638ec1120e48c40508eae820f100c52f406d808239a40518ec301b2100c03640718946103c2ca84ef074e297c37987d910be10b200cc0111d92093475980191d6a191407a82e300e23b0c0838ebf008e036423c849d092e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34402b8865007e3b24204813b1d8a427c763848904924d1201fc0f5001a0544196800b0f22142c01f86450cba00943b7852d1d8d00fe3418ff501ea00340a8832f1d760ab41218eb3007e3b1484f8ec704920e0a01fc0411cd200f400180671d96026c903402b81ea003400a8151065a002c3c88003017614bc8b280fe802b3ae4005800301a202e405a80b3008239a4006814b002a3afc293852f0a6e14cc762904b1d8e08f453c83e90cce3b2c01a8ec9091a00dc39080a7240d00560ad800301a2010473480150fb2429417b401590ca002c0a5815b0a16005476380411cd23ae400180d101720094322892d04863e2c1828eb2804b12244328003008239a454683e0802b002c2858003017214b429a904b240e220c11e847d0c8a0f82008c0eb0005002e00680f502a607a4001c0411cd2003407a801100563afc0128ec30016000c24e849f1d8e3b2c0e08eaf002a00fc06d8ec5083217dc4b5403f801600ac75f8003093a3b1c0e08eaf07d6016a00ac00b00563afc001849d1d8e070475780411cd2003407a815b02d2054c2938ec4800700fc0128ec3002a00ac75f80650022000c75a82ab008239a407a806d0fb241cc83a8227045a3adc0028645010e54c488280cf1d823af416480711d9501b601f80251d8600ac75f80411cd20164131403f804a3b0c0158ebf00ca0104734801100063ad425880f5007e3aec8fd8eb700da191484690730fb202842938ec502d2442a050c0411cd2000c75a80251d8603d40158ebf00ca00fc75d91fb1d6e01b4322908d20e61f6402c8ebd00163abc0dc81c11d623b1c042852b0a42033c57f80c480db00fc75d800b004a3b0c0158ebf008239a4008805b1d5e070476385211d8a3ee416a405b804a3b0c00a802b1d7e000c75a80110962010473485270a663b1476384190bee47541758ec1112612b416b9210807f002c0158ebf037e070c1a7400b804a3b0c00a801100063ad415580411cd212c402d8ebd007e103c02c87eb0fb2002c839822680b700ac75f83ad00b63adc04380251d8600ac75f8065002203d403683ef23f6033c1f68ebb05921752036c02b1d7e125c760808100da0fc432280d880db142c00880031d6a0aac25880411cd2015c00a802b1d7e125c76080810fe2217445d80251d86127c765872305b609f424e8ec7019a016c75b91870df63b14354851d0a4a2d8a02dc0251d8600540158ebf0022000c75a82ab008239a4258805700fe28a491988690c8a22e43ee80591d7a0eb48ea91591d823b2c356911a80b300fc2078a5e804b00540158ebf00ca00440018eb50556010473484b100ae03d424880250146008406782c91d6e01fc02c886914521f743229185041d0166012802b1d7e019424880f50146008406782cf00d900960158ebf092201940018eb501ea016c03691fb1d6e009443d909320e900960158ebf0922016432283ef074600947608ecb01ea019402d806d23f63adc35680a11d9200542168447098a444c39a860e80b300947608ecb00563afc24880f500ca016c03691fb1d6e1ab40018eb503ee005400882ab001a423440c8821211e21e442e82670df20d1c38e84c5088e10bc2c8817f00b1016e0128ec10102036400880031d6a0aac25880251d8202040208e6900ae00543f888811d96465c419802b1d7e12440e9864507de09141d1805b1d89036600a801100063ad415584b1123902860128ec11d9600ac75f8491002a00440018eb50556010473484b100ae03d4390864b046641dc036cebb037e070c7578ec72232248c7cf402580563afc8ea8645000600ac75f8011004a3aec1da8491002a3ad415584b11fbe3fbc2858a971d5e14cc3e3405d808205a4734402580563afc1da8491002a01940208e690022000c75a84b101ea47ec75b8faf23aa1914012908d11da3af4839803f0fb253a42098ec50a4e2e0475781c11d8d00560158ebf00ba3b0c00a80d91d96121c431405d81423b1c00880031d6a0aac25880411cd2017403682bd1d7600ac75f8065090211ec7658ec101123f7206cc0f500563afc03280151d96121c760907f08f200440018eb5055612c40208e6900ba01b415e8ebb23f609dc7ef401581423b1c00880031d6a0aac25880411cd2017403682bd1d7600ac75f8065002a3f72050c01100063ad415584b1008239a402e806d057a3aec0158ebf00ca03d423f848d090a3b0c7658ec1059e41fa036c47900563afc03280f506563b2c0368ec708fe12147618ec120fe475438390e080db0cac76580ad00563afc00884b10a4225dc90c405d80563afc03280411cd200440018eb5001a03d402e815102a614bc29385331d8a3b1c23f848d090a3b0c7658ec1014600541da907f083a0b2475b907520e61f64a749185006e3af418693e51f7501760158ebf00ca0104734801100063ad4258800d01ea056c0a381590a4e14cc7628ec708fe12342428ec31d963b04051907f083a01cc16486a08057003407a802b015a0174050850b02a6051c0ac402b81b200ac76180411cd2004425880031d6a0aac058836101463b2c3e483fd1d7a08b4410885d01ce01b4a668ec1091e275c09f86a9227d01b60ad800d01ea142c09b806c81cf000c75a802b1d8602c40208e6900220aac11690730fb2208442e886f01b212c41b080a31d961f242038ec5001a) (ReplayFast.packedGroup 6 0x1f0a0dec38d02c2509a0ddc6df039906e62f39426814345e4363837d014106de2f3819b89ba2c020ccc2612361062e29181d482ff153c2e690a882ef135c21b8b6b0a0d003630d800f0dd607347cd81fb009a0a5c0064171a96655a453a416f8f0e178c0b6c7170f7d059e3be88a5119248da0b0c3a1296a1f020acc0652925054e3b99396829b064c0cc81d10b55052e74d844d1d31051e1808f22828345941f6413f81be027209ec4770b721114237413b8f0e1f0a09cc48f087904de130802a820f1acc47a835681ff0dd439b40f581f20652078c0f9038a0652075c04b0131039e381917881b72deca0b8de081b31b2c151849b08c5035625291bd19d1034637092d8818b00cc139827905924c6a059c55d1ff102c6371826d054502be2548728815b4ac43da40ab8e061f02054c2e52021029e37482f10e85028e31f876b0649010e037804326923512050c25f06ad01be02190b50ef634ec3bc940f1c1501b63a8874d1459010e036806f00860e446a240738ee20a6a021c06d00de3514021877700e5010e036806f0085026e37782a4808733743bd8e0900863512039c30322ae0e8411f833680870d044ae804280e31b5ca15406f8e2e01bc8a689e31446287c925406f8e321dec5628ac10e2e34ec8e685e5126101b63bd87791a8e38744f18e0a80d700c400f812880d3022424c921a80cf30240868cf680bb017477b81651d0d01760ae815f1cfd016e0478ee880b3255c2078ea280af33b43428cf280831354ab7403f8aea465201ec37b0db64ea201bc37b0db64eaa015c6d125d9009637986870e510056376864080271bc46724011a6820ef2007c4372289003604b80b901c6405413a400b81c6025a004c7a90ee63e92003c6ed0436317a002ce8902c605a40b34003859e487a000c001000603ac75c82ad1d760aa475b82af1d960aac75a80af0156001c75780411cd2001475f80090fb22bcc56540098006481c0208e6901d63ae40028ebf0806001c75780d10151001600082ad1d760aa475b82af1d960aac75a80af0156001c757800301a202ec05980411cd200343398f9306520cc4a2d815f0a160ec456587d88003001c757800301a201047348001015a481c55680051d7e0104734847f09023b1c765867301a90016001847d240d00060038eaf008239a40af8005000e3abc0e08ec70012000475a801100160ca40078ebf0006481c0208e6913062a0a007c003240e001c75781c11d8e06e475880411cd203540f281f48017000c903800500161f8446980071d5e06e4758800900023ad40088eb901a202e40208e69001a003c75b8ae31d664c6412186451d921c9c20d868e801f078c91140058012000475a8005000e3abc00180d1008239a402b87f6800b003407a807f010201f475b8ec11d6208041b291e9254e066c37185a30f6900060208e69000e3abc0af80090002003c3ec4001800603440208e6900d6002c0008004801f41cc3f980071d5e000c00681e320ea41340a0400b8006001c757920703823b1c06880411cd253240398ebd1106106475f86b51d8900160088eb9000e3abc00180d1017601047348057118e21a482d92f90fb2424c002850b00e608bc1eb864507b10026001836f000603440208e6900ae001c7578ebb037e0024434909320fa231c3ec80bb002a3af40058eb50cfe24741a68227004a1914034800f020e4a4c75f850b2209002e00580071d5e3aec0df80411cd2015c00180d10012231c3ec80151d7a004c01b803d1d6607e400180b9016a02cc0208e69001a08f432280351b020eb476082431d7e246c7644013800e3abc75d81bf008239a402b800301a2420c004cebb000e3abc00180b5008239a4006807f0102002475b8ec100263acc0fd951d1d7a00543ec87f302be2c4200ac003008239a402c920680273aec0208e69000e3abc0af80411cd200240038eaf037e000c068803e80173aec001800b1d6a00540158ebd240e003403f8eb7040202047608003016a5474759807d1d62002400080071d5e06fc06880bb008239a401f920d00261f643f992930a16447c75f91071d8e181c11d4013808239a400180d1017601bc53d8012807f04e483490a48057005400480071d5e06fc0019207000e3abc0208e6900561fcc0af81388057010473487d900b100969038002802b001c75781bf008239a400890811d71004e75f841b06fd002e00382250669001e00180eb0016001c75f85271d8a010473480030026106490340138016001c75f85331d8e149c76280411cd23ae400a8eb500060344175889300263b0c23f85f7095a12cc16b8a5524221c8c0db8ec8802703b400140079d72005475a82ab0016142c00387d910ca41cc012802b016208bc00983de8057002c28580070fb221940128eb9002a3ad415590731d8611f41ed8013044d009600387d9002a3ad4005850b008239a420184071d863b140588523004a3b1a003c0411cd23ae400a8eb50016142c00180d1000e3b1c2918ec5080e017403940078556010473480030912481c4418107069a001c8b18820802b3ae4005850b0006034405980411cd2015c00680f5002a05443c8832f065a3aec156802b1d7e00fc3ec83b114ca3b1c2448249240e220c8848001020d00fe0158ebf008239a475c80f5001a00540a8832f1d760ab4005850b0006)) (q (ReplayFast.packedGroup 6 0x3e2c1294367893611821b1c087105d073e0e78363070d0d961c68366864b0c947ec43618ac21574625435586e22e321a9c35306aa2d6c2a58b4e86ab15342b28d4286a72d3469785591a710d463e094b50f8503be07784c8834f1dd49fd81a6869f291c99384530a050d362a4900f29fa107a1a5c6d712210d2603a8252828305043404345aade1da48bb4343a4ca49aa19dc7a90f56329207fc7ab01fd0ce6268923e866f3cfc3cd43338aba49aa198c70d230507260e49568865f126c21e432d84360bb441882a7856e0a9c152414f8bc2053a195c6d100110ca6018801f02610c96a4c92e2861f322c5da811519f90bde18782f716750c3e086810f19450c36186924d021e0434669430d96ee2c9c08a8b4480cf019c5c34305aa9a22fc252855b0bfd0c0e25c874285ef0bdc5e48111163d0bde08a810d16bd0bae0048bcd022a360a172c4dd0bce4ccc3c4917d0a790b867c5823d059a339216fc21b27d90b764a385aa85b7499418e42d989ba179c99987890f864e2c0e7838685af4584291917d23b50b5629d853d076a125c7f742cf89ba179c87d89a90f1206a48be854322c21c349c842c58e0643ea160cc970ace323215fc5ef24110af60a685b08577045c08f80348573511481142038c42080a001c0ed0005059e8a18166856f1b949e042578d2e095a15ac40106850ace2da85da853700bc14d429781920a5a037c5f500dd0ac62e19468855b1b74a8241a98b6e1ae2078c1a901e10aae36f913c85531e249c342a781c611a2151c77916e10a761cc84ba8537006ca3f42978726513a140c3792359035e06b918c84ef07dc2b142678bda0e6a132c6ed273909261d683b70a0d091606f918e846b014481c42338eca4cf202cc05912ae101c1ff83f91d35016602c82330826102c75042339ebe106474b405980b23d82115d41d016508a62dd91d2844f1bb48b441679f5a061206ac5b9266500260048cc50492059c67980d519ea08d41148ce702ce33cc25482270bf2230c3ea80af0de24d2464d422781aa1fa467a400993e2002202bc8e3095622fc8888dd30bf100260049155175d00261158ca90452339c02b8cd719c2173411380d519ea0dd4a77817d115a002445f8cd12a022cf42fd422b81aa33d44fa89f91e91089e06a8cf513ea27e481f85c70b72170c5d78ce119a2089c7a48ca8844f015c66b822919ce151c0b38cf302fa4d6c57041618eda1d94a1385a7200d03560b3892101aa08a4673805719ae15443bd879b121623142ff40d58452339c0b3935b19e5015e1328227175e45541138baf02ce33cc1148ce7198a12a402b8cf5048a05849dd80d50de2338405788f111e6226c4398cbb04564c54140841e84570f041e1826682c3331402b8cf5048a08a4673816719e612a41138baf13ea27e42e585ef0bf2230c3ea80af0de240b40f194b281ab331402b8cf50452339c0b38cf30dae089c5d7948d08464e449bb8cbb19a20f0c06a40578452339c0b38cf309520584484890b120a1f5446285f90b961dc40b38cf30dae08a4673878904ee1efc11586f100ae02ba0b0c16719e627d44fc936d19da1e340b08c9a845b12a414b42278452339c0b38cf304ee089c1198cd10ee608b466282438dae518a116c22919ce059c679822d117e090a116c23319a21e240ce89f513f2226c45686eb0f6a16e467084d112a22d0c11685cb0be217bc2cb817d19520e3425d90488467266c11382770452339c0b38cf3198a12a41198297917e17fa119c22919ce33cc66284a90dae238c3b88cf50ae6130472d42278f1206741148ce702ce33cc4fa89f9044e48141c6942722f255a42e585e70bde1bc467084bb019e07a42fd8b43117e230c44d87d512a233441198cc5015e015c1228cf485030f549bb8cd0848b059c6798235846a32ea121d35b0bfd059e82c89f913ea52ec676824319ae09143788cbb07ae1f2c67a8689208624040b382498b9608b2121c70913f227d43c4817104861d2c67a424385f232ec121827713f227d4a5d8ced0dca09243bc86891ff24f0425e80e326a613ca13fc38d203e0e8213bc789258606e49124267a8123342132c24319750926114822704924b9a131c5eb22b509261c88c9a848f0e3497342338452089c2e18fad0465090e1148ce70ace15a41218cf4848b08a4673854f197502be36b80ae848715ec5a14229845233d43538229259e33d211cc773145908a611c822d0bba33842ef8cd709a64b0c3b885cb13ea27e411481e7175e08fc4898ca911660e340de85970ece4d8211fc17d288d08e611685e303ce27d44fc8baf240a0dec5b78c1d05c2487202bc00700ad08d6343869919d908a61148cf30dae40fc2df8cc484672ebc1bd87b50dde3072118c37b0db2245a001c495000508be8a68003216907ce0f991dc845308a4116d1cd193508ae1138916845308a43008e4884531b949d989f913ea072c0f68a7480b301647b74227983a0dcc1bd8ca9030a2eba112c6ed05d2205a107d54f098a184a102c5eb2281061e2f4818684071c348c186cd0dc627b2100c101062907e6352957483ef07dc2aa8b3283ef07dc2ac85651b4507de5b2854b16cd07d67b2874283e732fc30941f180a613f4806812e83cb0bf41b8831c83a71b9431e41cd84a60716165823c83870df48a54161a39a0e440b041bf82c2) (q (ReplayFast.packedGroup 6 0x1eac3d38d6f0f5235a452285b50b7216dc6b584c107c6359472e858f0b0a07a43c482052971031e3d580c681df1ea43d58d690e9a172c2ee8d6b0aa2132a063c7a729e235ba061c5b921cd02d62f3853c814b1e1c09d87bf06fa1bc41ab875d0d650196386928880c71ea47d34061878e413a02fd3690d16483c1ec4027829639b200bd057002d008e30b9350802f005c0f3811d014a04bc06382f501de008ca81801700c6018402f802706820e7c19a89cf25a2049402e4027825e0e7c0318061066a282a011c017025e0bd408e80c700ca018c030805f004603bc2c78027000a0e7c19a91e725d601645054027823a008c2c7812f018e0bd4077801700ca017c49f805925d63eac013402383ce005e08e813102864b1449a8143023a008c00b8131064604ac26a80c3016a019403081ef29c22592191c0b500c2017c191800521be10c2098d503023a02941a0812f00c6018409889ce82870474a7994d9023a050c49a43338bba1efa0a1ca3d023a02d406181ef1436156409782f5146e0ba44cb86d907da0b44505868b26d224243ea872d094e08cc5084131873e0cd2090c58502f104760f5811d2a06050c341812f05ea0ba4126833703be04c4090832729ad04c60f5811d0a8a111c1ef94d682430ccc481877102620484a6b41318046005c55b89ab12f604c436c8fe71bd6292219bc12f0286093417482f503d60474a81868303be28942ae833312162314481889b120a0cdc0858327085d0cde2ae87710312478456989b1046225f2199d2bf08a504760f58465023a4afc50a411daa06050c3418a250aba04740ef83330f36240c3b8812f066e25d417a82e9049a29f44d08fe70db237ac5204337aa06050c3418a250aba04740ef83330f36240c44d8771025e0cdc25582f5049a26241938fe7021629742788deb07821b3c8e54337aa06050c341855d03be0ccc3cd890b118a04bc2fc85cb086209341904333a58a15743b886830186008c3bc896d1456537c19b819507f504762328a252a06050c341812f00c601840ef839f066a04743a884290665047608e8a250aba4984265433382861a0ca81855d03121dc409782d109da227c3ea82f505d20ccc20386d90e5a28b4255837713b1101e95f899686674afc51b41898e9a1d5c91f4181899e08e20a1c06300be008c00b8259043a050c3a481eb03be04c42328180828715140a1806300be096410e81890f522baca6f81eb29ad06260a1806300be096410e937f03be2a0409782e9139626341bd82f5162a1b640f584068287050c19981888287050c199c06300be493a0a1c1eb028615142c2811d144a04bc95f8a1503be53fc45f889b0852537c95f8333143d10be08e94ff144906260f5806100be050ca72412f825e06220a1c46529ad04be09780c7016a1a94262814320d908ce3758f96825f018c02f812f085e119c234825b04a616f40318061147a18dc119850688d3017c0f585bd00c601848d3825b04a618dc283823329f6273a233c42f00c6017c011801703ce07ac129821d025110be097806300be10bc233846509aa096c12980c3016a07bc31b955c88cf10bc0978467234e53ca233d27f29ad10bea81812f085e119423380a5068253d2233c465018602d409281ee885f04bc0c0c0c3016a535c092812103dd04be0c0806300be536c01180170262077c097418183024afc50541818302017c0ef806304b6094c31b842f043a4afc214c9cf244e25b20c0c42900ca018c030805f0b1e00140c0893e8853119c030805f03d611c449f80050c0e11a42c5842929f62762238c06500c6017c238818180b20604475447183d6079c2348929085e4bac97987b488d3019403083230eda1d9c0f589650b15119e031805f15022aec12d82530c6e11a40f3898d08ce008c00b924288d3019402f8a8100c6094c12d863700b2163ca768abb00ca017c540806304a6096c31b80591f92119e2178115043a27fa217c06500be4b4c7878f0b07fa39fa1fdc5cb29be287c26887a900ca018c1fd8a3126ea4b6c3de8a3726761b442178a04866f537c50f878908621f0c663832306fa2814085837502fa0ccc44c88a11092242c19b44658aea4b32231c6d324e1118646f8dd3015d114e1f6879a888f2bec550443180ca018497d442f86ea08fa216c5b72381026e3d48916812b025404d442980ca018c0308233236d1026820817d2b062022203d35f1449101636886f30e510fee03280630c421c349b943f5973e0de460f41bd871a51140de43ed8ef6286a15ac2b51d5653ac7b843df824240ec3a48a0902420c9c819876d0a0a015418483df2a750fae1b98375171d0fa636286cb059255221f3c37d037d0ad689782b51d490f8e1f18d63095235c21f1c4a5095635f21f0cc2306f62ed21efc30720650f7637583cd0b864c0a1d4c37907510f6e2e2850887b31b5c21443d5a8364d5a0b8c171296645e21dec17d23750eee0429316877338a46e08dfe876b023c00043b3816e43e21d8c3d30dd64b9218cc3fb06310eae7b68f7507ee3dea1d4d4e3022a0b6a1d3c5a5093252521d2c5bd0a110e8e7c7850687370aec28243998ede0c0627284e30069051e18081471d9e114479543978f86000c309438fa662131c32043858dc6186c9bc438386ea0dc45d94381897e1cfa1bfcdf51c52386c2a38e0686df) (ReplayFast.packedGroup 6 0x5f41854119824e046225cd5630a0507d601086830dce12e40fa93bc8a0b1ecc39e4235846a141a279d1cd09424d2208cc119006913be36b809a89c71c6438b80ce8997008419a42db899e045416d84ec898f4f546d244c58e0246ca181c6e7060507ce26a85bd24f215c40f944c38dce40c225dcd151f0a15ac7f08b48887710ec36244959faa509a1b4c13519f230945db8c8d1a2634446868d1906530bf413084ba826b12541948ca0818f1c0c36e80c70155039e38186dd01ce02ac82e87670ec604d41b444bb884a134c0be90290b3512d6946859a89671e242f387c287031c2c95440c78702031a258c17d19f112be17982e3019d09fe3c3827e895b55643e044998f0e06f2228c1e909090d8e3d982a485af179c16b41d982be0574741418d83c607647ea8363031911262f780ce86a30e7c1a84027828e057c0138e710892114473744978bca1c6c3e2416d8f1217bc0b6448da8821f0a1edc507091a0f6a24ac37106ee30e213fc16f04fd12462e69034891b13542c6425984b20954024912c82831da43b6814082e30aa40b8448b8f1206fa244c161254a16aa243c78903790e8e1bc837b181d0c4e3c08195062627da056c5dd0159005e00b83a286c7005c1b143bb802e0eea242c01729710e6600b83988603005c18041bd802e06f21cdc01707350f5600b83d4846b005c11a4351802e0d4215dc0170575120e00b8f48845f005c1174003802e000a0dfc017037d07d600b81f480d3005c0344171802e05c2240c01720fd11fe00b892688fb005caa8447b802e52ea23cc017167d11ce00b94b288e3005c9254469802e1e82233c01714e9119600b952088a7005c6c0444d802e5222223c0170969110600b942e8863005c548442f802e42f2214c0172311101e00b90dc819f005c0674035802e00d21fdc0171f1d0fb631384de841f42d42ef9167092a083a1f3c5dd02aa2db42d742fb802e0bec3b383e722410b5e3c482d705c90f8e8b785ae828716d42ee8143041e1d9415943df86fa0d621d3cc8d058f0d045a4427b84f6555c16387c0872f1884a58432986e60dc460740638652018a1c0c2c704120c8caa040c7a276031c156435786e6527a19bc0170dba1c0c39d812f2272189436291330ec602aa19ac0172ad90ca62e5928886471d94a4a83a7228109fe00b93de84df027c766804b0a0d098e04f8ecd009a06ea102c115247d06360c6836a83272dfc52c418f8b6e53c20a5c01721d1050e00b85dd24e60e5c199413584761b1208ec7150f81031e313952c80ab031c3d387a9023a01542ee85e3024a36e202ac017018e1ea402a81bd0f16344a02ac11d018e17ac02a8125802e0e34a2281bd16de1d9c90e826f06c9015602a811d0bce172c3d3874d1b7e04946e58db10995049600b80c7071a51147a44055802e031c02a87870379015600b80c7071a51147a480170d0604742f685eb0bce031c1c694450f4e04946e58055203e04ba02ac68300a9049600b811d0bda17ac2f380c7071a511413f8124825f1b74a8341258d061e9c02a8dc50d0a372202ac0c70dbe4d0415587b529ce01542dd85b90b42167c31685852ac2130476683d32676396472e8e3d065211347218caf1b3604545e9411d818e0e3409d811d024a02b40974125a4fa1e9c3d48db91b7a36dc82e86851b750476063838d24fa331c3d4811d026a049405681e71b4a36b46de8bd50a96062408781eb16d104d60639399071a04ec4c38cc7287247bc3e2921924fa1e9c3d48135025e36d46dc905d0d7644d406d412f818e0e349cc8cc724fa1f1409d9219287247bc09a81a9025e4a9209ac62d0b0a399472a8e450a2e3442097c0c727320e343e287a70e06346208ec017018e0e343e286f1130e0b2493e9439198e51143d3812f023a063c09a870314ea36fc6e58db10f4207a42c68e5c826b509c3b2838d24fa331c95285ab035216e431685850982397208ed27d0f4e1d343d687a91b6a36e46d68dbd20ba154408e412f818e0e343e286f124fa331c3d3874d0f5a1ea409280ad1b7236f482e8df1023b36ec97e879a815b509c3b2838d02761f144c394390322063c2da85ab023a02b2092c0c7071a04ec3e2898728721e9c3d485bd0f6a1aec6dc81a9023b4a94373844081df1c0c82c40c7802e1eac3d38d6f0f5235a452280c71ae61dfc10280ef1ae2047493e93bb2aa20e5437881251ad604bc6b184c107c607a4072879f16ba38bc3418ef5026323e4057412f8b7210dc3708b010b5e3eac2728192824b005c3d5811d148a1ea46b487a71ade031c6b9877f040a07b4aa8411d8f561e9c6b781250dbe0472092c0170f561ea46b485e71ace17746b585ed0b961e9c6b780c71ae61dfc1028a450eae1d343aa86f10e1a1c543de8d6d019e07a45ae85530bf6230445388cb0a3633e409a8967066a1a0c32c411d802e1ea43d58d690f4e35bc0638d730efe0814522902d2966179c2ee87b503d23f142db858681df1eac06387cb1ae5031e00b87ab0f4e35bc3d48d69148a031c38186dd023a1d8c06886c5087203bc82e94b305f21cfc1c0909481df005c3d487ab1ad21e9c6b780c70e061b7408e87630d8a10e41628d67148a17b4077411d802e1eac3d38d6f0f5235a406382c51ace1b743818a450156098c3df839501df407c07786832a0d031e06380170f26)))) (q (q (ReplayFast.packedGroup 6 0x4646ac42a78dd20bb416f821b054d046608c80a309961a0c176821b26ba09920b7c6830dd20cb208cc79901460e9c16e8333023205bc9d1818482df0b742a184cb0d06343c02a8d19184a2edc36a811502a605bc2e842dd8146132c34482dd0ac234ca16ec0a305ba0e9e2a0836980421a0c29742dd8d121a2c05184cb1ab20b74182c6e50d060bd430791d085bb1a2408c80a30996078469986e5030a1dc45df8d4f1aae30c408a87a70daa28b418284d10f6a349c2dc8d4682371d8c16e41198232046c199c0a3026b132c68b86851a35046e08c81350996015405187711a32309467c83331a2d04663cc86890146046c08c837106ee30f208dc6890236028c3b886830012150460d8ccf244a329c36a82f520b20c0c3788cc3078615fa08cc11b02321704344868b0146132c7248d588667185c36a82610542496208dc11b026a132c02a80a30ee234646128cf91a2e185c36a82610d0a496468d82a18de2416208dc0a30d12078428e811a83c314dc29e411b8d12028c265811b19321a2405184cb0682077c5aa416f841a0f04418411b8d12028c2658c990233028c344868b09961a0c3b88d051a6635645df8d5718621eac13086e5022a1b544fd8a2d11ba1d6ca3291b28147001c05140df81be0a82051c11b014605bc341811b0232132c2cb82bd0baa346c6868c8d066607841d3433380aa1dc461283771a2a12eca31416f8d06046c08c84cb0b2e0af430c85d500aa1dc468c8c251a362edc686837b1226203c44580a3076234543c3816f0cd2074419983688763023c1bd8055095226fc79a8423084a0f04689842d09ae16dc2d8810b02f606921d4c6ef22690cce2de83a88627177418941198b2e046c08c81eb01460cca1d4c5dd07ce1434189c1cf0f8507463c3838d270602b4a1387c103a20c4a15ec6190aa50466003849902360af4051c0210146469c82983cb060e046215ec2bd07510cce345833287531a2c2cb833389960ca664e834116b10af62cb868b05f61a0c08d86190aa61dc415e84110aaa105c2b38e1118fa379c7f08f3518010af608d927f0b2e1a0c08d86190aa61a2c26581df1aa60fd417d8c5d0ee2238c48888bf1092357461a8c9d178634ac684819927e205ec0be85cb2652352a0f9c5e103e50a0e3d190511d2e1034750412386ee0ca208dc0070236048c2658d0e8247046c2cb868b099634da08dc283043a0af414181230b2e1a0c63483c103ce1754265818500aa046c193922f0216054c67c837318490af6141821d0506048c2cb85d50d0631a497287b30dd6508c80683b107823f9c19083270eda042c0298453057a0ea41f5833318710ea602a8771122e054c44e910d098d0cce1f5837b178d048e19981e70506087419982830b2e1e4c3418c6925ca1bac26080210d06046c19083270b1e048c0ac8fed11d50cce341859705060c5c34583a906650ec63418c69064e014c92143a98d9e3e3497243338d160a0c2cb84cb066630d41bd8bc28667158434585970d06087463483c11fce0c9c28a82fb8f561e9c6ca42838f320a0c17d84cb19190bee17d828309960d040ef8b4885f7165c14185d509961a0c2a18c8d00aa174410685a5078231a2141c5970d160a0c1fa82fb183e0dcca388caa85f70fd40f3853485070ccc00485970d16307c36a83a90f0e1864265877100421a0c1418213043e16a49eb8ce3073206f417d8caa8507079c141433387521a2c2cb84cb0b9d0a0e3418c6925ca1bac80694230d9e0f043c3861909961e4c01081852a6e09e418a83b10ede013c266923d06a2077c199858f05050ea6345859709961a0c1d445e3aa6e0f4a2edc12d00011766238914c87531e1c30c87710752002460f87a70daa16a491e93d7099e338c0de8cd921f632ac378857e875318641d4820d25ca1b3c2ec43a98b520ea43d38d5c8bb34b94375834116b207ac6ae8d2b0baf354c3d383048bab17546e486d5189d175636886d91899174602a87710f6221045db8115278e144a2e7c34103be2d621d4c3a90ebe357461a8bc30daa144a2d4c3c1078655f4695454387462e3c1bb8ba687eb0fd42a1837b17610ea61d48bc28b4f045400045a58636054a2d1c75709d50b6e1bc82da8b2f008423d459386f60ddc5d2457f86e6098491e875b24b1158e8d481e902da11ca199c7ab0f4e30fa16ec7690bba0b7419940eb879255f2070c0e101d514fe67290e50e2610f2298c61925820eb4a03439d8a7e14c21c0c39d0701154e1e6957c8a8315043428b50814708740514543862e0ddc1fa44db89b614ca2a0ccef0d1232f229fc6d10db2320229ecc1b06e60dec6538185175914de1bb837106f230f40c28b9a8a6b0ddc1b883f5030a3102299c21f042600d2051c0210d0618fc051861d0c3e0462298ce2b0daa320a1dcc56707710a6615d8298846b006c1e885170d0652a4010863b0ed21d8c11a414f89aa15c40a7452f85ea416492e800323a114b62ae854b1bb114965f98bea8a472e3c36d8bd28a3b15846fe451ba7420a8228bc0210d06190c31e83d108fd14560858152814f5354053800325cd0f76010868329520f341ee863b0c3e0aea020c57500810c9630e8324896f12f425b80ce8a270de408a8238830f13740c3420984121b22288c4d70b6e0af615e80f90b61143ea46917d2b01143626b876e824f) (ReplayFast.packedGroup 6 0x267a361cde71bc23e246ed46c1852e484a35fc7a90f562d8235ec4471fb51aee26e938a8d7340bc50e41538ab6054a35acdf71bf653bc700464f8ad2193a358cdf71c060f5c6d543ff9f160ffa34bc7630d8d0ebe36586c50e2a484a166c53f075e43920c3d391030d0ab66368dd7011e2fc20e2c23d038a0b3209cc3370d2e04e43b182ac8d5f1eac3d38d968d573e8482f87c08d43162c0a1411d84e6400c08e469d803e007438a871304e610f4365468d8db61b646f746498c9235da33fd3850096002c04b846d01764c3a21dc7a90f5619fc02a805f1aed052e3db952d0d89022621e95470d19021e0448087029610ec01a43498692033a162c40520aa236a09cc6dd0e0604bc39d94a1006604e2063c7030f120b1406346978e06031e06387be8d2b1e1c34a420b8c36082c33046958c4247e44f686788cfb475488086c48cb30cf412584bf0e85189e582814c831752740c5932888ef11dc9c4847487ff52841294255847a09521fcce050cb23612062c627018a19f21d5c059049e0c6618c93ef07f23dac1ff8f6286330eac18c8f6708023d821fcc40b07f23dc21b7d18106dd1a4e6fd817d17e1197637091450cba1b12337cf810cdd1a462c38a6f0b1d1a3e9ee82388d1b1c4c3e246859aae448461846818f121c4ca33467f8f521eac6c7467d886a451233dcbed06f6319a016c02d1fda469a33ac4ab1a55146e1308bd0882f146c7fc441387fa3d1a208d37d0062110a1dfc413077e107420884171d3519b63368e8a8ce347548ac8a588b673c1c78583fd1e1d165673e8e7e883316542d98f0888270efc20c841308163aaa20cce9f08323daa1dfc3bf0ce210342078eac8ce33aa420a8f7a8cdf37346d084a91b8519b6797840f1e4d19ae7ef921914b1199e31c87b48ccb413c31983fa8cc306ec22990e48cbf3f7c32f8a588cbb0b2413940898d8e1b24044814a8cb71c3467243bf9eda3d9c20d8e9c814f497c0534321a4320efa183c16f1ff108764a98c6e805b0874190876722ae00b450481be805b0874190830722ae0e7c01681cc87ef3a4c74a83f71d2103fe3b980fe807700ec01c8000856b3aa40b18e8685070a0c15a41cd839a0e8232cc26118d919562528dee8ca3129c1e193068c9f12aca8c464d894e19321a6c3c3069919361e183d706990ee66e083b91b5101b63d386d100d9038e07193008c9335d42e68d7881c718cc1e685c30dd63d3c9c2804d002e55e404b80bb01c6111480b460189ae18041d785b080db01b47fc46478ef615447fc42cd859a1f0208fc633260245dc08b811f08fd18fe30c83098d3655f205ac4dd0f1202d2172c5b905c9088611083088c4b0bb413286a526b9183e10d8014873318641cc43098dd60c843b58309060e19041e483cf0069152e2a585610aaa332a2a5ccb30a9632c2305cdd10aa2373a25dc4bb1996154466646098f0e014c3b74605879a10b2300c4d7292e4ca22fdcb230aaa2c822fbc58f228d17ce003821b0dda0a7a2f4c10f031255322f0c4ab0809174637980ae889317c422445cf8d4a20c214fc29f054a3e2c6224431857e4262192c619064907ce075843080a71d9c029414f829e07ca2c9c3730b250f7637583dc857f1e2415f45c18f4e002212bc25708f50a6e018829a81d7187407542b189b20ac211fc7ab047d127e3d392588457157411540d981b21b1a0bfc7a902fd020e352808288cb5114232406d8e8a01b20c1c49f0305150636886b0853b032414e40258da200920bbc5b902ed1496371910e86c30d8462844798db6500a226d44508f1008e3be8022875b1a6c15e4361988e0d842b38c64864f14942ae855117d10c4e1ba8b8a842f186410b41598d3631a20a0c6eb0c7904ae3b2814080a71db41898154805b1a6c30c821d28924b9437580530cfa54a41938a35005a0eb49b181e90e2e1212029c69b29b21864a248787234e414c504948100a611340ac83cb0a8204aa2d4c2f524ba1c14945839308521d021dcc793077116962f784508b2f1e4c2a2833f1cee09da2bfc6231ff115ae0b684508a831e1c0df8677072a0e4c38b853583c6033a297c21b05d2097228ed1790bde11ca256c38d0959146e28d8bcf06e62e7a28dc37506f6310228ac7a7034114163d587a71a0d0e663c3839888a31e24228411982322e241b98ba486d30da42ae856b16990f9e28283e71a6114162ae85511a5d131e1bc93ac897715742a58cd488d3124c71643eba54e09521f3c54b1a79084600e821129a50ec6496825a874f2dbc7ab90ba82df1de40b7436996a61594698433389a249ba165c2f504ba096c98c82cb07410b7616e837306e2302a16ecc2306ee322a0c3c18709ba31249ff4299a51e2d2a08cc37b06ea3032001c5050742000c3a140a38146046409a811901461a2c34484cb1ab1046608c8683250108d6a28846883c31eac3d38d9282df1dec69f4119814604641b481348233028c1d386890d16028c2658d5902324fdc0b780a30232078437285bd046a1a0ca548689099600849f583fb05320d045aa41e18d12046405181e10d061b94a54868909961dc40108bbf1a9e355c61894a327d61e9c36a8913068200d44458b55022e0f7469384a5011e3cd422a83c1084a10b46a3411985ba0464199432d828a0c9208dc5b502350b7e28d829e85bb028c265868b0d12)) (q (ReplayFast.packedGroup 6 0x10c04380248087010c012c7712af623c43d387710f9a23740128d132762345a012c555094e009469f40878a8607ac2b685fa80870dec0f58b2c80734ff40044011807234ac01c803d0e7200443cd92750eee06f46ae8bc31ab230d468486ab0d36056404782611d9a3b8a008c02d00720fd401e8c5d0e72010c2db8011024a240445289030ee20c1cabd875705f601547158e170912172c81e404392061dc471188e28073021c01687390072010c3cd936d0ef634846938c8f14260d040b684511695010e01e8c5d005a1dc4481804317c62ea45c887a728c1010e481803d18ba00b43b8818f008616dc008812502de1dc402188e31bd61e9c02a8de51af6404c2e58488808750fc4714039810e00f4016873900860044092816f0f36240c48480390faa31743b8827324da2f02008c4d70b6e498c30c869b0f0e0564008850d07960f440e781050882189c09d4039808600f4016873918ba240c3b88deb12121f54092816f00723fe4abd8055094e1cb41688b6f1a0d010e043803d18ba1ce43b8809b0f361d343a88777037a0c4c4718711008635445de81271a05026e043803d005a1ce43b88909121624143ea88c501361e1c230820b17f22e645d5837709dd082e70f89050ee2082c118821d86f2306204dc9090faa021c01e802d0e721dc410e809b04e709cc2a183770a6e0f643798b9c813724243ea890509de026c151427380122eac5d385e11759087601e802d0e723174105837b06f200e43bc8c1a8417241448187712af613bc6a4403992121f5448188d90a86087401c4087810e00b464e834103d62d620f0d3af084a352a043c03d010e02460e8808d04fd021e334803d18ba00b439c816f0f36240c48488d9119a1f54043820b0122078410e827306ee2e545cd8023173909ce0048e61175908761bd83790012398460d420b82de14547fc40878cd205bc3cd890910ea021c7fc8091007207865dc818f86f60de4608409187462eda01cc79b12121f5443a8903110a017c25384210e5a116401c82af051202441bc8009080a306a04dcbfb0de62ff2043c7a90f561e9c02a8087015a07846bd94851b0d021e7108ddf290a383201ec087005a186c01e81bb0136508c806818f0f12179c35d94270629063e2e494f08137063c04d41258b6e0b3c2f38488813706ec1e883cb007a135430d8efb0f122de41ea83e8810f00b401e866903764034a11861b28da198418a86ba807b1e4c01e80870c5a07ac13b4087807a1a747c2403da6821a6c36f81bb007a026ca11900d0416296467280870872012409283fe8417554c3c981bb007a026c9a0869b28460b8406d84c10b0a40340b786df0c3619f41e0802d0e721bc438a87130f36240c44d8125062a09cc10580490296094c16885d30d0a13c44a9821c824b0e345b781251eae0bcc21789868297174402a40db83d61a8204dc18f007902260ed81e90e6100f636f81bb007a198480687b50b923d5c3018195287100f60dd82cd26821a6c1e095530dbe00b439c83cb23be1ed427c84f7007a0e345b7808905e63d5c3988a58807b05bc3cd8903115a0a5c12f86df0c3655240a580db007a105c52c84230d9a0d6c2c9809a882f1bc43dc94d10a4500f60b7879b120610ec52c87c508460df420b803c81b713043d487ab1cba036c6c5403d915a212c0b7877111c600f432486c2887705bc37887b908760e8416886fe8ba338c472a84031cb9105e1bc811886b72f7c5ee8f8917c1026e3cd89050ee21b6c20b809b11d22fe2151c0af09de2fe201ec84b0ee200f447182a30ba205f41ad46ff82de1e6c2e989030ba222b43a086fe8a4710ec3cd8903121222b443a85230ba71e6c48487d50e56105a291c5d10a461d0460085d3094a2f922e9cbf5180a3dfc5ec40d984da0362292c43701a2003c13580350602464c58081050ba502c62708748809f149402780b08e931e246ce938a8c931b5c3249117191d19266b18d790c92404a10ec21d1bb50fa63b687670c361b7c1f4853f087a0334aa447358ac2015234ec6df23bd13c636c84f112a62e5408a8c148b47168c471421d8d0a1b6c10e46618dbe06ec30d9423201a1cd438a869d04e6198214ac42305291d0636c86d705462e4462a94ef18b11cfea088c330db2357239cc6832682028a39bc5b50b591cd66728a5904e6033495545d18ba230ec36b8c408e670f0c8124279823a09e2398cefb0e411cbe05b943a8d9347548ac86c88e4f15d48d5472584764a922a3cd911b0a151c6c447218e2a1c4c06741878f12546c2f381868e3f112423e471984c24484941849e8e2322fc47884608e1f34dc2308d1e8a831bcc21285408d0b1a146ea86db18d51a1636c86d718a5174636d86d91af909ee36e9238840f081c13d43e1872652f2189c3e106e60c4a2aec77111c6240c47880a30ba2157405992750ea61a122e8cd1f1a6a174469946ad9a0e340c67d85d11a090d760be835d0d5a466a383c35d23361c1612f87018846439237fcc350db634aa304c4d702361822098c6f302611be637c8de888bf117c0dd46059a861df46ad40e38c0a038a37ec5bd1e9d1bee638808f1bb91be62a38ddc8def300c5f8854717ed1b9e34182ab01451b365cc8b951f122e5a24bc0c901960e5424b468d8d1a318436b8c8885471eb43d78c7318ee0a8c62b41318262) (q (ReplayFast.packedGroup 6 0x88c292440b8b9a22f2203c7a90921100e1eb873287ff399c7fc404d812e006c02681f287eb093c32043b7a3d654c41f883b70b55034e3d485cd01a50fa661086d919ed0b163cd89090faa0b121efc7b508be010a1eac617093d0f1e02693ce87031a941c082f5239a10a48e840178c36005c34d8552802f010400b42bb823e010a0ebcce50011005e30d83cd0b86047c6f9821f07f6005c0eb82ba80471a1c01143a38a9e090a030c061068a136cab7439b8c36034208ec53f03fe04721c7cc07022a38121bac17b07bd0d7697b93f886b731b408a8ba086ab42ec1d0424980d6092219bcba1021a2cda196c5b30b290ac603582b0864313cc4ad4313870632b41bc8bd086170c2c610837319590c2e1bb83711885008e01185e085f70134005402391de008a17bcceb2442334a178cf431e8a100c1fb42e78cde38a432a8dcc84f714b430541d7878e4c6c21a832081571c0c13d80ab0f7e075c25b42cf8f121a0424242c38f1214743df42c180d215e2159c5eb0e2e4a22157c7ab06e2238a151c2e91616087214fc6e10e4255ca144c793198109ce386869484bb07b423e416d871a05b212cc6810bb109560188194847f0bf4684421d8d021142107c5cb206904e634181390145082e36e869f09890816016832883c30d042ac8c92816302c40a841d185e60b8c9a180ce839f0f34332406189b20182069c6d701a50636250818c837316dc16741a786f2069a0d6c375047d064630c832c831f067417b4139866e04bc38186dd05e20b9c17c873b09020e543e0905d0ece101c2f69007027105b61369561130d050e46c86b2827750a4004412781d2522a092d57f2535046e2b083c301cd04661ec94570de24b5a082c4d50aea0e6a073c77101b6240c3cd874d2839036e44d85a281371eac3d38d82812304b43d38b251c85010e021801107221e3c34d823702b20964a43853080a752041c7404380a6010c00883910f164d2416182f52ab1020e08c859306f20d52024c25d294e0124321406f8bce4732029d58f0021010e0088efb0669004602186ed0022001c17481df053d010e008802d0e7201bc041804327ee02440c282dd0a0a41e402983410136141483c808d0ee21f344898ff90faa23143bb8753037e0df406d84611a5233ec8908c2681b7357461a91211a11026e0ef8b5280a7014c64e404380de1e4c660877100de00440418185005a0b7428290790086244c46287cd0faa1ce40468ff90eee1d4c3bc81bf06fa026c387822b078205646ac855d0d59026e6a88c2f2242340a021c043002102461608f8506823f847e985671691020e008808300221b7c96387b50cc2021e0de81ad11c1020e36f916880df079c008405f8f521eac68040438dca3b8435280a903be0bd48e8808321ae173a01ec3e102da1c7a01cc5e7198d00961c680e680230044376937b044a001c174836e8023004401285cf0d4a1b943eb8ee105ea02a430e808300920f4a012c0110f2600946608025002200e469b85611a3500e6012803d18ba004401687390072017c2a281430085017e2a1837906ee15845c940438086347c2b08d0c80871dc40218055122206846898d0f176e1e7421284d1061631d425840438ee215842aa84a71bf2444437890b51a5d00e6012802d0022152c01e8545041e1e242ef90b5229a1ecc1c9839518be1c6c15f81eb0a7214ec2708150804b00f462e8011005a1ce401c802507ea317468d8d2b1aba175c69b4025804a131c0218bb91a3e34a408a806c8087017c02a8043176d017e02f8bbd17762f041e187a70455017e02187a71a6a04540c440438ee23fe447187510eee1c442898d30804b170401280530a8604641c68043010e017c03740878eee06e467840538ee23fe44718777191e1c4464b402580121704012854302320e349c1817b0086014c037c18f1751014e1ec805f11e21d444568f951929010e00486f10de61f043c3853c804b1dc47fc88e30f6224443bb875311e2214c3ce81bd191e32546468ba3004a324201cc039002200f43c98d1b1a56010c62e8d5d1a6e2f0c61a8d4b0786109498a8c7b275d00e6008803d005a1ce43c980390087014c08d86bb01b500e662e806f098e00e408c81d1071a51b49c1849719e206543cd801b0062240c226889b11b2097c01581eb0cf6337c5d68951008501be04380911ff201bc3a88d1f0a262ee2048c7a90e9a1d5c3d38df9040a2ff2037c7711ff21f340d0874f0ea21ddc03788dd1f5210942e593b8810f1dc42e080091ff2238c3d889110eee1d4c03788f110a61e740de8c91191e32345d1802587b20d74645401180221a943728c2905ea02a49f582548023004401280871aa6159c68d4087805a00940088545007a021c69583f518ba388c3b887cd111235745e18c351a36352c0f0808f084a102c22a40878b7a135c8e382b323ae12e4a1086010a2206440f581288087010c1bc83771631010e594837b16350096008803d18ba00b401280870122010c69285671a1902460928f84810f150c2b3808717320ddc5d5408786f6087201cc00906f200e2021c0430f4e1dc43e6888911ba021c2128a9b012205641e088e928ae115c625808f17ad02466a785671a2d021e6a285671a25010e6a885671a3100960088545007a317401681430cd202440128d210aaa3432012c6690342) (ReplayFast.packedGroup 6 0xffc345813916b102ce02480bf01662d5c30d93410aa62d2c36d821b165502ce05f86d50da22cac0538b58813b02fc01680b31671012600880bf00922d6c0168b39013a02ce1bc8377163a0254595409d8b1e2d6c5a68b531692156c091846505ea02cc0518689013902ce5958b5b1cce02cc36a812f16ad02ce059822b0ef20f049f48b5482472d345a98b490ab61dcc5ac84ab0d163dec73384c1002a2cac36c80b30eee015a024d443002302fc0088049259e2d6a07bc0bf07090126016879303ce02fc008804912722c741bc823300862d2c10d93b7251e2cac36d81230cd22d3c163877b0aaa03dc19485a903b1048e58e812d0b4e2d3204ec20b16a9012607c8011809251e405f8011147e07b404e8077003607cc0249479005a00440f6804524f2079c8768071044602fc0f0808f050e30da04ec011009251e401681ed03ce14bc11980bf186e088c04e81e1011e01c40919279029e058c0b490f91cd5078605f8d2c824702fc03892790ae2053c87c8e7302be3b4a038c30d0bb500460249479005a07b40f38223017e0d044e98c8d0ada00442978c0b04660274647808f00e21a24051868b1932082c1944071805a01240f38e751de605942b885da802301dc19e801b03e60042024c02d03c201240f392cf044602fc6a18c9f00e2001c15e8c37017e34b424c812b0c12342c6af81231a9901c60f3812d017e07849678c9f017e078496781e70446350c69c8353021a34742c58f1d1c86133c1bc80bf060a08cc6b080711a59078602481e7259e088c05f834103c20d4c0168cf1192604b464884d9000e050450e88a1121608f4646858b26d23c740fa8328847b302c64793b707690786016834103ce02fc02492cf0446078467889d3000e050415e8c0b191e4edc646837b0db6023c07b847b065103de3458e3f1ff101260f392cf044602fc01680f702de0d040f08c991926012464885bd087609248e98c8d18161a241eb837b1cae076490b832883b308f42504049805a02fc07b8341192632640f381e1259e088c2748a1d1142242c9b6832909420bd437283030cb2012207bc02d03ce4b3c11180bf193e043407b812d017e0d4c6a1836f1a3a162c1eb81d91e2103de0f392cf044600b405f8c9f021a350c1b785bd1a3a09241eb80f71e261a1c6b082f50596528c8e884bf00ed03de967836f017e350c68e83d70aae079c2de802d049203dc1f884fd07e6184414143f383da01121f8cf2902be3fb4751423d8dca1962111c0bf178a0d040168ba283b302fca3b844b2aaa0fcc1f89219019a032c0198157047a0174111815f03b2103473d44d9821e043464844c7915e2134383412b8e1a0f840328787025512e600a84b8801f086c00744c5849a2dba25dc0bf193912e610d804282530f04006d143001903e605f8b388097012c07c81af02510ade17a82b689631a8c1cbc79f0f4a1d8c3c185530b0d04ae36f865b072e559c4f695490a5604aa250c0bf0595127e5fb83d717b511ae05f8d3087b71a9405441d5a93a0754a2685ac83a7474412581d285ef12ec17b43ad8942033a153c58f0b8a0f6a07ec12d025203f428041f381d614cc0f942698ac2124200acfad054e001c00a87630c3608941d68269095910562a492d4875b187c30d8225293646a200ac21b0dda005417483ac87bb4d1c67b43ad8f6a11ac15240e981d20b2a1b7c0bf1ab50d7612f87010b350d2624d846e86731dd4157426d80b20102111c66d04463a143258e8c8447106c20a8f24834f12bc1a440d986b6308202ac35d25ee2eca020c04f017e415c06c82c7008209b4021821b184a3434109821f041a01540ef8bb680ab015436b83770eea244c407808f141e07ac0d389611a2a042c68784a904860fec7268f34826b001c112828705d2086c113836e80db036482b81eb058d010682b80d9058e02fc027804104da283c6879155176e0de408a81350eee1e5c3bc87952a7e01b468b8d190ac606f434d8272826b010405f80d904da343c8aa8bb7022a0de482b82c7075a010405f80d904da343c8aa8bb7022a283c82b82c7009e1b643688c251a32001c0f58223026a330419c8d12875b1dd405f8055122e408444e83ad0f321ce41069366875b015405981eb1a2909b682b826c80831bac016905701b20b1c05f8633023e0f7402081df075a018400b821b0a8a17542a18d1d017e015418342c7817e0b1c136c0bf1a39036601680bf1919013e05f8d1a801f1bb430d888704da06ec06c800f009d119604a82a681531b941c682f520b20adc9f580a9025e09d4232409585d2086c04a4491817e3442001c0030f69050630c869b0282010a193c3270ded0da624883691a72157c6aa42018df2375a0fec1fd0401057637293a4828f10640ae8146870b0ba42f94223870a0f241114497817e3552248c36916b512067f092df231d037607480dd08dd118630395170e6d117e397945288af1cbc7e0444b87e60fc405d844a849309241f8443b80860f34aaf4439a602010a21ac4a121a908de3ba943c8183564c58b40bf817e1e3c19a82370d364b0406089e3072247340378ff70ec1030611b878f0d3640dc96040bf866a3bec06080bf26920e4492e871a885f12ac45e42158dda187c10a864081bf037c16f44298da2144a04ac0950085108612f802a882f1e9c8e442238c36))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc0e386d906ee08ac51f8775033a004c24b85690956193c8ff8d0b0f4e02746af401382b6021c1a080f7038e02fc32280ad1a9a024c685817d01c2004c1ac877703860922049c0bf010e0d040568d4d021a06740ad800b045603dc3528a3f28da0e345b78f57013a350c11981ed05c609340538d5f057242b41eb81e1030610940788f0c802702fc1a080ad1a9a06740ad822b0eea0d1c17e817d01c206641ac91b11abe0df412f8013012503860868851101e4102049c0bf015a35343d4800b147e1914341914d1a860f5c26986570c2e357c33580ad03da077439081971e6d021e0ad800b017e1a6c64c8c8d02b6002c35380e1040602fc0498ba302b6002c34180870ada03dc3528c0b09760dec36c936d120608f464885bd20da421c02140e182b6002c3418569012a021c3bc86a50f3612ec48588c5056902560ad86a70015024e0ad800b0d4e02fc0ad800b0d06021c04a86a50d36323425d8c990ada4db448487d522aa323c02184a707b2093410984050de22dbc1d0900303ad00ce06f86e31df60b3c1778033012608641524033817e037c07081010dc6539c94380330a7d040601681ee806705b406f86e31df64a1ca7380330d02038405f843d006a0cc452c802d09aa1ef43f2810103e105b606f8efb0915038606f86e322d205b206fc2270392037c3c48cc7071a179ca22829d03d2112206fc1c90f12135410386ed0f6a037c17483c481bf15d41d486ed01be0bbc07084810e4d037e1d480de84ab113412a836a83930ea4334878909aa06f410386ed039242ec06f403380661b8c314826b06410bc617883f7081e104a190c6c7065e1b2a18cc32b09750c162f3850f29b90c0e6f68fad19090bd63d587a91bf600e46c242c5866e30820e5c1cb07590ad62b494f8856755dc26c8bbb02222e8a134c4d5246a46aa0fbc1810a9208aa028c1f703d60142036c06d04d20acc036c55500da07da159c0bf1a5d0a2e05f83e683ef02fc7c24051867e07dc2a2828b0b7a079c0088637005a01441d242b1856219fa0f9c3730f5607ca07ec6d900ad02c62ef81c926d602c429d405180a203f2157c3c304550a9e05f8b4681fb03f4284428b868a010a141c0bf1a8109de34385e080c318cc030424982de181211ec5650bd1036e3b980da831b079c0c6422f8da65172115c0bf0082283c0014075859601d40ed84668417185c231420585d2089410d951e835f1b4c933412b8e1a1e1c9a5812a82ef135c2168f9b02ee06bc5974203817e325a0fac77506ee07ce36c891283e31e2449e81efaafe0fb20ecc069040610d20eac1db03d2138a0e6c0bf1a05055637d8bf6815b49cc2ee85b5015a07340f381dd08e207b411783e3019e49f43e187c50e2a1d940aa91752a2e00c421f81d50c26079c0f580e30b1507560e685dd03ce16d405681dd07c649cc23887c503da033c38a87c30eca0554a8b8031087e006c8ba87770e1649f48e6822f03d6075413f86111f22275c22e827700ee00145ac8b5b03422d5437382c4839b0acc06580bb019a17748e680ad0b6a079c1f1848f09360b0430987c50eca11843da839f005e006c7e681cd0c6a0ec20e3c0bf186d06d60868c02817b02f41909526836302fc5ad418ba2ee010a0b4c0bf0409059624e920882c7135c2d6842d27c24e020afc6d70ca105462608e3a829f1dfc3c4858a828f18dc008412f8d4a04ba09cd26914d20f0c248412f83d60042091c0bf0119035e30e86408167086c00380bf0c49000e37286a505ea000a053c1dd073e51ac0e8409d817e2dbc1c68f5705e607441aa872128d5021e01680bf193d01760c2808729e1012605f8b831fa600b45a0400b802202fc024800b00ba4b3c6aa405d817e0d040168c96808b0a2c18e403b81863532005c02d0015009e05f87a90f56353468591a30379002e967800b0022009c37282f50e8603b4a4540278092002c0538011017e130402085690076009c022805d013a05942158ea880bb02fca4e80110b1a163c0f884f9026a0f4402e81b5038e07ba02ec0bf002202e405b82f303c605440809571042e0ec2022c011017e0aac02e804521da0efc14185270b1901160228f671dde113c7bb4045802202fc2c68527050602cc1d9804481670a9c7e7405da7220c642c6858f0a3e14a40c58410804f010400884c10092029c01390ed08560aac7f6814727220c642c6858f09aa0aac2168507028e1ecc8558442804f00442608049014e14bc02e810b004e07c404e402780820044260804905560a0c9c881b1004d029e05f8c8f068234b204ec0bf1e3205ac7f68f2d02be0ad201dc4a50ce9002e0248011017e03ac8aa800b20da170c0968041072e163c660822309b200ec78e8ff326ca0fbc78c84011e2100ee37582bd25ca04b426c858f1e3a3fcc86993651d02106c78c400b8dd6012400880bf0962029c111905905ea4f0c3a184bd001601dca3a82cb0ce6191415e93e9025a0da426c869108b63c447408f1d1e0a3c5c01d80d680934b3c01680bf16b62ce45a4809d169e00445a987710166012409182af090e2d1a091c5671206410c5aa82bd0f1a2d2c09180a30d16082c5ac4123927211ec3888b58813b02fc0918b570f4e4b3c5ad80a300222d4c059809d0c8d048e05f801116a64b3c5ad85510ef6142c05980490c36154c5a4858d013a) (ReplayFast.packedGroup 6 0x72470281f31166222c13e8abf0c361b7c1d7842303be2fc423c8dd7086e087435a41c9957e04dc890836f06fa1e1c0ea87c0838f2afc1c08d388387004c5bb41ab80720b920c6d1a9050e089400a838d048a0632039c04f0baa01ca001c00320f5068e424879d02fa0d748d84193822a0d0c18e418d842a06eca4d418386f22f120bbc2331a5905b636a82fd0e31059e05f8d4a82b31edc36241418bd652dc3e241398f8a1b7c0c9410f8efe00b418591a300a901b6051806d1ff1040636b84a922221bc410787c481e3004c0d840a7812a06c204fc12f1bd902760cb819500360952040c125087d01fe0f9888b137d01f60ac836e80f705f4886889d098d01e625486d703764d041e0868311d20a54888402b815a151456380b5266602fca4e402799922ecc0478c20800702fc01380031471009e03c802b004e01f405f8a21005a004c49b807b0e720aec3cd8a0d0ac2285a03dc02d13a21ea4013877100f601fc106821b13321b641bb91a080fb03c43bb807d017e06f4503407d817e0a4442888b30ea201e403e80810b36288203cc0bf000628e4013802b00f216749b680510072027203cc09d0072027401680ad014e009c0a0821300f2087c18086190d36001c3c981ab0c5a1614818808100f63da493b809f1dd903c605f802d13a1027605f802d13a202fc001802700fa01fc51c8a07097202744cc400380f2000a015c02b01e202fc51c824707b503c648180bf005a0402015c903017e03c4015802d23a6043c007810182022742087c8ad110a020403d813915ca02b42dc810e827301f4040919b0b36134c559803315a1043e57a89bf152904064258291140d00ae46c808100fe1b4435b802b159a1d742ce86f1109601f403f87870f820df41c6835f140d03c648180f111b22b34378807f0056167404086d10d6e1d7430a8027020200b4087820d03162664016884b101601f403d91550f0e1f041be838d06ae292c4ea828112e1043e415899900f601fc149837b06ee45544b44101804e010c106802d11b22b34378807f00561674425810113261e1c14887c1071a2672080c8d9159a1b44442882b010201ec03f828f05261c8c1bb845513bd03c651980f11386240c456807d010204044db919b135a043c89a89a6821f020403e8903115a466c4d68885161a477c4dd41019206221406189a7161a26144dd40f1820200b407841018db2240c415807b00fe0ddc149820d0202043c09c882b0db201fc03d83770526083402180268273240c41586d900fe01ec1bb8293041a10dc370802712121f54481877100fa020430d87390c820e6c1e786f10e52128c98288e3253a392a088c77111c61cd406d410f804e1b7c30d87390316190455383c114d615840734101804e240c3b8923a81e31b6448188851056020403d807f105203c4106829306f625a487f8203137e450c4ef40f18c36240c456802700fa0204021818b13ca466c06189e881c317347c484d30efa0f5c2a793ca814f06aca73409d8db246ea049d29b017e55fa013c027005a029c01380931f8a00b42c1854501c2027441480f912d21ed408785b514ae27a204ec09d1f8a00b42bb85830a8a03c47cc8111020103c603e807b12c624bc07889b2822306ac4c2811112564e3c4a7411180fa01ec0888a57027225fc45188110501040603e807b12f2250c54380f18d720a02070c02701263f142c1857d005a038204ecfc5005a15f42c1809d01c3004c4a4409d9f8a15142c18577005a027404a892b014f06ac87f409d86f60274406889d014e045427684cf00262532053c0f9143a279a04ec07d00f60a040d2810f01f1024e0498317035602744c7802700fa020403d87b5130a16f45768abd233622ac140409d83ce009e03e808100f6009c053809d15da02544af80e1157a466c45a8811005a280414081df131d038601380a7013a02544af8aed00fa020403d927f140206ac8b4898f06f2068c25a880909a61e744248ad90b320a443c485cb284e298204ec02d1f8a151403e80e101e2027400989490ae6253411584d30b9a2fbc45788a7207a4d3a04ec1ab1f8a151452b809d01f2043c4b481011f56277a080cfc50a8a020403e90270786276a04ec08100fa466c45a8853115e22747e28545204e295c6d78115052224ec4958167013903c60708013129d03867e2807900fa01ec2bd858101c227a45618a6b154e120c5288291109a214444e880f25d20a04545915512fd03867e285810af603c403c857b1f8a160407088b510a60a44241810081e3038445788a713ce276c07889e48203038445788a71496293c52180f18b9a10549a740e180fa02048cd8f891545029e0138afd15ba029c56484d300f201f4040802d0b36080c45a88530522120c0e640a79f8a151401685730af6080c23589550222295a04ec2af128502560168012812700b45004087879a05da013c07d00f600b404390571402024c530829110a2203c013898f050206aca738abc812700b41c6816100722b64049898f23462abc0c687c08127280403e807b0356539c55e8115271a0a02043c079066a289a013c02d03564b1a009c0950026021c1a0815b00161a6c1b74013812a021c1a0877502b603dc11581c706ee004c111802722aa07840f384970ad23b7202ec1e700b9004e05f80870682056c00586a51ac2)) (q (ReplayFast.packedGroup 6 0x1748ef80c70086087c109805d03d61e243c581dd02ae079c3b1800d005a0f4c096863b098a02340cb94ad0069031e119805c80df07b40ee85bf088e1af4034861280db485c595405d80da1b7c037805d07261ee452c8ce524260f7a02ec06f00da1d8c006805d00861b0416680c680bb01b43b1805d018f031c1d0405d8ec601b407287890f0e19ac03780c500ba00b404180ef1df61e2c3b38765001a1e4c1e685850c5a032c05b81e901da065c0ab812d02960422065c7930f121d8c03683cd0c5a161407287870cd601bc062805d005a020c0778efb0ece1d9400680cb1faa13243e2814b0e2a02241dd90d9025a042608485330e72058a065c0cb053d039677d800d01ca03dc1e780770112076c14f928481ef1b7c1fa82aa818f1b7c155824d0c8101be0368efb01de1d9c80387890e4a2964389803880bb01748aa804300da1b7c3b1800d075e1b0429f8ce521561ee412683a080db1ddc051878900a21e6c481806f0f1600343b8802d286201b48aa805d20f2031a036c00d0f161b94036808d01371a9403a800a80df1e2402880a30f161e1c3bb8767001a1dc4016809b00de0d94311879b120602d48aa8c5d018f0b7447140b58c4601440518083018d026e051878b0f0e1e243b1800d005a010c0c5915500da020c088406f852e46ba036d38316de06f417187671eae4f4c1b2404b805a049422240399eae12bc5b7400d809602b43c9800d0b0a0034037803921f612cc1ca809b00da16e48aa82d70c320b62036c06d0085026e3c4951b1d1e0c141c384310d7501b63c4802d024a126c21f894706ce1b7c38686bb0d9207f4a6e400d805a0034037803921f602d42f3850f00da010c4a381fd0d7501b68aa81aa805700b4028809b00d90036006802b0d0603dc963804b005a12e434d86a513e2010c1268b6f010602fc088c0510136031e39f830681371eac3d3809b05d60622061c79b12061cfc7fc81110135003600680c300850036077802b015a18dc00684c10d36093c335826c805702b4025828b01ee00ac02581270146031c2dc8fc7030d031e09387390dce18c405180f70056012c25c80c70271049e07b802b0096049c25c81878c364d0406383af086e05d69a0861b02733da41d74127897203dc093838d0f6a4e0c2d089870f8a4dbca2c4127805603dc963804b017e0234733807500db1cfc036407588f601d48d940f780561b7c05180510dd6010c31a80bf1cce1bb43d986cf0096077c036838d02c2099c5b7814103a101b6016808300da02863b8802d0e9e1ddc3bd8cf1050633fc0b68c2a8057012c016802b0b7651f419a812700564b1c31c804b0f2616ec05691550dbe02842c4829b045200b40c2947d1c92087c109831507320edc26083ab008100ae02580ad0f26163c07b804b030e00b4096812713e24edc00081750332012c0c7818700561ecc016812d024e132c8e68f1d0b3e18ac1d781388333049c5b7824d0015061e0258186831f02b44a04187805a04ca0bac013053100ae025802d0266012c3c9802b005a04b409387b50c7218d43738f1c82c702fc0098169060e1b645954139805a04b477c8f03027202fc0098b2a827300b405f801316ae09841534133817e0aca048c091014604b478e8f59105a2c9413086d5031e07343238bca824f27c4021404b8096266c021404b8b6e012c33391d6814301bc0c3404b80960aec2db87b50c7210b40ba91d68097498c05687930096455496383350dbe061c2c6404b815a1e4c02585e70b19012e25c809d0b6e02b43c9802d09124ca4093842d02c6012c09980430ade0282093c0ad079a06e42c640e98d4a0994176821b07d5000e0e08002819f15140e7862c81930b7c1089556818f0e340448138817b0f2c06b409d81920f34352809d0ec602f4372863d025e092c09381d2817b1a9404e878b0f0e0b2a04ec6a50dca03bc09780bd017e0274046847b01d205c205ec6e529ce06641ca839101de04bc06380bd08f61b9435280cf01d30be407440cf819e119c234873a8333032409783cd0f86117c15b40bd810a498c9c180bc820f0d4439e87430e1608d2064c6e529ce0322074c0e90e85032609780c701de416438493a70dca4d340648107017e02340b880b70332425415b4107820e1b9482c82b7025e1c2407780c7269a032405e93a7072a08d40ccc4b7202d041e083812f0919041e3b1815c819302741b287670929031e06480cd07261c2c94240ab8dd60014029948128aa078c0d994a508ed02863759392804b00b401281eb038500963c4827d157e02840b880b905f2041c01280ab018d041e050802d19a60ddc13e8e05013a1b546c283f90332213c46e810704ae0dba083ce0503920df40168cd305fa185c1508106839345e449186f128960dba0ccc02d19a60bf455f8171016e02e4154835703320df425985350d25028617a802d19a60ddc99b827d1c0e1b64488884911ae028404e81c903ad02763c48cc727060e3401c8185053a17c40ca93d10139075e702802d19a609f46c283f905fa0d5c09b837d06de45e42598c5f0de237ec3758f9d1bad02862438d8503ae00b470386d919a60ddc0168cd305fa4cdc17a89111092186c36f934101421a0c6d586f103a9075e3c4802d037a07220eac2ff08d5072670380130362334c6c293370db211ac17e89fb11ba) (q (ReplayFast.packedGroup 6 0x401c0ca801b0132007c186807123520014a1a802d00aa0ab40aa854d0d1d007e0568195005e03d48ef8e7721be1f14376945880230e3400583a723520612005c00b0d32002c00881e90033001405340118f0e1c343e0838d255a019431083e103b21212006c1b50405002e002802d001602fc0098011001a00640f482a3011a0b3a00cc6a70361003600586a7002200b400980bf00161a0c002836f036207ac0ef831301de08ac173866b098200640068de91c260f5c1a6846b026a04fc02d8c7e801b00141b7802d002606c40ed81e90e6203bc0f5800b05ce19ac26080bf0dbe186c3638f8b00560044115801f03be0c4c34181e1001a3582015ce4f1cc6194c729401f8eea39441eb8cda801b1b7c08080790436003200cc4c105ce127c5f38c0917ee300c7288e53074500460168013017e00141c68f57037a2dbcac287670efe1e24179900703621c840f587c504762962006d349011a0e4c239820924261a5c160400b801602fc36f93eb05c202240f48a59001a096c171839f00d21f12006c08919ca07ac15593410c3655d436f824b21de05cc5b78175238e1b02002c4b9017e0044119804900220034002805d0062007c05d804b202e0bcc05c802b011a010c3119155005a1bac3c98289007a1efc028804d078203740f481330b1e04b47408f191e0a3c5c78f872300310146016861918be1a6c33c867700a609042908ff702f2002a01ec02d0106028c14487710de21c6c30c830907821cfc07380cb0081007e0248011005601740468043001a00c43119155005a00141618051202e007c1e08289007a0136051808301861de47de839d2839007e00886eb22aa0124006800500620174046802b0586014480b86f10086188c016808301461e4c6f9804d0d36071423787d32802025c00d801f043e4c8432087690bee1694129853905a21514039832d05e20c6c18c93c51ff1014624d804a809b1bac075804d069204f2024c01100560174046804301da502c1614043856e12f40b8402b80ba00c40089155001a02fc02b80490c3a028c37580430c6200ac2e1867f01c5010e016804300a1015e008915500620174024800500a200b40c580e300c2084ca4084f529050146051802a80930174046803100a20014355801122aa00b404186eb0f2604bc04e86a50b0a01d404840438dd6062c08f85c308720f341584031817e00140de80ef1df6186c018818b0082010c2b385610aaa11ac12c8d2e808700c40dd83c10c36062c39c801122aa00b404180ef02560034021816f00920cec25d879b242e240c60991c3182d012604180491786059c11f8d371a12045403d404980be1e6c90b8901184630b45c58c630345010e02180ef002200c4020802d00264554002873901063bec00687930ee2096404486bf02d2012407e8b2a8087186c00886eb006206ec9b886c48063084c00880c51df6010c26d80110dd6186c1d784331df60014018825d000a09e402b8ce48063010c0068011018a01b42738103000a087c13c8ce50f26033c044803080db004402180c51df613842994043802203140958efb0c3600143c9802d0ede0c540fe94810ce246fc0218259059e548c0f4858e8087004400286eb1df64554006827919ca1c5402187bd091a0f1c303806e80af17940f6873080870014008861b005a1dbc18a9481237e1bac00d81fd075e10cc77d879308fa07b406781e9006300c431b800a8063186c00887930b0a04ac8aa802d010603bc002800d0dce03dc05586bf02c50046002800d005a010c02e80bf00221b7c30d83af0646049408e401180ae04bc006805d017e010c002806d02ca079c01881eb0162183400887b480db017405f808d00ae11c4036403198ba00b404180a1006101b602b812f00ba02fc046800d005a453413f8c5d02de079c041803080af02fc0498077013a010c109806d00ba00340468057008600b430e86190c5618c405a81050015015e002802d0086084c02e821f012601dc04683fb0ede0c54a4081fd013a0034311806d01061e4c009804100ae1514028856704d215ac02440578ee2317401688e3117e010c0fe80a31ff2028406380e5282a015c2e581690aea54aa072c74f0ee200b410181cd185e05b46a840c79a56015c6924093801a010c02e86c1000a00b436f861b075e024c29f407780ba00b40368083001a010c10680050ee2028c311807718ba02fc02088e3117e031c37887bf0b9603942358567282a015c6ea40e58146158408d8ff90ea6348c5dc8193191d031e62e8623014600b40418771018e3fe43a78751019608e4a15830f184e34a40b68c8e8197075469b40c78ee20ee42b081d480ef001402e80bf011a1a94372810680db0034021805d0d820014016806d0722077c03b86df0c360ebc092853e80ef0014006805d0c46028c0218213043e01b41c8808d00ee1e4c3b8802d018e032c62e801302d203e402482a7058e0dc44a08056819700b42f1815c818f010c315800a80ef00b48b485c507f618e431785072902520a036c05d000a048c0df405d800a06f2018c0a300a215fa002c0c7008601740f58005002318d4008400580ba07ac3c4878b03ba055c0f681e7018e010c09787770ece1d94006802d043e01dc065803100d6065437e8597200e053c04180e50dce001435f806d02d103960a380428197) (ReplayFast.packedGroup 6 0x102056c4dd0081007e102801e801f02ec00740238c3603da007c0cd0581001e007800702ad003e04d84bb001e01d400f800f00ea026c25d80230dda0074056820311b223c413b822a815b026c0078645015a43fc14e84ac8047026c25d800f00ea1bb406f91df01f2080c011822a81fb12ac1154087813612ec36b80eb002a052a00bc165028609f40a580d506e61eac00b891301fa228402081b7010e03e417b80cf0252254a00bc017266d03f613e814b097603541b987ab040608ac2558cb902fe03e40a7878901f90596115827d028609cc3418787097603541b987ab0406053c99b80fd996e03f20a7c143002f1b8408d80170031050e0a186f1269203420a1c27d029e01d40a584bb01aa0dcc3d5820302864cdc488891307aa212446b88c502ae02942e5822b196e411a0a1c22b0956059488887290e8e050c4784167895203aa0b2c683057a32e20a9c775004e38e2077c4231536055a054c1bb0782054c11540a381460c7204dc6a5015202fc04d40a9848e02a2074d04b0389026e3e5809b01de01d204dc0e9011a1b9404d40e98d5203a2051c2fd0145017e2f38040800b001402f4163800a2b5a02ec00500b9013e002804e804b0014012401f800a007a006c0050019009e002802682c30014162415f800a06c20aec00506050556002815481b3001406c4159800a0f720abc00506dd030600280c0829f0014a47414b800a0fa20a3c00506150506002835a80ab001402a413f800a0c4a09ec005268d04e60028546826b00141734133800a1aba096c0050d19049e00283f8824b00141c14067800a019a091c0051bd9048600293f4823f0014642411d800a2a7a08dc0051405046600289908223001456d410f800a2afa084c005162d041e0028e1a820b00146a14103800a3622080c0051c2503e60028cda81eb00146eb40f1800a34b2076c00518c103ae0028cc881cf00146ee40e5800a37ba071c0051bd103860028be681bb001460140db800a302206bc005174103560028cac81a3001464f40cf800a334a065c00518d9031e0028c88818b001463f40c3800a273205ac0051c5102ce0028d54816300146bf40ab800a310a053c0051b31028e0028d0a814300146c2409f800a298a04ec005186d02660028d60812f00145e84093800a31c2048c005184102260028bb2810700145fb407d800a2f1203dc0051c0d01de1198005016637b203ac005017e357a021c005008501ce37583c901ad01c626b804080df066c020406d885a0102034c5ab00810186994804080bf03641fc948f022a146c1c7405da8261abc18580091842080c656948f1766332401384bb0f9a00dc2548f3311ba08341e0813700f9016e6f1822a80b315d48ae405781fe0354020405380b208aa028c0ad0081013e1018bb3195a53bc66d404d8cbe19aa025c5b90081011e02383e5255d0126343822a808700b40ef80f0808302fc82b80051a9900f600e81bc8077057c1154039800a00b40f580f080631e9c117888b03e900ae285862c803f001c112842106dd0076015800b000a007c3bf801d025e1e2c6b0401f8072007c00e877f0f163e6461b401f8efe00c401c801f190d00c63bf801d00721e1c1b7802d266e1e2c018801f184100c60569435015a353461b8d2d23c6060c01840398efe00b43c58c9f003a02b43bf94350f0e0dbc01693370f160ddc0d08d4d02ee00c6379820b11ae0d2a015c2330039007e00e823323c61d8c3078245050d0076002803b007a00e42c880310efe007401693370f1634e4015801f0986358200fc77f0f0e0dbc30b87a70f121e2c6a184cf0eee1b4400f91a321b6342a01ec03b0efe1e1c1b7801d005a4cdc3c587890ec634e46aa8d431a5a00f46b080432aea0102021c6830c9a3472020c10f0efe1e2c02083c31a39010636b80db045900f63bf878b0f12350c3b1803d02ba07e407783c12826357c20b8952807b1dfc016810f0dd24b1c008831280771dfc3c3836f003a1e243b193db007600f47e88df71c1e377424883c31bc613ac70c889f0dbe03bc44487d51c361b5c3438118807b00ec3bf878706de00743c587771a7235546a68d2d0b9a100c68e403b807608ac3bf878927b61e1c1b7801d0f161d8c01e8d6102ba071c1e084eb113222946aa8d43207a17346a6403d9aaa350c25580231c0a102c712403b8efe1e1c1b7801d0f121b8401d85850cd603bc70d8e27009e38a41eb87630b9a038421181591ee500ee3bf87890f0e007401d846b1bee37ec2e6871d0b0a36ac358866b09563dcc22b8f6e80771dfc3c4878b1a8600543bf801d0f0e0dbc018878927b61614335803d22aa00ec1158c7917fe0f5c36c8e550a2500ee38e803a807b1dfc3c58d5480771734217804080731d8c3b280d10f6e2c02018c77f005a1e2c64f402b8076357a00fcd431abe2f142678428803b1e243bf862c803709ec1004011837a415c1c694450022006c0b084b303d6077c19a800b005a1d9c1b2900724ba00e48d491ef16de1c9406685eb028209d48d781a90f660074920812104a2529a00dc38d002207a40ef81eb1eae002c00d876706ca401c14b8195005e46a413a401b871a511400f4011871a511400880ad03ce07b400d801fa84e1f0414e81ca803700440f39057000a02b4005809f071a51b40f681b11eae00b43b2876706ca)))) (q (q (ReplayFast.packedGroup 6 0x2ec01889bf0002108c08b814d0251009e0168011024a018c3d5803f013612ec0758089011a02ec038808b000e044c0188091004e203c0d2807f02f6108c094408b813600b403185f502ce022a046c02d0136018c07584bb0022049403e408ba3a6009c137818680fb05a425480d32866173426994190e8a01d446f84230dbe230419888a702ae05b428c407982da01240b9406f8f5605941214063807202fc059405980ea10940088261068e00b40a3803f026e06bc7ce81570eb61bc4031403b80924442018c913118a042c0184011802200ea02ac03702ee11e201dc02d0026057c01d81eb039900ee02c802d01aa1dd402a81470162026c05381131116004c0af803b0156077c04b8479084a01ae0058074807700b401d8013030500ee02c802d007e01540a3809b00a2029c05581cd016203540fa888b012e11e42118775118a00dc01d80a100cf02ec038811b00d101663d487a700ea016406694f080b301543d3807504c6004402a80970286026c05380b10f5201440e684a902a10156005801100ea00fc021809b014e00b406a87750f4e04fc023c7cd11ba007a018c4a9133e101c018403f8136002c091403380963f1a018c07101764f8a017c775122e408418e820d015100a602580f708d900863d487a700be01bc03a400d81ea04540704003a03a00bc93c92dd0136130409a800d00d615d401f87270f6602ec1e883cb00064d0431e803300ea052c0c88f7908fe109408e4003806200bc0358727079600fc05d85751fc2003480e927925ba026c09a84c109aa008410d8ecd1de2011c001828d05a9000e80e802f25ba49e404d84c1026a00340358727007e02ec1e883cb00421ecc9f5805900523f84018821b1d9a3bc40238f2f005a015472f863102b6142c7bc800300ea296487282c901f6484a001c0f3025a1ea4213842501c2039407180ed239e0b4c04580032069016629984531df604740bb8f78808f05240a295450a663cf40cf8118804300bc035872700420f2c2ba8533028a011c2f782bf0a75011e228806a806300bc035901d1fc215d4006927925ba026c09a84c1017e3c6c018803304364604000814f00f900ce017806b007e1ecc2ba800d0c7a064428b40319cfe3c640b78f1a801b4074017800d007e0062006d01d005e003431b8046801b02ec2e287b30d064074017927925ba026c09a84c1017a00b4006803100b200cc39381bb050e01d40a5842508323bac047816080b3407401792dd017e03c2019c0310d06003480e802f005a026c96e927900b212ec0338033018d019e09a84c1011e000418d8eda80b30f0480e802f005a02ec3d4927925ba026c09a86d700b2080c3ba8379018a473c168836280b34074017802d0176171493c92dd013604d426080330f5201540a9807900b100c680e802f005a02ec3d485c50f661a0c93c92dd013604d404480e101b603743ba8067078200cc02a80d700f200c403a40678c8206ec62f861500ea15040ab400d805e4b742e29181203a00b43d9809b24f202348d587270c8206ec2a2815f18be01d40ab816b00ce0034098810c82d700bc8d5901d24f24b7404d8135098239fc785817108623c3a046c02f0b8a4b740198ecc80b305dc47440478e4e0062017c047203a02540af857502d654ac26a802f00b20f2c3b393bf017e07a4019849907c20234224416ba03a011c04a815f0aea0c945bc40fb88822de2035d01d003100be0178047817e05aa017c4fb09fe170c2de87b3064a190431d9251013613040178047005a37cc127805300d603ec5bc406b817e4abc18a84de808f02fc26a878d042e52040ff831f062900be2e280bb0f6613fc27d83250c8200bc2de85c301361304928863b09aa00b434d824f049a014c1d0838b0712011c7e1806b1fe6198a023c11703d2011a017c02f0622402c0fd836d2a89062e0ab877d02da40920c4c0170015061e2608e38802f02441a38233002d00de3e680791112083423c8705006d031606280e2830b025c08a80a082cf080c0b384ba8307077c0af417f82ca18b4012836082f305e487f81851f56002a0bccfad002104ee3ce813b08460cc20bbc42500e9053e04e808f01e1050e055808f01610436075810d01c104ee05a8f89020d031679a80c481df01c405d8502815f124c988404f81ee012c32e812900d200bca9e4009809603dc0a1400781a203ac04d84bb000e03543d5813f0112021c027805104061f346f588dd0faa22fc057807101764674004811b239a01a404080ee823702ec03885cb11be15141a78501276a04a2040c7870f7e01a438b8080815f03ac0288203003a046c05780090136007c25d40af80ca02ba08dc0510406026c25d85cb00be0bdc46f40af82ae026c25d87bf0de20124057404f81a203ac00380d5011205f402791d30b7a033c08d800b0011046e04d84bb02361094a1488b111ba2a6c13f8156809f001c06a808902fa034407587ab027e021c488879d009e00cc0a780cf233a04ea068c00701aa1eac09f8089010e1bbc488879d1f8e44d402580cf02fa50dc2e591cd01a105d6056805f008105ce20f822a82e30ff4115416f883a08aa0b6c3d7045505a62a7822a82cb156c115414f8b2217220a5c591088501062d68040828716bc02041298b62010207bc4370081037e2728040819b16ec02040bb8b6e) (q (ReplayFast.packedGroup 5 0x55f4011863f009a055c029816d0ade02bc7b94013816a041c2e68953113204ec0c54011807e005436c80bf0139003e056804e801b0054000400b80420002003c0010136021408c80c1021e027c08a80568007017c00781748003003400887ab00c617d4000803f001600b499b8043024a000c2858347013603ac0679221000e0224267823901b200dc02e400d801a000403185f50056000a006c0010086018c005803f00221eac2fa8003005a049400693370485003628580f5003600340c0400f86ea1f0a005c0030136000403d84cf00c617d4285837f005a12ec00887ab007e010c28980da8007002c04d801f020e00b425d81090006000400e8011068e004c8d4815f05d20df41ca81e908a216940ef82c30192003c06d813d0f6645bc2048174803f000c0128011007e27ec46e800b003e01d2012c06b005a000499b8007019e018c07591d300b60332001c02d00024cdc00887ab068e00fc04d81470006009425d80eb019e02443e6891111ba2124013818900e9009e0168001266e00443d58113116600fc09b826102ae02942e5833300bd00960088347005a051c00093370f5600fc013803113f6244446e8849004a01d4017813704c2055c1de805f014900be031803100220d1c016814700024cdc076806f0195009600887ab000200fc1a3802d028e4cdc48b9021004e067400e8681004a032c0618141012a0b3c07f81e502be02fc05c80b7015a017c10681a700ca03a2012c0110f56018c000803f05fa009408a802e8063026c05f8098804f00c4013804301c100c604d804301b5009e02180d7023202540af8027043a01d2013c03f002200b4000933713f6237400e86a9046e0df402c805f0f85000e08883350209000603180110f560d1c01f809b005a000c00080f901ce041c3ba83710226222c0218083004e055404989bf0846044c462888b00aa00dc03340278002000c5be81048003010c00084d300c617340138775005a0044092803f013606b406d807d01c1000605d91d3004e00b4008812500c6026c00080ed018e1dd43d581690485000600887ab007e00b409280270eea026c03185f50002245c8108339117e00c40f2810b01de151409a85fe806300fc3ba80110f5624444248339117e018c2fa809b050a46c40bd80610b9604d42fe400180e202ec013802d0022049400c80630bea0d1c01f809b067221c445f800101ca0384018810b01de01b42a283c1026a01e42fc8157017e172c032808080031eac3ba89fb111201c405d826f0bea0d1c00080db0062042c03683c1026a1162018c7ab0eea1ec440885f5034a05ec03085cb026a05a4854400180e2) (ReplayFast.packedGroup 4 0x317c72381570b9601243df86f122b200448884003803a00040218775001e0dc43d58913101e24444248019000a07ac23580dd02c64104025800303ee0402002c01900860d1c0028009000e1692004c0430f561dd40078371000a172c0008009006617d409081ad064e1bd2004c5f5000a1eac3ba800f06e2172c0bf86f4800b007400087ab0eea010c00783710062244442482fd0f7e1f0c378837d06b20034002817d01ae448403a812b02ae03f401d40058f561dd4021800f06e22444424835902f6445c2fa8347062e012c004804100ea001409384cd046e0d8411c40118f52002c0288103027216140b68e54801f00fc04d801122aa036c03d80130f5e00b40438159002a121c063811f014e186c17e800f09a205f40d18809107a01140d2401381360044009803d014d004e008801300360dfc03a86d5018e041c060822100ea1b5400880c702ba036c03d808705fa0b6c106818c8037004c03a86d5002204bc03b80c680275304008809b020e01ec00a861b1df61b3c1bf8013009603dc365825f00360f041e483cf12a6226401688490662021c0ab877d02da40942e5800900d205ec06f91b1006a09c4053401b81ee296430d86cb0592012c320802908ea484c0bc82fa8027004404d80b5020e17341bf807b0c361b3c2c280130782))) (q (ReplayFast.packedGroup 2 0x8743d484d1027208e2003c005000600f40558031062e010c09f8775001e01d40998046800b00f401c80030086025c0508005000e1d64005810302720b6a003c0030062010c04b818506ee1dd41189021017e028a002c003041a00e40e680310142010c0c2837704fa1dd40078001003a01cc375817f01fa) (q (ReplayFast.packedGroup 1 0x1c7400280030002005c01e80d4800b000c01680011f8e4cdc2e380d08007001c0028003007a02ac01c80a1013e010c0c28317027e003c00080190066) (ReplayFast.packedGroup 0 0x82b800313360002001c02d0062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35152 : (runProg 6 (evenMask 217) (s35152,get4 s35152 0) p35152).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 36] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h27 h28 h46 h64 h80 h84 h94 h96 h100 h114 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35152 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3443,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z4307,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1824,Z5039,Z1824,Z1824⟩,⟨Z2482,Z5772,Z2482,Z2482⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3670,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1078,(R Z4506 u100 100),Z1078,Z1078⟩,⟨(R u7 Z1987 7),Z5303,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2665,Z6744,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z427 65),Z3858,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1254 57),Z4695,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2183 u122 122),(R Z5423 u27 27),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2852,Z7106,Z2852,Z2852⟩⟩,⟨⟨Z621,Z4092,Z621,Z621⟩,⟨(R (R (R Z1575 u27 27) u32 32) u63 63),Z4886,(R (R (R Z1575 u27 27) u32 32) u63 63),(R (R (R Z1575 u27 27) u32 32) u63 63)⟩,⟨Z2284,Z5544,Z2284,Z2284⟩,(R u121 Z3046 121)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3506,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u114 Z908 114),(R Z4339 u27 27),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1844,Z5206,Z1844,Z1844⟩,⟨(R u121 Z2544 121),Z5828,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3713,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1126 u94 94),Z4554,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2023 71),(R Z5328 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u84 Z2701 84),Z6864,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z482,Z3911,Z482,Z482⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z4739 u100 100),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2220,(R Z5455 u27 27),Z2220,Z2220⟩,⟨Z2885,Z7176,Z2885,Z2885⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z4206 u100 100),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),Z4935,(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,⟨Z2325,(R Z5661 u100 100),Z2325,Z2325⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3570,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z999 84),(R Z4374 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1921,Z5232,Z1921,Z1921⟩,⟨(R (R u114 Z2611 114) u122 122),Z6147,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩⟩,⟨⟨(R u71 Z326 71),Z3760,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),Z4590,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2077 u100 100),Z5366,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2761,Z6895,Z2761,Z2761⟩⟩,⟨⟨(R Z519 u27 27),(R Z4004 u100 100),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u28 Z1410 28),Z4792,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2240,(R Z5477 u27 27),Z2240,Z2240⟩,⟨(R Z2929 u128 128),Z7518,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z4236,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,(R Z4962 u27 27),Z1712,Z1712⟩,⟨(R u126 Z2390 126),(R Z5690 u100 100),(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3633,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,Z4415,Z1032,Z1032⟩,⟨Z1956,Z5266,Z1956,Z1956⟩,⟨Z2646,Z6683,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z363 71),Z3809,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1210 96),Z4631,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2125 121),Z5393,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z2806 126),Z6978,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z555,Z4044,Z555,Z555⟩,⟨Z1484,Z4818,Z1484,Z1484⟩,⟨Z2256,(R Z5506 u27 27),Z2256,Z2256⟩,⟨(R u57 Z2948 57),Z7799,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u80 Z797 80),Z4272,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1790,Z5005,Z1790,Z1790⟩,⟨Z2434,Z5729,Z2434,Z2434⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3451,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R Z4316 u27 27),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1828,Z5054,Z1828,Z1828⟩,⟨(R u80 Z2489 80),Z5789,(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3675,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1090,Z4520,Z1090,Z1090⟩,⟨(R u7 Z1995 7),Z5310,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2674,Z6760,Z2674,Z2674⟩⟩,⟨⟨Z436,Z3862,Z436,Z436⟩,⟨(R u121 Z1271 121),Z4703,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2188 u122 122),(R Z5428 u27 27),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u127 Z2859 127),Z7146,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z631,Z4110,Z631,Z631⟩,⟨(R u96 Z1581 96),Z4921,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2291,Z5557,Z2291,Z2291⟩,(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3527,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),(R Z4344 u27 27),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1888,(R Z5212 u27 27),Z1888,Z1888⟩,⟨(R u121 Z2551 121),Z5850,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z312 7),Z3732,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1132 7),Z4560,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2044,Z5336,Z2044,Z2044⟩,⟨Z2719,Z6874,Z2719,Z2719⟩⟩,⟨⟨Z487,Z3974,Z487,Z487⟩,⟨Z1378,Z4768,Z1378,Z1378⟩,⟨Z2225,(R Z5460 u27 27),Z2225,Z2225⟩,⟨(R Z2899 u64 64),Z7274,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u80 Z679 80),Z4212,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u1 Z1672 1),Z4941,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2336,(R Z5669 u100 100),Z2336,Z2336⟩,(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1006 84),Z4382,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1925,(R Z5249 u100 100),Z1925,Z1925⟩,⟨Z2619,Z6269,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z330 71),Z3784,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),Z4595,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2081 u100 100),Z5371,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2769 u125 125),Z6899,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z526,Z4011,Z526,Z526⟩,⟨Z1449,(R (R Z4801 u27 27) u100 100),Z1449,Z1449⟩,⟨Z2244,(R Z5484 u27 27),Z2244,Z2244⟩,⟨(R u57 Z2936 57),Z7559,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4244,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u114 Z1744 114),Z4969,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2396,(R Z5702 u100 100),Z2396,Z2396⟩,Z3318⟩⟩,⟨⟨⟨Z156,Z3645,Z156,Z156⟩,⟨Z1051,(R Z4478 u100 100),Z1051,Z1051⟩,⟨Z1963,Z5273,Z1963,Z1963⟩,⟨Z2651,Z6713,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z367 71),Z3823,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z4640,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2136,Z5400,Z2136,Z2136⟩,⟨(R u126 Z2813 126),Z7017,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u28 Z566 28),Z4059,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z4841 u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2260,(R Z5524 u100 100),Z2260,Z2260⟩,⟨(R u121 Z2961 121),Z7809,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u96 (R u80 Z801 80) 96),Z4283,(R u96 (R u80 Z801 80) 96),(R u96 (R u80 Z801 80) 96)⟩,⟨Z1805,Z5012,Z1805,Z1805⟩,⟨Z2440,Z5736,Z2440,Z2440⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3458,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z891 84),(R Z4326 u27 27),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1832,Z5197,Z1832,Z1832⟩,⟨(R u80 Z2498 80),Z5799,(R u80 Z2498 80),(R u80 Z2498 80)⟩⟩,⟨⟨Z268,Z3690,Z268,Z268⟩,⟨Z1100,Z4535,Z1100,Z1100⟩,⟨(R u71 Z2010 71),(R Z5317 u27 27),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2690 u20 20) u50 50),Z6798,(R (R Z2690 u20 20) u50 50),(R (R Z2690 u20 20) u50 50)⟩⟩,⟨⟨Z456,Z3873,Z456,Z456⟩,⟨(R u121 Z1279 121),Z4715,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,(R (R Z5445 u27 27) u100 100),Z2198,Z2198⟩,⟨Z2864,Z7154,Z2864,Z2864⟩⟩,⟨⟨Z644,Z4116,Z644,Z644⟩,⟨(R u127 (R u96 Z1586 96) 127),Z4926,(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨Z2295,Z5570,Z2295,Z2295⟩,(R u121 Z3060 121)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3534,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z947 84),(R Z4354 u27 27),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1897,(R Z5217 u27 27),Z1897,Z1897⟩,⟨(R u114 Z2596 114),Z6015,(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨(R u7 Z317 7),Z3738,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),Z4572,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2054,(R Z5353 u100 100),Z2054,Z2054⟩,⟨Z2740,Z6885,Z2740,Z2740⟩⟩,⟨⟨Z491,Z3986,Z491,Z491⟩,⟨Z1385,Z4774,Z1385,Z1385⟩,⟨Z2232,(R Z5466 u27 27),Z2232,Z2232⟩,⟨Z2910,Z7334,Z2910,Z2910⟩⟩,⟨⟨(R u80 Z689 80),Z4218,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1694 65),Z4949,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2346 u125 125),(R Z5676 u100 100),(R Z2346 u125 125),(R Z2346 u125 125)⟩,(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3595,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1015 84),Z4391,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1937,(R Z5256 u100 100),Z1937,Z1937⟩,⟨Z2629,Z6633,Z2629,Z2629⟩⟩,⟨⟨Z334,Z3795,Z334,Z334⟩,⟨Z1182,Z4607,Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z5378,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z2774 62),Z6912,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z540,Z4020,Z540,Z540⟩,⟨Z1459,(R Z4805 u27 27),Z1459,Z1459⟩,⟨Z2248,(R Z5490 u27 27),Z2248,Z2248⟩,⟨(R u57 Z2940 57),Z7641,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4255 u27 27),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u114 Z1758 114),Z4977,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2408,Z5710,Z2408,Z2408⟩,Z3326⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3653,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1067,(R Z4488 u100 100),Z1067,Z1067⟩,⟨Z1973,Z5283,Z1973,Z1973⟩,⟨Z2657,Z6726,Z2657,Z2657⟩⟩,⟨⟨Z387,Z3827,Z387,Z387⟩,⟨(R u96 Z1223 96),Z4655,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2162 u46 46),Z5410,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2825,Z7029,Z2825,Z2825⟩⟩,⟨⟨Z581,Z4067,Z581,Z581⟩,⟨(R u62 Z1507 62),Z4859,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2269,(R Z5529 u100 100),Z2269,Z2269⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7825,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z811,Z4295,Z811,Z811⟩,⟨(R Z1815 u100 100),Z5019,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2446 127),Z5753,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z902 84),(R Z4332 u27 27),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1836,Z5201,Z1836,Z1836⟩,⟨(R u121 (R u114 Z2535 114) 121),Z5812,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨Z295,Z3707,Z295,Z295⟩,⟨Z1109,Z4541,Z1109,Z1109⟩,⟨(R u71 Z2018 71),(R Z5322 u27 27),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u114 Z2694 114),Z6857,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z476,Z3877,Z476,Z476⟩,⟨(R u28 Z1300 28),Z4734,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2210,(R (R Z5450 u27 27) u100 100),Z2210,Z2210⟩,⟨(R u127 Z2869 127),Z7163,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z650,(R Z4195 u27 27),Z650,Z650⟩,⟨(R u127 Z1594 127),Z4930,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2319 u46 46),Z5584,(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u28 Z3091 28)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3548,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z958,(R Z4359 u27 27),Z958,Z958⟩,⟨Z1911,(R Z5223 u100 100),Z1911,Z1911⟩,⟨(R u114 Z2605 114),Z6081,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u71 Z321 71),Z3756,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),Z4580,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2070,(R Z5358 u100 100),Z2070,Z2070⟩,⟨Z2748,Z6890,Z2748,Z2748⟩⟩,⟨⟨(R Z514 u27 27),(R Z3992 u27 27),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1390 u92 92),(R Z4784 u27 27),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2236,(R Z5471 u27 27),Z2236,Z2236⟩,⟨Z2923,Z7383,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z716 7),Z4224,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),(R Z4955 u27 27),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2382 126),(R Z5683 u100 100),(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3610,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4407,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R Z1950 u46 46),Z5261,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2635,Z6659,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z341 7),Z3803,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1205 u20 20),Z4615,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2117 121),Z5387,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z2787 62),Z6928,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z545,Z4035,Z545,Z545⟩,⟨Z1470,(R Z4810 u27 27),Z1470,Z1470⟩,⟨Z2252,(R Z5500 u27 27),Z2252,Z2252⟩,⟨(R u57 Z2944 57),Z7683,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u96 (R u80 Z787 80) 96),(R Z4266 u100 100),(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨Z1779,(R Z4999 u100 100),Z1779,Z1779⟩,⟨Z2428,Z5718,Z2428,Z2428⟩,Z3351⟩⟩,⟨⟨⟨Z194,Z3663,Z194,Z194⟩,⟨Z1074,(R Z4499 u100 100),Z1074,Z1074⟩,⟨Z1977,Z5290,Z1977,Z1977⟩,⟨Z2661,Z6732,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z418 65),Z3831,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1228 96),Z4664,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2173,(R (R Z5419 u27 27) u100 100),Z2173,Z2173⟩,⟨Z2848,Z7049,Z2848,Z2848⟩⟩,⟨⟨(R Z596 u92 92),Z4079,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u62 Z1519 62),Z4869,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2275,Z5535,Z2275,Z2275⟩,⟨(R u57 Z3020 57),Z7835,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4300,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,Z5029,Z1820,Z1820⟩,⟨(R (R Z2475 u46 46) u64 64),Z5764,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),Z4308,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,Z5040,Z1825,Z1825⟩,⟨(R u80 Z2484 80),Z5781,(R u80 Z2484 80),(R u80 Z2484 80)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3671,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R Z4508 u100 100),Z1079,Z1079⟩,⟨(R u7 Z1990 7),Z5304,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2666,Z6746,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z428 65),Z3859,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1265 121),Z4696,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2185 u122 122),(R Z5424 u27 27),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u127 Z2853 127),Z7114,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z625,Z4096,Z625,Z625⟩,⟨(R (R (R Z1578 u27 27) u32 32) u63 63),Z4887,(R (R (R Z1578 u27 27) u32 32) u63 63),(R (R (R Z1578 u27 27) u32 32) u63 63)⟩,⟨Z2287,Z5547,Z2287,Z2287⟩,(R u121 Z3047 121)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3517,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u114 Z909 114),(R Z4340 u27 27),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1871,(R Z5208 u27 27),Z1871,Z1871⟩,⟨(R u121 Z2547 121),Z5832,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3715,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1127 u94 94),Z4555,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2030,Z5330,Z2030,Z2030⟩,⟨(R u114 Z2703 114),Z6865,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨Z483,(R Z3914 u27 27),Z483,Z483⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z4742,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2222,(R Z5456 u27 27),Z2222,Z2222⟩,⟨Z2888,Z7266,Z2888,Z2888⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R Z4208 u100 100),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨Z1659,(R Z4937 u27 27),Z1659,Z1659⟩,⟨Z2330,(R Z5663 u100 100),Z2330,Z2330⟩,(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3581,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1000 84),(R Z4375 u100 100),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1922,Z5233,Z1922,Z1922⟩,⟨(R (R u114 Z2612 114) u122 122),Z6155,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩⟩,⟨⟨(R u71 Z327 71),Z3761,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),Z4591,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2078 u100 100),Z5368,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2764,Z6896,Z2764,Z2764⟩⟩,⟨⟨Z522,Z4007,Z522,Z522⟩,⟨(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),Z4795,(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32)⟩,⟨Z2241,(R Z5479 u27 27),Z2241,Z2241⟩,⟨(R Z2930 u128 128),Z7539,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u7 Z725 7),Z4239,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1723,(R Z4963 u27 27),Z1723,Z1723⟩,⟨(R u126 Z2391 126),(R Z5691 u100 100),(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3635,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,Z4416,Z1044,Z1044⟩,⟨Z1957,Z5268,Z1957,Z1957⟩,⟨Z2647,Z6687,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z364 71),Z3818,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u96 (R u84 Z1213 84) 96),Z4632,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R u121 Z2126 121),Z5394,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z2807 126),Z6980,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u28 Z556 28),Z4055,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1485,Z4819,Z1485,Z1485⟩,⟨Z2257,(R Z5521 u100 100),Z2257,Z2257⟩,⟨(R u121 Z2955 121),Z7801,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u96 (R u80 Z798 80) 96),Z4274,(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨Z1791,Z5008,Z1791,Z1791⟩,⟨(R u127 Z2435 127),Z5730,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3452,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,(R (R Z4322 u27 27) u100 100),Z859,Z859⟩,⟨Z1829,(R Z5193 u27 27),Z1829,Z1829⟩,⟨Z2491,Z5791,Z2491,Z2491⟩⟩,⟨⟨Z261,Z3677,Z261,Z261⟩,⟨Z1095,Z4523,Z1095,Z1095⟩,⟨(R u7 Z1996 7),(R Z5313 u27 27),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2683,Z6762,Z2683,Z2683⟩⟩,⟨⟨Z440,Z3863,Z440,Z440⟩,⟨(R u121 Z1274 121),Z4704,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2189,(R Z5429 u27 27),Z2189,Z2189⟩,⟨(R u127 Z2860 127),Z7147,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z632,Z4112,Z632,Z632⟩,⟨(R u96 Z1582 96),(R Z4922 u27 27),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2292 u100 100),Z5559,(R Z2292 u100 100),(R Z2292 u100 100)⟩,(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3528,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z4350 u27 27),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1893,(R Z5213 u27 27),Z1893,Z1893⟩,⟨(R u114 Z2590 114),Z5863,(R u114 Z2590 114),(R u114 Z2590 114)⟩⟩,⟨⟨(R u7 Z314 7),Z3733,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),Z4562,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2047,Z5337,Z2047,Z2047⟩,⟨Z2729,Z6876,Z2729,Z2729⟩⟩,⟨⟨Z488,Z3975,Z488,Z488⟩,⟨Z1379,(R Z4769 u27 27),Z1379,Z1379⟩,⟨Z2226,(R Z5461 u27 27),Z2226,Z2226⟩,⟨(R Z2900 u64 64),Z7278,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u80 Z680 80),Z4214,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u1 Z1675 1),Z4945,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2342 u125 125),(R Z5670 u100 100),(R Z2342 u125 125),(R Z2342 u125 125)⟩,(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1008 84),Z4383,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1927,(R Z5251 u100 100),Z1927,Z1927⟩,⟨Z2620,Z6271,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z331 71),Z3787,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),Z4596,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2082 u100 100),Z5373,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R Z2770 u125 125),Z6900,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z529,Z4014,Z529,Z529⟩,⟨Z1450,(R Z4802 u27 27),Z1450,Z1450⟩,⟨Z2245,(R Z5485 u27 27),Z2245,Z2245⟩,⟨(R u57 Z2937 57),Z7623,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4246,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u114 Z1746 114),Z4970,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2401,(R Z5703 u100 100),Z2401,Z2401⟩,Z3319⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3647,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1056,(R Z4483 u100 100),Z1056,Z1056⟩,⟨Z1968,Z5274,Z1968,Z1968⟩,⟨Z2652,Z6714,Z2652,Z2652⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z3824,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u84 Z1220 84),Z4642,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2157 u46 46),Z5401,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 (R u114 Z2815 114) 126),Z7022,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨(R u80 Z573 80),Z4060,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z4842 u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2261,(R Z5525 u100 100),Z2261,Z2261⟩,⟨(R u121 Z2962 121),Z7810,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u96 (R u80 Z803 80) 96),Z4284,(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨Z1808,Z5014,Z1808,Z1808⟩,⟨(R u127 Z2441 127),Z5747,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3489,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u114 (R u84 Z894 84) 114),(R Z4328 u27 27),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨Z1833,Z5198,Z1833,Z1833⟩,⟨(R Z2501 u128 128),Z5800,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z285,Z3691,Z285,Z285⟩,⟨Z1101,Z4536,Z1101,Z1101⟩,⟨(R u71 Z2012 71),(R Z5318 u27 27),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2691 u20 20),Z6799,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z458,Z3874,Z458,Z458⟩,⟨(R u121 Z1280 121),Z4716,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2200,(R (R Z5446 u27 27) u100 100),Z2200,Z2200⟩,⟨(R u127 Z2865 127),Z7156,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z646,Z4191,Z646,Z646⟩,⟨(R u127 (R u96 Z1588 96) 127),Z4927,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨Z2310,Z5577,Z2310,Z2310⟩,Z3071⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3545,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z948 84),(R Z4355 u27 27),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1900,(R Z5218 u27 27),Z1900,Z1900⟩,⟨(R u114 Z2598 114),Z6029,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u71 Z318 71),Z3739,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),Z4575,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2055,(R Z5354 u100 100),Z2055,Z2055⟩,⟨Z2741,Z6887,Z2741,Z2741⟩⟩,⟨⟨Z492,Z3988,Z492,Z492⟩,⟨Z1387,Z4775,Z1387,Z1387⟩,⟨Z2233,(R Z5468 u27 27),Z2233,Z2233⟩,⟨Z2914,Z7337,Z2914,Z2914⟩⟩,⟨⟨(R u80 Z691 80),Z4219,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u65 Z1695 65),Z4950,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2347 u125 125),(R Z5678 u100 100),(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R u126 Z3207 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3596,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4392,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z1945 u46 46),Z5258,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2632,Z6635,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z335 7),Z3799,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1186,Z4610,Z1186,Z1186⟩,⟨(R u57 Z2095 57),Z5380,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z2780 62),Z6913,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z541,Z4022,Z541,Z541⟩,⟨Z1461,(R Z4806 u27 27),Z1461,Z1461⟩,⟨Z2249,(R Z5491 u27 27),Z2249,Z2249⟩,⟨(R u57 Z2941 57),Z7673,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4256 u27 27),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1760 u100 100),(R Z4991 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2425 u63 63),Z5713,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3328⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3654,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1070,(R Z4494 u100 100),Z1070,Z1070⟩,⟨Z1974,Z5287,Z1974,Z1974⟩,⟨Z2658,Z6727,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z389 1),Z3828,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 (R u84 Z1225 84) 96),Z4656,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2164,Z5412,Z2164,Z2164⟩,⟨Z2826,Z7032,Z2826,Z2826⟩⟩,⟨⟨(R u80 Z583 80),Z4068,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u62 Z1509 62),Z4861,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2271,(R Z5530 u100 100),Z2271,Z2271⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7827,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z814 1),Z4296,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1816 u100 100),Z5022,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2449,Z5754,Z2449,Z2449⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u114 (R u84 Z903 84) 114),(R Z4334 u27 27),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1837,Z5203,Z1837,Z1837⟩,⟨(R u121 (R u114 Z2538 114) 121),Z5814,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩⟩,⟨⟨Z296,Z3708,Z296,Z296⟩,⟨Z1115,Z4543,Z1115,Z1115⟩,⟨(R u71 Z2019 71),(R Z5323 u27 27),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u114 (R u84 Z2696 84) 114),Z6858,(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩⟩,⟨⟨Z478,Z3878,Z478,Z478⟩,⟨(R u28 Z1302 28),Z4735,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2212,(R (R Z5451 u27 27) u100 100),Z2212,Z2212⟩,⟨Z2874,Z7165,Z2874,Z2874⟩⟩,⟨⟨Z651,(R Z4196 u27 27),Z651,Z651⟩,⟨(R u127 Z1595 127),Z4932,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2320 u46 46),(R Z5653 u100 100),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R Z3092 u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3550,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z961,(R Z4360 u27 27),Z961,Z961⟩,⟨Z1914,Z5224,Z1914,Z1914⟩,⟨(R (R u114 Z2607 114) u122 122),Z6083,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩⟩,⟨⟨(R u71 Z322 71),Z3757,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),Z4582,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,(R Z5359 u100 100),Z2071,Z2071⟩,⟨Z2749,Z6892,Z2749,Z2749⟩⟩,⟨⟨Z515,Z3995,Z515,Z515⟩,⟨(R Z1391 u92 92),Z4785,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2237,(R Z5473 u27 27),Z2237,Z2237⟩,⟨(R Z2925 u128 128),Z7388,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4227,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R Z4956 u27 27),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2384 126),(R Z5684 u100 100),(R u126 Z2384 126),(R u126 Z2384 126)⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3611,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1021 84) u92 92),Z4408,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1951,Z5263,Z1951,Z1951⟩,⟨Z2642,Z6673,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z344 7),Z3805,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1206 u32 32),Z4616,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2119 121),Z5388,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z2792 62),Z6954,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z546,Z4036,Z546,Z546⟩,⟨Z1471,(R Z4811 u27 27),Z1471,Z1471⟩,⟨Z2253,(R Z5501 u27 27),Z2253,Z2253⟩,⟨(R u57 Z2945 57),Z7725,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u96 (R u80 Z790 80) 96),(R Z4267 u100 100),(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,⟨Z1787,(R Z5000 u100 100),Z1787,Z1787⟩,⟨Z2429,Z5722,Z2429,Z2429⟩,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3665,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1075,(R Z4500 u100 100),Z1075,Z1075⟩,⟨(R u7 Z1981 7),Z5294,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2662,Z6740,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z421 65),Z3833,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,Z4666,Z1235,Z1235⟩,⟨Z2175,(R Z5420 u27 27),Z2175,Z2175⟩,⟨(R Z2849 u63 63),Z7056,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z599,Z4082,Z599,Z599⟩,⟨(R u62 Z1520 62),Z4874,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2278,Z5538,Z2278,Z2278⟩,⟨(R u57 Z3021 57),Z7844,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4303,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1821,Z5031,Z1821,Z1821⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z5766,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3446,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R Z4314 u27 27),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1826,Z5048,Z1826,Z1826⟩,⟨Z2485,Z5784,Z2485,Z2485⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3672,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,Z4516,Z1082,Z1082⟩,⟨(R u7 Z1992 7),Z5307,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2671,Z6751,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z430 65),Z3860,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),Z4699,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2186 u122 122),(R Z5426 u27 27),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u127 Z2856 127),Z7124,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z628,Z4103,Z628,Z628⟩,⟨(R (R Z1579 u27 27) u63 63),Z4896,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R Z2289 u100 100),Z5549,(R Z2289 u100 100),(R Z2289 u100 100)⟩,(R u121 Z3048 121)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3519,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,(R Z4342 u27 27),Z917,Z917⟩,⟨Z1879,(R (R Z5210 u27 27) u100 100),Z1879,Z1879⟩,⟨(R u121 Z2548 121),Z5833,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3716,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1128 u94 94),Z4556,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2041,Z5332,Z2041,Z2041⟩,⟨(R u114 (R u84 Z2705 84) 114),Z6867,(R u114 (R u84 Z2705 84) 114),(R u114 (R u84 Z2705 84) 114)⟩⟩,⟨⟨Z485,(R Z3927 u100 100),Z485,Z485⟩,⟨(R (R Z1339 u94 94) u122 122),Z4747,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2223,(R Z5457 u27 27),Z2223,Z2223⟩,⟨Z2890,Z7267,Z2890,Z2890⟩⟩,⟨⟨(R Z677 u46 46),Z4210,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u1 Z1663 1),Z4938,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2332,(R Z5664 u100 100),Z2332,Z2332⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3585,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1002 84),(R Z4376 u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1923,(R Z5247 u100 100),Z1923,Z1923⟩,⟨Z2613,Z6219,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z328 71),Z3762,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),Z4592,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2079 u100 100),Z5369,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R Z2766 u125 125),Z6897,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z523,Z4008,Z523,Z523⟩,⟨(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),Z4797,(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32)⟩,⟨Z2242,(R Z5481 u27 27),Z2242,Z2242⟩,⟨(R u57 Z2933 57),Z7541,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4240,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1735 u50 50),(R Z4964 u27 27),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u126 Z2393 126),(R Z5698 u100 100),(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3642,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,(R Z4472 u100 100),Z1046,Z1046⟩,⟨Z1961,Z5270,Z1961,Z1961⟩,⟨Z2648,Z6691,Z2648,Z2648⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z3821,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u84 Z1215 84),Z4635,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2128 121),Z5395,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6987,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨(R u28 Z560 28),Z4056,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1487,(R Z4839 u100 100),Z1487,Z1487⟩,⟨Z2258,(R Z5522 u100 100),Z2258,Z2258⟩,⟨(R u121 Z2956 121),Z7803,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 Z799 80),Z4275,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1802,Z5009,Z1802,Z1802⟩,⟨(R u127 Z2437 127),Z5734,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3454,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,(R (R Z4323 u27 27) u100 100),Z864,Z864⟩,⟨Z1830,Z5194,Z1830,Z1830⟩,⟨(R u80 Z2493 80),Z5792,(R u80 Z2493 80),(R u80 Z2493 80)⟩⟩,⟨⟨Z264,Z3679,Z264,Z264⟩,⟨Z1098,Z4524,Z1098,Z1098⟩,⟨(R u7 Z1997 7),(R (R Z5315 u27 27) u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2688 u20 20) u50 50),Z6763,(R (R Z2688 u20 20) u50 50),(R (R Z2688 u20 20) u50 50)⟩⟩,⟨⟨Z452,Z3866,Z452,Z452⟩,⟨(R u121 Z1276 121),Z4711,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2194,(R (R Z5443 u27 27) u100 100),Z2194,Z2194⟩,⟨(R u127 Z2862 127),Z7152,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z635,Z4114,Z635,Z635⟩,⟨(R u127 (R u96 Z1583 96) 127),Z4923,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨(R Z2293 u100 100),Z5562,(R Z2293 u100 100),(R Z2293 u100 100)⟩,(R u121 Z3058 121)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3531,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z4351 u27 27),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1894,(R Z5214 u27 27),Z1894,Z1894⟩,⟨(R u114 Z2592 114),Z5869,(R u114 Z2592 114),(R u114 Z2592 114)⟩⟩,⟨⟨(R u7 Z315 7),Z3735,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),Z4564,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,Z5338,Z2052,Z2052⟩,⟨Z2735,Z6879,Z2735,Z2735⟩⟩,⟨⟨Z489,Z3976,Z489,Z489⟩,⟨Z1381,(R Z4772 u100 100),Z1381,Z1381⟩,⟨Z2228,(R Z5462 u27 27),Z2228,Z2228⟩,⟨(R Z2904 u64 64),Z7283,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u80 Z682 80),Z4215,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u65 Z1689 65),Z4947,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2344 u125 125),(R Z5672 u100 100),(R Z2344 u125 125),(R Z2344 u125 125)⟩,(R u62 Z3181 62)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3593,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1009 84),Z4384,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1928,(R Z5254 u100 100),Z1928,Z1928⟩,⟨Z2621,Z6281,Z2621,Z2621⟩⟩,⟨⟨(R u71 Z332 71),Z3789,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),Z4603,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,Z5375,Z2083,Z2083⟩,⟨(R Z2771 u125 125),Z6909,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z535,Z4015,Z535,Z535⟩,⟨Z1455,(R Z4803 u27 27),Z1455,Z1455⟩,⟨Z2246,(R Z5486 u27 27),Z2246,Z2246⟩,⟨(R u57 Z2938 57),Z7637,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4248,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u114 Z1755 114),Z4975,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2402,(R Z5705 u100 100),Z2402,Z2402⟩,Z3321⟩⟩,⟨⟨⟨Z163,Z3649,Z163,Z163⟩,⟨Z1058,(R Z4484 u100 100),Z1058,Z1058⟩,⟨Z1971,Z5275,Z1971,Z1971⟩,⟨Z2655,Z6723,Z2655,Z2655⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z3825,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u84 Z1221 84),Z4643,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2159 u46 46),Z5408,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 (R u114 Z2816 114) 126),Z7023,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u80 Z577 80),(R Z4062 u27 27),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z4847 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2262,(R Z5527 u100 100),Z2262,Z2262⟩,⟨(R u121 Z2963 121),Z7813,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u96 (R u80 Z804 80) 96),Z4287,(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨(R Z1813 u100 100),Z5016,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2443 127),Z5748,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3491,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u114 Z897 114),(R Z4330 u27 27),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1834,Z5199,Z1834,Z1834⟩,⟨Z2507,Z5809,Z2507,Z2507⟩⟩,⟨⟨Z293,Z3694,Z293,Z293⟩,⟨Z1103,Z4539,Z1103,Z1103⟩,⟨(R u71 Z2013 71),(R Z5319 u27 27),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2692 u20 20) u50 50),Z6801,(R (R Z2692 u20 20) u50 50),(R (R Z2692 u20 20) u50 50)⟩⟩,⟨⟨Z459,Z3875,Z459,Z459⟩,⟨Z1282,Z4722,Z1282,Z1282⟩,⟨Z2206,(R (R Z5447 u27 27) u100 100),Z2206,Z2206⟩,⟨(R u127 Z2866 127),Z7158,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z647,Z4192,Z647,Z647⟩,⟨(R u127 (R u96 Z1589 96) 127),Z4928,(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨(R Z2316 u46 46),Z5581,(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R u28 Z3080 28)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3546,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z950 84),(R Z4356 u27 27),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1903,(R Z5219 u27 27),Z1903,Z1903⟩,⟨(R u114 Z2599 114),Z6031,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u71 Z319 71),Z3741,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),Z4576,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2058,(R Z5355 u100 100),Z2058,Z2058⟩,⟨Z2743,Z6888,Z2743,Z2743⟩⟩,⟨⟨Z493,(R Z3990 u27 27),Z493,Z493⟩,⟨(R Z1388 u92 92),Z4777,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2234,(R Z5469 u27 27),Z2234,Z2234⟩,⟨Z2916,Z7339,Z2916,Z2916⟩⟩,⟨⟨(R Z703 u94 94),Z4220,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1698 65),(R Z4952 u27 27),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2377 126),(R Z5680 u100 100),(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3606,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1018 84) u92 92),Z4396,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R Z1948 u46 46),Z5259,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2633,Z6639,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z337 7),Z3800,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1203 u20 20) u32 32),Z4612,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u121 Z2112 121),Z5383,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 Z2781 62),Z6920,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z543,Z4023,Z543,Z543⟩,⟨Z1464,(R Z4808 u27 27),Z1464,Z1464⟩,⟨Z2250,(R Z5492 u27 27),Z2250,Z2250⟩,⟨(R u57 Z2942 57),Z7678,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z749 71),Z4259,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,(R Z4994 u100 100),Z1765,Z1765⟩,⟨(R Z2426 u63 63),Z5714,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3335⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3656,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1072,(R Z4495 u100 100),Z1072,Z1072⟩,⟨Z1975,Z5288,Z1975,Z1975⟩,⟨Z2659,Z6729,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z398 1),Z3829,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 (R u84 Z1226 84) 96),Z4659,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨Z2166,Z5413,Z2166,Z2166⟩,⟨Z2829,Z7037,Z2829,Z2829⟩⟩,⟨⟨(R u80 Z585 80),(R Z4074 u100 100),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u62 Z1510 62),Z4864,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2272,Z5533,Z2272,Z2272⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7828,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z817 1),Z4298,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1817,Z5026,Z1817,Z1817⟩,⟨Z2454,Z5758,Z2454,Z2454⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3503,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u114 (R u84 Z905 84) 114),(R Z4336 u27 27),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1838,Z5204,Z1838,Z1838⟩,⟨(R u121 (R u114 Z2541 114) 121),Z5818,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨Z297,Z3710,Z297,Z297⟩,⟨(R Z1123 u94 94),Z4544,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2021 71),(R Z5324 u27 27),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2697,Z6859,Z2697,Z2697⟩⟩,⟨⟨Z479,Z3879,Z479,Z479⟩,⟨Z1313,(R Z4736 u27 27),Z1313,Z1313⟩,⟨Z2217,(R (R Z5452 u27 27) u100 100),Z2217,Z2217⟩,⟨Z2878,Z7168,Z2878,Z2878⟩⟩,⟨⟨Z652,Z4199,Z652,Z652⟩,⟨(R u127 Z1597 127),Z4933,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2322,(R Z5655 u100 100),Z2322,Z2322⟩,(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3563,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z969,(R Z4362 u27 27),Z969,Z969⟩,⟨Z1919,Z5230,Z1919,Z1919⟩,⟨(R (R u114 Z2608 114) u122 122),Z6087,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩⟩,⟨⟨(R u71 Z324 71),Z3758,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),Z4583,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2072,(R Z5360 u100 100),Z2072,Z2072⟩,⟨Z2757,Z6893,Z2757,Z2757⟩⟩,⟨⟨(R Z517 u27 27),Z3996,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1392 u92 92),(R Z4787 u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2238,(R Z5474 u27 27),Z2238,Z2238⟩,⟨(R Z2926 u128 128),Z7390,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4228,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),(R Z4959 u27 27),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2386 126),(R Z5685 u100 100),(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3613,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1022 84) u92 92),Z4410,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1953,Z5264,Z1953,Z1953⟩,⟨Z2643,Z6675,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z361 71),Z3806,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1207 u20 20) u32 32),Z4623,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u121 Z2121 121),Z5390,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z2800 126),Z6955,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u28 Z549 28),Z4040,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1472,(R Z4814 u100 100),Z1472,Z1472⟩,⟨Z2254,(R Z5503 u27 27),Z2254,Z2254⟩,⟨(R u57 Z2946 57),Z7787,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u96 (R u80 Z794 80) 96),(R Z4268 u100 100),(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨Z1788,Z5003,Z1788,Z1788⟩,⟨(R u127 Z2430 127),Z5723,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3666,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R Z4502 u100 100),Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z5295,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2663,Z6741,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z422 65),Z3839,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),Z4667,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2177,(R Z5421 u27 27),Z2177,Z2177⟩,⟨(R Z2850 u63 63),Z7062,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z609,Z4086,Z609,Z609⟩,⟨Z1553,Z4876,Z1553,Z1553⟩,⟨Z2280,Z5539,Z2280,Z2280⟩,⟨(R u57 Z3032 57),Z7845,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4304,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,Z5032,Z1822,Z1822⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z5769,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3447,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R Z4315 u27 27),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,Z5052,Z1827,Z1827⟩,⟨(R u80 Z2487 80),Z5786,(R u80 Z2487 80),(R u80 Z2487 80)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3674,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,Z4519,Z1088,Z1088⟩,⟨(R u7 Z1993 7),Z5308,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2672,Z6759,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z431 65),Z3861,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),Z4700,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2187 u122 122),(R Z5427 u27 27),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2858,Z7145,Z2858,Z2858⟩⟩,⟨⟨Z629,Z4107,Z629,Z629⟩,⟨(R u96 Z1580 96),Z4901,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2290 u100 100),Z5555,(R Z2290 u100 100),(R Z2290 u100 100)⟩,(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3524,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z4343 u27 27),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1885,(R Z5211 u27 27),Z1885,Z1885⟩,⟨(R u121 Z2550 121),Z5835,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3719,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1129,Z4559,Z1129,Z1129⟩,⟨Z2042,Z5335,Z2042,Z2042⟩,⟨(R u114 (R u84 Z2707 84) 114),Z6869,(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩⟩,⟨⟨Z486,Z3955,Z486,Z486⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z4749,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2224,(R Z5459 u27 27),Z2224,Z2224⟩,⟨Z2897,Z7270,Z2897,Z2897⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),Z4211,(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u1 Z1666 1),(R Z4940 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2334,(R Z5665 u100 100),Z2334,Z2334⟩,(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3586,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1003 84),Z4379,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1924,(R Z5248 u100 100),Z1924,Z1924⟩,⟨Z2616,Z6245,Z2616,Z2616⟩⟩,⟨⟨(R u71 Z329 71),Z3763,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),Z4594,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2080,Z5370,Z2080,Z2080⟩,⟨(R Z2767 u125 125),Z6898,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z525,Z4010,Z525,Z525⟩,⟨Z1447,(R Z4799 u27 27),Z1447,Z1447⟩,⟨Z2243,(R Z5483 u27 27),Z2243,Z2243⟩,⟨(R u57 Z2935 57),Z7547,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4243,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1743,(R Z4967 u100 100),Z1743,Z1743⟩,⟨(R u126 Z2394 126),(R Z5700 u100 100),(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨Z141,Z3644,Z141,Z141⟩,⟨Z1049,(R Z4476 u100 100),Z1049,Z1049⟩,⟨Z1962,Z5272,Z1962,Z1962⟩,⟨Z2649,Z6695,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z366 71),Z3822,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u96 Z1217 96),Z4636,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2131,Z5399,Z2131,Z2131⟩,⟨(R u126 Z2812 126),Z6988,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u28 Z562 28),Z4058,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z4840 u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2259,(R Z5523 u100 100),Z2259,Z2259⟩,⟨(R u121 Z2957 121),Z7808,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u96 (R u80 Z800 80) 96),Z4279,(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨Z1803,Z5010,Z1803,Z1803⟩,⟨(R u127 Z2439 127),Z5735,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3456,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z887 u20 20) u50 50),(R (R Z4324 u27 27) u100 100),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1831,(R Z5196 u100 100),Z1831,Z1831⟩,⟨(R u80 Z2495 80),Z5794,(R u80 Z2495 80),(R u80 Z2495 80)⟩⟩,⟨⟨Z267,Z3689,Z267,Z267⟩,⟨Z1099,Z4528,Z1099,Z1099⟩,⟨(R u71 Z2007 71),(R Z5316 u27 27),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2689 u20 20) u50 50),Z6775,(R (R Z2689 u20 20) u50 50),(R (R Z2689 u20 20) u50 50)⟩⟩,⟨⟨Z453,Z3868,Z453,Z453⟩,⟨(R u121 Z1277 121),Z4712,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2196,(R (R Z5444 u27 27) u100 100),Z2196,Z2196⟩,⟨Z2863,Z7153,Z2863,Z2863⟩⟩,⟨⟨Z641,Z4115,Z641,Z641⟩,⟨(R u96 Z1584 96),(R Z4925 u100 100),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2294 u100 100),Z5563,(R Z2294 u100 100),(R Z2294 u100 100)⟩,(R u121 Z3059 121)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3533,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z943 u27 27),(R Z4352 u27 27),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1895,(R Z5215 u27 27),Z1895,Z1895⟩,⟨(R u114 Z2593 114),Z6011,(R u114 Z2593 114),(R u114 Z2593 114)⟩⟩,⟨⟨(R u7 Z316 7),Z3737,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),Z4571,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2053,(R Z5352 u100 100),Z2053,Z2053⟩,⟨Z2738,Z6884,Z2738,Z2738⟩⟩,⟨⟨Z490,Z3983,Z490,Z490⟩,⟨Z1384,Z4773,Z1384,Z1384⟩,⟨Z2230,(R Z5464 u27 27),Z2230,Z2230⟩,⟨Z2905,Z7285,Z2905,Z2905⟩⟩,⟨⟨Z683,Z4216,Z683,Z683⟩,⟨(R u65 Z1692 65),Z4948,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2345 u125 125),(R Z5673 u100 100),(R Z2345 u125 125),(R Z2345 u125 125)⟩,(R u62 Z3192 62)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3594,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1012 84),Z4387,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1931,(R Z5255 u100 100),Z1931,Z1931⟩,⟨Z2623,Z6431,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z333 71),Z3793,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),Z4604,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),Z5377,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2772,Z6911,Z2772,Z2772⟩⟩,⟨⟨Z538,Z4019,Z538,Z538⟩,⟨Z1458,(R Z4804 u27 27),Z1458,Z1458⟩,⟨Z2247,(R Z5489 u27 27),Z2247,Z2247⟩,⟨(R u57 Z2939 57),Z7639,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4254 u27 27),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u114 Z1757 114),Z4976,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2405,Z5708,Z2405,Z2405⟩,Z3322⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3651,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1064,(R Z4486 u100 100),Z1064,Z1064⟩,⟨Z1972,Z5282,Z1972,Z1972⟩,⟨Z2656,Z6725,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z370 71),Z3826,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u96 Z1222 96),Z4644,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2161 u46 46),Z5409,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z2818 126),Z7027,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u80 Z579 80),(R Z4064 u27 27),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R Z1499 u125 125),Z4852,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2267,(R Z5528 u100 100),Z2267,Z2267⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7823,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u80 Z806 80),Z4288,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1814 u100 100),Z5017,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2444 127),Z5750,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z901 84),(R Z4331 u27 27),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1835,Z5200,Z1835,Z1835⟩,⟨(R u57 Z2518 57),Z5811,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z294,Z3696,Z294,Z294⟩,⟨Z1108,Z4540,Z1108,Z1108⟩,⟨(R u71 Z2016 71),(R Z5320 u27 27),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u114 Z2693 114),Z6856,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨Z470,Z3876,Z470,Z470⟩,⟨Z1288,Z4724,Z1288,Z1288⟩,⟨Z2207,(R (R Z5449 u27 27) u100 100),Z2207,Z2207⟩,⟨(R u127 Z2868 127),Z7159,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z649,(R Z4194 u27 27),Z649,Z649⟩,⟨(R u127 Z1592 127),Z4929,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2318 u46 46),Z5582,(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u28 Z3081 28)⟩⟩,⟨⟨⟨Z35,Z3547,Z35,Z35⟩,⟨(R u84 Z952 84),(R Z4358 u27 27),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1905,(R Z5220 u27 27),Z1905,Z1905⟩,⟨(R u114 Z2602 114),Z6079,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u71 Z320 71),Z3754,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),Z4578,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2059,(R Z5356 u100 100),Z2059,Z2059⟩,⟨Z2744,Z6889,Z2744,Z2744⟩⟩,⟨⟨Z500,(R Z3991 u27 27),Z500,Z500⟩,⟨(R Z1389 u92 92),Z4782,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2235,(R Z5470 u27 27),Z2235,Z2235⟩,⟨Z2920,Z7382,Z2920,Z2920⟩⟩,⟨⟨Z705,Z4223,Z705,Z705⟩,⟨(R u65 Z1700 65),(R (R Z4954 u27 27) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2380 126),(R Z5682 u100 100),(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3609,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1019 84),Z4403,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1949 u46 46),Z5260,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2634,Z6647,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z340 7),Z3801,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1204 u20 20) u32 32),Z4614,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R u121 Z2115 121),Z5386,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 Z2786 62),Z6926,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z544,Z4024,Z544,Z544⟩,⟨Z1469,(R Z4809 u27 27),Z1469,Z1469⟩,⟨Z2251,(R Z5499 u27 27),Z2251,Z2251⟩,⟨(R u57 Z2943 57),Z7680,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z751 71),Z4260,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1773,(R Z4995 u100 100),Z1773,Z1773⟩,⟨(R Z2427 u63 63),Z5715,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3337⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3661,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1073,(R Z4496 u100 100),Z1073,Z1073⟩,⟨Z1976,Z5289,Z1976,Z1976⟩,⟨Z2660,Z6731,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z415 65),Z3830,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1227 84),Z4660,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2167,Z5415,Z2167,Z2167⟩,⟨(R Z2847 u63 63),Z7048,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u80 Z590 80),(R Z4076 u100 100),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u62 Z1518 62),Z4866,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2274,Z5534,Z2274,Z2274⟩,⟨Z3018,Z7833,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z823 1),Z4299,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1819,Z5027,Z1819,Z1819⟩,⟨Z2459,Z5759,Z2459,Z2459⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u114 (R u84 Z906 84) 114),(R Z4338 u27 27),(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1839,Z5205,Z1839,Z1839⟩,⟨(R u121 (R u114 Z2542 114) 121),Z5819,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨Z298,Z3712,Z298,Z298⟩,⟨(R Z1124 u94 94),Z4548,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2022 71),(R Z5325 u27 27),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u84 Z2699 84),Z6861,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨Z481,Z3881,Z481,Z481⟩,⟨Z1322,Z4737,Z1322,Z1322⟩,⟨Z2219,(R Z5454 u27 27),Z2219,Z2219⟩,⟨Z2884,Z7169,Z2884,Z2884⟩⟩,⟨⟨Z657,Z4200,Z657,Z657⟩,⟨(R u96 (R u80 Z1640 80) 96),Z4934,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2323,(R Z5660 u100 100),Z2323,Z2323⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3566,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z997 84),(R Z4364 u27 27),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1920,Z5231,Z1920,Z1920⟩,⟨(R (R u114 Z2610 114) u122 122),Z6095,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨(R u71 Z325 71),Z3759,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),Z4584,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2076,(R Z5361 u100 100),Z2076,Z2076⟩,⟨Z2758,Z6894,Z2758,Z2758⟩⟩,⟨⟨(R Z518 u27 27),(R Z4002 u100 100),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1393,Z4790,Z1393,Z1393⟩,⟨Z2239,(R Z5476 u27 27),Z2239,Z2239⟩,⟨(R Z2928 u128 128),Z7508,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z722 7),Z4235,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,(R Z4961 u27 27),Z1706,Z1706⟩,⟨(R u126 Z2388 126),(R Z5689 u100 100),(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3620,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,Z4412,Z1023,Z1023⟩,⟨Z1955,Z5265,Z1955,Z1955⟩,⟨Z2645,Z6681,Z2645,Z2645⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3808,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1208 u20 20) u32 32),Z4624,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u121 Z2123 121),Z5392,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u114 Z2803 114) 126),Z6976,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨(R u28 Z554 28),Z4043,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1473,Z4816,Z1473,Z1473⟩,⟨Z2255,(R Z5504 u27 27),Z2255,Z2255⟩,⟨(R u57 Z2947 57),Z7798,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u96 (R u80 Z796 80) 96),Z4271,(R u96 (R u80 Z796 80) 96),(R u96 (R u80 Z796 80) 96)⟩,⟨Z1789,Z5004,Z1789,Z1789⟩,⟨(R u127 Z2433 127),Z5728,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3355⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3668,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R Z4504 u100 100),Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z5296,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2664,Z6743,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z424 65),Z3854,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1253 57),Z4668,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2180,(R Z5422 u27 27),Z2180,Z2180⟩,⟨(R Z2851 u63 63),Z7064,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z615,Z4091,Z615,Z615⟩,⟨(R (R Z1574 u27 27) u32 32),Z4885,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2281,Z5540,Z2281,Z2281⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u65 Z847 65),Z4306,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1823,Z5034,Z1823,Z1823⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z5771,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3441⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35152 ok35152)
