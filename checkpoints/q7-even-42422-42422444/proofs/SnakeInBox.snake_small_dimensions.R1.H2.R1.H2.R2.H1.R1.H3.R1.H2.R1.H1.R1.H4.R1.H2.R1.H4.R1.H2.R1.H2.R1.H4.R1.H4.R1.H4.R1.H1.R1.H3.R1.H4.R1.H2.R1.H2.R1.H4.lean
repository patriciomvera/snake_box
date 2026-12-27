import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s40370 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195211) (lf 7969822179145682452492) (lf 57349)) (node (lf 8412526040113556504708) (lf 125351037075467) (lf 7453367412465659838520) (lf 8412526040113556504708)) (node (lf 12819292319) (lf 9150620987438333214772) (lf 12819292319) (lf 12819292319)) (node (lf 108203214782563847118798886) (lf 134701985955872) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 352267) (lf 3375481) (lf 7305658333195195957270) (lf 352267)) (node (lf 11068262641749675245580) (lf 8412490002516081475612) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 48933166964745) (lf 963872580610654266) (lf 48933166964745) (lf 48933166964745)) (node (lf 1648378493358686254) (lf 6493884492663606050824) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 12147990677) (lf 954857688331354156) (lf 8560262112390119358490) (lf 12147990677)) (node (lf 12148170915) (lf 9150620974244193681436) (lf 12148170915) (lf 12148170915)) (node (lf 48934106587159) (lf 1035945568885194824) (lf 48934106587159) (lf 48934106587159)) (node (lf 66527500640313) (lf 7969732104954111623176) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 121506572230797) (lf 102263641669690) (lf 8560054953404329705510) (lf 121506572230797)) (node (lf 8120705081) (lf 9150620983040286703660) (lf 8120705081) (lf 8120705081)) (node (lf 1810589) (lf 134699301470216) (lf 1810589) (lf 1810589)) (node (lf 3277083) (lf 6051198665889813790732) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1138823) (lf 3424599) (lf 6493947549655459119124) (lf 1138823)) (node (lf 7046750245) (lf 1026937269984591883) (lf 8191246185913173721150) (lf 7046750245)) (node (lf 106115624272048) (lf 8486367065097252634678) (lf 106115624272048) (lf 106115624272048)) (node (lf 8781695141208057757862) (lf 1103512761596231716) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 774704907278172292) (lf 116557292929035) (lf 828746997589868570) (lf 774704907278172292)) (node (lf 103915460010125) (lf 819740898920677404) (lf 103915460010125) (lf 103915460010125)) (node (lf 119860392116362) (lf 963875879145504832) (lf 119860392116362) (lf 119860392116362)) (node (lf 1958065) (lf 7969660047360073564168) (lf 1958065) (lf 1958065))) (node (node (lf 12282159251) (lf 819754097288069172) (lf 1044942872669356064) (lf 12282159251)) (node (lf 103916265447589) (lf 7822239236948668891180) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976533143) (lf 1035944469373550668) (lf 122609976533143) (lf 122609976533143)) (node (lf 16040845503) (lf 7010528434717234380808) (lf 16040845503) (lf 16040845503))) (node (node (lf 6375596055) (lf 1116994970222805003) (lf 7453340380972290916390) (lf 6375596055)) (node (lf 1414164371814629402) (lf 7896044232040197341236) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1827037) (lf 134699569905676) (lf 1827037) (lf 1827037)) (node (lf 3309863) (lf 6493929530858903093260) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3342687) (lf 972858889278324756) (lf 1409392645)) (node (lf 7046897673) (lf 1117010364661170262) (lf 8191264204709729747014) (lf 7046897673)) (node (lf 1613893) (lf 8486457137089800208438) (lf 1613893) (lf 1613893)) (node (lf 136904835916005) (lf 1103512762401538096) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 95668115947654) (lf 85770967285788) (lf 6272640667264605274138) (lf 95668115947654)) (node (lf 4228243495) (lf 7896071240443822080028) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 8486457142587358347328) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 8559964864919107715080) (lf 2023651) (lf 2023651))) (node (node (lf 118757323341960) (lf 981883684142137396) (lf 7010528450110397169700) (lf 118757323341960)) (node (lf 93696104703966975552176150) (lf 8412580083304722071596) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564384981) (lf 8634040113371674230868) (lf 14564384981) (lf 14564384981)) (node (lf 3547567) (lf 7453313342881852227592) (lf 3547567) (lf 3547567))) (node (node (lf 2886000675) (lf 1026926274868150283) (lf 6789194546121779052586) (lf 2886000675)) (node (lf 12953559227) (lf 963869282075738164) (lf 12953559227) (lf 12953559227)) (node (lf 15772442819) (lf 1103489670777962516) (lf 15772442819) (lf 15772442819)) (node (lf 3391797) (lf 765688905285763084) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1105927) (lf 3441003) (lf 8191327227616722354196) (lf 1105927)) (node (lf 129204227498147) (lf 1053968763756265483) (lf 129204227498147) (lf 129204227498147)) (node (lf 56629748359235) (lf 9150639002936354357302) (lf 56629748359235) (lf 56629748359235)) (node (lf 1071986469458690250) (lf 1103500669249847366) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10403111059) (lf 810742494416699403) (lf 7231952423892539605018) (lf 10403111059)) (node (lf 4362477615) (lf 1116978477548535836) (lf 4362477615) (lf 4362477615)) (node (lf 1744981) (lf 9150639008433912496192) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 828737101985218568) (lf 7986798647) (lf 7986798647))) (node (node (lf 6862900449933387776138) (lf 100064886849590) (lf 8560118002699601379364) (lf 6862900449933387776138)) (node (lf 7010591510958326464662) (lf 7896161321232462676012) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765570287405265141786) (lf 8634112172065223917654) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260687) (lf 8781532959386884407304) (lf 3260687) (lf 3260687))) (node (node (lf 3557072931) (lf 117657073008712) (lf 7969822198936891752496) (lf 3557072931)) (node (lf 96111964126363120197550110) (lf 8486457135990288580660) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 130307497435301) (lf 1103500666028621846) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211583) (lf 7010510422517748121612) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 155655) (lf 3391821) (lf 7305793435686459179020) (lf 155655)) (node (lf 6912663591) (lf 126453166161996) (lf 8781532985775163473976) (lf 6912663591)) (node (lf 35738356162593) (lf 837769591349788726) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108608643239) (lf 134703462531104) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1400971) (lf 3473785) (lf 7231916392896497319958) (lf 1400971)) (node (lf 97318390292645) (lf 7084360458003596869660) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259970569) (lf 9150539925943575281722) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943791) (lf 7305541231908302716936) (lf 16040943791) (lf 16040943791))) (node (node (lf 14295670933) (lf 981879282806915083) (lf 891803990382395424) (lf 14295670933)) (node (lf 12282388627) (lf 7084360466799689891884) (lf 12282388627) (lf 12282388627)) (node (lf 52232641470487) (lf 1035947767908483144) (lf 52232641470487) (lf 52232641470487)) (node (lf 1121531563521933496) (lf 6494001586253917896712) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 990895282651873420) (lf 954865381221548043) (lf 7969786164642314584102) (lf 990895282651873420)) (node (lf 12953526455) (lf 819754093060210740) (lf 12953526455) (lf 12953526455)) (node (lf 1576312102153994270) (lf 1103478674856214536) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3440925) (lf 6789068428839538032652) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1204363) (lf 3342681) (lf 7305604288900155785236) (lf 1204363)) (node (lf 3825524745) (lf 1053958868151468043) (lf 7453376426261984362564) (lf 3825524745)) (node (lf 5033730115) (lf 954863182198407222) (lf 5033730115) (lf 5033730115)) (node (lf 1908841) (lf 1103490771497566246) (lf 1908841) (lf 1908841))) (node (node (lf 253969) (lf 774704907143184412) (lf 909811792090497050) (lf 253969)) (node (lf 8707655931444491223180) (lf 8412535038512355262492) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 42336231399437) (lf 1053947873035092032) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908913) (lf 5682272789415183171592) (lf 1908913) (lf 1908913))) (node (node (lf 7896026205551422750854) (lf 837768496066019380) (lf 1071965570347876384) (lf 7896026205551422750854)) (node (lf 9002857885867424759972) (lf 9150404810258172526636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571222) (lf 1035945568885194828) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 15973728446) (lf 8560054936911655288840) (lf 15973728446) (lf 15973728446))) (node (node (lf 14966579355) (lf 105562444988480) (lf 7969876236634862157862) (lf 14966579355)) (node (lf 105016045559979) (lf 9150422829054728552500) (lf 105016045559979) (lf 105016045559979)) (node (lf 1859683) (lf 1103483073171226636) (lf 1859683) (lf 1859683)) (node (lf 3162411) (lf 6272586616372495335436) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3391845) (lf 6494019607249497178132) (lf 4630683653)) (node (lf 1400875) (lf 1053962168632688730) (lf 8560262136579375169606) (lf 1400875)) (node (lf 55531042054213) (lf 8412679167994082541622) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925227) (lf 1103492971728814136) (lf 1925227) (lf 1925227))) (node (node (lf 2214731785) (lf 963856091224653852) (lf 7305658335394219212826) (lf 2214731785)) (node (lf 11879702695) (lf 9150449837458353291292) (lf 11879702695) (lf 11879702695)) (node (lf 5839151171) (lf 8412679173491640680512) (lf 5839151171) (lf 5839151171)) (node (lf 1859763) (lf 6272586614173472079880) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 1053941275965161479) (lf 7969759141945038684196) (lf 1269787)) (node (lf 101717107957911) (lf 954857684640268332) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777879) (lf 9150566961834990714964) (lf 1777879) (lf 1777879)) (node (lf 3227913) (lf 8781478916191355863048) (lf 3227913) (lf 3227913))) (node (node (lf 11208532131) (lf 1053947874981527616) (lf 7969786166841337839658) (lf 11208532131)) (node (lf 12953559221) (lf 1053941275965325364) (lf 12953559221) (lf 12953559221)) (node (lf 57731139264581) (lf 1103503964429336596) (lf 57731139264581) (lf 57731139264581)) (node (lf 3522869) (lf 891789696731185164) (lf 3522869) (lf 3522869)))) (node (node (node (lf 581639) (lf 3162479) (lf 7305604289999667413014) (lf 581639)) (node (lf 6862972516324592599178) (lf 1117019160754192486) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 98530627489893313900199942) (lf 7896071256936496496698) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071985919098699946) (lf 1103509465611436106) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14161240211) (lf 819749699509993516) (lf 8560117997202043240474) (lf 14161240211)) (node (lf 106114751783085) (lf 8486457122796149047324) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531270608053633044) (lf 125351037075528) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130775) (lf 909801896485847048) (lf 16712130775) (lf 16712130775))) (node (node (lf 8043618172539877081226) (lf 954863182198259723) (lf 7969876235535350530084) (lf 8043618172539877081226)) (node (lf 9076653869361651826838) (lf 8634031084182186917932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066907) (lf 8634103167064992415834) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178773) (lf 8560181037701221892104) (lf 3178773) (lf 3178773))) (node (node (lf 55528894341157) (lf 125353654517832) (lf 7305793455477668479024) (lf 55528894341157)) (node (lf 106115691405471) (lf 8412679166894570913844) (lf 106115691405471) (lf 106115691405471)) (node (lf 9003074083391570215076) (lf 134700509429786) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3547567) (lf 6494019602851450667020) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3375445) (lf 7969885229540465754124) (lf 286739)) (node (lf 819750800901554310) (lf 136348502523980) (lf 8560181064089500958776) (lf 819750800901554310)) (node (lf 4362477601) (lf 8633913996089433210934) (lf 4362477601) (lf 4362477601)) (node (lf 135805324288167) (lf 1103473179177041956) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 42333143932933) (lf 3219847) (lf 8560081966206000955414) (lf 42333143932933)) (node (lf 103915460059301) (lf 7896017197248293535772) (lf 103915460059301) (lf 103915460059301)) (node (lf 12101532535098123534344) (lf 8634040099078023069754) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16040943847) (lf 5534689829625983565832) (lf 16040943847) (lf 16040943847))) (node (node (lf 117110136283269) (lf 1026915282369413164) (lf 909823886718533664) (lf 117110136283269)) (node (lf 1482805) (lf 7896017206044386557996) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 1053967664244621384) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007261) (lf 7305658325498614562824) (lf 2007261) (lf 2007261))) (node (node (lf 2214846491) (lf 981886982677020730) (lf 7231952430489609371686) (lf 2214846491)) (node (lf 136902151184565) (lf 8043600170231632674868) (lf 136902151184565) (lf 136902151184565)) (node (lf 14967070879) (lf 1103490769484300296) (lf 14967070879) (lf 14967070879)) (node (lf 3178785) (lf 7453151215494289850380) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597587) (lf 3473755) (lf 747678904554356756) (lf 1597587)) (node (lf 3288637449) (lf 1026938369496236043) (lf 8781541999571487998020) (lf 3288637449)) (node (lf 13624713411) (lf 1035927976699035702) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755017) (lf 1103478677137915946) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 647199) (lf 819740897712504843) (lf 6272631660065350516762) (lf 647199)) (node (lf 1433647) (lf 7084387479601361141788) (lf 1433647) (lf 1433647)) (node (lf 182524098150412) (lf 981890277923455040) (lf 182524098150412) (lf 182524098150412)) (node (lf 811091) (lf 6272568599774962565128) (lf 811091) (lf 811091))) (node (node (lf 12416376969) (lf 98965106786356) (lf 7010510435711887654948) (lf 12416376969)) (node (lf 9002857885867424645268) (lf 8043618180232095678508) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 1035947767908483148) (lf 1777753) (lf 1777753)) (node (lf 3187075) (lf 7305703361494888349704) (lf 3187075) (lf 3187075))) (node (node (lf 35736342749213) (lf 954868679756480523) (lf 7969885243834116915238) (lf 35736342749213)) (node (lf 105015911276699) (lf 7896071253637961613364) (lf 105015911276699) (lf 105015911276699)) (node (lf 106993846205060452603936802) (lf 1103509461450686476) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3375405) (lf 7231817308207136849932) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074084997) (lf 3539301) (lf 7969822183543728963604) (lf 11074084997)) (node (lf 58827831894059) (lf 1117012563684425818) (lf 8781695123058330501190) (lf 58827831894059)) (node (lf 125908377182341) (lf 8412697182392592056374) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545429098538) (lf 1103489673596534846) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1543675923) (lf 1026906486276390940) (lf 6494019610548032061466) (lf 1543675923)) (node (lf 12819226795) (lf 981870486714122268) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 8412697187890150195264) (lf 14295916739) (lf 14295916739)) (node (lf 2007269) (lf 7305604282303086018568) (lf 2007269) (lf 2007269))) (node (node (lf 85232590831888008332066826) (lf 1116991672695062580) (lf 7231916400593078714404) (lf 85232590831888008332066826)) (node (lf 101717107859607) (lf 1035922479140896812) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885013) (lf 9150639019429028773972) (lf 16711885013) (lf 16711885013)) (node (lf 3195149) (lf 7969849198544423469064) (lf 3195149) (lf 3195149))) (node (node (lf 11476983971) (lf 1116998268757737483) (lf 7453340383171314171946) (lf 11476983971)) (node (lf 12685058205) (lf 981883680853688372) (lf 12685058205) (lf 12685058205)) (node (lf 13134550210374361710628) (lf 1103472078725873686) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3522871) (lf 6125057699778824273932) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1630343) (lf 3482023) (lf 891795194289324054) (lf 1630343)) (node (lf 8633913991695749628042) (lf 1117021359777448042) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 117661100425350) (lf 102259682246714) (lf 117661100425350) (lf 117661100425350)) (node (lf 1941733) (lf 1103512766159634536) (lf 1941733) (lf 1941733))) (node (node (lf 46731190509573) (lf 864785690750451723) (lf 7969849208440028119066) (lf 46731190509573)) (node (lf 105564995961004) (lf 8412679153700431380508) (lf 105564995961004) (lf 105564995961004)) (node (lf 119311307415701) (lf 963886874261880904) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023607) (lf 6125057697579801018376) (lf 2023607) (lf 2023607))) (node (node (lf 15944730714125) (lf 1026920779927552054) (lf 8191246171619522560036) (lf 15944730714125)) (node (lf 3825655861) (lf 8486466138791496826924) (lf 3825655861) (lf 3825655861)) (node (lf 999920078253867162) (lf 9150639022727563657306) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211543) (lf 8191327221019652587528) (lf 3211543) (lf 3211543))) (node (node (lf 99517413499013) (lf 128649974579211) (lf 7969885249331675054128) (lf 99517413499013)) (node (lf 12953575599) (lf 8412697181293080428596) (lf 12953575599) (lf 12953575599)) (node (lf 61029942616135) (lf 1103483074110750746) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227975) (lf 8560054939110678544396) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 5682272796012252938260) (lf 1138821)) (node (lf 8486322024707295297670) (lf 963886874261880843) (lf 7305793463174249873470) (lf 8486322024707295297670)) (node (lf 106115557171377) (lf 7822284278442500816950) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143297191) (lf 1103489671851704356) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000833945388945089052676) (lf 85771235328007) (lf 8560289131788860375062) (lf 81000833945388945089052676)) (node (lf 103915728511141) (lf 8633886960198017777692) (lf 103915728511141) (lf 103915728511141)) (node (lf 58829040083011) (lf 9150620990736868098106) (lf 58829040083011) (lf 58829040083011)) (node (lf 1958125) (lf 6124985639985762959368) (lf 1958125) (lf 1958125))) (node (node (lf 10256777031044682629126) (lf 1053936880133685292) (lf 972878680487821344) (lf 10256777031044682629126)) (node (lf 1387137825643986964) (lf 8633886968994110799916) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311441649815) (lf 1117021358502264904) (lf 119311441649815) (lf 119311441649815)) (node (lf 1810621) (lf 8560036922513145774088) (lf 1810621) (lf 1810621))) (node (node (lf 2080595991) (lf 1035930178205564986) (lf 8191183122324250886182) (lf 2080595991)) (node (lf 1531963) (lf 9150404814656219037748) (lf 1531963) (lf 1531963)) (node (lf 14967070935) (lf 1103509461182251016) (lf 14967070935) (lf 14967070935)) (node (lf 3293473) (lf 8781316788803793485836) (lf 3293473) (lf 3293473)))) (node (node (node (lf 872488965) (lf 3211615) (lf 855765297221861396) (lf 872488965)) (node (lf 7046733833) (lf 1035945571368353878) (lf 8781623064364780814404) (lf 7046733833)) (node (lf 14161600707) (lf 1116992771199696950) (lf 14161600707) (lf 14161600707)) (node (lf 8121032805) (lf 1103489672657010736) (lf 8121032805) (lf 8121032805))) (node (node (lf 1433739) (lf 864776894657298443) (lf 7305649328194964455450) (lf 1433739)) (node (lf 7449485359) (lf 8412553052910864777244) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 1116998268757835840) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 7231799291609604079624) (lf 2023669) (lf 2023669))) (node (node (lf 14563844233) (lf 98965375254580) (lf 8560036937906308562980) (lf 14563844233)) (node (lf 34638307581975) (lf 864785691287486508) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865737) (lf 1117019159478976588) (lf 66526426865737) (lf 66526426865737)) (node (lf 3285391) (lf 8560081958509419560968) (lf 3285391) (lf 3285391))) (node (node (lf 1297071879269613584) (lf 963875882702389312) (lf 7969903258232626429990) (lf 1297071879269613584)) (node (lf 855787295844221082) (lf 8633941016587685855284) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15369789603) (lf 1103473178103300116) (lf 15369789603) (lf 15369789603)) (node (lf 3506477) (lf 8559982881516640485388) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221601413) (lf 3457383) (lf 8560172037099036901396) (lf 13221601413)) (node (lf 90068884532267570048622602) (lf 1117018059967332359) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1026937276495052932) (lf 8634103147273783115830) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407546245323) (lf 1103500669115629636) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10134659219) (lf 1053928084040663068) (lf 7453277323980437848090) (lf 10134659219)) (node (lf 16040583343) (lf 1116978477548503068) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 8634103152771341254720) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 738665108095631368) (lf 8121147495) (lf 8121147495))) (node (node (lf 120407060603027) (lf 864791193073483830) (lf 8560081973902582349860) (lf 120407060603027)) (node (lf 105015642841239) (lf 963864884029259820) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558297154224275530) (lf 9150566962934502342742) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326221) (lf 7453367386077380771848) (lf 3326221) (lf 3326221))) (node (node (lf 15235113123) (lf 116553870278663) (lf 8560262121186212380714) (lf 15235113123)) (node (lf 35738356244535) (lf 1116991671688069172) (lf 35738356244535) (lf 35738356244535)) (node (lf 128108474425509) (lf 1103483073842315286) (lf 128108474425509) (lf 128108474425509)) (node (lf 3473723) (lf 7453223273088327909388) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9195012228) (lf 3473779) (lf 6493992586751244533782) (lf 9195012228)) (node (lf 24741897609229) (lf 774704902915325980) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166964805) (lf 1026922976333332538) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076833871) (lf 630578716770140168) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10537312403) (lf 94563100622859) (lf 7969885237237047148570) (lf 10537312403)) (node (lf 3557187603) (lf 8634058096983858167836) (lf 3557187603) (lf 3557187603)) (node (lf 9002984002601856041108) (lf 1053958868151468104) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2039929) (lf 7010501413119470108680) (lf 2039929) (lf 2039929))) (node (node (lf 1279039888305586188) (lf 1116992771199516683) (lf 6494019617145101828134) (lf 1279039888305586188)) (node (lf 8120639543) (lf 8634058105779951190060) (lf 8120639543) (lf 8120639543)) (node (lf 1810651) (lf 1103458883646619656) (lf 1810651) (lf 1810651)) (node (lf 3326231) (lf 8781695088973470040072) (lf 3326231) (lf 3326231))) (node (node (lf 810742502000967812) (lf 136348770959432) (lf 7969903263730184568880) (lf 810742502000967812)) (node (lf 12819325111) (lf 8486529193584326639668) (lf 12819325111) (lf 12819325111)) (node (lf 61029808365607) (lf 1103509462390210586) (lf 61029808365607) (lf 61029808365607)) (node (lf 3408201) (lf 7969786150348663422988) (lf 3408201) (lf 3408201)))))) (node (node (node (node (node (lf 90117) (lf 3244363) (lf 8560117989505461846028) (lf 90117)) (node (lf 1026919682631049348) (lf 125353654517836) (lf 7969876246530466807864) (lf 1026919682631049348)) (node (lf 7084410014100092207262) (lf 9150639001836842729524) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 108203214755541699262988326) (lf 134702522892320) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 614411) (lf 3408249) (lf 8191102048734865047574) (lf 614411)) (node (lf 1351106279510458380) (lf 8633850931400998748188) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 57729259986953) (lf 1116994970222952506) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503516619794991923246) (lf 6789032397843495747592) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14295474325) (lf 963864887317676076) (lf 765702099425329184) (lf 14295474325)) (node (lf 12148170899) (lf 9150638988642703196188) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 1053959967663112264) (lf 52232775721031) (lf 52232775721031)) (node (lf 13872496543862660726840) (lf 8560027915313891016712) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 846763051944411276) (lf 102259413696523) (lf 6789194543922755797030) (lf 846763051944411276)) (node (lf 106115288719541) (lf 9150638997438796218412) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832803997) (lf 1103472077786349576) (lf 14832803997) (lf 14832803997)) (node (lf 3293467) (lf 6124985642184786214924) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1204359) (lf 3178841) (lf 6789095454835348815892) (lf 1204359)) (node (lf 3825606695) (lf 1035944471588290644) (lf 8560181067388035842110) (lf 3825606695)) (node (lf 106115490054320) (lf 8633941017687197483062) (lf 106115490054320) (lf 106115490054320)) (node (lf 9076843046387410583718) (lf 1103478676869480486) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 85771370446980) (lf 126452897726475) (lf 855768595756744730) (lf 85771370446980)) (node (lf 130303739076749) (lf 819740899189112860) (lf 130303739076749) (lf 130303739076749)) (node (lf 128656485138570) (lf 981890277923422272) (lf 128656485138570) (lf 128656485138570)) (node (lf 1941737) (lf 8191020976244990836744) (lf 1941737) (lf 1941737))) (node (node (lf 12282224791) (lf 819754091852234763) (lf 909835981346619424) (lf 12282224791)) (node (lf 103916265447573) (lf 8043600165833586163756) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804653068439) (lf 1117009263874179148) (lf 135804653068439) (lf 135804653068439)) (node (lf 16510730462) (lf 7305676339897124077576) (lf 16510730462) (lf 16510730462))) (node (node (lf 6375858207) (lf 1116994971498381370) (lf 8560145025396877279270) (lf 6375858207)) (node (lf 1414164371814563866) (lf 8043618184630142189620) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1827033) (lf 1103472078054785036) (lf 1827033) (lf 1827033)) (node (lf 3408169) (lf 7231799293808627335180) (lf 3408169) (lf 3408169)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 6789149498030877360148) (lf 2483134469)) (node (lf 10920940896786848202788) (lf 1026940568519524363) (lf 8560199086184591867974) (lf 10920940896786848202788)) (node (lf 46734143692867) (lf 8634031089679745056822) (lf 46734143692867) (lf 46734143692867)) (node (lf 16712016103) (lf 1103486374658949176) (lf 16712016103) (lf 16712016103))) (node (node (lf 1140957193) (lf 85771235721244) (lf 6494001596149522546714) (lf 1140957193)) (node (lf 7449468967) (lf 8412580074508629049372) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 8634031095177303195712) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 693629111553441800) (lf 2023635) (lf 2023635))) (node (node (lf 118759605059732) (lf 1026919677798285323) (lf 7231889378995314442276) (lf 118759605059732)) (node (lf 93696104730988573316399126) (lf 8633941012189639344172) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136903762043093) (lf 9150548947436481200212) (lf 136903762043093) (lf 136903762043093)) (node (lf 3383707) (lf 7969822176946659196936) (lf 3383707) (lf 3383707))) (node (node (lf 3422871587) (lf 1026926277485690944) (lf 7010555475006696325162) (lf 3422871587)) (node (lf 12685107381) (lf 981883680853655604) (lf 12685107381) (lf 12685107381)) (node (lf 15772442787) (lf 1103490770289606676) (lf 15772442787) (lf 15772442787)) (node (lf 3424565) (lf 828739301008474124) (lf 3424565) (lf 3424565)))) (node (node (node (lf 73735) (lf 3457387) (lf 693636808134836246) (lf 73735)) (node (lf 129205167038635) (lf 1053968765970890854) (lf 129205167038635) (lf 129205167038635)) (node (lf 47834058006599) (lf 864793387868880954) (lf 47834058006599) (lf 47834058006599)) (node (lf 1071986469458690218) (lf 1103503967784779846) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 12013723795) (lf 810742500255236140) (lf 7305739400187512029210) (lf 12013723795)) (node (lf 4362477613) (lf 7896161312436369653788) (lf 4362477613) (lf 4362477613)) (node (lf 48933972254741) (lf 116553870311496) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 855758700152094728) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043492070650799079562) (lf 100064618446902) (lf 8781478931584518651940) (lf 8043492070650799079562)) (node (lf 9076653869361651925158) (lf 8043735273822407524396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610379350219) (lf 9150621006130030886998) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293455) (lf 7453376393276635529224) (lf 3293455) (lf 3293455))) (node (node (lf 3557138469) (lf 119855827861576) (lf 8560118009296671146032) (lf 3557138469)) (node (lf 11732412989545260630046) (lf 8634031088580233429044) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9003074085041039229124) (lf 1103503964563554326) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277119) (lf 7231871351402665394188) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 155659) (lf 3440973) (lf 8560172032700990390284) (lf 155659)) (node (lf 88859811120685952352403462) (lf 128649974611979) (lf 7453376419664914595896) (lf 88859811120685952352403462)) (node (lf 4362592305) (lf 7822257256844736544822) (lf 4362592305) (lf 4362592305)) (node (lf 131407277777095) (lf 134704670638112) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1663115) (lf 3506553) (lf 7305703369191469744150) (lf 1663115)) (node (lf 103915728511147) (lf 810733699665920028) (lf 103915728511147) (lf 103915728511147)) (node (lf 57730333745161) (lf 8043744288718243676218) (lf 57730333745161) (lf 57730333745161)) (node (lf 1958119) (lf 7453115184498247565320) (lf 1958119) (lf 1958119))) (node (node (lf 99516339626117) (lf 981879286095626284) (lf 891806189405683744) (lf 99516339626117)) (node (lf 12550824099) (lf 810742495758942252) (lf 12550824099) (lf 12550824099)) (node (lf 47834326425623) (lf 1053962166686400584) (lf 47834326425623) (lf 47834326425623)) (node (lf 1121531563521802424) (lf 6789149491433807593480) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 8117414155484147122316) (lf 954865384912748602) (lf 8560081975002093977638) (lf 8117414155484147122316)) (node (lf 136902151184567) (lf 819754093328646196) (lf 136902151184567) (lf 136902151184567)) (node (lf 12913148743045081579550) (lf 1103483072902791176) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3473693) (lf 7010429357724455305228) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335435) (lf 3359067) (lf 7453178241490100633620) (lf 1335435)) (node (lf 7046897703) (lf 1117009264881107028) (lf 7969885260326791331908) (lf 7046897703)) (node (lf 6644342851) (lf 963870381587365942) (lf 6644342851) (lf 6644342851)) (node (lf 66527500755045) (lf 1103503965637296166) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 385041) (lf 810733698323546123) (lf 972862187813208090) (lf 385041)) (node (lf 8707709976289488486540) (lf 8486322014807327686684) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 182524098199620) (lf 1116998268757803072) (lf 182524098199620) (lf 182524098199620)) (node (lf 130857723297968) (lf 675614713043927048) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 10134659209) (lf 864790093561856052) (lf 6272640672762163413028) (lf 10134659209)) (node (lf 9002857885867424759956) (lf 837764093523214380) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076770979996205891734) (lf 1053959967663112268) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 991297) (lf 6789194527430081380360) (lf 991297) (lf 991297))) (node (node (lf 12819095703) (lf 105558217064459) (lf 8191237165519779430438) (lf 12819095703)) (node (lf 105016045559963) (lf 864790089333997620) (lf 105016045559963) (lf 105016045559963)) (node (lf 6913040483) (lf 1103489670241091596) (lf 6913040483) (lf 6913040483)) (node (lf 3195179) (lf 6493947545257412608012) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630814725) (lf 3424613) (lf 7231916391796985692180) (lf 4630814725)) (node (lf 32438747504683) (lf 1053962168901124186) (lf 8781623065464292442182) (lf 32438747504683)) (node (lf 55531042086981) (lf 8486466144289054965814) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076604459) (lf 1103500668310323256) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288473609) (lf 981870486713761803) (lf 7453232287984164061210) (lf 3288473609)) (node (lf 12819243183) (lf 85767007830044) (lf 12819243183) (lf 12819243183)) (node (lf 6107586579) (lf 8486466149786613104704) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 6493947543058389352456) (lf 1728691) (lf 1728691))) (node (node (lf 32437673631771) (lf 1053941277911760948) (lf 8560054952304818077732) (lf 32437673631771)) (node (lf 105015777091751) (lf 963864884029227052) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885015) (lf 8486529211176512684116) (lf 16711885015) (lf 16711885015)) (node (lf 3260681) (lf 7231979435594699227144) (lf 3260681) (lf 3260681))) (node (node (lf 11476967587) (lf 1053947873035026443) (lf 8560081977201117233194) (lf 11476967587)) (node (lf 12953559213) (lf 1116991671688036404) (lf 12953559213) (lf 12953559213)) (node (lf 57731139018789) (lf 1103509461987557396) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359031) (lf 909804095509102604) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122439) (lf 3285391) (lf 7969687076654419230742) (lf 1122439)) (node (lf 8633859947400709554314) (lf 1117021358502264839) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217785703672605851654) (lf 8412580091001303466042) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941739) (lf 1103512764146368586) (lf 1941739) (lf 1941739))) (node (node (lf 7748434236364146507923) (lf 837764092583575563) (lf 8781478926086960513050) (lf 7748434236364146507923)) (node (lf 11879702701) (lf 8634031075386093895708) (lf 11879702701) (lf 11879702701)) (node (lf 1531272257522401300) (lf 126450682921032) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16712130743) (lf 972852292208558088) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286173) (lf 981884780365135883) (lf 8560172045895129923620) (lf 1286173)) (node (lf 9076653868811560468630) (lf 9150539918246993887276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245001371) (lf 9150612001129799385178) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195157) (lf 8781541966586139164680) (lf 3195157) (lf 3195157))) (node (node (lf 99517413499043) (lf 126452897726536) (lf 7969876242132420296752) (lf 99517413499043)) (node (lf 12953575611) (lf 8486466143189543338036) (lf 12953575611) (lf 12953575611)) (node (lf 9003074085041038983332) (lf 1103472078994309146) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195205) (lf 6789167508031340363788) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548883) (lf 3391829) (lf 8560181039900245147660) (lf 548883)) (node (lf 1035923583015338118) (lf 136347495530507) (lf 8781541992974418231352) (lf 1035923583015338118)) (node (lf 106115691421881) (lf 9150422830154240180278) (lf 106115691421881) (lf 106115691421881)) (node (lf 128108608413863) (lf 1103475378200330276) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 42334217674757) (lf 3416479) (lf 8560172038198548529174) (lf 42334217674757)) (node (lf 95119232770189) (lf 8043591149838238384156) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 9150548933142830039098) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 5682263782215928414216) (lf 16040943791) (lf 16040943791))) (node (node (lf 7822230220957683957892) (lf 1035922481355735084) (lf 855785088431357984) (lf 7822230220957683957892)) (node (lf 31339638464533) (lf 8043591158634331406380) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511405016791359471638) (lf 1117018059967332424) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007229) (lf 7453232278088559411208) (lf 2007229) (lf 2007229))) (node (node (lf 2214846487) (lf 1026922976333217803) (lf 7305739406784581795878) (lf 2214846487)) (node (lf 16711622837) (lf 8412535051706494795828) (lf 16711622837) (lf 16711622837)) (node (lf 1827031) (lf 1103492968507588616) (lf 1827031) (lf 1827031)) (node (lf 3211553) (lf 7969660049559096819724) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597603) (lf 3490139) (lf 765693303332274196) (lf 1597603)) (node (lf 7046832165) (lf 1026938372113596502) (lf 8560199085085080240196) (lf 7046832165)) (node (lf 14161584323) (lf 1053942375476953142) (lf 14161584323) (lf 14161584323)) (node (lf 8121032807) (lf 1103509463463952426) (lf 8121032807) (lf 8121032807))) (node (node (lf 647215) (lf 819740903416971292) (lf 6493992588950267789338) (lf 647215)) (node (lf 3288719403) (lf 837755297430192156) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 1026926274868248640) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 6493929528659879837704) (lf 811059) (lf 811059))) (node (node (lf 14563860617) (lf 98960878764043) (lf 7305658340891777351716) (lf 14563860617)) (node (lf 1499191) (lf 8412553061706957799468) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 1117012562409111628) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195139) (lf 7453277314084833198088) (lf 3195139) (lf 3195139))) (node (node (lf 10625612834976808796176) (lf 954868683447631936) (lf 8191246172719034187814) (lf 10625612834976808796176)) (node (lf 105015911211163) (lf 8043645206227906461748) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504023779) (lf 1103466581033435156) (lf 15504023779) (lf 15504023779)) (node (lf 3391789) (lf 7305604284502109274124) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221568645) (lf 3359079) (lf 7305793440084505690132) (lf 13221568645)) (node (lf 58827831861283) (lf 1035953267949748324) (lf 8781695125257353756746) (lf 58827831861283)) (node (lf 125358554259650) (lf 8634058111277509328950) (lf 125358554259650) (lf 125358554259650)) (node (lf 1630363545428901930) (lf 1103509464806129726) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1812111379) (lf 1035913685262712860) (lf 6789167515727921758234) (lf 1812111379)) (node (lf 16040452267) (lf 1026906483658915868) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 8486484164185122619456) (lf 14295916691) (lf 14295916691)) (node (lf 2007253) (lf 7453178234893030866952) (lf 2007253) (lf 2007253))) (node (node (lf 85232590957989897410068490) (lf 1116991671687872523) (lf 7305703376888051138596) (lf 85232590957989897410068490)) (node (lf 135802102669479) (lf 1053936877918814252) (lf 135802102669479) (lf 135802102669479)) (node (lf 2040025) (lf 8412697199984778100822) (lf 2040025) (lf 2040025)) (node (lf 3244301) (lf 8191210127429340741640) (lf 3244301) (lf 3244301))) (node (node (lf 12013854883) (lf 1116998270033264704) (lf 7453367404769078444074) (lf 12013854883)) (node (lf 12684992669) (lf 1026919677798481972) (lf 12684992669) (lf 12684992669)) (node (lf 1603336999258325028) (lf 1103473178237517846) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359035) (lf 6272631652368769122316) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3359091) (lf 1044917583901622294) (lf 1122313)) (node (lf 1417261) (lf 6641602571436743295004) (lf 1417261) (lf 1417261)) (node (lf 126457193447558) (lf 954865381221662778) (lf 126457193447558) (lf 126457193447558)) (node (lf 1941677) (lf 5460866824533992112136) (lf 1941677) (lf 1941677))) (node (node (lf 46732801187861) (lf 864785695783780396) (lf 8560145018799807512602) (lf 46732801187861)) (node (lf 1466419) (lf 8634040082585348653084) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 981901273039798344) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 6272631650169745866760) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888187405) (lf 1053942377423388726) (lf 8560181053094384680996) (lf 18143888187405)) (node (lf 66524279136309) (lf 8634040091381441675308) (lf 66524279136309) (lf 66524279136309)) (node (lf 999920078253801626) (lf 9150621013826612281444) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227927) (lf 8560262102494514708488) (lf 3227927) (lf 3227927))) (node (node (lf 125906229502117) (lf 128652189450312) (lf 8191246178216592326704) (lf 125906229502117)) (node (lf 12953575583) (lf 8486484157588052852788) (lf 12953575583) (lf 12953575583)) (node (lf 61029942616103) (lf 1103486372645683226) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260743) (lf 7231916387398939181068) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 6051225691885624573972) (lf 1204357)) (node (lf 3288653861) (lf 963886877818667092) (lf 7969876249829001691198) (lf 3288653861)) (node (lf 869299194305118384) (lf 7896071254737473241142) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 135805189808295) (lf 1103490771363348516) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000834017446539126980612) (lf 85770966892555) (lf 738675003700281370) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 9150395794262824747036) (lf 97318390243469) (lf 97318390243469)) (node (lf 58829979623499) (lf 9150639005135377612858) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040960177) (lf 6493920521460625080328) (lf 16040960177) (lf 16040960177))) (node (node (lf 10256777044239291965446) (lf 1116987274648551468) (lf 1044936275599491104) (lf 10256777044239291965446)) (node (lf 1387139475112755220) (lf 9150395803058917769260) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 122609976631495) (lf 963886874261880908) (lf 122609976631495) (lf 122609976631495)) (node (lf 134156258083004) (lf 8781397851398063046664) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 4228112411) (lf 1053944574500093963) (lf 8560118003799113007142) (lf 4228112411)) (node (lf 34638576050203) (lf 7084387492795500675124) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070879) (lf 1103512759717183496) (lf 14967070879) (lf 14967070879)) (node (lf 3359011) (lf 5682272791614206427148) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1409359877) (lf 3244383) (lf 882786895388737556) (lf 1409359877)) (node (lf 3825606665) (lf 1053959969877868630) (lf 8560289157077627813956) (lf 3825606665)) (node (lf 15235342531) (lf 7896161326730020814902) (lf 15235342531) (lf 15235342531)) (node (lf 7047258185) (lf 1103490772168654896) (lf 7047258185) (lf 7047258185))) (node (node (lf 1302663) (lf 864776899690758172) (lf 7453223280784909303834) (lf 1302663)) (node (lf 3154468903) (lf 9150422815860589019164) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 7896161332227578953792) (lf 7449731143) (lf 7449731143)) (node (lf 2007267) (lf 7305586267904576503816) (lf 2007267) (lf 2007267))) (node (node (lf 14564139157) (lf 954862082686615563) (lf 8781397866791225835556) (lf 14564139157)) (node (lf 65424633159703) (lf 7822284272944942678060) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549287205854937160) (lf 1117021358502264908) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3318163) (lf 8781442887394336833544) (lf 3318163) (lf 3318163))) (node (node (lf 1335331) (lf 981890280943468608) (lf 8560199068592405823526) (lf 1335331)) (node (lf 855787295844155546) (lf 9150449850652492824628) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15772475619) (lf 1103475377126588436) (lf 15772475619) (lf 15772475619)) (node (lf 3522861) (lf 8781343810401557757964) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074183301) (lf 3539303) (lf 7969885233938512265236) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 1117018060974129252) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1026937276495052932) (lf 9150611981338590085174) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407411962059) (lf 1103503967650562116) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10403094675) (lf 1116978478555529244) (lf 7969786158045244817434) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 954848888547278876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 9150611986836148224064) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 747672307484590088) (lf 8121147479) (lf 8121147479))) (node (node (lf 120409073885339) (lf 864791188308672523) (lf 7231952429390097743908) (lf 120409073885339)) (node (lf 100617327796375) (lf 1026915279751970860) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558297154224275482) (lf 8486529212276024311894) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162383) (lf 7969876220142187741192) (lf 3162383) (lf 3162383))) (node (node (lf 8338730055520019054755) (lf 116557292929096) (lf 7231952435987167510576) (lf 8338730055520019054755)) (node (lf 35738356244527) (lf 7896161325630509187124) (lf 35738356244527) (lf 35738356244527)) (node (lf 125909316706469) (lf 1103486372377247766) (lf 125909316706469) (lf 125909316706469)) (node (lf 3506491) (lf 7969732107153134878732) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1138699) (lf 3506547) (lf 6789140491931134230550) (lf 1138699)) (node (lf 26941055082509) (lf 7822194192156302082076) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259987013) (lf 1035930175722291258) (lf 57729259987013) (lf 57729259987013)) (node (lf 1648378493627318350) (lf 6051162634893771505672) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 12147925139) (lf 94567328743468) (lf 8560181047596826542106) (lf 12147925139)) (node (lf 3959873587) (lf 9150566931048665137180) (lf 3959873587) (lf 3959873587)) (node (lf 9003002017000365523092) (lf 1117009263874179144) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121032793) (lf 7231862342004387381256) (lf 8121032793) (lf 8121032793))) (node (node (lf 86322065875085) (lf 1116992772475125814) (lf 6789167522324991524902) (lf 86322065875085)) (node (lf 4362543157) (lf 9150566939844758159404) (lf 4362543157) (lf 4362543157)) (node (lf 14832853205) (lf 1103463281693196296) (lf 14832853205) (lf 14832853205)) (node (lf 3162395) (lf 5534689831825006821388) (lf 3162395) (lf 3162395))) (node (node (lf 1026919682631049378) (lf 116557292929100) (lf 8560262124484747264048) (lf 1026919682631049378)) (node (lf 12819325103) (lf 8634103146174271488052) (lf 12819325103) (lf 12819325103)) (node (lf 56631493189671) (lf 134701180551200) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457353) (lf 8560081960708442816524) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 7305766414088694906892) (lf 286725)) (node (lf 1368103) (lf 126452897726540) (lf 8191237175415384080440) (lf 1368103)) (node (lf 1581121) (lf 7084387493895012302902) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118569510) (lf 134702925594656) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1155211) (lf 3424633) (lf 6494019608349008805910) (lf 1155211)) (node (lf 1351104630041640972) (lf 9150359765465805717532) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 57730333745221) (lf 7896161328929044070458) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943847) (lf 7010393326728413020168) (lf 16040943847) (lf 16040943847))) (node (node (lf 12147925125) (lf 963864887586111532) (lf 828753594659684384) (lf 12147925125)) (node (lf 12550856883) (lf 6715425585324827770924) (lf 12550856883) (lf 12550856883)) (node (lf 52232775720983) (lf 1117010363385823304) (lf 52232775720983) (lf 52232775720983)) (node (lf 136904835801273) (lf 8781388844198808289288) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 990878240020267148) (lf 102263910105146) (lf 7305703377987562766374) (lf 990878240020267148)) (node (lf 12416639157) (lf 6863008549512073887796) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 1103473177297993736) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 6272559594774731063308) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335431) (lf 3227993) (lf 7010456383720266088468) (lf 1335431)) (node (lf 3288653833) (lf 1035944469373550603) (lf 8781541996272953114686) (lf 3288653833)) (node (lf 1597507) (lf 9150449851752004452406) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266164902) (lf 1103483074916057126) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 94567463469188) (lf 136348770959367) (lf 882790193923620890) (lf 94567463469188)) (node (lf 6936768500368374268044) (lf 7822239228152575868956) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128657491845258) (lf 1026926274868215872) (lf 128657491845258) (lf 128657491845258)) (node (lf 15906709681) (lf 8559955857719852957704) (lf 15906709681) (lf 15906709681))) (node (node (lf 14429708439) (lf 819754097556504628) (lf 999907975236206624) (lf 14429708439)) (node (lf 101716973625493) (lf 8412535047308448284716) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571270) (lf 981902372551442508) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16510730430) (lf 7453250292487068925960) (lf 16510730430) (lf 16510730430))) (node (node (lf 10671579287) (lf 105562176553024) (lf 7305793449980110340134) (lf 10671579287)) (node (lf 1414162721943142426) (lf 8412553066105004310580) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1810649) (lf 1103473177566429196) (lf 1810649) (lf 1810649)) (node (lf 3457321) (lf 6051225687487578062860) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630618117) (lf 3162467) (lf 7231871355800711905300) (lf 4630618117)) (node (lf 10920940896786177097736) (lf 1026940571136852058) (lf 8781560015069509140550) (lf 10920940896786177097736)) (node (lf 46734412161093) (lf 9150539923744552026166) (lf 46734412161093) (lf 46734412161093)) (node (lf 16712016101) (lf 1103489673193881656) (lf 16712016101) (lf 16712016101))) (node (node (lf 2214731789) (lf 954848891969896476) (lf 6789149501329412243482) (lf 2214731789)) (node (lf 7449600047) (lf 8486367050803601473564) (lf 7449600047) (lf 7449600047)) (node (lf 5704933395) (lf 9150539929242110165056) (lf 5704933395) (lf 5704933395)) (node (lf 2023603) (lf 6051225685288554807304) (lf 2023603) (lf 2023603))) (node (node (lf 118759605059720) (lf 1026919680415924276) (lf 7305676355290286866468) (lf 118759605059720)) (node (lf 105015777091763) (lf 9150449846254446313516) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564384981) (lf 8412697198885266473044) (lf 14564384981) (lf 14564384981)) (node (lf 3178761) (lf 8191183105831576469512) (lf 3178761) (lf 3178761))) (node (node (lf 6644097059) (lf 1035933474257109003) (lf 7305703380186586021930) (lf 6644097059)) (node (lf 12685107373) (lf 1026919677798449204) (lf 12685107373) (lf 12685107373)) (node (lf 8634112179769926238370) (lf 1103492969312894996) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3473717) (lf 855760899175350284) (lf 3473717) (lf 3473717)))) (node (node (node (lf 188423) (lf 3506539) (lf 6051225692985136201750) (lf 188423)) (node (lf 129205167055019) (lf 1117019160485757030) (lf 129205167055019) (lf 129205167055019)) (node (lf 56630151028807) (lf 864793388137316410) (lf 56630151028807) (lf 56630151028807)) (node (lf 1071986469458493610) (lf 1103509465343000646) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14161207443) (lf 819749699241558060) (lf 7453313352777456877594) (lf 14161207443)) (node (lf 3288702993) (lf 8043735265026314502172) (lf 3288702993) (lf 3288702993)) (node (lf 1531272257522516036) (lf 117653516157000) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2040055) (lf 882780298318970888) (lf 2040055) (lf 2040055))) (node (node (lf 8043618172539944263818) (lf 100064886882358) (lf 8560145024297365651492) (lf 8043618172539944263818)) (node (lf 9076653869361651925142) (lf 8412670155297269645356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610379350171) (lf 9150639020528540401750) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326223) (lf 7969885227341442498568) (lf 3326223) (lf 3326223))) (node (node (lf 6778363941) (lf 119856096297032) (lf 8781478938181588418608) (lf 6778363941)) (node (lf 106115691405495) (lf 9150539922645040398388) (lf 106115691405495) (lf 106115691405495)) (node (lf 9003074085041039229092) (lf 1103509462121775126) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309887) (lf 7305658327697637818380) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 286731) (lf 3457357) (lf 8781532961585907662860) (lf 286731)) (node (lf 127005338427555) (lf 128652189450316) (lf 7969885253729721565240) (lf 127005338427555)) (node (lf 4362592289) (lf 8043618185729653817398) (lf 4362592289) (lf 4362592289)) (node (lf 131407277777063) (lf 134705073340448) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1155085) (lf 3539321) (lf 7969786155846221561878) (lf 1155085)) (node (lf 97318390292621) (lf 810733699934355484) (lf 97318390292621) (lf 97318390292621)) (node (lf 12101532535098123534404) (lf 8412679170193105797178) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16040911023) (lf 7969624018563054534664) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108525670533) (lf 1026915282100977708) (lf 882802288551657504) (lf 117108525670533)) (node (lf 12550824083) (lf 810742496027377708) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 1117012562409111624) (lf 52232641372183) (lf 52232641372183)) (node (lf 1121530463204868280) (lf 7010510420318724866056) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 990895282651824268) (lf 963872580610506763) (lf 8781442903887011250214) (lf 990895282651824268)) (node (lf 16711622839) (lf 7822239241346715402292) (lf 16711622839) (lf 16711622839)) (node (lf 14967070935) (lf 1103486371437723656) (lf 14967070935) (lf 14967070935)) (node (lf 3490077) (lf 7231790286609372577804) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3391835) (lf 7969687075554907602964) (lf 1597579)) (node (lf 7046750217) (lf 1117009263874179083) (lf 8191246189211708604484) (lf 7046750217)) (node (lf 5033746499) (lf 981884780365283382) (lf 5033746499) (lf 5033746499)) (node (lf 57731273498697) (lf 1103509463195516966) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 647185) (lf 810733704162213916) (lf 1044919782924877850) (lf 647185)) (node (lf 8707709974640019669132) (lf 8633895967397272535068) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 182524098199564) (lf 954868679756578880) (lf 182524098199564) (lf 182524098199564)) (node (lf 974931) (lf 6051207670890045292552) (lf 974931) (lf 974931))) (node (node (lf 12416376981) (lf 864790088797028363) (lf 6494001601647080685604) (lf 12416376981)) (node (lf 9002839869819446395028) (lf 837764093791649836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061472918) (lf 1117010363385823308) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 25770786880) (lf 7010555456314998652936) (lf 25770786880) (lf 25770786880))) (node (node (lf 14966579351) (lf 105562445021248) (lf 8560172046994641551398) (lf 14966579351)) (node (lf 103916399583387) (lf 864790089602433076) (lf 103916399583387) (lf 103916399583387)) (node (lf 7181475939) (lf 1103490769752735756) (lf 7181475939) (lf 7181475939)) (node (lf 3309867) (lf 6789095450437302304780) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9463472261) (lf 3457381) (lf 7305703368091958116372) (lf 9463472261)) (node (lf 58826892337187) (lf 1117012563415990362) (lf 8560289158177139441734) (lf 58826892337187)) (node (lf 97926681079912863791333380) (lf 8634040096878999814198) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 58830516477995) (lf 1103503966845255736) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 3288604689) (lf 981870490002604060) (lf 7969741122048971030554) (lf 3288604689)) (node (lf 16040468655) (lf 954848888547246108) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 8634040102376557953088) (lf 14430150867) (lf 14430150867)) (node (lf 1108019663920054450) (lf 6789095448238279049224) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 50031738724379) (lf 1053941275965161483) (lf 6789194542823244169252) (lf 50031738724379)) (node (lf 105015777091735) (lf 981879282807144492) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885013) (lf 9150611997831264501844) (lf 16711885013) (lf 16711885013)) (node (lf 3326217) (lf 7305766411889671651336) (lf 3326217) (lf 3326217))) (node (node (lf 12013838499) (lf 1053947875249963072) (lf 7305739408983605051434) (lf 12013838499)) (node (lf 12953559197) (lf 954862082686812212) (lf 12953559197) (lf 12953559197)) (node (lf 1603338648727339076) (lf 1103512760522489876) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3408183) (lf 972854491231813644) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1237127) (lf 3309935) (lf 747680004065984534) (lf 1237127)) (node (lf 8633913991695816810634) (lf 1117021359509012586) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 98531217821735768226848774) (lf 8633941019886220738618) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906726117) (lf 1103509466550960216) (lf 15906726117) (lf 15906726117))) (node (node (lf 1220629) (lf 837764098019508268) (lf 7305766421785276301338) (lf 1220629)) (node (lf 12953460911) (lf 9150539909450900865052) (lf 12953460911) (lf 12953460911)) (node (lf 119311307530437) (lf 128649974612040) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023655) (lf 999873890375434248) (lf 2023655) (lf 2023655))) (node (node (lf 18143888236565) (lf 981884783653765174) (lf 7453376408669798318116) (lf 18143888236565)) (node (lf 1515577) (lf 8043744281021662281772) (lf 1515577) (lf 1515577)) (node (lf 120410684874907) (lf 8634112174264247173210) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227925) (lf 7969903241739952013320) (lf 3227925) (lf 3227925))) (node (node (lf 125905692565667) (lf 126453166161992) (lf 8191237171017337569328) (lf 125905692565667)) (node (lf 106115691372719) (lf 8634040095779488186420) (lf 106115691372719) (lf 106115691372719)) (node (lf 1892455) (lf 1103473178505953306) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 7453250294686092181516) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 7969903243938975268876) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 136348770959436) (lf 8781560007372927746104) (lf 1035927981061849222)) (node (lf 106115691421873) (lf 864791188845625398) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407143526567) (lf 1103478676735262756) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 42334217805837) (lf 3383707) (lf 8191246163922941165590) (lf 42334217805837)) (node (lf 130303739125925) (lf 8412526031313100505116) (lf 130303739125925) (lf 130303739125925)) (node (lf 58829174317131) (lf 9150566947541339553850) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040911023) (lf 666607513789169672) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237015) (lf 1035922481624170540) (lf 891813885987192864) (lf 1237015)) (node (lf 1387139475112869924) (lf 8412526040109193527340) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 122610110881991) (lf 1053968763756265544) (lf 122610110881991) (lf 122610110881991)) (node (lf 1941725) (lf 7969741112153366380552) (lf 1941725) (lf 1941725))) (node (node (lf 4228128799) (lf 1026922978950807610) (lf 7453313359374526644262) (lf 4228128799)) (node (lf 16711688377) (lf 8486322028001467220020) (lf 16711688377) (lf 16711688377)) (node (lf 14967038111) (lf 1103500665089097736) (lf 14967038111) (lf 14967038111)) (node (lf 3244321) (lf 8191020978444014092300) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 792714901499150356) (lf 7158066364012550996100)) (node (lf 3825508361) (lf 1035945571099918422) (lf 8191327254005001420868) (lf 3825508361)) (node (lf 15235326147) (lf 1116992771199664182) (lf 15235326147) (lf 15235326147)) (node (lf 7047274569) (lf 1103512761998884906) (lf 7047274569) (lf 7047274569))) (node (node (lf 81605370723245044590002182) (lf 837755296490422283) (lf 6789140494130157486106) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 7896044218846057807900) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 1035933474257207360) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 6789077433839769534472) (lf 679987) (lf 679987))) (node (node (lf 14564139159) (lf 98965375221812) (lf 7453232293481722200100) (lf 14564139159)) (node (lf 31339772698647) (lf 8633913990591875072044) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882133) (lf 1035953265466703948) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227907) (lf 7969786148149640167432) (lf 3227907) (lf 3227907))) (node (node (lf 1297054836638056464) (lf 963875882433953856) (lf 8560181054193896308774) (lf 1297054836638056464)) (node (lf 102816351084699) (lf 8412580087702768582708) (lf 102816351084699) (lf 102816351084699)) (node (lf 15772459235) (lf 134700106776596) (lf 15772459235) (lf 15772459235)) (node (lf 3440941) (lf 7453178237092054122508) (lf 3440941) (lf 3440941)))) (node (node (node (lf 10000375941) (lf 3408231) (lf 7969876226739257507860) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 1053967664244621323) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 116561454579844) (lf 9150566945342316298294) (lf 116561454579844) (lf 116561454579844)) (node (lf 1630361895557480490) (lf 1103490773510832196) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1812127763) (lf 1035913685531148316) (lf 7453250302382673575962) (lf 1812127763)) (node (lf 12819226791) (lf 1035913683047874588) (lf 12819226791) (lf 12819226791)) (node (lf 14698602707) (lf 8634058116775067467840) (lf 14698602707) (lf 14698602707)) (node (lf 2007221) (lf 7969687068957837836296) (lf 2007221) (lf 2007221))) (node (node (lf 102815008792731) (lf 1116991672963498036) (lf 7453277329477995986980) (lf 102815008792731)) (node (lf 135802102669463) (lf 1116987273641525292) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794139) (lf 8486484176279750525014) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 8560145008904202862600) (lf 3260685) (lf 3260685))) (node (node (lf 15235080355) (lf 9060319304) (lf 7453376411968333201450) (lf 15235080355)) (node (lf 7084401006900703232156) (lf 1035926877187440692) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1603338648727093284) (lf 1103475377260806166) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3391803) (lf 6789140486433576091660) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4899086345) (lf 3391859) (lf 6125057705276382412822) (lf 4899086345)) (node (lf 26941055131685) (lf 6715389547731715719196) (lf 26941055131685) (lf 26941055131685)) (node (lf 126458200121478) (lf 963872580610621498) (lf 126458200121478) (lf 126458200121478)) (node (lf 15906676909) (lf 5534653800828964536328) (lf 15906676909) (lf 15906676909))) (node (node (lf 10182836931262867980292) (lf 94567060275244) (lf 8560172040397571784730) (lf 10182836931262867980292)) (node (lf 3691421747) (lf 9150548916650155622428) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406084) (lf 1026937269984591944) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577781943) (lf 6493992579054663139336) (lf 16577781943) (lf 16577781943))) (node (node (lf 1279039888305635348) (lf 1053942377691824182) (lf 8781541981979301953572) (lf 1279039888305635348)) (node (lf 4362543159) (lf 9150548925446248644652) (lf 4362543159) (lf 4362543159)) (node (lf 990912328639266970) (lf 9150639028225121796196) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277079) (lf 8781623031379431981064) (lf 3277079) (lf 3277079))) (node (node (lf 125905692565637) (lf 136348502523976) (lf 8560181059691454447664) (lf 125905692565637)) (node (lf 105015911309487) (lf 8634058110177997701172) (lf 105015911309487) (lf 105015911309487)) (node (lf 57731273252903) (lf 1103489671180615706) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293511) (lf 7305703363693911605260) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 6125012668180596998164) (lf 1335429)) (node (lf 3825524773) (lf 981901273039798283) (lf 7453376422963449479230) (lf 3825524773)) (node (lf 106115624304824) (lf 8043645207327418089526) (lf 106115624304824) (lf 106115624304824)) (node (lf 9076870068535266394310) (lf 1103500666968145956) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81000834017453136398098442) (lf 102263909990407) (lf 747682203089240090) (lf 81000834017453136398098442)) (node (lf 130304007577765) (lf 6863008536317934354460) (lf 130304007577765) (lf 130304007577765)) (node (lf 99739700883462732043010058) (lf 105558217130048) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1958121) (lf 7231790284410349322248) (lf 1958121) (lf 1958121))) (node (node (lf 84023517546408279781031942) (lf 1116987273641295883) (lf 891817184522125344) (lf 84023517546408279781031942)) (node (lf 101716973740197) (lf 7084369473998944649260) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211661586583) (lf 981901273039798348) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577847519) (lf 6494019600652427411464) (lf 16577847519) (lf 16577847519))) (node (node (lf 6375596059) (lf 1053944576715079738) (lf 8781478932684030279718) (lf 6375596059)) (node (lf 32439015923739) (lf 837768491569725492) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967038111) (lf 1103463281961631756) (lf 14967038111) (lf 14967038111)) (node (lf 3227943) (lf 6051207673089068548108) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483101701) (lf 3277151) (lf 891794094777696276) (lf 2483101701)) (node (lf 7046897713) (lf 1117010364392734806) (lf 8781650085962545086532) (lf 7046897713)) (node (lf 14161633475) (lf 8043735279319965663286) (lf 14161633475) (lf 14161633475)) (node (lf 8121032777) (lf 1103503966308384816) (lf 8121032777) (lf 8121032777))) (node (node (lf 1433735) (lf 85770967253020) (lf 7969732114849716273178) (lf 1433735)) (node (lf 4228243499) (lf 864776895194464284) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 8043735284817523802176) (lf 7449862223) (lf 7449862223)) (node (lf 2007251) (lf 7969669054559328321544) (lf 2007251) (lf 2007251))) (node (node (lf 14564139145) (lf 963869285632622644) (lf 6494019616045590200356) (lf 14564139145)) (node (lf 93696104730989123407855654) (lf 7896071249239915102252) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549304248486510664) (lf 8043744303011894837332) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3350935) (lf 7231952413996934955016) (lf 3350935) (lf 3350935))) (node (node (lf 2617548835) (lf 981890277923356683) (lf 8781559997477323096102) (lf 2617548835)) (node (lf 846779546229620890) (lf 98961147363380) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15504007363) (lf 1103483073708097556) (lf 15504007363) (lf 15504007363)) (node (lf 3309873) (lf 738667307118886924) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221666949) (lf 3359083) (lf 8191246162823429537812) (lf 13221666949)) (node (lf 102816082665643) (lf 1117018059967332363) (lf 102816082665643) (lf 102816082665643)) (node (lf 125358554259588) (lf 8634112154473037873206) (lf 125358554259588) (lf 125358554259588)) (node (lf 131407411962027) (lf 1103509465208782916) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 12013707411) (lf 1116978477548142603) (lf 8560081968405024210970) (lf 12013707411)) (node (lf 1450033) (lf 963856087936237596) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 8634112159970596012096) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 765686706262507528) (lf 8121147447) (lf 8121147447))) (node (node (lf 120409073901723) (lf 864791193341919286) (lf 7305739405685070168100) (lf 120409073901723)) (node (lf 105015642742935) (lf 1053936877918847020) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224209946) (lf 8634103164865969160278) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211535) (lf 8191237149027105013768) (lf 3211535) (lf 3211535))) (node (node (lf 1351717) (lf 116557561364552) (lf 7305739412282139934768) (lf 1351717)) (node (lf 35738356244511) (lf 8043735278220454035508) (lf 35738356244511) (lf 35738356244511)) (node (lf 130307766132933) (lf 1103489670912180246) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522875) (lf 8560027917512914272268) (lf 3522875) (lf 3522875)))) (node (node (node (lf 106507) (lf 3539315) (lf 6789149499130388987926) (lf 106507)) (node (lf 11068262641749675245580) (lf 7895981168451274506268) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 40136939708425) (lf 1053944574500208698) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503516619794991923246) (lf 6124949611188743929864) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14295408787) (lf 954857688062918700) (lf 8560199061995336056858) (lf 14295408787)) (node (lf 12282405043) (lf 9150611967044938924060) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834291348) (lf 981902372551442504) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8121032761) (lf 7305649318299359805448) (lf 8121032761) (lf 8121032761))) (node (node (lf 103914386186389) (lf 864793387331960843) (lf 7010528451209908797478) (lf 103914386186389)) (node (lf 66524816023605) (lf 8486529189186280128556) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832853149) (lf 1103464381204840456) (lf 14832853149) (lf 14832853149)) (node (lf 3195163) (lf 5682263784414951669772) (lf 3195163) (lf 3195163))) (node (node (lf 1026915284114751620) (lf 119856096297036) (lf 7305766438277950718008) (lf 1026915284114751620)) (node (lf 12819325087) (lf 9150611980239078457396) (lf 12819325087) (lf 12819325087)) (node (lf 61029808136231) (lf 134701314785312) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490121) (lf 7010591487311040937996) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 548869) (lf 3375437) (lf 8560145011103226118156) (lf 548869)) (node (lf 3691372583) (lf 126450682920971) (lf 8560172056890246201400) (lf 3691372583)) (node (lf 35738356228129) (lf 837769591081353270) (lf 35738356228129) (lf 35738356228129)) (node (lf 128108608643271) (lf 134703328296992) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1269899) (lf 3449251) (lf 7453250300183650320406) (lf 1269899)) (node (lf 1351106279510409228) (lf 6715425576528734748700) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 48933166948361) (lf 8412670162993851039802) (lf 48933166948361) (lf 48933166948361)) (node (lf 1958123) (lf 7231754255613330292744) (lf 1958123) (lf 1958123))) (node (node (lf 14295408773) (lf 981879285827190828) (lf 882796790993436704) (lf 14295408773)) (node (lf 12282388643) (lf 6862999537914772619308) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 1026940568519524424) (lf 48934106488855) (lf 48934106488855)) (node (lf 1121531563521933528) (lf 6272640657369000624136) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 990895282651873428) (lf 102263910137914) (lf 7453277330577507614758) (lf 990895282651873428)) (node (lf 136901614297269) (lf 7084369478396991160372) (lf 136901614297269) (lf 136901614297269)) (node (lf 12913148743045081579550) (lf 1103475376321282056) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3391773) (lf 6493920523659648335884) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597575) (lf 3277145) (lf 7231817312605183361044) (lf 1597575)) (node (lf 7046832167) (lf 1053958870097805396) (lf 8560262132181328658494) (lf 7046832167)) (node (lf 4765294659) (lf 100060658991158) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 1103489671985922086) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 94568470126730) (lf 774704900767711243) (lf 891797393312579610) (lf 94568470126730)) (node (lf 8707709976289488486564) (lf 7896026204447548293148) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1053962173196812426) (lf 1035933474257174592) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1941681) (lf 8781316786604770230280) (lf 1941681) (lf 1941681))) (node (node (lf 14429905047) (lf 837768490630152203) (lf 1044943972181000224) (lf 14429905047)) (node (lf 103915996881045) (lf 8633895976193365557292) (lf 103915996881045) (lf 103915996881045)) (node (lf 8191327264458147414166) (lf 1026938369496236108) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16510599358) (lf 7969759126551875895304) (lf 16510599358) (lf 16510599358))) (node (node (lf 12819095707) (lf 105557948629003) (lf 7453367402570055188518) (lf 12819095707)) (node (lf 105016045559987) (lf 8633913994989921583156) (lf 105016045559987) (lf 105016045559987)) (node (lf 14899970264) (lf 1103475376589717516) (lf 14899970264) (lf 14899970264)) (node (lf 3522857) (lf 6125012663782550487052) (lf 3522857) (lf 3522857)))) (node (node (node (lf 2483200005) (lf 3375461) (lf 7305658332095684329492) (lf 2483200005)) (node (lf 10920940896786848186376) (lf 1035947767908483083) (lf 8191327255104513048646) (lf 10920940896786848186376)) (node (lf 55530505183301) (lf 8043744286519220420662) (lf 55530505183301) (lf 55530505183301)) (node (lf 136355080093924) (lf 1103490772705525816) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 3288473613) (lf 954848888546885643) (lf 7010510430214329516058) (lf 3288473613)) (node (lf 11879702699) (lf 8633941003393546321948) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 8043744292016778559552) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 6125012661583527231496) (lf 1859795) (lf 1859795))) (node (node (lf 118759605043336) (lf 1035926879670681652) (lf 7453250307880231714852) (lf 118759605043336)) (node (lf 101717107957927) (lf 94563100852268) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885015) (lf 8634058127770183745620) (lf 16711885015) (lf 16711885015)) (node (lf 3211529) (lf 8560117987306438590472) (lf 3211529) (lf 3211529))) (node (node (lf 87650737709102135901454371) (lf 1035933476740448320) (lf 7453277332776530870314) (lf 87650737709102135901454371)) (node (lf 12685107357) (lf 1035926877187407924) (lf 12685107357) (lf 12685107357)) (node (lf 1876069) (lf 1103500665894404116) (lf 1876069) (lf 1876069)) (node (lf 3506485) (lf 882782497342226444) (lf 3506485) (lf 3506485)))) (node (node (node (lf 319495) (lf 3539307) (lf 7010456384819777716246) (lf 319495)) (node (lf 129205167022243) (lf 1117019159478976523) (lf 129205167022243) (lf 129205167022243)) (node (lf 56630687899719) (lf 7822284280641524072506) (lf 56630687899719) (lf 56630687899719)) (node (lf 1062978719843958954) (lf 1103512763877933126) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 12013756563) (lf 819749693805658123) (lf 7969822186842263846938) (lf 12013756563)) (node (lf 11215908654132681342992) (lf 8412670146501176623132) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1531272257522515988) (lf 119852807848008) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130791) (lf 891787497707929608) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043618171440365453450) (lf 954863185621057590) (lf 7305793448880598712356) (lf 8043618171440365453450)) (node (lf 9076626847213796245654) (lf 8486457131592242069548) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510733373595) (lf 8486529214475047567450) (lf 121510733373595) (lf 121510733373595)) (node (lf 3490067) (lf 8191246156226359771144) (lf 3490067) (lf 3490067))) (node (node (lf 6778429477) (lf 125353386082376) (lf 8560145030894435418160) (lf 6778429477)) (node (lf 106115691405487) (lf 8043744285419708792884) (lf 106115691405487) (lf 106115691405487)) (node (lf 9003056068993060733092) (lf 1103512760656707606) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3350935) (lf 7453232280287582666764) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548875) (lf 3490125) (lf 7453376395475658784780) (lf 548875)) (node (lf 127005875298467) (lf 136347495530503) (lf 8191246182614638837816) (lf 127005875298467)) (node (lf 35737953509409) (lf 8412553067204515938358) (lf 35737953509409) (lf 35737953509409)) (node (lf 135805324288199) (lf 134705744511008) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 42334217707533) (lf 3187075) (lf 8191147084731138834454) (lf 42334217707533)) (node (lf 130304007577771) (lf 7822230220953321111580) (lf 130304007577771) (lf 130304007577771)) (node (lf 99135754527523827993837576) (lf 8486466146488078221370) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1958063) (lf 8559919828922833928200) (lf 1958063) (lf 1958063))) (node (node (lf 117110136348821) (lf 1026915279751708683) (lf 891809487940616224) (lf 117110136348821)) (node (lf 6863008549520194945170) (lf 7822230229749414133804) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511432038939215151174) (lf 1035953265466703944) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007277) (lf 7231871349203642138632) (lf 2007277) (lf 2007277))) (node (node (lf 1302559) (lf 981886979388424203) (lf 7010591501604692099110) (lf 1302559)) (node (lf 12953526453) (lf 7896026217641687826484) (lf 12953526453) (lf 12953526453)) (node (lf 1827035) (lf 1103489669972656136) (lf 1827035) (lf 1827035)) (node (lf 3522845) (lf 7305577262904345001996) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3440987) (lf 738671705165398036) (lf 1335443)) (node (lf 3825606693) (lf 1117009265149542484) (lf 8560181070686570725444) (lf 3825606693)) (node (lf 13356277955) (lf 1026920777310076982) (lf 13356277955) (lf 13356277955)) (node (lf 7047274597) (lf 1103512761730449446) (lf 7047274597) (lf 7047274597))) (node (node (lf 385031) (lf 819740903148535836) (lf 6125057707475405668378) (lf 385031)) (node (lf 8707709976289488437388) (lf 9150404801462079504412) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1495237412451287052) (lf 963875879145537600) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974899) (lf 6124994647185017716744) (lf 974899) (lf 974899))) (node (node (lf 14563860629) (lf 864790093830291508) (lf 6789149506826970382372) (lf 14563860629)) (node (lf 9002857884217955877012) (lf 7896044227642150830124) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 1026940568519524428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162371) (lf 7231916385199915925512) (lf 3162371) (lf 3162371))) (node (node (lf 14966841503) (lf 954868683179196480) (lf 7453376409769309945894) (lf 14966841503)) (node (lf 105015911276715) (lf 7822284277342989189172) (lf 105015911276715) (lf 105015911276715)) (node (lf 7181492323) (lf 1103500665357533196) (lf 7181492323) (lf 7181492323)) (node (lf 3326251) (lf 7010456379322219577356) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000343173) (lf 3506533) (lf 7305739396888977145876) (lf 10000343173)) (node (lf 58827831877675) (lf 1117012562409111563) (lf 8781650087062056714310) (lf 58827831877675)) (node (lf 125908377182403) (lf 9150548930943806783542) (lf 125908377182403) (lf 125908377182403)) (node (lf 1630363545429098570) (lf 1103509464403476536) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1204243) (lf 1026906483658555403) (lf 8560036932408750424090) (lf 1204243)) (node (lf 11745452199) (lf 963856087936204828) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 9150548936441364922432) (lf 14698586323) (lf 14698586323)) (node (lf 2040053) (lf 7010456377123196321800) (lf 2040053) (lf 2040053))) (node (node (lf 85231410240267290920763402) (lf 1053941278180196404) (lf 7010555471708161441828) (lf 85231410240267290920763402)) (node (lf 135802505339063) (lf 1026915279751938092) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777877) (lf 9150621005030519259220) (lf 1777877) (lf 1777877)) (node (lf 3178765) (lf 7453340364479616499720) (lf 3178765) (lf 3178765))) (node (node (lf 15235063971) (lf 1116998269764829248) (lf 7453313361573549899818) (lf 15235063971)) (node (lf 12685058221) (lf 963869282075770932) (lf 12685058221) (lf 12685058221)) (node (lf 1603338648727339044) (lf 134700240994326) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3424567) (lf 1044912086343483404) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1368199) (lf 3342703) (lf 792716001010778134) (lf 1368199)) (node (lf 8633913990596238000266) (lf 1117021358502264843) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 98531217821735768159698950) (lf 9150449853951027707962) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726061) (lf 1103509466953613406) (lf 15906726061) (lf 15906726061))) (node (node (lf 29139004465171) (lf 864785695515344940) (lf 7453340374375221149722) (lf 29139004465171)) (node (lf 12953460909) (lf 8043744272225569259548) (lf 12953460909) (lf 12953460909)) (node (lf 117112149942421) (lf 136347495530568) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023639) (lf 1044909887320227848) (lf 2023639) (lf 2023639))) (node (node (lf 18143888236557) (lf 1026920777309929483) (lf 7969885242734605287460) (lf 18143888236557)) (node (lf 35737953558581) (lf 8412679162496524402732) (lf 35737953558581) (lf 35737953558581)) (node (lf 999920078253867210) (lf 9150621008329054142554) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162391) (lf 8560199052099731406856) (lf 3162391) (lf 3162391))) (node (node (lf 125906229436579) (lf 128651921014856) (lf 7453376415266868084784) (lf 125906229436579)) (node (lf 12953575607) (lf 9150548929844295155764) (lf 12953575607) (lf 12953575607)) (node (lf 65428391796839) (lf 1103475377529241626) (lf 65428391796839) (lf 65428391796839)) (node (lf 3211591) (lf 7969759128750899150860) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3473749) (lf 8560199054298754662412) (lf 1106053)) (node (lf 1035927981531652230) (lf 963886877550231636) (lf 8781695115361749106744) (lf 1035927981531652230)) (node (lf 106115691389105) (lf 864791189114060854) (lf 106115691389105) (lf 106115691389105)) (node (lf 127008828350631) (lf 1103483074781839396) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 80999653353768227677749252) (lf 3178881) (lf 8560181045397803286550) (lf 80999653353768227677749252)) (node (lf 130303739125901) (lf 8486313007608072929308) (lf 130303739125901) (lf 130303739125901)) (node (lf 50032947060803) (lf 9150611983537613340730) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040960233) (lf 6051198663690790535176) (lf 16040960233) (lf 16040960233))) (node (node (lf 10256632915856606773254) (lf 1053936877918584843) (lf 909828284765110304) (lf 10256632915856606773254)) (node (lf 1387139475112869908) (lf 8486313016404165951532) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122610110881943) (lf 1117019159478976584) (lf 122610110881943) (lf 122610110881943)) (node (lf 1941693) (lf 8191102041038283653128) (lf 1941693) (lf 1941693))) (node (node (lf 6375612447) (lf 1035930175722176523) (lf 7969822193439333613606) (lf 6375612447)) (node (lf 1116998273120780468) (lf 8633895980591412068404) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1826975) (lf 1103503963624030216) (lf 1826975) (lf 1826975)) (node (lf 3277089) (lf 8559955859918876213260) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1089541) (lf 3162463) (lf 828743699054985236) (lf 1089541)) (node (lf 7046897701) (lf 1035945568885194763) (lf 8560262135479863541828) (lf 7046897701)) (node (lf 13624729795) (lf 954863182198439990) (lf 13624729795) (lf 13624729795)) (node (lf 66527500738633) (lf 1103483075587145776) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302667) (lf 837755301926486044) (lf 7010501423015074758682) (lf 1302667)) (node (lf 4228259887) (lf 8043618171436002656284) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 1053947873035124800) (lf 7449731147) (lf 7449731147)) (node (lf 1666396739890462770) (lf 7010438362724686807048) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12416360585) (lf 98961147199499) (lf 7969741127546529169444) (lf 12416360585)) (node (lf 30239992635415) (lf 9150422824656682041388) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882121) (lf 1117018059967332428) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260675) (lf 8191147077034557440008) (lf 3260675) (lf 3260675))) (node (node (lf 1297071879269629968) (lf 963875879145439243) (lf 8781541983078813581350) (lf 1297071879269629968)) (node (lf 855787295844221098) (lf 8486367063997741006900) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15369789635) (lf 1103472078591655956) (lf 15369789635) (lf 15369789635)) (node (lf 3457325) (lf 7969687071156861091852) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074117765) (lf 3424615) (lf 8191237155624174780436) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 1053967666459263076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 125357547602052) (lf 8486529194683838267446) (lf 125357547602052) (lf 125357547602052)) (node (lf 13355938164155175485482) (lf 1103492972534120516) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 82814444134824463330082835) (lf 1053928081825431559) (lf 7305703371390492999706) (lf 82814444134824463330082835)) (node (lf 16040452263) (lf 1053928081825792028) (lf 16040452263) (lf 16040452263)) (node (lf 14430134467) (lf 9150566950839874437184) (lf 14430134467) (lf 14430134467)) (node (lf 2023543) (lf 8559982879317617229832) (lf 2023543) (lf 2023543))) (node (node (lf 120407194837147) (lf 837769595577647158) (lf 7969786163542802956324) (lf 120407194837147)) (node (lf 105015642841255) (lf 954857684640301100) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909840411) (lf 8634058128869695373398) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 7305793433487435923464) (lf 3293453) (lf 3293453))) (node (node (lf 12013887651) (lf 9328754760) (lf 8781541985277836836906) (lf 12013887651)) (node (lf 1564735) (lf 1053941275965358132) (lf 1564735) (lf 1564735)) (node (lf 128108474425541) (lf 1103478675795738646) (lf 128108474425541) (lf 128108474425541)) (node (lf 3440955) (lf 7010501415318493364236) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740205138888510980100) (lf 3424627) (lf 6272631657866327261206) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 774704902646890524) (lf 26941055131661) (lf 26941055131661)) (node (lf 1035945575395639430) (lf 981886979388538938) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 5682227753418909384712) (lf 1957999) (lf 1957999))) (node (node (lf 10182981046450943836164) (lf 94567328710700) (lf 7453376403172240179226) (lf 10182981046450943836164)) (node (lf 3959857203) (lf 8486484144393913319452) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834406036) (lf 1035944469373550664) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577650871) (lf 6789140484234552836104) (lf 16577650871) (lf 16577650871))) (node (node (lf 1279038238836817932) (lf 1116992772206690358) (lf 8560262117887677497380) (lf 1279038238836817932)) (node (lf 66524816023607) (lf 8486484153190006341676) (lf 66524816023607) (lf 66524816023607)) (node (lf 999919527894007962) (lf 9150639029324633423974) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293463) (lf 8560289124092278980616) (lf 3293463) (lf 3293463))) (node (node (lf 125906229436549) (lf 136347495497739) (lf 8781541988576371720240) (lf 125906229436549)) (node (lf 105015911309471) (lf 9150566944242804670516) (lf 105015911309471) (lf 105015911309471)) (node (lf 61029808365639) (lf 1103500666297057306) (lf 61029808365639) (lf 61029808365639)) (node (lf 3342663) (lf 7453277316283856453644) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 6272586620770541846548) (lf 1597573)) (node (lf 2617548809) (lf 1026937272333533268) (lf 7969885257028256448574) (lf 2617548809)) (node (lf 106115624304816) (lf 8412580088802280210486) (lf 106115624304816) (lf 106115624304816)) (node (lf 9076870068535266394278) (lf 1103509463061299236) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 95118293049477) (lf 9060319243) (lf 765696601867157530) (lf 95118293049477)) (node (lf 103915728511117) (lf 7084369465202851627036) (lf 103915728511117) (lf 103915728511117)) (node (lf 99740291179273090748661770) (lf 954868679756546112) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040927409) (lf 7305577260705321746440) (lf 16040927409) (lf 16040927409))) (node (node (lf 10671546515) (lf 1116987274916986924) (lf 891820483057057824) (lf 10671546515)) (node (lf 99517816152213) (lf 819749695013699628) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068487) (lf 1026937269984591948) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577716415) (lf 6789167505832317108232) (lf 16577716415) (lf 16577716415))) (node (node (lf 4228112407) (lf 1116994971229945914) (lf 7305766428382346068006) (lf 4228112407)) (node (lf 1414164371814629418) (lf 837768491838160948) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14967087321) (lf 1103466580496564236) (lf 14967087321) (lf 14967087321)) (node (lf 3260711) (lf 6272568601973985820684) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 909808493555613716) (lf 4630585349)) (node (lf 7046832137) (lf 1117010363385823243) (lf 7969903275824812474438) (lf 7046832137)) (node (lf 15235375299) (lf 8412670160794827784246) (lf 15235375299) (lf 15235375299)) (node (lf 15638257893) (lf 1103509463866605616) (lf 15638257893) (lf 15638257893))) (node (node (lf 1433759) (lf 85771235688476) (lf 8560027925209495666714) (lf 1433759)) (node (lf 7449468971) (lf 864776895462899740) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 8412670166292385923136) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 8191029983444245594120) (lf 2007219) (lf 2007219))) (node (node (lf 101165137297544) (lf 981883680853491723) (lf 6789167521225479897124) (lf 101165137297544)) (node (lf 93696104730989123407855638) (lf 8043645201829859950636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549304248486494280) (lf 8412679184486756958292) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3514795) (lf 7305739390291907379208) (lf 3514795) (lf 3514795))) (node (node (lf 2885984291) (lf 981890281211904064) (lf 8560262118987189125158) (lf 2885984291)) (node (lf 855786745484361882) (lf 954862082686779444) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15504007331) (lf 1103486372243030036) (lf 15504007331) (lf 15504007331)) (node (lf 3375413) (lf 747674506507845644) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221798021) (lf 3391851) (lf 8560181044298291658772) (lf 13221798021)) (node (lf 129204361732267) (lf 1117018061242564708) (lf 129204361732267) (lf 129204361732267)) (node (lf 1630279) (lf 9150620988537844842550) (lf 1630279) (lf 1630279)) (node (lf 131407411765419) (lf 1103512763743715396) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14161191059) (lf 1116978478823964700) (lf 7010591495007622332442) (lf 14161191059)) (node (lf 3288719405) (lf 1035913683047907356) (lf 3288719405) (lf 3288719405)) (node (lf 8043744303020015894674) (lf 9150620994035402981440) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986798679) (lf 792708304429383688) (lf 7986798679) (lf 7986798679))) (node (node (lf 120409073868947) (lf 100064618414134) (lf 7453313358275015016484) (lf 120409073868947)) (node (lf 135802505322647) (lf 1116987273641558060) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558295504352788506) (lf 9150611998930776129622) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244303) (lf 8560172030501967134728) (lf 3244303) (lf 3244303))) (node (node (lf 3020202019) (lf 117656804573256) (lf 7453313364872084783152) (lf 3020202019)) (node (lf 35738356211759) (lf 8412670159695316156468) (lf 35738356211759) (lf 35738356211759)) (node (lf 128108474179749) (lf 1103490770423824406) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162431) (lf 6789149493632830849036) (lf 3162431) (lf 3162431)))) (node (node (node (lf 221195) (lf 3252619) (lf 7010510428015306260502) (lf 221195)) (node (lf 1351106279510458404) (lf 8043555121041219354652) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 57730333745223) (lf 1116994970222919738) (lf 57730333745223) (lf 57730333745223)) (node (lf 1648378493627121710) (lf 6272523563778688778248) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 117110136283283) (lf 954857684640038923) (lf 8781559990880253329434) (lf 117110136283283)) (node (lf 12550840499) (lf 8634112140179386712092) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 1026938369496236104) (lf 1761367) (lf 1761367)) (node (lf 8120901689) (lf 7453223270889304653832) (lf 8120901689) (lf 8120901689))) (node (node (lf 103914386186381) (lf 864793392365174842) (lf 7453250308979743342630) (lf 103914386186381)) (node (lf 8120639541) (lf 9150611975841031946284) (lf 8120639541) (lf 8120639541)) (node (lf 1810645) (lf 1103466580228128776) (lf 1810645) (lf 1810645)) (node (lf 3244315) (lf 666609712812425228) (lf 3244315) (lf 3244315))) (node (node (lf 1026919682161262724) (lf 125353386082380) (lf 7305793459875714990136) (lf 1026919682161262724)) (node (lf 12819292335) (lf 8634112153373526245428) (lf 12819292335) (lf 12819292335)) (node (lf 108203214782563847118798918) (lf 134701583253536) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162443) (lf 7453313345080875483148) (lf 3162443) (lf 3162443)))))))
set_option maxRecDepth 524288 in
private def p40370 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a6a946c0892519029604280a48bcb1b442f2432d8daa0cb2197c6d5065d084603782108947022c251421980de086210ac06f0429084e0378212842f01bc10b4271811209c2134c08904d109ae044826a84db02241365269811249a2137c08904dd1c1e367870689ef1b4c27b412980da04a2051c0850145028604280a0814f021405345e38da2178a2f5c6d10bd5179e36885e68bd31b442f444fd8da613f227cc6d309f113d636984f489f71b4c27d432b8daa0caa198c6d506610ca636a83288e131b3c384470b8d9e1c2a92fc08724bd058e043816282c3021c0b04167810e059a23ac07108e94ace37392b2a4fb1b5493e5387886e49e292cc06f24b14e16150871aa7070b64060538180fe034c0b6814ea6ff170401a5345850a40fe3e287b790e21eda0c2c3cb054d060e0c2871903053f2e7e5816f02da3e427e5cfcb02e240fa9a0c19b268a4d040d9537d809a49ba9a2c19b00ce0ce49a2537b881206da9bcc5df08ad11de0388476a6ef0f141dd53758d0e1ca23f2c83f0fc94dce11182291e6520163f388048ef7223c3bd537180fa031c13d8043012d045e0688116a637021c0d480c0a5ff00cc22d526b824203aa3b0c08924d502d63b080b480f3009400e80788ee74c6c04d475f80c602d4031875f10fe1dcc97f536f881206ca9b6c081264d4dae19c8738a6d31fb43a2536780de184c23a53658fde20064488800a6c70224981c2c70181129604584a48fe302d498181188eb702d43ad875f111e21fc3a287f100ee001c234536180de0b24060535f8072026a3b2c76501694d760918364a6b71d6c05a4875912621d435b535980c600fc24480768fc721ac3f15357a60a1dfa97dc015016a4bec39947ad907e1eb29aac1cb05551fde3f387f6a6a74b4c999531ba63602d29a8c05705264d3e0e581f88ebb1d7405a534d83924c029a5c05b039207e29a4c0630186025c03b93478e921d4a9a2c0d5022d09561cd8254a5cf01bc9735343810209523e0c8930f811f5644987d4a6834c143ca533f87ae4cb23abc7ad107e1d5a99ec29b05e14c86042829b26414cee16482108f4b21c43d25339825a107239fc73f10314b9e16492e6a64b0bdc0f19324905b224c4164885910e22123b1c7630169204e4498812a66f0bdc18b533585ee0e82999c2f706291dae3b588910e8d4ba605b92e8a6630534996532f864a07e2996c2f726491ea644787a8a65707042fe820a8f3b21fc3ce53298f2a1d2643f8748a64f019405a930302394c9618a92c507411f4e44a87d28f831f0418a475191221d42991c5cf25df1adc9778846a643015c05047ab91221eaa98fc19102de4c7605a809926371d6c447874ea633021402680a08e7b1fdc05a873d0ec94c5e3af80b4a62b02d4235875f0feb21fc3f847a18f4220fc3fa5313885a1434237531180ca1ce2987c05124dd1ef63de80b4a61b0684985c065022d4c2604580c0a60f4c0c05a47398e7202d2982c87f0ee54c0e3b9887f0ebd1ce639c87608f7b1d8c173873b8e761ef23b7c88f0edd4bae05a92eb0e894c0616a878180de0d2c108477590d61e0239cc7390eea045a97fc2110666045a97ec199022d1df6448877c8fdb223c3f652fb91221d7297cc1b3016a4bac3c84165810e0592398c0b50eb61cc497bc79103691e7e3ba886b0f3d4bd63b7888f0e894bce3c992f191221daa977c89510e5080e0448202894f022c25352ed8e761e8242fc89310bd080e168826c83f707ec00e820282d3021c0708168a5d7223c3ad52e980aa0282973c1c904214b9603782d50392084a971c01f006607e2970c05324dd4b7e04381688fa31a2c39247418e821f42962d2c50fa54b760e981d50d991cfe39f888aa5b7049c1b352d9829a05d296bc0ed02814b5618b92d391064b4644987c0a59f1b54967450f8dbe119c28752cf85fa0caa966c6eb0d9e0e2c38552cb839a00d2964c3c702024b223e5c8950f954b2636782ff07260caa963c6d3099a15142c1810309ed4b1644a87bea587130c27352c185ea082419e487790ee1ada40ac887102920ae41588950f094afe37287248e871d0c4158558a57b156c1d092bb9066210c3ed52b989ca156495bc811256b225441552b38d9e190c38352b1829a0e92957c58103114ab62ad92ab8d6e20bc4438876a553143c408881d912a2072953c3b907760c2c13552a1a5421b323e1c8870f854a9617680c0a547131c2ad52a1805e00c42e2529f83b20b4c135529d879a1c6a94dc2d104d14a66167826aa52f14cc94ac4c109c94a4e00d803108a94a461dc83bd251f02240e582d104d54a360e5829104d14a2e1f583b8a513148428d80eaa50f10dc2505285811610dc2535283878a0ef23efc88f0fbd11ce1e5871a88e301c423986f308e14a063f9927f90d61dd2307c4730c0f181c30786cca4fb0f0c17f8328839b07340e786cc8a4f1bcc293927b80e211ca93cc07108e120de44788368e1b1b3c38652778d9e1b9438544a181161282296c52d0d86149a93ac5a10e3549ce0458431094149c6038842f08e549be0358078a4db07dc0f78034a4d70b4c136526983a209a2933c49b0ca54996441884991262122931c6cb0d8606940d38364a4c3126c2af525f81d2058a92ec4d109a600d292dc2fb07b20e7a92cc1d1059e086292bc20906ea090a92ac4670919) (ReplayFast.packedGroup 6 0x1c2aa3cc43724f551de2e6845d90962182229c453003e1172a3ac43108a950f6322943ca8e71f2418a54718d9217a2a37c57b099e13daa36c2ff077951ae40988490b9a1ac42725469899e13eaa33c1f3065d51961c78330a8c71bdc1b25461899a13e2a2fc6c70bca178c02f843308a9517626684f6a8b70f2438d545985fa0cb2a2bc3c90655515642987b0a8a74b1499b545184c64a0aa27c8150fad51362da8660a88b15f4533c15b0ae129862dc85b70069291e267856e944b1b0c2b74a078d8217a2451c2eb018115862b08a611061194e1e2871a8ac301fc0418653097e15842af8a468ac3158432986c30e461a1ca2288a300f6136c50384a30ae5281e36187230d1e1c9c0d380c0932f1a3c06046538ac2194c391868f0e4e5114451807b0182069c2b88a25148d194e3728a670ac251343298729140e201c3e9872b132d5136432880f140d512e087832e946f040c27b456180fe020c2c2858f0b26291c51b84c70ac151260798176a88f1eec1424a25a88a01fc04194250aba157c5128585097e131c51b86ef0a82149493884f4a88b01fc04185790afe291ca128a24938b0bbc20f4997932e2712a21c2630cc55106168928ca87f04ec0c3543d8b6a17924cbc07f01020f5c1d183eb132d50ee13183b6a8732034418543785ee0e92a1ac2d3039609aaa19c083010250a2a18c88510c150be38f83b8a85b06bca15c3f10181194e04180810ca5281e041807d140d50a62d6865494c301f44068083140f12b450346538cee194c3438a60a84f19cc23954258986157aa11c80d0f15508604184b71085507e00d81f8a83b10bc93c541b80b2028aa0cc39b07c5505e192805b03fd50560208065018a504c08b876f0e9d504e0b98096a8230adc20483e0a81f1b5436881fea81b16ec3304773818e12a40228772a81716040c65409807e11f42359407a6d201da8f8d1eb23e2121c8f451eb88fa12048f55405809a028aa01c1a501c20582a00c56924bd4ffe3778724a7fb067c19c930aa7f713542bc858d0add4e9e21793a6a76319b49d853f982c20594074856e800b1d443d58004a6ff170c9bf45c58b8a1b329fbc5830e354fd63788722a7e710ec21c86cca7e30f4419453ef907a16229f6c89108a94fae431882f0ab14fa62618558a7cf05ac18880f4a7cb203c3e353e385fa0ca29dac0d327694f8603681ab01814f7e20c871aa7bb1bbc2c98726a7b701dc9a3d3470131445e0b79116a5ef1dbc97b53d9803249ba9ebc5b50bc54f560d582cb082e0d3420153d38cd64f463438664a79f013c93753cd84e6225a9e5c6a70e354f2615f9316a78f06bc20153c587d2030214ec29d0532199c36481cf0b6a0cac0ff53c385964f060d780c0a77f06bc9c153bd884e11a29ddc0d902514ee60d5806d27054ede0da80990ea21e4a9dac047062603d29d9c89108b14ec62da86668ea71db43a953af8cd6199a9d6c16f03694eae217851524f1224e3a4876d260a224c03b4757819a05cc0208756a7530bdc1cf475784ee1d5a9d3c52124f14e9618e81fea74704643cf820aa74349fc00a539f8d461c6a9cec42f08a94e6e0e681fca7331b3c38d5397a65a03d29cac76f0ed14e4e286811ca723496c9c7c7dd0d6d4e3627180f6a6af04649ab8150a71705b40da5349a692100a9c2c42f08ed4d7e39b87bea6b7100c377934985b21c8a154c6ef0e450a96154871705494cbe0fc81cf0ccd4cae2028396800b025c0028256a63f10bc22b5313885e116244bc097112a1d523abc0970eae095a44ac7970369224e07b85330231224621a84330d990a8e1519384911f0ffc0604887a5ea4bf243fc40305b221f637785930e4521ee3e587be8fc3130c22284e486d31eac3f0436186c21b141b447a18f4211aa3afc06f0ebd21e625e86808ee701f43b94877818a4c7a307c0710c1d149e293852884ab020412a487380d24caa438c4b5262521be03e9348822f064c08b486d80e20302435c07d26bd21a602d932e80ef018c03b414f80fe053a04dc07d0135095e040825682a301fc0a8415380fe054a235c06908d5025e03e8096893f020c24f446980d211a2237c06908dd11b6034846c8417019c105411d80ca047208cc0650231046e032811a893b020c24e409980fa026204ec07d0139096e040825a84b3020412c4863910e21da42bc88710ad208644388208f9f221c3e7484b910e212a404c89310111ece44987b28f0f224c3c3473590fe1cd2412c87f10491db643f876c8b63223c2d84843911e4d6a397c88f0e5d1ffe44788688fd3223c3ff47dd8fd21f723e4c7e90f911eee3f487ba8f4f1fa43d3478f8fd21e3a06bc84301ad20ce42188329033210c40c480f9086203a3fec8430ff91e36421878c90bb21c4431485990e22162406c87110191fee43887fa909b21c44264737912a1cda0e3c895038d214e44a885c908b225442947e78fce21ba420c7e7108120a63f38828907f20fc436483d90d620f2413c86b104d1e5e43587968e67224439947eb91221faa396c8970e591ade43e86b68f3721ec35b476790f21ada39bc8730d6d16c642285b0838f1e6c0e340d78ece035a00ac73700291cd639a80148e671ccc00a472f8e5e00529c4c39b03360af41f052fd81aa019497e538183224e0299dc06f26754a7e044929ea533022494c529b8112)) (q (ReplayFast.packedGroup 6 0x3ee4a30903929e2444c7fe857701ae0db41c793d5072a255446f8a51029a4cb40ee81e3054a247a06bc0b71f72518481c94f1005204a42bb86ef29de237c4bd8a5105f605341d087db1066035c35686e10abe156c53485850e461a44538849b1429035e7dc94f128c240e405b80290252444ca7788df12f60bec7fe857714a205341d087db0f1a1f643db87d70f9e212c08a808b010a00640448087067e0d0c06b81771f6a3ea4076842b05ba10541898fa5050e247c14e8a7104560dc432685cf12aa07cc52f431381da0774189833112a910ae0438089010a3ea4045801908463eac38b83cb0792247c13a824f1f4a4cbc53840d79f7240e405b80290252444ca77897b05f60454a78946111be15dc528814d07421f5c3e78343067e1f6c3c680d702ea0dc405b8029025253bc4aa83c901da0cac36580b7005204a4a77822901da021c761813325c242ac27c90a509c628ba06bcfb9207202dc0148129222653bc4bd82fb022a53c4a3088df0aee29440a683a10fae1f3c1a1833f010e05cc06b837112aa08a474983c9261e0cc206bc0c528c240e405b8029025253bc46f81731f7225ec17d811529e215dc528814d07421f5c3e78343067e1f6c41988150fba2294045807b0112021c09590251d923b4c15d81c106e225540848a2f098613a435b80d70ab610ac0228197096a4bea812d4612072237c7dc897b05f60454a7880b7005204a42bb8a51029a0e843eb87cf068608a419f4ffd805202dc0948115010e5434a7788df12f60bec7fe950f07421f5c3ed87cf10663f1409590251d9e52cc528951504520d0aa8ac6ad0dae156ca89c5850e4d54462c2855aaa1f00a405b8129029a15dc5284ffd810a021c7fe550d872a237c0968fc4aa170214043909d203a05cc7d355098796021400c8089005611cca83d40f0559541633982aaaa07093c1d286512a0321743ec54fb909a1732867c1e5292d427e3198209219d407e0428089010e3ea484f8173203d40e681c94f187ae53c299cc3d727b940e681c871528c23ee401480b7025202e4044802b22264ce4459887d29f64f4434588a911b2086446a869d049e18cc1049180a9f71c6438a808501120bbc1555339816e00a40948fb92072444c99c94fb27aa3f3aa7fc14d14953f3e2a48fcea9f700a405b81290aee1bbc99c871501160224a7d86670b7619943638721005a152493d8524a9f7021438a871901120aac01480b70252022c04394fb12da23a44ba814d049e435424d8964a9f7045417d86dd29f61f3419f836d084515de04580870aed53ee04587d507420e7c0a694f5049e4fec52554f581164fec48553d1811602249e853399f8a409638c93389ffb3ff486f4fc5810a021c7e29024a07300a405b94fb0a9204a2492c37906fe24927e2d4f5207205c47e254fd8faa1f32a7dc0b70052428ea7c8128a04b4094851545b8daa516aa7cc5930b4d53de01480190daa1b4c08954b38116021c26a8574a8c300a405b812927ba02dc05c8403255f0f3481a50ad879a107281ac085010e4aba7dcc029016e04a47dc88b7215a51840969034a8c33ee445b8085010e060a856c085010e04bc0c14fb9805202dc0948549016e00a40948fb9206b444c7e7c87d0b26169c350871908453ee6a7b8929005202dc0968131026a04a405c80190056021c1088fb91f9e40d4079817113163b0c84e9461043e08b484d94b3215940d674a9031044a53e481a4fcf9252021400c802b1efe39e47df80f3043e08b44c58fbd1f9e52cca304fb9810a3ee40b6816f1ce63e0c11294f91f0d3ee64948085003200ac04394fb01e605cc4c58fa71cee518410f822d1f4a52cc7dc54fb810e3a4c80e8225204253e69ea93dca9ef0e4c1c794f31345409681281731f5d53d60b6816f1f1553ce395897e9f9b05c47e654f1805202dc9ee8128a9df1ba42a5870a8aef13542cc8576a22702dc01481290172100c9ee4ffd9ffa05bc88954ed859e074410952f5a6b24bd498554eb85925392a74c0590149075e0eb81d90d99539e04082b30ec553960e48212a9c702941e980a2a9c3019c0de872ea9bf17f423654dd81aa1fc2a6dc083096a210aa6cc0c7019a39e2a6bc055051a0292a6ac1a707660582a69c2c7051253460e58268a99f533c79c82292315533e11e822304763c62a61c06d2985533626a8a66a99716b42e954c9a976030404383bc93ff53244ea844913fd5326225844513cd531e2d585af18b1501ea038468a98b1284334482990521d32a61c0710a5952d637494b4a983155c24e54b58a8e52d2a5fc19901aa053aa5ec2cb08054e36024938c8cff192c33f54bb81120b4406054b9a4e63e423b5c48709c61dac03b54b781a203547be476b8ed603daa5ac5930a511fc603287f0a967177c0ff54b180be00d2a57c5bd0dea1b32a56c2b3037e09d412b54ab897617c423554a980f2084aa53c1a501c204a2a52c51508e94c1e0c993070235528e17e83d1065552860d383b305a2100aa4fc3b32535527637583870e15508e04a84b1284605daa4dc3e5060a0edaa4cd3c30845525e2d585cea92b211442353238b564c8aa49c553292316042d3548f82020caaa46c109071e0caaa45c57f0e3552262bf84f4a90f1bac3228708a90b13542b8548381b60582a40c4cf09e951fe169928ca8fb19ac38d547b872a) (q (ReplayFast.packedGroup 6 0xf34081818a853b035c1ca829d0856401c50188e905f60db405c80190056021c10886a5255e22a47e28fc10792104c0fc88e3062603b409b9087062e15dc3df890b0fa605341d08343067e430c1188ec69f83022c00c802b010e3f0448086d30aee1c6c485814d0cd619c447d891903fa126c86590bb043643627e0c2fb0dba022c04488fb2042427c0a690b71f82204495a873724c216a49d78918a16f14c429a94f91209427e8bf890aa043022c04384bf098615d44854fc58dba3f142bf89009f8b22a400c802b010e13848438fc50a6a24141c794f503f2238c0a680f32a16408410d901a9f8b0db47e0881911161c0c31e88f69f830e3c47180f309ce130426194f512091a9650180b90832105c015821111d24abc454831329ee421c2bb890b029a522c04580870d4a19ac3388919122223ec24d863921f90c4e7e08fc507360c4a824c5cf206721343e25007885623b4501c3cb010a0224177950493230bd418b442b81ae02e4015842b12ae084495788b71322421c5014a458af245fa501c273003200ac4c38095071e07e449481e3010a021c7d28f8102da3ef24c8c273010a006401586d30aee15fc4c890070e360f24209841903f224a40f18a451406261c04a8f9d06723f42803c2730116021400c802b0cd619c44ce899503fa261c0f28fd7812a126c7ec4faf8afe1504a2e4fab896e3ac634088d1907e1d8a326d02f02de3e02215c0d7255e19340158273003210ac75880b90056084400c808922563eac468913c9f57021c04490b1017200ac10884171f553ac605c802b042202240f18faf200e3ac478382390462460435491789d630214044821f1fae3ac473f84171e423b7419c816f1165401e09b838f1f8222b27d7c0190112021c860821f24de3b22522c089010e427c85848d1844a49bc779464d91a21c5406b8395053a4abc05c802b042209cc045808500320224127864d082e29149d8866503fa1a7c3428faf0736401c80fc6330c72294a803d00704f245927d7c273005600640fe80b9042202140438faf12e218e40f290be9f5f3ebc13c8343216d3ebe7cd8fa706723eba522c97511b2407c189857f210d0c4e042808706263f12326c24f11a21c5495780b900560844139808b003202248198a450c9a07f443493b112ea2364a85820914c618fc34586aaa0674abc127871527a2407e2bc932e9faf087c10d8f1c9f7302140448fe902e241227d5d141213e22ca4fec8c3029a27f2525d2d126652916042808704f209d47d54a039fae09dc8a748d181ae4abc05c802b042209cc00c88d10792104c20c81f9140622cc456926f2261280e1398019005623441e481f90832104c06b92af011602245018a451f823f1480f839b276228243264a4584e6006401583c903f2106420980b90422421c09b857712da44c44a04a0384e6006401581f91f720534501864c9413078c0f289449407078c49c48d181ae0e5414e92af04e600640158a091406292c2aa88d11f82093c335867103fa295c5228a0c91a302e401582111166234433588d891a30bec127903307ae0e7c3eb884b0ce2234431c910383ca41962d685cea067022c04490651185292e06b8395053a4abc5048a03206645fc525501f9f82093c80f4a4b919a292c1278fc0a0674abc3358a08a03f022c043911314953f06044901f1f8205bc0b890329f83407c04280891f0a05b47e0509f810a02247e9816f220528260458019011200ac043871b0d7a1b5435d94f7281e15d433393d51412250484f8a4aa7ab0064015940f0daa022445688d9213f078c1278e1294130214043814d1b3e36cc0b98de89407421c2bb8137005609cc43480b9042202140438a03116625b40a68965012a51847d24a03a10e15dc09b802b04e621a45018a090cd64f527dcc0850112021c0a680950c9a3eac13a8fa89413280c015827310d2421c2bb8087082e1a9434d866b0e4a1bb47dc88c313fa28240a6909e9f730224522824f03ca4502522c085010e2364997809503ca3e92501c02b04e621a409b90870aee03b404580891f72105c338866b140629148328a569f73107c1eb866b010a021c7dc824f11b2283499780950c9a51867d3821f1ced3ee617d839f0fb61e3433888d1148a0224043814d02ee3ee432653d581120794326932f049e44f4779822522554cbea7f88d8a64b1b2419751318112078c3269141073644c477c8225229d45068a09077067244aa8e8c49b0ab115de04580870af615da14ec0d713460a7495788df029a29442bc89a301ae0a7495788df029a29448bfc08b010e444e2c78572a10f00a400c838f02254196127849b23a2421c19c917ea0c716b4127903989361952812c4e720330c5c7fec7c910353ee613d90d08c9b021404480871f4a42c413b90b28aef133c2ba429d8aee0a741b6838f264a25522bbc29d12f602e401580870aee08441a181e3071e25522bbc273003200ac215c38f03f10a764bd82fb06da02e40458019011200ac48f83cb053a0f5c1c7821112aa10ac0ee81ff062a4ec433a87bf14e2542495a857927ba29445208a15098e4982215c0850112021c156867514be079c1a1d0af0672419219fc3391d52087c8324313aa160ce480c906302e63e6a14ec3cb06da0214044838f12aa4cb40ee81e7055a19d452f40d7816e021401480890252) (ReplayFast.packedGroup 6 0x3d9c23c8f5d240b169c82ec027002e13cc22a4f459d4601ac82e85a302763d1250fc9ff13f6111c50f51ed8de254b282ecea320ba11f403885a323d9417675185a320b947b609d920ea0bb153c82e50618d5247b282ed0570276481282bc027002e1152753cf4708f63cf2751c06b00e23a8cac5905c9d473a8c23e84811d4e418482b958f804e005c2a784549d4f01acac541c580d601bc74c82c3056a3a9c34f8e9a838707140e18736ab1b1c0c39b88809d4701ac751958b80da56262d18140ab0f1bb4313473f8e7e1c0aac2c7f30fea49fc98b800b0231560e2d985e4ab031b1c360852aaa7b54f478c487780fe21daabfc5df282d1896968831a8c4318943608620aa435484244847d242154868ff8483240d3f26038806f232608b4a9086a924211d4e0b987529f673ecc85381711f913ece0b9816d1f6555f601380172af719c422b55398dda54e2abcc42d093955de2fe8680aa9301bc0358f1500c23dd4aa482c31d6155d60f39332aae739e474a8e7302de3a4a73cd5731cf205c4761557382e605b473b557183d217523a9c0990ea603daab7c66b094555b616182b51e921a7c795553b878e54eaab5c6e50e1155a633885e2aacf16ac2e655658982143aab1c3cb2ac30bbc211555f93b603cc45e555d8dd60e2c384555b8cea1c6aaacc36d24ed555e1ca9276aaab1bac1c6870aa813109ca04555380e201bc0358f112aa344cc1189184aa9f4d7c18a554d8436087c79a554b92ae525aaa4c07100d63dd42fe8f64aa8f0bd40f385ab292e1b849775545944608244b3554380da01ac756821b1d6555061c981feaa7f01b40358ebf06723d4aa9ec21b1e7154ee2be815b030d54e6038806f0d161892a9bc28905e154d61f595338782107aa98c57d0e3554be7fe9336aa5b01bc03683f9060a0daaa95c225043e4532a94d4710651549e037806d05fa0d9aa92c07100de16cc311552380e201ac79f821f22b95486038806b1e7e08948ee551f80de01b41f78360aa3b009c2b384a0aa0f1c4ca835411832a5042a8dc3052a330f141dc5517884e11e423444f9803e009c016803324ba13e2a8ac61329c94be60ca840725f1543e37887248ad315a496f550da5ba08421f1c1a3058a0f8aa85c19901aa0472a84c43f0d9953fe2b5928685770aec10548d180ba115a3f3c17b29051ebe0cf811c8cfb01a42fe80830c96070446882570f5e1f9c33e48d185ca234433e54f782fa520aa7ac1892816036c96f54f18cb652ce21f84a2a9371504a7c547f90ba193aa3bc85d106151d642987bea8c30f04a4d45c98f7e1f2439b888d0b921c0aa2ec06d00d60502956c2fb029a4ab29eac8330ab54f461e0871aa75f1a2c997c6ed0e45473e2688456a31b11248bfc5ad0b99409635686af204945961c294a2a2bf1bc41f78726a26313542b794790a5d44ae22386370b99444e38b841ea1fb1c5c38a8189030e015405250eb8b6a4ec4a3f8660a1c318b42d585cd09564366407884ea19717942f1805f28e9430e2da825f0cc543062d694770c9d03fe18180ff065d42fe2d6884710a6193a85dc1e505c60a1a85bc54f28dd42d602c80a0a13f3c2c8c8847d2325421e501818aa0f745ec8ca864b23393f561bc82092335261e2d689658b9e255ea398850924b0214044867503e60ab244ec5510e15081e22084f88317062c49289a312ae0de4103829d11da021495788b7130e0254801863d1309081e14e818b124a268c476895701ae02e40428019005608441bc8965040e08244cc926f0c7e26540fe81e51dee3f54061907b010e42d4045915f1332227403d81990d163eac8b1496591da0214044917b1fbe09dc334c6a923050cd6325918c83170a7446192af12ca062c14e891f11be035c05c808b010a02240158087142a0254843824f14e22914528814d066a08642dd86910cd1421e0428089010e3ea481bc14d148a2942810c3d70fa31bb43e8500787920ca27e2c1e50ba928363eb83a093fb10b497d496d805608424b2c18b12f6249614e88c2919b153493b48c38dca0c4e2a9870a8317062c95783131166230c522896c918705340428089010e408c4ba824f1f5202544b2431381ae0a740c58313255e23342bf88c2919b15dc36992af124a15fc95788cd0e3524962bb866b2041233638b83c9119a021404389fd012a3f144928fac93fb4f4450648cd8112021c127900712720dcc4fe90d28627062c9578313119a0a7406b917f2046408681b9021265e093c80350378112021c4fe8379141a093c8695021817202140158087012a084419a48cd853a230e8bf88c3119a408446c90238cd64f42810c08b0112093c8114313853a062c957808b011215e4189824f20422334461902389360de48e75021849e0224043900713fa0de48695007810a022404a83791fd50c4e95785790e2a0c4a19acfad1f360cd47d3431386263f169e8932e86270a749e88a0d06f20c4a7e0c44b11d31e6c471c81909c922a640c879a8d4b19c438d442b8d0a1aaa19fc2092189062e474829d03160de4957833f11510d0e81b902302de3e2219fc8fb06260534522890a8627022c042802d0032021c7d690e509521154870418b853a02e4042802b010e15dc48582110afe062c474837901160224043814d21a643948628209122a1a2c875864b123219ac332418b9152)))) (q (q (ReplayFast.packedGroup 6 0x3c2c09d8e98a08b285c038806f208a412c8c9813b208d412e8258489208a285c03890530b4a417c8278e470e3645a48b783272a4545be01180170a9e044a8b4c017004a0f4c1e881f92a45417e038905f00e204ec35482252099417e09d905ea0a7412c244904520a6415403886a320bd414e84b80710d465482825d045212e285c03891ff0276414a420c58710821de2822ca17212e11f48b49045027645a423e909700de464411286a923b5411603790450d5208948255169890611f484b8a1700e2548409d9058a12f563c50b505d80da01ac0cb81a11d55416e9f787f2a0ab04ec50b4f79849e496a7a1c07100da1b1c360852e9e7b02ec01192df078e058a775c81b0f920c6a51ac06d00d604fa511c8410b11285e01380171dd6285c5118a351d4315fc22a4a3580e201ac51a8f3f090e47fa51ac48108f23cf2511ca171dd601c403590511e86483482e847d2405285e77583230b0a530c038806f004e008c00b85810afe115450b8ea102260e4c1c783851ef228d49d795451446119c8d84a3586461614a618eeb0afe1604013801708aa285c0118ea102260e4c1c78f79064a01bc03584c109ce20644458a35142211147ad91a9043e45a251ac6db0c7a1c0a50bc023002e41540898393146a285c29c8a3ca0ab01c403590551d3e121c8295055890211e474e4ea180e201ac750905b08fa41527bcc9b50e5628f27b8c47f090a3d5a7a2c06d00d60512775c7bd06453a8e751922b091648ba751c48709124922469c47d0906120491b47bd8b0a169a191cea31e8a1ef41918f7108fa12047bc88d3090601b403590972afa1c6c0a2806f004a3bac3549177043e46fa84bc6a9246d3de682e85a124693dc67a287bd0646120423e806f1ee246a411291ea9ee33d143de83230902120c0378f71237e08948fd4f719d463d143de8323090201bc0128f7123c24624abf821f22ad3dc67518f450f7a0c8c240806f004a3dc48cb957f046244da7b8c2250f793ce681985d491a7562c72c43239e8a1ef4038806f064646c4469822d24913bae14c886891a71ef47a28071064601bc8d888d3044a1aa48f848d39e8a01c41918ea30f7a01bc8d8920d004a55fc10f916e86473d14036806b028a1ef424584871d463d1446985a100e2009c00b8eeb245e399479c957d0e360c8c22a94e30206404c7bc8f7124453de60368071212e01bc8da833912c60894457821f23ea02548b9829911c93dc6209959d072d3ce6038806f236a08948fa80711cca01bc8da80bd07120bc49e58299043e45ca775c7bd090e3a8c7a280251dd63ce4038806f1edf08948d24f39aafe244a775c6a900e201bc01291f1230a55fc746c21f22a528d629b85331455244e16e82252aa5234e0389247090e481491647bd9e8a01b403581451d463d147b885a1017601c4037806b004e008c00b8e8d0f7a18a423f84851b223c447738f572b461154abe8e8924ea28d435086211ed617cc502810311a602540b789131da20f140b04a3580d601c40378f110c52089cacc47bd9d1a1684038806b0f7a28d4acf95a31d1211e47434a3580de01ac012958b2b4639f474786a92afe3a0410d8e7a8f7b3a342d0807100de01b40358061004e005c012807d146a36147888f191d5e3b6c23c86a90d3a4e7c2838193018a3c3c7848f1b0646115cabf82b909761914778930704f60ccc99587bc946b3a34038806b004a3bac51a8f692afe1aa477e8f0584363cc251ad58b2afa49d4013801708aa01f4036806b00c228d47608eef0a0e064c0628f050d423de416184bb0bfa5492782c06b1dde03140368ec10a0e55f405d80230d563ce478295431e5209dc48181030b1a058c9398f6eaa8702f4012826904d60eb432f8f6e9e0b01ac77780c500da3b0428380bb078a0f4ca7b8ed71ede05bc939858d119128d600b802708ae0094abf86a90d3a18fcaa185071e0a164c51a4f0580d617f479d821b1e093bae2d0807100d6567cad386a90d3a4e7caa483231dd63d5c2fe8f609dd701c403584791dd63cc2ad3c07100d656967b484791ebd5526acf85a100e201ac354869d273e0c8caa48f2f2b3711e47985549811a01f4038806d00d6018415a94d91dd63d5c75c8ee51ec2141c0c984bb2a4b1fc4ac2801308dd3bae035808d29b201c4036802508f2011475d8ee703263bac44b827304f621a477e4eeb817601c40358023002e05ac0b781131da25004a444e8d8b4201c4036806b1eca365475e8eeb0326568c746807d018a54947ad847b1ee61a747ba84bb2a91549603585a11b2a568c746806f1e2a009c00b802508ae54947b9957f0d523c0410d8f34aa4b1684ad283230e2e01ac775806f1e2a36540388f65017618a42fa959b08e60f141e994f71daa05bc469952525661bd41cb559b80d618a42d095a50e2e365405e95a72b360bc4acc55a780de01ac1138f14ab4b01ac6ca80711eca4e7c38d8f732afa11ec7ad55a3802e538c05295a18ce61c6aacfc07100d636546c884791b1d5666038806b2b31567637287069edf01bc036806b08fe3b0478c8eef1ede3b5c28382b50326020c25994dcab3701c403592750832566679c8f3108fe3cd2acbc193036d565605e806b004a09cc13495931cf609d473f559384ee09ec779559184f23c72ac5c027002e54b636986d108b13dc6038806b1ee2) (q (ReplayFast.packedGroup 6 0x3b6c76f8ee3056a067c9fe83390e721dc4a6c92f10e663a440de8edd1cee3b62149c04901a201bc035806103260a4c7968f0927fa0ce416087710e724bc43998e91018a06f478e8e811dea39de9a893e71d290a4e0c980d100de01ac03080cd1cee3c3420482b7052539de066819301a2018415a87391cee14342d1953e9cf301bc03580611dd23c4c7998f4f113f064c06682b508120a4e7a181b6817b070c74c85090a260a7c0e280d1017a01bc0358061004a227c7748f131eb23ccc0c984270092033415a8ee10efa1d443998e91037a3c9477f8293293e09a4769839902da52fa149c2730526504c74548c587524a3244fc44303863a64284829f038a005c259889f29c6144c068806f00d6168c2a788c51e1e3cbc7ae82b50a1a3b9473bc193019a1fc2462c7170e32104c05d8023002e009450f88a11e7a0eac449856f02c20e1436383d3118307e42f448a181da01ac73c8183118a1114460489f9d32142414f85a50a9e227c38d806f00d6240c9cf8f0f1e5e089c7af489f80d61b4450f8d8e8a2739dc035889f0a9e144c45084451b1d39de7f9807f010601f40358d791d0e39dc745847b2a3a4e7c7474ff380fe01f404080bd017601ac01180251f9239dc73f83ad04d20f4c0b04fc9802e538a770c7711dc21d727a1c7950f224c144218ee188c6046214fc5091d32110c0e1829f03893ad6940846e853f169403586a91dc21a9c75a93cb0aa601ac77093df1d3a02ec035802304e60f4c1e7829f078a0e5c0b083331cf2505446d863d1d1d3b866cc847b1b1d3ad60358ee508f61aa477745098a12070c23e8e9900de3ad4ac791069d6b14240e1848308fa3a6475a958f0d52448275cc5a527bd3ad674c958f0a12070c23e8225221914260e1848308fa071474c8eb5044a03240688027002e168c2a7850908aa064c0688ee1260a1e540da817320161aa47f945098326032400b85091d723b8674b906124751426ac585089d6b064c06481c308fa071474c80d100de168c2a78eb51dc23a5c715850923553b8606480171d734c143ca81b502d6028a75ace990b46064c0e280d1038601bc82b8fe3235605cc97b8e969d4f137c3664e9b82e605b47db4e99838a03b4a2e4509aafa005ca7185090e353a5e0d0850d023128d69398a23a8de1152489c27b012d0cde2448e5483870cdc03881c31226443c038806f221208b4354912692270cdc0e1807100de089488448c989c203da44dc5810e35224e05e80bb0756100a221c1c501da28d20e1c1c3032601b40388197212a071403580ed2b11070e19b81c51d321e540e18a23019200ec038806f00da110c8408e2901a2224c28991b0888701ac076806d043e110c0a085138b4a568a221c071002e0094a078e1a83870cdc0e2803b0f261d44076807100de01b403580611226502c74b889b028214c42a785490aa6231446488db09821b6c31e8703111222043fd881d091a144c222844301a2299439981c31fc9244e19b81c5019200ec3c9875100e21c5c38987191d36504c1398fc91d3a3a944898e8d2aa53a9600b8025064207e274ec0bd27be0bc274dc07100de3f94112822d1fea1aa48094e99866e071406480bd017601c401181b5036e05ac0b9840514463ecc0b08e97078a0eac802840905e23fd274bc0bb02d6008c03881c5066e288c7d981630af205cc74b957d2012122435190129d2f01c46d6871a944705ac00b80a2866f01c403581c500da364475d80d1066e288c7b28ee70326046498287950b4a3a640628e969d331694035807100da3aec0c98d91036a05cc74bd5a31d1129960b98a649d2b005c14980a09d2302040e0873294cb031404c4a2380d601b429892d6942f01040b880f68ea71db43bf4509804e005c750449182e64eda19bc06b00e201b475d8d91038a03b401380171dce064c19b945d0b4a153c22a95a31eae3a240248903143e05cc06285e3036a16d43c984a30ea23d8c2548098867701040628752866f18a40e2806b00e201b475d8ee700de3c4479f80ed0d521a747988f6b142e0cdc19d945d0a62168c38284911ece1fe43fd850910ea22249d785f90e06299250bc06b00e201b475d8061002e064c0668117260a1e540da816b02e6028c744490d8d8e13ea191c6a10e4507168228a17038a0c8c035813b1d290c8e0e2904500d63b820e2ce99208a425c50b832300e201ac0cb81c51b163cfc25c8ea70b4a243451195a31d05288e035806100fa0314ab68764921b01ac0388f3f00da3ad428684b9144507168228a1700e201ac0e2813b1d3d071650b9097208a16940e2806b20aa3a7423d86a31d49240e3388a1e838b0c8c50b9097208a3a640e2871b00d604ec6bd48fd80da01ac6be8eb908f63b04150c5a5273d0716036806b0542071409d8e90854301ac23d8902838b143425c819700d623f4150890d06421c64389871700d6018400b80250e0a04ec73981c503f201f40628473016a0e5c93f833302350a861908017004a0a840fc48fd8a1a161425c8197002e3a5ca7188fc9d2f01ac486c13b1d4923f647e86a900d604ec74d48fd80d6033415a8e9711fa240e09d8e9c91fb1c5c05d806b004623f41e983c5079e45bc0b08e731d2601f4a6e48fd92063d0c2a085e911fa11244864e9780d656541e183c722de3a5c13d8e729d33411450b806f00d6) (ReplayFast.packedGroup 6 0x11542f4544d80ae028aa23c84f10a21f2440c94470631430e1be90c2a88f1ad4274543d8b6618fc2f2543783ce525aa0cc6c52015504e1fc940f8de21c9aa03c44b2529500618294aea7fb10dc25153f58e56254279ecf3d0e4d27161e589c4a7df1a74391482b905650929f3c6ef0d994f363798626a76f2184425917ea7074aec1d2537b98064de63958bb8a6d700c42535237817e48da9a8c85d28514cae00f81fea60f3ff427252d786fa0dcc60f52b789ae00d294fc5470dd2149294cd2c527514a3640c884ea5170b4c91b5281a8ee157a934c43f0862178a923c1d90396179291bc2710066129a91ac6c70d821492915c365244706940708162a41b220c9688813062e1ad42734eeb9dd6139a26cc4d90d9948162619425256e1392901c7c3105d20ae4159448a3f71ae438d4e959d2a05128f5d437258a4cca8f0c5af271d476e2d786df0e6d45de43188610ca945be2249296a2d30dbc4c8516583ea17a2893c86310c144869378140a1d7019498350e18fba0e92867c38906c1430e1b98c22a1333bac275509785a61aaa84ac1d1059e09c2847c6e50e4d422606d81128cfb0acc33e508380be4de244bc0c5112d420602a80a08a27032428940b3897202ca839c70f2a0d3f563198fd4a0df111c870506d819206d2830c2bd28311d5e15987569db71b2476d4913810a244a50bc0d3142d3a8e114952a91a7234c751505f8e2e43aa82ec4bb29bd3fce2a494f884ab0af412a4873857e21ca438c06910e121be01c886e9db315f47f941d383a63b6214fc1a9053d415e1e8948e94cb010453250558cde430a829c3951139413e06594d8a0970f24a4650478afa5332822c6712879045e032811690d7030c435500b87824a2a802c66d289915a60d48568918b0b444624925879e24927fac10122c93f361ca94ee94cf06a4a00465d8cba4a7a4a6c2cf24d112b63358fcd095a01f404186730ce225345338fa383f63f62533c6710ce63e8a4f8cf53132523e625284a3006610f4533826e895b12b47e6807d01022534339867103f63e8c7e944ad929a19cc4f888f90e2e1c54387808300fa020439e8699273e12b42518807086e188442985610b5e19527e6c94d1f9a19cc33880a500ae020c0408ff51f46451a7fac0a500ae013400e873d04d60b1c7d1808322aa3bfc11291349fe7056c2b94fcd8ce6029400f84a29f93056c2b886cb07793e8e0f381e3121d27c647c808300fa02044f84f5380fe0204a1b49f19ea619c452a81e9050a1ee440784af088e27c27afc2c704d600949b14f5d85a603027accf591dfe08948aa4f598436087c7994f538ce6245a7a1c80d09593cf636283b69e6f07a41424f258392084247cc67111f22802505d43303d2511c43348f98ce601f404088f90cd607a4505828528aa50ca777c30506c52536335894d0ce2250ca198865101e020c03e8937095e19cc470808110ce1eec77785cb05093bbe33988e10ce2250c335894d2866218442591029ddb19dc772c3ef2a1d3b8e1eb950e9dc318bc8674edf8592085a3adc02f003607fa001c75b0006003ca034edb87720efc1e2929e9db30d1c10a4ed38392085275fd3f324f53a9625093b09d3b1b243114e9b8b6a19b42f24e9985fe0f0c1dc4e95a776051a15dc1c105753a462cc94849d1f016c0894e8d8896532a745ce9b1f9a42aa73cc57f09ed39de37a85b30c3939d65e28cf501e62b4a50fcd4f089634e22b4c0e90ad1244e03593829207072c0fe48fd899e15c2450c1a92905227e36688910b7e00d2449c60b24f51cf60e892988e7355441128e8c8a27066497b92fc8a134fd42014491892229cc0f38a808923078c0f28a94888719cc17841c58b020f4cad041c38592084a059c07f00d2140c0ce873d2a2d018674c80b30886070c0e2806108fa120c28487170921142628485a500da1c6cabe86a321251426036958b1bb9124624185a300de01b42488509032e426484186a9044a423a284c06d00de1422248c48300da01bc2488509a0da41cc354822520dd124623e849100da005ca71958f1f451246064871300761694036806f02e6225c1398e9d1d4a1244112823120e9124623e806d2b1e4222030c06d00d602cc0e18d7d09220a4c7e48ff31cea01b403580b31afa070c22184910526168c75f905d09723aac0e28041018a05cc0308ec1279a01ac059806d00de3abc28482211d591426752844280c301ac036806f1d5e01843548eb3056a1d743a88913012e3ab41398ea489231c5cabe88fc869f164c9d742a189861392059ce992b1e02ca14fc56b02c502f602080c5092102ce2848e99088607140e1829f017a144c15080b301a2168c2a78739143e0d3c368890305250d3e00b94e3069d1ce60c9806f00d63c3c7978f5d056a033428684b90fe10d3e01384a30942104c3898a1f114216d4449856d069e0d1436642a181a201bc03580171b023b6c7728edf056a11ec77782a10b463bb40d084b90a1a1fc4a7194d88527169438d40b381a201ac0308739084e0a4c05980b1015a12e47a1889f1cee4dec2d18eec9cef01ac2d18f36913f01ac2d18f528e730344037806b00c23c3c7728f2f113e3d2a05ec1c31d321424289829f038a0344037806b00c202f473c84b3085a0a4c7878ee51e5e3d2c15a8193019a4daa149c0d100de01ac03080490526))) (q (ReplayFast.packedGroup 6 0x255e4ab8a4925922ee2524c3c72b565a324abd2c9175d241e1e395df11f21b3cb3081552bc658445e88bdd1a3a5a2448386b10d6a13044ab8c4716da0dbc0f49692920f139440b884d0182292448381e9299534766a38b63187a347467981e906de0bd4223969297bb335465e8b3f03d257025e8c8f925922f445fa8be717ba1304b2d96cd8c525a462a9959c9f8b18ec7e2568988965b32b43c5ad1391577e1fd868f0e49272637196871f9126d662a96892bbd23be47789c912b25a444da56d58c5a238a4d2c9a506da0182ae0cc1d2b82331a981c3eb076e4c0c20f56d398863f2466156d1a5922f8ab67c5852d955a3664e84492d1a238ab66c44919cd5b2e4cb8722ab9b130cae656c98986131c6a1560380c2269276cc3fb2c060eda47cc5810b1e23e476c56c7a8ee4982b62c6b52bf15b0e1e383eb254e0554b4c5693ad260c52b60d2a508455afe32796bda8ee1572b54c6dd2d5116fe2df8034abeb1104afa56bb80be115c01981fcac671614b1956b999ae0dbc62a56b78b0a5ad62498558ab5356a442356b38c564bbca4b56b188963a3494682a0ad5f1a2c9d796ada7861aaab55c7e90e9d58f6b1e8846a76f4edcb3e505786da415ab54c2f506e61cdc47485c911020c542e58702aa9f0bd41b9954ead4f5a1441756a58dc623a2b3fc8831092204c832967f09cd5a8e04690baad43124ca14569f9ffa13a2b32d66529955a76b1f87bead371b8c17a879aad334a9420f55eb898e57aab4bc81905415a562a8959cad2740cca65569183d25702af5d5eb0ab52596372959d0e1618a41b68964ab830bd42d684c10dc61adc3b387c9109a0c54ae09064a4af21443d39256ad1f4a34a655439a87212aa3a1c743108d5a3631d8c9c915322a4274483d816a20f42c355dd860a5774777535f83d20bd426386e326be5492b45c737108e4192b44c6e32d0f0bd49af558b8c52562ab42c2f50dc6218ab41c1e9088e532ab40c1e905c609fab3fc0ed03ba0cbab3ec5ad0ca159ee0f48285207e0c6aab8c1e92ae20a14b3cc7bb10a159de22482a0aceb07a44c3567384121802af5d5eb0a2159c6a3b864eacdf00cc26f563b893658ecb36c8070955314e316949692af314c5bc836f03d2255ab35c49b095559a60f49544accf2d1c6138fc9177956ae24d844b0542481440b814910ba56ac1de5661abb60ef40179660accb4ad44235663a7e611dab30c03309be075ab1dd2b510a658eab2fc44b0542597694685d4acb7112c471565985fe591ab2bc5af11d1595636f84c111d1594e948965182020cbab27c4672491593633b85852a55592e3768724ac9319dc1eb92beac8f0e3c82b564589ae1b32b21c1492c4d590697887eeac7f4ad42ad563da56a589aadbc2f503c656dab1dc49b24c2157435896398b0a193c33b952aac6f01844f755e387f2578a953c3eb254d58d62229296ac6719dc39152aba5564982b18c1cb2c09179e2d985e6a87b19c4a1e562f8d8a1c92b16c6710bd558ae2c293aeac53126c902562789864982b12c01d00661152b11cca3088a32c2b0ec6332c39411e2cc9046ac430df460c561f86f20e045c3561d8c7a33da620c6dd0db23102b0dc2f50dba0cf2b0cc633178d585e1bf960786e2581ab0acbe5175e0ddc5c6493180c224c2b09d2790c415846043802b2bb5583e36e86db171d583604380890775582e36e86db18354a9e1dd83b901121b149535419a8325802b04c3eb0839581e1bd8c24ac0b0b1c13552a787d64a9c1dd960385a61c92979c30507f21bc4aee836a8cbb0edc32e86cc81ef03dc97981b4ac030fac39355ff872e04fa352c6d10d4957f621884a2abf7126c69c55f983c60c52afbc14924c157d625f84f4abe707340fc55e38dd60c141e383b70e7a578aaf8c1492bdf0c141fc83b8abdb0c141fc83b6913f10fc2f1430b806a0c2c44f55eb904220baaf4c6730ca5579e8199496abcb0dec67055e3871a3bbaaf0c2c90d55577e5bd8cd71f9231522dfc6f50b7e1b32aeec73d076d576e1de83b905a209aaaebc7c310960c64aeb85d2a4cb499438155d98ce216cc31f85e2abaf110407684faabab0c141fa83b6aba714c427b55d18e56330a460c6711181573e3628622ab9b131c5b055cb860a0efa471c8e322fd572626095c788924634471c8e3109d571626195c389823562ae0c36d2b7f18a4ab555bd88964812addc2110c4d56e6225844919d956de1b88314ab6b112ca3555b381da0c6aad8c6b90d761872ad7c72b167632fc6608c1903d218ac17a83732a9556b67c7850d1f2956ae1249428a033406427555a989821cdaad3c0f3288e532aad1c5532565568632186e7072a1c22acfc15d07fa15c4accc6c30e4d56562d7956cab1f0eac393558b8a625672ac4c5ab0dc255b617a935f22d1554e17a86e10e6d554622f85feaa931b645ca49db80c2276aaa2c2f50629152e2a586e90e0d550e37b81270a5154fe1c68708aa571b943914f439e861f12a92c2f506de0c527e4c2f506de07a418a495792ae174a47cc8f91f91548e25790d90ba5548640684aaaa3b0db4ab55509895e43648bf550786e6255c74654df85ea0dcc18a4fc98afa0f1c7e454dd8982139aa6cc43d2a1153360c987f0a97f1c243218d0e918300cc00f88c0a91f0254257548d87820c141f283b8918310fc21888c0a8ab) (q (ReplayFast.packedGroup 6 0xe6c880566781fe0cbc1808034accb08c410d8f0aacc33d1caa1d1e3044a466a26bc1272a8614b426b927aaca7048c0a05637ac6e331296dc6f725b558ee29c8c749e57460c7518f2a800701a4001563786f62f92a67d4cf048208f41158f0881bf16049cc40dd81ba037c36656218cde1c6ab03d607230608b4795553f8dd654fab0fc57d0add584626e8570ac0f089c11f8f0aabc74f14ae055dd8da2574633795cd87a6226aae0d60717320dd45dd55b98f521e429e2c37f2c3d0f9e1f393c4ab57136c2514f5f883e3d7c1db5511ac421be41b99614aa0f541c29c85351695541e5b08537169135066a085390a6a340a6a0ccf90a6e3502a3dcc9f0a6e32ea69ecd3d0a7214d467e4d3d9a7a14dc679537b8de6187a983d4a702814b2679c83148b931724823c54f208d415e2d6912a91eb018447a50478b020f1c0818fc189fa351ea74818c996359949304a2f970207a460049ff8dca351a4ddc6990e4526be2d6864e91f3126c69646e980c227d22e4c6e90b9123be44187028dd316041e386e90d7e1b14517871a8dd34abc1e383eb076e107c17696c3004a09aa2e4c6e911f21b2c17f8305135e1cac66188ef0b9126be47c830505fe0bcc37485ad135e1cac4ff89bb1962130c9818b1d182e07a4b584cb1967e307465881e92a0d26ee5d98b87175a130c36e8fc0935f16b447c830505fe1b2c374872b13662ebc47795af135e0ff43e848f98dd223e44dd9057208e4b2439585c9977233545a18c2303d2430c17a84c30dba0c543e385c92d2d4b264dd872b20ae23e49648b09167e2c742619302a593415c47c83c72592130cad58bad182e4c0e2d696a8a5932ecc60e863906e647b617a9674a08f1ba482395d0a0af255c1e396110de247b453650478dd20f1cb0888f912ae26ec2d6872b135f2ebc65e8b3b135e07a49818cbb0db6131caa78c190de229b6aef80c093771cac7fa88f9208e26ec66a8cb71846112c36e82a11032222c82b92c893770f1c7fa895711f258444dd84c32b56305c36e863914d926ee4dd8cb1089618e447189b52607164c37796caa08f330c6568c190dba415c8238883259318e438150478b5a21248958c9e9f930fe4a874a6da0ae59fc38149b58986130466346e98b020f1c37486bf0d8a411c38d8a2f1369289e2258a26945f0fac20f869b0e4926d62c086bf078e1c6c18282ff0d8a0bcc36588ef145e4b2453689b50d3221f2536cb831a7635c46308ce1089629b24dac5ad136a130c9818b7516be3f245945303898616b40f48d1d089630e465c89c91a594b265ec8c0317322fdc22585ad098623a437186e117de0d3c6004a2f945628bc5f292c90b264f741fe96caa5e716047f949b59ab213044da52c99a862dac6a88c45198a35242639686a08f0f1c2c085530d8a1afc6a34fc988965a927e2c593292529b67e48ffd054127fe36588ef8b1e5112374c3c72c2223bc37489ff14da21f44ab899693ff3f1447786e913fd29361f593dc93ff411c1e396110b2621f44ab86ef149a130cad589fe949b29344cb4fc591de1ba48238d511a46352424d8cfb088e12ac405884b0c7645fa374c5810a8e0f1c36786e91a8f4e7c3834d1dad1e0a825e6cbcd088e2efa5eed679050d27ee2d681e905ea5a2a483c55328f523be4ab83c72c2223bc1f5841f076e0b1c1358025260523be1e388ef0dca1bc468e96c9120e2f746a18b6b1aa23314b438c44920f1b9468e96c90dda0f1c48389fb1a8e2e0c69d8d770896139440b884d1dc1351e37686e5078e56ac65c8b5f1a720404a05808d1dc259e485d49078dca5b243768b6b1aa2348c5f28d4f120e0524930882f10963b8268ec6ed0dca23e46b88d491ab234cc6b78a49898218bcb2d4957878e0ff40aa83b8920f0f1cb2948ef878e23bc48396c912ae29245ee92f32bda0fe4a8782d304d6577400e812d014a502a5eecbdd1706338469d8c6108964c1c7e44bdd8b5a56ac65c8b5f1a5a272461c4a49878e58446a18b6b1456354466285ad2bbe272462292f3024603024abc8ef120e5b2447c83c72c22255c4fd86d52cc205240aa8bdd078e56ac2258a6d09ca5b2c524881097bb2844b6585850ab620bc40a82a1144f112467749fb97b256ac9bd4957920e5b2447c83c716d635446628d2317ca1b54b30814924c220c43db81012d46502a483c8f91ae235245bd8d591a6616b4260844b09ca205c42681e50ba523be47c83c72c221b3caf1966102920554aef890712ae23bc4fd86b50986131cae68d1b1a8233c461d81e9088e0dbcb4949fb92ae0c441e388f90d9e59840aa81492bc658444fd8a272b72139440892b50ab61614a494a27878e56ac4ff85850ab620bc3e188151a3927ee4fd8b692da6289c3df96cb14934ad4a8849fb93f620bc3e18a4916c23f2461d49fba4c2156c4fd96ce949316b44259685164230dcb418c2891df29245ee88ef01812f766568cc3183232ec93085ad2d4d255e4ab8bdd0986131c9648bda97bb0f1c2c0939911f21b3cb308155029258445ee8d472b72139440892b50ab6161439196cb0d2e5474b1b4d47878e23e4367966102aa0524af196112b5627fc2c2855b105e1f0c40a92c91a3b59dcb334a0588923f124ffd3af2d9628144ea89ff2da92f76b6892c9179a2efc223963a97a3111c7e2495792ae292626184c71975) (ReplayFast.packedGroup 6 0x4144096974caf430314202853f104a209c3ca874b2b2e06dc0ca97a1025a3b34bd1c03900ed5e860a2841320cd5d360628ed520d600e40c9974d036d5e7e9709798af3b4f2ca15841eaf371b7436d8c2aaf333ebc2bf854f028e169c0a084f7071206b4bcbc0e502515e563398b55012a33babc9c2fb07415e4602f8035089e5df2bc7c08100fe3ea2bc6c5db2ef95e2e0198031061e2242bc4cee5031543fe25984bb21fd5e1e1e9866f01bd5e160e882cf04215dce21b8476aeaf19b4bab41858ce606129d0c3412ee601949d057838af2163c2b8511985ae085a873d0e7182e0df45c550e786ee0dcc5d65051a00244640b9816f20a22284873578181e62642bbfc12702894bfe02f92ff04015df602f8200aef721eca92577987860cbabbbc0ed1cf1518e1c29776a5b70e1417e92db28c55dde1e4977587de1072a59c6c7296615d2bb9c33d0682067c08c57718d961b1429456fd8daa5bf2bb7c58702a21df441c576d87925db2967c383259d5db61c193e2a8c70e14a3152bba576156aaa1c0732c0e550abb5c55721894d0e2fe85f32421012e21684b300d2020c0cc87650eba20143d58751093a4d0c0a6809c802b10a40258014aed3184c93857138076034c0b680c902a25c4c03b576783a611dcb31803306a60852bb2c4b92a2d4f0603593c0aec7022416780c0aec312cc2168468a7b7034c0c8815084db121c25493da83b309b413481d90cc15d7e0cb906caebb038414f476b80761daa9c9c1a127255d6e0519759803e1282babc5b50cc55d5634386aaaea71a1c33148fd8af623f2ba8c2090c091fe640987f8aa270f5ca89574f83ce5a4aa22c5bb288550be36286c302b651141e3942e946f160c51b50cf80de01b4867574da65201daba5c507226d5d262c1929cae8f18aca4b573b85ee1cdab99c2fb07b20cf2b95c68720095c2e33982ef0d5550ee1e2943aadb70e24a8f490d921a17a2a21c66f2885561630c9226a98f07fc0fe949b879e0bf41c2832aa0c3066c83054818cd65b6a945c65f2515244e0d78912a83f15e474841598afa0562924c6752e153eae1e1941e9ebf15eca404c5d8afe526a62cc6eb071a0c4a43cc2c510f1308e0418faa98230194ac24b2783265b62174c2e9018116f62de927892eb1b9439182d9211d1a5637686950e4925ce5938c232e565ccc924897512e61b943838393172e1a7495986450e46317462c94c70b2e03040f389652bbe0bdc6084c4d898e05342ad4b2792ea25cc593974318992c9e4ba8973285649241b6838f172e0e5463086db186618f429b870311064b44b9d841f05de49241b6838f172e5cec20f8b272d06078c608831505e63d7cba2c5972e815cee1e083cb18225a0c593524992ea25ccb9d9743249230caba1d42b27b94926b9d92490b4625d44b9942b08425d063508728a493230c6308c4d0a6e5cec4ba89732e7a31743188467285611d421086a924915cfe2cb80c0ae7b50ac3e8573b91865c9c63056ada75e1a2c3e8863f2d595ce6b5787d0ae6f03cc99b5735879e1c6ab99c5532e555cc602e84549db31c941698ed90776039c0b1572f8a9e39e2b96c58f0e515cae3958c60a8570fcca1557298a9e169ab04c3c12c115c9e3958c22ae4b51841f28289083d5c8e02c805d03055c86331894d0c4d433676a90bd043e43327b2c087011615d27adc8d31eb63d947b9571fae3e5c845d9412182420d9ab90c37318395c7e1be837717215c7636186c501d55c6e12793a8ae330ddc5c457178bd617942db8454aa235444b0a57158e561ba2b89c77d0e8d5c461e6940aae1f130c274570d899e134c96f570b8b7207b42f257098d0a1a34138570786124b7a8a4c5b92291591637b9644ae0b040c2a785a7030615a427b570386f62f62b80c37f17594b6e0e492daadff0dfc5d956fd85fa52bab7dc24f04fd5be63198ca6a8f751ec29a853919415bde127968328eb51d432856f5878e226ab79c7c9111a1c0ab78cbad088a2eaab77c58d0b4d5b7e22784d109f55b6e3428662a393021c04483bca2ab3f648aa8277228d452633896da9ff3022cb6f4fef835e0ee27edcfdb23923fe413c91569fb73f6c13a827b1fdd3f6e7ed82772291584e05c82f0ac23128c2db90ca82b30564b08537ba6f6584ab76c8c109455bae16382cd0cc55ba61638268adcf093c1cf56e580be178a215c6710c7e10aab71c0bf05e15b860e5826ea83f0bfc19551f9834e4b7a8dcc24f23d53566017941e91f3356447c8d649edb46e47b6822523f15b7e2188034adbb129c2db84310bd15b6e00e803328a95b660688118adaf0bbc15756d5819206cab69c2ef054e107cb68c2d104e15b3e3258256887b10f425052b780da06ac07292b702515b0e08196a8ad631b1c2f456a98a9e13f2b52d6a5072d5a9e1b196a5826a0daaa31c12725b6518cb51c2d504253d9623d8f64ad2f15f426e8159094615d2ae1d6c92b863522b47c1570ae1533606894cc9e5719c4137966520093a8e7958ef71d4644bab46cbef06f6333aaf2d5e518055a2e1c0837f17615a1e1bf8381175d090e0f18242ad07078c999567f9752093c60144d98dee1362b3bc5e50d920ca2b32c6670d1209a28d1c301060600d2183c3072345479e0d681449e57599479551a3861200d27aad1e71eaa08948d1522785ae084a8ecd1d9244e))))) (q (q (q (ReplayFast.packedGroup 6 0x3f41c4839505ce115c83585c70376024a173c0c50066084483382e71d95027604e809714fe2a0c01c849b1dfd024e0468fdb22aa024c04c80392b263bd2049c7f500fa024c24b8af9156e2bec1278499092a14dc2379144892f126c24b88d716062ab454c85b10e6a1b74265954e88cb104c0a240058bda1d440628405084211940028ed783f6177c76aced505ce3b5c1128f271e4611fc7944ed79df23c1a76acf55230a462c2418f0885cf09dc15982e688cb085c109835325b900163a880c520ce3b2c13b82b3013a29fc002846509363d62765d0b120ee450497e4eada11a15fc369847328b61c6c06292e106be5e7c766840503721e543c987511d7a3b0427885a70e924f444508eb300ba05142098eac88cb031403e90af2266064403484651085000603e80010072210c77e84b31dfd3ace2bf84f10da63aca021d3d100863ace9ef81448087010c04b827326e201f47598ed71daa3b2c7998f31129a035421694e11e113b5e13c827303ba023476b894d1fb612048e2508da17a5e7a759d08d1d66120484550bd8afe1c5c369957d00ba19c422b802d2f39424601c80969d835e7c27884ef146d3af62bf979f09e253e4a0e4ab381aa0462185c40506be03140dc8795104a4c143a48ecd0afe5e7c27885a709de017497086d309c25e8c5598071085e11c4938941d09fe16542c6853b1d7a064c08c80cf01aa5d34043830b25bd2ace062840506be06e43ca87492f462094766979f09e24b842708ab30b8e424437c8103117a22fc31c8ec12e7a191a848c35f1d9a5e7c27892e121212ace062840506be06e43ca87492f4641a44128ecd2f3e4b845595091828a040c1ca8ad8956715fc27885a709de017407684410da6138408480fd028a040c1b688bd117e2a2c569844f159600d42dc867127a222845598575266e2b443e2880d212218a492393b12cd62b5a848cec10d3a12ac330849b15ad3b067608f730dfe3da2834d79f09e215fc2d390518b1e49ca7aac0c520a208b47aa909126824372828cf2d1d964d047594ef9807208fc04b827723013ab6062894d269e41448338ead1de244dc89984812f453ab61128ef91d5a4d047625067a0f2453c85993412259414606293711dae3cb47658eb326823c2276bd7a3043e1ce424091889d9b5e7c970812d0afe13c42d38ecd083a10841e583c1035a01b495286a12a1e062a766c57f09e23b3276ac04326e2564404b4ecd8b4e06b4a7c83ef1d293b261e6818883af075c1344e938a6e1b6c31e837f0e064b4cafc446383a21834109435faf3e118c1f5835e8a7f10d422b435f8da615fc29f92e102d605bc23184f10b4e3a4c27788a11d920f241e58413028a4e9c76a8ecb1d9a3b4476b835f20a2419c1178ec4a0cf177cbbe50519d9a3b2c96e82231d8d148e0eb929a86bf06bc1af85231d293b560b78ed50902438c11d90d69dab05bc0b5808d2f4a4142764c57f09e2169c0b588a10da614fc970816f08c63a4c38d842329f250747648ed1273e3b5a764c05d1d923b5c24085dd1daa115c019957e9d93435c8338225269a4322749c4152795118e29f816f02d64b842bf8463083a10841e0979f09e2169c45086a91dae05149d390f91da2122c35490fa88c715fc23197288e3f182436644638a7e05cc0b7816b25c215fc2d184631f5e13dca0e8a6720523a4c240902c88c71b4c2bf816b0e3e107c1e088a10da615fc29f92e102de1c7c20f83c900ba13bc1e083cb0e2e168c1b68061080a41a42278ec9217a43346ac85e508c616cc93850cd87920f2c38b906b0b7217949a581cd08e23b4486b8225219142f620292e102de14fc2d186d30afe1c7c20f83c907960f048348ec902de4b842ef844f20ce11c444987249d93031422f8ed70bbe04b47648193036e1e6439d8ed509023b2c7628ecf04f6510276aced521b608c485e4463819e0364231506b878200d41c4829ca0d301741b68061018a10143698457006600b40188425086210bcbc88395025a0e24764978b032606dc3ca87f520ce3b5c323869d0bda184487f90cd0a0e11ba76bd069090211fc76b50699daa120c8804463818a01f47648065032606dc3ca8797260a0464833850708c643c486d82b70169419e76890b90462435a764cea920d61204834471f88324f2a29fd79f021214fc38b857f2f3e13c42d3805d1d92107c21186d30e3e0fac1c4978b2af53b2629f87170afe1b4c9e546ff8a0e14ea29fc53f0afe0314970816f2f3e13c42d3816b0da64f44450871b080a138437f97a30e961e5c41381b7031e06540c98ec920ce14ec27f97a121be108438086a921e55e86278814507de4eea833c16f02d60234bd390509d93104c09690668dff14fc2bf80c525c205bcbcf84f10b4e05ac36993d11142516c239871b00ba101476a86ff032a06dc3cc873b2f425ea4765827704f63b249a78ec4af531b4c9ef8ecd0e021aa476b57a196165e849ef837f1d995e862028ecb28830adc17346ff9daa3b3c20986ff1d9914fe2bf80c525c205bcbcf84f10b4e05ac36993d11142516c239871b080a1384bd097a70a7e209441387950e9606dc0ca97a31d9e1054765944116aa2c2c62c8371163d510613b827b1d92510476257a7818a101476a803900ee1d2c3cb81b7032a43c420a97a58476436abd0c16b114205bc04684052f42) (q (ReplayFast.packedGroup 6 0x4d02977c7130e22063404686d10d9e4bbc9a0cd5f0e563322977c6cf25de32bc3958d2ca5df12c486c85d4a5a71c4c36786d5072e107c09290ff00da4a928c0c6b30629286e3888ff28f831f043e648298a6203b41af81410e221b4436986d50b4e46049698cf1105249e49d38033003e07fc6c184871c3120a629880ed06be051c0a087110b4e46043698a1b10524aa60d6806d0da21aec35c87130d9e1b5432380c10d521a74313835105aa107c1cb51818a6203b41af81410e22169c0d6806d028e1b4435d87130d9e1b540938521072e43fc41486470d521a7420f93cd05aa0302414c35f0d1a383c6cc8e65007603242408077105214ea5e6c0c900ed0d7e0768bcd255214c41b681430e220d7c8c052a98d1a138c9708e07255239725e6c68d179a138c97792e11cb94bbe5e684e325de4aa627180ed0e221b44389870f0daa4df4987818d25c21aa470c92a91b5512460b98490a5df4b8470352d38da21b4c36a8d3f03ce2f6a954c173055e12426d0c7ed10452f365e68da1261e37ea6d0d30f26fa49bc70b8da3006e04c4062817301ee37425e6c5310e224b842d3868d008e36849be8bcd0d52393c6d88131018a05cc07b8de4979b077407687110da21c4c369870f0daa4df4937818d055e006c24888d702e606a46d58163179a16340f38d3e9b43077497086d10e261b4c3878e0f1c0e4df43548da11c020abc5e6827b03ce2d92940d3692ec1499e38894f8a4a74bbc2e651e385860ad47204a658ea229928c0c6cf0da61b548f181272302350a923c6d10d9e1b545fe80f315f9453e36786d5229d478ea889615188a0dbc66251d18e2216542d351bd8d9e1b4c36a8cfb179646ee0798ad8a3171caca3d51818da651ec36a918106fa14e45ed51818da61b54a3d837d1781455638881af0b4d2f3636886d30daa2f345ef514f97de1b3c3698d4301e62bd28a0c0532625440636886d3262543fe35f87132392035a346c68d09c64402346c68d21fe18a436886cf0e1e45045208d5f147a18bcb9c8d62a2831b4429c863919fd43fe36786d321fe350a346c531228218a4880862f0c7218ec07686cf0daa27d45e589f91a2e03cc56c87110e261b3c36a818d26fa051c0a08127024a0e5c38792a501821a343555141a20203b436887130d9e1b4c36a91410a72122c5fe80f315fa502c9be84531b1d450636886cf1a2614c407687110da21c4c36986d50c6645048a785211cea06349be8140a29f14c48a2c7110b4d450631485310da21aec35c86bd0a56149403681ad1a1e049c30e86230d1a024a880c6d10d9e1b4c8808d4d0c7a33d2880c6cf0da618e431d8cfaa1ff1b4436986391a7d43ee36986d519762ec40798ac0a1e7141c2828e62a1c7437c24d92670d624a0286fc49b2d7d437617b824f0749433633785bb0cc542f63709672a16319143388f550d5542be88c8edf0d55180617a86e104120dc4afc8601108a1efa852c0db053d428e36983d327ed42860f3837105ea261a846c37b26650d5e313908d06ae1b32846c2d52a1941ae16a834b2a1941a61808328a0cf19d42f250418ce25ab27f7c1a91fdd40c626a843ca05b12343fc82a0a053082417d833ca03b4074a9e8f02a03b4074112821f22b1407689c823123153aee031806500d23aea755c19903223aaa7e1c06301960acc05a4fb18392505a7d6c3ef08411bde26686f7024e14aa7d3c6d30af61c6a7aad52b27864afa07bc0d1032603da799c5790b02058a794c04d01493c9e02b80a48e87130c2d6844b0b9a126c3a14eff80ba13d277cd29509824aa276bc4c723a13b56337826307760edc36480e7053e199a75ec5bb2901125e75e849702e24282766c58309f53b2e342940c9d8b1c4c38881869d7b05cc24b4eb382e605b47d34eada3fa17d48c74d9f85a609c2592c6e104125cca57ccb251b3e2be48f1821b2335367e6cf82330442460a6cfd14d044e44ba592cb25047a08dc115912c964b2be410e822f23152be68ac913904464582541d42b0e4d29fe22385cc93171534383496d92da46ec92185fd24a525b64b691af0be246f24b6c5f50be6491246bc8d71bd205cc6cf48d782e205b46d044cb899605c40b68fc689973ec40b990a48933132c7c743ed89323e0a1afc06d0b4e06b4098835f07da4f6495243ed835a01b421083ed27b203023ccc98b01e624a239dd2790e6b007c93745b19f2640b40b79040899740f40b79028893340740b79030892f3f0c0b68fac86bf0d7c24ac01b24dd11960f181e517f90d7e2d381ad21450c2e1858b9303c62c92185c1e703ca2c120dcc0512be5027652f891f03d22552049c96d0181010e1e483250845001601e807680033ab4846857f0da611cca2d871b018a4b841af979f1d9a10140dc87950f261d44834830b1d7a3b0427885a70f221d249e888a100863acc3cc873b000a0ac4049809d012e00e400081911d8902760468fdb013a3bd4173c48122a5027613b959309024512049c4f1018a10149a581fb0bbe05142098ed4800b3ab42bf908d0da61c6c239945b018a4b841af979f1d9a10140dc8795260a1e4c3a8906906163af476084f10b4e1e443a493d11142010c75984ef0aea1e6439d8465084200141b68061013a024c9a58ed6813b017433384350b8603f48354093818a0274210836d00c24c14278805d080a) (ReplayFast.packedGroup 6 0x18a4025822d047e09045198a7107b60f7401080b70172024c04480871de64a0c1cb89712a86110c0dc43dd804202dc05c809301120bc448f954322f20e5c1278ef313450f6e4e98369146629c4025823f045a018c05c808b010a01ec044802b010e2354ae589a31cee0bc448f824f22f2471c8e28fe92386084c24184b3085a030c1ee83db0bda4c5273bc0b9010a0064044802b20e639dc22195cc9cef0f4c52948d586d2012c116823f048228cc53880890172150c4d188d507a6021400c802b20e6294c221889a94a70214044950491ab02e404482f1123e093c8bc834b23810da60258241047208fc11680b900320224015808706d2268c7798e7714a6572c46a82f103f244b41a5914c94a7012c116823904820da44d18ef31cee02e405b8021003200ac3148093072e550c897844305e207fc52981b89cef0facaa0436991be28cc538804b048208e411f822d017200ac31483690426084437a94e10b6639dc33b8e7b1cfa247c12796fb0f6a1ec43e187d310a64ccc32889550d660e0c1e4839f07ae107273ec6d1005a006433a84731d42178a73dce7b124a255499987bf256a1f4c81b933507ae4f745228727148229442c292a29cf702e4044802b010e0bc448f824f227a470486888691f712be6b41903f2df528ce04493df14be18bc75e8a6886d3237c1b48085010e3f94864816f22110da6025848313f1012e02586292a7e0da246ac089010e0c14941436986d229a431a89f8907705c47df436986d2012c314868b1ced1c261e5849987125dd2025c3690c5239f402583690c52126405c8019011200ac04382f10ce255ec84384151de60ef42c5c1f90d92179224cc499210e0fac9bb449986d219d449293d903721b9404280870c521c1c384813b030655cc2c541b9810a02244bd8a69072e2554ae089d30dc208240dc82f526ee0f141eb82ad067a0774bbd41b9817202dc201802b043225ec4e98955134629a41b783d91d59012e9ec804a81233ecc24c404b86d2012c0dc883b114a3bcc04848a5810a022433a8a328123006401581f90122245431a88f6907702e405b9087080506e61b480b9005618a41088a52812302140448e7f012239ec13a8e80812309dc13c8ef480970da49ef808b010a01ec04480870c522be40dc8ec7114a25ec53889d31db620ec06b89a31d3a0f647678f211d0a3d3c7968eb704a2093c12980c7096610b40cc80d5009602d497d849b0eea02440a8483ba7be02e40448087077620ec38b88d49db70da49ef8a7113a625ec05c80890056021c3148a69043216bc76d89a31de60efc1dd89550d961b2438b87191eca179452881dd2a4a1efcaa984c727ba290276dce9d07b217d47864ec7a11e18a4757c5a32b393a7604480871e4654f476848d59e4a560a2c5c8d50c6a22fa0dcc6290b162be40dc89d295f302140449541031619d41e582aa837325ec3688629080a06e44d183d91d3906e601080b70172024c04480871de60efc9bb83970d961b140dc8af89d3b25ec1ba8405004202dc05c809327be29c404486291cfa29a41048ead22fa0e5c1278925123d39f601080b70172024c529c5b30dda188a519c3c5055527b605c80b70316100a4b8c6c51d3920ee3108089010e0efc76d95ce8f033e042e58f8c86d34f641b4458bab3a04f4ab545438112021c1fc95ca86d3150c3c08971290254342f885f5066602e40428019011200ac04386292ad60e1c10981ff1de23c1c7638e7d1e3606fc13c858b1e1a41841b482548b170d343908eaf0b163c5a2a1c78112e2150c2fa8a530bea27b22a1d481005202dc05c802b043220ec757812909fe150a41dc0b9005608642c58f170a86141c2d18f148a8700b400c8629107618b423f847b14be28cc78a8f0f0a86116241dc9f90a9627822c5c0871d8e06640458f13085a12cc01680190a1a155c2c5883b0fea11a423d84571e1d55f6783864b1e3555ee84395418112021ca8847818f021f429bbc089010e4ddaa88c3c107751e063c086292ad6538652f863b13f151b61bd89d29de7022404383c328d91e06314868b017200ac3c086209cff39fc779827b1e3925c6314897129c21bb43459510aa7b0e6c7a6551181123c8c0458f631ed6187432585bb14e1538631486e70e120e3405c802b04223c4400c822129c125c6a40950d0c5e56fc05c80190056084c788822104123bf44b8838703fd54363178a5ea9c3550477e548194a627b631d89ec861f00cc018830ea883131c24d968510c2193aa06c58327ef0f3435253df8112022c9d851658cea11448b253cd84c60f1417cc0a305590aa62cc82a881df0be40778316a6e30dc46275369a6fa04fa9a5c44b22fd4d062a48142a5a70a3498c52a9850e59e42e9514f86de30d287fc0d103420462762c1c92b09375e35c872490531aa46eb468d8d5238521afc68d0a6203b438886d10da60d7c0a381411052138c76285a7229e43fc969852125524bbe2298e5ca5a71b3c36a8bef0a722f028a7c6cf0daa049c1c48bef0e562ec287dc2251bf93b1629880ed06be05040a390fb229e3b14a5380e121fe1b3c36a839700da1c442d392d30b1a0f9c8fc514f943620a4079914f0a722b3a87dc0ed0a620d7c0a38141024e0e2497790fb0e56453a977c0ed0a620d7c0a383890282049c41484e30d1a1b4436792ef03ce))) (q (ReplayFast.packedGroup 6 0x172c08f80d90daa1b443ad8e1701b637c470180c91bb2066403f803d00c6033c0188de70e8a1d2c3b7872f112a3a5c08c842902de391c27f8e491b5211dc942828d1d79379e78c8004912b066444a47ff8d721afc1b28211043e389208fc5cb00e61b54368875b019e1b3c1778f2d031e047c09f839706661ffc6db8dd11bf600ec98580c91bc749fc354874b024a01da3ffc2eb005e3cb435f86bd023e03ac0d386b90daa0bbc36785cb00e604fc1cb836b042617b419981a9019e1aa435081250ffe1d1400280c910f308e470747ff831e1dbc3ff930b1bce376c43c8de29e5b008c01488a29e331aa40924f178d9e1b541cb95e31c95172e00d926f0b9539a628385031bc5377e6ef8e611b8643cc1af4e299c5217cc2fa8e669c5338bc2f88e288b970bbc35481250d52366436a86d10eb6360c00d80310d9e1b4c22c8d8f0b9621ae652847f8e56344a1eec6cf0daa0e5caf18d8a824b0bbc435812507ba1aec35c86bf0e2619cc350861d1e8e397472a847f090639646c7813d26fa04cc1b38daba9da53ac15643dd8d9e1b541cb95e31eca391c722848325c2362a092c86b0d761ae436786d505d60bbc3508125072e578c722910124e200741ee41259cd20084092807110d619cc6d58f2d1b1d36ae1998dd71cd2122c175802110da21ac9f081a71e2e36ac7a392fd1be9375e3508dd69cd321ac36886d325dd21ae35d82ef0ce609cc7dc807300c6121c23e84891cda39947b286a1066621ac09a813b1e32372c70780d1022e505493f8db1051a0a6c3318e331c3e4ff404081bf002a39a2435cfb9091211f473282ef1eca121c73682eb1c9e3f2c435829b1f7d3f2e28c812324f200b4436486b9f72122417786d51c9e3d94199847d1cca1b4438982eb0ce63f2c1568f4f1cfa49e4435886c9f970a247dfc2351c3d3ee635d86b90d7e1c4c17786731f7236647b286a1261e4df4092861d055a3994a7684791cda04f47dec13306cd3ee636786d505de11ec7dc83972bc6391c0928d8a9f73121423d86bb0d721afc38986731f72364473086a1027a4c3c9be81330c3a0d9ca7682ac9f730ccc01082eb0ce601c409286a110da3ee4091886b2e7211d27dccd9b0da21aec367828d0536361c3318d830b964ff46c9864b0c7a35d27b2c6cf0daa0e5caf18e4e9e9f00cc00f90729e8f1b4436984529e2f1ae46f08ddd27560c8a6d5c2731e8e36ac14d8f17047238627a3c48b0ee21d4436886cf0da61b540618039012e05ac120863b0c7a08e45fe8d4d248e42626d5c0b700e219cc6d58f2dae7249c2435c18f09fe049478c811b10d636c42448d789e3335f42448de490d7011409286d10d9e1b4c17782730ee21d444358445088e35343958cbe90d7026c43580c51b01049635d86b90e260bac3398273261e4df4937804f055a006400f80531e3236ac6e086a110da49ec93c81250c3e3774bc28333282a381a78cc27305d649bc02786730e264df498782ad0032007c78c848524de007c00c804f26fa1aec35c86a110da49ec93c81250c3e5e141998f2d1b5e371c6f094151c153cb69378f21803e3c6e2a492789e334df435d86b91b62372c350886d24f649e4092861f1bca5e1419994151c1d3c5e02c91008cff0afc33f415d82ba3a623f8c7f118223c3600984689def3bdc8b0919b043e3d1a77bcf0d045a088477b4f0da25e08e47854f079e0e44e41208ef09e0f08d411b8f189db733dc56a80f3178d3b3e94181a7076d3b1ea6796072cc139ee0d4856502c939de09e804a94c7039c0b0404ba03a39dc0258a63203a39dc0258ef49cef4074119823904423c22531c2271de1266633596eb0d121aaa4cac14d2579251e86584528ac7158c939458bab3a1a1c2d1952a804318a401089951cee162c48ac72b0c9a271a2c5c9950ce218a4501858b0316518c5018629132a19c42c5818b071239dc9ef80210032022401581f9287a245453189471332078c1bf824f227d162e00c802b1de6162c1ed4e778c66008252bc49b012a4052326c5b30d161bb4326861c932b008431c8994946716b4504c6dd2a9d2656519894500420064044802b03fe39dc1bf8ebd14ae39ec501891114123b1c4ca818b049e0e2489f4ec79406021c75bc3c1254d28ce5198e7b9cf60082756c37d06e62572750c14d21dd39fe73f88f29d3b0e14a2c4a33a8c628ca745c4c10a6a139a73fc8bb139a26fc4d6897f133b093c04580850112021c04a8fed1f52126c0a6899c915b25044568939129e126c73f45b19d1616c2742c72b2046273273fc08b010a021c7e58e7f215205cc7da4e81935a126c4df4e7f811602140438fcb2055245601086390c662444a1e89149cfb006401581fe9cf71cac4e14e77a03e0082519cef3210d27f624d96710ab125c615e931091ab02140148019010e062408943db87824722010c3db00421936016868b10fa49e21eec2110c3d0f6e010802d24f50da636286c90c39094e04a84b084a30f2c1e0818a80435b340104093810a022404982aa8373193480d40d79f7a426c0b8902e8127021400c8089005619d40ff82a4809708b411f8239225900861b492af146629c4025822d00c602e405b80210116021403d8089010e274c1ed809312f606e44d180d708060f648be90c71fc2468483f919f04a6094406180390332035425989fc8373) (q (ReplayFast.packedGroup 6 0xf7208bc6a1051a02cc35c81170e4a1ccc79086228e671aa400282ef1e4249bc1ee8d991b060d2c2e5c2371b15045e35481250d420a34059806f000a1aec35c86bf0e261af417586730c3a53ac6d594ed0426085c042801d0376045c1b293c30a5e49bc6cc8d9b1afa36446cb85f10a1a340208bc13d027635f46c88ebb1b06361c6bd80470102034408b87710e66109c2168d8f0b96364a146c28d1052144c44ad3cf028520a62898144851b02cc00280f90da21c4c36786d505de19cc1cb8351069620a46be81411b1a3ec46c1828d0fa236aa146c6d30daa09cc14688731b0e05ec0df8dc51afd20a605986bb0d721c4c1758673026e20a435486a11b9600849be8dab0c3a21b48e8873a905304dc36a86cf05de02cc1cb835104e61cbc9be88288e5f1aec35c87130ce60d7c27f86a90d421cec30e937d1b55188e36886d5039207fa059c00504e602cc6c28623026e04c46dc8dd3282a4df46d2462385de00146c286230d721afc36786d51c4a578c28983668c471ae435f86cf0daa04f47128fbd2bc502ce00282ef016601b431183dd024606f2311c0b30266144e03687110b4e06b40de40b385de09cc28988950166188c09e88d5282a04e439748d58d721afc36786d506ce578c6ec472f8d721afc36786d5027a0d9caf18dbc8c471ae435f86cf0daa04f41b395e31b5102ce44a851305de09cc05986228d1b064c283811a8c471ae435f8f17105204dc1b340b38d52049444a92e10d421ae4397806b0a261afc17582ef037a02dc9e7862306d64f040d38ddf1cd202cc1af80c51b3902ce734835f1b9a37046e48db3058602ca311c6b90d76188c3468f64912b1cbc28980050d721afc177827307ba35f46c88d7906ce064ca0a8d7b02763654283811b0ef21fdc35486a1024a41746cd472f8a26001438886b90d7e1c4c36786d30daa0bac17782730e5e0e5c1b588951afa35e4a0a8d7b11aa04ec8aa886c912b1ae435d86a90d42187c43cd26f003e49ea414cdaf1bc250546e3472f800a1ae435f86cf0daa0bbc13983672bc60f746d48dd9282a4f3c6de45138d520a6c002851326fa08846cc4513a6fa360a22cd37d07b900f60689310800b1aa428980c91b621b5417786cf072e00f41a6834b0666225422c80f9024a00143a2876f043e1b4c36a8dd3022e4bf46dc8ded02f621ca289cdb10daa0bbc3678397007a0d2c22c821f1bf900f622c803d0d5221e201ecdb10a2604d416e803d105236c42898135007a116411c8de4807b11646d88513027600f435482391b9500f606484590daa0bbc3678db1072e0ccc01e8de3022d144e36a82ef0d9e36c41cb8333112a0a3422c807301f21b4c6f38dd7028221cc0b5817b0e5e37bc6ea85131bfd1cbe44a80730daa1b3c1778db108b20e5c6f38dd702821b4c07c887302f60ccc13981bf0e5e38146e78dc51bd11cbe44a80730daa1b3c1778db108b20e5c6f38dd702821b4c07c887302f605ac199872f1bb6144c6f94dc59b8a4bf2397c195112a01cc36a86cf05de36c40a086d301f221cc0bd816b072e0ccc22c906d0f2a08e4982872e9baf04b41a88dd69bcf1b5417786cf1b620e5c03980ed0282594c03681bc92e302044b84dd7843e36e26e2c7710f5609526d8c4591b6208d422c4db18d5208e472748959e3219cc389845903ba0ab404480f90d721b4c36a8273112a36c408980171bae4f0c1914db182d621bc35482391b61225678c86730e2611640ee82ad00c603e413988951b3a1a84061886f2f4637343a28db502d601f40b78db329aa36fc0ca82c51086508425e8dc5053e372244acf190e26116438886cf0daa0bbc13986a9046a22541cb8333031a379c09187ff1c1e36c4a0a8de49bcf1a843548f190ce61c4c22c81dd055a022435d86b905d621b430e8dab0d761ae430e86d30daa1a3476d8e711cca17f471648959b52393c437816b0ffd221e02f845a90e7015408947ff8da21b4c36a91bd0c7239d22e5c0590da21b4c2e547a180ba044a2e5c43108b5116635486a10d761ae433984590c3e01bc0de80b72e71116635481250d421b4436782eb08b253ac1098e1f1c4200cc93d8e1b0be2172a22ccf470d52049435082eb05de116499e82891e9e49ec3468e5d1eca39c47168e331cca0ccc21384bb10e617f43d0468d8da21b3c71485cb9a2e18e468744599c3e08b470841bd8da21c4c36a867311464d8c08fc0851cfa0ab207cc6d10d9e1b5417782dd00361d6c2e5811f01b2036c0de839701f20ccc22c8dd11bd637ec97e80c924fe1d2c34681252f46028c6d144598062006c36886d308b2172c36a86d10eb61ffc44382390d5239723ffc0c90d521ffa443c6d505de1b3c0de83970666047c06d80d90b96221c11c8894910f1b5417786cf037a0e5c199811f0276036c06c85cb1bee3c646f088870009225624380050e8a1dbc397c6a91bca4bf46fc41bd8e5e0bac01786b90d7e047c06c82ef0daa1b3c0de95e306ce084c19985cb0da21d6c0678031003600a435d86d30d521a8430e886d031e116411a8dd11c3e4bd470c47ff90f237ea397c6d5037a172c368875b019208d46fd41bd9e5a047c06c8dd901b637c436a86d10eb6385c2e5802f0e221af417587ff035e39342b88e03019222547228de70e5e1d140de876f1c4a4bf4199933a912b00c400d952c8e5f) (ReplayFast.packedGroup 6 0x3e3c03580031f1a109c23c820f1f22022c0608221045e3e22110c2b51efe03347c081311ef6064c283822109763e6416b821b1f0508866088468841f07447c78f8d08f20ad47bf80cd010612cc1078f8902623dec0c985070fe1083e987822f1f01074639a927b1b0a3e0c3098f970042000c98793610e5d001e97682ba8007000c7c180071ce607447cb820b8442361a03ac4b900ea3e3a0e8c0031f06001c739930f1f02086c1464075897a12d47cc81d11f21001e0038f9700ea0a320e8c437112501d600182251f05001e001822d1f05000e0c780bf000e3dec0d68f95000601d410b8f251f0204c40998f891f261d7c11b8f991f2e12f497086131f1a185c7c74075800e048c7bd400780ea001c001411b8ef21fdc2364075817e084400e926f000501460d48726800f001c028860d0c263e647c784bb06663dfc1058f8b06a603341464051841e3e5c0288f87001f08cc6c34007817e52a2001c0bf1ce6000ca7282171f02235c11a8f7b1f120d2c003400380063e5c7398063031e17b430686131f323e3c25d800f1ef606ac0d28f8b1efa3dfc162807f01923ac2007c0031f2e18347cc86131f1e12ec7398075001e3e540d7800680eb000c7cb8e73017e0844bc281c91f0208c411a8f871f1201d417884430c860ab41e7839680eb39cc11a8f8904623e1c20b8007800e3dfa007cf8f0a1a3e642f6818f0666046c3bc87f709b211bc03a800f00264c4416282b9057e3e2c7c381d11f09000e73980bf047209047c08f891e4a0d441a58f7b00063dfa3afc0bf024604c479282171f123e0430682371f2d185e281905b2ec918562bf84fa89b31434236400780063e5c73980bf000e0ccc7928f8104620a363548f86800f000c7cb8e7301923e2c05f8d9d000e3e0411882351f0e3e2434f8f99058a0d4c7c78613042653b4bb38f8509fe0a340408f95097a43aa1a9c18f058a12ec1a3850d1f2a06a47be94b700fe4c421a3cc1121d6020405dc00f1f0a11bc2f694ec800f000c7cb8e73019202fc0e48f252a2a53947c785ed0c1a3e6425d94091f1a017c2ef94c6800739cc0648f8b031e02fc05d80b71b3a13647cc8617047209047c08f8903923c94a758ec506a60d1c19985ed0c2a3e3c366848300063e540d48f7d296e4bf497a877924fe3e343fb874b11aa01dc26e800708d612cca5c46179f0e08fc73944d99ce6032426c8f7d035219dc39440038192063c241850d0972000c16282b71f321a847c344d99b3639cc26c8f8f0976185c3af44d99ce6136430bc1c91b55136606a8d9b1ce61d7c25b8f911b5610dc0c780bf017600847398d9d1e4a0ccc97a8f8d00be49c47fc83070c2e136493c475f81aa01fc0c780bf0ebd366e73982bf058a0ae47c28f8b1f0e366c6d5c2391f01369619982109b374b9c1fb94d29b2f49bc7394d95835604a2028c2c9042649bc1648f97004201bc028838908865ce2028c0510f3b3e0411b8f888d0310a424f420b85aa3dfc0c993d925c249bc9e08f8d003a3e5421382130a1a17b475a811a801b17b41678f8505923e1c16b8f9900ca0ac4a73883f0d01002e0cf80650672002c98b93270f3a0044105400b801600349d14d9385620b241658f831f16070419c8d8d84161e7ca854d8b8812210c3c887630fca0ccc1a8941127123dec1cc8f7d26225b5406787e2906f064c0ca8f7b06ba3e2a2c4c8370b11361e9878f809b0b4c3c7c0821b1f0e08846c0c6a91f2d35f6309927a8fc705ac0b04407832a0adc42143e1880e065404082bd016a4be43f1816b27120f847be839902c120a604082bd262d0d6e6be81351f1235e4739812706b63e3c25c882886b7367423a92790dea4fcc1ad82291f0535f6093812300da36746bc8e73028e0d441aa83491f0635f47c78d7fa7e649e26bec4b309763e447cc808b01820b346bdc2251f0d35e6093812300da04c47c4873b1f1e12cc25d8f911f32022c06082d7059a3e0c1118f8691af08d410f8f8906a23e0a46ac8912961118e1e3940a856b0ac415982b505723e147c184631f31225620781b68e5f3e041198f868cf7545c397465f85a6197c25184a50066159c13895e904d50746bc2806f06ba074444a8f7a83a31ddc41f978529da17b40e883f7035e42547ca97090c923e6425e867a912b0ccc9b181a725fa3df2414c5a31f291dc610d82250ee23e023ffc0cd1efd1dc69878e728e673df40c88f7e8e5f4b847c646238902172e2d18f928a3f03247bf451ba61e3e04098821d1f11144e0988f8888b317f421384bb08dd0f76a2993348687125c1a1428d8a36147c96e41bd878a3b3a092c12504f209d47d041259f3a09dc83c41178afa5a3a07cc4c713f902ce65e8cad1dae32ea002c0050166360405986cf0daa0bbc07c83972bc6380a07cd3cf00d602cc35c86bf01f204f40988db51c16373c397835f0a0a0dac70681af037903e60598e0301f2144c44a80f986664f3c05980f90d721afc33981331b9e0d9c1b2811726fa37ec6da87110e260ab40c694d51bd2235c97e9395276902ce00282ef01660ccc1ee93cf05de02cc19986d50d9e578c1cb87110e2636f4146818d0d5204943ff8f64851b0bbc0598333000a116208bc0510c4502ce14680b3000a1aec35c82eb05de1aa435081170e661874a75821702660d446cc85cb1b051cce28c873b1f96)))) (q (q (ReplayFast.packedGroup 6 0x3e047c480a91f1a11f411b846b1f261fd409a9317033e3dea054c05f0bbe4e9446a400380de039c3ff800f1ce6018c00193091f22020c0e08f8f096610b411f8231047602a47c08f891f3253949a68f2506a20ae42f68f8b1ef6067c98b87f508d621c43118f94838301bc00180c1005a00846be8f9681cf039c7c34153858e54da073cd810042003c7398003045a1cca03ad2dd0425003e00780e71f0d003e0078f9900ea3e5c010806b0006030416b82271f05003e03a8f97001e17b42f888791f1d047615c9316801f01d47cb81d11f1e4b847c6847b023a3e4c25d842708d61fcc413930f0f02003c7ca85030a7a1c047c481310a5a34042f38cfe823b01d47cb813d261e1e72073c20b00eb0a3403a926f003e35f41104075856a1ffc31480a91f3201d47bd8f7f001e3e5425e81931f1e49bc286801d00a630447c68459084e3e0c23785ed04b60d1a03ac62901523e6403a81311f12003c7ca84bd01ce13fc7bf86a91f0e04742c48790823b1ffc44a40e79efe065c0078f9480eb04c47c4873b1f1e001c00181291af204cc7c98f7f001e3e540cb85030d523e1c3ff840f036e1e543fa867a801703241998063000e000c03a8f8701ce3e2400583e081cf01d47c382c9057a020441b80c9066601bc00183511ef6002c8758971296e021c98d886d2b59002e164800306964d840058f9880eb0af4040883701920ccc0378063000e000c16e823f0462039c7cb8f811b16072408e81c100ee01d47c6805f02a507060378007006e00fc7c681539ff25da47c884b31f1d04762048745023a1f7c1cc941080eb11f424380751f1e3e4c7ca86132949047600380030e8a1d2c3ef879727125b543f18f7c81cf3e1c7c483330ffe018c039800700060f841ad813e81cb16d42f440bb885e224a054c69d1f2d008e24194aa801b12dc33f400b805a022c0108f911f2e12cc4498f8e800f367401884951f1e054c7be80e701d2001c25d84b909663e647ca8f910ad61fc425340078e5e008c05d8f83092a3e3c0728f7b0e7a001c0e08f990bfa002c7c582cb0ee23e1a003c02301763e0c0068f95092a3e3c0728f7b019e02a43ff8f870c0e0b34163811d1f323e143bb85fd000d070601180bb1f0603947bd873d019e0b641698f8b1f0a067c19c936c804700347ca84951f1e03940118f7a81773dfc39782cf1f0a020439e82c91f0e1ffc0728f7b00ca0b547c5819f10861e44204819f036d008e28385ca801b008c7c183691f1612547c780cf01ca3dec00693930ef21fdc98280231f06068428680650e7a07049938829017507063ff8f8705921cba006c0231f06144c7c387ff066603947bd81a1005e0854006821080471dc47c384951f1e008c7cc85fd0e5e12547c780e51ef6033c16382cb1f0a3e2c19c82bb2725008e3b880231f0d054e0a981c11f32008e0118029000609020a9cf870e5e1ffc0e08f9904663e0c0728f7b033212547c780cf00620b641698f8b1f0a0ce41cd82550a36054c25985551f221a4c25341c184663e0c0728f7b0e5e07047c387ff1b0a187473983390ebe3e2a0e0c72f092a3e3c1198f830bfa03947bd82c705963e147c581c11b260ce41a985070b963e5230ec4950c3a3e3a119c02f04661c7c3ff81c31f0d1c7e119871f005e096c28d471f892a3e3c0118029000612ec7cc82d7018108ce119836985aa1cba119c3691f2e08cc3ff828c846717b47c583691f2e18243068233092a3e3c7cc861d8976146e0728f7b00fe0664067873d262108ce24a8f8f1f3212ec0728f7b033201fc032873d019e00c419985131f0e1ffcbc2875d0ec63e143be883f0736054c2aa94c5094e08ca1b4c0e5092a0524314836905ae1cba1b4d71d06d2187436380ea892b03947bd851b0e3e3e0c19c8f8b092a39cc014800310da1d7e1658d7a8e3f1254739871f0a360ccc017861326763e5c11f8f868e674d847c1460781ca3dec01180290006181a38fc03124f5181e9e18f8b26c20ce47c1451b8036365c28d8f87006249ec1128f830c26147e11f8f968a3703947bd80cf0062146c16482cb058e3e0c7c58f8524f249ec27f85ed0f5e0aee3cf82ba8a3700a4001886c8a270b240178da4846708cc7c8425b8666085212ac7830fca1eb40e0833904aa0b8c9c440e58e5e03947cc82cd1f0e0b5c7c182250446144c73940e58e661cbc0708f7d00fe0394071873d1b3a1c7c7c382c91f06096c3af851b1ce608b47cb851f0c0e3e3a28fcf8300ce12ec28f875c8ebf096c397871f1f0e0b247c1806701c23df4399807f0e7a1d7c3ae851b11ad096e0708f7d0e5e1c7c7c382cb1f160b1c7c2839b05923e0c0e087330e7a033c01887ab0efa096c0a986490c9615542538f908e3f1dc47c184951ce600bc07180e51b3a08fc11d8f971f120d4410a86110e3d361610d8d868e67038439948d78a3e39ca3f8c65b0e3a1b323afc0e301c212f425d84b71f2a3e3c7c892892ee51cf6158872f804600a400180c08d07546439e83be89b31c8c221c6c10cc10d4e161850d0bfa36321a5c4bb096e3e3c7c8808b10d9090616680c0846f109c25d84790bda11ac3fb874d007e2f347bf42338c961a0a107c2bf2d9d003e2e5820f04163e1c0078f968417000c7cb802126c2082c7c1420f8006083c7c393d926c208866c28f82841f4b849878f8103a2) (q (ReplayFast.packedGroup 6 0x1f423d5c4b32af111ae35d8c2282230444235435d86ba1eaa0e0c3cf0381073e0e7978c9bfb030cbd1418585de061237bc5450ded37e628197649bef05b49ed4df38cd65d4a6f8c06f2ec537563398dd4948f15ec5234def8cd63b2a6f6c07d2f1d05a60d281689bd315fcb544de787f63b626f2c6732da5378e33596649bc319c4a2a4ddf8b025c126edc3cb2e49375ea9c96ae8cfb12ec33e4dd587965b5a6e9c3732c35373e2cd959e90832104b6c4dcdae3e5ae45fb4dc980b64b2a6e2c0c527592ace0cc8ab285370a6c7934db584ee42426d9c1a72975308e36086c92cc5300e16a821697af16ac315853517ad2ffe9d788370fa12fee33990a2977318d45dc4bf58dc240a25f6d55d07163b9434f8fac97c71a2c7724bd79b8a4a525e4c7b7050d1ffe1e687fe97731b8c2339750974f31640944b978afe153462c8b19af2e4eec27b4a37879a526485649498a9e28da3fec6f12bde0c141fc922a8fc314e43f0408f811e25243fe8c03129f54ac4a5c69d2b3925263fe855318051ff69bc87fd011e252c4a78b1912920f3438d86b915052c660478bd717924ebc5ff86310db2457c5cb857f0af22f8c5fa8539088a0a8454cc819111626ee1bc87029293023c5e493af17fe18c454c8bd7011e4ebc5ff8bc91296253ca1593dd0e5227145f684750d3a2c640538467012a404a3fecbc90ce22fec31b8bd7088e023c9d78bff0b5644ac42787fd13761bbc5f6853724a920762bf97288a1f1b4ca45408f8b2e023c2c78bf4811f2e9c5f18bd7179211146e482a11032222c408881d0986253c4a5808f114603046da8c031b6616142c9899717da1aac36d850f0c522ffc381869507e221c2047c94f129603041588bd7174e2f8c5e484451b92168c6da8c030b0a252458c858f0b26265c5fa8bed098e0a8436d881710223be440692b5103a119c25884ab0ab614445ff808f03324104611845324712e9e6e48bd70b4616846da8c031b661b4c6e68a990b2e2ee458c80a7012a522c2c78ba707824de25d3cbf515322e9c0b2814d1f6d2ee654c86d31296253caf488a3174e373c5fa8165029a11cc85590db08222ee26e7cf5f1f4e51bc26795fd29ee15d26e6c6d31b6616846da8c030e360f349bc4dc9979236d460185370b262fb26dac5931b693716a7d88169b6b154c6da4db98b5618b42ff4db597da4acc5ff86df2b3a1a74ace864517f61b945e4927706da18a49598bff257e0f5c2d5894b129e5cfc5eb83ff2bbe29fc5cb8ba7108e1f2c8144db38b2e1c5c4a5894f1b664a94a16841e9b672ee46d986e50aa61a8c3834db38e56300a6d8c58f2a550ad61e582b49b5703cc2754da5a5c205026d0c5cf2066366a438d5e506fe0e045dc412590e204947cf4d9d9ab23a3a6cdc2f70631365eaf3831a80eb0d941b382d500e9364e33885e4873745ec1cd918e8e170ca4362870a9b1b126cb63864e9b171b944834d878dca414a072c66d01c936163d182449b030bec43a4d7d83d221249688d7ba302173a33fc38d29dd08ae115867e9af3064c0da4bdd8d361c6a4b8c5ab0dbe1ada46bc2f7259118363069118912b18acaa5489382c2059c0d4856e90e30234092907704f6421241bc2d5278d20a65e28bbd08962efa412c05d2765208e13d827722851ffe1c4841c8fe31a1c77247e5871e401a056c53b104620943f6879508d202c405681b48fc712e428184691b4214ea3d7c6ed0e4d1eb69a487268f5706ac16a84028b0f12d42c3479f890e5d7c9948bcc8ed7034c3b5479d896a53023c1c18900aa061a3c0c3cf071e55823bcc6512a020e7a2dfc2fd2dfa16fa3bbc3cb0ce63e9a3b8ca6103e608823afc0db02c51cf602a80a28e6750c4381425583e61c5438c825528e20cba397c4dd09b649b238fc68727fd08ae77b822b1e0d1c066558c3506de2f2a33fcef71e0e08a410e8f028b23164408b435183ce0d4418d467b8dda1b9432346238c865ce230ec67321f91846017801b03f9181e5ee85ce8bcf06bc3e842ad8cde098c1e282ac8b9710fc25345898c8a19ac822805f27ad14fe5f88b131dc22fca28fc44b2e9d146e34387248a271a14a2244958d120302237c44b0b9911ae36586c703ee114419787170bd111661e4946487c30f24bb6805b259d0da617e8385020a0cb21adc249073d0d4e1e9818686a340cc2e8434b83ce261a1a3c3cf28cd0ce61f793dc84eb184ca3c40a981523fec7ee82751fe10b5e1e0841c859f0c14b8342bb8da2556a15ac2ef08350a3624d94391dad096e33590050a7e198212ac44f08a213ccb33423784fa40fc18a42338daa5cd2110c6750bd108361e8944a841703549ab41d38a6a501a0e8c66f04c6199a0e0c1f102220cba0cfc6c90d820d8a08ec0cd0239039e1e6841e815302a48e5827922b102a613d82772295003e1e492ce80170e5c3828140800f0bfcbbc400381ce000c3b88f828007039c0078e730a3e039c0078e731b3a000c7c7861326ce49ec21d80071da659140e9823b1f11001e007800b1ce5000e0078e73000e039c0018ed3001708c47c04003801e39cc00182cf1f0a0b547c5800b1efd001e00182d71f320b3c7c2808105aa3e2c15880b900de039c308820d01523e440cf8f8d084e001a0cfcebd2bf902a67cc8f85010210b4003c5ed09761ffc0078e7300c6001c6ce82310476) (ReplayFast.packedGroup 6 0x131c76b855b13de053433593d1130108e68228f4520661ba47a78061208a00941e489d513be1b6c036806b002e14c409f87810a9e108c076810111ea02944ed82dd1d1622f440b8819012a1edc4458e83050e08e43815045871e00927a7c5491e9d40ce819903780da01ac2a98144a0670e54012502f8c5e551a815c62f2acd40a63658e78a03f15e4a3e501d8af651a24d2c55502a124ae36584fa871b19d48514071830e538c0c1402592562694012836d071a5c52012c9a506da018480f89f5072626941b6806112be5a444d2836d1262018400b8025203a277c038864503fd01c64d2870506da0184038806f00da191432189e713d6079c10491332e9641d280ec9a50e0a3d3a80ad01513dd269649588c32e2a40744d2892b0e56230c495837512ed407e395892aa03b24ac46193f506f624aa79acf2f2b363cd280dc2231de9273e8ae912f0bfa458a119c67304652696378952692b3112c5eb492b939e580c4ac901b2c06273c4d2952706fe24aa80dc6f1139e580c4acc37912b1273e4e786e5134a0c4c4e7501580e201bc2dd86912b0d404e07684fca00f14d494a4ffd84623c524cac4c713293fee3718d049fe33fc46b9863b1a2d3fc631a862f1a253fb6084904b0d965cba0ebc6610cce0b4c0eb4fb1a29a1c148ab487b8b0613f230dc87b068106e61fc851a81af035c0dc46198c96477a06bc0d702e605b47d24211987a0dbc65e4079a4f23ec403c8127279e4d0203cc6190c3601e41088fe985aa1c927f0c7bb2df53ec6937801d26023ec27eed031270d3ec630c8fb09f9751ec667853319893f0e7e191f7057e47127e1c2b30572475a7dac07d01063ed27dfc3c5076d211642286029f7b126cade4fb9810201f40418fec9f6f3edc1ba8379199d3ede627838118353ec630d872486cb0bf41c2836489bb131c65e44db89ba136a1a9c58106a5136e26d80349ebb3d7462d8381183d3d761bc837519b53b0eb818cb88237046c9854eab8796107a08dc50702353aa62bc96ee913b3a3c3d085e88dd70e34375889c908314344204d359d563b0c0c98ea8929b19bc2e182610cc50d8e4a6820306c521e63098878920b0214152890494c702247ae43b1834e0ec45314d2199d634842248d349f4f17042e18e109f434d4c38148e38c56238a7ced2172686466a7cbc1ab083a5b8a7b2c183031a15f48fc4e7b8f564d94bb0460785c6079430348a18ad2228473d84f69c671b14364861e91532f2c6558c7f1a2e079c7c7862f2bcd1fe607984c1089622a2246c4c7029a3632025c3d300962b82145c533252e1fe4246404b87a63d94025828b15b1012e1e983c515760f3c54d8f0315ea012c5768f9715fa3d9458086df09820bdc7ce8ad91c661114b2b8b029f3b14cc56c4f9787a63c0c57a8f651602012c57684c1079e2a6c1e28abb05ee0f2c56489710f923e3a7b2c3d300962bb41e28abb07962b241e78a9b1e062bd456c963510361f247b28f8f15f93d96a1e81dd21190a2e31483d300962bb47818af52c6a205c3fd84450a664954580404b8e32012cb54804b0e320a2c2a784f485170f4c2678afb09a21b1c0768ae1079e2a6c1e28abb05ee0f2c5648f0315ea0dec99b87bf1f422c0c14584a11bdd0a2e1e98f0315ea0f3c54d83c515760bdc5708afb0f7e3e8458187c5109a012c56c8b0114fe2bf4250905f0441012e1e783d315360f2c564844115c20f1455d82f71e062bd47ce8afb24e6131c025828b05324f4c5818fa10f7e3e3c57e943d16021b7c2d78f9680970f2c1e983cf078a2aec7ce92731f4e2c0c7b28def0b6a170422b864700a6017c02c804a9f4f0f4c57083cb079e3c0c1e28abb1f3a2bec9398ad915362b241bd844105ee2bd424d8fa10f7e201c7c78315095e2bf40ee808d089e50f41528477160253b423391af043647ba7d0c4c7256a3b5c2c293af23b62c027cecac915363e9c3df8fa11f393e9e54d8ac906f64cdc07690b69f430f647d08aae94ff18b42d58a7e9f430f5c7cfc6f10b1e1c9a7cec7d3099e4cd47ccc1492f053e5e24d87372cd93e5636187229f270ffc34a4f919afe189a7c7c37b2ae93e36184926a9f1714c40a14f89829a4cdc3df87c70fa61e3499a840d25b125960f389649f0f053475a4f8597662a240a68b9a9f073ad4297d4fd164903a60b3922301d200c493d852e9f0306a40b24f7fa2d24b1475a4f7dade64cda7bdc5af21793d9638b868724e619827a7c59329853d1e79081409e5b02141524f25a5c25dfa790c031003e044a78cc6390c7a329278bd27b2b010376389943d0b66113c06e8dc885b73b4c16d4f07829a130c7834ef79dee1e52783d2bb2f2514ae943843d0a553c0e2a4871929f13bde9828ab29db74a4c3d04ed9899a522276ad52f25853b3e3ea83a48137031404d4eb587b25e4a758c6c900e93a4617b834a80970a94a76804a9ce71c6438b85e901ca52ca2ccc4d50b323a4437794030a510b068738bd919720dbc61c42bd85820af48bd452789aa5214a0185269cd353c42b74e499ffa0c62714ce29226138ce2da87170bca432c82f4e298a2e500ca4242a98d0e0aa2071c0e31b29388644985749c2303f408380349b8b06446e24e0d83225c4a3cfc03f0f3d193631f864c9c0b0f1476a4b2586ea2c926ffc0811f85375e2c096ee8b93171c2e44c239bae))) (q (ReplayFast.packedGroup 6 0x4fac3eb8493073e09249e9411b93ea046c10283530dda1a2c3e88ee507e21d9c3e78d0b19e63434b448c2d0b5a0bec36e863924a613044ddc34f19f91f3e9d785850d163b943e78cf919f630a424d85ad05f61b749f584c7069e33c23e7d3af0b0a1a2c26189bb1a32126c3e785590c5220c4b85885d142126ee31c89ba93c70bec36e88629377005c3e883f107e61bb451589f301811d9e2dd8def250e37d42504353802e08141a989e519e63434b448d0917ae1bf6ba18cfc86a7081437e835319f233ec67b862b0db217bc7728c2905f6238c2d6849b10c61d9c430884d0caa418ca4b8249169207740c245ef802e33e42d6849b13ba19dc4d788610bde131cba18cf08bdf296c4fe435389860d4c68c8d170b5a1f3c31489bb0cee17bc772970b186a2d5417d912720c526ee2d6849b13fa26bc2c2886122be30d417d86e110c51f3e2d684c3089645fc51588470dae1bc439b82fb18690d4e31c84c308961f3c2f6965b145619dc29a86f10dde0d4c68047cf889634542d586d917ae494c68182fb067230ca37ec6870dfa1f3c471c4c7110b21f467847cf8fe230a417d8cfb19ee18ac2d58c410d0e1d9c42694970c8e5c2c0f28b488dfb1fc422584c30dfa345c61a85ab05f61b847f892528dfb1fc433586870c72130c225835318620bec36e92530b52198443e84931a02278c0e94353889616ac36c8bd724a60bec43e8c2a840b341c67a8d130986238c688849b06a6343c376868b275e1f447728e870b0a0f5c617855905f61b7441788850f9e218c2d489bb0c52187c10286fd067926ee36e89ba86a7126c2618d130b5e1b6475c86771dca3a1c61782fb0ece218c39b885d105e204432a926109ce093c0a4814d01da2d3c1a98ad29d73126c4fe864f0b0a21848af886305f630ba471c6870fe2238c37685bb1bde1f44250928707e237d601995ba91c7344c68786331a1e1fc46178cf50d0e3a1c3358d130c8e42bc46d82091faa38b475c91be8237046c686872b1945046e4fa886b02360d5c26188e3275e16146fa8ca91352126c3a185590c5220c4611885d0ce6418c59c4df5a75e16142618df509361cac3a1855913f218a44188c2310ba19cc508d06316a9238e261844b1e9e32ac6548ca711c618aca3d8a110bd93d3e8148f4e873b16b424d84c308963ef4a0388e9102e0e749a84f4f8986112c6fa849b0b5a1d0c8bf85ed0b0a211c42686770e464ad442986d72c4e19541ce87669beb1cac68c45ed8936430208dc11b06af33ec3958c9e82371a1c43584530896130c7a785ed0dda16ec9d78def0fa23af42c284a109264a1c21e81af05a21564018958706ae4b7c201882f06ba397c6ee8e551bea0ccc40a84bb01aa066408d82a09e9f21ac22586871e9e32ac6538bd710fa32827a7c9f51e9e40a63958ff0a02b005c335868711b6408c26c866127861b0428d4f4f802e130c22590230d0e1cac68b887d0b56559c68288470dbe1cdc17d8c352a1e10044474e879d0e344a7a2c0170de2543c9e187229d0f14d46d0c87d19fd27d663c8c7318ee31fc22584c31b4231f424d8e8718f61a2c9d789f50b0a4ae2743c44b17ae18ac63a8e838dde28aa6d0cc7309861a1c4fa82a110224ad443e8c7517ae31ec9d796b71bdd2f4617e843d0d99296e431858505f6457c6144a3d8936112c2618a3d0c52567429882a1102e204442e92b5135e59342ac4a3d8896126c3a1964d218128ae24d844b0e8658cc8604a118cee21f2017c02f2cdd27d6639853510fa31d24f7c14d012a05da4f5c3952ad5279e38d945b079a2ef456581e901e636824f1d521102d277e36f85ab271d276e91d92330aae43d24eacbcb177e2f1c4148bc517ae2f024cfc0f3113a000a4c0c0a1216a015c072497799f6289c68949678af222ba32dc5790b1e1b1c360856f0cb6246a4b1ca8b03d22b4a4afc68704b525462bd854d115d24c600b937e925715ec2a788ae924346ec67d491b8b1e1c8a47ac3fb0d261c92472c5c10941236e3359754917b580435c86c307d61ca41e08f3d283215e432f856e915f163c2d3488b8d224cba3c0c3b302c91ba6b8c8bca84730524a1f420d83e60aba036c3cd084501ae1c7960880c324ac1974027821e083436584f6804b40a4197401780c20db47a28531047240dc00b8a2b00d601b4012813f01da152451e84c109ce205c3db884d0dd2009cab1891b0f0225dc1b889510792040421188db14225cc416e8bd1012a296c14381dd0ce254a23c0c06106da40dc012956312363d142988239145601ac036813f01da152451e84c109ce206c3e490cf07ca267c3c0895103c6366a3c0c06106da40dc012956312363d142988239145601ac036813f01da152451e84c109ce205c3db83c902024f8c21188db03ba284416e806f812a0a1a00bc0610dd20de4012836d2ac6547c035806d027e08e40378027002e259c472837f1242040445780a112c65cc422280951fc608a474346e980c20db401286e92a3e0de44af46e980c20db481b89f48473153c7a24061847224c481986e900c23d3c4ef802500d65b6c4af878101da5174bcc853113b6557c26083cd0b021a944f3902f260640544f54781847224c403090330dd20094b6d895f05ea3d3c4ef806b062e1efc3e392b510323a2c4ed86d30afe2074bcc85850b1e040c4f188bd13aa) (q (ReplayFast.packedGroup 6 0x1de408d858f0af24ebc28b8599046608144354599823623a42c78579275e145c3bc886b13aa0bdc2cc872b13ce32722ccccef1a0a345c56c86df0b561fe228bc6ef1c521662102c0170b1e4ebc32d8a45040a1bc448d85170e4d23be512891a91d323a43bc811b0b1e29149d7886b1422071447782051457005c378872708025b2a477c017148a163c26a86ef11dd284600b8a450b1e1af435c88ef8b225b2a102c8ef040a327465589e79942256465342058e56341461a8d1909820f6410249bb83a63282477cb390e562d52474c65b0235238e36a83d128f9196e343858f1236196c9ba86c30de237cca509782910b4fe42b948578236207e2a98966840b16b412782048f3756d4477477998f21de408d8c7118e6163c2bc8db1115e4ebc34385310a8e31ec63e8a4918e91de608d8c7918e231cc2258c7f0b1e15e49d78c7b17ae3fcc63a46fd951640bc56a46ad8b560bec370938f1d691a5e1eb851a8c8705347c143018d8a1b24180851b253637ca2f7c5bb2e41147e2a394f88a23513cbc94395a70e5c821c8c88520c90e2e2a985a6840b0bec1cf87790fae19dc431887d1ff5046e08d86cf040a215c1c88ced19ce31c46718ce90b5a0e54613955d07160fbc7728629083a0ad434b871913ce2d1a1cac4c3072a56846754395945616b431785110dc2284433b92bf07ae1e6a1c8c11b040a215c1c88cf318e633d467c85ad072a457c77285850cee27f435685ee872b30a41ca84c71f9a33c21cac01709362774288881e8723046c1028857072a2fb400b8bd111c6342c4f2844b185a0bec1c88d0911d2130437e43918c8655ac1b683910a3e2f0a471c44b147a238c619955d07164b341f786290a620ad4b2f81e516a5238e00b89f309860bec4748d152566188c32185310ce655ac1508b5306da0e4440d81e528e6023a1cac6e51a0e31e468884c30936238c2c283950b5e14444fe8eed185d0e561ca94be91c74ebc8af8d0f185e14462d7851090af1b94811851b0a2b0fcc1f8835a840b046c1028ce718e2338c6748c9d0986215c67685ad11c6316428a48859fc2214228acc9d18e21b943678c27110a33ac959868b0c862ffc71986210a2a35fa442c3d905f61b3c44286e10a22192c9c848e38b5a130c367952b211e4ebc33b83d719d6221462c8c26910b0bec37086b70ef21f741278eb5168e07140a68aca90af275c37286870a3654ac0d7867f93ea0b441adc0170181076616881d9087a148a102c11b0dca1b3c1ad8cf318e633d464f820519f219fc25f84c719e2215c67b92b30d164ebc32187d10a2a55ac835862090af31cc64f867f098e33c435684bf093618bc2c985ad2a5619dc4d7886110ae554494f467f802e126c4ee867f103f33dc31193af0ce616145a4855928ee418a33fc0170b5a126c4ee8511185218bc33f85850ab220bc41887c3109621742cb8f8f1dc2419432a8bbf169207741248673079e228c153467f802e2774a95908f0a2f10044cb451185f61b8443193eb10c258e2102cc7319e61b9434387cf0a3654ac67b81af13ea0b44a76840311c616ac343952b0b0a1b9428d83d70b1618a410282f30d5e0bdc5df949d070e14c41b381150a2e33c428895eb103e05344248acd292e07749f842058d0e081436f888486b7005c08d835b0896296c5e88d8d13ca342c33f8d092566188c2988673169a368494a89ba9b43205c42681e51d1919fe52d8bd11b1a328c6858da1097e130467e867f0b261b9484787ad035652d26d0c44b11d230b4317965b22fe14c4428949d0f923e3c5e14d8d889628f46c695a31a29363626188e918b230ca474c5ab05f61b84474958b24a52f4663b8a3d18f9296e22586e50d9e1a1c33587cf0b16146ca95862907ae06bc4fa824905a2100c6c68bd1108e213c52d87d310324ea45e1839f293a1ad429884e497a3112c23795670baa16a40f3866117a22f1a6c6cc7718f6559c52dc84f10320a84298955486b7568c1ad488f8b464eba1adc01718f2329468384c313d2343c1ad8d11093616bc52d92bf2a5606bc2c2887d19fe1b7c9f582fb111e30ba52dc017093627a4367867713fa36343278585029a219c8478ad30fba07144cb8b4f0802093c92d8c2e86b7343c683868713ea0924a76835b0dbe36821adc6872a561614372851b035e0f5c3358c7909860d6c52d8205073e16a43ed866110665ad252dc58509860bcc17b8bc5293a0e1c2988367022a145c67f85112bd6207c0a6881315a6139c07694a293eb4f4c4728df286b70f5c63c8c2f08060bec16882050b5237ca08dc11b19ce33bc6388ce319d2130c4fa8c9d14560d6c34593af0fa21f3c772858507ae33b461385ad0dba4fac43187d70f3618a4b8596e7168d1e6e2d688630fae37d4508435b9456130c6748cef19d616ac31586d906b633b4431879b0e6e28443eb8819110219dc7728c2714b61c8c392858507ae4fac6fac64b073d296e36286ef19ca14d4745870301da0db41b99457177928ae17d82f7184e518c5de4a1190c61cdc43088472cfa4194124824f03ba06145a3435b99de33ac36c8ce90b56130c343866b0fe2309c17d88630fae0d6c2c292ad27d62b2c24983cd0cc21aec44d435b8fe2309c17d868726ea1c8c1eb86c106b637ca4fac72b19dd1f3e00b93af0fa206bca5d8ebc86a73d1446d420590c6) (ReplayFast.packedGroup 6 0x3fee8108d00821f0304369857f0466043c3958ca518c62ce4084854f216e5cbc27e8ca3097e1b0c220814d1ff607946548cb11939043e060857f04661cac55e83d1021d40d6b508a468d5b030462e8d051a1a131c63f8cab0da63fec3e786f11a2e1ab461a5033ad8e418a35bd0e10d6d40a601086290dde1a1c335871f2eaa404e34b87229ff71a1c335865b03b3146c0ec89f49ff3163c4f24fe187de3b941c4824108413f3699b84c71f830534b4e4fbd8292053418e8d0c9f4f3b2c37683949eab211c429967c9e9f03043808c5d0afe31e467f8c2f1a0e169c17d83d9115f131c0a6858525791c062bf88ae89f70534930431d899e5e0a0f5c31d11a901861e784fb00c2134c26881f103d600d2374c6e90e013d1600b87249ddb078c0f28bc49d730fbc4f685149d5347e496f8e8d8b2e1c9a6efcfed018136c696f8ec8821f040c2c1854f1f81009e2c1810f004e21ec73c805f239d35fe2b480c099f325c492987c90882404c99b4cf3986225c461546e98dd230541b98baa8dd30df43744bd797ae2f2a187c30f1afd2f5e0f48b548ad3160c6ef89490206153c43d85a700b215a4038411b8b2e2f5a060c11b018227761f595410782107c45ed74508dd21ae0b1875f0c22001a414cad90a6a2b3a32eca6702c60c3432e46238b2e0d6a1abc58f117903061ab88290a62567408d86cf018221ac31183c70b024e7a435c6e52bbe2774435835a90530d5c36780c119ea046c52d88570c4703045df8acd0d9e33d408d8e8d19f216b4311858f0af236c49d794132bd219dc67b8c29169218bc30046238182046c67a8acd1d1a33e46718bbf03ce33cc252849b0c462d240fd8095014e3f62311c11b018233d46718bbf193e27741e286730c4633dc1bd81e7105218bc4c3884721421ad495a8c292be24982746cce3193e2774335858b0cb62d1c3118629169233dc743c5ab1cef0254303435781820d5a531c39324ed0ea61d489f4905318bc815949703ce20a251eca3d011d005e00b8a6289b7005c26d4e33802e3e9a6e4c0171b91384600b8e1081bb005c06e4db3802e36ca51bc017146d095600b82548e5f005c3974771802e1dc2311c0170c4516fe00b85be892b005c24a4e29802e4c2246ac01711a9090600b824094c3005c5304a83802e2a0a6fac0172081373e00b8f549b43005c85842e9802e0ba26c6c0172e8533c600b8ff887cf005c1f34ced802e5b2a619c01723452ffe00b94c8860f005c1834bd7802e5a62508c0172d8127fe00b9362932f005ca5d48a3802e228a490c017132d23a600b93be8d2f005c9e1447f802e4c6a237c01725490cf600b926c806b005c01a4317802e497210bc673184503060608217194a0c5c2a3887d1d521a1c4748c9c862f085c65280c1194213042a98c5910ae4acc60a8bab205e329a10bc0c1042e164c49042178182154cace862911860db49598c5908fe046c34b833d0dca577c22989210b0a163c10b84c1098633f210bc217177a309c8178cea842f112c10b84e9102e206c42687c908de559c3598317178d085e10b80f317122f1c5e182092ace441c423816d2c7d24862a9894e88ff1a5c19e811b018211fc45f89d5159e130437ec55318b24acc37e8aa08d2f215c060433d8236030423f86e513d22b4c42b8bc51cea154c62c88c313aa4acc617836d19fe343c17a97810dc6130410487bf2ada1f2c2d7833d0d2e344223fc6cf078e160423f8a5b0a6227fa23fc0170dca577c4f4973f2925030608d80c1194a32ac4d48c9d08962754650859917ae204465392b50dda1a2c9d787d12bbe246c2c283f919463b5c3b38ca88183046c060847f0e5627e45e5892113aa28446824bd19a2e562461a4a11823633bc4bb8a1093ab005c4ea4a11898213a4408881b256a1f248b48c350de20fe4a09851b0b0a163c68c8ed71a1911fe060847f02360f0c77989bb08a61cac56c8cef12ee34142608a1109d203b47d58007070a07745e887150af234345ff86ed0d164ebc61195df0b0a18a43b387431a312ffe61a8d170c8e3fc4769820923592f4636a82330e3651f45aa97951a320b8c2d692a8942333bc40b884d0f6e284438a857917a22d5404a90ba97a33bcc5a38d1922fe18a46118ff0968f098c4fa4a118f6e0f0c36a82330e362d54bca90ba8183005c23f811b078e160481a8a111fe61cac6868cef12ee341453685310b4e16142cb80c1051a577c68c86b928f929b600b83c7206a296c35f86b912ae29b252dc581078e0714a3e85c894933c9ca054a2587f24f72508c0170b02163ca178dcf2d95279ea098c3493ab4f7443e83fd132d26ee00b82ff07861bbc9ee95df07fa5322474cca9147a328a435c2ff07860ff47f7908e90af0e4c46147798b1e5e0cad585728237215c08d469990323a2a102c2d10a35046e3bc811b040a33d41ab801713ba163c2bc93af22be33dc61485ab05f650ac541886b0e521b0c35c8cf90cee1a64bc184730292540c5a44205802e23a4102811b0b1e29142bc93af22be50ac54187290d861ae4347869d0d421a642b7847328b6128c2d384210066007c10c82011ced23a6102886b0235189e76585bb270e189a435c0172046163ca1593748fff0fbc3ff47f9802e0f342be8a4514225e722ccc9bb1939145e34393750e461b0c36086f10ae252846f9420591d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55a26a3c5b71e2d27f62d789fc9a271bc42008e8c9a2315fc36981030a9e15a443d83c72bd2351a1a9c0210c521a1c1a94d0f8af21c6a683c033003e07f267cc01b01491e0e3c180a51d9133d6019826899e718e431e897098f3050c9e78144985b133c2bd85759c42036c2ba4c078da6133c3664bdd87fe0d6a5e2c7170d550fd61fa83f706b50e7636d839c8c431cac78c45bd8c4216f430f4b4f99fe14d467a4b2b9dfe13da569c1af06b5298e06d8166946f0c141f2922b291928ce7e0933685af0f9416b4121861204824f4c4c101e63924273498b87020de460a496598620dcc5e3496189865a7c99b41758a823b62000c175000205da4a8c49327f520a608490b6870f4abc51b9490821f20a456640c18182043c6c383868dfb0bec341c24f0d590e1e08780c10dd60e1a33dc305035a06a4341836a8aa3488c1b54387821e03042a8959d0c5219ec1c386e50afe411481189e9126a258485089f28cf7154453143878182043c375838683b31a1c33581d8870f043c060854d24ee0db4372898b0c524acc4a88c5d0afe0e1c33d86d314662b4c61685690dfa0f54a3e896517b92b4e42b810e9467318c6038b2b18f607942fdc2e324ae3b821c3cca50cf62d3c1718c79021e1b94060854d18ba25444c592b324ee33fc68386291a1e11d41b684c70dbe28cc1c381fb178a3bb417b96830f8a1efc3d287b70e6e090cb7d85f90bf6344434391749467043c060854d194a3d3c2b48ad28cf703040878a330cf530be2a692b2985b30545c48c2d18560bdc7c784c70f9233ca519cbfb0dca15fc2a68c5d12a2262c31486eb14652f765e18e911a152f5e372898b0d3a54aa33fc6e50d0e146ca9581af0cfd28ce95982330dca0e8451986fd17ae19fc4b28bc32142342a4b2c14d17ba25948508d1492cb0bec2d5896497bb2eac7c18bc68cff408c33f851a97af31d463b8b9d18f6131c81746fd959e2b4426386fc9467301c6188b890b560bdc4b2467b994a03045fd8ad3021e15343758f4e821f03040878a330cf51ade1f589c48cf719ec63f8d1313f2043c06086d30afe317482994271a0a30d45aa82fb1afe2b647de8bdd07922f2c5eb8c2f0fa2345c2d586b71a1a133c2c795d726ea1f5c86e8d188d6f1f4468b85ab05f61b8c26392ad0d6e16149ba8d18985f27e428a4bdd9f7a3174682857f0da651f46778d19049e1ab41d28d0d0fb2163c42e90348cf7043c33d80c114670facaa083c10da615fc38d8a33148f11bc8894a3387d60f042cb872917ba107a4b1c6730a1d19ee33d810f185e41744b18a3322be3fe48294a33818228cc67c82fb1bbe291c17d81e906e60c5444a87bf0fa63e64376868b0fa2246c1eb971b1a153e6668a8d0921ba133c7cc4a47811e291c5e14ddf8da615fca138c5d072a377c17d81e906e622547d38d08872b19ac34386ed0b760e546f74fa7899e163cbc1937502924cfa6efc92b178533e64958c2c94671b4c2bf942712562d324b1cc2f1afe0304369810f0afe509c62e867b12c61fc482988bf11ee27844eb8ddf13e5258e33d8d7f185e417406086d3021e15fca138c5d2f3633e482d8fa712c6053451984c71782340c0f48373237128ce0a682fb20821adc0478d1503d20dcc44a496395162b3c4b18ad7098e28ca7d3cc2f0cf6030462e8d7f20ba15fc369810f284e33e482d82fb210e3e9c0a69061098e2f040f48373112a3fec996506185f603042bf810f2082153c1d0905f8c8e11bc46d4fa78cd61a1c5458acf12c60dcc2638a09112a16a47d38ad4a0b75e6c5c48aa118560bdc0f484c7208230c42d596b299f35e6c5858a7716962c7c17b84c706e641045a885ab0c5633e4aa9853120b541760608fed021d291e12784cf0b1e5e0c523814909260e94a8094288d6f16b412786b6a0b722043814fe1849e45da6efc14d098e40ca617c0c1021e377c617892b18ed32c617a8894985f2e740608c5d18ea2614369810f0afe509c33d8555098e32c438b8fe1185e414e8af904b9dca165c4904fe1965607a434387f1180e0bd41b98a09112a16a47d38c7a99632614a13947d17a230be63a8b2b18ee2e7463e8c07098e07a45194bd187de046c8af49998da65d2233dcc7913d2043c06086d30afe317467f86db1afe2b4ca13881d0b0a165c2c78fe11a0e0d6c61784c712423ae434a92ad0e4a343c2d485af0cf6266468849718c66343a356c49b098e05349c1855e821f1ab40878d13195603044b88bcb13f215fc62e892b0a9e22a46828d0d208a03b426386f10dda2f424b8c6ad021e27e40608109115315fc2a7972f0d864112356c0c1021e344c62e854f0ad234143808ad91a1a1ab463f8bcb05ee131c82088a88d5b043c0608c5d1a0a153c3808d0d098e31fc2b48ad9029a15fc6898109046613f45aa86ad0882079468c8cb119dd043e395810f1352329406086d30afe3174495854f2bd2328465183a11672411c2638971175607a482286f10dda305465385ab141141161d086e892e315fc36983c305fe0424a3e800710d64a42374d5df06b50e862cb85a6821f0304087872b194a2eac63182f70afe31742b4854f19422af438086db194605342639041194e16ac4b88cf910c61f74374882f07421bc4a89855aa08305349d787d10b0a40de1eb92bc99f31b6c17b85ab0c5633e2810c4bf2eed) (ReplayFast.packedGroup 6 0x45528b1c6dd0f7e22048aac9910e0614dc5d84b9b85ea2e6c49788a8a28716b492950db8afe1b4caf48b9a98671b241a34255993e436c66040ff84aa24940f980ff068e5b7c2288c32a27b5e0456042078b5a212443a917f097e081a898c991176917262c085c906da44c408083d1031a061ca539368a2634f142e4487b8a6e57222e4c5c910f6449e2c08fac90f718842e4887b1dfe1b442c086710c9a1a94b7a83d31736188436e947b0e06220c9689121176256dc59e51219026130443a85af194e58d465a487b8b0221ec7d6c3d10d4921ee36e887a9dff4484767c3c70ad121ee36885811a2219c43528baf28f65bd41e98c671676078c7d045c98b92188436e84e128f61c0c4418849102616662709127231a16622e4c5810dba18848988eff07a2061c0a494a7227a21ec65f947b0b921c0c6338fad11060bec767487b8a9e369443d4eff8c4244c436e913d220e3bfc89fc53701813bfe36e9131227a1c0c44192d11a223bfa89ec94928f6499465649498b020f4c0c6809f1292153c8e7887a995b32b465f5139803604a2898c103020232fc8508baea2431604081854f030e21eca5384512241449e65f8cc9194a58d46594cad995a415c64f51138e563062883cbb1167a47b46644b9b85ea2e6a87ec1e72a8943d63958b87183e079c8328851109a1f2444483150d5e1c0a879c5af041242f4301867708ce21f456050ef889e30ca870cbb721b716bc868c20908ce180a867cac318d641e417d839f074a0f5c0a4814d19a25e0c2c79598a19315e411950c383ce07945844ff1a8fe205a65eccad093632f27d6cc67049e2cea5cdc2fb17353bfe65f8b3b2cd22eba0e0c6d51dfd03fe1e780ff0ee2088436481c09a8f0e247d6426d818609b233dc5b31a8d0fde1fb867a9d730fac75c490581122412679ccf31fe136d60618db487631b141d84781834e1e02326c64d1be93ed6018969686b301fc7da40e386b2038a2dfc6d50b7d379e05f8de684db011413650c1833a5dba6f2c3cb1bc9161e0cb8586880f033420346178972185a857c66f27990056041801484ab249412a4771924a1dc2854c72b17594276310808f12e61b7417a92d50e0521fe2a493dd0b2621fc0d597709eef48ec926847d1eed30b62518c2c87631b2c1d8978288b7017422d506d8d9a224427797309fdf0ff47f787ae89bb137465d4ec98b025c4406d8ec8a0cf33247458cbea0670f1c0c64ff982123eba7f0c1451afe36527ccc3eb0f5d3b660a690329d235d0420f4d7f828e03640a24c578dba1b6462b483b879619cc6bf81848d3707c408280068b3b1bbc1ad93e10b3a14a230ec3f30c3a039c0d4869b0e510fb61f68eb3107642726cec5af09362d42684c6dd2a9133de2cb872882371c8408d49658db22592675d0c3011d31ee1c08379184113ee26184fa986306bc0d5852c8df70534b14463d963a07a460f46218df6188431e83d11a1118f6319863c96a30bec7f0463d8c7a30c43108ed921523a4437d8ceb19ee19c43148b51012a0de43958ca707922d441c7806b2cee108cb708c7b264241b268ac5810d4933ae010862919e607cc92490672c5a1b242db834700ba03ec01a49658db61b7462546fb8c423fe431e89650df633dca0686211f31259631e86fb0da618844b286730afe1cac23996f8986318843198d1492cb18cc4b249718c5618f486049658c7a188456a8b5119d602547e086fb1a2a03043388c3105ea2594369872b194e15fc9e88c7b03c657e412793448df725c46ce86fa9a13160485746fb8c42342437d961c9a1318847fc46fb8c6618f467b86211f8218a4618896515aa0bd4bc087c710321bec07990192586110468495691cd315e473450c79afe0a9a80cc0f3203136761e985810d4a33de3108cf292e31bec3108ff90c7a36743108cf7078e16042e486a512e133de7e086211b3a18f43198cf6a18318844b84cf79862259467b8ad501e61cacbc08ca70f8e206452683571d164b0c6aa50b18e562eda857c6a519e534862228d209cd31b0473450ab8e5633026cec6fb0c4218f46798d9d0b021a941e68f989b3b18847fc863d21520bd41b98cf30ce2587401086291d2203ccbc090190f8e110440c962d2ad24b0c6ac8d9d0d8e298402b80031db2584404a8e21169942a67e086331861426617d86aca12b0bec12792b0a12330b4a37508d849e05348f543b18b1e0ec2835c54f020641ac43d43b187621c9a842c3c10dda0fac75b83572c021c9432ec1a90cb941760a690dc8c4341743105079968233641278c6a8c4341e4310507f8e562ed283cc02120ef14543e850759d52055c2c787aca0db093c7f5506b8e2e53a4a055061812a03cc001505d804237d2710c5791c411a66b9b80f30d321f1a69fc5370a7234fa10bc0210c52085a1bbd2d717260ddc5da4e698d8e163c734891aa0b70f4c15d50538db61b645f550418db61b6481ac72b19953aae200935c85d30ba47554ffb80ae016c0c64ff98c7a58627e0c0211f7b3e3c7d3cd1306b53e6639596f89f1f0ffc347950e9f07160494e4f4fac3e500a78cc4db0add3c5e9708146841b19d41064eff87a2226a776c3171c225cba76cc63319d53a463198ad49d1b53b491386629c93084c91395e09bbf084c91390548247048c1fb83609aff513415548d58da200843148a6111aa)) (q (ReplayFast.packedGroup 6 0x1124b2e916e8f471e8c12349d5888a0a2a43fc87f197d257669385351a3d25267c7835a90ff14d466447fb9a2615e431e858f110a128c3bc803102c118f61fc8f9e891f1bc448d41c782062522013c6d90db6332a012c0252e4e0094013872b12ba21fa07fc1dd0509009e31e86f9004e03fc7db898b0a6e00944ea86210e56306460b81c70c9a111440b8c7b0ff621642d78467091e08a430147bd987614dc614463d8c42009407f91130c7a1cac60d463d8db614d4381872b1106305440981c68b9b5bb43bc961f0d8641d2103ca991101071e60c8c1b2c6a305a07fc027004a153c2bf84f7040e03fc4148ff902125b7c27e84a7216a1cac60d8c17153e2c7460a81c71839081e62e93c5040e1be42a7802709ee00943958c1b182e2a7c58e8095072e30544da853721024002103c027004a1be4af1872b0a9e19d4368857f0ca61c0427b86f9170e306c54f8c1d180a131c3de80ed040d13de9638efe804f009431080270b9a1cac60f8c19137613dc60d45cd8df2578c01380250c421cac4ae8c17183e306443f960b169e306a013c63d004a153c2bf81092e5e1b0c25f8829004e1cac2e6895d182e307c54f8c1d208a2c7476c8c048c7b4f1401286210e56257460f8b8714a62c7431e967520ca0bdc4288c050f9256cc4544a538e5643d4529913f18352ce69998c0c953316bcb9d49d58db61be47db40258e560092078cb5d16d22dccb1a8b52804b0de40788cb7004a1b7431089bb199a08846548d4119861cfcb1a40258e5603c44e6802510fe3332012c0f1004a2d0c04782f51d2632a2110c10903e3153c2bf83a109fa2c646d240258e5603c401281f101fe330c11089bb1999088636e86210a6a2a6411041f1804a03c404782f513aa33ac563864d19ba08240f88cc32f0203cc3df909d0f9614d46e99339199907c662e8b38804b00944dd8a5280c31ac4274402581e232dc66c89cd0dba18846668c31004a330c29a83790f3500961e7854f0afe0424030972f004a13440f88456986303c466689d5158e1b743108ceb011e0bd459c8cc3169f14d43cd4b39999a2734369854f0afe57a41d08c6d0e023354263814d0f7a03b4b9786c30b4e0d6c2c2868f206e1c923dec7bd1465275639592f313a9278e2c094f893ab19cc1e980f10b022b8c6888cd91986350465b80f10dba18843cd823319d503c607889bb0e5603c459c89d513c621fc00c8029010a26cc47988bb125e044c0798003012a26b259cd2f301e1275639589d494a73c0c43f811f8ce6022408f49d581e218844f189d514a6249443f4a538df20e5c31080f113c62754781887d0c9a446443f8a53138e1a7c7ea4ae38da2226a4eac9d5137726ec05b887e93771bbc2c989bb0f59275636e80c110fe270c4d9892f135a3ab429c879a90ff1bbc1a793dd0b2615244ea926726b621fc75f8c3094af4adc29649e398ba03c2486c5af0986554a43dc6750da254c2078c72b01e117262c0810107a2502c2e4818681ff042407f422183e6088239bd4350e5108861109294804f153c01345c99e524c1a2ccc7190e2e2432275c4eb0a7214dc5ed44eb978214d45df44c598e614dc64242559e823d243258f1e849b2b8c57484671599081e1cb89b483bf34fc5a741c78a6e295a078c3790e6e081c2cc947b0b921b74310870311062224440881310b21f2c12a89e3136e32ec5608b3d1942193466585af0412180c230887b09ca13ac35a84c501e24e840ef824d038d278e44488591106204c36e86211e2e130494a8e8b088203b4aec89e31106204cb1a888910b2448465a86b321a1278e41686dd194e16bc43a8d8105e6318c1e1800725221a9464e81490af2498465142559106204ca3d81f3219250f426e825519763284272887b888a32ba12ac1f31112216444188130dba095480382219d1611040768c3304411cde2cc82070ce2172436e854f105215fc08480ff1cf25b7c27e84bf09a6110485a850f0e6e0f0c19e8167136a50f443d8b3d1996331c6578d9d18d121ee4f1853710f5278e55e8ca718c62ce42d789e3101521ee1b686dd0c421c0c44488590b6221ea59ccb391946327424d948e8b331be4af186210b92081c36e8cad28f61c0c441888925a2204c42c90570b3232ea82bcf17252a1104aec887b2f0243845d54f178c9a0952656c6f9072e153c5cdc57f07422c6463c49b58afe153c78b84fc90f72af48798ac48b3344f45d844f790f60302103c379040e1b7431084f7110651ec38144f78c42204c4248599195913764da84dc840f081c2e48379021220a42e684f7138633245618cd1115241e46359099196513de2a781090dba15fc27b84fd088212fc310917f2286213417d88890e06030429b89b9115231a239bcef31cfd17362bf8232840f1be4af182070b921cdc5da8ac3197e173407987c71032419a39bc2070dba188439b8bb1175e14d43cd8bac8e6f0bd41a545cd976a2b0cbc08cbe840f1be4af1857f0a9e172436e86210182173488385370e06220c42492d10faa1cdc0768e791736081c36189c3208a433a39bd1311322415c5d645cd8afe153c36e90db0b9a03b485b8e7909fa12fc26984412286332456185370742058ca0d85b08b9b436c2bf86d30dba458c8aa85cd19922ed429b95e91efa31aa2e6c5ad0b9a57d439b51558dba214442687c91112) (q (ReplayFast.packedGroup 6 0x2d12397c0fb02120414072962519e22102196cc991576320c7438c6e86430c8408883250fca0cb22b9c6192f0a3f6a196c0ed027604244b3832b9e76009465b80c08643044419287e502220c9409d810912ce19c478791492dba009475382150ef1076e4778b44822304441959457065a0c8468386110e32076c2c7865b094615cc71041db8222515c19683211da63cec01284a51d4e2cdc4da81da86430444195832d28ae1c641908a450b1e1cbc2b894a7261e04fa190c9b51da60c8401284a51d4e1de659b81db83b614ba190c9b503de1b543438a992eae00c43bc80bf261e04a409f411186420442477cc2519be333c63782fb0dc216acad48ee083ab0854bc281d51be52106343866b27a6198436082048ef353448a48268864315541c7858f0af242dc32d80250ef2529c190847508a625dc6798647245e416491d90930972068442043219cd215e42c786710d4a0c846c985e90d3a57f447741f1817e09a2088c38f02223cec0128ea7166e07c4442852f1e2a39dc37ec62f0df939de2d681e505c60e4473b8c829e771b5478fc6471bc53c5664d8f1518c13c7609481409e273c5464d41119e260e3c787899d1d4e04445a8cb37094a14bc3418ed303b51a0e33891492dba08540ed452f95f62b8457a8abb16022abc58196c909361b7c5a841db966e3bfc0ed8f1705f63c547bc852f0d053c5e61a8c39189e315463086fb888a14cc37d4f159ae2190c6bb41db9932304c64a8c831936082424d8095014e3f9a088c671071e5cbc287854f0afe1b0c3638111062e0c841d0820506b6076c3478fe89e270e3c0128f0f8d0e4014bab85b50ce21b54485937524e617a41909274966f2ca45c08b37150a190c5bd4eff9a9231146a7864319112d462d78b5082bb0ff40ae4ead891e1a443fd488b8d224334445964b04be4f1a26ac4d527cd3aae3788eaa92332464662488599b6325c6b98d4d18b63ab46ba95c50dc20bec8f043c999b63bfc1e44573910a15cc36181a70e4d14465948b37150a2d145aa8b6b16ea2dec1ec9297029a1442102cdd3040a24022ffc4670bfd3c1e6a18d4f08ce33ea4bbcc7312ed32de6398ea71db22464ae284e9102e204442687d3196e29fc7804e738e2e39cc2f4808714c115d636186c50d820ca438b87190bd215d4b128cf08d071a0c64c46fd99322c046b18d6f18be34e437e8b8092031a1c480851a9e0332645808d6f1f0e317a77fcc9707b2316a663ccc71ae93ab67568c5a9db334dc6ba8c9715fa316c6b58b7f0dfa357a341cb011ac635bc69c868317013ab66ba8c971ef22dfa333c6670cc21a4ca68499d94e2237c4d1891f142a267452849df9d4a10c49d84919988a35246a18d4f1a9a322448c96c905f6277a48ccc451aa22dac7bc8c888d97163c0ac86cb0d8a24626f1d01503b2378c3608df29d4f2d145648c251972333c6378cd70dfa3382492c92514c1374e3b082030e49246683a97829223007c00e869304d2239625086668ccb198c472866480a305940d380509217374c94d4905a15e015415642f98cde0be4bac866692034f1c39148fb91223a9a0ebc6cb0d8a075c21883b10941135e2c9854909ad23b661880c0873b3f6c482890111f6244448c88ed073a242a74ac4950cc532b61fe8996953307642508cac926324c401a94d915313a4636d86d91ab5378e46d96e91ba700cc2504d9dabb6349c3af4d3f877a33743af4d27817e09ac66e4d219a3233bc24d8d0c99bb0edc0d383bc990b1b541e182928c6331cc64286311a4127966938cdd13c9349e90c8f4b0902486a68fd1e71d2933ae22890ee99bb121c23c8f4c99b31cac60b4cc7992e093c5bf4cb7990632e461c8b5f1ef234ea2ffc5ab0bfe52542e74c858c6218dc6a54c7398e632146a64cad8d822d5a642c445089234da639c4470892348a606c91f049e268a5abc66b1533378c33049e59ea211f490f43c995323532021c38f195a010a19ac44708922d5a021c335071e010c2a4977e866b0e3c1e4842305de2794176838f00860f2420e854927c20512111c223066a41ec11d8c0c98c74ff475e947887db0fb4ab94c319eb6234c7b88b5c89970f9cb684091812255cc23e84cb000630c40b79026986340ec23e903c89eb13d438a85e88bdf1a142f74c298a2a3a421f6c0d7043e0fb24f2cef30315115e02f84568beb15fc23945f39e2211e478745f18be217cc2fa92128be3464c2f8919c93af039467893b0930b3af4bab864691ef0b4c13446a78cc6199404589308c331864aa68f01044a455a30cd1891ffa44da021c3c9071e31cc1c783c90daa010cbb6956308461864631404380860e3c1e48c310839010e1c783c92ac6321402183c90daa1866353829284f327cc4eb898511ee22fc4ce89e484ab44bc7ef827922f5088e30c8223044a095230ccc29238218648f24c29845230a2651cca31e2932b61e48c72995335046b28d510a663462653cb031aa2326c7838d70994746a423e91b098e74c3c6394c85a8c6318e7f08c63084131ee144963098e74f3c1984c63828a3e5c74a4c3b847608d4114912c986742fc8324c318656038c09f4c29a6e63cec3258f1c866b45e419a9186981b55f47894c05819206da5aec8d32b492d4e2988487090247c41189166968715e43bc4b1d888a59aa54ccafd192e316c7838d6a94a7) (ReplayFast.packedGroup 6 0xf3c084832903e653941b39663025e04ac4128278805f01aca31802f0cb61fea017c121005e341c308806b05fa1bc436a81d9039a137c0aec1090a2100be090806b05fa0e143788e9d005e0d9c097812b02b909e632388ec82bb04240358f8f05fa0e1475586f10daa0d6c3238825005a05720f7c69d1861048603582fd09b607bc0fb86f1070a3e3ca72812111aa1b5429796631d5611642de835b12ce100c2ba86cd0bb24c3c13c88d316ba3dca2dec06b1f1e136ca72946305e216f22dfc4451df116f637882fd070a0d9c09985bd0b464fba22cc06b070a0bf436a86f109b607dc7c794e5024207bc29794631f7a20a422c44db80d63a740848f8f09b6452410944db80d60e1417e8eab1d3a04241b486711f1e518c3788367025e04ac1ad80890116408cb0997170d3a18641b2c22319510d7626d85be80eb0e1496d8f0327c500be74e810928c61bc436a807506ba1c94913802f25b901d61c282fd0daa0d9403a802f2d4514be336852e8b7b0e1476345758bb623ea297d3df12611446b5d8de88a03093c18044fb8e2e1a2c61196131789116673f872b1339107636a939a880700a401684de88031a2c7c8439188022f721c7c64717890576060927b1861044692f92230a51040652b852480d701ac02189ba80d70444035810082a71ce47828f108203054c864810082a704440a981010806057417f83c30b1e0e441c74007920a001a201c66b022204041e183c98daa343a1dbc6870dda189a1c8d28f0e6d0cbe53d8a7914fa58d453b41538222001c93e81010276259a085cd371ad6126c6ba4101820204441e182ff02a659444ab86d5038a0cbc0858903071d0cbe08883c305fe054cb2886d5038a2922080c153020204440a983c305fe59440f98a4881f703ec082803482a704440a986ed05fe0f0c77995df1fde0d6a106cf5520c9054e08882ff0786054c1978d3f0212098c012820d08a6191c0608cf30721083633980fb0d360f0c0f98771124a1794354941b04190d1e233923e865f04440a98b47004a0bfc1a38ef311520cbc0608cf308a60e4623a8977245e0e442529232872323e42338d6f2bf635da197c11102a60bfc1a38646865706f40b1415382a6042408882ff078634fc1958d9d0066072c93e9149027604dc22d8647018211dc618432b82220bfc1e181531a7e1b54a3e832f2dc627fa0a9c111000e0bfc1e1832b2dc6054c948886b03de58141c7c391076d054e088832b000e1a1c0a9432b85fe0f0c195838f076e33741c8c3fb17fd0e3e1e1800705fe4a440e5928f04d6349c435868f0d4a4c3c1c7432b87861b54197947c82a7054cbab832a871f3a6439492230b3e0502197c68711b616844c28cad26e90cae17f83c3077a337443541db9972338424d8cd6839b07342e2411182220c0c1958111060604040ed857d07a21b54365940b05465942195c1110202076c1e886cb28163c9cb2841db8222076c181c3d12c8e04041c784590606108c20e829b1ec9076e08886d5038a0e4408881db0dda0cba0edc111079200941c889bb1a221724ae181db123222144bb80c119e614c4ae3946b0f9a0caa1e4c3910f9e3cea1c8d12702210cbe08083d10daa1604a05818720ea0c0c19782a30c210cae64d8c61164a35da190c977240d04460888321210e3632190c9bb02210c060a690e285f3191c46d420587e21a52088c111040a0f3c9d787d1035e08840218402844319cc17582d1218d0816021822102221f449d786ed040a3af401289ed1bea20dc1eb85850d16163c1e482f90b7a18a4ae180c106020c840f282e320ca0e444278c93191220648b7432196d611242884301998a3f2cae342f9994e25ca088c04304420be4088802521920c04ae183210a5e0cac27d8c5f18262abc61c8c550c5e0534b1e934a89f716b40eb85010aea0bec27d886319be1f5c7804575889616b464c8c93192a0824317902b2cb61d0c4238503108914be01281d72b860c04190867303e64524b6e82150a5e304c78b8aae8a5f140429784fb1602358c6b786fb1a2d13ee17d85af1b02218c3e6882f164a335c27d8ac88a5f32646498c9518fe082424d844508ce469c9c291ae8a03320c5708d391972190c699432b8656325a19ec2151da641a217cc111079e1b543378d0f05f10cb6280834086031cbc66242f985f21b54088866f079e1c6c18080c10c8e114c23a90150b4a30c439a84a085f304441e781f30b6a0be412f826100860cb43628900865b07cc072834700ba03ec678895e865735ac57e8d7318b6190c66d430182221b5433783cf29150446021811083af075c62786df18bd075e37086e31ac504460eb811107620c040128ed91d4e2cdc19082e30dfa07941c8832c83af010c08883030762075c18f8301004a267419e87e50afe5b7a180c3010221075e08883b10d921b540eb8025133a3a9c33887790bd233ac341852e83af1b2433681d701c9076e66d81db19890c860128c6119c23c4c5814111808615d419081110656163c4b3865b004a20a40978139018233cc323847508a631cc7bb9207212648bc2868fb686570444084857501da0caa2bac043022203ec084810506421b5433387e51cd215e435283271ce615d483647e5804a2d44753472f9dfe2bb2333c65b0cda16d408886d50e5e0c9c3338df3121649d49ba4779966e)))) (q (q (ReplayFast.packedGroup 6 0x1a7c6c94253a4460d820cfc3ef1dca1a7c913819f1b2506162c08ec91b61043e6a3800082130e2421040ef87a621ea000c00101de50341ae40ef800203bc1e98d1481df452433880010da25bd468a83cd004a03942da8b570cb649ca023c6750da23e0a000c1f30002011c077810906fe2e32084c3c306ba03bc023836d03e60dfc5c58a870212558c582410983e60dfc047809503e60dfc1b68fcf2c122e3c5c2824f02121ed440a963517110426084828481df0de4023c00106ba07cc090943d2292043c6208047171a30dc1e1818504a603ba0c2c2710f7903be59081e318861c0c7d0888318164b444168eb706ae57e40a48c3d0d6a4982023c35d01de0f0c087800103e6011c0c2943d188204841438aeb15d20d8c53d82090b5e1f140f187a510b20914301848115990a1e000835d2292043c02383c3050e338c29b82711a350a1e0238185078614c4a1e8001229208541ae86f904e232a4a8395b703c602543e289670f6e34f4252828709360b741b441e184123f420c2c1f3000245241ae839d04e213aa023c35d008e03be1e180012292094a023c18507860484a1e8001021e3104381888325a207cc1b181210e06220c96895451322011c22c8b490e06220c96880ef05ea22043e5888910b211640f08b6716d223fc15d82090b5e19dc1a095530c0621f42858b60830b0f0c090943d0002043c6208703111221640f98be1011e08242d78f7b0c0619dc43e8bdb08ce2efa087c1850a6a14e41978001021e45241ae827118550616197800122920d74129818488e703cc2a84185830a043ca1e812108e615440798aa3088a2a822a8d025241a1c0a197c1850002043ca1e835d03e6048407284411db60cbc85a84730a722a846139061163d11ce23988830e061abc36c9019155511ce96888131b561394b628a74830b043c0f981850a722e220c2c1f3021e2e2c1e1808f150e0d7409081f3287a2e5436c87031106217c2d786710da211cc58283cb030a343c1249039172111ce09081f3287a2e5436c87031106204c4048b89088a4a5c150948f171e25445c842538d6e3792087c00103e6043c8a4835d04a62a341ce81f3287a2a5c36e835d0242023c2a887031106222440988591ef62a2c33b8445252e21f4548425386ba0e7409081f306ba043c00091490aa21b7438188831026222442c8809011e50f433886d10aea094c1e58a0308e6168461442539ef619dc43e8253161a2c2cb1a8b108aeb2f545e3963504e22faa129c6711ef619dc43e8253088217a436085739d721c92129d29504a62f3a2a8c1f30a7214d41388bc0865f506c6ea410f86ba0e74a1e8001229208541ae810f04e2048436e870311064b44bc088130ce21b4422c832f07960bbc6ea937d05261862087c35d0df214e42a88271021d1546a1e86f92f021efc2a882711951154629a85390a6209c44b3855084e3293443e868f0ae209c40c245719d724f722a8cd01121a33f2297c5492ddd14462d78a0889f703ccb4f978089bf08240f180951fa1136e34886ed1d96246c939446197921f1222cc6dd2de656da20ec6872ead0da67ec913526323d6215dc20911021f2c44488590c0a2ee423093a0800315fc1ae8001039b0f2c15d400180020db42bf81cd0a9e31e4970812b09f907361b6881d0a9e317468f4001800215fc970926f0a9e0732000c0010afe0d74368867127a2062cbcc86a9020e03f45308d92800350f42bf854f00024b8493781cd820e13f2000cc5d06ba19c4368857f27a2062cbcc810701fa29840e6844103e60f0c40e96ed01da153c84880a70b0a04844b28001083a116499b87c50f7e20343e984db09be0da4b358b5920ba2b721b4c36916da094c69244df9aae2bcc6958b73029a508a26dd3370f8a203429b84db09be0a342638a331595137e673836904a62d3226dcd0b1f9a2b5a22cc45919222cbc6408ab51916078c7eb44598a6e31f4638828d18ed10767be8573165a2cd4597828d166100060f983c30ce21b442bf835d27a220742c2854f014e5bb4848979901da062c08380fd14c207342208965011e00042018459179e2c44548841d2845116629b8bbd051a2f0a20ecbe7029a2a42201cb9d0a6e2e82000c35d03e604843818573110629cc5838b130f0e05340004401a7ca094a1e1c35d073b039474d93df039214542c79374870b14c44b3436995a214dc57743658e320aba156d0af00b20ab21b1ca8f14f656dc552435d804a0ca60728e9b0cb6072217ec66d27be1b44a45896705fa0f5203ac66d01ca16d4b12929300ea1a4c488826913ad0bf675282671dd90a0e1c2802484f31544a8c41f38df200ba0e6c6710bd1072634e807482bb14e415041218c523a6c3104109845e0a0a082c5790ae1028624d8ea080eb49cc802402f80d63fd403586f1070a00bc77983c307f257bc93e8fab0ffa57b4777815f039204141ae94ec805f00bc1a7806b00ea00be01780a10ce60f3c9d786d524e90286017806b1d5a00bc32680a11a0e01ac7c782fd070a3aac30886f102ba137c20e801906b50286017806b1d5a01ac1c286f105fa1b5401793e30e2e518c27d812106c619347558e9d02120da43458f8f014212940e6835b0806584c4ce926f0d9a0e743048364839b223c01741218b7617bc3098400805f01ac7c782fd070a1bc436a802f2936) (q (ReplayFast.packedGroup 6 0x4abc28a840288334abc1e68c2888071f4420143358c52188480a88db0d0e0bbc1768e2907e61c949ba86c50d7211fc2cd900b1bc50cae01086290cd6308c679430b8a7211ca174c59705d10be61318e051e79009e0138203940602a628a89c4804f009c1f78f9f06723b9433b832b0df200bc3f889dd0152079c1f784df1dc902a604785ad015207941068c33049e2e7c24d8ba281532c345398b111626123458340278df200bc4ee832b0002009c35786dd0db20c2c17c8973130e583c1a78b94804f27740c590770df200044ee832b0152079c17c818b08320fc410183351afa220c3818571082e079c37c86471a821314013433587e227740c5832b0df2000420b833488331be400093dd08061a3c06084750c8e45cc20b833508a635f48b5888308f21c0a20bc62310390cd6060864708a60cd48b544038e52165c237838f083d0be6343845110fa0e5417c84170c8e4582054c9dd031641dc37c802f08b2023c4ee832b0002106488181e5109a222438185710152080c3238403098b093c8a540a98ae2062c00086f9098a029c2768761117a191c05444ed8e5213b42cb8a46898b1be401784ea883315c437c802f162e2c4427a841888b31be44ee818b00021a1c43e839508a20fcc82f44518d0e21f41ca851b26ea1ae42c78f1e88332c145838b1716222c3c17d85ab08310cae000832b0df200bc4ee84591dca457c3fd86770b0a13142288be31dca0fbc27e8544899b16bc07c445180021be4017832b13ba11643fd8ee50cee457c2c284c506720fbc22884cd09fb078c26fc38902121a7c8b044cd89fa2a02262cb1517a62a540478ba50a022fc222cc9dd031641dc000832b13ba131462b845918ba137c17b854503c65a0c7d087bf0a621f4c38084cd15e2357462490951aa5151662e8b6f16fa13d662e86f90a9e030423a86470a6e593a26fcc5d1666303c64682f5099b3a4c060445989ea15c426f84cd09fa077c22c44fd96de1a645b244f58ae21142262c6f900020cac4ee802f162a2f4c54a808f17262e9412782fb098a31745f486ad12562fc2262c0010df20cac4ee802f174a2e4c17d808f17f216bc62b8bdf083215c45f444198a6a1304ac6432b80021be43f890230d0e19ac43e80a7065610641ca84c509db143c1c78415117913161ca800108a2000426f81d50989137e5548c3f0d323122262c001099a13145ad895d08b113365408ae715e214d422c44c5898a1a645b284df1a9513165b784df1ab5114655c8c87191a113e29a847288331be4000866b014e00bc58a8bd3152a0254227850f0f9e1fc40178b930d0e07545fc838f041210647ef444f8fe21be4017868710fa583c0008be917a62f7c29a87031106204c74596351ce90cae343902307d64dd4b25859720bd0ab613190af055a241400d801f203a10f4364832b28a110f625081d085af0e2416b438d8da60e321e1c3af17fd0e3633785f486c7111c060410f8a9e043a093d2e1026e13f2087c103070e043cbcc412183ce32c2087cf29026e5c42000d43d0001009e26285352c7500060938001071a000403a8126800310f4013836d021e00040f986710bd23e3c10386c91d560d6a078c67515c502ce6788f18804f049c2c0905b004e01d68238568804f01d409386d10ce25bd400086f11a260d8c2c0905b021e07cc0908ff3087a58b42f493ef0b52462c2c2839d11062204409882d01e21cac1e1802709ba02ccb1196f12e76156424d8c6481e3220c40992d1011e03c4395968318d910f609386d10ce25bd400086f11a260d8c7c7929325be5c8c22a802d06b50f0e39584dd09ca02ca1ced0410e050d8e522858f19d901d63368127021e1b4444d83c707a615a432d807486c30e04b80434783e60ca67c78d1306b6081e1c0837f125d049e0008d13040e049c0878f8f06b61cac4dc853713510bf636d86d91471081e000810f040e0bf433881270ff65b7423a87fb0a9e3ef43958e85135a26fc4dc89a9138e126c1a34317947614dc4f94307ad62522217ec0010de2081c08781f30da24f7c07285b508a2113c18386cd180e13b418b89df04c20bf2093c001040e1514093420783e6043c10383c306520d8400086d10df24524b4388712d160d8c2608f8f0426133439587fb087a20441ce443da56a0dfc5d68f852c4e2eca103c10f0786462c368800106c245247c783290426133408781f3087a0f0c090872b0ff6009c6618c6719822ebc26e82070e050ca60878328887b043c1e1918b03e6043c1e18121087a1b6c26087031106204c395839c899b1bc418283c507f257bca0995e90aca09e221ec72b176211cc56043c389ae00021b0c361000219c408781f30ff65b7426b847507861cac1bf808f175e2a245d58bb116122edc5d68bb32de2119c04a849b245242d480743c3821e462c1b0810f03e60484395802709ba1c0c4418813073a32ec64f8b3b19862ebc6608467197a078c8b6439d89ca139cb7880f3157a111455f4369887a19821b1d6870a6a5a2a1b0c10f03e60d8433686d107aa343c03a436180020fe4000835d8d0e543a197c46705771ce40a98efc850f1b1c7584253a8c25234a76825284e34244a378f5f086230b2093c4cd0dee049c93d867b089e13d2086c583021a06320c2ccf90309067e2c083cd0f05043ea1e810f00020e24772819f0b72) (ReplayFast.packedGroup 6 0xc3c93c469582063b3ca0546938c1611d2348c76f0fda143425c8f0d1d2d1a0e95f88372a55054e5a9815308f23cba33dc6a11b9d19d6bc28edf054919b669381632bb5054e0a991528ccf300c88c92be83d71b540f5464380c601a479f430986124a82103d1930972466206bc4ed1f7a035c62c82068c7330345384207840e51b44aa40d79f7a035c9ef8087291a021400c808900560db4501948703f24abc0008a151346255453888df123e025412781e31fa5035e7de80d7128a0dfc5f68a5e8c4f34b42998cee83fb33ec0488aec8227044c0fe4615ad165a32308d6872c6d182633a85b903da17a2302cd170a66353a2dfc4670b7d0e061c096fe86032fdc54d8b1b17b22ea4047967f060115de3368f828aa3345c6b18d4f2c6a34e20fecbfd06f6336a089c38106fe2ed206bcc59005e31640fe85c706da3ef40438019005202144aa8e7d03ce0dec4e9948d13464abc46f80d701da044c6cd8577103a1efc52885510b0a4ad40a692a314811756a2385d48bff25dc229916a8bdf171c31d80c08ba31f4c33b8ee32751171658180f31aa116f66a780f31601166e931970c84a7094c37a8a36846b079c529422f83ce0794589421d843a30ec80d8ef0843b08bc10e82351e1114060a68bf6889f07a422744dd9092314a26cc62d082d113e31685fe821b1124086443d8a66595220cc5c712ed105e26085332b8d043623386df252a3be440b858510b20434391438f860a50ea0dcc6f103720762194cd2d08ce34e20fecfbd003200ac19485c703fa0e3c10392af00d50e3e7fa806a821b19dc6dc409f813e0432194c6f9005e0db4ab18328817f02fc9f0433f81123cb2181c0fd0606067e19f836d2ac60cfc1b680fd079a4abc856819f034e28421c2c4191cc10dde019932a830b067c0c292de867f171c101832b83f6009a17fc4410ba1096e24984d883a7171c06040fd8b8e1be401780fc837b0bfc1319451087a06f4018816281fb03f412d90e7004a0cac03581dd19b20bd4395889503a632d2195c0fd04b642a207ec72b0c72096c9e2825b01fa01ac195802503f615d433781dd0d0e0d1c32d894d06d207fc02d805f0c2a0cfc17a88951982113c665433f9832113c60d432b84b6009403586f9170e0d1c32d81fb0eb60e5c1db8b47176e3b4c7c28167067d096e035820303f5041e1e5896281fb03f431b80c081fb03f41bf80fd00d607740838a9f05ea2254562802503a715d40fd410781fa074c03581dd020e096c17a8895130e236457f8205082d041e0ee88b3020e2ab483288510f920c6c99980ed11522a720e9c06b03ba074c1b98a9f11662a942258d8d0baa2a9c156884e83a701ac0ee81d306562a7a0e9c1d3065755143e2884d061714042ea41d3954a112c46b85d5153a213c526881903a62a9a07eca89066a2a1c544837901f90ab640c81d281fb2a1c36e806b03ba03f40479065109a222438182ad0da615fca1381fa855b2a3c1c28b4f15263a0c54840fd950e1b7407e825b80d6041e1c681fa81fb2a3c5a78347152101ae37c802f0e5603f41c7800100d6270c7de40fd871e00040358ac3176a0c2c664802506ee041c5a0825b0b7a03f4156425b8df20caa07ec699197e15fc337865b0d0e25342a783692e5e2caca4480fd19e2096a1b4c6c706d1041e1c7800100d60c2c1bb802519921be4139859b0b8a18a460f8bb51586270c335865b020e308c65f84dd194a18c427d45c580020e3c035830b19922b0c5da837704e6166c01285bd020f15fc4e1866b0d0e153c4549045020e03f471986c30d4e1984a44826719e116f665f887f08e5166e1bb802515862ed463583d50d3232fc1a5c6d30afe51f2185c72b18ba0c2a156c2ad18d50c2e37c802f071e00040358ac3176a0d1c310837f197e0c2c65243478d0e21f2035c34b00d60e3c1a344e9889613a21a5c34b00d60e3c39589ad1f7909c62a7827089b7344c811894886c70794142434b8df200bc1a5806b06bb150c7de435187f20d721a5c72b0696166c26d838f00d60d442d68fc1000215fc62e85bd06c645fc4238851109a1f24444933701da171436d85c993723ef22e2d73b0e0612fcae945bd92fe3ef21a8c9cd1f790d2e395859b09b601ac7e0838f06a20bdc1a58cc3158e1fec22580f312c233521a8cc6d1562319c2d6844b01e60d422cdc72b00d60e3c4978fbc89b71924035838f1d0a3ef2035c38f0df2136c03593c489b71cac26d838f182e009437c802f175a079c17a8895196a0d3c1db44db8e56136a2bac5131115136e26d8639000215d40f384fd0f8a21341b185d48aeb136c36e8639071e009437c802f0d0e21f41db857517550ede3358ebd2f0a0eda26dc639071e009400086f9005e0e5c5c381e722c219ac60a84470c8e136c8ad45758e562ec45db853724ca29fa05fc66b017e0b4474a4571812a126c80b45518a9e3c940ba438f871e04261f78ee50d420422201c37f06f22e4a1c7c203071e3ae43e8438f804e0db41c786a11d7210821c7c02706da000437c89dd210e100c1f98a11082a0e3a2a2cbc51d72107a280c5c706c50c0eb2c830289fb0dc487e44f586de43f2276c857005d137e043835a898b1a143b340dd81ba576222cc3a106b51146177883a86c30d84761441988fa3962013c001066a009c37c8451255e0f3408d841888a3))) (q (ReplayFast.packedGroup 6 0x111427d970f18be20441c7951b256a590c6bb430d81e6138412e97370f7e1f1c3e98819266a05240a68d6f283e358c30294dc81430f4c2c086a50142345c0e286d31ca6114c3188e5081431a7439485970ce60414355864714d20d6c10186d120aa0714b968b011aee34e464c8d6f094a0594050425d8006118466f4105800a080c64c800319be29a401781c518022c044518d130b2e317c3948723034e1b0c0828d6f029a3dfc076972f0b79080e534820311460ff467b42038ce60f142878d4f0006337c5348d171a721114017887d1802154440b881b101a1f24258808d05560abc12e81dd06b654946898c5e8007080c001410f8da617d2030c02f1801000e01780031ae628bc1f78c5f18020bd40878061061a24ac6b7430d821e2e04580802f18020fbc62f82f5000635cc5178d3900c202541868c99029a20742a780a7114207ec7d2430d9a7200bc0018d73145e0fbc62f8c0105ea043c030857f061a03b4bcc92e12d510c360878b81160200bc60083ef18be0bd40018d73145e02541e083190f8a1f1c3db878d1e6e05dc124814907d60eea030cd4f0b7a287c18c94470f8e174c40c8060800700bc600810f16022e043688671098235dc2da835727a215fc69c89810b7a0254001889d061a036c8054357898235dc2da867106ae35bc1cf8d63098e043c58083ef18be00bc6008b811932053469c8981012a13a440e85850ab6125c41744e99ade2c0464c814d098e30046a785bd2892000c3c4878514c6227440a92b501b24b0c2ad85051f3513065c0810f16020d5c6b7802f18020fbc62f8d39012a126c7a195b6873f0d5c6b78d39073e293464c439f9702043c5808095005e30041f78c5f029a3fcc2bf8d4f2892125c3c443578af214bc4958d4f07de317c0178c0105ea2e040878b011ac618140f189e8821f043c0218c00821f2e042cd83571ae62e0469c83ef18be202c9798d63021e353c50f84c1073e0e1c1b684b12cd202343e39711103203b4274439f86ae4bcc6b1810f1a9e35cc69c83ef18be2e04298940710361f24adb435786ae043c6a743579a722e042cd84e10aee35dc5c087d7105e0e7c64c8a4d06ae3adcae195f71add15de36885768b370fbc62f84978f8656da1f7c7ff092e035c16b8c99005e30043848b81160234e404a93370f8e1e340bb83ef1f3e05346b7449781ae0b5c0178c010e120e2458080ed0b7a5e64b9793190b36125a230c0d706ea317a1cfc2f7049e43741cf814907ae039c8568581079a061c0768189011a0db416e82ef1702078c230831a8f83035c7ae47bd81921cc23d2d3f70c8d1e762ef84528f071914017477981ae262a2eac0f30ba91dc65ec81e316bd1d9e37880248ec30dfc5c7474386e20de45f746fd8ad6128237dc42909521e74b5580988d6f02049e4446da77a11b490485fd23211ab62ab90c088cb05bc80143e58c6611940f38b1a84a70f941c482528c6711945bf461b81ae0dfc356437d86da230a1a0c0d706820df48a7434181ae30541b98caa856b06bc4cb4245a5324cda121c2f50412186cadb41d383a613b45e041d38e8632840e98c2b1dca19dc1f786fb0dfa34043f88d030b5e090c15a960916965bdc63a42438e8632840e983891855074e3b08d0503a633fc33886b71696090c63a86fd1a021b8417a86fb0e863284368820903c656dc31987c10f8a1f1c7d083410f4a1e342988115048a3e0c0398acf12ce05046728cfd01da27ba3b0c1d319fe1d0c650864513d51ade3a18ca10d6e34141218c750df61bf468089c505ea0f5c5fa87c1004f077401346b78e8632840e98cff13c21adc1f989211b411ade3a189c51941090e3a18ca107820fac37e8d010df61d8431482090d6e2d2cadb87c50f4a090c16e841e8d6f1d0c35b8ca08ec31d0c65083eb138a074c67f874319420fac37d86fd1a0227845a582092b6e1f143d2953505ba090c3198d051b42423c2c5892103523ada3a1c1d319fe1cac68287378c8a5a4239ac24f0e5f51d499b471f85c61bda380c88303ba292a37ec9e11bea030237dc0d706e230aa37bc1e315f11bd677a91530902455a365cd131f260d6a35ac0d70d5b30d41b88bca8d4f0344986423f81ae4f12116c0d72bc5089e116823f1ed2089c788423f847e08948da422da3ea3cc411691848d37128cafe889e887f10fc34d85b50d06146c372802f26ea1bc436886a7072e16842c7942725c61282353c51b0de24dd438f85a31a3d1a6e21f85b526ea19c482885e88d330fb45578a8515362bd456c8b0103c6119c10491328d0719c498792e10bd110fe2518431087e1a0c2c784a48d0719c42f186758d3a1ca2320c069010612cc98b460da1862ed40f18b408c131b9c32087068bb31834341421d843a3a8a198c39306610f46181802484d3160413481cb07a21b4433886a51f5a1764b7a83cd25c63cacb70865b094109a62c08269078e1a947fd890287a30f440fd4269839609a4a6996e10d1219ac35543d19206016c1e8805728150746a2886c903a116660178b98843f3c0c23a8f03189e317c61a84670c6a0f2c1e783972bc60f4c908864718721a642cc915d043e464ca0d8674843f087c9708f3e8b333c0c6278c5f08ce0f2c1e795e3072e1a6438b897b0c1217a48ff85b7088a311470885988d330a6476991dd232608949878f3e861f) (q (ReplayFast.packedGroup 6 0x140c2d09198813300e48cb80550136464c034941b1fbe01f404c9195096603741058f0b1bfa030c13d87450e9613fc28185070f2e466483e81ad220a347c6e290c5010e520c1ad83f5056202848c7420b81ba026c8c98099232a12cc02a941b1fbe00e48cb812b20fa441428380c50232074c0b793fb0a5a16541c740dd813602ce8c98039232e120406a40998136464c01c919725c23c2c24092e11e1610c402a941b1fbe026c8c98dfd0e961e5c413809909c25cc204cc039232e015437f853b20fa140c06c80992331026e20684ef24e25074379805d263e1a9431f80dd0042466a04cc29f0416431201cc09900724644278840c807304e478580b31fbe00e4061807d00c616942d191052332065c12e9195096a10a42548269218a0d5c6028403100620143a4875901361d92201c0db232a0154712849d093e15540b3875f034e463c20491830d4241ec1d693ca86af030c01c84a9032e018c3ca87930f221d243a894db01374d6404d82df0cd2466a134c16f0df5097613880988167015439e4099a326015409c8f0b0b4a168c88291990132464402e941b09e23f7c09785490aa641f428681d309065cc422992931db658948cd802d0bba02cc3ce8c8500d6059c1ab8af4813344142d1919902723c2c064919308fa00fc03b825d0e89015604c8fdf00aa38940e280a481ab4b84785409981aa43140be910504d23c2c04c919100ba1604201919709e21a942294403810e030c0b58403232612046fe87470e961d443cb81b52ebe06548cc918f1b661a5c8bd8db52305100e2c086a5263d035688282691e1602648c8805d1b8a1e543a493051bfa03548cb848b0902466c8c992710c7e4c7a06ac4f10b465cc48cc812f085e41f48c980d51d2d04660c98d790a0e04643c84269813210448c84199a33a0ae48c140998132031488240998132465c0cc907d027201140b58f0b220a064c6bc88970f2a1d249ac919b0d5209a48c1419988c202660cc907d0132100c132d0c5090e37f43a587970417371488240b1a50e149204cc19920fa0364220816b1c4a06940be91050132464c23c820b09524654714812b1e161e7c6fe91990e8a1d2c93a856b0fda1e5c96f84a5036a099432c80b12baa11b427f93ba84170114258840281334414043804502d6082c04c874f0eaa1fa43cb81b50162065c0ca9199231e53fc6d988e9232a41ec340420b895214bc8ca4199833213fc2839193008a05ac105809909d21d52105c4a9270e46520ccc04502d614143f98755098202648c984a9232a4a1c2aa852f218a0664105452fa7fa4a1c712817d203d14160b584e98f2e35e488244c1884e11e40228e2508d25d8405884bb232a46748828d79112e1e5498286a11566460c86282770cbe45ea258cdfd01864d1a24bcccb0c5e3322230c12f232d04663f6876f08d2004c08c445b80e6051214dc29b0455106639e8fde863f0c7c747441180ba49ba206c05d2739100e0958f0a87df3f0407e427b89024a046fe426984e609dc13d917b04d244ba1ddce0d21890e7e0b78555071f1d7c862435782de43121a9c17325ee2c9a18ec13320f90c66243848b090246448cd80bb23250c362088c0484e315249c3425d8d2204bc83e425b8b464662119cdcb0e35067e06b819f0805080e299956482f3265c7a24105804a338463083d9193502860ca884280c3130c079956c8007018408280a1193229a40178c01000603b445485bc800700bc6008b8103c6000c66f802f18022e040828b0104ba0c6c3e287c70f6e1e3469c809500de10440bc4105800600bc60080a119320f1c2c08cdf0d4a35cc0308b8103d207ec171864719e6456470f93ca814301840178c0104ba02846b98a2f26661f143db884d17020e640018cdf0e3e5a046bb82490d0e37cc2d486c10b9e146c391862906a606bca5e88da81432e040178c0105ee09740018cdf0e3e57e46bb87bf0d0e10743e982492752496c1eb80a080c308cc62f81050d0e35dc0178c01040619cc1e2850f1a9e01841eb825d1a72096c39386c50d720ee40e28d0f02922c046b7962724065e0212dc0611a7204143438d770006337c534858f0b2e35bc25288a30936102c2069110846704143438d7704060f1433b806107ae18f4a8d940f2bda35bc0a485850492438c69c4203820a01840018cdf14d232641ec8c5f0d1e3e9a082c06107ae000c66f820319320f64050d50f18bd01860018cdf0466353c0308203020a326468b802f1a723004222830d160216040e2905b04b501860508a6900c20ff44904061800608cc66f80610b02071482d80051ae6106412dc4531c0e104471c40618466353c5808061061a3262119c0a114d215fc11982d90a9e1162119c02f180219cc369857f0ca6326469c81c50a1e2c047818d63046635bc13886730da615fc3298c99005e300469c81c51602143c7818d63046635bc001865a8467053426393350fb620cc930855b0abe35dc2c2825a814319cc05083191a9e1b4c2bf8653063a08cc600431d99322c0412e831d0f7e4cdc0768faf1ac611d42a790b72e5e35bc25f84d3029a059c99a90ed21e21f6c28193d4863b1f4c99a8149029a0c746b743199a2e0284580825d09c200bc60080f3061a326418c86d11c8636fc79081370276116c93d89e486330f14079867304ba343c6b78d390986) (ReplayFast.packedGroup 6 0x410c0699197271a1da43bd81510aaa1282056c041015a3f7a08bc0411fbe033c02680a301b646648cb9193019e00e4821808b218a034c0b5809b02e9036e01c9043022e464404590c500823f7c8cb80db003e01342508f0b0aaa121c706910481b7045c8c880411fbe028c0b591050072410c8cb808b218a034c9c6876d025606b406d411780823f7c71294e90ac657f4a0d811587a65882045c0411fbe022c0b580ada80a033a045c1190ada01047ef81152332465c0458117280a506c8828f0b0f3e4642045c1190ace00e4a3780411fbe465c8218e290116028c053941b289a006c00f919100d6058425184e315da0f143379398811704640208fdf022a46648cb808b02b244140cb80ad0946033c32482b1009a3ca401a827304be06ec4a6917b04ae56e409140ad8072410c2128431086e46448c984e308f2140c056411980823f7c08a9199232e00e48219273250e12848c89193084a138c23c87e2822b022c2b581a90dfa1294018801f0b824b7c0528495288501068cb8039208602340209105018a05cc08c9199022a43142b592732322138c0c780f720f9063e2b5975d08c605a208ad1050232466401c904302e6465c069819101b606b4095876d271a04548c8879324e61df44d2412b8f2a04aa08cc0cf0072410c8cb8e25018a065c0b981b502321e548c887f51bf2464c21b847128f24e1c9fe92871fba16ec631941f0b1a15e436683b51bae149a0a7c0c9018a3c2c07ad37d1fbd034601c9043034a0eec88240cf8072051a011d28100ed004e06a8039208601046fe886f0e8a1d1c13987df0fda1dbc3bd92f10456460c00990c501a6285c07a84e10622073c97f86a10bc200e482180d301a2534c63d82c707321984714818f029d004e8c1805f004200e482180cf0d424674068931f2326008c21280131192221a068d19d0c52176cbab95fd232a03448c9842f26f649c2068c42d0045033e8c1827300be077401c90430492240ca698c7b0396527c16385e10bb60e648c7847f2332033c07a827f0f6a1f0caa286a707c641f4125919c819f00e482180cf01a233c483e866104970694120422b84e6017c01c9043008209dc8bd934f1206072c1888fab0bc2176c07a88f704de033c6788660841710c45119286840f00e482184ff0a3243fc83e41938072050a05ec4a90179030e0c98039208603141a940b3964e41f2038d1931c4a01c40598f0b0b46466406181b19fbe037602680a5038a5012059c071232600e48218073019202cc3a2874b0fda1e5c06e816b02e63f7c051975b2836029c00f856b2322427c2519199040e109c348846920fa13fc0d29403294e38a413183c52ba903762d181b5032e4662059c0c90072410c01d8073232601dc84f84830862466c84186a9043901c68c9803920864314069816d032201c4785803b019202cc3ca87930e921df403b815101ba427a059d19300e23c2c0648039208643140c8938a80e3431401c85a3233216940598fdf009a01c405141158072410c0b680d3232e04549c68f0b02eb04648c8412b9c5200e4821877f270204ac8c189ff05960e6a095c0392086034c0c8877f02a215547148123233a04ac94391928257064403f806909760472091c2cd05b2460c06c918e823310c40298a34822b00e482180db01925d7c3b5919923224e9c93991930aaa120470640dd8aaa49ca06dc0391f150366066936e8187441403e84b900d200e48218197018a05cc39881b505621e547149305034a41f428696d8816700e4821804100fa12e403480d3033a05c488280c51b8a225c398879304e60ac43be8151270215541cc824b094233d48bd409b9bf259049c640998a06143418e919680ab00e482181ad035241f488290c502da35e201cc055018641f404c91910072465c0958f0b090e02ca02ac09b2326030c83e80d90132464401c91971c4a1d2c41380db24f211c427f851d02563c2c243853d00aa466c0108dc90455015604c8055018641f404d919324f205d428e80d91c4a183c18f806a81b71d1404d9193018641f404c91910072465c02a843708724654a44812b1e423c2c021910500c6121c06480db23361cf43548fdf0d3a460c254826d233a0ae464e81b12841036e01c86290e1a02648c8919700aa030c83e809b232610e4a44812b1e16121c21b919508761cf47ef956912ee12a41f78ce88187045406193cf1e15030e01c845a816701546fe8418814300fc5e6409b8072465c04c919108f2015439e8fdf0136465425480a120fa04ac785826d1bfa09ec3a285030fd246643d59105035a0e7a050c09b232a12cc02a873d1fbe02648c884a9008a109c01c919708f2141c9de8e7b0fde1fcc2aa87eb24fe209c2268ab30a7a431407e80db0ebe048c0b3409b80aa1cf47ef845f0072465c050907d0a0e026c10391050166429486240b39dee3712050c039232e02648c8847900aa04ac7858dfd0e8a1fb46fc91992eba099204dc0550e7a3f7c01c91970132464423c8507277a1fcc3fb88270e9a14f46fe806b261e3c2a04cc0990af202848c980b3013649cc8ca40b38166028604c84f30819026e02a809928363f7c2bc8039232e12cc216809b1e1604ac83e8507220a11a40c980c502321fcc608816f24fe1e5c862868d2b2e1d7c1ef81a7231d026e02a809928363f7c01c919704f6))))) (q (q (q (ReplayFast.packedGroup 6 0x7c40b040d1816602fc0fa85b50ce217a402c82a500021624157804b00a61b440e291650856179400f9731003a377c00d869d200a0fb4a6a843e817f49bc05f40cf99de2d5456c809519f619c4057899f179502fe05f8783019d02fe05f80cf0b6a4f7c338869d2eae40149a7843f11820b445698de101a2143a05fc0cf0c8a16d49ef86710da2071434e802f2eae401482a843f017e2b4c068901f0a1e0a4c7a384a081a7013415d40d18ce236cc46285e924e610c447e8454819f02cc46d40c39ece12d47b140b38d525cac2da86711d36178c21f89470a1e2314350975681630fa4a9940af803600c46ac8de0815b17c47ce40ab87ea572a052c1cb012d0286b1783be81371c4c35f83bc81330e5c10e409784d6581484b408b81ae1662038c49320dd015633b820c809b2bd42338ad8808340c405840398066007c100401586f60052011c49b2485005e243927122a1005606b83751609004e2c7891b05b21c9a008c36d2c1208b2004d1050022464400481970082465401c9043002602f47ef4013802600540088009032e01048ca80392086005c8c9814f0c82008c982804c802f004c00a8041232a002425a81970106389402a8519040e41f493f8065002e02d2011c0150072410c0089191009200240cb8041232a053c32087f50e9201dcbb080231e15015693c801f00aa028ca71889a80ab19cc052404da13e04cc04c80b280774ebc23a401781920132009d1970022464402091950072410c0048017218a020c25a8197002a004c7858193007615549118169078e4df4a05403ba32e00e48218041232a00240089191002e431404184b5032e00540098f0b085238940c980550b0e20e4400803a80ab06942c280411c4a13fc28194a7232649e423a8439295e50047a782ce8077127425481b0802f034c0b68557271a1d4c6fb4015802a13fc00b8f0b00461cec8c940238132002200bc0112322008c244801680470044039801509fe0ac401c9191001200ec8c99279005a0d6c011813e807700e48218049015601dc3a28041232a12d422f94090d2241f403891830d4217c400bc0172335008e0209195034a5dac0684015815600e4821801123220124020919500aa41f400a8f0b019e00ec8c9909f004500ee158851924f211d40e9802d09124f848cd918f0c160b148ce401580aa41f401c9043002a034c01d90c4802b015483e930f225e02bc0558011232200240cb8041232a00e4821808b22f60af415f81bf231e467400a93b90f2e021c0428eb30369022e02a907d00e2460c15880112322002401c90430112022c8ce82c5231e06ac4369193012e026c0999196812f00e4821816b02e64b4c7ef408b8082465400484b50072410c12081a5218a05b43564071856e0acc15c918f22f6467404493b880ab00e48218b2700aa3c2c06180f480ab49fc3a593050f2a02ac00891910012065c9ac919b036e0b8433440178d521a740cc401180720044970813e80234b847858017218a018c0088041232a002425a819701061ef401dc1a5010e0ac41ad40179e16032401c90430076018c0088041232a002425a81970106155c6fb87750ef61d5405a8791056206cc20282e123061aa4178829b04e6025c7ef40118072410c0b5817328363f7a004d19904b601048ca80090966464c25b919d032606b429092790d2600c48cd8fc102510026004919d04b6465c00883191e16005c9709190802f00248ce825b232e004418c8f0b233211e4242919323364df43498fdf09fe1484061907c802300248ce8011231e06548cc8041232a020c01c904301163c2c01d80c9179a01c43a582bd0f2e015400b408b80124674008918f04b6466401c80ad01aa022c15e80a1002d035612d919900d2464c032907d0a42465c01c9043274e49e48c884f909c62762056d19904b600e406280cd1fbe460c0428241014306b40a1408b80124674008918f032a01048ca808310861e4407a81950072410c0b980d90d42460a038c063011500260388fdf0072410c0b980c500124644008918f058a065412d9199008246540418143274e464c034873081174bac5e64071801246448cc8e2529d2506c1e9867324e90026008918f058a065412d91970082465404180392086138c0098f0b00e2002407a84a9067501c602091950106096c8cb8011231e065416280131e1600e4821937d1fbe03142548a650eb9004e031848701924bac050401184b600e40a380392086096c8cb80112322138c8cc8041232a004c8ce891311d23f7c04384a90676034c86240138072410c0089191009246640d7899722f601048ca82bf00261a5c0438085218a060c1a18fdf113212a443b4013808246548bd864b0072410c7129183261e44bc0df87570361004606a9199035e265c8bd825b232e01048ca80830072410c064801109020c648c9919d283a4e9c15f84ff299a41f2008c0c90072410c01d9199035e265c8bd8bcd0e8e1d440088fdf02e6025c6da82552306004c354919a80231d1c97887450f521d240648039208600ec03181af132e45ec1eb8041232a0214a74941b11d22b4c34b827302d6467483d82b12306083c35b8259295a00440c89396809b4df47854041a20a01041388070808300e40208fdf019e013408b808b04164642045c0ad02d6045c21b808b218a036c8cc819d0072) (q (ReplayFast.packedGroup 6 0x60c515907480472c0c57d8ae115b2013431a802280bf00a42a985b300be000400180590b6e153cb98801b0a92014c03480b30ce21b442d2871b0b9619c4a2f80a12b1e224a050c0010b6616e43388e4907da2b6431a80be805319c401480ad0d821c1c3388029015a01a400f85b324f648d42d38719014200742bf858100a602dc000962d28365cc40a08147244602bc6ea83891c921a6205bc671005201a42d3871901420064029805b0282051c61480af872e0d34a0740adadca1792050c01f003200740fb80fb264a1792014d59d0ce200a42f180690b4e15fcb8b858100a61b4401784552c4a07e476d8141028e02b41cb835506922242014c05300d2169c2c0857f0ce25c5c05186c90d8216dc2dc87070b6649ec2ed8c31014248d40e985a90e3202cc34d8e490052000c6868d1919de126c4b686770d4203e47b68503044d00a638380a3005205040578043050502be0fc80ad072e0d3439340ad94065c2c9dc89c4805339241928869025a3a3c0148c29072e0dac1fa96d106460aaa050cd7f028e051446a80351d1e488c4fc88bf00861de4056405380d219c436880a1261e1794b1686c90d82014c40e93ec815b43a4232911a81431a7403486830d821c8a049d12908124892043c30504f101a60438069014200bc2c980930c7e02cc33886d10b4616847de9275284e009410f83972bc603d400180a584120022049c069010e19c42cb88a312421aaa034c737010e165c49080a5005e02b40498593010e01a405984a5015e23e490a8fbd072d02be059858500d2164c05280930c9a000c057802f015a02dc2d780b901f234345bd8bf70c6a1c7c3008c951f92315205cc5af005e33bc5ec8b5f0c6a1c7c3008c831f9230e205bc5930c9a11d4059858500d202940498003015e34645c184670c6a0b8c92886a923ed02be6708cd7199e133465c40ad812600bc1164093810e165c08b809312421512049c69d015e02e40438593209602cc2c28069022e54d436886711f06010c0528645060219340018f810b42165c75c80930842168c05b85af06da2c641838127028211040768119015a1cba057c0870b26412c02186d10ce23e0c2cb869d1d721c942d186c1015e1a0c44e8f1c816f5b8405b40b98da219c47c180a6814b1684000808701a2036433880b3014a193405c40d981660362068c0b301a2036601280871f79034631f8001010e02cc33886d127a25b8405cc597022e02de490812a815b093c5af8a8516f6053486f40939a7635c464d8b03170602540a68fba810f164c0448087016602dc04992af08a23b9475b908681270284017864d003200ac049961303f202b2049c0a1005e08b405b864d0b0a02cc05c80ad012622940ee80d8817300bc326858501720f140a840b98da219c493a40b7816e0284017802b0c9a0064034858501a21c840ee81f901721a844e2822d26ee008404480870166024c091869d029e04cc4948935127a14dc8ec414f80421f143e4885d111a0e7418b89150e5616bc740864e82674ccca7940b9816e0284017802b0032161406881f90e4227149bb86d1045a077438e80b90c9a084c01080b30ce214c42cf871b024600941ce88832d4e4b4441682f3062a04ca034c06901431914757406980d202e4015864d042619dc0448087016600bc0a780a10a860fac1cb802512f60044004820914d1053e034814f0cee05a4bc4961282d301a42c9802f029e19342c286710da2280c116927502a30a640008122829f01a42c9864d003200ac33b8585016619c436886ab0c8a16849cf802f015a07740fc88a501b30f2c1e9802f045a048c012950f07ae1cac06c4133811e24e449e8ed71281048e0169279010a021c5348a51148227e44aa804b1346131c2338fb3146502b605c802b042600b493c801924de00045348a41065e27e2034c67700d2048c0998da10d52165c9b085930c9a00bc7de800308ea08b41cb80ac8267045c0344123822e02cc7de8024822f165c23740698cee02cc33886d10d5618fc2d0811727a207340348133000101a605986770ce21aac08b863f02461b442d093d1039a01a4099d6e10b2e04ae7de8eb905b60d6a091c36d0a2a1082069c37118c101a633886770d5618fc08b80430b42073406986450f4a029c36893d10b4602cca7c859706b601a41f887250882281a034cf810086161408c812300d2023c5fb8bd9051a2fba091cae116062bd41468afa8233326c6418c93051a3252034c2f700d22dec69984012bf101a62528359008610142c2814d00d21dc40f18b83051a2dd2034d0b9265a426c85980690976101c39641178cee19c43558645005e19dc33885a10b461aac31f8645016612941168fbd072e009400194f90b2e11d407a80090bfa477488a920b03b610248fe8997239a192c104897281eb18fc10a801d24de347a069c0d325c649ea06dc5af2ded03664bf88bb137e4cc449740d581aa009439594131cfd0356010891f11be29c450a857114a1034e93d9271087617a2068d43d016619dc4908001000629c450a8a51099a290205fcaed15ea2b8402689d4816702cc05f801f0da210743439005094210fc462901e816702fc2da86710bd2016402e80530b1202cc21580010006007474685e501a2006c1a384750da21a740e497570af2407c06987a50cb5034e06983ed075a) (ReplayFast.packedGroup 6 0x1e9482d8c7f19561c7c5aa403f8046191431f8003001a02cc233803f007a359201fc0230c8a18fc001800d08ce02cc01f803d11f100fe01186450c7e000c2d7800d08ce016432a8865101e12ac2228d43007b1a7443e400d801a00f4011863f10fa11d201ec69d00450036011806901660034252869d007d0036011869d0046191431f803d00060164314805300d202cc25286a9012e0114031800d23de47cc88791f70106348403b805f29da461439c822904120b0c2ef91dd262e47c409a93050276422c353904c80bf020c8fb91f300c63f0c8e287bd0c9605ac69d8d711aa2155c222828b205a02ac86b400d808a018c02980230d52025c05984a50c7e01a402f9123224a44a40418077057208943b19109107e53b4006910a80bf011405984a5007a008c31f864500d2017c9208231044a08ec8b891b3241e4b947698389244210240ed405f808a014c01186a9012e02cc2528645007a18fc03b805f00ce08948d74067a9da47546ff8797180a08c4204916d25ca487202fc0630462089411d805f22ea46dc90992e51da60e2404981da80bf0ae4a1087910619011602980230d52025c05984a5007a016431f86450c5201a433886d11dce3d9c7b58f631e6201dc15c80831a4202b43258f2329da0aec78885df00be019c7ab82930e6205ac02240ad81063d9c69d8a6b1ae235443988557088a0a2c0b58ed1205a02ae47c92230a6214b204bc0ad1dce0334798403d804601a404b80ab0d3a1aa401f803d015b032c064910e807f00fc25a84bd248900fe92084b7249d00f63688001015602dc01186a9012e018c31f8069007a02bc89291b323e64b9491081950812101c3c88c04807b1b4400080ab016e025c03480230bbe1a7435480ad007e02cc01e8077044a47ca05bc07d010601fc80790f7289a3c9c0c082a2807b089401e82c323ed01de33886d1032e06740d181a1214e447483880e123f25bd4911403d80c6210c11287450f22443c1148077180a47748f88405027604d4012904d21160ccc01e40af80d2000401185df012e02ac34e86a9015a18fc05794e51f1e3b4a057c063235e44248c291b70106065c15c94210f7a1e440b58c05289a0b8c3b98fe4815b018c914922d23d2447c91880cd032e0ae4a108791180a1024207921923fe4d347b740ab8166129204bc0b3094a008c35480531e6200040298f631dce033402f808300d2030c7b381970046177c7ab80590c7e191405986710da21a742d282931ed60ae4022816b0f4a070439893ef004a08b432183551d7501160cb944d1d12011405e82691d3e3b4402d83272111017e0298ee700d23d9c0cb80230bbe3d5c02c85a70b0251347448045017a09a474f8ed100b6488c844832502890166034881c80af1a749f787290de2300a026c57f0a82169a014cb0315f6126c57040238052154c0178029009a153c33886c10bc65894056802300be154c378839680470134378804d0dda02cc01485490a9e19c402686c10bca178c94980ad08aa015c012842f2c4a432c2a980530da2000c01781f9045a07147478023027e488ca26834280af010c02c404d8ce200a42a7804d0bc602b4b12805f00ad0166ab192e280af19c402685e30052153c0568455005a4a4cb1285e500ae07ac0148671009a015c02c854f28be154c36886cd068a0e5a02cc0690e4d015e03487270ce201342f180290a9e02b422a85e528be15242a9802f2526014c36880571d1e016409f40918e4e016607186cc80af00b403486710da25bd4515978a809b00a42a786710b72015cb8b804d0b02416c0e081f8809b00a42a9802f0b6616e43388e490052015c0298059009a488c09f805f0d92154c03483972d4e069ca09816480bf153c33897170da2010c0fc83cb05250166014854f0ce2015cb8b85b90276017c021805880bf00a409d812f0da21b242a7805727da16cc2a4846b0166172c2d4805f050e009202fc029027603b42a786712e2e07742a485530a6202cc00195c300be0c4404880971a9235446918f070c22126c90540978622139c40b881110362034aa987c90636035c6e682c1163a3182048c3411dd633ea02fc0290a9e154c00186712e2e02bc014854f0a92154c05986710da2169438d8327011e2fdc5ec8be517de126c222846724510136014854f0ce2015cb8b81dd0da21b249f685b30a9211ac05985cb0b7216dc2d4945f0aa614c4029806900be025c01a8f8d004a000c0eb80ab015e513404881fd16062bec570804d0936111491440af805e2f2a055c0ab19f6343456c8cab00c230d2055d44d012207f45708aaf15ea1114050c2f50879025e2d9846b0b961b2401080a1004a0bf406b839d11064b4401788ad004a035c01080890622025c7d0831b25061e6445b40a1810a27e404888de812f021406a405f8d9219c4b8b85b90b6e517c021805f006a0f6c501915f0315017e075813500b3558c0fc405780ae016433885eb00b60064034872700a619c402f8413082a04fc9dc86aa80bf19c401486d10525015e05980530052154c36485b90036016433885eb03ee07d402d85b31c92006402b805f0142025c2a486d101560f5414940ab80a60efc0558d952bfd02869118167027e19b41d583c12d49017e03486710da2028202cc01b003216dc014854f00d219c4368973100b2017c050d6f51f06))) (q (ReplayFast.packedGroup 6 0x15fc1d040f9821203ba07ac0ef093203a407785310afe0e8458c86d30e3631e407a829d2c1a19cc75c40f5903a045c28a841e81df0094075c0eb0e561722075c53700ed03a68c5800d03be04241e840e384363bea070c08f0c42419206ed1f11e6903663098ed281ab035c3b08c4e81a716ac27e81e70c5e4122068c33d0011033e299810c819b035c10840c58622186a04fc3d3013d030e0098ea8817f004c33f40bd833e08fa05cc5832d8502de06b9616816719747c040ad9f0203a2055c13d024d029607984c3029a28cca8983dc812f53bc04b40998b023b04b6140978aa631642d38d1f24de31e400d81ad025101de00680c080d318ec529404983d216b417b824f266647acb4987c50f7e01243db885d0fa63cdcb7d86510caa4ea4063817109520b1425b819b2639019612780d7266e1cd42e887be80a7079c1718d7d0f450116223863b03ce3ce427e403983ce1372011c3710149004e009858f275d004e40f8579007202ac85b802f00d2196c04b815700261ae40114039816e00342c7872900d2246c3619783034e02ac056953b0a120b54158848f297a056485b94a110fa529c2bc856f2ee61b04a95802f0aaa030404c8f650e2e0f4c3318025000657f424984a312ee00e402280b3024a02e40298065018a208c03b91e8817344344118fc681672d7c8378b7e8133163c394891b0d865e0c0d385790d72123ca95817f23f602e406e8098815b163c394848f00d2246c36197832942069c2bc856f0d8202b40b08031016602e62bc858f0d8615bcab791fa81671c5c33184a2815b163c394891b0d865e0c0d385790ade0fec71440ab8af2163c0348517015a02ac0098b428157259c2c785790d861b942b7802f0166128a009c58f0e4e004c05540b38a9e3c82056c9670272163c2bc80ad0d861b94378942f0ade5e0c2c8817d23f602cc25180b9001a026205cc6c30b2202de5228920813300bc034858f0e52142416582d50ce600e404c40b380d2196a057ce6508fa3972056c0130b1e1c9c04b80ab834e137a04bc0690cb62d0a049c02f072d01de0d084b90a1a28fc41e406992ce153c52280691d72163c5418579211e00bc35c87f926ea008a034ca450b1e0f2c61440678f5e000a030d02f1abd017e8b7928d14fd016616b8302807f1b8c03040238b1e169c2c793af0ff6154c006864719e6008ca1381fb00d60f942ff402388a60094116839706410036368867101660034687803f004619142c7802f148a39a43fd83b10d3a1a0c26a8b430e52529c1d581a70a2a53dcaff405781ae034c0474053a01240342fe8fe2808b46ac91e85fd2459008e011800d0af219c4022858f0add008e338926900450116267945e807f19c400681c101663ed43688d0f079a03bcb7a85790b1e291451585cc804702cc251400d804601a4006803f1d7219d201fc0b3008a00fa006c0b3007e0034022c0770049003601f800103da003405980230c8a00bc0478069008a019c0ee862922be19d4ab189732da20db436e954500be5bca006c067007e0004011806901660114006805f03961a74b688728801b008c322802f007e016431f862900d2014c36c800d00ae3104684837f08e5015e06b915f216211cc8554053816601a4011803f008a191401780670002077402c86290e56003402980d722be1c0c44192d1105a015c5d68bb3175e3e14b134057a66611cc6334053816601a4011803f008a009484385150ce90116a0980252a6a0fac34f8728801b008c01f80010bbe077400680590c7e19143148053005e019c02b8077012614e404b8adf15562a5c222837f0dba1cfc0224097804618a431f803f00020774322802f00ce014c02c800d0bbe015c03b80930166129476985af012e2a4c5468a870936111410491a6812f003423380b3007e0094033800103ba008c314837f0db214e43818fa1012e2adc5268aee812f220c409888109860a84aa984451545024e5688ad515162a84261851080ef008c03486f127dd019e01f80230c7e191403480b30b021e943b393ee80af117c5668adb15d22b941268a8f0db216bc24d887d06fe19dc0f7864f0a621cca022cad502ba2bda01fc00d004618fc322803f19de01dc194403f8046191431f8003001a02cc01f8249008a119c02b80771ac9015e01186450c7e000c006803f04920114233805300d202cc017806700ee2bd452085810f4a28ac02b84a50d3a1aa41cb822280ef00f4011406780461914017863f000616bc006803f04920114233805902d6017c0338bf717ca2fbc24d84c3088a21f427286771fe1019e0118645005e18fc001800d007e0924022846700ce0db406b822d1f9e4dc2033c00d0046191431f803f0492011402c80690d3a000c233872310fa1bc478395c3189e111427d405f80461914017805300d219c429885a70d3a1aa438c87230e5221f486386f11d720e5c7f040458046191431f80030166016403486711a1a346467d85af005e2f2c35a804515b203cc02f85310b4e1a7435487190e46431c36080a7019d017e0178bcb09864b0c76a881118fe554c4f34045804619140598d190c7e19c43688044807f016401186450c7e000c00680b30ce21b44017803f1a1a346467d8d2117961ad42d784c30caa21844328815101e20cc2af93e9033a59ac30b92c301e62b64022c5812dea) (q (ReplayFast.packedGroup 6 0x35c03581dd00fe02048f5897d07f20d44378872500aa272a003c4ed000e011c49680fb12b60104478807d010256dc0f19344800f0104026800709da2382003c04d0082001c006890f18b2154c47392b30ac213d4036c62f0f8a2134a1b404d800e01b40ee81e303ca01342a983930e161c6404b406d85c603ec073806d00fe01f4040827d0f6a1ee43e1878d01e251241bd80df063625a407690b7013503c607382e300fa020413e87b90f1a1ec495a806d00fe020c2768013127e50940bb80f1127503ee62c800681cf001c03680e718b222c2073c06d0082229c02388b909da22ac06fc36f05ea01f404082e303c608da020c00709da004c367806d00fe020c25680410afe153446686530b4e0db42c280df106a157449f898f01e2049206fc4ed095a010400386cf0afe194c009806d008e01fc3c787dd01ce037c7a98eb518b2248a06fc07f00fa03ec45a4041800e004c036807f0106020407f87890f161e143e1885d256a1f4c08794250aba157c06f85850d62131c7a9952b1432262433b85470082195c514410f800e13b4009806d008e232c4de893f143a03cc8b48c5912d503fe276801300da01fc03e810f01fe232c49f94491439043e036804700fe01f445c892d289226c207fc4ed000e01b403f808318b203fc45588c71162509441787c309ea003446740ff800e154c03d807f010603fca12855d0abe161425f84c712ea423c2ce8a1881ff001c62c882f0f8603fc06f896909ea003451040ff906a1f742768013000e01fc03e80812892248c92d8927126e01345a38a3c81f705dc078c0ed0135039e4968f5312f90396af785652825037e276893a809b00344a14007825a003452e804713a201b446e807f00fa15540268831106a1edc42e878f0fba50cc0bb812914de03b44d0809b145a001c85d891c813715fc2a78de92e5e506c93985a714ce0d62036c07f010601b42c0809b0f624ad43e98853002604a452789a1284a0f1c51686d3001a51f452e943314dd026e036809b123a011c4e8807d001a42ec52e409b802601b4509808300fa293c04d8831101a217406f8a6f2bba2974257844713ed037e036816b009650cc0788a5c813701b4026c07f01065094026406d8d9e01fc04180810b02026c1e980df01ca0a8c14b80e721aa05ec1e9833100d9039ebc380fa81cb5e1c0728ded1f72039c2528fb881f7004c25240e58aa616042d3807d010603941e980df052a3f641478ff706b206a403e8083043637c47f340e587a616040c4978701ca056c25240e5af0e0394073c56b2925039691b936b25bd026e02384ed0aa6026c496893311c201f40068943256615842d5862d0c0d026e2a9806d00fa02041e385691f8a0394073898913062634299809b0dce182438389930c521124ab840e7a926161403e80811ea61f5c3ec88210f6e3cdc07389b71382269c4d882030c121582073c37b1ea61f5c3e1968281cb01fc04188ff11d63d4c3ed8833284a004c484409b878e260c4c6807f00fa158423a8467202205fc87c40479b16011a036c4ad01bd011e023800d14b901362af855d145a131c2c2804d147d011e072804714de50cc432809b123a0f2c036810f1459026ea1988670f76026a072c4ed0959026e03e808106c5011e093804711ba026c48e807d01020c4425680e7078226847a987d90f6e203479b8a5d01f603fc07240e781362474073804711ba01fc041807d0e36343c2bf8a4f105628b2073c07d01021b5438786d30e261b444a98a2d14ba01b43dc8f368137011c46e807d01020f2c1c6866f145a01b43ed80e71342098c0038d0f0daa026c6d3895302be21cc0798dba800f284c46e807f010601f45279425106a1e3ca248953037a001c2d485b503ba2974225952281cf0f2c023807f00fa02041cc8f5307460e944a983d705f61b544bc8d0f07064f8c0078a6308364c841448fa880db011c46e807f010601f43c68833289250944a983c9149d011e03d807f0106039c03684ed12a6011c537838d145a0f9c4d08f530fb620cca12812d8026293a023c4ed12a6039c0238a5d2866219c3ee8f530259011e023806d81ce24740368a6f024e01f404081e3025e1ec4142412f80fe1f4c86e812d87d62682095c07d0102282a036c91d0aee29740738581079a0794095806d06da01fc04088e328fa254c0fd8e1323d637ac1d989a0825715dc52e891d03ca0f3403e808105ba0a043da884b0cd627dc2878a051459039e073807b117904a67a9812789da254a092d4531ea5048e256899881eb056c2be83cd00f64f4435f80f481f71104041948f1425027e00989bc80df0b8c037403589a6133c26880fb013e00d2088d0ad00260fcc0c2404184c619bc3778f0305f219941fe8721022201040e841198a022ea208bd355055d03ee019866f0b8603ea086c08911c903ee13088e481f336f438d40f587ce0ee2077cca30be6121c24091a481d303a4925923908fa3dd2074c0e9246212047b040e988f2121c7b540998286051ca53937d0b61000607480ef013214dc000857f039a0302000c10d0002030204cc0ef01ea0f2c07c825101f6026475c835b05da108204cc0e901de03d41e0801301f20f441e580991fda0db408b80011aba2bc45f48d53191a2dbc0f1908c822f03bc07a83cb01d204367f68109801a07ea07dc0e90a62) (ReplayFast.packedGroup 6 0x5c960400180021cac7e080d700923e3c0758703073a1b6c9d789b90c4501261a784d680033f0406b84ed0fe22f8c384833900021c0c35786db0db2414c5b88d61001a59d47484007800e012204dc0070f79026600387308117001c08e407f800e43aa03dc007016901a6003875c80ab001c3b140539a762d7c1278c82808f0034323402383c646e200bc4ed002e13b4011804706ea0de45dd8553008e0dd401183792ab22eea023c4ed008e01a411f404781ae0db401188c31731008e1be8371062201a405b40178026008caab807f008e01a41b8805306f2022c5f28533002e01ec54d80d706da026407680552585022e03f802301ae0db45cd407b80460db41c3405590221f4c03d83eb07ae015408c979280ff008caab806906f20dc44aa8d8c80d3008caab8069008e035c00680bd12f63632034c00d0046555c05e80d709fe0db40348b9b188901a60119557017a022c06b8c5b03ce01a435a40238aa601fc062837f06e2008c31480d70a9e15246228047001a08d462d407f80fe003405e407f8a92011c2a7805300460db45f2800d0c522ff4ab183e514a5014e06b8b8906f21ad2011c36d001a02f4ab1951d0d6a0f940298bfd0c76153c2a4802317c9014e00680bd06da558ca8e83e50d6a035c1b88c5b0c76153c2a48c450047294c0234017804613b400b83791b160162011c0d7002e362c62a837f03e62e4200bc0d7002e30741bd84ed1721005e1ba837109da2eca00ac0151b1602acb09867a802b362c055807709da171cad180530c5a00545d98b1300462e4406b81fb045e14fc42882e30f4e45641238fb1002e0b9a011c4ed015608bc05584ed002a2c4c6c58bb300ee014c31685fa802b03d401e802309da02ac117805300ee18b400a949710a21f242e381fb2b46362c23a807f06da59a460e809b188d01fe03b95a308ea008c33384ed015608bc2e381fb00a6362c372807f119a119c8ae80cf0199026e171846722a5008eaaa80f50e0a230a00ac0f500a602ac03b86e5002a555438288cd29de2d8c0678b6c802b03d405584ed1b162cfc00a822f0b8e07ec02985ab00ee18b4ad18667164600e401186e10136082442a87050c06120489b40f58b1601dc029862d2b46362c05584ed045e03d442887c901fe2cfcadb953f183903fe27680ab045e55ac1b6807700a618b4ad1858b01ea21443e485c703f6456418a82f301fe45cc233854b05c62db207fc6e50d9e3afa029d5a309da2fcc2f78d8b015601dc27685c719a62ddc0f481fb06f6014c171807322b245343828fb1002e1bd207dc6df089d03d68328d6d1dc22de2078c3f3138903460d381a9211d02ae2e380ab01a2154c2cb894e81a31b9427686cf0aa60c4c48381c518b2567401e86a90d3a4afc4cb80d1054a4df439e80a32272002a068c75b261e3a3c6ca8140815719cc03b84ed0d9e30bc5fd8c5d01ea361c37588cd2d2a0db4354869d257e54ac1eb92750b4202fc5cb83c50156265c005873d054a0774078884710a21f2c3e480d117222fcc5fa8ba281eb165c5eb40f198a603c42238d3081e3532c6298d6c81cf179c9d740df8d1e0bac35540d58e562eca068d5451671027e2ba80248137082431a803903ce361204bc3cf07260342041c08f03ce35d2040cd711606326c6268d6480ff3554623802317cd01f6120872880f70db4276837d045a035cabd88bd0841016606b8c5506e22fda02ac0d718260dc45d4404d81ae2f641b88c38808f1d0c06a4041879a0fa40aa80b1030e0624a6b9510804f18bca1b400f97b22a6c04a8b1a800f001c395800700fe0204020800f001a009c02c8621008e01544b7804d0dba1c0c00084ed128629348f58992808f001c02c8621004e010403d807f01020c0c02380d709da3b948af808f23d6266c1e0811a80b30104003809b000e003402a896f0dba01343358027001e010403f808109da250c8f589930782143c1a38a2114620cd429a8702804f0034003804100b20c0c026802680b30774009804100fe020c040976d00aa079c49f8ee522be1fc433b8585011e5af4b3e4055801a004c020807f010602045218ee522be1fc45f186770b0a29542b085af2d7a195a026c00706f225ba007c0411106003402a84ed0faa013436987770af6003c04b84ad27a1003e3ea87b3000e01f4040830306c6003a026c7d50f0e027c02c800706061f5442f94330fe2013202cc059000d027e03f807d1286025c5109449119e12b407a4055910620b442f84ed000e027c06f80550605037e03f80811486295450092610d6240e202ac0d7000e188402a81dd10be1f54424943301c201346be8ddb122d027e44184ed00aa077496887f1000e0c0c4b794df1285015642f882d0faa001c02a80972866013404dc7f10605025e4f8894280ab001c02c800700fe020c52194251442048c035404d811e3d4c4cd400f8b8e035c003807f00fa020402c88eb1ea623841f083832eda003c4818feb21a61f9c0bd92e880830134003807f0106010445c800d138213b44968055004a256c4d5809711e22fec4d8809f068e51ecade409780fa020479b903f2cd1015626d84ed125a00344e08041117201fc04189cb025650cc478886517f620cc4d89425013d013600380d706f2256a023d06508ba50ca020c04109da24b2020c00702d600344e080fd1f82)))) (q (q (ReplayFast.packedGroup 6 0x17424580210d3a397c15c80cb0a621ae427f858d0a56395c25b822500fe08c4713833301b23862039c6d10da6047403984531cb101e602f8c7280c701dc36886d308a6018c039c5a30039018e1c284870902395200ed1450da21b4c229801d017a02bc039806300ee122470780051c0211f470486d10d9e191c30990fa80c71b4c36886cf00ee31cc244847d000a1c3c03c80630d56399411282311c5a3b1470f40638d3a01dc23e84890da21b3c3698c7300f2065c031807b1cce0ae425e813b0462026c6e18e1b02d605cca268dac80f71b4436780770da631cc03d84bd096a39ac13a82251c5d01ee112807b05720acc71781131c6901ee0cb80630da21b5404d816b011601aa03cc1970192018c0028e3f1c761a7472084bd023601ec3cb872b00f1046e0028e4123c60afc7118e310227184ca76407380e6001471c86d10daa08c470c808b86ee3c6a039ce07032e001471c807700c601cc72a869d0972397c0459305026a3774286813b2db2370205ec0af017a39bc0028e3d0da21b3c11286471c56184c08940bd80ee1b4436984890179028602f8d42803b045c0028e37003a02bc36886d300ee02842298e4508fa12247238e4f0a324d9c1128008814301dc08b80af0da21b4c72584870902391472380a1028d045e00287130846045a01dc53306bd007635c86bd003a1524294401d815e007401d81139cc61b44369807708fa02f62298e5a8077393406b80050da21c4c36786d3283a11d403b93871cb637bc211802518e5007601d8dd9015e1b44369801d00ee11f42298ddc807702bc05e850d0226007600286d10e261b4c2118453003a00ec72a4113800a1b4435c86bf0e261b3c3698e47283a11d49c380771c8a37bc211848912ee0094727936706cd02f605780050e26108c36886d308a601dc35c86bf0d9e1b5430a8e4508fa12244bb8e471c9e11d49c393671bde0d9c01240af8da61b3c36884530112363a03cc197180901760028d89090e38e2010c7110e261c3c03b8123283a440427f805d06be08ca00ec6d10d9e1b4c36a81130c22112c1b040058d42008403b8a1b0da21b3c36a80050c8e33cc6cc8e7125c249bc72e801d003e070c23b8e2d1cca17f423c80031cda02f409e8e4e800b1aa40108a1b0da21aec35c86cf0e1e1b5430f95b1270e198403c8d990c4200140fd83e51b0501e6937801f00f10086057802114361aec35c86a924f211d401980050d42187c164933b02360bc2057c6a900ee1b44369845300e701cc09080ae8247122c2438e5c8243048419b8d90824311ec2418d8e823b1b4436786d30113017c4bb40218e261afc8e480850032022401590732c26062c1c48019011200ac04290730e261afc8e496130316035c01086a91c9d046e3898bd0822f1b3c36a822c81430174989406187ae5b9a02fc0a1002602a401c800d00be0004444885d022e1cac03085431d0a25fc4e188f3135a418c4df41179f1e344c00684ed07a6047c1ad405f8026017a087c59702f10426015801927be0802060c4ed02110286276800d00c239f403540619f7a004c01c805f8202146c34387230b2e265c4fa4039801a028405480610dda13b48588061014225c405484ed00721bbc36b80c109d641fc854805f2d161e6a050c06100721b942768bd9001a1b9427686ed00061bbc5f78bfd00be2f2a030c00d00c2043c01c86f10dda1bbc35c81172ba201ac0ee80a0822f003403080a900721bc437686ef09da1cac30680a18e5602a40508117182e306c4ac8c20822f1cac1b982f529be22543e38cb5055a025a050c0a9002632cc6688c1f29be1f1c40c87e10181018600686e500261bbc376810f0cd61b0434386612ee61bc46f9925900c2570c0018039018225dc2298467234a4a5c91885f91022554c050805f1871018637286ef0026570c37680030de20184627410f8de2040400680c1021e1b94376800301fe004c37795c300721b5c4bb81170143316c0508d5e821f1b9437881010dda000c00686ef021e00e208bc62d24a60bd44b98417189d043e2768bef17fa023c26c8bca820302a40124039801a004c27686e50de21bb437780390006570c5f28c45205e353201cc0a9007103fe2d585af1ae90046276801081eb1bbc2c9810127b902a600680a8819f153c93994888153033c1e584ed023e02a2067c0cf09da0caa075c3eb1f32550417440cf89da02f2066d54526663022062ced102de3a2205ac6ab20261c92055d0c71b3e028e00e80a3022d027e9be8dd4812f00346ad84ed17d6025c0e98c59189601146944097800640d46c5809709da2faa04bc00d1ab6079c001800d1ab60c0c000888325a2035c99982d7191d00e6395802f801a32fc01781e709da2eba017c039198a00bc60c8001110621240068cbf013e5d1c660402f8072331400b802f0ce6003465f809f19820ccc07e81c102422eba01ccc9f001a32fc04f802f002e31646608c190412025c01c8bae805f003465f8b3b09da2ebc0178cc5013e330477088510f9256dc62c8c18805f1be40178cbf013e330431586f916762ebc3088d7d2b5e220c000409fab4600bcad18cc5136602ac59d87d1275e188c1ff809e8157568c662800d197e327c31b8611175e35f4441834f00020edc1e84065800e019201cc5ab0c6a1b8401c87cd10aa0124b2490bc8093) (q (ReplayFast.packedGroup 6 0x1b7c2d78bfd05ee2dfc52c86332bf21bdc06d80230f8a1efc16f82e50cf2052c0a687b710ba5cec03482850caa13244008095093900ee0198b7f080a13b41f582d70fa234dc0158c5b000654d457e80a71dbe025431981fb03c100ce3398033040a191c06f403394be03c41ad403194be3632016cbfb15f900ae66d83cd14be02bc30e802d0056325a016c46f2a6900ae66d83cd015e18740098399030900961e28a5f0026258c03d8b47002a34dc6a680391aea130c07b801f07fa0d6a00fc7d10e4e1c9400185850cee27f200dc0f307b90066335805c8017154c37284ed2aae49dcace80192aaa006c0128033005a00c400f8433086a03d4970802b0b0215fc2d087a10122002a015c0192aaa009401684ed0dca4114036402592960064012800d08a5009600c952b0b2e4afc43e959d2aae009437284ed0afe01d45cb802b0bae177401b83d5074e031c6d2402b8032234400c887d2a56165c5cb8da480370064ace80bb085e043ca954019ab3a006434e92be8033567400c869d10fa4acc23a4019929e01dcace92770d52011400c801b0b42116403b80192b3a1aa402282d501c5006e015930101c5006693b959d2aae009437284ed24de04dc9be8019003601540c1869d0d464afca958ad30076577c1ea405580261b940688f33018640cc0b140458182009601285532aae49dcace8055010a03e40224055817e044c43e952b257e06bc012855324ee5674276800d0eb62e9c1bb810f00261aa49a680d5094e115c03b80dd00aa016c0a0405580ee03bc074875b03fe072c03d8163044a413c1618ebb1a6a045408b8055013220fcabb80c4822f12dc25d8f62822b3b74774867d1dcd044e2a9894a821f164c93c40d5a61e009601285530d525672012c6e501aa0a94012810f071503562a9959d24ee555c06a833f01f31604a0286e509da1cf42d087272a564ee41c8800a81ab154c03d833f00261b942d3859706b603dc06a807681ef0f146f340d5a836316428f84ed0dca0354ace95570bb24df4071c0ef0c320aec0a98b5308f2038a012c71506c90086012800d01ee568c0104097a1b259aa012c4ed1761008666784ed1762185403b8021004a0004441884925a232bc03581dd062a1acc89580f88043008444180f909da025c5d84021999e0004010805e812f21240898027012d044e2f7801725a2079c9998c69109241946be8ccd0a262cf207bccc903ce005c04b80f7199e225417a8c1b0002220c424802681ef03dc04b8cc9022600bc2a6811501da39e425f902f0dd6306a08accc9092e079c00b8d97012d044e04b84c3205e316460d40f9801a332207bc0130029001600295d081b3001408a4091800a024206ac005061d032e0028308819300140dc40c7800a41b205ec00503b102e600296628167001468740af800a226a04dc0052109022e0028f8280ff0014059407b800a0712039c00528f901b6002978a80c70014291405d800a5bd202cc0052bd1013e0028292808b0014151403b800a49d201bc0050e35008627b8020804b0034010c05f003a03f434a80b9038e53a200ec0a90e56307c0f98bb505ea017c03b801d168231747498cc8803b0014054872b183e0074ae88024802b00ec00a80371a22011401d803700ee00346a285531f8a524c95980210b0a359c69786e30a6616fa022c04518b200ee01b803b1a22017a01dc0050076071401b403b89da2fdc01d8c9505ee00346b58b7b03d234cc03b8447009e5a4c46b8d71205218b41ca8002809f13b402c403b801a35ac5288037007600f600280390b02577c52d853108b100ee03a8037801a005c01b84ed007635ac5f88c590aa6011495982f51ace082437080770cce567431a803d08ea008405f84671ad246c42d7860310aa216c43a8741065900ee01b84ed007600545fb403b806e005401d800301a6013c62a403b8076013e00a803714a23ef201dc015006e315403b834f076e18ec8508d70806f017c2768037070200ec07e80011f82220c03581dd01aa4b444248625062a03b435982ff1bd101160068c5080771cac01b800d19a100de01b80a9007500de62c8036807700ec3848036807700dc1298c95007600346b5403b8076000c5bd84ed17ee00dc06b81e900da4cca01dcbe3006f02a400680371b1635ac6c58c5500ee0114699403789da362c0548bf6804300346a9400986ba002200ec3330013009403581f300be07ec343866f0026258c1488664800b002400e813700c601dc027800524de04c49be8037004238546d18dd11b6e37ec063803b02e603da010c7130012007409b80050e1e4df4388818d00c60abc36886cf0daa01ac1f24009822e01dc027801d0012391c23c92e11c89002600e80770042391498780051c6e385c00e804f090a393c43c821b0011013e00e930f003a001438886d10e261c3c36a937d24de0abc027807b027a017470e8daf00e6382a03dc0170e1e001438982af0e221b4436a8e1701f236a47018073831a124202ec01d027a0172031d30f0039017609b8dc68043007436886d32281007600e807700e602bc243848b00c601ec0108521274e4d9c02e82251c4d018e03180ae80f701cc03b80af0916121c29886d10da60084229805d00f649e49b380330282051471394170436386203dc07300ee02bc24386d10da6114c6ee801d1c0e) (ReplayFast.packedGroup 6 0x105c8b78d1d000620640f482170d965a6c01b40798936112cb358077100e41bc95a80032c564fa2014c0a300ee171c2768013068e21f41a78c5d002a007433b800300f218b42f68c33010a01f468e85d50a62278c01440a3868e027e00e81dd00ee171c276801310fa0d3c62e80150cee000c316809f00f217b403e81e90101027e03b834f000618b443e86770026005462e86ef0b264f7400e85c70ce63c0c03d8043015a129403c8453276e276c124869f054d017653f8076809f09142058af8808f445c872404380860ff4339805d078a08841e190c6808700341e284ed07fa047c4514017938a01ec1e58a0305de19cc86382d127c2005c05184ca802f0f2c339807b013e02cc0838043009e005c02381411bde3c84250409f8ce60f2c059801500f6041c03b800d0002280c177970b218e022422982d306b6107c0588781056a02ac9458685000618b44ed4017a61e027a000c001002d007e000801e80a70004029400f8002003a026c0010099030e00081188053000401440038002000a060c00107c902fe00086388177000431340b78002570a025c00100950276000809c816b000451340af80022852054c00112a9026e00088de8133000452040918002324a047c00117dd021e0008c6e810b00046914083800230e2040c00116bd01f60008bd880eb00046964073800232e2037c001141d01b60008ae080d70004542406980022ea2033c001173101860008be480bf0004622405b80022daa02bc00116890156000891e8093000464140458002304a020c001191100ee00089a2806f0004594403580022b22018c00116e900b60008a9a804f000457a402580022aba011c00115d900760068001002e13b402b80830002009467084ed011e00740118c9b05ae3184069800301d6026a011c0010026005400e8b0309da023c1cc9333004605343e287bf18ba4cb442692b501020f5c013858500cd00ae37883f9281e0fdc3e88305078a5464006805914ce03940658162804b13b4047837b004a00ac1fc83050de2007400987d1005a3efca768086805b0004276808f06f6009401583f90fa2000c00680172a1e19dc5128d65170603ec03b402b800213b4047837b003a2c0c630802b1aa21714bc087c71032004c00a970f0002003400b844b1a7500ae00084ed011e31841bd802514e2004c62e857f002a3594263800d00b2005c5c189c901fe000c37680e70dd1009600084ed011e326c17b8405003a2c0c5388013002a008c62e857f1aca3e24076854f1f7a5cbc1d081050d8622bc3d640238002004c00a84ed011e007458180231aa1007600680011a76000400e8c9b09da023c008807b1706005c0f493330f8e206497985691aca3544b1a8076803b160402c800114e200741fe83fb06b500760068001002600549ee8d65098e2e0c00e8ce10b0213b40478a71002e29b43e88531000603fc4e48c611f1e116200ec0010b02004c00a84ed011e29c403d82d71d6e0fac52695352c1201045c18c610292359403e836d05ea1614afc87bf256a4a8a00cc66f04be1a2433240098d0e408c05a40018002003400e84db00be3444006810109da01ac73e8fbc8003006400080d700490006004802d1f8200044418849006200ac0354031803219cc00c90a300bd00b602f802d099e1344363801907a203f4337810d006900b600c802509da017c016806b020600dc018805f005a01ac000888310923f04766844122fe079c047403780be00b4035858301b20062018c0091f8200044418849061500b60048fc10002220c424802b83ba0c2a004c72b00be006427680a9175a2fec004802b18c9002600c85c717f60022015c0fd00d61c04000402587a2001407e40198152006403a805e8033006427683d501fa000444192d110923f0406b806b03ba41942e786b3062a023c1a5805e8033006403584ed004a006407e81091f790096276801901fa000444192d110923f0406b806b03ba35ec070401980320f1c3958581005e41ac01b401989c2017a008c36d0022558c05b401180220db408880b6802f34dc00b87c10026005400c8afd005a353401c802b0986325c012803118b603241fc801f1ae900c600c8afd09da2ff400b8cdb002600543e0802d0056325c0128b7f1a9a34dcbc087c50f6e18cc037402d806235d40168c970026005462e8d5f098e15fc2a7801719b613b45fe8a5f1f7a41144548c5b0dae1bb40769595000500c6018857f0a9e0064009801709da297c03986870cd60f541b490450067033c221403180322bf40098015004a325c0168d750cde005c3e08cdb09da2ff47c480ed0d0e0da4b97402d80322bf40098015029a31746af84c71a6e005c66d8a5f24c220d43ee8fbd1d6a316a00cc16b003200b403a401994be004c00b87c11a9a00c400c810b078e00e42c08013002a4114298897708a612949028239240100c601c801300f625dc22980bd0216374c66384a523a500ae2768bfd1a9a008e01c80a4802f008c3f88c5b00662dfc2768bfd0c6607ec00b8d5f0dde0aa452680bc802f0bd400b95f90f7e1f2c335868709fe1b8c1db800303aa0824024824322760f5c28d86c10cc25dcc899850b0bee554a011c03316fe13b45fe8d750062357c01d8c97198e0bdc0158afd002e57e401187bf00061f4c03087d0805700cc202802a8047))) (q (ReplayFast.packedGroup 5 0xe4005800d0026005400e849b004602dc00f87230b0a1564418880d011259aa00fc00b0026005400e849b001a000433b868b135e007c0014023801600740068001069e21f403b809f000619dc3168c32801f004c00a800b001a000400786770d161a1c001801d093626bc00fc86110960172007c023004a19ac2a7800b003a00340008013003e003a012c0230ce615cc011866b001a01dc00586ed0006004c00a801d093641bc00040238026002c00680010a1e008c00e801907960f0405e87cf0049008e0058649004e005c011402780260054005800d000201dc22384ed0182025ca65402380260054005801d093631742bf800d000213b45fd804500b2009c252805100ee008c22382172a1208b4023803b0125009e00586ed0047000c006800120de01da00cc00d000219ac343802309b615d400c802580061b04330807100ed008e34383470026003427680c9004600e439280bd13ea0fec1d78267098a086405c8003045a07ec0608093139d008e343866b0026008628780210e4a0ea405e40218cd6004c3438369006500660098b4709b60064480401f801a00040148013002a16b403c8023004a008401c80b7003e00b4021804080430094011800d000200a40098649002a01e404c85ad0afe01640104025804605ac00680010052004c324801500f2026424d85ad09da009401080a7094a009c0188055006e015c26386e32ada03b44544027801a07a404a8fa2804b003400080b7014200bc02f89c900b5008e00680010052004c324801500f202642d68025016e0284017805f0046272403d805a804b003400080290026192400a8079013216b40228d11006a009c012935f00d501160258962804313b402280210c2a02447c490210059011624d84c7005a021c02282f50dc65104ab693eb0cee03b42c28f951cf100b617b814d24c220bc41a88630fba1b5c99a83d7003d003e01480a3002a02c404c801d09da16b40308067011e1b8c2638d11005a003c03480c305f64aaa007c029003a005405180b10936026427680611a2215fc2528059014e003c049822d1ffd026600a809b007713b400e8fbd015200ec04c409b9a263e3c378801d002a126c04d801f098e02641ad409b8b8e0fe404e80230afe026a04ec6f1094a344c7c784ed00f60d6c6e9809d017e39f48a3409b9f1e026c22c403b8de2131c00f83d70b5a00ec17b848d2c66265201dc3f900763ef2058c01d0b5a00a4057808500e601d42bf80ab015b3ef404140ab898e13b403e968513921f5c0408bfb00b201b47c38048814713b400e85ad002a00a42e384e1098601e4057807d00ea01dc05d808909b2) (q (ReplayFast.packedGroup 4 0xc00e85ad13ba01cc4e480ac800f0014001800f0026002c01c800900e6001c008804907d63adcb0083c100fe1c92008c00b001e0214276807d000e01b401c8013002a013405240078016003c0048073000a0204276807d00de000c00e800d0002004c1e685810116004430e801729ea0124029808d000e59ea004c00b001a0004276800f00fa001404081e900de000c00e840506c2002403680170092014c003804e802f002c00780af001a00f40004009801613b4042807d003a02d4ad34005801600340008003003a16b40078013002a13b400b807b00fa0d84039806d000a164c03a800900720214052803f009200ac041400980260054005800f002e0034000800309c202c2002c07b0026002c007806d002e13b41b0807d002a00141eb80430092053400d881d010900160058013002e003c039800d0002000c00e85ad002a1c9c9ee940f007201d4041857f0155000e005800d0002002400b84db0aea000c2d5800509da0d1c0078013002a01f403a8b4700e601b404184c700920bd4b42814d07b22832004c6870cd6004c010866b007200243148013068e002c05b800f001a0004276807d00ea032404080bd010607a447a86e305ea13149918002801f004c005800f0072007c335868700320da428d8665002e0fac031401f801e) (ReplayFast.packedGroup 2 0x5001600340008003003a16b40078013002a13b4037807d0102001c62e807500120124029801101ae0192008c049098e07a42d680830dc65a144fd973b0f6a1efc13f823d0199002600980150016003c0038c5d00ea131c002808109da01f4057800d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40370 : (runProg 6 (evenMask 217) (s40370,get4 s40370 0) p40370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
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
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h100 h104 h112 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u112 (R u104 Z2064 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2070 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2076 104) 112) 120)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s40370 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3663,Z6997,(R u1 Z3 1)⟩,⟨Z915,(R Z4531 u102 102),Z7742,Z915⟩,⟨(R u127 Z1598 127),Z5410,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2635,(R Z6306 u80 80),Z2635,Z2635⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3858,Z7220,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1099 u54 54),Z4931,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1827,(R Z5533 u102 102),Z1827,Z1827⟩,⟨(R (R Z2850 u56 56) u63 63),Z6720,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u76 Z478 76),Z4216,Z7393,(R u76 Z478 76)⟩,⟨(R u121 Z1270 121),Z5049,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2193,(R Z5675 u100 100),Z2193,Z2193⟩,⟨Z3091,Z6802,Z3091,Z3091⟩⟩,⟨⟨Z687,(R Z4374 u100 100),Z7576,Z687⟩,⟨(R u20 Z1412 20),Z5305,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z5970 u80 80),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3446,Z6887,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3719,Z7057,(R u65 Z24 65)⟩,⟨(R u20 Z974 20),Z4567,Z7779,(R u20 Z974 20)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5438,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2662,Z6398,Z2662,Z2662⟩⟩,⟨⟨(R Z294 u72 72),Z3935,(R Z7297 u80 80),(R Z294 u72 72)⟩,⟨Z1119,(R Z4954 u100 100),Z1119,Z1119⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5589 u100 100),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6744,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u76 Z522 76),Z4254,(R Z7466 u80 80),(R u76 Z522 76)⟩,⟨Z1325,Z5212,Z1325,Z1325⟩,⟨Z2233,(R Z5712 u102 102),Z2233,Z2233⟩,⟨(R u127 Z3257 127),Z6820,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z723 7),Z4415,Z7599,(R u7 Z723 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5331,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u112 (R u104 Z2482 104) 112),(R Z6042 u80 80),(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,⟨Z3505,Z6906,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3757,(R Z7078 u80 80),(R u1 Z40 1)⟩,⟨(R u20 Z990 20),Z4616,Z7820,(R u20 Z990 20)⟩,⟨Z1712,Z5468,Z1712,Z1712⟩,⟨Z2694,Z6530,Z2694,Z2694⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z4078 u102 102),Z7320,(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u7 Z1146 7),Z4982,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),Z5612,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2955 121),Z6762,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4284,Z7503,(R (R u76 Z594 76) u80 80)⟩,⟨Z1365,Z5241,Z1365,Z1365⟩,⟨(R u112 Z2269 112),Z5757,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3339,Z6842,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z823 1),Z4447,Z7633,(R u1 Z823 1)⟩,⟨(R u126 Z1530 126),(R Z5354 u100 100),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2550 121),Z6138,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3564,(R Z6934 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z88,Z3805,Z7167,Z88⟩,⟨Z1056,Z4695,Z1056,Z1056⟩,⟨Z1768,Z5504,Z1768,Z1768⟩,⟨(R Z2766 u125 125),Z6638,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4191,Z7354,(R u65 Z424 65)⟩,⟨(R u20 Z1187 20),(R Z5010 u102 102),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2136,Z5648,Z2136,Z2136⟩,⟨(R u57 Z3033 57),(R Z6783 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z646,(R Z4324 u100 100),Z7529,Z646⟩,⟨Z1388,Z5268,Z1388,Z1388⟩,⟨(R Z2321 u61 61),Z5807,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3386,Z6862,Z3386,Z3386⟩⟩,⟨⟨(R u20 Z866 20),(R Z4480 u100 100),Z7693,(R u20 Z866 20)⟩,⟨Z1574,Z5377,Z1574,Z1574⟩,⟨Z2605,Z6218,Z2605,Z2605⟩,⟨Z3608,Z6962,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3672,Z7009,(R u1 Z9 1)⟩,⟨(R u20 Z926 20),(R Z4536 u102 102),Z7747,(R u20 Z926 20)⟩,⟨Z1614,(R Z5420 u102 102),Z1614,Z1614⟩,⟨Z2643,(R Z6322 u80 80),Z2643,Z2643⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3862,Z7240,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,Z4939,Z1103,Z1103⟩,⟨Z1834,Z5549,Z1834,Z1834⟩,⟨(R u120 Z2855 120),Z6724,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u76 Z482 76),Z4223,(R Z7416 u80 80),(R u76 Z482 76)⟩,⟨(R u121 Z1277 121),Z5195,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2202,(R Z5682 u100 100),Z2202,Z2202⟩,⟨(R Z3119 u128 128),Z6807,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R Z702 u80 80),Z4383,Z7584,(R Z702 u80 80)⟩,⟨(R u76 Z1426 76),(R Z5315 u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2426 u48 48) u63 63),Z5986,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3454,Z6891,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3732,Z7061,(R u65 Z28 65)⟩,⟨(R u20 Z978 20),Z4575,Z7797,(R u20 Z978 20)⟩,⟨(R u1 Z1666 1),(R Z5444 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2666,Z6422,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z304 7),Z4056,(R Z7301 u80 80),(R u7 Z304 7)⟩,⟨Z1125,Z4960,Z1125,Z1125⟩,⟨Z1931,(R Z5594 u100 100),Z1931,Z1931⟩,⟨(R u120 (R u104 Z2923 104) 120),Z6748,(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩⟩,⟨⟨Z545,Z4260,(R Z7473 u80 80),Z545⟩,⟨Z1336,Z5220,Z1336,Z1336⟩,⟨Z2238,(R Z5720 u102 102),Z2238,Z2238⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6827,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4424 u100 100),Z7608,(R u71 Z746 71)⟩,⟨Z1475,Z5338,Z1475,Z1475⟩,⟨Z2507,Z6062,Z2507,Z2507⟩,⟨Z3517,Z6920,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3776,Z7107,(R u1 Z44 1)⟩,⟨Z1023,Z4634,Z7828,Z1023⟩,⟨Z1726,Z5475,Z1726,Z1726⟩,⟨Z2719,Z6546,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z339 7),Z4086,Z7325,(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),Z4989,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2097 57),Z5619,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2962 121),Z6767,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z599,Z4297,Z7508,Z599⟩,⟨Z1370,(R Z5248 u100 100),Z1370,Z1370⟩,⟨(R u112 (R u76 Z2275 76) 112),Z5766,(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,⟨Z3353,Z6847,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z840 65),Z4454,Z7639,(R u65 Z840 65)⟩,⟨(R u126 Z1539 126),(R Z5359 u100 100),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2563,Z6158,Z2563,Z2563⟩,⟨Z3570,(R Z6939 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3818,Z7181,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1070,Z4704,Z1070,Z1070⟩,⟨Z1787,Z5512,Z1787,Z1787⟩,⟨(R Z2771 u125 125),Z6666,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z431 65),Z4196,Z7360,(R u65 Z431 65)⟩,⟨Z1210,Z5016,Z1210,Z1210⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5657 u100 100) u102 102),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3047 121),(R Z6787 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z651,Z4331,Z7542,Z651⟩,⟨Z1392,Z5273,Z1392,Z1392⟩,⟨Z2334,Z5824,Z2334,Z2334⟩,⟨Z3412,Z6867,Z3412,Z3412⟩⟩,⟨⟨Z882,(R Z4492 u100 100),Z7705,Z882⟩,⟨Z1582,Z5384,Z1582,Z1582⟩,⟨Z2611,(R Z6234 u80 80),Z2611,Z2611⟩,⟨Z3620,Z6971,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3707,Z7018,(R u1 Z15 1)⟩,⟨(R Z964 u84 84),(R Z4546 u102 102),Z7752,(R Z964 u84 84)⟩,⟨(R u64 Z1626 64),Z5427,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2648,Z6350,Z2648,Z2648⟩⟩,⟨⟨Z265,Z3868,Z7246,Z265⟩,⟨Z1107,Z4943,Z1107,Z1107⟩,⟨(R Z1843 u40 40),Z5555,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u127 Z2862 127),Z6731,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z486,Z4232,(R Z7438 u80 80),Z486⟩,⟨Z1288,Z5199,Z1288,Z1288⟩,⟨Z2212,(R Z5694 u100 100),Z2212,Z2212⟩,⟨(R u126 Z3205 126),Z6811,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4392,Z7589,(R u7 Z707 7)⟩,⟨Z1433,Z5319,Z1433,Z1433⟩,⟨(R u112 Z2431 112),Z6002,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3469,Z6895,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3738,(R Z7069 u80 80),(R u65 Z32 65)⟩,⟨(R u20 Z982 20),Z4599,Z7802,(R u20 Z982 20)⟩,⟨(R u65 Z1692 65),(R Z5449 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2674,Z6450,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z315 7),Z4063,Z7308,(R u7 Z315 7)⟩,⟨Z1129,Z4966,Z1129,Z1129⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5600 u102 102),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z6752,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4266 u100 100),Z7492,(R u76 Z580 76)⟩,⟨Z1340,Z5227,Z1340,Z1340⟩,⟨Z2242,(R Z5727 u102 102),Z2242,Z2242⟩,⟨Z3318,Z6832,Z3318,Z3318⟩⟩,⟨⟨Z761,Z4431,Z7614,Z761⟩,⟨Z1485,Z5343,Z1485,Z1485⟩,⟨Z2530,Z6094,Z2530,Z2530⟩,⟨Z3527,Z6924,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3783,Z7133,(R u65 Z64 65)⟩,⟨Z1038,Z4644,Z7832,Z1038⟩,⟨Z1758,Z5482,Z1758,Z1758⟩,⟨(R (R Z2741 u54 54) u61 61),Z6570,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),Z4100,Z7332,(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),(R Z4994 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z5626,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6772,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z621,Z4306,Z7514,Z621⟩,⟨Z1375,(R Z5253 u100 100),Z1375,Z1375⟩,⟨(R u76 Z2284 76),Z5784,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3373,Z6852,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z849 65),Z4463,Z7654,(R u65 Z849 65)⟩,⟨(R u126 Z1545 126),(R Z5365 u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2584 u58 58),Z6178,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3579,Z6946,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3830,(R Z7195 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1075,Z4716,Z1075,Z1075⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5521 u100 100) u102 102),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6710,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z458,Z4203,Z7366,Z458⟩,⟨(R (R Z1229 u72 72) u84 84),Z5023,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2177,(R Z5663 u100 100),Z2177,Z2177⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6793,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z657,Z4348,Z7549,Z657⟩,⟨(R u20 Z1396 20),Z5280,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R Z2344 u125 125),Z5833,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3424,Z6878,Z3424,Z3424⟩⟩,⟨⟨Z907,(R Z4499 u100 100),Z7714,Z907⟩,⟨(R u127 Z1588 127),Z5391,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2619,Z6254,Z2619,Z2619⟩,⟨Z3645,Z6980,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,Z7037,(R u65 Z20 65)⟩,⟨Z969,Z4555,Z7769,Z969⟩,⟨Z1643,Z5433,Z1643,Z1643⟩,⟨Z2658,Z6370,Z2658,Z2658⟩⟩,⟨⟨Z269,Z3898,Z7290,Z269⟩,⟨Z1113,Z4948,Z1113,Z1113⟩,⟨Z1877,Z5579,Z1877,Z1877⟩,⟨(R u120 (R u104 Z2907 104) 120),Z6735,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩⟩,⟨⟨(R Z515 u12 12),Z4240,(R Z7449 u80 80),(R Z515 u12 12)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5204,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2224,(R Z5703 u100 100),Z2224,Z2224⟩,⟨(R u126 Z3209 126),Z6816,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4404,Z7594,(R u7 Z716 7)⟩,⟨Z1447,Z5325,Z1447,Z1447⟩,⟨(R u127 Z2439 127),Z6022,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3473,Z6900,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3752,(R Z7073 u80 80),(R u1 Z36 1)⟩,⟨(R u20 Z986 20),Z4604,Z7814,(R u20 Z986 20)⟩,⟨(R u65 Z1700 65),(R Z5462 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u20 Z2681 20),Z6502,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z325 71),Z4071,Z7313,(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),Z4973,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),(R Z5606 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2949 121),Z6756,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4272 u102 102),Z7499,(R u76 Z587 76)⟩,⟨Z1358,(R Z5235 u100 100),Z1358,Z1358⟩,⟨Z2256,(R Z5745 u102 102),Z2256,Z2256⟩,⟨Z3324,Z6837,Z3324,Z3324⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),Z4436,Z7619,(R (R Z784 u12 12) u48 48)⟩,⟨(R Z1496 u125 125),Z5348,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 Z2542 121),Z6118,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3533,Z6930,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3789,Z7150,(R u65 Z68 65)⟩,⟨Z1047,Z4685,Z1047,Z1047⟩,⟨(R Z1762 u100 100),Z5495,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2748,Z6614,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z415 65),Z4108,Z7347,(R u65 Z415 65)⟩,⟨(R u71 Z1175 71),(R Z5000 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2125 121),Z5639,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3020 57),(R Z6779 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z632,Z4318,Z7520,Z632⟩,⟨Z1379,(R Z5259 u102 102),Z1379,Z1379⟩,⟨(R (R Z2316 u46 46) u61 61),Z5794,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3380,Z6857,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z856 65),(R Z4473 u100 100),Z7683,(R u65 Z856 65)⟩,⟨Z1554,(R Z5371 u102 102),Z1554,Z1554⟩,⟨Z2590,Z6194,Z2590,Z2590⟩,⟨Z3594,Z6953,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3839,Z7204,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1082,(R Z4926 u102 102),Z1082,Z1082⟩,⟨Z1820,(R Z5526 u100 100),Z1820,Z1820⟩,⟨Z2837,(R Z6716 u80 80),Z2837,Z2837⟩⟩,⟨⟨(R u76 Z467 76),(R Z4211 u102 102),Z7379,(R u76 Z467 76)⟩,⟨(R u57 Z1245 57),Z5032,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2186,(R Z5668 u100 100),Z2186,Z2186⟩,⟨Z3071,Z6797,Z3071,Z3071⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4363,Z7567,(R (R Z678 u30 30) u46 46)⟩,⟨(R u20 Z1403 20),Z5288,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z5954,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3430,Z6883,Z3430,Z3430⟩⟩,⟨⟨(R Z911 u84 84),(R Z4508 u100 100),Z7719,(R Z911 u84 84)⟩,⟨(R u127 Z1592 127),Z5403,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2626,Z6286,Z2626,Z2626⟩,⟨Z3653,Z6988,Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,Z6999,(R u1 Z4 1)⟩,⟨(R Z916 u84 84),(R Z4532 u102 102),Z7744,(R Z916 u84 84)⟩,⟨Z1600,Z5413,Z1600,Z1600⟩,⟨Z2637,(R Z6310 u80 80),Z2637,Z2637⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3859,Z7224,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4933,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1828,(R Z5540 u102 102),Z1828,Z1828⟩,⟨(R Z2851 u63 63),Z6721,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u76 Z479 76),Z4218,(R Z7399 u80 80),(R u76 Z479 76)⟩,⟨(R u121 Z1271 121),Z5052,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,(R Z5676 u100 100),Z2194,Z2194⟩,⟨(R Z3095 u58 58),Z6804,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R Z699 u80 80),(R Z4375 u100 100),Z7578,(R Z699 u80 80)⟩,⟨Z1421,Z5308,Z1421,Z1421⟩,⟨(R u126 Z2393 126),Z5974,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3447,Z6888,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3725,Z7058,(R u65 Z25 65)⟩,⟨(R u20 Z975 20),Z4570,Z7780,(R u20 Z975 20)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5439,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2663,Z6406,Z2663,Z2663⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3955,(R Z7298 u80 80),(R (R Z295 u72 72) u102 102)⟩,⟨Z1121,(R Z4955 u102 102),Z1121,Z1121⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5590 u100 100),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u120 (R u104 Z2916 104) 120),Z6745,(R u120 (R u104 Z2916 104) 120),(R u120 (R u104 Z2916 104) 120)⟩⟩,⟨⟨(R u76 Z525 76),Z4255,(R Z7468 u80 80),(R u76 Z525 76)⟩,⟨Z1326,Z5214,Z1326,Z1326⟩,⟨Z2234,(R Z5715 u102 102),Z2234,Z2234⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6822,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),Z4416,Z7603,(R u7 Z725 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5332,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u112 (R u104 Z2485 104) 112),Z6046,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,⟨Z3509,Z6909,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,Z7097,(R u1 Z41 1)⟩,⟨(R u20 Z992 20),Z4627,Z7821,(R u20 Z992 20)⟩,⟨Z1714,Z5469,Z1714,Z1714⟩,⟨(R u120 Z2697 120),Z6534,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4080 u102 102),Z7321,(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),Z4985,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),Z5613,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),(R Z6764 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4291,Z7504,(R (R u76 Z595 76) u80 80)⟩,⟨Z1367,Z5243,Z1367,Z1367⟩,⟨Z2271,Z5759,Z2271,Z2271⟩,⟨Z3341,Z6844,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z825 1),Z4448,Z7634,(R u1 Z825 1)⟩,⟨(R u126 Z1533 126),(R Z5355 u100 100),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u121 Z2551 121),Z6142,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3566,(R Z6936 u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3806,(R Z7173 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1058,Z4696,Z1058,Z1058⟩,⟨Z1770,(R Z5509 u100 100),Z1770,Z1770⟩,⟨(R Z2767 u125 125),Z6642,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z4192,Z7355,(R u65 Z427 65)⟩,⟨(R u20 Z1193 20),Z5012,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2151,(R (R Z5653 u100 100) u102 102),Z2151,Z2151⟩,⟨(R u57 Z3034 57),(R Z6784 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z647,(R Z4326 u102 102),Z7530,Z647⟩,⟨Z1389,Z5269,Z1389,Z1389⟩,⟨Z2323,Z5809,Z2323,Z2323⟩,⟨Z3388,Z6863,Z3388,Z3388⟩⟩,⟨⟨(R u20 Z875 20),(R Z4482 u100 100),Z7695,(R u20 Z875 20)⟩,⟨(R Z1579 u63 63),Z5378,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2607,Z6222,Z2607,Z2607⟩,⟨Z3610,Z6963,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3674,Z7014,(R u1 Z12 1)⟩,⟨Z943,(R Z4539 u102 102),Z7748,Z943⟩,⟨(R u64 Z1615 64),Z5421,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2645,(R Z6334 u80 80),Z2645,Z2645⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3863,Z7241,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1104,(R Z4940 u100 100),Z1104,Z1104⟩,⟨Z1838,Z5551,Z1838,Z1838⟩,⟨(R u127 (R u120 Z2856 120) 127),Z6725,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨Z483,Z4224,(R Z7427 u80 80),Z483⟩,⟨(R u121 Z1279 121),(R Z5196 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2204,(R Z5683 u100 100),Z2204,Z2204⟩,⟨(R Z3120 u128 128),Z6808,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z703,Z4384,Z7586,Z703⟩,⟨Z1427,(R Z5316 u102 102),Z1427,Z1427⟩,⟨(R Z2427 u63 63),Z5990,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3455,Z6892,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,Z7062,(R u65 Z29 65)⟩,⟨(R u20 Z979 20),Z4582,Z7799,(R u20 Z979 20)⟩,⟨(R u1 Z1669 1),(R Z5445 u100 100),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2668,Z6438,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z305 7),Z4059,(R Z7303 u80 80),(R u7 Z305 7)⟩,⟨Z1126,Z4961,Z1126,Z1126⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5596 u100 100),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R (R u120 Z2926 120) u128 128),(R Z6749 u80 80),(R (R u120 Z2926 120) u128 128),(R (R u120 Z2926 120) u128 128)⟩⟩,⟨⟨(R u76 Z574 76),Z4262,Z7489,(R u76 Z574 76)⟩,⟨Z1337,(R Z5223 u100 100),Z1337,Z1337⟩,⟨Z2239,(R Z5721 u102 102),Z2239,Z2239⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6829,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4427 u102 102),Z7609,(R u71 Z748 71)⟩,⟨Z1476,(R Z5340 u100 100),Z1476,Z1476⟩,⟨(R u57 Z2509 57),Z6070,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3519,Z6921,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3778,Z7120,(R u1 Z45 1)⟩,⟨Z1025,Z4636,Z7829,Z1025⟩,⟨Z1729,Z5476,Z1729,Z1729⟩,⟨Z2735,Z6554,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z340 7),Z4091,Z7326,(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),(R (R Z4991 u100 100) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2102 57),Z5620,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2963 121),Z6768,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z602,Z4298,Z7510,Z602⟩,⟨Z1372,(R Z5249 u100 100),Z1372,Z1372⟩,⟨(R u76 Z2278 76),Z5774,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3355,Z6848,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z843 65),Z4455,Z7641,(R u65 Z843 65)⟩,⟨(R u126 Z1541 126),(R Z5361 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2576,Z6162,Z2576,Z2576⟩,⟨Z3572,(R Z6940 u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3823,Z7184,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1072,Z4713,Z1072,Z1072⟩,⟨Z1788,Z5515,Z1788,Z1788⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6670,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨Z436,Z4199,Z7361,Z436⟩,⟨(R u120 Z1212 120),Z5017,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5658 u100 100) u102 102),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3048 121),(R Z6789 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z652,Z4339,Z7544,Z652⟩,⟨Z1393,Z5275,Z1393,Z1393⟩,⟨Z2336,Z5826,Z2336,Z2336⟩,⟨Z3413,Z6868,Z3413,Z3413⟩⟩,⟨⟨Z895,(R Z4494 u100 100),Z7708,Z895⟩,⟨(R u127 Z1583 127),Z5385,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2612,Z6238,Z2612,Z2612⟩,⟨Z3633,Z6972,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,Z7020,(R u1 Z16 1)⟩,⟨(R Z966 u84 84),(R Z4547 u102 102),Z7753,(R Z966 u84 84)⟩,⟨Z1633,Z5429,Z1633,Z1633⟩,⟨Z2649,Z6354,Z2649,Z2649⟩⟩,⟨⟨Z266,Z3875,Z7270,Z266⟩,⟨Z1108,Z4944,Z1108,Z1108⟩,⟨Z1871,Z5557,Z1871,Z1871⟩,⟨(R u127 Z2866 127),Z6732,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z491,Z4234,(R Z7444 u80 80),Z491⟩,⟨Z1302,Z5200,Z1302,Z1302⟩,⟨Z2213,(R Z5696 u100 100),Z2213,Z2213⟩,⟨(R u126 Z3206 126),Z6812,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4399,Z7590,(R u7 Z710 7)⟩,⟨(R u76 Z1436 76),Z5321,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u127 (R u112 Z2433 112) 127),Z6006,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,⟨Z3470,Z6897,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3739,(R Z7070 u80 80),(R u65 Z33 65)⟩,⟨(R u20 Z983 20),Z4600,Z7806,(R u20 Z983 20)⟩,⟨(R u65 Z1694 65),(R Z5450 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u20 Z2675 20),Z6486,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u7 Z316 7),Z4064,Z7309,(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),(R Z4967 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),(R Z5602 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),Z6753,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4267 u100 100),Z7494,(R u76 Z581 76)⟩,⟨Z1341,Z5229,Z1341,Z1341⟩,⟨Z2244,(R Z5730 u102 102),Z2244,Z2244⟩,⟨Z3319,Z6833,Z3319,Z3319⟩⟩,⟨⟨(R Z779 u12 12),Z4432,Z7615,(R Z779 u12 12)⟩,⟨Z1487,Z5344,Z1487,Z1487⟩,⟨(R u121 Z2535 121),Z6106,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3528,Z6925,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3784,Z7145,(R u65 Z65 65)⟩,⟨Z1041,Z4676,Z7842,Z1041⟩,⟨(R (R Z1759 u100 100) u102 102),Z5484,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6594,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),Z4102,Z7333,(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),(R Z4996 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),Z5627,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6773,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z625,Z4307,Z7515,Z625⟩,⟨Z1376,(R Z5254 u100 100),Z1376,Z1376⟩,⟨(R u112 (R u76 Z2287 76) 112),Z5790,(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,⟨Z3375,Z6853,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z851 65),Z4464,Z7661,(R u65 Z851 65)⟩,⟨(R u126 Z1546 126),(R Z5367 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6182,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3589,Z6947,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3833,(R Z7200 u80 80),Z141⟩,⟨Z1076,Z4921,Z1076,Z1076⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5522 u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6713,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z459,Z4204,Z7368,Z459⟩,⟨Z1235,Z5025,Z1235,Z1235⟩,⟨Z2180,(R Z5664 u100 100),Z2180,Z2180⟩,⟨(R u121 Z3058 121),Z6794,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z663,Z4354,Z7550,Z663⟩,⟨Z1398,Z5281,Z1398,Z1398⟩,⟨(R Z2345 u125 125),Z5855,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3425,Z6879,Z3425,Z3425⟩⟩,⟨⟨Z908,(R Z4500 u100 100),Z7715,Z908⟩,⟨(R u127 Z1589 127),Z5392,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2620,Z6258,Z2620,Z2620⟩,⟨Z3647,Z6984,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,Z7054,(R u65 Z21 65)⟩,⟨(R u20 Z971 20),Z4556,Z7772,(R u20 Z971 20)⟩,⟨(R Z1654 u128 128),Z5434,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2659,Z6374,Z2659,Z2659⟩⟩,⟨⟨Z270,Z3899,(R Z7293 u80 80),Z270⟩,⟨Z1114,Z4950,Z1114,Z1114⟩,⟨Z1879,Z5582,Z1879,Z1879⟩,⟨(R u120 Z2908 120),Z6737,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R Z518 u12 12),Z4246,(R Z7451 u80 80),(R Z518 u12 12)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5206,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2226,(R Z5708 u102 102),Z2226,Z2226⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z6817,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4407,Z7595,(R u7 Z719 7)⟩,⟨Z1461,Z5327,Z1461,Z1461⟩,⟨(R u127 Z2443 127),Z6026,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3477,Z6901,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3753,(R Z7074 u80 80),(R u1 Z37 1)⟩,⟨(R u20 Z987 20),Z4608,Z7815,(R u20 Z987 20)⟩,⟨(R u65 Z1701 65),Z5464,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u20 Z2682 20),Z6506,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 Z327 71),Z4072,Z7314,(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),Z4977,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),Z5608,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2951 121),Z6757,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z588 76),Z4275,Z7500,(R u76 Z588 76)⟩,⟨Z1361,Z5237,Z1361,Z1361⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z5748 u102 102),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3326,Z6838,Z3326,Z3326⟩⟩,⟨⟨Z811,Z4438,Z7621,Z811⟩,⟨(R Z1497 u125 125),Z5350,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 Z2544 121),Z6122,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3534,Z6931,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3792,Z7154,(R u65 Z69 65)⟩,⟨Z1049,Z4686,Z1049,Z1049⟩,⟨(R Z1763 u102 102),Z5497,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2757,Z6618,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z418 65),Z4114,Z7349,(R u65 Z418 65)⟩,⟨Z1177,(R Z5002 u102 102),Z1177,Z1177⟩,⟨(R u121 Z2126 121),Z5641,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3021 57),(R Z6780 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z635,Z4319,Z7523,Z635⟩,⟨Z1381,(R Z5262 u102 102),Z1381,Z1381⟩,⟨(R (R Z2318 u46 46) u61 61),Z5802,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3382,Z6859,Z3382,Z3382⟩⟩,⟨⟨Z859,(R Z4474 u100 100),Z7689,Z859⟩,⟨Z1555,Z5373,Z1555,Z1555⟩,⟨Z2596,Z6198,Z2596,Z2596⟩,⟨Z3595,Z6955,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z194,Z3840,Z7205,Z194⟩,⟨Z1088,Z4927,Z1088,Z1088⟩,⟨Z1821,(R Z5527 u100 100),Z1821,Z1821⟩,⟨(R (R Z2846 u56 56) u63 63),Z6717,(R (R Z2846 u56 56) u63 63),(R (R Z2846 u56 56) u63 63)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4212 u102 102),Z7381,(R u76 Z469 76)⟩,⟨(R u57 Z1248 57),Z5034,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2187,(R Z5670 u100 100),Z2187,Z2187⟩,⟨(R u64 Z3088 64),Z6798,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z683,Z4364,Z7568,Z683⟩,⟨(R u20 Z1405 20),Z5290,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u126 Z2380 126),Z5958,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3441,Z6884,Z3441,Z3441⟩⟩,⟨⟨(R Z912 u84 84),(R Z4514 u102 102),Z7728,(R Z912 u84 84)⟩,⟨(R u127 Z1594 127),Z5404,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2629,(R Z6294 u80 80),Z2629,Z2629⟩,⟨Z3656,Z6990,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,Z7002,(R u1 Z6 1)⟩,⟨Z917,(R Z4534 u102 102),Z7745,Z917⟩,⟨Z1606,Z5418,Z1606,Z1606⟩,⟨Z2638,(R Z6314 u80 80),Z2638,Z2638⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3860,Z7227,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4935,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1832,Z5542,Z1832,Z1832⟩,⟨(R u120 Z2852 120),Z6722,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u76 Z480 76),Z4220,(R Z7413 u80 80),(R u76 Z480 76)⟩,⟨(R u121 Z1274 121),Z5193,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2196,(R Z5678 u100 100),Z2196,Z2196⟩,⟨Z3117,Z6805,Z3117,Z3117⟩⟩,⟨⟨(R Z700 u80 80),(R Z4376 u100 100),Z7581,(R Z700 u80 80)⟩,⟨(R u76 Z1423 76),Z5313,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2401,Z5978,Z2401,Z2401⟩,⟨Z3451,Z6889,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3727,Z7059,(R u65 Z26 65)⟩,⟨(R u20 Z976 20),Z4571,Z7781,(R u20 Z976 20)⟩,⟨Z1659,Z5441,Z1659,Z1659⟩,⟨Z2664,Z6410,Z2664,Z2664⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3966,(R Z7299 u80 80),(R (R Z296 u72 72) u102 102)⟩,⟨Z1123,Z4956,Z1123,Z1123⟩,⟨(R (R Z1921 u102 102) u103 103),(R Z5592 u100 100),(R (R Z1921 u102 102) u103 103),(R (R Z1921 u102 102) u103 103)⟩,⟨(R u120 Z2917 120),Z6746,(R u120 Z2917 120),(R u120 Z2917 120)⟩⟩,⟨⟨(R u76 Z526 76),Z4256,(R Z7471 u80 80),(R u76 Z526 76)⟩,⟨Z1328,Z5216,Z1328,Z1328⟩,⟨Z2236,(R Z5717 u102 102),Z2236,Z2236⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6823,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4422 u100 100),Z7605,(R u71 Z742 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5334,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u112 (R u104 Z2491 104) 112),Z6050,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3512,Z6918,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,Z7099,(R u1 Z42 1)⟩,⟨(R u20 Z994 20),Z4628,Z7822,(R u20 Z994 20)⟩,⟨Z1723,Z5471,Z1723,Z1723⟩,⟨(R u120 Z2703 120),Z6538,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u7 Z336 7),Z4082,Z7322,(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),Z4986,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2093 57),Z5615,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2957 121),Z6765,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4292,Z7505,(R (R u76 Z597 76) u80 80)⟩,⟨Z1368,Z5245,Z1368,Z1368⟩,⟨(R u76 Z2272 76),Z5762,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3351,Z6845,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z827 1),Z4451,Z7636,(R u1 Z827 1)⟩,⟨(R u126 Z1535 126),(R Z5357 u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2556,Z6146,Z2556,Z2556⟩,⟨Z3568,(R Z6937 u80 80),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3808,Z7174,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1064,Z4702,Z1064,Z1064⟩,⟨Z1771,(R Z5510 u102 102),Z1771,Z1771⟩,⟨(R Z2769 u125 125),Z6646,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u65 Z428 65),Z4194,Z7356,(R u65 Z428 65)⟩,⟨(R u20 Z1194 20),Z5013,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5654 u100 100) u102 102),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z6785 u80 80),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z649,(R Z4328 u102 102),Z7537,Z649⟩,⟨Z1390,Z5271,Z1390,Z1390⟩,⟨Z2325,Z5812,Z2325,Z2325⟩,⟨Z3390,Z6865,Z3390,Z3390⟩⟩,⟨⟨(R u20 Z877 20),(R Z4484 u100 100),Z7696,(R u20 Z877 20)⟩,⟨Z1580,Z5380,Z1580,Z1580⟩,⟨Z2608,Z6226,Z2608,Z2608⟩,⟨Z3611,Z6964,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3675,Z7015,(R u1 Z13 1)⟩,⟨Z956,(R Z4540 u102 102),Z7750,Z956⟩,⟨(R u64 Z1616 64),Z5423,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2646,(R Z6338 u80 80),Z2646,Z2646⟩⟩,⟨⟨Z247,Z3864,Z7244,Z247⟩,⟨Z1105,(R Z4941 u102 102),Z1105,Z1105⟩,⟨(R Z1839 u40 40),Z5553,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u120 Z2858 120),Z6727,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z484,Z4230,(R Z7436 u80 80),Z484⟩,⟨(R u121 Z1280 121),(R Z5197 u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,(R Z5685 u100 100),Z2207,Z2207⟩,⟨(R Z3123 u128 128),Z6809,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R Z704 u80 80),Z4387,Z7587,(R Z704 u80 80)⟩,⟨(R u76 Z1430 76),Z5317,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u112 Z2428 112),Z5994,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3456,Z6893,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,Z7064,(R u65 Z30 65)⟩,⟨(R u20 Z980 20),Z4583,Z7800,(R u20 Z980 20)⟩,⟨(R u1 Z1672 1),(R Z5446 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2669,Z6442,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z306 7),Z4060,(R Z7305 u80 80),(R u7 Z306 7)⟩,⟨Z1127,Z4962,Z1127,Z1127⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5598 u102 102),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2940 57),Z6750,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z575 76),Z4263,Z7490,(R u76 Z575 76)⟩,⟨Z1338,(R Z5224 u102 102),Z1338,Z1338⟩,⟨Z2240,(R Z5723 u102 102),Z2240,Z2240⟩,⟨(R u64 (R (R (R Z3289 u48 48) u56 56) u63 63) 64),Z6830,(R u64 (R (R (R Z3289 u48 48) u56 56) u63 63) 64),(R u64 (R (R (R Z3289 u48 48) u56 56) u63 63) 64)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4428 u102 102),Z7610,(R u71 Z749 71)⟩,⟨Z1481,(R Z5341 u102 102),Z1481,Z1481⟩,⟨(R u57 Z2512 57),Z6074,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3524,Z6922,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3780,Z7121,(R u65 Z62 65)⟩,⟨Z1030,Z4642,Z7830,Z1030⟩,⟨Z1735,Z5477,Z1735,Z1735⟩,⟨Z2738,Z6558,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z342 7),Z4092,Z7328,(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),(R Z4992 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2112 121),Z5621,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6769,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z609,Z4299,Z7512,Z609⟩,⟨Z1373,(R Z5250 u100 100),Z1373,Z1373⟩,⟨(R u112 Z2280 112),Z5777,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3359,Z6849,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z845 65),Z4456,Z7645,(R u65 Z845 65)⟩,⟨(R u126 Z1542 126),(R Z5363 u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6166,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3574,(R Z6942 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3824,(R Z7189 u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1073,Z4714,Z1073,Z1073⟩,⟨Z1790,Z5517,Z1790,Z1790⟩,⟨(R u126 Z2803 126),Z6694,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z440,Z4200,Z7363,Z440⟩,⟨(R u120 Z1217 120),Z5019,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2164,(R (R Z5659 u100 100) u102 102),Z2164,Z2164⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6790 u80 80),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z653,Z4340,Z7546,Z653⟩,⟨Z1394,Z5277,Z1394,Z1394⟩,⟨Z2339,Z5828,Z2339,Z2339⟩,⟨Z3415,Z6870,Z3415,Z3415⟩⟩,⟨⟨Z897,(R Z4496 u100 100),Z7709,Z897⟩,⟨Z1584,Z5386,Z1584,Z1584⟩,⟨Z2613,Z6242,Z2613,Z2613⟩,⟨Z3642,Z6976,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,Z7023,(R u1 Z18 1)⟩,⟨(R Z967 u84 84),(R Z4548 u102 102),Z7758,(R Z967 u84 84)⟩,⟨Z1634,(R Z5431 u100 100),Z1634,Z1634⟩,⟨Z2652,Z6358,Z2652,Z2652⟩⟩,⟨⟨Z267,Z3881,Z7275,Z267⟩,⟨Z1109,Z4946,Z1109,Z1109⟩,⟨Z1874,Z5564,Z1874,Z1874⟩,⟨(R u127 Z2869 127),(R Z6733 u80 80),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z493,Z4236,(R Z7446 u80 80),Z493⟩,⟨(R (R Z1310 u30 30) u58 58),Z5202,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2220,(R Z5698 u100 100),Z2220,Z2220⟩,⟨(R u126 Z3207 126),Z6814,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4400,Z7591,(R u7 Z713 7)⟩,⟨(R u76 Z1439 76),Z5322,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u112 Z2434 112),Z6014,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3471,Z6898,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,(R Z7071 u80 80),(R u65 Z34 65)⟩,⟨(R u20 Z984 20),Z4602,Z7812,(R u20 Z984 20)⟩,⟨(R u65 Z1695 65),(R Z5452 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u20 Z2676 20),Z6490,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u7 Z317 7),Z4067,Z7310,(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),Z4970,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),(R Z5603 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),Z6754,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4268 u100 100),Z7495,(R u76 Z582 76)⟩,⟨Z1349,Z5231,Z1349,Z1349⟩,⟨Z2245,(R Z5738 u102 102),Z2245,Z2245⟩,⟨Z3321,Z6835,Z3321,Z3321⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z4434,Z7616,(R (R Z780 u12 12) u48 48)⟩,⟨Z1490,Z5346,Z1490,Z1490⟩,⟨(R u121 Z2538 121),(R Z6110 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3530,Z6926,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3786,Z7148,(R u65 Z66 65)⟩,⟨Z1044,Z4679,Z1044,Z1044⟩,⟨(R (R Z1760 u100 100) u102 102),Z5486,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6602,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),Z4104,Z7337,(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),(R Z4997 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2121 121),Z5628,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6775,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z628,Z4308,Z7516,Z628⟩,⟨Z1377,(R Z5256 u100 100),Z1377,Z1377⟩,⟨Z2295,Z5791,Z2295,Z2295⟩,⟨Z3376,Z6854,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4470 u100 100) u102 102),Z7667,(R u65 Z853 65)⟩,⟨Z1547,(R Z5368 u102 102),Z1547,Z1547⟩,⟨(R (R Z2586 u54 54) u58 58),Z6186,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3591,Z6949,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3835,Z7202,(R u20 Z160 20)⟩,⟨Z1077,Z4922,Z1077,Z1077⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5523 u100 100),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u126 Z2816 126),Z6714,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4206 u100 100),Z7375,(R Z461 u12 12)⟩,⟨(R u57 Z1239 57),Z5027,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2183,(R Z5666 u100 100),Z2183,Z2183⟩,⟨(R u121 Z3059 121),Z6795,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4356,Z7551,(R (R Z675 u30 30) u46 46)⟩,⟨(R u20 Z1399 20),Z5283,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R Z2346 u125 125),Z5858,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3427,Z6880,Z3427,Z3427⟩⟩,⟨⟨Z909,(R Z4506 u100 100),Z7716,Z909⟩,⟨Z1590,Z5393,Z1590,Z1590⟩,⟨Z2623,Z6262,Z2623,Z2623⟩,⟨Z3649,Z6985,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,Z7055,(R u65 Z22 65)⟩,⟨(R u20 Z972 20),Z4559,Z7776,(R u20 Z972 20)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5435,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2660,Z6386,Z2660,Z2660⟩⟩,⟨⟨Z271,Z3918,(R Z7294 u80 80),Z271⟩,⟨Z1115,Z4952,Z1115,Z1115⟩,⟨Z1893,(R (R Z5587 u100 100) u102 102),Z1893,Z1893⟩,⟨(R u120 (R u104 Z2910 104) 120),Z6740,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩⟩,⟨⟨Z519,Z4247,(R Z7454 u80 80),Z519⟩,⟨Z1316,Z5209,Z1316,Z1316⟩,⟨Z2230,(R Z5709 u102 102),Z2230,Z2230⟩,⟨(R u127 Z3254 127),Z6818,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u7 Z720 7),Z4408,Z7596,(R u7 Z720 7)⟩,⟨Z1464,(R Z5328 u100 100),Z1464,Z1464⟩,⟨(R u127 Z2446 127),Z6030,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3501,Z6903,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3754,(R Z7075 u80 80),(R u1 Z38 1)⟩,⟨(R u20 Z988 20),Z4614,Z7816,(R u20 Z988 20)⟩,⟨(R u65 Z1703 65),Z5465,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u20 Z2686 20),Z6522,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4074 u100 100),Z7316,(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R Z4979 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),Z5609,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2952 121),Z6760,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z592 76),Z4280,Z7501,(R u76 Z592 76)⟩,⟨Z1363,Z5238,Z1363,Z1363⟩,⟨(R (R Z2267 u12 12) u48 48),Z5753,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3328,Z6840,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z814 1),Z4439,Z7622,(R u1 Z814 1)⟩,⟨(R Z1498 u125 125),(R (R Z5352 u100 100) u102 102),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 Z2547 121),Z6130,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3550,(R Z6932 u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3801,Z7155,(R u65 Z70 65)⟩,⟨Z1051,Z4687,Z1051,Z1051⟩,⟨(R (R Z1764 u100 100) u102 102),Z5499,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2758,Z6622,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z421 65),Z4115,Z7351,(R u65 Z421 65)⟩,⟨Z1182,(R Z5003 u102 102),Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z5643,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),(R Z6781 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z641,Z4320,Z7524,Z641⟩,⟨Z1384,(R Z5264 u102 102),Z1384,Z1384⟩,⟨(R (R Z2319 u46 46) u61 61),Z5803,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3384,Z6860,Z3384,Z3384⟩⟩,⟨⟨Z864,(R Z4476 u100 100),Z7690,Z864⟩,⟨Z1556,Z5374,Z1556,Z1556⟩,⟨Z2598,Z6202,Z2598,Z2598⟩,⟨Z3596,Z6957,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3841,Z7217,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1097 u30 30),Z4928,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1822,(R Z5528 u100 100),Z1822,Z1822⟩,⟨(R Z2848 u56 56),Z6718,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u76 Z470 76),Z4214,Z7386,(R u76 Z470 76)⟩,⟨(R u121 Z1265 121),Z5045,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2188,(R Z5672 u100 100),Z2188,Z2188⟩,⟨(R u64 Z3089 64),Z6799,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z684,Z4371,Z7569,Z684⟩,⟨Z1407,Z5298,Z1407,Z1407⟩,⟨(R u126 Z2384 126),Z5962,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3443,Z6885,Z3443,Z3443⟩⟩,⟨⟨(R Z913 u84 84),(R Z4524 u102 102),Z7734,(R Z913 u84 84)⟩,⟨(R u127 Z1595 127),Z5406,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2632,(R Z6298 u80 80),Z2632,Z2632⟩,⟨Z3658,Z6992,Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3671,Z7007,(R u1 Z7 1)⟩,⟨(R u20 Z922 20),(R Z4535 u102 102),Z7746,(R u20 Z922 20)⟩,⟨Z1612,(R Z5419 u100 100),Z1612,Z1612⟩,⟨Z2642,(R Z6318 u80 80),Z2642,Z2642⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3861,Z7232,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4937,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1833,Z5545,Z1833,Z1833⟩,⟨(R u127 (R u120 Z2853 120) 127),Z6723,(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨(R u76 Z481 76),Z4222,(R Z7415 u80 80),(R u76 Z481 76)⟩,⟨(R u121 Z1276 121),Z5194,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,(R Z5681 u100 100),Z2198,Z2198⟩,⟨(R Z3118 u128 128),Z6806,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R Z701 u80 80),(R Z4380 u102 102),Z7582,(R Z701 u80 80)⟩,⟨Z1424,Z5314,Z1424,Z1424⟩,⟨(R Z2423 u48 48),Z5982,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3452,Z6890,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3729,Z7060,(R u65 Z27 65)⟩,⟨(R u20 Z977 20),Z4574,Z7792,(R u20 Z977 20)⟩,⟨(R u1 Z1663 1),(R (R Z5443 u100 100) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,Z6418,Z2665,Z2665⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4055,(R Z7300 u80 80),(R (R Z297 u72 72) u102 102)⟩,⟨Z1124,Z4957,Z1124,Z1124⟩,⟨(R Z1923 u103 103),(R Z5593 u100 100),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6747,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨(R u76 Z529 76),Z4259,(R Z7472 u80 80),(R u76 Z529 76)⟩,⟨Z1331,Z5218,Z1331,Z1331⟩,⟨Z2237,(R Z5719 u102 102),Z2237,Z2237⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6825,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4423 u100 100),Z7606,(R u71 Z745 71)⟩,⟨Z1474,Z5336,Z1474,Z1474⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z6054,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3515,Z6919,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3775,Z7100,(R u1 Z43 1)⟩,⟨(R u20 Z996 20),Z4631,Z7827,(R u20 Z996 20)⟩,⟨Z1724,Z5473,Z1724,Z1724⟩,⟨(R (R Z2716 u84 84) u100 100),Z6542,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z337 7),Z4083,Z7323,(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),Z4987,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),Z5617,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2961 121),Z6766,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4296,Z7506,(R (R u76 Z598 76) u80 80)⟩,⟨Z1369,(R (R Z5247 u100 100) u102 102),Z1369,Z1369⟩,⟨(R u112 Z2274 112),Z5764,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3352,Z6846,Z3352,Z3352⟩⟩,⟨⟨Z833,Z4452,Z7637,Z833⟩,⟨(R u126 Z1536 126),(R Z5358 u100 100),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2560,Z6154,Z2560,Z2560⟩,⟨Z3569,(R Z6938 u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3809,Z7179,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1067,Z4703,Z1067,Z1067⟩,⟨Z1773,Z5511,Z1773,Z1773⟩,⟨(R Z2770 u125 125),Z6650,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z430 65),Z4195,Z7358,(R u65 Z430 65)⟩,⟨(R Z1206 u56 56),Z5015,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5655 u100 100) u102 102),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),(R Z6786 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z650,Z4330,Z7539,Z650⟩,⟨Z1391,Z5272,Z1391,Z1391⟩,⟨Z2330,Z5823,Z2330,Z2330⟩,⟨Z3408,Z6866,Z3408,Z3408⟩⟩,⟨⟨(R u20 Z879 20),(R Z4490 u100 100),Z7703,(R u20 Z879 20)⟩,⟨Z1581,Z5382,Z1581,Z1581⟩,⟨Z2610,Z6230,Z2610,Z2610⟩,⟨Z3613,Z6965,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3677,Z7016,(R u1 Z14 1)⟩,⟨Z958,(R Z4545 u102 102),Z7751,Z958⟩,⟨Z1623,Z5425,Z1623,Z1623⟩,⟨Z2647,(R Z6342 u80 80),Z2647,Z2647⟩⟩,⟨⟨Z263,Z3866,Z7245,Z263⟩,⟨Z1106,Z4942,Z1106,Z1106⟩,⟨Z1842,Z5554,Z1842,Z1842⟩,⟨(R u127 (R u120 Z2860 120) 127),Z6729,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨Z485,Z4231,(R Z7437 u80 80),Z485⟩,⟨Z1282,Z5198,Z1282,Z1282⟩,⟨Z2210,(R Z5693 u100 100),Z2210,Z2210⟩,⟨(R u126 Z3204 126),Z6810,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z705,Z4391,Z7588,Z705⟩,⟨(R u76 Z1432 76),Z5318,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u127 (R u112 Z2430 112) 127),Z5998,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3458,Z6894,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,(R Z7068 u80 80),(R u65 Z31 65)⟩,⟨(R u20 Z981 20),Z4584,Z7801,(R u20 Z981 20)⟩,⟨(R u65 Z1689 65),(R Z5448 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u20 Z2670 20),Z6446,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u7 Z312 7),Z4062,Z7307,(R u7 Z312 7)⟩,⟨Z1128,Z4964,Z1128,Z1128⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5599 u102 102),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2941 57),Z6751,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z576 76),Z4264,Z7491,(R u76 Z576 76)⟩,⟨Z1339,Z5226,Z1339,Z1339⟩,⟨Z2241,(R Z5726 u102 102),Z2241,Z2241⟩,⟨Z3317,Z6831,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z751 71),Z4430,Z7612,(R u71 Z751 71)⟩,⟨Z1484,Z5342,Z1484,Z1484⟩,⟨(R u57 Z2518 57),Z6086,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3525,Z6923,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3782,Z7130,(R u65 Z63 65)⟩,⟨Z1032,Z4643,Z7831,Z1032⟩,⟨Z1746,Z5479,Z1746,Z1746⟩,⟨(R (R Z2740 u54 54) u61 61),Z6562,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z387,Z4099,Z7330,Z387⟩,⟨(R u71 Z1167 71),(R Z4993 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),Z5623,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6770,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z620,Z4300,Z7513,Z620⟩,⟨Z1374,(R Z5252 u100 100),Z1374,Z1374⟩,⟨(R u112 (R u76 Z2281 76) 112),Z5781,(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,⟨Z3372,Z6850,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z847 65),Z4462,Z7646,(R u65 Z847 65)⟩,⟨(R u126 Z1544 126),(R Z5364 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6174 u80 80),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3575,(R Z6944 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3825,(R Z7191 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1074,Z4715,Z1074,Z1074⟩,⟨Z1791,Z5519,Z1791,Z1791⟩,⟨(R u126 Z2807 126),Z6702,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z446,Z4202,Z7364,Z446⟩,⟨(R u120 Z1223 120),Z5021,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2171,(R (R Z5661 u100 100) u102 102),Z2171,Z2171⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z6791 u80 80),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z654,Z4347,Z7548,Z654⟩,⟨Z1395,Z5279,Z1395,Z1395⟩,⟨(R Z2342 u125 125),Z5830,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3422,Z6872,Z3422,Z3422⟩⟩,⟨⟨Z899,(R Z4498 u100 100),Z7712,Z899⟩,⟨(R u127 Z1586 127),Z5388,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2618,Z6246,Z2618,Z2618⟩,⟨Z3644,Z6978,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3712,Z7025,(R u65 Z19 65)⟩,⟨(R Z968 u84 84),Z4554,Z7768,(R Z968 u84 84)⟩,⟨Z1637,(R Z5432 u102 102),Z1637,Z1637⟩,⟨Z2655,Z6362,Z2655,Z2655⟩⟩,⟨⟨Z268,Z3887,Z7276,Z268⟩,⟨Z1112,Z4947,Z1112,Z1112⟩,⟨Z1876,Z5575,Z1876,Z1876⟩,⟨(R u120 Z2905 120),Z6734,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R Z514 u12 12),Z4239,(R Z7447 u80 80),(R Z514 u12 12)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5203,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2222,(R Z5700 u100 100),Z2222,Z2222⟩,⟨(R u126 Z3208 126),Z6815,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4403,Z7593,(R u7 Z714 7)⟩,⟨(R Z1442 u84 84),Z5323,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u127 (R u112 Z2437 112) 127),Z6018,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,⟨Z3472,Z6899,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z35,Z3750,(R Z7072 u80 80),Z35⟩,⟨(R u20 Z985 20),Z4603,Z7813,(R u20 Z985 20)⟩,⟨(R u65 Z1698 65),(R Z5454 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2680,Z6494,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z324 71),Z4068,Z7311,(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),Z4971,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),(R Z5604 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6755,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4271 u102 102),Z7497,(R u76 Z586 76)⟩,⟨Z1355,Z5233,Z1355,Z1355⟩,⟨Z2250,(R Z5741 u102 102),Z2250,Z2250⟩,⟨Z3323,Z6836,Z3323,Z3323⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z4435,Z7617,(R (R Z783 u12 12) u48 48)⟩,⟨(R Z1495 u125 125),Z5347,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 Z2541 121),Z6114,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3531,Z6928,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3787,Z7149,(R u65 Z67 65)⟩,⟨Z1046,Z4680,Z1046,Z1046⟩,⟨(R (R Z1761 u100 100) u102 102),Z5494,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2745 u61 61),Z6606,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z410,Z4105,Z7346,Z410⟩,⟨(R u71 Z1174 71),(R Z4998 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2123 121),Z5630,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3018,Z6777,Z3018,Z3018⟩⟩,⟨⟨Z629,Z4316,Z7518,Z629⟩,⟨Z1378,(R Z5258 u102 102),Z1378,Z1378⟩,⟨Z2310,Z5792,Z2310,Z2310⟩,⟨Z3378,Z6856,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4472 u100 100) u102 102),Z7672,(R u65 Z854 65)⟩,⟨Z1553,(R Z5369 u102 102),Z1553,Z1553⟩,⟨Z2589,Z6190,Z2589,Z2589⟩,⟨Z3593,Z6950,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3837,Z7203,(R Z163 u12 12)⟩,⟨Z1079,(R Z4925 u100 100),Z1079,Z1079⟩,⟨(R Z1817 u103 103),(R Z5524 u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2825,Z6715,Z2825,Z2825⟩⟩,⟨⟨(R Z462 u12 12),(R Z4208 u100 100),Z7377,(R Z462 u12 12)⟩,⟨(R u57 Z1242 57),Z5031,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2185,(R Z5667 u100 100),Z2185,Z2185⟩,⟨(R u121 Z3060 121),Z6796,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4362,Z7562,(R (R Z677 u30 30) u46 46)⟩,⟨Z1401,Z5287,Z1401,Z1401⟩,⟨(R Z2347 u125 125),Z5864,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3428,Z6881,Z3428,Z3428⟩⟩,⟨⟨Z910,(R Z4507 u100 100),Z7717,Z910⟩,⟨Z1591,Z5395,Z1591,Z1591⟩,⟨Z2625,Z6278,Z2625,Z2625⟩,⟨Z3651,Z6986,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,Z7056,(R u65 Z23 65)⟩,⟨(R u20 Z973 20),Z4566,Z7778,(R u20 Z973 20)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5437,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2661,Z6394,Z2661,Z2661⟩⟩,⟨⟨Z290,(R Z3931 u102 102),(R Z7295 u80 80),Z290⟩,⟨Z1116,Z4953,Z1116,Z1116⟩,⟨Z1894,(R Z5588 u100 100),Z1894,Z1894⟩,⟨(R u120 Z2911 120),Z6741,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u76 Z520 76),Z4248,(R Z7461 u80 80),(R u76 Z520 76)⟩,⟨Z1322,(R Z5210 u100 100),Z1322,Z1322⟩,⟨Z2232,(R Z5711 u102 102),Z2232,Z2232⟩,⟨(R u127 Z3256 127),Z6819,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u7 Z722 7),Z4414,Z7598,(R u7 Z722 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5329 u102 102),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u112 Z2481 112),Z6038,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3503,Z6905,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R Z7076 u80 80),(R u1 Z39 1)⟩,⟨(R u20 Z989 20),Z4615,Z7819,(R u20 Z989 20)⟩,⟨(R u65 Z1704 65),Z5467,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 Z2693 120),Z6526,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4076 u100 100),Z7318,(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),(R Z4980 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,Z5611,Z2083,Z2083⟩,⟨(R u121 Z2953 121),Z6761,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4283,Z7502,(R (R u76 Z593 76) u80 80)⟩,⟨Z1364,Z5239,Z1364,Z1364⟩,⟨(R (R Z2268 u12 12) u48 48),Z5755,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨Z3337,Z6841,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z817 1),Z4440,Z7628,(R u1 Z817 1)⟩,⟨(R Z1499 u125 125),(R Z5353 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2548 121),Z6134,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3563,(R Z6933 u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3803,Z7156,(R u65 Z71 65)⟩,⟨Z1053,Z4688,Z1053,Z1053⟩,⟨Z1765,Z5501,Z1765,Z1765⟩,⟨Z2761,Z6626,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z422 65),Z4116,Z7353,(R u65 Z422 65)⟩,⟨(R u20 Z1183 20),(R Z5007 u102 102),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2131,Z5645,Z2131,Z2131⟩,⟨(R u57 Z3032 57),(R Z6782 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z644,(R Z4322 u100 100),Z7525,Z644⟩,⟨Z1386,(R Z5266 u102 102),Z1386,Z1386⟩,⟨(R (R Z2320 u46 46) u61 61),Z5805,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3385,Z6861,Z3385,Z3385⟩⟩,⟨⟨(R u20 Z865 20),(R Z4478 u100 100),Z7691,(R u20 Z865 20)⟩,⟨Z1558,Z5376,Z1558,Z1558⟩,⟨Z2602,Z6206,Z2602,Z2602⟩,⟨Z3606,Z6961,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3854,Z7218,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4929,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1826,(R Z5530 u100 100),Z1826,Z1826⟩,⟨(R (R Z2849 u56 56) u63 63),Z6719,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨Z476,Z4215,Z7387,Z476⟩,⟨(R u121 Z1268 121),Z5047,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,(R Z5674 u100 100),Z2189,Z2189⟩,⟨(R u64 Z3090 64),Z6800,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z686,Z4372,Z7572,Z686⟩,⟨(R u20 Z1409 20),Z5301,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z5966,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3445,(R Z6886 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R Z914 u84 84),(R Z4530 u102 102),Z7741,(R Z914 u84 84)⟩,⟨(R u127 Z1597 127),Z5408,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2634,(R Z6302 u80 80),Z2634,Z2634⟩,⟨Z3661,Z6995,Z3661,Z3661⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40370 ok40370)
