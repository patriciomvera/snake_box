import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s34201 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 7231979448788838760480) (lf 57349)) (node (lf 1318945) (lf 8412490002516081475612) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 9371972912422530613306) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332689952801) (lf 7305766411889671651336) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 79174032212100) (lf 3506547) (lf 7305793452179133595690) (lf 79174032212100)) (node (lf 22542605918217) (lf 1026915279751708712) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385855918090) (lf 1144040757645852736) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16644882660) (lf 7305631306099873546252) (lf 16644882660) (lf 16644882660))) (node (node (lf 5436088337) (lf 94562295316491) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 128650377510952) (lf 12819226791) (lf 12819226791)) (node (lf 8265082710607389065360) (lf 9372062999808240975958) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121147479) (lf 7010501419716539875348) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972860937) (lf 136348770959424) (lf 5972860937) (lf 5972860937)) (node (lf 34638576115755) (lf 918844280247222324) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973401673) (lf 7305586267904576503816) (lf 5973401673) (lf 5973401673)) (node (lf 3162391) (lf 7674638250666331865110) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204359) (lf 3178833) (lf 7453232293481722200100) (lf 1204359)) (node (lf 123156108132496) (lf 9371783744745506291740) (lf 123156108132496) (lf 123156108132496)) (node (lf 47833655337027) (lf 109958679560256) (lf 47833655337027) (lf 47833655337027)) (node (lf 15772459235) (lf 909801897425715208) (lf 15772459235) (lf 15772459235))) (node (node (lf 42333143965709) (lf 85770967089180) (lf 936845485422542896) (lf 42333143965709)) (node (lf 58827831861283) (lf 918836583665713192) (lf 58827831861283) (lf 58827831861283)) (node (lf 1495239061920104516) (lf 9150548940839411433544) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 130857655943338) (lf 792710506137124876) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1812127763) (lf 9060220980) (lf 1812127763) (lf 1812127763)) (node (lf 11879694480) (lf 918828887084367916) (lf 11879694480) (lf 11879694480)) (node (lf 14430134467) (lf 8634112179761805312100) (lf 14430134467) (lf 14430134467)) (node (lf 16712122552) (lf 792714904183635988) (lf 16712122552) (lf 16712122552))) (node (node (lf 85232590831888008332066826) (lf 1144030862041055243) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956079) (lf 119854284357684) (lf 69823350956079) (lf 69823350956079)) (node (lf 1558297154224275482) (lf 6493974564656153624584) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3490077) (lf 1071939182068957206) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3440987) (lf 7231979450987862016036) (lf 2483134469)) (node (lf 1351717) (lf 7822338307344378200092) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 116555749425216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369789605) (lf 7305577262904345001996) (lf 15369789605) (lf 15369789605))) (node (node (lf 7527046286980775231620) (lf 1116978478823964700) (lf 882809986475393086) (lf 7527046286980775231620)) (node (lf 24741897609229) (lf 136347495432232) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 1053952271484534856) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994831) (lf 6051207677487115059220) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5704491029) (lf 963872580610506763) (lf 5704491029) (lf 5704491029)) (node (lf 12819308723) (lf 918828889500385324) (lf 12819308723) (lf 12819308723)) (node (lf 117112082825364) (lf 6051162634893771505672) (lf 117112082825364) (lf 117112082825364)) (node (lf 991345) (lf 8191291198819703324692) (lf 991345) (lf 991345))) (node (node (lf 88521223397525) (lf 1117015861950873696) (lf 88521223397525) (lf 88521223397525)) (node (lf 35737953509409) (lf 918836583665762362) (lf 35737953509409) (lf 35737953509409)) (node (lf 53332690001951) (lf 738665111585325064) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260715) (lf 7453250302382673575962) (lf 3260715) (lf 3260715)))) (node (node (node (lf 73735) (lf 3408231) (lf 7674638259462424887334) (lf 73735)) (node (lf 125355869642884) (lf 8634085118581622439964) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912455614661) (lf 1117012562409111616) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911015) (lf 6493947545257412608012) (lf 16040911015) (lf 16040911015))) (node (node (lf 1302663) (lf 117653515862027) (lf 999907975236354118) (lf 1302663)) (node (lf 3288719399) (lf 981902372551442472) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395977) (lf 1008922872280514644) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657386792661942320) (lf 7305604288900155785236) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14429642899) (lf 117657073008704) (lf 14429642899) (lf 14429642899)) (node (lf 1107989974287270038) (lf 1144008871808729132) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 122609976533143) (lf 7231790284410349322248) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178761) (lf 720658409657204758) (lf 3178761) (lf 3178761))) (node (node (lf 4228112411) (lf 837755296490520604) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 8412634134196832010298) (lf 1613893) (lf 1613893)) (node (lf 140202833862863) (lf 8781415865796572561416) (lf 140202833862863) (lf 140202833862863)) (node (lf 3506485) (lf 6493992592248802672672) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548869) (lf 3293511) (lf 7674737335355692335136) (lf 548869)) (node (lf 4362346525) (lf 1008892084880834588) (lf 4362346525) (lf 4362346525)) (node (lf 125907571875973) (lf 9371999934020294885434) (lf 125907571875973) (lf 125907571875973)) (node (lf 6510223393) (lf 7305793433487435923464) (lf 6510223393) (lf 6510223393))) (node (node (lf 109960827576454) (lf 3408249) (lf 7231952435987167510576) (lf 109960827576454)) (node (lf 31339370061861) (lf 1116987273641295912) (lf 31339370061861) (lf 31339370061861)) (node (lf 129206375243971) (lf 136347495825472) (lf 129206375243971) (lf 129206375243971)) (node (lf 1925227) (lf 7010501415318493364236) (lf 1925227) (lf 1925227))) (node (node (lf 11879456909) (lf 963864887317676076) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 837764092583641132) (lf 1450033) (lf 1450033)) (node (lf 1008921229187940496) (lf 1026940569324912730) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16712130791) (lf 738671708655091732) (lf 16712130791) (lf 16712130791))) (node (node (lf 5973155873) (lf 963880280480464968) (lf 5973155873) (lf 5973155873)) (node (lf 1414162721943142426) (lf 112157702848564) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510288981) (lf 8191029983444245594120) (lf 6510288981) (lf 6510288981)) (node (lf 3326231) (lf 828744800714293270) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335435) (lf 3342673) (lf 765702102512386084) (lf 1335435)) (node (lf 2885984291) (lf 981870486714056732) (lf 2885984291) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 981896874993221696) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007363) (lf 999873890375893000) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000833945388945089052676) (lf 837755301658050588) (lf 7305766438277950718008) (lf 81000833945388945089052676)) (node (lf 129204361732267) (lf 1053944574500093992) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724033677) (lf 8634058121173113978952) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856929895) (lf 855760900920426508) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161191059) (lf 116557561364532) (lf 14161191059) (lf 14161191059)) (node (lf 3557187619) (lf 1008900880973955116) (lf 3557187619) (lf 3557187619)) (node (lf 8043744303020015894674) (lf 9371999957110039068772) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140204310388959) (lf 7231979442191768993812) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 8043492070650799079562) (lf 1026938371845161046) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325087) (lf 1117015860944044084) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066955) (lf 7305631303900850290696) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162407) (lf 6789122479731647971354) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3211615) (lf 7305793448880598712356) (lf 9463472261)) (node (lf 55528357437477) (lf 8486457122796149047324) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453701) (lf 1008923970718318656) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 8191020978444014092300) (lf 1892455) (lf 1892455))) (node (node (lf 385031) (lf 9060122664) (lf 999903577189843006) (lf 385031)) (node (lf 1351106279510458380) (lf 963880277192015912) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449862223) (lf 1144024264971518024) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452495) (lf 7010438369321756573716) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117108525670547) (lf 1116994971498381370) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819308695) (lf 8412679162496524402732) (lf 12819308695) (lf 12819308695)) (node (lf 52232775720983) (lf 7305541231908302716936) (lf 52232775720983) (lf 52232775720983)) (node (lf 925761) (lf 5903651740395191353366) (lf 925761) (lf 925761))) (node (node (lf 10537361549) (lf 126451354222603) (lf 10537361549) (lf 10537361549)) (node (lf 5033730115) (lf 1008908577555349562) (lf 5033730115) (lf 5033730115)) (node (lf 105784551419033653416149022) (lf 7231871349203642138632) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3457325) (lf 7453277323980437848090) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122439) (lf 3539307) (lf 7305793449980110340134) (lf 1122439)) (node (lf 10846892702916925472774) (lf 9371972895929856196636) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13490512009) (lf 1053965465221333056) (lf 13490512009) (lf 13490512009)) (node (lf 131407143526599) (lf 7305604284502109274124) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695903) (lf 126452897726504) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 1008926169741606952) (lf 4228243499) (lf 4228243499)) (node (lf 101553310987325458780586000) (lf 1144030862041284692) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811091) (lf 6125039689778361270292) (lf 811091) (lf 811091))) (node (node (lf 1543675913) (lf 123151745286155) (lf 1543675913) (lf 1543675913)) (node (lf 35737953542185) (lf 1144016568389681204) (lf 35737953542185) (lf 35737953542185)) (node (lf 999917328870719638) (lf 666607517547266056) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3326217) (lf 6272631657866327261206) (lf 3326217) (lf 3326217))) (node (node (lf 6375858207) (lf 963856087935942684) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 954865383100809274) (lf 55531042054213) (lf 55531042054213)) (node (lf 140202699579599) (lf 7305703361494888349704) (lf 140202699579599) (lf 140202699579599)) (node (lf 3440955) (lf 8191093047033168429088) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 286739) (lf 3162443) (lf 8191264183819008819232) (lf 286739)) (node (lf 6510092321) (lf 1116978477548339228) (lf 6510092321) (lf 6510092321)) (node (lf 125908377182341) (lf 918844280247222336) (lf 125908377182341) (lf 125908377182341)) (node (lf 123709957996704) (lf 8191237149027105013768) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 221195) (lf 3219847) (lf 7305793455477668479024) (lf 221195)) (node (lf 10920724719606218145828) (lf 116553870114856) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8634004080183119200394) (lf 9150503904843137646664) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1630363545429098538) (lf 747674509863337996) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14026940553) (lf 1053936879865249836) (lf 14026940553) (lf 14026940553)) (node (lf 62126769446953) (lf 963864884029063212) (lf 62126769446953) (lf 62126769446953)) (node (lf 6107619411) (lf 9372063002007264231514) (lf 6107619411) (lf 6107619411)) (node (lf 17114783959) (lf 747678907909849108) (lf 17114783959) (lf 17114783959))) (node (node (lf 1269787) (lf 1026932874287022156) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 1035944469373550644) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526963769417) (lf 6493947543058389352456) (lf 66526963769417) (lf 66526963769417)) (node (lf 3522841) (lf 7674728322658879438870) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597603) (lf 3473749) (lf 7305703376888051138596) (lf 1597603)) (node (lf 12013838499) (lf 1053928081825726492) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 1117004865827602496) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8634112179769926238370) (lf 5903624713299868942348) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 112711552868493) (lf 954848891969896476) (lf 882806687940509752) (lf 112711552868493)) (node (lf 6862972516324592599178) (lf 112155286831144) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713499443340) (lf 1008916275210747976) (lf 112713499443340) (lf 112713499443340)) (node (lf 69826572574799) (lf 7453376395475658784780) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12013756563) (lf 7516618763) (lf 12013756563) (lf 12013756563)) (node (lf 1466515) (lf 94565516705836) (lf 1466515) (lf 1466515)) (node (lf 1531272257522516036) (lf 1117019159479058534) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 140204243271870) (lf 7453367392674450538516) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 18143888236565) (lf 1144031962157006934) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114325167) (lf 1144039658134208564) (lf 17114325167) (lf 17114325167)) (node (lf 122060489244826) (lf 6125057697579801018376) (lf 122060489244826) (lf 122060489244826)) (node (lf 3309863) (lf 7453205266386399789082) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 891802892078989348) (lf 10000375941)) (node (lf 88255274378863047984037892) (lf 963856089681149980) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453641) (lf 117655261069376) (lf 44535120453641) (lf 44535120453641)) (node (lf 13208400242012121219142) (lf 6493929530858903093260) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1187979) (lf 9328656424) (lf 7674755369545411149892) (lf 1187979)) (node (lf 11611234469) (lf 954875276826345512) (lf 11611234469) (lf 11611234469)) (node (lf 16040730831) (lf 1026932872743518284) (lf 16040730831) (lf 16040730831)) (node (lf 1076488969238724782) (lf 675621313871790100) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 116558702747794) (lf 1144016569262653498) (lf 116558702747794) (lf 116558702747794)) (node (lf 16577405079) (lf 8412724198492798189612) (lf 16577405079) (lf 16577405079)) (node (lf 65427317907527) (lf 5534689829625983565832) (lf 65427317907527) (lf 65427317907527)) (node (lf 3227907) (lf 693636811892932630) (lf 3227907) (lf 3227907))) (node (node (lf 10537312397) (lf 136347495825419) (lf 10537312397) (lf 10537312397)) (node (lf 14161584323) (lf 102262098100282) (lf 14161584323) (lf 14161584323)) (node (lf 105785658223678075989245982) (lf 747672310840082440) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244337) (lf 7453340374375221149722) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122313) (lf 3260783) (lf 891803991590617126) (lf 1122313)) (node (lf 10847144907794593103878) (lf 837764092583575592) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027399305) (lf 1035953265466703936) (lf 14027399305) (lf 14027399305)) (node (lf 135805726941351) (lf 8191048000041778364428) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1140957193) (lf 9329049640) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 1026943867054456872) (lf 7449600047) (lf 7449600047)) (node (lf 114912858317001) (lf 1008923971792142422) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023651) (lf 7010483405318030360596) (lf 2023651) (lf 2023651))) (node (node (lf 3825475607) (lf 126450682822667) (lf 3825475607) (lf 3825475607)) (node (lf 66524279119913) (lf 117653516058676) (lf 66524279119913) (lf 66524279119913)) (node (lf 9076798001593970114710) (lf 5903633718300100444168) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293453) (lf 6494001593950499291158) (lf 3293453) (lf 3293453))) (node (node (lf 14966595743) (lf 1035913683047612444) (lf 14966595743) (lf 14966595743)) (node (lf 97926681079912863791333380) (lf 8265123232001670463546) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9371954918371161194654) (lf 8191147077034557440008) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3244351) (lf 765699903489130528) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1138821) (lf 3293515) (lf 1071944679627096096) (lf 1138821)) (node (lf 88521290514576) (lf 8043618171436002656284) (lf 88521290514576) (lf 88521290514576)) (node (lf 8412670170696942895236) (lf 1008916274136809536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6913040483) (lf 891787498916200456) (lf 6913040483) (lf 6913040483))) (node (node (lf 1269899) (lf 117656804573195) (lf 7674737344151785357360) (lf 1269899)) (node (lf 32438747504683) (lf 7516618792) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388921925) (lf 9150539933640156676168) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411765419) (lf 765688908372852748) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7674638256168252833928) (lf 1144008872412823596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318457409680) (lf 1144008871808237612) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698586323) (lf 9150639026026098540640) (lf 14698586323) (lf 14698586323)) (node (lf 2023639) (lf 7010555462912068419604) (lf 2023639) (lf 2023639))) (node (node (lf 50029725442067) (lf 116555749425163) (lf 50029725442067) (lf 50029725442067)) (node (lf 12483657884) (lf 1026938369496236084) (lf 12483657884) (lf 12483657884)) (node (lf 103972048137830297584173128) (lf 693629115311538184) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3293467) (lf 7674755344256643710998) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1409359877) (lf 3473751) (lf 8191147092427720228900) (lf 1409359877)) (node (lf 15235080355) (lf 7822320292945868685340) (lf 15235080355) (lf 15235080355)) (node (lf 127008023044291) (lf 1008922871206674496) (lf 127008023044291) (lf 127008023044291)) (node (lf 1603336999258325028) (lf 6493920523659648335884) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 6346382602072256233604) (lf 981870486713761803) (lf 999900278654959672) (lf 6346382602072256233604)) (node (lf 8633913991695749628042) (lf 123151745286184) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465223) (lf 9150611991234194735176) (lf 5436465223) (lf 5436465223)) (node (lf 110620845065368920025317422) (lf 8191264172823892541452) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1946329107) (lf 102263641604154) (lf 1946329107) (lf 1946329107)) (node (lf 1387139475112869908) (lf 7896107278036934131756) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 117112149942421) (lf 1144050653250650224) (lf 117112149942421) (lf 117112149942421)) (node (lf 1040505) (lf 891794095985967124) (lf 1040505) (lf 1040505))) (node (node (lf 1279039888305635348) (lf 1144034160575987723) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 35738356228129) (lf 136347495825460) (lf 35738356228129) (lf 35738356228129)) (node (lf 1826911) (lf 7231862342004387381256) (lf 1826911) (lf 1826911)) (node (lf 3522857) (lf 7453223280784909303834) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13221666949) (lf 3457381) (lf 1071946878650351652) (lf 13221666949)) (node (lf 125355869642914) (lf 9150566931048665137180) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933166948361) (lf 1026940568519524416) (lf 48933166948361) (lf 48933166948361)) (node (lf 15504007367) (lf 675616915825278988) (lf 15504007367) (lf 15504007367))) (node (node (lf 1695889) (lf 116557292929064) (lf 999906875724726340) (lf 1695889)) (node (lf 11611185293) (lf 112157702848552) (lf 11611185293) (lf 11611185293)) (node (lf 14966972615) (lf 9150548947436481200212) (lf 14966972615) (lf 14966972615)) (node (lf 7584211025) (lf 6125012668180596998164) (lf 7584211025) (lf 7584211025))) (node (node (lf 1237015) (lf 116553870213131) (lf 1237015) (lf 1237015)) (node (lf 12819161239) (lf 9371972904725949218860) (lf 12819161239) (lf 12819161239)) (node (lf 122609976631495) (lf 6124985639985762959368) (lf 122609976631495) (lf 122609976631495)) (node (lf 3350935) (lf 6789122477532624715798) (lf 3350935) (lf 3350935))) (node (node (lf 2214846487) (lf 1144050653854679160) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 7896107285733515526202) (lf 15235342531) (lf 15235342531)) (node (lf 123710025195679) (lf 7231889363602151653384) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375413) (lf 8191264180520473935898) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4899086345) (lf 3457393) (lf 7010555475006696325162) (lf 4899086345)) (node (lf 15503581351) (lf 954857684640038952) (lf 15503581351) (lf 15503581351)) (node (lf 50032947060803) (lf 1144039658134208576) (lf 50032947060803) (lf 50032947060803)) (node (lf 15504023753) (lf 6272613637970259607564) (lf 15504023753) (lf 15504023753))) (node (node (lf 2214731785) (lf 837764097751072812) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 1117018059967332392) (lf 16040468655) (lf 16040468655)) (node (lf 114912724066449) (lf 1035945569556414550) (lf 114912724066449) (lf 114912724066449)) (node (lf 1859763) (lf 720657310145576980) (lf 1859763) (lf 1859763))) (node (node (lf 5973155863) (lf 9329049664) (lf 5973155863) (lf 5973155863)) (node (lf 8120705081) (lf 128649974513716) (lf 8120705081) (lf 8120705081)) (node (lf 5973401685) (lf 6493929528659879837704) (lf 5973401685) (lf 5973401685)) (node (lf 3244303) (lf 6494019608349008805910) (lf 3244303) (lf 3244303))) (node (node (lf 12819095703) (lf 774704902110019612) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 8486511182484352008250) (lf 117111747289283) (lf 117111747289283)) (node (lf 1843297) (lf 7674674271766769500168) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 7674638256163890004000) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 855771896036704288) (lf 90117)) (node (lf 2214846493) (lf 837755296490618908) (lf 2214846493) (lf 2214846493)) (node (lf 112713432342661) (lf 8634112156672061128762) (lf 112713432342661) (lf 112713432342661)) (node (lf 6510338081) (lf 7674701293364533772296) (lf 6510338081) (lf 6510338081))) (node (node (lf 900799099506311300) (lf 3539315) (lf 7674728333653995716650) (lf 900799099506311300)) (node (lf 31339370061863) (lf 1035922479140667432) (lf 31339370061863) (lf 31339370061863)) (node (lf 99740291233317385788735498) (lf 128650377510976) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15436906696) (lf 7674566187574735667212) (lf 15436906696) (lf 15436906696))) (node (node (lf 5436219409) (lf 94567328645164) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 136347495825448) (lf 16040452263) (lf 16040452263)) (node (lf 941365585509941392) (lf 8412724223781565628506) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800679) (lf 7231862348601457147924) (lf 8523800679) (lf 8523800679))) (node (node (lf 5973155861) (lf 139647037456448) (lf 5973155861) (lf 5973155861)) (node (lf 34638576050203) (lf 109958679560244) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901719) (lf 7453160220494521352200) (lf 8120901719) (lf 8120901719)) (node (lf 3211543) (lf 792716003695263766) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335431) (lf 3211601) (lf 7674593222366639472676) (lf 1335431)) (node (lf 123156108116112) (lf 900805692213428252) (lf 123156108116112) (lf 123156108116112)) (node (lf 56630151028807) (lf 1117002666804314176) (lf 56630151028807) (lf 56630151028807)) (node (lf 15369789635) (lf 936823495189987336) (lf 15369789635) (lf 15369789635))) (node (node (lf 42333143932933) (lf 85765396856843) (lf 999895880608448560) (lf 42333143932933)) (node (lf 90067113590792198824411146) (lf 963872580610506792) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082885) (lf 9371909869724328706120) (lf 114912724082885) (lf 114912724082885)) (node (lf 129207784521898) (lf 8191147079233580695564) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10134659219) (lf 4295393291) (lf 10134659219) (lf 10134659219)) (node (lf 11879678096) (lf 954857684640202796) (lf 11879678096) (lf 11879678096)) (node (lf 14430134419) (lf 1035953266137808996) (lf 14430134419) (lf 14430134419)) (node (lf 2089087) (lf 8781442893991406600212) (lf 2089087) (lf 2089087))) (node (node (lf 85232590957989897410068490) (lf 981902375571374166) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732417495893935505438) (lf 1144034160575987764) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1558297154224209946) (lf 6789122469836043321352) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522845) (lf 6051252716781923729434) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3473755) (lf 7305766427282834440228) (lf 4630618117)) (node (lf 29139809902627) (lf 7896161312436369653788) (lf 29139809902627) (lf 29139809902627)) (node (lf 8486466157489772093574) (lf 1117009263874179136) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 125909316706469) (lf 7453151215494289850380) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 253969) (lf 1144000075715018763) (lf 7674737351848366751806) (lf 253969)) (node (lf 26941055082509) (lf 139646432968744) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 9150639012831959007304) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994799) (lf 6124994653782087483412) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3556941829) (lf 981886979388424203) (lf 3556941829) (lf 3556941829)) (node (lf 12416606375) (lf 7896161321232462676012) (lf 12416606375) (lf 12416606375)) (node (lf 14295793812) (lf 6272523563778688778248) (lf 14295793812) (lf 14295793812)) (node (lf 991329) (lf 8781587009179482718228) (lf 991329) (lf 991329))) (node (node (lf 88521223397517) (lf 1144037459110920203) (lf 88521223397517) (lf 88521223397517)) (node (lf 11806208975238511067168) (lf 954865381221597242) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 52232909938767) (lf 8781388844198808289288) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309867) (lf 765696604954247194) (lf 3309867) (lf 3309867)))) (node (node (node (lf 188423) (lf 3506535) (lf 792724799788285990) (lf 188423)) (node (lf 1368103) (lf 1008892085954936860) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 1144034160575987776) (lf 13490512069) (lf 13490512069)) (node (lf 16577781959) (lf 6789095450437302304780) (lf 16577781959) (lf 16577781959))) (node (node (lf 1433735) (lf 123154362794024) (lf 1071965570348023878) (lf 1433735)) (node (lf 4228259887) (lf 1008923970718318632) (lf 4228259887) (lf 4228259887)) (node (lf 62127843418185) (lf 9150593983432754987092) (lf 62127843418185) (lf 62127843418185)) (node (lf 974947) (lf 7674539170375017906196) (lf 974947) (lf 974947))) (node (node (lf 14429708439) (lf 119852807749643) (lf 14429708439) (lf 14429708439)) (node (lf 1107986675349635222) (lf 954865381221548084) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 135804653068439) (lf 7305577260705321746440) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211529) (lf 8191075027137100775446) (lf 3211529) (lf 3211529))) (node (node (lf 6375596059) (lf 85766202261532) (lf 6375596059) (lf 6375596059)) (node (lf 55531042021443) (lf 9371864826031473524794) (lf 55531042021443) (lf 55531042021443)) (node (lf 140202833862815) (lf 6789194527430081380360) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522869) (lf 7453223284083444187168) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 891800693055733792) (lf 155659)) (node (lf 6509830173) (lf 1026906483658752028) (lf 6509830173) (lf 6509830173)) (node (lf 125908377247941) (lf 1116994970223247418) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025113761) (lf 7453367386077380771848) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 109960827576452) (lf 3449251) (lf 7305739412282139934768) (lf 109960827576452)) (node (lf 26940786647049) (lf 1144008871808172072) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314784459) (lf 139646433361984) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076604459) (lf 7305649320498383061004) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14026940557) (lf 963864884028997643) (lf 14026940557) (lf 14026940557)) (node (lf 35737416605737) (lf 94562295382060) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728595) (lf 1035947768579670106) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 6494001592850987663380) (lf 16712130775) (lf 16712130775))) (node (node (lf 5973155849) (lf 1008916276754251848) (lf 5973155849) (lf 5973155849)) (node (lf 12819325099) (lf 1144026463994478644) (lf 12819325099) (lf 12819325099)) (node (lf 66526426865737) (lf 8781325793804024987656) (lf 66526426865737) (lf 66526426865737)) (node (lf 3408153) (lf 855766398478565398) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597579) (lf 3375445) (lf 6789194542823244169252) (lf 1597579)) (node (lf 2886000675) (lf 1008892084880932892) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 1008918473160097856) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007331) (lf 1071931485487562760) (lf 15504007331) (lf 15504007331))) (node (node (lf 81000834017446539126980612) (lf 837755296490422283) (lf 7674701319752812838968) (lf 81000834017446539126980612)) (node (lf 129204227498147) (lf 102262098051112) (lf 129204227498147) (lf 129204227498147)) (node (lf 114362968260804) (lf 981894677446475848) (lf 114362968260804) (lf 114362968260804)) (node (lf 69826572574827) (lf 7305793435686459179020) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10403111059) (lf 117656804573236) (lf 10403111059) (lf 10403111059)) (node (lf 3557187603) (lf 1026915279751872556) (lf 3557187603) (lf 3557187603)) (node (lf 1744981) (lf 1117018059967430756) (lf 1744981) (lf 1744981)) (node (lf 140204310388927) (lf 7305766418486741418004) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8043618172539944263818) (lf 117656804786262) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17114325179) (lf 1035953265466703924) (lf 17114325179) (lf 17114325179)) (node (lf 122610245066907) (lf 7674566185375712411656) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211559) (lf 7010483408616565243930) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3277151) (lf 7674728330355460833316) (lf 10000343173)) (node (lf 55528894308389) (lf 954848890426392604) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933166964805) (lf 1026938369496236096) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029808365607) (lf 8781316788803793485836) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 385055) (lf 102258474024971) (lf 7674737355146901635140) (lf 385055)) (node (lf 1351106279510409228) (lf 1008916274136809512) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027448523) (lf 954875278705459276) (lf 14027448523) (lf 14027448523)) (node (lf 140203773452463) (lf 7305586274501646270484) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108525670533) (lf 1144016568389681159) (lf 117108525670533) (lf 117108525670533)) (node (lf 16577454265) (lf 963864885774172204) (lf 16577454265) (lf 16577454265)) (node (lf 48934106488855) (lf 7453115184498247565320) (lf 48934106488855) (lf 48934106488855)) (node (lf 794689) (lf 6272586621870053474326) (lf 794689) (lf 794689))) (node (node (lf 88521223348365) (lf 128651921064042) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033746499) (lf 1026922976333267002) (lf 5033746499) (lf 5033746499)) (node (lf 105785658228184424664186910) (lf 7305658325498614562824) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3506477) (lf 792718202718519322) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1237127) (lf 3162479) (lf 7674728331454972461094) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 1116978477548830748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399365) (lf 123152819290176) (lf 14027399365) (lf 14027399365)) (node (lf 131407143526567) (lf 7453178237092054122508) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695919) (lf 126453166161960) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 1053962166686400552) (lf 7449468971) (lf 7449468971)) (node (lf 101553901283135817486237712) (lf 9372062998708729348180) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811059) (lf 6272613642368306118676) (lf 811059) (lf 811059))) (node (node (lf 3825393685) (lf 125353386082368) (lf 3825393685) (lf 3825393685)) (node (lf 4362543157) (lf 109955995140148) (lf 4362543157) (lf 4362543157)) (node (lf 1108007568553951382) (lf 8191020976244990836744) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3178765) (lf 6493992586751244533782) (lf 3178765) (lf 3178765))) (node (node (lf 10805829787) (lf 981870486713860124) (lf 10805829787) (lf 10805829787)) (node (lf 55531042086981) (lf 8412679170193105797178) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202699579551) (lf 7453277314084833198088) (lf 140202699579551) (lf 140202699579551)) (node (lf 3473723) (lf 6494001599448057430048) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548899) (lf 3195211) (lf 936836689329520672) (lf 548899)) (node (lf 87046201075363972919820304) (lf 1144000075715215388) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412670172896167502018) (lf 954873077803057216) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123709957996704) (lf 8781532959386884407304) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 352267) (lf 3416479) (lf 7453367408067613327408) (lf 352267)) (node (lf 10920724715757726105608) (lf 117653515960360) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8634058124478226456714) (lf 7896161336625625464904) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1630363545428901930) (lf 6789167508031340363788) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 11879587985) (lf 1053936880133685292) (lf 11879587985) (lf 11879587985)) (node (lf 91880723694654925561987088) (lf 1008900880973856812) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6107586627) (lf 1026943867859796064) (lf 6107586627) (lf 6107586627)) (node (lf 2089207) (lf 6494019607249497178132) (lf 2089207) (lf 2089207))) (node (node (lf 32437673631771) (lf 963886877550231636) (lf 32437673631771) (lf 32437673631771)) (node (lf 1532077) (lf 116555749425204) (lf 1532077) (lf 1532077)) (node (lf 6510288969) (lf 7305604282303086018568) (lf 6510288969) (lf 6510288969)) (node (lf 3195163) (lf 882787996242837526) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 7453277329477995986980) (lf 7158066364012550996100)) (node (lf 15235063971) (lf 85769423683612) (lf 15235063971) (lf 15235063971)) (node (lf 118210990497987) (lf 1144026463994478656) (lf 118210990497987) (lf 118210990497987)) (node (lf 1876069) (lf 6051198665889813790732) (lf 1876069) (lf 1876069))) (node (node (lf 112710479093893) (lf 954848892238331932) (lf 7674737348549831868472) (lf 112710479093893)) (node (lf 8633859947400709554314) (lf 116553870213160) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114362968211596) (lf 9150593976835685220424) (lf 114362968211596) (lf 114362968211596)) (node (lf 69826572574767) (lf 7674737324360576057356) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161240211) (lf 139647037456436) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 1116987273641459756) (lf 12550824099) (lf 12550824099)) (node (lf 1531272257522515988) (lf 1144040757645934694) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 140204243140798) (lf 7674728321559367811092) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 18143888236557) (lf 1144031961552699403) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114325151) (lf 126451354222644) (lf 17114325151) (lf 17114325151)) (node (lf 122060489179290) (lf 6272631650169745866760) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326247) (lf 7674566195271317061658) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 3375461) (lf 936838888352776228) (lf 11074117765)) (node (lf 125905692565667) (lf 8265123215508996046876) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964745) (lf 1117010363385823296) (lf 48933166964745) (lf 48933166964745)) (node (lf 13208400242012121219110) (lf 7231799293808627335180) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1187975) (lf 109960223064104) (lf 909834882774548548) (lf 1187975)) (node (lf 11611234445) (lf 963882476215304232) (lf 11611234445) (lf 11611234445)) (node (lf 13893198023) (lf 1117004865827897420) (lf 13893198023) (lf 13893198023)) (node (lf 1144045712696787118) (lf 8781325800401094754324) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 116558232961156) (lf 109955995140103) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819259559) (lf 1008900882047959084) (lf 12819259559) (lf 12819259559)) (node (lf 52232641372183) (lf 5682263782215928414216) (lf 52232641372183) (lf 52232641372183)) (node (lf 3252619) (lf 6051252714582900473878) (lf 3252619) (lf 3252619))) (node (node (lf 720662262378037388) (lf 136348770959472) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235326147) (lf 1116994970222854202) (lf 15235326147) (lf 15235326147)) (node (lf 123710025195735) (lf 8191102041038283653128) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260721) (lf 855768597501820954) (lf 3260721) (lf 3260721)))) (node (node (node (lf 2751537157) (lf 3285391) (lf 909818390100131878) (lf 2751537157)) (node (lf 11745419427) (lf 94562295316520) (lf 11745419427) (lf 11745419427)) (node (lf 936859236700815496) (lf 1053967664244621376) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407143297191) (lf 8781343810401557757964) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214731789) (lf 136348502523944) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 123152819290152) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573325) (lf 9150593984532266614870) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023635) (lf 7231844334202947633172) (lf 2023635) (lf 2023635))) (node (node (lf 5972959255) (lf 128651921014848) (lf 5972959255) (lf 5972959255)) (node (lf 8120639541) (lf 119852807749684) (lf 8120639541) (lf 8120639541)) (node (lf 53332287348821) (lf 6051207670890045292552) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326221) (lf 7674593214670058078230) (lf 3326221) (lf 3326221))) (node (node (lf 10671579287) (lf 85769423487004) (lf 10671579287) (lf 10671579287)) (node (lf 112713432342723) (lf 981886980865081402) (lf 112713432342723) (lf 112713432342723)) (node (lf 9371954918371161129118) (lf 8781442887394336833544) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3277119) (lf 7010555469509138186272) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 6494001601647080685604) (lf 1204357)) (node (lf 1008894837821505680) (lf 8264979100320919928860) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8412670172895966150788) (lf 1026930672914726976) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181475939) (lf 8191246156226359771144) (lf 7181475939) (lf 7181475939))) (node (node (lf 1400971) (lf 85764591550471) (lf 891809489148756016) (lf 1400971)) (node (lf 32438613270563) (lf 136347495333928) (lf 32438613270563) (lf 32438613270563)) (node (lf 44535388921869) (lf 9371900862525073948744) (lf 44535388921869) (lf 44535388921869)) (node (lf 129207851638955) (lf 7010555458514021908492) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1204243) (lf 1144008871808172043) (lf 1204243) (lf 1204243)) (node (lf 11879694508) (lf 8412553061706957799468) (lf 11879694508) (lf 11879694508)) (node (lf 14295916739) (lf 1117015860944175200) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 7305703368091958116372) (lf 2039929) (lf 2039929))) (node (node (lf 50031738724379) (lf 116557561593940) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 1144031961552699444) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 6051252706886319079432) (lf 1794139) (lf 1794139)) (node (lf 3326235) (lf 909809594007109654) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2483101701) (lf 3490135) (lf 7674674287159932289060) (lf 2483101701)) (node (lf 12013887651) (lf 7896107269240841109532) (lf 12013887651) (lf 12013887651)) (node (lf 127008023109831) (lf 1026937269984591936) (lf 127008023109831) (lf 127008023109831)) (node (lf 1603336999258325028) (lf 6789068428839538032652) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 7526974222789667537028) (lf 981870490002604060) (lf 1071957873766629432) (lf 7526974222789667537028)) (node (lf 1417261) (lf 125351036977192) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 8634112164368642523208) (lf 6376005711) (lf 6376005711)) (node (lf 110621361578709332299202606) (lf 936825694213242892) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3556941843) (lf 102258876825611) (lf 3556941843) (lf 3556941843)) (node (lf 11363446580124630417428) (lf 900814490990870572) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14295908548) (lf 5460866824533992112136) (lf 14295908548) (lf 14295908548)) (node (lf 1040497) (lf 7674755343157132083220) (lf 1040497) (lf 1040497))) (node (node (lf 1279039888305635340) (lf 1026943869403299936) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356162593) (lf 139646433361972) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690034775) (lf 7305649318299359805448) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162411) (lf 738675007189975066) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221798021) (lf 3506533) (lf 6789194543922755797030) (lf 13221798021)) (node (lf 1026915284114751620) (lf 9371927859933582409756) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852041) (lf 1035947767908483136) (lf 48933703852041) (lf 48933703852041)) (node (lf 15504007335) (lf 6051225687487578062860) (lf 15504007335) (lf 15504007335))) (node (node (lf 1302667) (lf 116553870016523) (lf 1071964470836396100) (lf 1302667)) (node (lf 792728653582860428) (lf 963886874261880872) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714439) (lf 9371909876321398472788) (lf 16040714439) (lf 16040714439)) (node (lf 7584210993) (lf 6272586620770541846548) (lf 7584210993) (lf 7584210993))) (node (node (lf 5838659603) (lf 116557561364544) (lf 5838659603) (lf 5838659603)) (node (lf 16577454231) (lf 1035922479812231212) (lf 16577454231) (lf 16577454231)) (node (lf 122609976631447) (lf 6493920521460625080328) (lf 122609976631447) (lf 122609976631447)) (node (lf 3482023) (lf 7010483406417541988374) (lf 3482023) (lf 3482023))) (node (node (lf 4228128799) (lf 1144050654123114616) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 8265042167208377647162) (lf 14161633475) (lf 14161633475)) (node (lf 123710025162959) (lf 7305676339897124077576) (lf 123710025162959) (lf 123710025162959)) (node (lf 3391797) (lf 936833390794637338) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4899282953) (lf 3482023) (lf 7453277332776530870314) (lf 4899282953)) (node (lf 1035923583015338118) (lf 963864884028997672) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979623499) (lf 1053968763756265536) (lf 58829979623499) (lf 58829979623499)) (node (lf 16711999689) (lf 6493974566855176880140) (lf 16711999689) (lf 16711999689))) (node (node (lf 3288473609) (lf 837764092583575563) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 1144039658134208552) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556881) (lf 9371999949413457674326) (lf 123709085556881) (lf 123709085556881)) (node (lf 1728691) (lf 6125057704176870785044) (lf 1728691) (lf 1728691))) (node (node (lf 2214764553) (lf 136347495432199) (lf 2214764553) (lf 2214764553)) (node (lf 8120639529) (lf 7516717108) (lf 8120639529) (lf 8120639529)) (node (lf 53332287348809) (lf 6789077433839769534472) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260687) (lf 765694405930991638) (lf 3260687) (lf 3260687))) (node (node (lf 14966579351) (lf 7822194192156302082076) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 1008908578629353530) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690018385) (lf 828737104132898824) (lf 53332690018385) (lf 53332690018385)) (node (lf 3547567) (lf 792721501253402656) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 7305793446681575456800) (lf 155653)) (node (lf 4362346527) (lf 85766202359836) (lf 4362346527) (lf 4362346527)) (node (lf 125908377215173) (lf 1035930176393625658) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332287299617) (lf 855758701897170952) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 900799099506311300) (lf 3252619) (lf 882798991359115306) (lf 900799099506311300)) (node (lf 26940786663433) (lf 1053936877918584872) (lf 26940786663433) (lf 26940786663433)) (node (lf 113813212455107) (lf 1117021358502264896) (lf 113813212455107) (lf 113813212455107)) (node (lf 16644882632) (lf 720652912099065868) (lf 16644882632) (lf 16644882632))) (node (node (lf 9731940489) (lf 900814492534374444) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 139646433361960) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322190992) (lf 1008926170815397978) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7986798679) (lf 7305649324896429572116) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825475593) (lf 139646432968715) (lf 3825475593) (lf 3825475593)) (node (lf 1414164371814629418) (lf 981896874993221684) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332287332425) (lf 7674521149379438624776) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227927) (lf 8191147084731138834454) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597575) (lf 3244369) (lf 747687704002871332) (lf 1597575)) (node (lf 1335331) (lf 954848888547180572) (lf 1335331) (lf 1335331)) (node (lf 56630687899719) (lf 1144024264971190336) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369789603) (lf 8191291192222633558024) (lf 15369789603) (lf 15369789603))) (node (node (lf 42334217805837) (lf 85771235524636) (lf 1071953475720118320) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 1008908577555300392) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 8265123239698251857992) (lf 114912724082829) (lf 114912724082829)) (node (lf 1071985919098699946) (lf 7010591487311040937996) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10403094675) (lf 9328656436) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 963864884029161516) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 9371981942711529554020) (lf 14698569923) (lf 14698569923)) (node (lf 8523604031) (lf 7010591491709087449108) (lf 8523604031) (lf 8523604031))) (node (node (lf 120407060603027) (lf 1008923973335646294) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732696719070832476190) (lf 1026943867054456884) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1558295504352788506) (lf 7010483398720960593928) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277089) (lf 6125039693076896153626) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 7674701308757696561188) (lf 2483200005)) (node (lf 55528894275619) (lf 8043735265026314502172) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486466157489704943750) (lf 1144030862041055296) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369543845) (lf 7674512144379207122956) (lf 15369543845) (lf 15369543845))) (node (node (lf 647185) (lf 94567060045864) (lf 891817185730150462) (lf 647185)) (node (lf 11068262641749675245580) (lf 918844280247222312) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6375989319) (lf 9371999941716876279880) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485263) (lf 6272568606372032331796) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5704687637) (lf 102263641997370) (lf 5704687637) (lf 5704687637)) (node (lf 12416606359) (lf 954857686519414828) (lf 12416606359) (lf 12416606359)) (node (lf 1761367) (lf 6493884492663606050824) (lf 1761367) (lf 1761367)) (node (lf 991297) (lf 999880487445659668) (lf 991297) (lf 991297))) (node (node (lf 10805813403) (lf 125353386180708) (lf 10805813403) (lf 10805813403)) (node (lf 1597507) (lf 963872580610555962) (lf 1597507) (lf 1597507)) (node (lf 69825364451415) (lf 6494001586253917896712) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391789) (lf 7231916395095520575514) (lf 3391789) (lf 3391789)))) (node (node (node (lf 319495) (lf 3441003) (lf 8191147093527231856678) (lf 319495)) (node (lf 56627600613411) (lf 9150593952646429409308) (lf 56627600613411) (lf 56627600613411)) (node (lf 110514274869385) (lf 1026943867054456896) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 7010456379322219577356) (lf 16577781927) (lf 16577781927))) (node (node (lf 1695879) (lf 123151745089547) (lf 936859779073704010) (lf 1695879)) (node (lf 7449485359) (lf 117655261069352) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192781) (lf 1026937270790029396) (lf 62128917192781) (lf 62128917192781)) (node (lf 974931) (lf 693635712381304852) (lf 974931) (lf 974931))) (node (node (lf 963857191810515078) (lf 119856096297024) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1107989973884518550) (lf 963872580610506804) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 135804116066455) (lf 7453151213295266594824) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227913) (lf 8781370837496880168982) (lf 3227913) (lf 3227913))) (node (node (lf 4228112407) (lf 918820090991149084) (lf 4228112407) (lf 4228112407)) (node (lf 46734412161093) (lf 7896161328929044070458) (lf 46734412161093) (lf 46734412161093)) (node (lf 140202699612375) (lf 7010555456314998652936) (lf 140202699612375) (lf 140202699612375)) (node (lf 3359035) (lf 7674584212968361459744) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286731) (lf 3408201) (lf 7674755349754201849888) (lf 286731)) (node (lf 53328528777233) (lf 1035913683047710748) (lf 53328528777233) (lf 53328528777233)) (node (lf 117111747289221) (lf 1144016568390123578) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101313232) (lf 7674728314962298044424) (lf 15101313232) (lf 15101313232))) (node (node (lf 1138699) (lf 3539321) (lf 828759094365454384) (lf 1138699)) (node (lf 31338833158153) (lf 4295393320) (lf 31338833158153) (lf 31338833158153)) (node (lf 129207314768067) (lf 1144050653250650176) (lf 129207314768067) (lf 129207314768067)) (node (lf 58830516477995) (lf 738667310608580620) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10805715081) (lf 963864887586111532) (lf 10805715081) (lf 10805715081)) (node (lf 62125695672361) (lf 918828887084269612) (lf 62125695672361) (lf 62125695672361)) (node (lf 5839167571) (lf 1117012562409291866) (lf 5839167571) (lf 5839167571)) (node (lf 2040055) (lf 7010510426915794632724) (lf 2040055) (lf 2040055))) (node (node (lf 10330573028833030750228) (lf 109960223391816) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 105015911276715) (lf 981901273039798324) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385289) (lf 5903651732698609958920) (lf 5973385289) (lf 5973385289)) (node (lf 3473689) (lf 7305793441184017317910) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1335443) (lf 3391829) (lf 7010555471708161441828) (lf 1335443)) (node (lf 11208532131) (lf 1026906483658850332) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821732469624815622) (lf 1026932871938015296) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772442819) (lf 5534689831825006821388) (lf 15772442819) (lf 15772442819))) (node (node (lf 112709673787525) (lf 837755301926486044) (lf 855785090176237624) (lf 112709673787525)) (node (lf 129205167038635) (lf 1144016568389681192) (lf 129205167038635) (lf 129205167038635)) (node (lf 936861435992506508) (lf 9150566955237920948296) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856929871) (lf 7674728317161321299980) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12013723795) (lf 119852807651339) (lf 12013723795) (lf 12013723795)) (node (lf 1532083) (lf 1035922479140831276) (lf 1532083) (lf 1532083)) (node (lf 46734814781461) (lf 1144039658134306916) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203773386943) (lf 7674701299961603538964) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8043618172539877081226) (lf 117657073221718) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200551866543) (lf 125351842578484) (lf 140200551866543) (lf 140200551866543)) (node (lf 122610245001371) (lf 720650713075810312) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227943) (lf 7231844337501482516506) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 882795692824231972) (lf 11074084997)) (node (lf 55528894341157) (lf 9150539909450900865052) (lf 55528894341157) (lf 55528894341157)) (node (lf 40136939708425) (lf 1035945568885194816) (lf 40136939708425) (lf 40136939708425)) (node (lf 56631493189671) (lf 6051207673089068548108) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 647215) (lf 9060220968) (lf 891820484265033796) (lf 647215)) (node (lf 97318390292645) (lf 1026930672914726952) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448519) (lf 9371900864724097204300) (lf 14027448519) (lf 14027448519)) (node (lf 1144045712696983758) (lf 7453160227091591118868) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 85771907383428) (lf 1144016568994218042) (lf 85771907383428) (lf 85771907383428)) (node (lf 12416508055) (lf 9371909854331165917228) (lf 12416508055) (lf 12416508055)) (node (lf 52232641470535) (lf 7674476113383164837896) (lf 52232641470535) (lf 52232641470535)) (node (lf 3187075) (lf 7010456384819777716246) (lf 3187075) (lf 3187075))) (node (node (lf 10805813397) (lf 136347495825415) (lf 10805813397) (lf 10805813397)) (node (lf 13356277955) (lf 1035930175722225722) (lf 13356277955) (lf 13356277955)) (node (lf 105785658228184424664121374) (lf 7453232278088559411208) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178801) (lf 8781442897289941483546) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1368199) (lf 3211631) (lf 882796792335859750) (lf 1368199)) (node (lf 10847144904496058220550) (lf 1144000075715706908) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912455598217) (lf 1117015860944044096) (lf 114912455598217) (lf 114912455598217)) (node (lf 127008828350631) (lf 7674539165976971395084) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7600842271574581133446) (lf 128652189450280) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 119854284357672) (lf 4228243495) (lf 4228243495)) (node (lf 101553901350691461298487312) (lf 981902374027870294) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 679987) (lf 6493974571253223391252) (lf 679987) (lf 679987))) (node (node (lf 5972877333) (lf 125353654517824) (lf 5972877333) (lf 5972877333)) (node (lf 66524816023605) (lf 112155286831156) (lf 66524816023605) (lf 66524816023605)) (node (lf 1108003719927611542) (lf 8781316786604770230280) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195149) (lf 7674584207470803320854) (lf 3195149) (lf 3195149))) (node (node (lf 10805829783) (lf 1008892084880736284) (lf 10805829783) (lf 10805829783)) (node (lf 55531042021381) (lf 963872582355566650) (lf 55531042021381) (lf 55531042021381)) (node (lf 9371954918371161194702) (lf 7674638242969750470664) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3506491) (lf 7674593220167616217120) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 8191291205416773091360) (lf 77978150488493595035746308)) (node (lf 123705863954589) (lf 837755296893321244) (lf 123705863954589) (lf 123705863954589)) (node (lf 7822338331541218279556) (lf 963880277192015936) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101198496) (lf 7453376393276635529224) (lf 15101198496) (lf 15101198496))) (node (node (lf 614411) (lf 3383707) (lf 7674728336952530599984) (lf 614411)) (node (lf 10920724719606218129416) (lf 119852807651368) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8634058124478159274122) (lf 8265096218100487585864) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411962059) (lf 7010528436916257636364) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14027071633) (lf 94567060602924) (lf 14027071633) (lf 14027071633)) (node (lf 91882494582086001678942224) (lf 94565516607532) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107586579) (lf 1035951067114553440) (lf 6107586579) (lf 6107586579)) (node (lf 16577781975) (lf 7674611227969055965204) (lf 16577781975) (lf 16577781975))) (node (node (lf 50029859676187) (lf 1008922873824018516) (lf 50029859676187) (lf 50029859676187)) (node (lf 1532061) (lf 1117009263874179124) (lf 1532061) (lf 1532061)) (node (lf 8120967257) (lf 7453178234893030866952) (lf 8120967257) (lf 8120967257)) (node (lf 3244315) (lf 7674737329858134196246) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1089541) (lf 3539285) (lf 7674638258362913259556) (lf 1089541)) (node (lf 11476983971) (lf 1116978477548437532) (lf 11476983971) (lf 11476983971)) (node (lf 118211393167559) (lf 963886874261880896) (lf 118211393167559) (lf 118211393167559)) (node (lf 195719848542276) (lf 6124985642184786214924) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 112711552835717) (lf 963856091493089308) (lf 891813887195267128) (lf 112711552835717)) (node (lf 8633913991695816810634) (lf 117653516058664) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1695823) (lf 9371954905720602493000) (lf 1695823) (lf 1695823)) (node (lf 69826438324327) (lf 891789697939456012) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7748434236364146507923) (lf 139646432870411) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 1144008871808335916) (lf 12550824083) (lf 12550824083)) (node (lf 1531270608053633044) (lf 1117021358502314090) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140203706269886) (lf 882786896731209748) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 15944730714125) (lf 1008926169741606923) (lf 15944730714125) (lf 15944730714125)) (node (lf 1144019321196232862) (lf 1144040757645852724) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 120410617757850) (lf 6493992579054663139336) (lf 120410617757850) (lf 120410617757850)) (node (lf 3408169) (lf 720660608680460314) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13221601413) (lf 3391845) (lf 8191291207615796346916) (lf 13221601413)) (node (lf 125905692565637) (lf 8634058096983858167836) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852101) (lf 1144031961552699456) (lf 48933703852101) (lf 48933703852101)) (node (lf 13208400238163494748198) (lf 7453160222693544607756) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1302673) (lf 109960491499560) (lf 936856480538820676) (lf 1302673)) (node (lf 11879686309) (lf 1008918473160097832) (lf 11879686309) (lf 11879686309)) (node (lf 14966972619) (lf 8265105231896812109908) (lf 14966972619) (lf 14966972619)) (node (lf 1144045712428351662) (lf 5903651739295679725588) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 954848892909928580) (lf 109960223064128) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819259543) (lf 1026915280557473836) (lf 12819259543) (lf 12819259543)) (node (lf 103367511432038939215151174) (lf 5903624711100845686792) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293443) (lf 6125039690877872898070) (lf 3293443) (lf 3293443))) (node (node (lf 1302559) (lf 139647037456496) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 1144016568389730362) (lf 13624729795) (lf 13624729795)) (node (lf 123710025195727) (lf 6494019600652427411464) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309873) (lf 891797394520850458) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4899020805) (lf 3309935) (lf 936839987864404006) (lf 4899020805)) (node (lf 127005338427555) (lf 900814488306286632) (lf 127005338427555) (lf 127005338427555)) (node (lf 1663051) (lf 125351842578496) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 6051252709085342334988) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473613) (lf 94567060111404) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 1117015860944044072) (lf 11879702695) (lf 11879702695)) (node (lf 123709085573321) (lf 1026938370301657174) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023603) (lf 7305631310497920057364) (lf 2023603) (lf 2023603))) (node (node (lf 3825393673) (lf 9060614208) (lf 3825393673) (lf 3825393673)) (node (lf 4362543145) (lf 123151745286196) (lf 4362543145) (lf 4362543145)) (node (lf 48934106603593) (lf 6124994647185017716744) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162383) (lf 747680007421476886) (lf 3162383) (lf 3162383))) (node (node (lf 12819095707) (lf 1144000075715117084) (lf 12819095707) (lf 12819095707)) (node (lf 117111478853827) (lf 9371927876426256826426) (lf 117111478853827) (lf 117111478853827)) (node (lf 9371954918370892693662) (lf 7231952413996934955016) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3309887) (lf 7231916398394055458848) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 6789149506826970382372) (lf 1335429)) (node (lf 123156108132508) (lf 837755300114546716) (lf 123156108132508) (lf 123156108132508)) (node (lf 8412670172896167501956) (lf 1035937872303685696) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7181492323) (lf 8781541966586139164680) (lf 7181492323) (lf 7181492323))) (node (node (lf 1663115) (lf 85764591550475) (lf 8191246178216592326704) (lf 1663115)) (node (lf 58827831877675) (lf 139646432870440) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 8265105225299742343240) (lf 42336231399437) (lf 42336231399437)) (node (lf 130857656139978) (lf 7305703363693911605260) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1812111379) (lf 1144008872681259052) (lf 1812111379) (lf 1812111379)) (node (lf 97318457409680) (lf 837764096207568940) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295916691) (lf 1144037459111051360) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264353848) (lf 7453277320681902964756) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 50031738740763) (lf 1117009264881107028) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244511) (lf 1008926169741606964) (lf 35738356244511) (lf 35738356244511)) (node (lf 52232909840411) (lf 6125039683181291503624) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375389) (lf 936831191771381782) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630585349) (lf 3178841) (lf 828752497295687716) (lf 4630585349)) (node (lf 15235113123) (lf 8265042150715703230492) (lf 15235113123) (lf 15235113123)) (node (lf 7896134315035445444742) (lf 1035944469373550656) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 195719848296484) (lf 7010429357724455305228) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 7527046280383705464964) (lf 1008892084880637963) (lf 7305793463174249873470) (lf 7527046280383705464964)) (node (lf 26941055131685) (lf 126450682822696) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 1035937872975020104) (lf 7449747535) (lf 7449747535)) (node (lf 110621361574202983892762670) (lf 1071933684510818316) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5704425491) (lf 900822184887795723) (lf 5704425491) (lf 5704425491)) (node (lf 1387137825643986964) (lf 8412634126500250615852) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14295908500) (lf 5534653800828964536328) (lf 14295908500) (lf 14295908500)) (node (lf 1040481) (lf 909808494495481876) (lf 1040481) (lf 1040481))) (node (node (lf 1279038238836817932) (lf 1026943869671735392) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4362592305) (lf 1144050653250650164) (lf 4362592305) (lf 4362592305)) (node (lf 69825498701915) (lf 7453223270889304653832) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195179) (lf 7453232287984164061210) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7231862348606289805445) (lf 3539301) (lf 7305703377987562766374) (lf 7231862348606289805445)) (node (lf 125355399856260) (lf 8412724189696705167388) (lf 125355399856260) (lf 125355399856260)) (node (lf 12101460473106039095364) (lf 1053962166686400576) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16577847527) (lf 6125012663782550487052) (lf 16577847527) (lf 16577847527))) (node (node (lf 1433739) (lf 116557561364520) (lf 936857580050448454) (lf 1433739)) (node (lf 1433647) (lf 1026937269984591912) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 981901274516242516) (lf 16040845519) (lf 16040845519)) (node (lf 62129856716849) (lf 6789095454835348815892) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10256777031044682629126) (lf 117656804573248) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16577257623) (lf 1053936878321745964) (lf 16577257623) (lf 16577257623)) (node (lf 118211661586583) (lf 6789068426640514777096) (lf 118211661586583) (lf 118211661586583)) (node (lf 3514795) (lf 7305631311597431685142) (lf 3514795) (lf 3514795))) (node (node (lf 6375612447) (lf 774704900767809564) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 900822187572265018) (lf 15235375299) (lf 15235375299)) (node (lf 140202833862871) (lf 7674611221371986198536) (lf 140202833862871) (lf 140202833862871)) (node (lf 3424565) (lf 1071941381092212762) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79791760605864921497911300) (lf 3359091) (lf 792726998811541546) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 981879282806915112) (lf 26940786663461) (lf 26940786663461)) (node (lf 99739700883462732043010058) (lf 126451354222656) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16711983305) (lf 6789122472035066576908) (lf 16711983305) (lf 16711983305))) (node (node (lf 5435957257) (lf 837764098019508268) (lf 5435957257) (lf 5435957257)) (node (lf 12819226795) (lf 1053968763756265512) (lf 12819226795) (lf 12819226795)) (node (lf 123709085524113) (lf 1117010363386036310) (lf 123709085524113) (lf 123709085524113)) (node (lf 135255098540210) (lf 6272631656766815633428) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5972959253) (lf 136348502523968) (lf 5972959253) (lf 5972959253)) (node (lf 2031801) (lf 136347495432244) (lf 2031801) (lf 2031801)) (node (lf 6510288983) (lf 7010438362724686807048) (lf 6510288983) (lf 6510288983)) (node (lf 3293455) (lf 7231916392896497319958) (lf 3293455) (lf 3293455))) (node (node (lf 14966841503) (lf 8043555121041219354652) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 9150593969139103825978) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690018337) (lf 8191183105831576469512) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195205) (lf 828750298272432160) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 286725) (lf 3260743) (lf 882793493800976416) (lf 286725)) (node (lf 2214830097) (lf 981870486713958428) (lf 2214830097) (lf 2214830097)) (node (lf 117111478853765) (lf 9371981919621785370682) (lf 117111478853765) (lf 117111478853765)) (node (lf 6510288929) (lf 8781505937789120135176) (lf 6510288929) (lf 6510288929))) (node (node (lf 109960357789828) (lf 3375481) (lf 891806190613872682) (lf 109960357789828)) (node (lf 31338833174537) (lf 94565516541992) (lf 31338833174537) (lf 31338833174537)) (node (lf 129206509478091) (lf 1144042956669141056) (lf 129206509478091) (lf 129206509478091)) (node (lf 16644866248) (lf 6493992581253686394892) (lf 16644866248) (lf 16644866248))) (node (node (lf 10805715085) (lf 954857684640038923) (lf 10805715085) (lf 10805715085)) (node (lf 8781505959783715651750) (lf 1144050653250650152) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1008921229322158224) (lf 9150593986731289870426) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17114800375) (lf 7674584206371291693076) (lf 17114800375) (lf 17114800375))) (node (node (lf 5972959241) (lf 954873081225707592) (lf 5972959241) (lf 5972959241)) (node (lf 1414164371814629402) (lf 1026932871938015284) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526963769429) (lf 675614716802023432) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277079) (lf 7010591492808599076886) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204363) (lf 3293521) (lf 7010528450110397169700) (lf 1204363)) (node (lf 2617548835) (lf 963856087936139292) (lf 2617548835) (lf 2617548835)) (node (lf 56630687883331) (lf 963882476215304256) (lf 56630687883331) (lf 56630687883331)) (node (lf 15772475619) (lf 8781587002582412951560) (lf 15772475619) (lf 15772475619))) (node (node (lf 80999653353768227677749252) (lf 837755296490422279) (lf 7231979461982978293816) (lf 80999653353768227677749252)) (node (lf 90068884532267569981440010) (lf 1035930175722176552) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713566560397) (lf 8486484168583169130568) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 7453313345080875483148) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 116557292929076) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 981879282807078956) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 1053967664647323748) (lf 14698569875) (lf 14698569875)) (node (lf 69826438225983) (lf 828743701202665492) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6862900449933387776138) (lf 1008923970718318603) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325103) (lf 123152819290164) (lf 12819325103) (lf 12819325103)) (node (lf 12765570287405265141786) (lf 7231844327605877866504) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195173) (lf 6272613645666841002010) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3539291) (lf 855774095059959844) (lf 4630814725)) (node (lf 29140078370853) (lf 8412670146501176623132) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 981902372551442496) (lf 1646665) (lf 1646665)) (node (lf 125909249589412) (lf 666609716570521612) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 385035) (lf 94567328481320) (lf 936853182003937342) (lf 385035)) (node (lf 1351106279510458404) (lf 954873077803057192) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731143) (lf 1117002666804641864) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485231) (lf 6789077440436839301140) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46732801187861) (lf 102262098051083) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819308711) (lf 9371900847131911159852) (lf 12819308711) (lf 12819308711)) (node (lf 52232775721031) (lf 7231754255613330292744) (lf 52232775721031) (lf 52232775721031)) (node (lf 925793) (lf 1071938082557329428) (lf 925793) (lf 925793))) (node (node (lf 10537361557) (lf 1144039659006836836) (lf 10537361557) (lf 10537361557)) (node (lf 4765294659) (lf 981886979388473402) (lf 4765294659) (lf 4765294659)) (node (lf 69825364451359) (lf 6789149491433807593480) (lf 69825364451359) (lf 69825364451359)) (node (lf 3440941) (lf 7305703371390492999706) (lf 3440941) (lf 3440941)))) (node (node (node (lf 581639) (lf 3457387) (lf 855775194571587622) (lf 581639)) (node (lf 56628003282983) (lf 1026906484464451612) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027399367) (lf 1035951066443415616) (lf 14027399367) (lf 14027399367)) (node (lf 15503777959) (lf 7231817308207136849932) (lf 15503777959) (lf 15503777959))) (node (node (lf 1433759) (lf 125353386082344) (lf 999910174259609674) (lf 1433759)) (node (lf 3154468903) (lf 1144031961552699432) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192777) (lf 1117009263874408532) (lf 62128917192777) (lf 62128917192777)) (node (lf 974899) (lf 6051252713483388846100) (lf 974899) (lf 974899))) (node (node (lf 2214780949) (lf 123154362794048) (lf 2214780949) (lf 2214780949)) (node (lf 1515577) (lf 102262098051124) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951430) (lf 7674512142180183867400) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3293449) (lf 6125057705276382412822) (lf 3293449) (lf 3293449))) (node (node (lf 6375596055) (lf 954848888546983964) (lf 6375596055) (lf 6375596055)) (node (lf 55530505183301) (lf 8265096210403906191418) (lf 55530505183301) (lf 55530505183301)) (node (lf 140202699612319) (lf 7231916385199915925512) (lf 140202699612319) (lf 140202699612319)) (node (lf 3391803) (lf 738678305724858400) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548875) (lf 3457353) (lf 909815091565248544) (lf 548875)) (node (lf 4362346513) (lf 85769423585308) (lf 4362346513) (lf 4362346513)) (node (lf 125907840311429) (lf 9372062984415078187066) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101313184) (lf 882780299661443080) (lf 15101313184) (lf 15101313184))) (node (node (lf 106507) (lf 3187075) (lf 855780692129726512) (lf 106507)) (node (lf 31339370061833) (lf 112155286732840) (lf 31339370061833) (lf 31339370061833)) (node (lf 8043708269824413548682) (lf 918844282663174216) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1630363545429098570) (lf 7674593209172499939340) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 11879456905) (lf 981879282806915083) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446957) (lf 954857684640104492) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107603027) (lf 1144034160576168026) (lf 6107603027) (lf 6107603027)) (node (lf 17114783975) (lf 7674593213570546450452) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330573028833030733832) (lf 109960491827272) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 105015911211163) (lf 1026937269984591924) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901717) (lf 6272586614173472079880) (lf 8120901717) (lf 8120901717)) (node (lf 3490073) (lf 7453367393773962166294) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597587) (lf 3424597) (lf 7231916400593078714404) (lf 1597587)) (node (lf 11476967587) (lf 1035913683047809052) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768226848774) (lf 112157702848576) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15772442787) (lf 5682263784414951669772) (lf 15772442787) (lf 15772442787))) (node (node (lf 112710479126669) (lf 85766202163211) (lf 7305793459875714990136) (lf 112710479126669)) (node (lf 129205167022243) (lf 109955995140136) (lf 129205167022243) (lf 129205167022243)) (node (lf 114362968260748) (lf 8634085142770878251080) (lf 114362968260748) (lf 114362968260748)) (node (lf 69826572574823) (lf 882782498684698636) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161207443) (lf 123154362794036) (lf 14161207443) (lf 14161207443)) (node (lf 1466531) (lf 1053936877918748716) (lf 1466531) (lf 1466531)) (node (lf 48933972254741) (lf 9371999958209550696550) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204243271902) (lf 855765298966937620) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1286173) (lf 1117010364392734806) (lf 1286173) (lf 1286173)) (node (lf 140200551866527) (lf 1117018059967332404) (lf 140200551866527) (lf 140200551866527)) (node (lf 122060489244874) (lf 8781370829800298774536) (lf 122060489244874) (lf 122060489244874)) (node (lf 3260711) (lf 7305631313796454940698) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221568645) (lf 3342687) (lf 7674737337554715590692) (lf 13221568645)) (node (lf 55528894275589) (lf 9371900838335818137628) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933703852103) (lf 1053959967663112256) (lf 48933703852103) (lf 48933703852103)) (node (lf 61029808136231) (lf 6272568601973985820684) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81605370723245044590002182) (lf 4295294987) (lf 8781541999571487998020) (lf 81605370723245044590002182)) (node (lf 11879686315) (lf 109958679560232) (lf 11879686315) (lf 11879686315)) (node (lf 14966989007) (lf 981896876469731404) (lf 14966989007) (lf 14966989007)) (node (lf 1144045712696983726) (lf 7674521155976508391444) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 954848892909928580) (lf 1144016568389681163) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16577405095) (lf 981879284283686956) (lf 16577405095) (lf 16577405095)) (node (lf 47834326425623) (lf 630578720528236552) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195139) (lf 7305604289999667413014) (lf 3195139) (lf 3195139))) (node (node (lf 10805813389) (lf 136348502524016) (lf 10805813389) (lf 10805813389)) (node (lf 13624713411) (lf 1053944574500143162) (lf 13624713411) (lf 13624713411)) (node (lf 105785658228184424395685918) (lf 7674593206973476683784) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211569) (lf 7453313352777456877594) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1630343) (lf 3244399) (lf 7674737338654227218470) (lf 1630343)) (node (lf 10847144907794660253702) (lf 9372062967922403770396) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13490495625) (lf 1144037459110920256) (lf 13490495625) (lf 13490495625)) (node (lf 135805726941383) (lf 693631314334793740) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187857) (lf 9060614184) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 1144034160575987752) (lf 7449468967) (lf 7449468967)) (node (lf 101553901350691461298454544) (lf 9150566962934502342742) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1666396739890462770) (lf 6789122476433113088020) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214780937) (lf 126452897726528) (lf 2214780937) (lf 2214780937)) (node (lf 3825639465) (lf 116553870213172) (lf 3825639465) (lf 3825639465)) (node (lf 1108007568553853078) (lf 5682272789415183171592) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3244301) (lf 738672808166719510) (lf 3244301) (lf 3244301))) (node (node (lf 12819112095) (lf 1026906483658653724) (lf 12819112095) (lf 12819112095)) (node (lf 97926090784102505085681668) (lf 9371909862027747311674) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8265145767599913156766) (lf 792708307113869320) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3522875) (lf 747685504979615776) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1106053) (lf 3260747) (lf 999887084515426336) (lf 1106053)) (node (lf 123705863938193) (lf 7822257242551085383708) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412634141899923931268) (lf 981894675969933376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859683) (lf 7674737322161552801800) (lf 1859683) (lf 1859683))) (node (node (lf 1155211) (lf 9060024331) (lf 882802289893998640) (lf 1155211)) (node (lf 1400875) (lf 123151745187880) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 954873079682203720) (lf 1679437) (lf 1679437)) (node (lf 131407411962027) (lf 7453250294686092181516) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14027202705) (lf 94565516541963) (lf 14027202705) (lf 14027202705)) (node (lf 91882494649641645491159056) (lf 1116987273641361452) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14430150867) (lf 1053965465624068192) (lf 14430150867) (lf 14430150867)) (node (lf 2023655) (lf 765693306419363860) (lf 2023655) (lf 2023655))) (node (node (lf 32437539397651) (lf 1026937272333533268) (lf 32437539397651) (lf 32437539397651)) (node (lf 1417373) (lf 1144030862041055284) (lf 1417373) (lf 1417373)) (node (lf 8120901705) (lf 7674539163777948139528) (lf 8120901705) (lf 8120901705)) (node (lf 3277083) (lf 891795195497594902) (lf 3277083) (lf 3277083)))) (node (node (node (lf 872488965) (lf 3359063) (lf 792723700276658212) (lf 872488965)) (node (lf 12013854883) (lf 1144000075715313692) (lf 12013854883) (lf 12013854883)) (node (lf 127008023060679) (lf 981901273039798336) (lf 127008023060679) (lf 127008023060679)) (node (lf 195719848542244) (lf 6272559594774731063308) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 112711552966797) (lf 981870489734168604) (lf 936849883469054008) (lf 112711552966797)) (node (lf 8633913990596238000266) (lf 119852807749672) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465227) (lf 1026930673720262728) (lf 5436465227) (lf 5436465227)) (node (lf 69826438291535) (lf 909804096448970764) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1220629) (lf 139647305891892) (lf 1220629) (lf 1220629)) (node (lf 1387139475112869924) (lf 7822320301741961707564) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1531272257522401300) (lf 1144042956669190250) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1148553160883421374) (lf 7674737328758622568468) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 18143888187405) (lf 119856096477274) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356228145) (lf 128650377510964) (lf 35738356228145) (lf 35738356228145)) (node (lf 999919527894007962) (lf 6789140484234552836104) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3457321) (lf 6493992588950267789338) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074183301) (lf 3424613) (lf 999889283538681892) (lf 11074183301)) (node (lf 94569074278532) (lf 981870488190664732) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120437257) (lf 1008926169741606976) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911075) (lf 7674521151578461880332) (lf 16040911075) (lf 16040911075))) (node (node (lf 1433745) (lf 112159246352424) (lf 8781587035567761784900) (lf 1433745)) (node (lf 11879686285) (lf 1026932871938015272) (lf 11879686285) (lf 11879686285)) (node (lf 16040714443) (lf 963886876006727764) (lf 16040714443) (lf 16040714443)) (node (lf 9372022478413690945710) (lf 6051225691885624573972) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 116558702747780) (lf 109960491499584) (lf 116558702747780) (lf 116558702747780)) (node (lf 12013854871) (lf 9150611975841031946284) (lf 12013854871) (lf 12013854871)) (node (lf 103367511432038939215151126) (lf 6051198663690790535176) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3318163) (lf 6493974572352735019030) (lf 3318163) (lf 3318163))) (node (node (lf 2214846491) (lf 139646433361931) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 7822320309438543102010) (lf 14161600707) (lf 14161600707)) (node (lf 140202833862875) (lf 7010528434717234380808) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326257) (lf 909811793030365210) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2751602697) (lf 3342703) (lf 999890383050309670) (lf 2751602697)) (node (lf 15503515811) (lf 918828887084204072) (lf 15503515811) (lf 15503515811)) (node (lf 50033081294923) (lf 1117018059967332416) (lf 50033081294923) (lf 50033081294923)) (node (lf 16711999717) (lf 6125039685380314759180) (lf 16711999717) (lf 16711999717))) (node (node (lf 5435957261) (lf 94567328546860) (lf 5435957261) (lf 5435957261)) (node (lf 12819243183) (lf 125351842578472) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556937) (lf 9371972927815693402198) (lf 123709085556937) (lf 123709085556937)) (node (lf 1859795) (lf 7674566191972782178324) (lf 1859795) (lf 1859795))) (node (node (lf 5972877321) (lf 7516717067) (lf 5972877321) (lf 5972877321)) (node (lf 66524816023593) (lf 125351036977204) (lf 66524816023593) (lf 66524816023593)) (node (lf 66526426882133) (lf 6272568599774962565128) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211535) (lf 8191102048734865047574) (lf 3211535) (lf 3211535))) (node (node (lf 14966579355) (lf 774704901304713244) (lf 14966579355) (lf 14966579355)) (node (lf 125907571876035) (lf 8412724206189379584058) (lf 125907571876035) (lf 125907571876035)) (node (lf 9371950412022486253726) (lf 7305739390291907379208) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3350935) (lf 7305703374689027883040) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 7305658340891777351716) (lf 1597573)) (node (lf 1008894837821505680) (lf 9150422815860589019164) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1630279) (lf 1053952271081603136) (lf 1630279) (lf 1630279)) (node (lf 15504023779) (lf 7674755336560062316552) (lf 15504023779) (lf 15504023779))) (node (node (lf 1155085) (lf 85771235426332) (lf 909823887658270768) (lf 1155085)) (node (lf 58827831894059) (lf 102258876825640) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388872717) (lf 963880278936961096) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857656139946) (lf 7453277316283856453644) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 3422724115) (lf 102263909990452) (lf 3422724115) (lf 3422724115)) (node (lf 97318457409680) (lf 900814488306450476) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698602707) (lf 9372063005305799114848) (lf 14698602707) (lf 14698602707)) (node (lf 16712130745) (lf 7674638249566820237332) (lf 16712130745) (lf 16712130745))) (node (node (lf 85231410240267290920763402) (lf 1117009265149542484) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956091) (lf 1026940568519524404) (lf 69823350956091) (lf 69823350956091)) (node (lf 1558297154224275530) (lf 6272613635771236352008) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3440925) (lf 999881586957287446) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 8781478931584518651940) (lf 1409392645)) (node (lf 8338730055520019054755) (lf 900805694897848348) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 1053958868151468096) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369789637) (lf 7231790286609372577804) (lf 15369789637) (lf 15369789637))) (node (node (lf 7527046286980976582794) (lf 85769423388683) (lf 7674728344649111994430) (lf 7527046286980976582794)) (node (lf 26941055131661) (lf 7516717096) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 9371981927318366765128) (lf 5302214727) (lf 5302214727)) (node (lf 140203773485287) (lf 5903633724897170210836) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 3557007381) (lf 954865381221548043) (lf 3557007381) (lf 3557007381)) (node (lf 1387139475112755220) (lf 8486421102795223040044) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 117112082825364) (lf 5903588682303826657288) (lf 117112082825364) (lf 117112082825364)) (node (lf 1040449) (lf 936830092259754004) (lf 1040449) (lf 1040449))) (node (node (lf 1279039888305586188) (lf 123154362925152) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4362592289) (lf 900822184887844922) (lf 4362592289) (lf 4362592289)) (node (lf 69825498701911) (lf 7674584199774221926408) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244331) (lf 6789167515727921758234) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1105927) (lf 3359079) (lf 7453277330577507614758) (lf 1105927)) (node (lf 1026915284114751620) (lf 8486511165991677591580) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101460473106039078920) (lf 119854284357696) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16040911047) (lf 6272586616372495335436) (lf 16040911047) (lf 16040911047))) (node (node (lf 1695883) (lf 117656804573224) (lf 8781587036667273412678) (lf 1695883)) (node (lf 3288719403) (lf 116555749425192) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 9371927890719907987540) (lf 1712209) (lf 1712209)) (node (lf 7583965233) (lf 7231817312605183361044) (lf 7583965233) (lf 7583965233))) (node (node (lf 10671546515) (lf 117653516058635) (lf 10671546515) (lf 10671546515)) (node (lf 1107989974287270054) (lf 1116987273641852972) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 135804653068487) (lf 7010429355525432049672) (lf 135804653068487) (lf 135804653068487)) (node (lf 3383707) (lf 7674566193072293806102) (lf 3383707) (lf 3383707))) (node (node (lf 2080595991) (lf 85765396955164) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 9150485882748046737466) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025162911) (lf 765686709349597192) (lf 123710025162911) (lf 123710025162911)) (node (lf 3473717) (lf 6125057710773940551712) (lf 3473717) (lf 3473717)))) (node (node (node (lf 110510650499205) (lf 3391859) (lf 8781442906086034505770) (lf 110510650499205)) (node (lf 31338833174565) (lf 1008900880973791272) (lf 31338833174565) (lf 31338833174565)) (node (lf 99740291179273090748661770) (lf 1117019159478976576) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136354878750920) (lf 7231844329804901122060) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 3288604689) (lf 94567060209708) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 126451354222632) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322191048) (lf 1144031961552912470) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121147495) (lf 6493992585651732906004) (lf 8121147495) (lf 8121147495))) (node (node (lf 3825377289) (lf 136347495432203) (lf 3825377289) (lf 3825377289)) (node (lf 1531963) (lf 139646432968756) (lf 1531963) (lf 1531963)) (node (lf 66526426882121) (lf 7231799291609604079624) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326223) (lf 7305703369191469744150) (lf 3326223) (lf 3326223))) (node (node (lf 8191210140627843104918) (lf 8264916049926136627228) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747322053) (lf 1026922977138868282) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510338129) (lf 7231979435594699227144) (lf 6510338129) (lf 6510338129)) (node (lf 3227973) (lf 8191183119025716002848) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p34201 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x110e0378442887b01bc21e512187aa4482881c04d2205442e088910aa4670c148d652319aca06d46a5522f8c5a00ca916c7df0f9321ec3e4522b9b2a3ec40c38fd6a453073c083809705b202e23e7c2e301fe0eec18947bd8f9e1ef2889c60b22253e6e0c08f9a888b01bc222517183e217da3fac1150a051fc642687f48f5b0bb40f0838322e20e943d688850fe1206e3fb881a8ee30b8407a9171057e1dc23d8c08f01ea0b0c02080a68eab00543aa87b0a44f00bc20d5225845a488e181920f80da483a910c1ed01d946a68d482a6a1eb026c87a521f80d20134042477b89b219d2067c77b019d4876024910ea2f70124034917aa43701348875133809a44ca90cc117099e03b28f1c01523c61dba040c023003a02023d4c7a90155485e2348084a2d301ac0b2801b22d1022e027808aa42b0be419052138dba13aa908ca7314e20e7c545520f8cc209ea906c8010ec1482e03080950eb247ba8f2c06d08ce4792904c4970a0521fe328886190fe2182903c3cb23c1461e8c380cea40b0b9c8b85203822e4802409c8911025480604d82f301d9124e04e84928eeb01840678775111e1d8403e800722e547fe39385d0892b027424a51fd95fe2c0435a8b04a3f701b417a80eca3f3115c27451f7899e17da8f5d1eb092947d601b80aaa3e7036419051ef896e01841e591eea3e301848f7c45108551de63bc80cea3db208427551eb804a03b28f4c3050da5479e17f86d28ef31de43b2807ca3cb199c221477f8efe033a8f1c8850ea1478634584828ea701843a951df8eea033a8b9d17304d521fe449887f0ddd1dc605387710f61477602b814ca3b70eec18b51d98c0213ba8c3d18704dd1fce43987f2a3af03540738320a3ab0aec18c51d38f0a1e528bec015019e45f43a747c3909a1f0a8e8c0eb0a0d1ffe44287fe90171fdc40547998fea21343cc47a98f52033a8e7c22f04ad1dde3bb80cea2ff033c8bf819ea39b042418c51cb8eca1dba151c3830545472617b83b4a38f024c15147e791261f9a8e2c069009645a28d9c06923651dce41487f70ee5470e3e18771909a1dc28e0c2f5064146fe39d8c868eaf1d5c4144755909a1d528dec7df0f6f21ec3db51bb81aa03848c651b988ce140a3bec77d019d20b6449882ca36f0c9c19c51b5864e0e1a8d9c10f231934de3a48d36a3630c9c19b516f820e45ba8d7c4d10da546b626880eca3430c9c8d051ab854a46a6067917d0f791eee44787baa34f01a4088847101114696115864f04e1468e44287ac8ecb22143b2518980c6033c8c4815ca3430cdc8a983868fcb22543f2476d91221db28cfc63722ef1bbc8bb8852a323024c032822b23220a948cec7ab233722443de5187a30e1eb28ccc065232146160eb81b3019e02a43d4c775111e1daa3acc80b0eaf033c3ac877e8e9b1ea43d8874d0eae1d844049184900b1de40674753819e1dd43bc874d0ea61d844029185a30a01f28cbc3c7019e10ac3bc9195910a20128c9c7b1109a20228c8c22b04d5463e0e58218a217013488547cf91221f3a8c6c04b0101020e0258082a317027426580ec8f0b22143c251898f0a461e44287788fab1d5c3ea5185801210aa8b7c097039645ba3c0c88f0f011e5e439879688c3118420b5179a2f21ea28c1c88f0f511e4e44887929003223c4005181819e45fe3c9917d91221dda0d5c099035545ee08280808f0f1e1c43987aea2f3223c3b05177912a21f2130c09b04c1447e04e911ea2eb1d5c3d851738f62033c3ab877c84c30bf415a425984b2007413041ad813206b28b8c22b04d106b609581aca2df014405c408780d2021a8b6ca870e762a2a43cc06d060208b413d475b8eb621e28b5c01f0062095a236c04f08d945a60868080a2cf02640d6516589b218328b1c0e9076945861ff853aa2a7454c3f24237846e08e437e515f815e12ca8aec19b0371456e44487db91261f6a8acc705084a15528abd123006545561888b54a2a722543ec51518a1e14ca8a7c79f105f222c417483f907e22543ce514d8e0e1cc23c7c7e1031e1d763ae878e8ebf1d7c41f859ea297225441f4837912a20da8a4c79f0fbb222c3ee51478a2216828a2c02d005e18c28a1c23d05fe0aca8a0c2fd056144fe17d82b28a13102c25544ff89fe0364284513d8a1a14c289dc01b005e105289cceaf0586425a89bc22f05a20ac289ac5610ab204d2899c069021e0202898c127029915be1ea856ea25f027426983d5092944b6091814ca257196437e5129829a00b412e421b81b203a410d408380d204340415127887e198e32c86630df9449606f80e50065448e11882330df9448603784d30879447e26a8494a23b043488dc1ed0431446626e80eca22f04a429451158de21bdc2b55113899e44460f885eea21f0434111c0690101087611180d504394436599839317a5442e0348471010944263838720a20f182c882c4cf0a0d440e034810f01094406034846f010943fe0898320a1fb0be436a456f813a134c24745698ade1bcc2b450fb8ad615a438a85f0a1ef02741e790f68be313340378461079a10fa2f6c5f101d217b287cc1f10c16133c2f9446d80d204442368082a1ef128c265848ea1eb0bfc15a50f3846a0ac242ac89310a943c623d85a4a1df13d427e80eca1db04cc0d450eb8a36147401950e98a22167a22ec42508b9) (ReplayFast.packedGroup 6 0x3e843458f7a9d8b4ccc0bb8ec50d163b4a999cf170d163d1a998ce4702ee38b2997c06f0ad14cb626d872ea65704540838e44a653126c054532780ae054a0cfc1df0242067a992c09b05fa03b2991c69f225d04c609891669b07362c3458d82a643016c019531f8c524c7638b86fca637036406b872d0da51ef616f83130f7a471a98cc2df04520af4152531781d6036413d801d01094c5636e8316a60f1364221432389a64c1a18dc32301ae0c6a989c6190c6d217e42f8852a33f18648cf53118a3e16c20abc125034d05460ab801b02a14c3e1ff8542a61b14648b0530b8a3214ea984c2ff226d4c1e1ea843ea60b1f748db441d8c6a215c43244138826007c20e5303821602f2980c7e3066d4bfe28c853ca5fb20b442a86350dd214c22d3c5c50b4d4bee28c8540a5f310142a152f78a2e14f297ac40b0c8d4bce8a991b6a5e3188434e52ef8122025496c850f25db21044178532a5d70bf41da52e98ffa208a973c6250c4600ca972c217042a03b2971c30f05914b8628885a6a5bf0c1436849c9828e06f24b8c9c90e9225c296ec7e50f39207640e884287130c9c1c452db845e0aca96cc50f0b494b5e0328809232a45d4402800d04d54b5604b810701d9218600d82568ca7218432952d380aa02ea1d2c38307494b2e2498495079e12ca906c05704b9087e08a821e9be710ac906807c9bcb4b2c6f282f11be50e8e17183bb07454b46313869ca59f03d424e804301554b3607a849d00861ea2965c2e505c6381a964d2c72136116484852c7889a114c84b52c5809202ea961c51f0b5d4b060f9812b034d43b62d590eca57f043c880c04f22014af6322853d08354aee28f85d30b5d4ae609281eb0382069a95bc0f70086127c05552b5834e06ac09985aea567043c94e52b183da088291dc1ef044148be08b831c9f3718bc917466f8cd219bc37e4ecd9f3648ec7664f9b82d23e6a957c7130e5d4ab62ee860ca5570d141a892a987b20f5c37e52a7839a0862952c80b085146a604982e9070646a2951d17904d51bbe3778384a5430bdc94b529f899a10fa94ec47101114a6e28b853aa31f07bc8c7529985ee0c6288dc11322354a5e08b8320a52b1364222529388c610fa948c4bb10a14a3e03581f901d904260848320a51b182c110528b805a0532944c7110bba1cca943c6c50e5d4a1600d8222a50700641115281872a0ed293fc2e70456024c032927d900a468c134527b85f20c72910c06b244149e60738218a4ef045c2815275822649b2939c59b0345087e305821ea4e30e0c0f0819ea4df07bc10c526d85ee0c82935c2f703fa486288cc1fd223149a636a86d30c4e1a8a933c51722c1499630284e8a4c715140b252618fee1eca919c1f900d648ca92fc165005e10f292ed1f10831490e26e9242a4b7166c8895119860a446292cc6210d45495e26c843ca4871cb49215255864e0e12929c49f015149460888222a3870afc8e1524f80620972926c4cd0879492e32f8444a493041c10c52478062105a922c8510efe1d84405807d001210a28f6c85123d91bbe3f786eea4870c1436a524183a202e291fc3cd088948f63b2807ca47705dc79e5239879a118c20c522980a648a290bc64508310d2e4419131029a1904094834b0df9482e3228258a40f042c25480bca3ff0f3420c51c3814e470c15251f9862a47d63a48312a3e30f4c1e886fca3c31c442ee872ea3bf012c11151db88d2487a8ecc50f07ca14c28d2c04d044546460e780b8a30f464c2154771811e1dc23d4c08f0f5145ce0329172a30b01948c340f381e64612893c06f224d463625f920a8e9b019c3a647ad80ca1eb2151c093054544a607e91f8912b12ec8ec489385c6476a448c09523c1223e04a9206911713248ff488580ce4692441c05722512206037921690f712e48f84877811e47d243ac2e7232121ce02b825680fb018403e419f8122067a134c06504d102ae04780aa854b024c15241a1812206820d1c091034510b6033842c8857019c21540a7811e029a23fc09508fd10a603384288863019c218442f80ce10ba136c06504d909c6032827084d70194135426f80ca09ba0aec06302b911f604a847c8903025424040a9811e02a2153c093054d120e04a848290d701ac8c648579116215a3e2c8930f890056442801490a3223c8ef4811911e21aa3fdc88f10211fbe3fd87ee8fc71fec3f147b98ff61ee23d1c7fb0f451e463fd8790908b2144422483b90a220ea419c8511065207e428881e8f4321443d0486790f6219a40ec87b1039203e43d880e90b321ec42c4751912a1d4242fc89510bd1fde3fb8876909f1fdc42748298fee20a2426c84d10e9212e439884a8f4b21cc3d2474f91221d3a3fec8910ff91e9e44887a68ddf220c377487d91021bba3a8c87d0ddd00563a880148e9f1d3c00a52378706078417483a2a40b019490251e5899a479291ac70b0e41450e04d9142a27f026c89f514181364502898c057226144de04d9136a20f0454883448f813a123a060c097018102f604b80bc89230274248427b80da09ea15cc09b05710ac604d82b08567026c15942b581360ad2879c09b21e50ade04d82b6887f01bc21f408980d2022205dc097017502e604b80b8817f025c05f416580d60592042c069010943b604c90ec835302640d441a78132069a220c06f0881)) (q (ReplayFast.packedGroup 6 0x386c8094f6380d605bc70d8f9c936301a470d8e2293530384069822113623d8c0718069002e008c12e898b135250449f48e231b5a4fec13e92971bdd4fa614093e8a82301ac034940b9ede37040b78fe693533d8c07080d30442262c00b802304ba038c035806900423ddc4d4940b02a60c84a06940f9aae05b46b9540d850a060477f540b9ec6039407180e101a601a4a0085ef131214648b083210a0a40d41428dbe9eef238c7bb857d2802237a4d4c0e301a601ac0348021002e0a0413e89a902a60c84a04cd7902da356a4d4cf6301ca038c07080d300d250042f789890a32458419085051bd9262e00b802304ba0084a0394051316054ca0089a90afa238c497824b1375501e036806b00d237447ba816f1fdd386e07280d31c355016036806b00d250146ba81811d855016036806902ee05b46ac498b80da01ac034898a9353005c011825d00da01ac03488df125626a4125898b9b6205dc7b34989931626942c98988931715f42c0898aa80301bc03590778a2e15b24c3c9870b1a16244c54987932a164c4c34f7791c6162446c4f6381ca038438594009c3719f42834dd3872e23124d8ce1b00d63e7c4d88dd301c2034c110816f202d386e4d88e1b1ba601ac07080d30442061c7b14e1b936205dc6e9c06f00d601a47148d890a96386a4d8c06b00de15a44d8806b00da01a4a0290771ba605dc7bb540580d601bc2b488df280a038c0698285064201ac85181771f095016383873300d601bc2b480691c4a4a844d58df111be0c444ae54038e1a1c82a00c7070be9368e6b881791b454ffe138878702b94ff607080d304414fee4718211119926c64d8873d13494fe64c5821112a94fde1238db4a7eb05148db87e110664e0a9f9d37b236d4fc6036806b07560cb41b253ef850a0a0481548c9a7de23341b588c8a7df0dd41b78920a7db005c011825c9073203c41c53eb8c9e37a29f4c8e30e9623329f3c0e501a6141a1d1c1db07454f9617091728e9b1d3413553e385720e4c15953e1878e112c21453df844e4f76177826aa7b714ec0a9523d89d248f44124b8f80922e3a9ecc01f004a00ac018853fa1d614fa9ebc7ff10294f56892843ea7a7136c21f53d18c4e1a929e7c0e901b208829e6c3cf091d4f2e38987308b5716ac8b353c98bca459a9e3c59d03454f160ef812102b94f0e03181e70ef94f061ee86fca77f034c06883cf00b200ca9cec2e704e14e3e2cd81af06fe066c0d58d96971f04140424869a71e1ae237fc37506d62a6a373c41100ae191a334c1c702ad0d562ee91e125124e7430683550a2e159c29d85f10cd21bf2371d2e50c211a464338842870f1bfc38086e70dc61d0c3a087450d2221a43f78c6b18a22e3c944839b0bba317c98883ab03220e1c5e84b8fa51247841cd8c7d0d7e0eac6418bd1070a0e1c14e819b16620e5c519469198d631445c7928923c20c14353897518fa25e436486bf07660eac0768c8317a21a3c348847b08ea0a746178b3109f602c42574b8fa3c21a9c63e8c5f0d7e4aec64184750d1d22363f1888d0e39291e5c7813f028a291a5c7ca0b02822e3a458d3bf1142051445853bf828204fc49353bd9e0a3c242a58ec0a77701ac0b2802701d94ee6036827b005203b29dbc5a1276b20fc0dd53b38e1e1cba9d8c517275f1c6437e53ad8096021a31dc3e90a6e20c441a88590fc618ec375833aa6ff186c31a46e58dca1b9c9bf53ab84960cec3ef87e110b220cc31b86e90a654c26310925926121a7240fc4a1103e216a9d4c6ab083b186c20e868ea74f00cc875853d02920862913c01b244d4e9602a80c0a747186c31b9301a6022172951c0f1006e1ea241bd2a300f9155e41588370aad3e4604e8097095d395e0a093829ca73e4472b84991ca53e4624d849d1f214e861738850a73f0f2c8be536d81be034404e809726d94e7628b85dd0e2215aa9cdc6bf0d41266e3a0899aa73313dc30a5397826e14d2777c8330a6121f6419887c9dbb3bbc76e81b31c754e5631b939390b21f7a9c8c6bb271f21343be538d9dce06cc719447788ee11e48be528381a24a0a74dc2c1057a3a6a9c5ce89057e40b29c4c09d0132175c2d9538788f61a3a9bcc47b0b3d24a604e809926f122ce4598141027e24a2459c8a5028a22ca9c2c467087d4e0e28685790a654e062878589028a4dfe299937d86724dee3f18834a6f314642da53778b721cca9bac6570df94dce1249312a6e33cbc0da8ea8a6df1774307536d8a0e12ba736c1b7036239b29b5c1b51d0925263a28948a6d30bec11a827aa6cf015405e4add95ba2b441f38ac6a6cb08ec11e86fca6c7024c16f877ca6c308b413d535fa6060e5c05d535d81aa1412949c3cd25254d6e26183cb0c9e10c29acc64f085d4d5e9888494a6ab02542608850a6a703d407f8d3ea1cf17ec2e75011a022439c300900ea02317ec3029010a6a3044c9a7c1ef01d94d36089934b83e203b29a4c4db08854d1e179831ca68b1334281534185e64d029a1d08505e6425a9a0c2cd267f08bc15844278242077c0318777100a46243a791a3084e09c269cd33d1a721cec39f8c889a7334e43a48c8ca67b1d0439c874519154cee290855f07b21bf2997c06b265d4ce630d863aa66f016c92e53358936126471f4d358e9234d2999c7491a193b4e3a08c5e9d8b3b3476281690302) (ReplayFast.packedGroup 6 0x24264e2890900be24462dc8d6a9213359402f85b9265e01bc03580691ab6358c6a885532826237a469c447131103ce03788d301e6114c471c4511e7d234e037806913b2358a334c0e3252d0c7e22890b681cb116c859405f80be039407180d311f20c7a072c05f11c6257402f86691222114c226806b128a0394803816f1f252316115917281cb017c334891108a601b4035802301ca3e0c7ba89af050a3dbc47c89091cb20b0c46240e580be19a44888453128a234c02f86691222114c4a294070cd2244402f80e5135612a415d89ca935719a414289ab1b4d3786126833f1baf4e4c31e4da7850a23124e5c453092e272c0b78e8493970b8414280fb08a6008c01b80ab0ede468c0b789af1fce265e11382689223017c471891112b925ce1739198922319a4035806f12223e5c471805f1ad6182c46b49118cd21164471805f1ad6182c0378911200a01bc035816f1f19244602f8669004626bc4b9899712220e5c46289ab91de0c3c46649119222017a4cbc309050a41724b9c06f00d635940bb8f7e8cd3238c02f866912bb18544a2c021002e07340a646698cd2039247ac44b1bd10396069844701ca140a334c8e300be35ac33488f488470b8411382c30845242606980172481108e3d480ab08461dbc8d1826a91eb24244a280691b8201b46e880e30042005c94b8def04fa23bc466830f11ea23124a2c60b00de01ac03489451b0205cc6d4494580d601a42258d7f02e6369a48cc27d27c924460108017029924260108017004623d4439480f9ae6505c6e0466980be008400b8669072a0532334c05f088e238c6b584a301c64a5c01189af095219a4471805f1ad617740719297004626bc1f0860b09be01a448888f90562203c48c894491f3008400b88f5872e0532407c90911f223d48db87df0b02203c22f494580d601a46a78d3f02e634f248cc2bf058636ca484c9ab12ba0c3c48449158d7e1cc2488c06b00d223fe6f78da102e635e2334c0e10cd2039447f8539081616d42fb899727d219fa47fc0e501c601a40128021002e008c20c8155072e0ac4934925911fe25146a28db50582375247fc0e301c20ed4034891511f2244448c88ff073e1aac703494581c603841da806912e6272c4a289d512ea0a741cf8dd692e701a41878939130625cc14e86ab1bc135ae07080d3254e183a6b2c0e301a60c824dfce1f093a3532474c71327e1238e474854f11c627024d4c06f00da41c4980906e91c71d044df40f39e6e116c79c405f80d201bc02f8d6300d63b2c0bb8f3880bf017c474844701e64f9c22684511e66238c78389878c8a4fb2471c06d1e1e0a0447140f380be114c2288f451e7e01ac3058ed102de3be202fc0691ad63bbc079854f1ad2113c2258e811ace017c6b040f39dde01a46b588e900d23ddc227844b1ace3584740805f0b2e270202fc069088e017c01280170ba64bdc6f990f7135210546aa8d651aae125c2548987012a12fc69d80f31aa53dde0348d689ddf01a46b584471dde26246b44eef80d201ac6a88df31aaa05cc6b44e8180d201b46ac80e301a60b841908d5a9be7182c4eccd69089e359a4e2c44727cd23a62fc88e893231f7c3db829281e7010407948f38dee1bc42b648e9888e039406988f30a0e23a403485931c4524be34386850c3e191a479c743125e114c226899111d2111c2a780e501a601b4011850720ea43544d79053050223ca4ddc06b1f3a0384069816f0442404a4d7c645241924be2a789bb0b2216142bd899d135e24bc39e89d8937723a422380e501a601bc28390dc932f1c54a00499191d2111c07280d300de26442838f36932323a4223844d27ce3ccc4c8899727da3c1a4cbc06d1e1e0a044cb499180da3c3c2a786451e0e0a044c849a9804a005c90b49978a9e26463a188f29317262c7d781b51d01262e0db81b11cd102de05b84b291d3139c2a788e8930f038401081a912cf0e548b3492f8e225002493c24b236123a63a189ce91cf004c0038df291b3186431a48d382de3fea2a7c8e711b2249c4d4854f01c2034c11080e3002e008ca038281050a504412e867d27f20c847fd454f8e1a0384069822100de01ac010801727f63d84805816911a6153a473c8d9124e038c07080d300da01a400b80231ba208846d693f90cfa0c846f7825d1b8209f49fd48d9924e26a407080d30442236407080d3044201a46d680e327f6239c4b38321137e0c446f748e789ce08444ba48d980de01ac2288f9711af05bc80548d39df250040a9454f89be01bc03488e311be234c2a784730cfa19ec1f088ef11ce23a4272861911ae18d41ff885b1dde2362493c92711c615f47bb870b11bd249e4d480e101a6005c011870d0442261c49389910cfa0974a0c898a924f24bc2be858912565004493499189be01bc03484730cfa26ec4e284e513220ffc2c48996a833092c06980e3064201ac03494191b6a05dc7b5541981c2034c0358069050a35cc110941782e6366a7b3c54b1ecd5056490824b12d5504e4ae831113554176037806d00d2372c80fd01f051641729f4c70b28014c06037806d00d2113c22d8dca9ec7092c4d84e1b84fa0a046f749b1a6024c4a4c3c9892802261a4d4c0e101a608840358069135226c47b193e902e6386c6c253e99ec601a470d8daa9ec701ac0bb81871c363d7a4d8c9b11ec6))) (q (q (ReplayFast.packedGroup 6 0x3462a27c02f003e054aa26c01f04b9512e09b833899071d14641544989f203b2a23c3ab0e261cdaa22c83310b5510626b82ff2881510e3878674a8830ae401884948de31bdc3788566a87f07cca1ec12b035150ee44494398fb620b419c86ed0a6550de08a8506a86b186c8cc54338e16159a5d9c6ab0d6a2ecaa18c5230df950be39c8a36a85b040c8f6542b8fba2102a14c0e70441509e39f8745181d50961c49153a2a646c2a10d421188a508e39d8c40a8431cfc3a48ce8a7e31cfc5b74bed873e2fb2637cc6f0e921d2c9f84c6f98de1cf439d8c6a98df322c3a38c6ea83f08bc323541da83a1d243a58ba6a83b2dd43a38b7aa37f19d433d843c9a6f46fc39f8d36a37f46fc641541b81c600caa0cc4f70c19345ea0c874b0e92345aa0ccc690e8e320a377c3270e0a1864377541789f2100c2595413881e504612a8646a60b0d9c98253fda7fa1cec3a48b7ea7fb2eec39f8b7aa7f707ac07653f98e8a31a29f8cd1d0e7e31aa9f7c73918854fa611a82fb05714f9e06b80d5057200b40d34ca18e0e1cca2c3c5850b0e15cc65053e589921ea291ec0fd24794af602d92bca38703d48e151a983c246a23b8c0650ee119a62628668a71704340444e9b9d364e2a98ac1032629439e25d90e6874b0ba41d2518d81fa4632857c6f9215d4ac608992b0a7bb0a1c9f753c783c64f1a37fc3790dfd4d662639358a4a703dc9295345822e4d129a8c2f726a1169e28885a6a31f041c8c742a385d20a8a44ac1011129224e07f88929123130c448488f897e223a445c1e911152216175888488fb12dc23e45f383ee17ca495c1f712554e7617c90fea6e307b40b243558e220d529a9c0fb26a5087e0f8821ea6d7043c440487781e221da9afc64f12e104ce0fb81329353196c4d448d385fa234a876c1f721d9450e34b9142a1e70bec87953018c9e1d32974c09101260e22962c4dd05fe03b26ded2c51b7a0a1481952c584fa0a046f552a78e761d244c25241865a0d7a90bc145270546661258636a323092489fc293262621543da5137805a006c12e50b3805a0e4411b83950a3e06a2857c3910726450a82ec1072321407e954929ea00b123c92c4f9f8df60d8a473c4d705fe1a64368474d91ce1d327cac22704fe09a27c6c22b27393dde388851f0bca159a777c5e526213b2e02b81549d030fac99c4e07a6e23f4a2c8c59126d63ed20c1c1831aa132fe08b81130c2532ee65d8cbf0d52331265dc6af0d5632ea562c10f064116ae1f583e9158904ce09985aa9beb089c17682689be704149624dd38a3216c26d3c1f702ad362607b84bd0f5135ae37e91f1141718ac0194a01879a493223ec3c9093211f24eec65f27a5276611a913e93970bb48c249a5a03e0a144d249c5a55e0ed22f9c4d50b5a17ca4e0c62d09121a72367c6cf138227dc1258a009383091c1248a0a8d9f27744f7824d13bd1b3636680eb0d9d26a637886f7046e0bd413d49a38f4e1eaa4c3cd6902ea3b423fec455093e010c07b84b9078e261c9f08803232a1ff441283ef0b1213a24c3c455093e010c07b85790afa0fbc97484e88eb315e42be858319c519a604880670a8e078c3ac93e08a9f022404380d9003e10f202fc64f27b90096035844700be268c012854f08a611447ce93e700d600944d1805f0a9e114c2288f9d0cd23e7c30588df82f63d82334c5b90c1e153c229806b08a23e742268f9300da3dd43348f83050a26a472c80e101a6261c7b782c31ba608622a7c06b00d204dc0368d871aea113c2258d851afe19a46bc854f13824cbc6c48547130e35cc13e88de938301ac0348d870c1626ee0be8d709357143c2984919844e24624c9c59b0bdd24ae2d681a891a70e2c89b4899a38e1f0c9b14591836e06c4737402580be05a4012454f8a9e234a012c05f02da00922a7c06f00d615a497b85b90a9e16442c2858b1381009603489a300be04dc07080d302ce36b40128e0f0892388c110860b0a864cbc71485531326051449544278de61bec1b24025888e268c034805f026e059c6d680251c4603840698219097201b40348dd101c6008c0e781c5072e0e546a78d990562023c01f80f71bbe0b9c1158426804b01a407080d3004a38849fe860b265e38a42a98219038a22646cc49a981a6005c254935e9347017c4d18169135100960128017094643dc97f8414935301bc03581811f2d26961409030933b005c0118256932b05b46c04591932a16444ce49a380be01a4037806b1b0205b470c495d8dee15023c4c84f0f1124461cb821889db1d5c2764909872a06a246bc8350fc60cfa44cc5b30b3a268a079c0f31bee116485740f388a6112c6fa405f80be16e4997806d00d601a40118d65121203cc46b8911098a25746f78e231b0e374408182e10892154c7078899135e4f0c6e091751313089c13e826892bb16e499784470c1a2622488c06f00d216e4997806b1c2e38646c085fb0a9218344d248d78b724cbc037806b122226a446b845b1f2a42642a4895c91af01bc2dc806b1f2e18349fe88d6922316e422984510c1a26ea484c05f0b7201ac48489c51356114c4888d6b1da1244602f89ab0aa6359448489c508a6272c2dc932f1222257479049cb8b7201b46b58f109357017c4e285b900de01ac4d58d6b1d9526ae02f8909138a16e403781771ad63ce24aec28511bd) (ReplayFast.packedGroup 6 0xdf4815507987fa4f62813c71528613a6eaa090c09d2b3a6c83c8e950586409a83ec09d2ac140a674c907d1d420b0481b4e99a0520af41618e98a0533a3415f9028aad71c9c82b556981a2037418c5541a1b21c9c86d41a5834a55029d7c51f275d559e17982f90d3d559614e8384a4a7013c043498783e605920bfc04324a505ae4c3817f02d6361aab1c1f522cd21860168860a0e741cc7108285213d55861e7803291bf237caafcef91ad205bc76848dfaaba237c6c3555d82ce05a46d6555b85fa0ae2aacc68b0549555e1ed848eaaab0d8c1af81f902c9549e06a9526aaa70c0413d437b86e60dec5465271860a1b5a3ccc11d24e21e641d2554989b210fa9eecded212a113484c501daa923cba6dbc71719c61bf2677ccef1b6e4f7480e5551848e0a42aa7c247236153ce1b19207825e1bf26f1c0d701aa0ed2671c32f19c5371e02a920699df371c6f14ce3866200ca280c4cf0a0132ce181827a8b2b163c2ca8c948b7f16fc6774af5996653cc671437795ea0dda6e3c28b04fa371aaa6c7190a460cc437e54cfa1d600cc0a4853c960f1bec1af436da99e0db45838bbca99f32341b98b7e86db0db4a674bd98b162f62aa4d5491f151176271845caa970dac54e554982d2381282dc1451df1324e2c48c929bc7416c9ee8de2aa2f545c37f836f1581551e09381290df955160f783b4975308840e94af595ea31b41b88ab886ef2ea454b837716e9550e11591a8aa83149c2d8553f96060da46444b89971213845c14cdb8e365142651ccdb0b1a328a66dccdb0b02326aa9ed53f0b1a54f2a9fcc350b02304aa9ec5791829328e2bc8ca2968714942484485895e4b2c242911e9673163c2c1874518692cde59b858b0aee2ce259bcb430afe2cdaa9dc7410e8a3084628857518812cc6a9d873f0e762cc2a9dcb610e922cd26ebcdd7066d54e61c3871c920b00944824c838e82320aa9bc5b50bed54d6126824b151154ce30686150bc24b92a98c3cd088154be444871caa5b1d143a08b30aa57143c2868c46aa531d043a28c40a27301ec6e0463b828a18ea69ad1392099321669a8c84939f25f43a489ceaa4f03642fb55258e7e1d24687552398c61cec62f5333a6663182a4ac50f292925560128954aa4313ec27980ec94171c5437e86298c52282aa8fc3f90a815476018825aaa371bb42d04b07960e3232a6bc5b929ad54661b39338aa2f1bfc5be5515a2ee4c4aa71c77309d1226616f8898a6f74dec29a5489a9c61f62a22c24d29113a061f583e9191d2076a228e808943207425055138ebe214aa88c7470e963102a87c07b052921f643e8534aa1b033c42585c8a9170514a45550b994254042f751eb813a47aaa44d489163133361f48cccaa1316f42df8cecaa0f09349d1550585fe4532a81c7db0f1554068a684dd194153fe00e802d02a553f626b93c10929512627894488d231a4434754fb806214a2a7cd2a9088953dea22863c99c31d24670542ba8560ce2a7ac7491a091d6601887588aaf14342ab4c938b2615f46494c9d8b1a15e464e54f38b263262a78c6a70b7251faa77c70f0e6153b608a822101d21412a75c30f061a2acaa74c311163d539e187830d156d539629086fca9c7452c2d054e189ca138461054df862229f29bec14526f95376a6d8b29062229faa6dc30f061a2ae2a6cc4d50921535e353872ea987143c2d0531d803a00c420a4cf38c3e4c7266cc01f0166103ca2c4cb38b1216346594af586da0da457a4759805a14a4a61458799e6161c2ca875919b133cea6c94d719e5536666a8ce30afe3252a6bc5770b163272a6acf891bf605a47934cf3996615d46794b8189ca139c5c054d38926534626a84d728fd533e5bf837715390cd6199833500655336312823ea997041c1105459a8b212c2a64c4b10216141aa63c4dd0e6153161e78490a9870ccc31286fca983091c19b54bf84820cfaa5ed12304ad52ee04f82c8a97300cc1998d6aa96f41547b68553209d52d602880b8a967082c0dc5479849a51e2a58c6eb067952be017801f029952b638b862b0df952ae2e285bd19e552a603d818ea9471bdc37994a2a94f103425954a5865a4ec2a51c2770ce9528628c853b25fe0f3ca4fc059082d52763a58a64a9071c5437e5339a9064ce2a4dd395067d526602d80570a81525e196870d0df9507ea0f82b2a92b14445a15493865a0e42a48c24d049629caa47c1450a65507e312941ea91b016c20c52fd87d64bf2a45c58d0c7552261258a8aa90f1cfc50254858fbe21649895483a7260cfa583c369160d4df69be9216a90320d43c8818ca8ff1c1c39753c187b64f02a3cc24b14fd50bea3c8745285d51f61258ac2a8f7132c30653f9821602ea68ccd190e864fe2a3cca6f0e7e28d2a3bc6a707361cd2a3ac24b262551ce1d594718e261ccaa37c3eb227951b61ea84d3092151ae86390c508924302a34c74b0e7a2612a33c9c925bb4b7497454658946132c29d851b0a321252a31c7110df951862658506a8bf1c2433a545d8e2a19d2a2dc09d21d614ec29e83cf029200caa2cc495099612caa2bc20b14595156092814ca8a74ae4307442381ea108a9f7d3ef0e8e1d0467153ef99c21d0c6734ceb99d61cfc9f74ceb988a1d146755451a8a21d243a2874b1a355146a2887430e8231aaa28cc890e8e31b268ccc850e96)) (q (ReplayFast.packedGroup 6 0x1264ae2868b2c8b208c409847eac8701640aa55c589325712524c77309d5283652481451419581e0a2814114254bb628792ed0b3d5646ac882110416278aac8cab9041227b2521c27b06c928ee0889590947328e4521858d147528e62c08579147155865469491157532d6ab08c250e9632d2ab0c73f0e7a3062a41c10f01114f4634c84aea73f00740188418a70f18749c3538d8a2e520a6d9c39f1b6516462c89606a4d3102cabe522d803200a412e49798e8a1d044bc469188f61a442cf4ee185820afc77f4ed7813a026c9e84e95a4d21a8273bd38d1dad39d673a8fa3036a3b9a6eac4bf273d065eaa7922d2ac1064e0c9819722f935160da8e769a8746f48d8498b93163b826a0cd431baa350415e8d449bab0afc1608db49b67025c04d8e949b07026c04c83ab292535de6c18d76930326043a489d29a87350c6d982c31ba926464c8833aac830c8c94f84ae92bb102c4ae92f4ac7f28148cc89e2a75312cc25783e108ea4ea2a3cc09b013a4962a08c4112821493e312825325e944469b489a90d3d2e963a08b7a962716b4888426d844e0a041364a6994d2092c4fa4a97952e2e941248b1296a3016c927841895e351e45a8824715e145de37583368c6b45dc31a563d98861d04620563b85c209aa64ccc970e823262b1cc4a925a558de3b680a8ac6b07f43075633949a051450856318e2e0d92b17c6270d3d0ab615682af04b550f64c385e5287958b631386bf0d3d58ae0fe85eeac5319d41a986fcac4f0ecc0b243db87b616a424a5625aa8e00cab11c35f06c607e4a7993b102c958862da8da70b5d587e6df8453209d491e00e9246ac3b102c29d558189ba5602b0dc6bf28fd55d638885eb0e6536060308d8086530ca419c4a7994f20c445a24d8180c6019c6c053d783be075c6b8526b845a483258dd47f24d645321f8c3c908fe4f5c1f84049809255d2584cb1b1612092c53856198706130c34591a9041e2f3ab0bc51725ee14ec02c912caa27143c30d83eb0c6a11eca895615a5ee584602c853a9f5314449bc4e63ac22398c0da8fa8a3f30b0c07a91a30fa247e2b09c125025216c2ac2c09b05fe5612b08c1b71cc5583e0db81b11cb92c1e3798b06a603131c980560d81e201f2b05c6cd0da21374399560985fe0ae27d6c4cd088539fe30681150c1d2fb66288bed19fd399e73381b5036239fa733ce67036e3eb2770cee11c813b6676c8e34ac0f391c77281b31df13b7e76f81b31de53b8677a81b31dc13b6676c81b31dd139f671f8e351c82131c11383c708965662731ce7d0362398a7c4c44b078e08ac263959895372be454d824d15112ebe1238249175d3dd61428f748fa7084c3d287d282e33e24b03817302e237eab03cf891af606246c35603ac06061c0b78f82ac07581c6bc55a7ac06061cad3560782e637bab02c16f1ef5580e6e081731ae53e260c3818502de3e22b00c45320610d3e13d834f046d57fe7c18d7908a63dfaafec02b082d57ee2358614abf3551c0a655f7a2464832afad3650561456e2bf870106e21c748ad94c0abe713549e64d5182e63542af8c53d0a3a0592af7c235241d06a62cd81a8abdb4d948a055eb8cb61bf27a6c1db1e9957a620b802f02993d3e6b78f5108a63d3aaf3c14d02465796af2818702e635baaf2cd9902de3d42af1c0d501d2140aaf0c4cb2989576600d95d8abbf07dc0d355dd8126024472f55db897a131c75947bd84520af43de55d9805e105aaebc16702e238ea18bc2df062d297e52f8211145d261e0958986abab012c89655d38096054aae8c10d0441573e26983d508895736007801322e543f617c91f321f949962279264ab97132435e55c9891616d2ae3c5d70b6151ee2ea947b0b5d571625b84eaab87135424755c18df61bd42b548498b9206843c98848ab7f43ac29d52c38a4615b28bfc05b20f900162f292c280030244000800522fd56f60e181eb034e008496a52138206484a40cc7c310311de60308778918f026c04b82db118d56ee3339292ab7313149f055b78972152c9f055b5821a1852ad9c09b05f603b2ad8c4bf079610a2ad7c2b5056208f434e492b825624aaad6c69923cd56ae08584cb094a02ec00f848eab53188434f480d905a2032ad3c16f1edd4dde1cd9376ab4b03ec03e55a3a29206e2ad0c4c7044e5662acfc3270ea1567637c8364ab37257432354418ce632ca3aac2270eaa37d298ac2e526290e960f083a4a81b1a64a20534588ce4d129adc12326e1108e033842288ef025423b50b3866642ca8c9c281281909be327935b232609baaccc64f230e017aacbc04d22ad223644691b6ab2b1c1c39783051941564e09f91b6ab23012c042558f82de3e5aac6c70f0d961cc2ac5c51103361682ac4c147236d105602c8414ab0f178c3085585822a46b2ac1d15d229246da8a7c50f028214cc8a7915cab030be49a654d582d65352abfc69f21e619d2abec097013a12c2abdc323253e12aaabcc1610ada55242b54ba98132025c06880db175155de3ca8785278955d608280bca8370374a0d46718ce21bf2ab9c50f0a6955ae823956b20b1545e28c851d22cd539606b9428a95701640a945bfa95616fc68346ff8e3253921bdd5170dfe0deaab8c0d101b60882ab7c3510df955b654a847b151d558614e82c6aa83174c98881c50c1d4c462e99310a863) (q (ReplayFast.packedGroup 6 0x39247228471220d020608691011c7e020471a91331c9657bc40893e1101245d4434536388d24e2a882d2a9087d21a6434822704d209f49ce8e3890d3486c7194501ace638c2276c383034510de72586dd097a040c32482dd01d6151421b85011c5a018c0f2800b1c6a0bec3368e3726c6213435c86bb0d161c9c7218e4909da4c8a005c1e500c6002c402918923460044138400b801600349ff45018872595a276c439052e5a1c72585450c92024c16e80d70ac2174c2d68e2d1c5e018c0ef942d1c7213b428094d91c8a1a2436e810310d113b632485ad1c5e50b471c8e4701260b7406b849709da4414722542d85ba0bd471a878784561e1a276c1df00c61b74081942d0b2613b23c3c2710f0e4f12a16c6dd28595a1e72580d7097a131c26484c31c8a39047248e432c5e10dc89785d322095a160428d3aad074cc469d568183b2076c930567f86b238f2903c12d240d59f611482e7050209aa8bcd17900f959ee71681751c7559e62b08e48acef119c72256758d120ae2b39c1731c8d59c60268e3304fa520c71c566f88d20222b36c4690cce4c5c21f566b803202740688e43010a11c4722846924ca3902b32c069021e03b2aebc34706b2575c716566388a6391ab25ce2f06fe069aaf0c09305d22012901c2e105ce38e49018e36ab6f0d3471a49a9851e26a471c5321a3e24c82a1fc18b1c8d4c6e1db81e51c760d347165265abc204041e58067096e025403492651c7257bcb318815104a20140ea81db03ba07640eb8e3d1c9238b4717931b2c96391a98dc099096e1b74725911926361a24241859b287e0e540d65265acca392495f93351c7e043c08084b70446391c00d9265104a4654ad895b70a8a38b4b34c1fb02c9599695f9335020212dc30084e9104a46543fb95b0acc74654ad885452cc607640eb8e2d130e38bab31d5ef00ce025425b810110a2208408084b71c8e499499a964f88de494aaf7c2dd05be0b841728e371c6a57bc72555e1889238fc02795e090df09f411382e10972019c08180d909ba135c7248e43012a21bc71881dd0c022144410964f0892440471f564f897213a4880933490df1704b31886e932f170471c8103051600ec03e87612306593c71a82e1132d593e2e08e3902060a2c01d807d0ed220a43b387d50ec2200425a96650c92599c72584dd09ae392472180952b6215142a98e2d130e0d647178e3d03c2593ab33ce390516040c17286dd26d20c5415e8e36accb12d408191ef1c86135c72586dd001f003c2775663901245d41344081a266392c08683030cc2020413d5133a266598c71c5133a57e38fc26388111c8e4f844049175226638ccb3282f521fd599671a82ef0c9e089c1385663821a088c08691011c7e20442638069003e013471996631c6a0224723844708e24f847228803232a1b74081919b104a13ac2778497093a17ec72481f109aa5364ad98689263238dab31c27d2caa193c404917527bd45a603491fb240238d48c38e3690df56c4408c545102238b40f691689023152c72347f78a8e391a3ebc0fd00f917ce027910e8b83113c7234317acb638d4081881110421fdc3eb886f232a2134263806708a213bc007864926d24d8471b830126c638f40f28e2d062e10be1a68e3a862f0a3c1db8316801f1144263887b23de10bc0078e430b8217cc724566189aa0f6a232c3cb0792390471f84650115231604988c4acbf09f41428e331a765976b2d910b1c89596e32784c702061b74aed8d3b2436391c718964b089e20948ca842b085e0f2c00785471c8624ac72456598c9e131c8ca91a30856004c02f55e1888e021aaedc10305de0a142289300a57b128caf052138b5a44ba8f6c2e122e624641158e3311a638da4b3c1e903c239242d68e2e904f213441348378006003441b492b83aa07640eb8e2d1c5e04ac2d68967125517ce25c85f310de20448ca88210856484c1e28013078e125c8f68e3e8be70b9436e810309721ae435d86890e46576c2159195104a13bc2fc85f32579576e1e2911f0b5a4af671781e103be498671e83591c5947b617286dd097257cca6c85ad0b521a2471792bd03c2077c7198e3d1c5a0d6471a864f04fa1ae4930826a801f0f2c72183c71c7e003c1e282e50dba040c25c80670efe1df48f688290fee1f0c24b84ef2bb61ae4324864f1c6a596472495f30b524af4719931926d238dab2cc1030dba13bc2fd8e46abb7125c1e58e43078a1a24a6c85ff1c91461ea418447257e38fc23484711c82576c32783c7230e2212b2bc2f1097a10f421f85450ac219247248e470e4e07a435d90e7109621c2b2ac64f078e131c21847d3a5e646d23e7c7cf0776076c3e9537587160e5c8a051d3a78a474c0cf465d8cba4dd2b29c46313b92bd657a8e0f08a2435257ac449089a388a2cacaf50b2e16527acc6050bf63fa276ecc4517aa318c8a78a369cc7398c76e4ebf8ab2157c11b4da39b4636b47fe81751ec1368e6d1817703163d62726c1770302061c75f42c19c9a0b0415e8e509c9b393415f8f6a961f310c51a814716f927ee2b286fc82c7058c38c856a93ef2c3c4fd814513ed2c3e09f8141161d594699a8f32893b594479d849d1c89594624f84991c85593e1718778ac9b05145c3544189b6510433980310889592e25c8605089e13bab24c01f087d591e0288154ab8b) (ReplayFast.packedGroup 6 0x38dc34c93e2855b1b4436a86950e521bf2138c4bb098a390410dc66f2cee4f4a106c021004e56dc077969b01da134472240c5825638bc0f082cd1c6a031c08d8021004e00b4adb8e4b04e203bcb4d80ed1c8a133426784cb1c823924721864f0e4e16740628871102e572c44781a18d124f8c71b40c5ad3639142678e490996390c2ce80c50f2e212c0d085cd035e17e4106821b1c6109c6725812b1c5e07841668e3500ca0244063835906ba033c402884b232a09c42a282ad1c82193cb2a9359086238fc223801322e6494c03d8d3a855b15140958e2f03c200bc01080272b6e15847248e470e4e222c873859b0b3a3914721929f289215ba138c12b1c5e024406381e1059a38d4032835d0efe206c3be884d22ea00bc1388e49055a193c72095cf08825a1c72184631c8a167423e8e3e855b1c9c1668e35018e00b4ae5868927c63e3471b4271859a38d4032812b1c5e024406381e106ba20148ca877d22ea00bc94a8e410c9e0ab471d89cb04e23e54b2f8287002638cc71c8d3b0856111c88142ad859a38d43278065025638bc04880c703c21df48ba812f025a006c01683511f1a09c48c286fd1c6e089cb2f93e31c6638e431082ad26810d76096812b0992131c2618e491c82390c89a95ce86b31c5c3248e4b025638bc0f0839b059a38d40328091025e04b4063811b005e006c01686fd0c4e187c9f18e37072208ac1c1835905460a9c15d868b1c860d7406788c50f2e068c12d859b1c66447c1248e490e6e1c9c600435d825a04ac0178021004e56dc25a84c9097a131c2488e491c8a3904a24913524990d6604880c702361f048cd87970eee068c26384c30b3639048978e42859b04ac7178091025e04b4063835d06b20d3437e8e3d1c7607843368e4100ce0e2c16686271c9618049f484c71c6e0e0c338877d0fe248dc1db83b91c7243fc7184671a7d238dc00d8021004e56dc077969b01da088c72284cb1a76390c4d4868b155119b6096812f06ba1bf4016866d04f519ae241837f2ce90e2e016827a818f031c1c58e4b05e238f41ac83471c5a38ecaeb81752d211806198812b06b203321c5c0c705ba00b490742cd8cd619c2066c39313b20e42063ce3505da38f41708e392b6e009c16e80c72cca34ec0109351019738c4064c1871c8d031e71a82ed1c7a0b74adb80c7076a0b9c71b82ed071638f2063c2ef1c96135c72184db1c820f2c26e8e490042480c72282e71c6e0b8471c82ed1c7a033406580c9018e0b7408d802d0e461b1415982b9059a0dfc1c78e331c5e089c2ce93c70f2a1e6c00a884f0076173469d86012d31480e1778e4b2b6e1344901550d8e561a5c37e523d89ae1a549ab512983d20d2471e45c9888e17ec25d969b1052213c27484970ade166c2e48cc583ce07a47168e3d1977062c657c3491c7532a6adb81648eaf018403785fb09765a6c428882122525a8424b809d07aa134c2b7859b2a1a151422287570cb2006c2938db68eaf01842fd969b2b6e54342a485c782ca38b2175d23d1d7e392411c8e470bf6392c11a8e3700620074175843f2b76111c2348e3f1a7610d4991851f046e15949984435897a137c721849d2d421a2c1e4964485d7392c71b82eb01265a6c06c84d3086a390c352868b2d0a17ec25e806108b632bc8f092bb1976331465484ef0b8e1d5a91ec031088a573c9f08441096a13647218e4b1c9248f471a82351c6e1a2c23484631c8e34ec71f93350bf60f24b229128a47b136472484b5088e11a42318e471a7638fc99a85fb079200f4894923d10460a044098e3308fe08bc3458e36ad0f119c9265673865e528ca5655a5897a0bc4402511b9c7a079471681e11c5e076c71881c5223548be0c38e30a32f0bcc9174811850a5692359c6492ce519a630081dd1c8212e422386690c9e38d4723968710221abc44a46698c02077410085b91c820f1c25c84472d36137cadb842b100e46544258825112a391c30985472d0e172435987270b36465c3348e3d0126269c7178e370ad20e3c0d6556f866204bcab756a1ad36137c721849d096e13a28d6c2f923595a7e1a6933090eb020469d8e3510ea3e261408e3305aa0c6a43ac6a71c6a192487f831b05e60aecb178e3710ea3e243458e3f257a390a8cbd69b00ce020495f8e311c7e07742249196aab30bacaac569da38238d2b39c64f26d238d2b2bc111011156deb2b8e312b6e38f40fc96731c5956deb2b8e312ce638b40fd95b71c91595e0409656ad3703f40809690ad3302047185697a52638fa917c2cd245d5a569b282b8a4e70ae424a837f24e55a4e07f80fb2d2338c40408d3aad1f1404716568d8cce09eab45c16f1c595a260c48e46acaf595c69d568183ee1cca280c0810a0156de72396571a7602047188173031238b471d95b71c8e595c69d80811c6205cc71681f31c5e03541769680ad0f151cadc85cf1096201ab40c1871a76440471f808908d211c47208e45020219a2b2bce472662061c0f68e30a85b0f5c2a0431d859a0c721edc69f07b54ffe1118d3aa7c3136c222536382264882899c4b7079211fa73ec0811c62107c2378e471cfa44cc0b98e2ca2670204718834d10d3062471d4811878e040425c8067104a20a48ca842b0c924da471b809305d65a043bf4081821a4d8c72091331c96020490a8e388103391c04084c50972))))) (q (q (q (ReplayFast.packedGroup 6 0x392c01780cf099212f47248e45055b1584b4340cf825638bc0eb83a5055a390c10d8e4b041a009c01095b7034203b407782cd1c6a019404880c7023600bc01680cf0efa1e5c426838b118a1af471b868924e50e961ad8e41055a390c0d0812b1c5e024409680c7005e1924ae7843f226a111c949846708d2391c7248e3f1c8a1d5c69d438b825638bc0eb8091018e009c01095b7034203b407782cd1c6a01943bf882906b639041568e430436392c096802f0716192435795cf087e44d422384671c922254722438b859a38d40958e2f0122031c01380212b6e068407680ef041a46121adc21b1c96083401380212b6e068407680ef059a38d40958e2f018e193c263835a855b086c725820d004e0084adb81a101da03bc1668e35025638bc06384c3055a3904327835b86b638c40eb838a86b703bc040932b0b824c0469d42ad855a0684097812d005e0d6c222870f22550d6e15687230436392c2618027004256dc0d080ed01de0b3471a8065025638bc048812d018e151489a8e4903c61674067884b0ba10ab60b0835b1c82086c72584c308ea083401380212b6e068407680ef059a38d40958e2f025e031c01784450c920ab4a9b8e4886b7086c72582cd1c6a193c1d2421b8436068436a812d025e031471e83b906b6390c324866f074a39021adc69506b61bf21dcc21b0342031471e812f025a197493843a5841a009c01095b7034203b407782cd1c6a04ac71780c7097e0e2c0eb8e3101024cac2e0874d1a750e2e0489184855b02440f191848437083401380212b6e068407680ef018a38f41668e3500ca04ac7178091025e04b4063811b005e00b4391872b0e5a1bf472481e30436390c260859d019e1dfc3cb884b10364f1c2e8837f0a8a0ab415c8e37118a192436842ad8d12189c24193e107963902106c027004206840628e3d059a38d4097812d005e0834720912708d234ec72382851c724d44917420d804e56dc0d080c51c7a0b3471a820d1c96597c71c966507150836017812b025a04bc0d08027004256dc07682cd1c6a197415680ef018a38f40328e2f0122031c1ad86fd0daa1cb472481e30efe206c1068e4304371a5423e420d8796167424186890da106860628e3d059a38d4032812b1c5e0244063802701b212d410681a104360e9472083b91c9648cc26e84d71c8a392472181e30b3a17049aa80cf1042212c2ff84ef0e7617321dcce372cbe38e48c3838a874b086c1668e35041a068471b84b501b2031471e8065025638bc04880c709b2134c26d8e491c86392c0f1859d0efe206c448846507170e9469d421b859a38d410681a11c6e04ac717812f0716390426c84d309b639242db8e431c96078c2ce868b04362baa1c5c3b91c8a0b3471a820d034238dc25a8065025638bc04880c70716392c26e8e4903c61df48ba9204871708ac25a812b1c5e031c00d805f0c9e1ecc462880b03c60e2c72483cb09aa390a1dcc20d034238dc25a80d9018a38f41668e35025638bc0638027099a48cc2678e411c96392432781e3118908361668e35025638bc097969b041a391472584cd099e132c7208e490b6e390c327859d077234ec07d80f91c7238c4723845310ea329c27a92b087735a6c72280811c6203fc9598e38834312d40628e3d059a38d40958e2f018e06840f181d71c9238c426e84d9099e02047258e411c8a34ec32785c10e9a0e961438cae834312d406c82cd1c6a01940958e2f0122031c00d80cf0efa20143bf879722ea465440d81a11c960e9426984cb1c823914327838b0026017cb2f83211c710e2e25a80d9085621ec1c543a5825638bc04880c7096a0b3471a8065019e1e5c3bf881b0342392c402919501b2046c00d802d1c86086c15c837f278e392426c84cf1c82391432783cb23de10ac1c5cd3b088e021210dce431c9612d404880c700ca1dfc40d8805232a1df4426868925e2086c2ce8e4909b2133c7208e450c9e0f2c35c842b09c611fa10dc4b5005e006c241848107960f2424b8e411c7e118c20b41a1896a046c01684db09ba135c7208e491c8616749e383cb0cd503161668e3500ca04ac7178091018e046c01681e1018a083410d8797071612d426d84dd09ae1dfc7208e491c86206c2ce93c707960e0c0d0848287170314097812d0cba086c3cb80c5041a04ac71781e1059a38d4097812d023600bc01682ad0aca0e2c72183b927c6447c71b859b09d90e2e01780c50aca09c4720820d025638bc04880c703c20b3471a8065025a04bc156877f1036086c3f9802d07960e2c9f186d71c6e1c8c1d2438b80ca56dc34484830b36180437e86970715180639485630bed1596062820d025638bc04880c703c20b3471a8065005e04b409782ad0efe206c10d8797023600b472486011c8616749e383831c6e4f8c34b86890dfa120c1e58e410aca4f82300ce2f077211f62d884948773019434486990717550c71b42ad855a392426284c11c82390c1acd3e1247a27ea156c2711c820ab425f8e4284e315849f0421b818a08340958e2f03c20b3471a8065012204bc09680c7005e033c1388e49043612e425b8e411c86158433795ce843700bc096812f018a04ac71781e10122031c1668e3500ca08340678027004256dc25a80ed04e239243d7802d1c8a48640888e391a760a1410d8e41097e390c156864912e6) (ReplayFast.packedGroup 6 0x59c471a4601842638e495f8e3f021e02047188669011117fe26b82f92cc9154602f8ca88a9b084c71c810f2cdd084e04082131c82153471d96891c61153623480890a9e021c06c855d068a007c89342138426593c71f43a3810238c43028e4684270f1c22480811c6212e4af7969b1c8e18144348067010238c402f95b702ca0d242a28e3d08520eec40391950f4a1fcc4028213074602440d7964a8717013404340f99c82036471a80f91c66153472595db1a7639f404440f985c2019cb4d84b52cb6392c26b84dd1c86392404a83cb0b8203e440291950fee10a207cc1dd03ce38c47168081071634ecad88809101645d43b480f88a9b0c2443789971a750e0672584d71c86137472485c10796025411280672d3612d4131822d046a38cc71b82df057a17443be880511321f0c8ca9319085210ac34685510a9a154c3298e2d070259fa2e8c1e703d249820c2c18509b60bae175968c830b0614adb93b88b9b56dc26c85cd05ea06149dc45cd89b238e42e6843108891736723845b2d3600c41e283cd07aa38fc72184b726d232cc71b8e4b0dba57120c2c1131c62061471d834d2d1517269b08e328b8f00ec077818700fa38c414581131c7116de65d93308acb0b843b291a3019d14061e6969309de1b74b298e4a88fb1da419195cf0a8a172472484318ac24cc2217ce4705ca5a4c229969f1c6a597c98043b988a6116472085f11c7d0ede310864686a300ec1729693260201f471a876100da1eecadb82e526324c0471b95b31c69032e1dc81111a7610bc71c83b706a2032a1dcce47076e10bc71c929d1a7648bc1a8c4d12b6e020408a8d3b06a20a1423e8e3486a3391c08a969309a210c41a88e370ec21eec2808e3506060ee21a8c0811a76134402f95b70aca01f49988035007a00ec0b28e3f1c660d441a2846b0c8a4bdc92e456588b2114c71f8e410cbe4a4a280d183240910c60408d3b022a134404d82ff24424cc21dbce3b076e11c41e0d43f1a750ee6adb806d0cc256cc9b086d11c6e38cc3449318876f10bc26f83b72656044471d84311a750ede71d8e3909a256dc72383b7077203b404d8e37078238d433086d50da244242db43c19c760a0c72392050aca0f0471880810a0116dea3c867e8acb0a0c17096930ac90edeb4982dd060a0bfc1818e3d1c6e38d41db8283240a15968d187d106260af4719910b0a03062c69d44ed879a594a23ec3030cc24ee2232d43f1c7510c60c28e30885f4acc69d8e47273a48ba1dcc06900d65a0a1c5c05f2b6e498a1aec3cb09862004215864f1c6a1924ad8854500ce1fec3dd809500be56dc1ae8e37111e1a2c2cd838b1c720bd413d8225054e0dfc1c183a5a2ce38ba1c5c05f2b6e5a4c42881e50b8d0d761e584c310021acc215435b822e46b21acc4d5162509c696b95cd0861086e9218e48825b1cb4a9340f9800e01f2067c2851022001e003826880bf017c063ce2d0a025a0a062c4d909a639242ce8e42818719cc22285452789017e063811b005e04ac096812f1c5e024406280c300be392c17c830505fe0c0c71c8e3d1c6e38d4b49838300ca033c07c8e4104e239241ac8e43278e13048c040f9818a017c72583031c6a03e417f8e370036035c17c8e3904364812166c2211c61086e14293fe81f3031402f8e4b060638d4032812b1c5e0c1471e82ff1c6e0e0c11582f91c725a4c06180eb0122031c08d802f0f56468c8cd8793100a0a9c0d184bf0d12086a067c05f1c9604bc096865c80bf030c062812b1c5e0244097812d018e033c71c82f305ea38dc71a82cd00be461c69d80f90cc6390207cce3500ca131c3bb969b01f2391471888751c8d017e16687ab018a033c71c82f51c6a01940958e2f05e638dc11580c30122031c1ae877706b6390402f918700ee34ea1adc0c5019e38e417a8e3500ca030c0958e2f0122031c166835d0eee5a6c72280eb005e4e12166c12b1c5e03140678e3905ee38f41798e3707060bd471a822b018603ac063811b005e466c3c982a703461a24345821b8b36125472140cf825638bc06280cf1c6a0c0471e82fb1c6e0e0c10d8d3b025a0b341c8834d1c760edc54f42cd851e10ba156c6652bd5086e06280d72509033e06280d70036033c142965f1a76220472040cfad26030c06280eb025638bc048802f019e3924264821b1a760ab472082cd0c9211a421f42cd855a3904b4980d71232476c71942adad26193c48c965d1c65086e061812b1c5e0244063821b1c82193c8c2421b818604ac7178091018e0314075812f025a00bc1068447224d08363ba87790c9200f4b4b40cf805e033c25e84c71c8a0ab472040cf80ca5a4c06180c5025638bc048812f025a031c017801b0efa1f548ba80cf1c7a083469d80811c62224c36e92511c8908360618065025638bc04880c7100a0314075802f041a3904b319658841b1584222843d0c92111c3ba40cf81d60bf471b822b00be033c72040c3818a03ac06b812b1c5e04bc09680c7005e008401380c303c6075c0f08e491c6238f488c808126a20c047258d3b1c7238d414280cf1c820686b319300818b04ac717812f025a00bc0d0835b1c8203140f18e49019f15843318444818b009c01095b7034203b40678e312656086c72593631c7212f410680ef018a38f41668e35025638bc04883a523d9033e1ad8e410436)) (q (ReplayFast.packedGroup 6 0xa8c72282eb1c8211441098e3301260b3471f803d062e0a3cb4f8e3a862f020469d8451097a5a4c1a842eb85d60a8c722800f05f638dc1818e4b01d6020469d95bb0cce38fc19183f11c850bae00783031c9606141518e4505f638dc04983011c7a0b7406e9693010234ec22382131c660bac18b831d1c810c5e22384bd2d26020469d831706a310d43bc876726361f5498a4317845a01b40408d3b00be00d401e80331c7e0fdc12e42eb830a003c16e82fb1c6e0a8c7228093063a39041758316863b020469d86670c021734724431781020a8c20f84728547003c1818e4b030a020469d82a3062e0a3c71d8467085e390218bc44705f638dc04983011c7a0c0c72582dd2d26020469d846708d6390471f84c7078e00f403e87790ec207a40f081db10020d747248e2f1c6210a4721860b0a8a0d62189c4671c81084e049806100760a2c15e822900fa1d843b387bb0faa4c648e3821306260e7435688508547020469d82a31c82199c8f2929f07b21bfc1a183572cf50a8e00782fb1c6e024c1808e3d0606392c16e81852d26020469d8061098e0a8c18b8e43257a0f3c25190f70d1256a420b896700b61df471987c326310c5e00782fb1c6e0c0c725868b054603ac0c280811a760bac1668e330cd20d42175c0811a760a2c71982cd845a096a151c0811a7638fc226803d001e0c0c72584c705f638dc04983011c7a0b740c282a3051e10bc71d42a3ad26020469d877926362aba12dc05b0c8a0972007c06d030a5a4c0408d3b00c256dc0078e452316390c04a82a31c82096c25f83cb05160a3c0658e331c76392c9b08347069a0b943248e3d1c5a079440291952cc610aa151c00f1c8a01b4adb84cd01da00ac3338467253d096e0078e4500da06140408d3b2b6e096c72484cf2b6603b471b80cb1c961a2c151844706a238cc9b08ed711d90a8e0408d3b2cc6235212dc0811a76598c25f8095001e39140c29693010234ec0658e4b05ca17443a987790c9200ec2e4400f830a020469d95b70546390425c82cd0c921984332865b1c960b9436e800f04b60a2c1478e331c760c5c1a3834d0d761ae471e83431c5a1a2439386fd03ca39248c68e4309aa16a48f5425bad26020469d8435006a002401e803b10f638fc71988090c8a08b43ea825b05760c52007c6dd0972020469d84512d261d843b488011052003a166c2a31c82061418480811a7656dc9b08e3300760a2c21a87670faa599c13d83812771084e16f82128547199c17586672b6e136c9dc4185810234ec71c8431054639141668e3505ea199c0c242cd8546391471c843100de56dc1e082cd097a12dc7258e4305f2027407642cd8ca60c7471b82e70126020469d82a31c8a5a6c71c82cd00c220148d18f8c8ca738e4936911a87830c7471b822b05ce020469d83c1050e38ec1518e452d3638e4218806101d612d426c84d309b639247218e4b0ca644a40f38e2c8ca7024c3be87c323aa556218ec0811a760f04140831d1c650f061518e452d3638e4218806f059a56dc1e08e3b0ca6480418e84b509b2134c26d8e331c92390c7258227012a4f7c17791750cda45ca329c3c11c760a8c722969b1c7210c403782cd010234ec03095b71c6e024c1738973234645d4335865301da12d426c877d1c9219b689493c31c59194e71b809d11d6194c721466b9c6e024cb4d80811a76018417c82f71c9638f488d95a48ca7196432f86a51c961a2c47643c181020f0218ec31d1c710a8e71c95b7086213343298e3500de480471b822b08ce032c72582cd06420c6c17b82bb1c7a19ac3d587af2336212caac82a31c8638bc89085450646392c32c962f2646484c2cd888b1c9119ae18d80811a7659f4338465385ea199c9dc4431ad3a194c2188e41010234ec3368e430d7a38fc2268e410862194c3368e430d7a38fc1e380cb1c961a3433546bd88d61ace25185028d1b02047c48d3a8ce30b54719466d9c82194c0658e4b098e0b341e586690856200c8cd832106360bcc15d8e3704565562335c4c72b3256841158e33232e38da334c0812cc634ea329c6690ca638da334c6691c863904722969d059a020469d91ef1006466c11582e7231a4854725911b2ab20bdc8ea46699c82391425c80811a765a6c21880612b6e02748fd8e350ca638dc190921505ee392c71e911b2bc2468c442431d85e60c7221ac4510fad0b368e08e350c924854725864f1c820b3419184351c8a4d142f884b0886b10d4329c2f3064110d690a8e4b238238d43278e410c920b341918e43010234ec71b83f11c7e4a4c218c0eb06410fc634584df098600f422b849d07e218cc34142cd888e470471a92151c960bbcadb806f08ce118c7228e3f0ca648041668e371c92024c30042cdab6e01bc9008e37010234ec7238649059a10c4ae742cd9c8a56dc21a85f90c0a0b32329c4d909a6392472180950c03118c71f8e47088e020469d8cc50ead17fe03780ed005610fa2a6c23704f50e8eb3c8e2c84270af418a4085810a4c5cb244081ad1e02048d38e44810315440408e310426077472485611c8249944958e428427020471895b7042638e4087966b0a9a17fc1d18e4b1c9213548b4454d810238c472192650a9a39021d1c5b9042638e495f8e3f010238c4b3583a309be56dc2ff8e4b0c0211a49b583d51c8e184cb3684551596) (q (ReplayFast.packedGroup 6 0x862218c70f0bc21b24397426989aa09a2217ce0d0936382a1f8ce531f1d0f661ec83f115ad10b602c944f083110ae04f82c11ed20b0c7bc4429a55210f220fc0d724f10fc656e83d907ca2b321ecc5ab15b90f165068141027e2e4205fc107017d0f063878732877315bc1d18472874b03fc1dd83830f790e8e265848e871f03a49ae4385812a37521c0c4cd0ad10d7602893f886b3041c05dc05101750d46125949a863b16fc68f431780620ac415b82ff13810a9e12582a7067d0c5618a83171b420a047f54317851609f46ce43159fc2366c1428fde86270e3c09942eb881a1502166c29707090a9e9c986388547148421c856c84e3092c9d1426b896612bc134c3cf0929086e4849492841b08340a08145141d0836525813f172506860d08a45027e2e320d0c141028a281a0c5c09d09aa4d2a0c2ca6b027e2ee20c1c4f7096505e62dd8cfe82e33414a848d0e82d707dc8b34101865a04c2030d4d500c2040476381811af504060bb816d1ab903e637986fb06c1033e7148e2b0e4e3812065caf508ae3862064c47b09423ea2003c06d000d031e3b587610f9a21dcb0684e3062903160b88da2810307f42fa406f821602e2030c16b02f2062c0c1405f860a4d3a009c1012521004636686d509ae1a8a007c4a5017d002624392d0800f08b49904003818e001c00181131c6202040648d3a8007391c0408d3b0006116c0048e44800715440018e410ac2392472380811a7638e40078e35050a001c0778565104a002472284bb0bf613a42778501266a1b7471f8e431c96083432f847c8013391c0408d3b000e045491740039c72003c71a82e1010234ec14285510a8a000c3b08801230619a400480f904d6004c21640098aa215140018761100219a471c800f1c6a0b840408d3b050a460c72284b90852004c1344003810234ec71c800f1c6a0a142a88545000e03bc06980d100be1c640018e490ab6391c22985c700fa38cc01e82cd22464c8471f400385c2020469d8285000e131400181dd1c624cac2e08435019e002495287b28007001c07780811a76018413880f91c8a114492280030869003e0408d3b069a1192003c0811a764cc40038550801b0f3421e4007800e38f40408d3b0b6e391a003c00d000e39040f281e9074500360658e45034206140078e3505c2020469d82852d26004471f803d08ae08343bc8761001a460c1344011854638dc04d80cb1c8a06840038e4100de06140078e3505c2020469d82852d260184adb83cd0022201404a8e4309a64c940768e3d05fe03143248437106e111c89040c5800e390404a8e4309a64a4a008c2a31c6e026c0658e45000e390403781852b6e086c008843f264a03b421e8e3d05fe10da008c21b2346001c72084d31c86025400884410c920c4a008c0811a7601840c296930342003c71a82e1000e39042698e43012a1ddc3c98285054638dcadb8545054e38f4175872325d60dfc1c782691c5e004406281a285d715140c2800f1c6a0b84b4980811a7601840d080071c82134c72180950efe213c0658e4509b239248738e46854f06140078e3505c25a4c0408d3b00c206840038e4109a6390c04a877f109e0a1426c8e4926aa1f340658e4509b6392c36e87271126173c71885f9279d0a8e0d08185001e38d40408d3b050a5a4c93f421b810234ec0c2800f1c6a111c2b2420d807a115c3eb40cb8196001c72084cd00de020469d8185001e38d414295b70546083417593251c6e086c40a91a32409086e15180071c8213341538649087e0f1410d8e431c9656dc037820d05d64c9471b868b0342482423f42a78436390c72580071c821334adb806f0546083417593251c6e1a2c0078e35045606840c282e1010234ec142805f12e61eac8cd8813054e0dfc28184970902166c0ce83a4841b086c7218095062606140078e3505c25a4c10d8e43012a020469d81a1000e39042668285041a19241dc8e46862706840c2800f1c6a0b840408d3b050a5a4c8c242eb9c7a07a40ed8e49220e38c2151c0070625086e0038e410436001c720864908ce0a8c71e80071c8244840d081852d26003c71a82e10a8a002c7168e470aba0f542669127059b020469d818b068a38ea151c0071c82133403780811a7606140078e35050a56dc9928e3708ce0c8c32486bd12e638fc8c1803d0ec2204422c8e468437119c19141a1810234ec0d093308427197c9a441a1800e390402f95b702ca158472484bb0992068472241e789961af207cc64f0341001e0038e4501f206860658e4a81f3020469d8185001e38d417082852d260682003c41f030a003c71a82e1010234ec14296932b6e576c07c84510972392c3a68649042638dc04d82ff01da01ac71681e7112e018440287792346001a0f3c1e503ce38f2109c00f1c6a020469d8185050a0b8425c969308a21d3432495db1c96107c07c822b042638f418282a303ce38b49478099013a38bc72181e30796392439692710aca1a243df8815054e067424141e783ce086a151c00f1c6a08ac04984b9010234ec0c282e1050a5a4c030927c8427003c71a822b012612e40408d3b030a0b84142969300c249f425c80811a7611440c2800f1c6a0b84142805f2b6e079471682690f66460c3b08811001205942a292a4801f020469d81852d26003c16e83031c960bec71b83011c7a) (ReplayFast.packedGroup 6 0x5d41c98807072e177c0d585dd00023ed40cd8199aa4a318a0cac1750c2a201c1c985dd072e177c0d5811b0002151415d894f17aa25344a88bf5041204fc7da8ef9033206540a885170a7607ccb0b90f708da1e6c0a68f61201e36b4742812701e200dc19583a108f630243ce8ffb059e0d6c350479da3120b7417183b520050e864a8894d12962f8c3d482dd2a410cae25f84c32016406433785f082eb201c1c985dd072e177c0d5811b0002107c10c83b5021a041c089817517aa04fc19583a08a6712dc3d4432b8002201c2ee8393072e046c2ef8219021a041c089817517aa176c0a885170a7607cc0a681270e8a0cac607407d888e01f2194c1b90f3e1e743ee914b2a360ce20bac5df0bba107c1da82010356176c1948c63033604fc76e8d9903723b940f9879f225a1f747a88175236d0ca61948151027e0e8670383bd1e410ca60f992f7029a44b4093832886571c2c45b87f68653145c29d871906ca56ec83b411b8002201c2a2839707260ca42dc85df0bba176c0d58b7f174624dc5b48935126608248a7819b172e3ed40f992f7083e182c10c814d026e44b49a683b51fb603bc08d915d1ea23f2c7e9879d05c60e748a59189096e168a194c001100e0e5c1c9860f041e08040f681ef2aea570488a8ba316d2453c9d88b9680030e5c00088a51142521c4458a12841f39fc10c860e840b0d9c91a88208003201c1cb8393111e1c8c45685df0002378c10c8615040a1ce450f820f0651081645685df072e0e4c403888f0e4600046f182190c2a08141b58739041e4bdc4408329a46a0d2494e88de841f22b42ef83970726201c44787230002378c10c8615076a0bdc07180dd0e324bac0a894af0a2e14ec0f98ce30f361bf416d86431105081645685df072e0e4c403888f0e4600046f182190c2a0ed4180830505ee038c06e871925d6225428b853b03e64bdc1f090f70f3604dca57814d0d420b6c67181232a9a28c4120864306c6546451640018726201c1cb88ad0bb6223c45d80010a2e14ec0f992f7029a1ce439f8a350e161fdc44b95468003177c0d585b90a8a054446288a9143228544538a17102a224c1b58205041e143c2998f2f1dca4bb42b0883507423ce43f184bf06720ca4000832b070923168018ef9118a0e7c23248bb8726201c1cb88ad0bbe06ac4478545040222ec0a888a9118b286450a8a17102a224c1b5850f0a660564a4048bb8bb6145c29d81f325ee053409388bb0fee202245dc5170abe22de44b86fc915b0e4c1cb8807111e21a43068e7f0c1e08640f688910a8a054444988a98e7e22565148a251012119491a836710e1224e40a8ed123a63b92447c893111e22b451088a91115224e45d88b71116296a447c8930bba176c51b836b111e293c28b853b03e64bdc0a68123024e225437e9077112f196494948958e1650ba449c60d1cfe183c10c81ed03de55d451b836b111e293c448c51721f614ea447d60710e1222e38888858bba1cbc39992ad00be4dba440ca59109e29344388a1e90f71d2460548758e8a213a438d3f322a121be5d28b7c90131c8ca174807872e0e4c40388091a7121a61cb8e7f0c1e07ac10c4851a36e0824ad1484fac66050409f8b94909b2c3c8db8b7c90974bac16d4807872e0e4c403880918dd201e385851f2622174c403483798560f9460c4271864e09c2414c24b09a520967d38f4b02de363a2b6c3450ad920864108a1106f22812410c37306d628d240dc817157e0dbc5bd481786ea0dac54c4815827e051450b481397d228740a38b669017118c32348098a3e17947778711100f4b042b547fb85720b6a3fbc70b2c2e15b23f9d3e705b51fc61cb94112bf11ab63568c69041229823ebc6f50df65a523e8c5e926591f362df8d1080bf045402f47c383e24a323e0c49922651efe08b927a8f7b135cad647b38a8e56e23d7c06d2b650d660e583588f4b023caee41f38a2e58520d6c1f303591e6e08596388f3301a4acb442384fa108a1a5c05706951e5e19894f28f2b1c248df477f846a42ca137c2ef04dd1df60f087988ef30b7c8e1477582da55723b4c32f295902b605694168eaf0f34a164753a2422804257474d820e4b4a395c05722ad1b5e0a6815100b24c2a12fc05700664c9c12f83fd2b7d1ace26586b28d7b1bcc7cf41e983d21c9c9c840cb81962bd4229844f08963832065c0cb0d7a116422a8e168d7b432c22d8e088197032c86646b982960524314440189ee10042554461879a1182356c20b042228c2346c4a1246919c613b823e8cb7196c5db466d82ca048c097853c8cd7187c97a46698b16476202fc4d100bd1996944805f23c1196e3a48b788ca70ec49e540cb81964372300ce7f0a0618322fdc2330c8248322fac1470371134e31b939309a51746687819b14d9173e13e91f88b9b1c542b645c9848e09245d645c78d7e4b421afc71306be589c1b145c18c4e18ac15c45b78d461a7417f86d48b57324c64e8c950b0233522b9c1cd043910ae04991aa858310ac1608e4e8acb044c1104551855e08fa280c6bf2299134e193833c8977092c252d485067d128628b92f70a76016420b83d3079a15b41a293b0859b0e6c1664487a96218da241c24d10aa1f6c8bb8636890315cca37447f9d02325c1f38cca88fb05bc0b98d4e88cb04fc0a28a24886f0c9c6eb44358226)))) (q (q (ReplayFast.packedGroup 6 0x2e72236c749102d0b4e403839705a628a4000874b14a50b4e1ea8001072e0e4c169846d14362824532867b147a27b41b5807b0b9619dc52e45cb849646c43ef87b7052a0c445314591aace4a5a2afc14510e114ce3a48a6288db0e4c1cb800107aa1d2c169ca15140a28d45158327140a278c1b79381144a145c97b929b0fee0164169843b112d118638883cd0fa210fa1eac00119b50f2e30c84d30793092c55c43a199c600cc31793b0870b0064afe436d827e288a166c6bf27960b34b174305946604fc5bd430189ae123a0b1c5df02c50b766af81771d910816726817d1aa105d604b82da827313348b240f984f64da417a82da81870e4c8e4884a8003081407c8001100e0e5c09c82dd060a0c040618e7f0c1e4cbc10780db01d205d2061c5b90bba0db40618a4f0b1e29ba061c2090186163c68881931779030e5cb80c319bd0caeb038a4f027e2e5a180c0f9072e21d209cc397027207cc97b83010343009c0a641398726201c1cb80010342177c0d585dd0b72081407c8151060a1d242e88a6d177604e4687420587260e5c10281a10bba03e4182874918190c1639f80f8834318340d0860e86031c6428b81f325ee4a6ca0096170ad61fdca5784630bb6338c89341a1843e068cae08569041e07bc0d0420581f20e4c4a480f9072608142ee9426840b0e4c1cb80f90c1a39fc307932f034615a42668665284d03e607c8397040a0b761aa8d3885a755340a64229aa9223ca102d29b25ee07cc28b870b0fee585c23183cd0ad6552432c95f88347183c0f6820e81f303e4997860f1cfe18341cb820f01b603a40f681ef0cca15a4ae08d3903431c2c9548467253e199cb184193833656248a485f483131b0c96841758cca34e207cc001100e0e5c1c985b90bbe17740d5952302a203e45e18b6f144a066c6758139827e48d41b383290402061c30a91a71aa503e607c8205146e2854502858d08ca202451191b70cfa19ec3ef8a2d145e216430c963e81f303e409c873b17a104e6287819b0b42210442387dd0f4604e439c884f109a06248ae4139a46a0d9cac4811b8e762dea07cc50f2c0e2f545bf858f033632342d09235260a2102063c24b086d030e0cd832880c703e418086bc808f016c3229238808b119c4ee4001900e0e5c1c982bb02361c8c02281f325ee4a6c0a688f9295e00b40138123024e04940008f51008e11b40638d9902de3ed2023c063253607cc28b860d0c2a3f6c2ef85db083e4e9c96a83b5269a03bc0868e6f1fa63f2c6cc82e303ca00dc1d08fd7279a125c93387a91b1212e47ee8fd50cde10fa000c04525ee0e5c0f9814d024e048c47c929b02361c8c00088070576030c063860d0bb604e494980468273145c9c686590b99031e87c889081874bdc0f9814d024e048c013929b0a2e183c30a85df21ee11b43cd80c30abe17c4aa3861f08c2125ca9082dd018e3d848078dad1d0a018c0ef832b2545031e0d9847d1cb1030e97b81f3029a048c023c71920ed011608d87230002201c1cb8393057605440ba85df0bb606ac061806b0ac201147728f390122019c06386150b223be4ad582d305b20b5c3cd81d71e7a3c5c7848f211e6a12fc1e582df0452011c07f81931131031e0338393072e06ac772806b0576107c3058219223a4b541da8f3f01de044c6b48e07000612e4790803703c20b8c1d087a907923cf2022c393072e06ac0a88723032a06840cd8fd5008a080420f92d507aa0ed4703404580ce0e4c1cb81950342066c45981ab02a218542c895ab05a60b6416b810b01da0b747da8fd71f963f0c7dd80ff008a08a410181390709030e1c98807072e05d42ef81ab02a2046c39180010a8a030c6f183b505ee086416e83050c2a1644ad580c7032a172c0cd81a0818f3be47728ed11e423d1c79e809103ae048407f84c32311030e1c98807072e05d42ef81ab0bb6054408d87230002151415d81a30c2a080410c80ef021a041c0898e0707aa3b947688f211e7e35a400180c305c600dc7888285278a1e0406343d5832a0e7c09f8b73229e2dba061cee51da23c8479f8d690006078403182e3006e0e8479e83c91b121ea443b8f4709721dbc79c878507aa030a1e4c497093e4f3479a43a1893614ca0d1c393100e0e5c0d5815121f2164404b95ab05a60b6416b879b0216068c07683a106061a841e48ef91dca3cbc7688f471e123cf478b8063045258621e4c5cb0362400c7f8838303290e861d083c90b973ed40b38f50879302440d8811d1ec2400c8078fe71ff6401c7f780630792011413e875487433be47728f2f1e123c5c7908f1104fa0e920d1c15100d222c4aaf4175872e046c0008807072621a40a881751dca04fc0a093f082eb183c10781ed0ad207bc0ea860d02a215140ba819b03423cbc3928f4482eb06547978ed102ea0484abb81a2832b04fc0a08b6282eb3d1476887270b3a3d1c79e940d0ade44bc24495ab1e2e13dcb2082e90c9219cc3c38f10823700042fc88070a8a0e5c1c9811b02ea21a4306860f041e08040ea81ed03de55d42b495c1027e22440a88edd1dca3b447a2819517ea16743a28f3d181e15bc89784892b561c2ca0c96410cce0d920cac19b278a1e242e541758236000440383970726177c2ee81ab02ea18540ca83a1041204fc631819b1dca054428b853b03e611b4af343a1832a) (ReplayFast.packedGroup 6 0x409487f88f520c5008e6ba827d1ae5005e0698017128a23a4071806b00d2501410290ff004609f4a074205830205dc1408ec0804701ac0349408802f008c010801704ba009601288cc81a70084466806b00d2008c18c80d3040a242218ccd6511d201b4035806901c30c54b01818702e6569c13e8d7481a74834012c67d06f900866b2831901c2034c48888e900d200844668367004a2324035898d062223fa010c31911d20084482892b02d2248449c8f21072e4772490c8e9119a0d9c0128921119124ae036806b1eea3e0a482c31911d223341b3802511922414490c311131924160bb818700d624847ab431991d223341b388c901c6034c0358069063224141859603125625266d08f5702ee3fea49cc8e900da24e40bb90370502418a49cc06d00d63dac499c2811ee124ae07080d3043223341b3890501c60c640358069002e008c4ce839520ba0ac4493cd41205205dc160492181c2034c4884811a3061d8440849198b36123a484c06b00d239346b8816d1aa923d60368069051609f46e8485590aa1f6c8bb919891df154c7c148e991921d2447748cd91921d144e788c90e7e4424464874913a9232646688c912a923566f388f51bdd0a0e1418db4919b23a44be88d501c6034c0368069002e008c46683210cfa09744648cee91d31d044ba48d592ea0d9c4aa874112fa233446a867d12d52356484896f0c3218cc1b388d513062484a0a919910ba1f8c8d888e9127124261b389550e8219ec4be48f98c4e23b635f944291d70a2c6e848d58e7625d2462c69d0d460bfcafa47d785fa1f5a45dd5470a721caa45bc3b32ae922c65788a96836722c473b41b1836206d40d98ef68363000c0d88e82916702649fd48b19cea06dc0d88e5a915b22b46108741184522b63a28749198d2206440838a91531db495b48a7811e025473548a58dfa22862d484d52aad22664bc8980904f31dc3a48d2a8d772d841858c8a89df13bc41382e5897a0b9436e86ba8f831a2c3e0477386160c445af449b896e126c27487730155225e0b38f208a93152c2a4909c912b1d0455f48938e763142448c511186d223e37e85270a4a00ca445d0bb0dba423243ec7450e8230ba1f8ce5307e221f472a4881809a088c06b9361045a19e412e487d893e3e6243ac7310bed21a6a9f8bb890a3314439f8cfe909b2c0c544830f1581212e01f81b5265113be25e86dd09dd20de09191bb02c919ce94b80eb0ce520a628f870b0ba615ae0d1856a904318540f8860c902f14e488b48158c3a1aa4348405f8e66183c02f860c90133b2cb21864685cf08ac17382a4900f4f5c6c681d91add201631782ab0d3d1fde0bb901883cb05dc7f741e183c2077c0ec81e51f5507863fb81d703c23d6a3fbcf4d1e910216234966d0cce00c404280d704f51e7e04b82db12191e7604d92c48a0f035407485068c73186412586388f1359a41b24229845244523c3c069009658923aad445153a09241258b188e4b3b8400146bd8e62560439942df81260b7c4024673822e141a337d1bd052919960998da70a790b4e125948505a514360a3850d07d621f22e8c3970ba228d2303c6110c07036407482188beb1c4c2eb87328ba31d2453545cb8d8e1a7a280c3b12b190f562148674879714740a64377ac3a1bdc97a42d386d2249a000c39700020f541e582d3293a00041ea880705a60f2c2e883930a022ff41bb813f1a0e157e0cd91b70fb21f843f287a1236a0efc8ae45018e960f2a169c3cb0e96201c000839707260b4c1e585d129ea14042af8bf914362f9c0a3821d02a20824552836b09762fdc33e8bdb0b1a3be22afc533033604fc1b588508797174416983d50002201c1cb83930abe2f2462b8a2b18da319c0cd85011872051c1e58c650cfa172cac4836f1571172e0a3850f0fb21f848a587a110664b644e4853508ea027c1f084b1106d157e40383970ba20b4c1ea83930abe31845148c5b178e140461b81470b96316455b86191051172e2af880707260e5c1ea8c61178e28a42e8867d182e172c55b455f87aa157c3a38c888abf1d1c1cb82d30abe140462045cb84160dbc2e5455f8ba20f541cb8393057616242fa8a150abe0dbc4f145f58e8e051c8a8882b106a452c3d18603221a051c8a888350fc617d2301c19b22ba180ca6145f5a46a2f441b395888a03145c97b929b0fee1404a5784632a91140638585170cc911b67d78d8d08a63ed2169c2d300025142169c2d3000211b42e885f50cde14043398137028e4bdc670800105a611b42e885f50cde1d2c280c677246a0d9c0cd86bd236e1f7c3ec87e110b21f943d091b522ba0e6c3038ab918ca50d463785011a2d1af609b814725ee1c9461c466f8bea1744169846d000219bc09f86bd064e19dc55c8c6506de092c9d5843718720f8494d47258e8e310235ec6bd236e1f843d0820b22b91af63a3881a8cdf11b416985f50ba219bc339c67306d646da339c7e10f4208248ae466f85a604fc2e845f580020e4c2fa874b0bbd1996b0b856a8beb2f243a38bd08bbf1d245fd45d180025072236c2d30002201c1c9846d178e2dcc62b8ab706de19ec60b820b0b9517363a38c5e8b9704fc8db95030b9911b633d82d30002201c1c9846d0b9604fc3a58bf1194a2ba48db807b0fbe19dc3db8d0304960a541888d048b9b164ca5445cb8e96)) (q (ReplayFast.packedGroup 6 0x1bbc50d4b6182661bf25a1c2fd0b812c6e1d880ec874f0e9c1d480ec86af1bec1ab8570929b0cb44a64b198dee1ae429e494d929a0332589d6110a792c3e4c390ae95eb133421443798e8a2dea1b9c37906e62dea578c74514652bae2ee805e92eb25d48db4ae9865a0eaca3983650bc6261c0b28391005a4f8a56ec7410e8a31d256bc9110c1e2b362f1895095971b2c36480ec8f2f1e5caaa4aa993921bf2505c5211415222e44590b6954b454c92a4a978a1e4dec8db4a898d821b0c0764a759f1638140b790028b87170c9684a6fa6ca0ada536d5d90a7d29862c18701027e223252cd3b50b4925d60cd948886db582c39841318c6a22b41b6813106aa1c1c341832d075651cc9e585e30cc219b41b2436d94c22efc4ba8a2302622dac1b688ad22120d9c8db87d9229618d45df895706aa29645108c15182e16e4ac54a618c6a22b4884836712ea04c452c8749131e2f7451f8b8319562884104813f033616e41944a5b8dde14f202fc05f0e5d296628c92ff2b8e175ca294a53ac261b5a4dfc73503de27122f4c5e901d9203ead3880f1fce05dc7a94205840a26fc24c849f1a95293e2f183c0949b558c8b38a4b8bc61cca522c32105b525d61ca89749453272c48849758c6a25d4456813106aa44241b38a29177e255c6108b6b144217842f1866d0d0614045228aaf072e254c9d6824b163e096418d95a7061a3f82514c8ad02620d544ba8a290bc2178c3368749131e2e0c3418501159e0e5c488895301da092c59d825906360444ad3830b1fc129162a1839707c210dc063824d14e928deb018ffa945328843a4898e94431c1c02f947e8c6b18d44a548bba1ea098439b43d58dee1bec1ea4017802e22ea29fc0170a7d1e7600b879c9167005c459488f802e223a02fc01700bd0e8600b83a08e57005c39546bd802e1af235cc0170d71097e00b825e8317005c0c546e3802e1b8a314c0170c51282e00b8a0a943f005c8bf435b802e0d6a50dc0171b6d284600b92e6941b005c58d4a07802e56fa4fdc0172b09275600b907c939f005ca6749cb802e54824e4c01719c526a600b9448866b005c19a499d802e52e24c6c01728b5260e00b8d6a9303005c9004973802e4d324b5c0172649259e00b935092ab005c96a4953802e4b92076c01701d9254600b90ee8067005c01946ef802e43aa101c3ab251104c63778951184218d44a888ad02620e545b58a23028e306c4ab8131110a0e4c60a8b1f242e09341014951903e254445681310e92263c65b8a3f1706051c1c988851676327c12688d7a42e0dac46b4885802e1c1c442481f8e92207a4a8c395026125364c383609223005ca9948318bae571c5a185b28b87448433a41318262252c098863489a718643829514826322b44888130890f4ad42d9433da5fa54ba174c5d7120a1804379947a849f0ae4b0482fd0e61081e313957e840720c441a88590fc6121a098c6ef0d0e04c44b58203040e32dc6108b3b17061d2c658824d064e05141b584d32a0e4df430c8cc1193e32f42ee961a840f25cc3a48635163e2dac1268327028a0cf426987e10c3618644198c1f183a485cb0d85dd1829080e4c08397040630845c1894d147d080e4ba850f0576125c4a8819b0e92254c5b58327028e000460a953d242e453c41588350406081c8a587e50f461f8c2d08389236a272419e85c305d2093c3d44951872e1d24511494d86d608240c9494b9842207e3a58cb08c6b1d1c31a441d80aa4172167c47b083904c64c1898112ea0b3c09886d90ddd04c60988cc10e92307a36cc3eb08f6544ca78841c859f259c64c81310cfe1c3c4a886d91956330423d83eb059d1b664aa813112a20fac4a5847b26fe107436c881e92971d0466142cfaa26535c20e4131859e252c34187072c36189c09981f70261252e167867f0d7e189c387872f0e6207f4099813182621bf231ac74918310b3e16783dd0b8e1a0a286c02d29f50f76379955711424a1a167c2cf0ade1a1ca68848f07ba1a0c38386fd0d7e517c1a9914c859f0b3c9cd8682859f0a5c4a6896f131a1c1c8a693650d8e1a5c15886fd00020b3c1cb83251306104c4c0897512961434377850f07d618d45ee8c2103360ef47e246358c6a265e3a48c1c8c6b186431a87490e0a30524c6c94d0cfe25be3878914929b0a5c1cd894d12de1c1caf685c7000214344c1cc8f0e923042286c50d130332ac4bec749182d14364ba850d0ddf325c3a48c128a1b143c377874917ba32f45c18c9f0e0a1864193850c8ddf2efc5b58c1d0dde30524baccb712e71d2460d496f8b8e19fa4b5cbdd0e922efa4b3cc910e82323a4aac7411959254665c8741196d253617e894d056256bc11d950c929b0aac9ba894b94461d2451f494581824e9402983b69273559c8e6492b8c7e1bf2490c9090df9244638389049213005c7cd4905802e175c9c4805f11ff175c39748f5875a1b1c39848e98d7e4eca466c1eb03820862464c3f90a7510be1ac81cb029a0544094916087df048c0b24319a40e0592102c42f1a8d038e6ab8ec102ee3c22069c3c707dd01b66e78dbf04fa37b2035cf0b1ab60a0477f40699b7a408482f828b1b99009605282ca804311ac30640178042005c01293ec802f005c474806900d6370447a8d651bdd01ae03588e9050a359449c406b802e23a4071806d280e) (q (ReplayFast.packedGroup 6 0x13dc1d148a58e1e189c47488a50b8d39de6248e758e8e3142703c7491a59357e9ee8e071abd39be4e584ae90f721ec5e949bf8c06107c36889be9cd756543684489884a1222719ce330c19399e73387490e96344a733cc650e8e31d272dc6a30d3a1b1c99f4e5997ea0f3c92c4e53a5324532725ce671dbe000a63fc74918fd39264a8891086bb0d641ae86149c8f43d413087309c8b07bc3994e438562450407380eb0d8e21d439b4e418ab60d2439941ab835607d4b404e398e8a19a2705ce392a4e382c42f4e3f9d7a3a846a78ebb1d6a576c7484e3da026402c7f78ffb2bb636b271dc7251df938d671a8e398c0203a41074e358e52570c34e49c58e721d1471a47358e6a03a44e24e3788de14ea71ac58f188938cea93885e93ff08444ff4cdf99be12aa718cc410aee31425fbc74117ed160e3a087450b063142661cbcb0e922ffa4ffc20913fd31b6a508c0894cb31b4661821114c9330e6368a349923330c648847b195936966d2818702e635f26d2cda502ee3d6a102cdf9040a05a41f84d41858205a46a04a3788fa502c1618a369b9b37346a74c2389fa185242fc8210432185209cc1390885194642f8651184538be4ea84ae90bf42f46ff84532181194622c844b1c0118dea3084b08c5b51ac31690bf089e42f2316c44b08aa430a244c6190ca2217c31b43df8df60f7a18bc62d062e1222716c0d701b21b525fdc73b17f531b6105820918d9386e3a4873f199134068638e0508a24312611ce05089a43123e6c6610d3d122624486a28b7f1aa4611431d8b7e0c743e685bb1a0137366e68eba9c17133c2814e09850241d2631d1e109a2318a505d027141600ca703c45708a242426fcc49d2ca23cc26fbc43b1bed35666ab827d1ab137de18380ec9bbb00bc20c4dd79bae13842738ad89baf2bcc2718ad49bab37bc8508451213511f672c847d1d092a265448206863f08fc3ce867481cb039418f4dcd88b6114475a4dbda2424d249784db780b6105a6d3c53b24d21bba6d1cdcb0896372218fd0b5063e37ea008c0110d3d3686890865f25e1366e17f82b091d723ac70d8dc1050a40da475d06311d640926c7c059029d36366e0905308a241426c4c059083135be3228d6e9af735ec6e7844f1b9535ee229845b20dd0a3e1478dd09ae33744838845120e935bea8e84189ad744f45a5428fa0da1134838428781d621d201cc28f051a0a1c80d4037807200dc0014d659bbe38ac3458e209abf379c2248de89abb3764709868b1c15352e7138e1f0d1637726a2c45908a64b2414590489a77133c307417989b20032072c0e51bf2113c6fb40e588a603920b8c17902e10f7e37c83de9a3b4c1c9a4947e8a6f14dc858417199e234742e2817082f354240bc81709a57025c04e84ac9a3f09dcb11480d85f21b4229bcdfb089a42d222fc4e300f60f940a0845f101a14da5cec00506463dda418c7131209175e50889c9276114fe934840b173914264ae9269081641e4a2c80530a7e493c05c80d9021612542844487904249220d3ca4b0e2617d42eb88ff090e135c2488831005e069a2fac3ab0be9345e533819b1a11344698f86291435126624c849f1d6d343e30e959e99c7338cacd4d078dd214d2681c95d0816493c671c2550a7d2f9638d8d3912f21c42334cc41184230bc3348c5e8deb1bd4b04838d0e612f5e5eb857f17c9337eae78472912354ac4484cd588164bea665cc210e763092663c71b0e8231a46284cc584162ca265dc20915d532e61858b4a996f0c34592433d98820cf46174cb1803a021a657c14b02922842654c95d25ea052c0a492691421329ea48956104922c2a634cc691a7117ae38880df18c517a62f585e8994b107c4aa4c9b8262326a64ed3e307212ede2dc9476941308245044aeb946608445314a5d94ba0824a2b8c64914f0f5c29d42298c3e08a21abc6f506ad1c463888aea8f3f026c3cf484b81ee212a230c4612a610f6e26a83da909314e45db481787a2205a3e8c7110fa11f0e08a87c28faf0244453438d871a1f5a346c51b2a3d173e17085ce88471c2c346437186e20d420f1c1e310910bb6020842280270774009400b85da002a3e7c0ff0f9d326617a834e992b0bbc9804c938e8a1d0463a84832a59268e4d1825094bb28b41088a5c9413084450443798e820de2647c6f307a9322e89084aa971b007c05a805928b12de686a90970dba436a0abcb79092203a40ab8b8c98ef1bf48f88539082931a61aa94509123224461a4c63a5124b7c8f04c238d56349260ec3ff0965306e20380570a85305e0fd81f90e65303e09f9582981b3b64b078d451f492e7637b8b9d1421302e2dc86e289df040c27741e9899207a2604cb7925fd3006a93861097fb1d1455f4bfb8e7e31d2080c98702020d925fcd3e1252a1cba5fbc74517a12bc63a08af097eb56a492c86c5091d053eaa3814e97e3278c54f819b156d2f9e0fd83648dff00cc50886fe97c71c4c1b6873106060d925edc52317292e961fe8ba4977b471430a84fd23bd2ede09494aa974b187c2088b6297471c6c1bd41638a2e058a5cec1490a812e5e310954c972b1c64abc4b938412297a0bdcdfb1e4e05ec7fe42298c4608a2348c61d0d21292e38983b314950306060811897230fd44e74b8d9ba613545bc4b7dab5e1a825bcc5192c412da628c86fc96c7) (ReplayFast.packedGroup 6 0x162e7ac90548aef2b1c2bb858b159127163198ca693832ecc32d49bf971e487c4d8c111096525361d5924082eb026c0ba491d9722281a1e5d16107964c3a481c04f083123fe4e0869f055e00ca44ac031289921f6235853a8aa3122c6044333866615420d3c063034e2b72380c001073114d606b83c994961c4c698872f2796178458d41a79746069a1b8c3eb0a69069e0d3887c867b082460741a7834e4cf419e87410e8a1c6c1c9952d18d22dec24188890b0654e219ec1a7267a1d043a2871b28a20e1c19e82031671069e3a281a711fe0de444a874312060dc45e4832707924e8a1b8c9030c360dc419393a30496278c380937f10ba1f8cac9470186aa0f842a1853b026e142c8db87d92b3e1c0455a43718c36285409f8371153d240e38d8d1914622f3c1aa8a61189d069e3a288ff06f2225438d8903064e069c9d1824b13c624749bf885d0fc65624559491d87d62aca0d3cd19187e28c40d383eb028e2a5c62e4903979e28545e1861b07d6051c1538a9e91ff1d1444a83790e722f54643832728fa4e8a44ac745112923f63138a1a912b22543a08b7b04964cf45fb8327236226c43ec87e5059a31f246bc59b0add23266f992d308e5222e29e8b132bd214ea426c14511ad0bee31982fa8aa318bc2a848098816369a37ac23b0de919a60178bda82bf0cc40af42b78c560ada1edc6f707b517ae28d88c885e3080c57441e985e207a2217c051085d165652992fe8b1f04fc4ba458784962a82248c24b16290bee1f583e7193505ee3a0820c80c72e8c031861f05f6191c45d817b28220ff44e4871b0e2e187c1be8d1f174910561909527197d0d5e30f941107fa0d5c71a8ba482f7018c17d86790e364cf40bd83970002336c0d3866882f719e430f8647263a44ec47f85c7079e275420a804f00020df42c3817b26e201821eacbd70aee2f6217dc06305f619e438b861f0e364cf4248837d0b1e1c6c3a087452a5a331c4568bf7157e0f545bd458f865a52941d5894d2c4515fe38d8745198e15fc45644918cf251e41db88090d7e2e946d0967286c7247447e839f12050d5e494851914350bee38d837b00c619e42c780630c3e191c1f08063267a54e4444882d0e360d8c30f82fb2a7222244168cdb0e820d5c71c4363876e23fc35f84ff0b2a0c6c1be9253216e222c6fd8dd7159d0d5e9d792bb0ba651b41e7849106ae135ca2e43578cce0d5a17dc7410e8a54a489e8c5085d30c4453840639746018c66d419386824f2a031c1930e360bec99e8713149621342f582e9080a4be429d83ef06fa1bec031836304f600a472442e9a67a0bec2f58b39267a0bec2f58a4b2a72221c17489bf10624cf24dfc74119061d141c38bf711222dec3cbcd0f18f9126e9ad96690c1d102607b849a85f7064c38d933d0d0a1c4c31083b728f211ac38883f708120df4418891113921e5c17d8e58911b34ec30a41939746064c4df858283271c6ca288193137e4cf452582e90e821d141c38bf716f60c1444642e98e260cb41d593cb17c62c3c18c4193a67a1c4c0c9871b28f20edc3108411080a0ff44e486fd16d21bbc72c82ab05d126fe0c9871b18d12026a3c83b7172e20220c9cba31ea200040c98ba31ea1064e0c98ba30e3651445ca89c5040626fa7a8cb39172b1d04578874518821c745bd4669aa7619a2309c8a10d390f7634e88a10e6d064e38d94510c420edca3c871b109a2e5420483f708d60c6c4e4837d06f63d4499e87130756241437e8e5907ba4da49788cef2486184c1008745153e2adc4f18ab303262a327a8c71b109a0df4a3c83b708120fdc4e48621267a1c4c525928906320d827a6c0eb22c53d2e4d28dcb1b753d2613b8364995f1bdc6578540972b11bc3234a6f84fa1eb24ecc51707fa2e54404c41107fa175a0abcc0925fe4c2c1e781568ce3551c40443d5864e456a15bc32f0ce1098638b826113b20adc15a90f514de08ec07596732c6215741ea48eda5ee07cc28b94af172a05322cbc6210b2e23b256dc39706352b1e563857f15b51c760a386e528761c7247fc4310d7e1c3c2e388ff279937ee81e8dfb0516423271ac2ab100a4964360848e85d35144310947905d238d41cc4f4585863ad271acbf5055e1bbc71a86fc8b2f197c2b792f08b1f1d042cb858f192d213638d868482bf1c4c0af47738ee62132720c09711d63902557caaf0e922b3a479c65911e5390681488c68cd354e4444882d0e8a1d043344c63a2f6469c25649bf8bba318c4df4b078e262c1c72083648ebf143c3af4f278e261e24a384e439e4e1bf2522ce43056d22ee04d809701a203745224287a1ea0ad413088bb01ce0a1a611cc2327593cf638980e707660db2798c9cb1cde255430a4f27847e1bba4dfc9bf0c253bf635f95a89ddf51e46984ee187662c6a76fc3b10e65057e1d9815f06c93b761d883069db34814173d19d05cd3b463a48a729d8f4e2c748d1a70c29372e4d28dcb04fa37a22e1c6270b851dce3b98c890ee63a4275ec6270d7e198ca214ebb87f624ba698c6c70d8a03b2103c70f0d7e081c2e3413d8e1e1afc47487311a6258aa00ac13d00293ade9b2824e9d230c345994af38e962bca741c6791b4134c626a85c6840f081c33c912098ff31fc6984cd592a21852284ccd50a113a061db84050d09308e8e28c23044529c61878a709cfb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bec379879f0dde105c5c9823f0946329c10a8c0f139613cc0c482751a5108fe33b851b0a2e146437d86f7063e4f3c11f4b93872e096211fc397047e198411a869f04d508fe3ca823f05fe4f4471c431f8cf62ddc37d86f70de6085410b860d072e096413b831e96ef146c28b86fb0de62bd44e2c43d09b218349e7479f8a2e19dc2f9805b081a033437b86f3072e19ec66586490f3e35448848319138a2ddc60c8dd51b9a00546b88661068e45325bbcccb183236324e2cc0f09fd1e7e3cf89c504ce2d3a4e2c9c5165731d455d830d165527164e28b3116ee314455f858122712dde1868a94969f36d48188453206d1e7e39f874919fe34b4582858109221aec81b4415969e0c2c57640cd8cee037c06e80db01a2027400c809b0052026428b85190df61bdc379879f22e255c433d866d0c1a1c8492884150d461b4c6478347019a086412e8397124e0d8c16e479f8cf604c404d962d01be037406d80190052145c28c866d221243fc2a185f3070a0974135911319420d1c720809b0b02249c3cf4a5f8862292c28080ec947b07341cc4989abe643dc306486b84aa094c01947ff8e1a0df2302c335072114de2a3909a836f0c0c330834e82230b844c440d38c8244da009c0d300260df2069c01306f645ec856817d02e63c947c393ad10d604440694013a2f6004c40d81b7022242b40be8f25275a034eb27846901a506de009881b0446012c792817d2159034e8568ea52156429c3fe90a88027004c069867b0715034e009864922f619ec9d680891976043c1a680d3036e05f46778ea9002a411a0dbc0031e32005478040d3a0ce05f47864015844e173c13e963a8027004c8bd8201002a022411191df009e013465d81d30cfa261c8d384690c2a06dc0008604802b004c06880d922f6044400a80d501ae593c069867d0a6d181630282111161181612c8267036d14de100839719aa09640db83c791620844133c9c52ac22ddc1238b2a836f41148218e8920821ff482340d38222593c316917b04024eb465d81d3130e18541ca81ad173a32d200ac4692c92021a009c01304023a42009c70d0026012c8ef95d5029a035c01681271485004e51e959122f632ec1a691a72c9e004c7978f2d00063ca430287fd08aa3cac2348536802705f4754906700ca099c132803f036e023c0be90c72182127c0bf876f0ed6004c86480150ac211a498340158ffe430431690c501a60f1c00a4a3d94be2e4c1058c668a6f14dc51e4cbb9976059c0b98f2e99773b240be8f8a95d72bac1058cbb18d533be33d8089211e04340be8ff2807300e467747cd8f9a23e20fcc1f907dd38e61ca82b49c6b15642144df38ab2449a6e5c4f71839158e2ad8563224535d6923825a9ae71c6438985f69aab024c9d049a58a1a448a2a4d0a30a8f15247c285471efd24ce49989a51aaa09f46e5854b1ae935566dd854b1ae526964d2828b050a3d9a6a8c1ef03e232824ddd3cf1c5a50a436a48df8302464c0bb8ec28eeb237c7268d510eea26ea6a8ce4d1aa235526d2d07104fa41426bccd7906220c345914d79968a0c2c6204c6998d23dfc7c08e510ffa3df2634c1731be52b9e9548bf8926731a42a58f6b126635e253acda514e92146428873b15cd37ee239860d09b253e26f9cff91cf63fd43fe8ff681c303844754ddd994245342f18d309b4f38042278e029b433c5c6ef81691ef530662c08d7d183232de62e8a7b156a0c3c5724c5d98ba32dc6284d7d8302116c0bb8ece9abf377c843844d210934f635f85c29a772b0c3a48b04999704c46654d29806218ac11f91e70f29347e6a28c690896379a51cd53d041228e268cc0eb23e5332e70d81311995343e06e80d106413336803900b089a36b2663d30708863eb430342dda03a0b740c0816d1af915962b280e721fd32fe00d8ddc99734f042474caf822256d2653d3cf286d29f653e8a8499370bdc8a64a7d94fa20545414c8b8e9254f2643c44f1bd931a66e5903098bb0c4465c4c199ab605b4aff4c0f8f86017a5edc16d1a7927b63a589ec8a6f082c1048c1881e703cc29b4bd984da03c4b1b87aa97af4c1c9a4872e97ab1a6c16d4bcf89a21b520b8c74102e12ece40b84728ef713743bd4135826a24824dec96d0e9626f25cbcb9518dd262e4c5830b22a9262e540830f15ed21a6735947e86e70dcc43441b19c96262c22481b11f6606c47368ee2972b554c659914c8c4b1894129864697231bdca0886ee96eb52bc9ec481b90361c4c1b3872106f52b1e6458d5e9037206c56349d993b24a6a43cc87926c20c0c8a64b398c7e32ba3e6c62721e61f3258dc27b0a1a1532587c6af1a51206e39d881a95d31cfc55f4a958e761d245614375952a0dbc1ba8b72952b2adc1b58a94959304c46124ac7958e0dbc1ba8b7e958f552c5614aa186220c2c58a428d8cb6092c1464491954212445434aa18492093454c4361aaaa21e49b0836101ce0592538c6fb065e0cc4589853d123a0532392c74b116118de31b84fe851b196c1268a84851327cc39d89f48507000c39282c31e2509fe3a3820c807309fc01c82831b6109fe144827f051a37123abd4af0ead298618c914502c9294ea57868c8a83052c2038540891309342444a318e922dd2503c5eb139e10340a5854280df014c0374753a2421d4c258494d8e26253217dc2fb1999) (ReplayFast.packedGroup 6 0x2afc1948af286d307ac5c1419786d2065a526c0651aa928c6b278c6290f72fdc43d49f390622932007c10b001d20460938eca8dcb49a468146c186f22ee2004c6c100110d5e20583568937048c24d43dd8de60f722edc09b1c81155e0258c2288bf163422f42f18e260bc228ac05b1add0cf63128ce286532afc408881b0dd227cc55f8aed15320ca419e8aaa86532a6437489f3027e0ca456f8a9915d22c1440d86e913e62afc26482090bb50ca654c8ae9160a1c4c37489f315da206c55f8147143e2aac19683ab28e6080c9e585b915ca08242bc83290dca155c0c881590a29287e0a3850f033625d49bb87d28dd32afc34786e88ee3010c50f468f957e1dc4347910891e3254c66a468f95321a3c56f836717fa2c0c55f86e911e2221457293f51461204639f883116091a3e1cb868e8ee31d14581468f950e0d9c54c837d0d1e2bdc248877115b2204409b854307c210dc518c395155520466f0833f07ce1f7c55788590cf64c4c57f477186ce2afc478839515560c9c21b950707c22c044a883c90dd31cfc582468f8e1a0c6c0d788f10cfa19dc5578ec715fe1ba4572868f0b0210942f58a0708160ddcabd801d005a08b42a191cf2136386424d828f039a07446af80750ee211f2374c67d0cee23c44ec468f8cee2bfc33e8ec7155e2b942c084250d1e085433686e90c1a4c1c70c8f9702d2073479c46e991e2303c3fa84d1099a132c87192f123f91a3e3078615260e578c70c900b0cda563a2edc8f10e0e22144188a2115da16e42f1832d07560ca4336914d032214561b2866126d20e42289c13f296513265fe8b028703176c1c0860c854300ec4088110853f1cec09841bd94622e9a051cd312b51028623d819b2b061f4c8db81db0fbe1f643f0886722961f943d090f10b460e240de86e90a26145414f82a10146028434784c922f92ec6310801f082250445fa83b7267e396c075848e8d771aec5824ac3861a0c3c5614baf9a3249da4d8cb8f0112494c4d8466f861a091c33794c08677092c31e939306752e761258311052a21543da421b90ba1f8c10d45df8bbe2f220bfc749041903de07b817e9707070c6524b5788ca281259dd2f500c525361be894c96571b9c0944b078fe2340a097d49707560cb45838427025e1e2258bc1c72b912c4620292f900ae04a257ec70728e60eac101832d1b062f8c2f093cb2c16261c06b82ff074d2bee2b495c10cbe407a1b0c6f30df614741b046238c46191a57cd36929252b3e8b591cf20090e9e1d394928eab1d5457d8b59048e2ec2549c1bd0f421f2a2abc557242d254627d915e8e731d2c2fa46ab883e43fa067c651019e3a6c22690e10e4e438a2facce1187107960f28d9c8be3118ca98457f88b2116c81785f1206913be187830d1519078e5498249162100e60f1874103c62b740f1952d03c60de41bd81e309061d1469c9451111254e45f28e310afe078c39c837d088e514469c81e30e8622641bd8bfd0922096418d902b0d0219242808a4b14be254481d84ef207e1854330810d0071078e18d877304b217d41bd9430836b1abc3558afc823b04740da81e29537166c24a4a1f8972127c2248a1e952313348dc4a498cf64a5251fc63f2a8d04a60a8814d025214ea50fc0f7149202a23c5c78b031d05fe24f94e302fd279e1e689c8932b166c9e647898e261e24650498fa4f6394a110cd510441262e4f3813f1521181e242860704d5252e3a48cfc926725ac3ce8874824304846b443a59e5e3b947848ef91e420e9478b49058daa3bbc36848e39066341a359c4a321ee1acc92384132bb24efc97f48719c5a02223c2cd010f0a369a436d07521420a14711484b926623aa40fcd4105070a0c71d479f803a4a2a3c2c45b08a6430a3c1cd7b1ae11d462cd85ec83c716740f145f58bea2a6a392c14b0ddd17d62fa8baf2a6a2c5a2facaf9175e2d5a2c7c71b1d76018a098c1311159108620783b719b1086e09f833e826310845c1858f17ba1c1c09883ab065a2b3c610881f0406292c2fa82e50e4a325c336867706ca2e549b4802d04351c96426824707262cea2c7c94b0e4a163c64b472588422e0c0a2870d10362414655878310e215e4172458f8f060b94386881b131e3b1c5c18725199204c44828a4b00be19dc655866d0b7232f468e85110e0a1d442c78a3e8ea30c9c5678c211036263c1cb831b16760c2ca6081972c061f7c3ec8cc10f6e1d441e49551042e19347fb4783931e1c944428cc88e4b1c8c210ce1b18410b961728c14832f0c2c0cb42e58e92327a13ac30d032f091c0cb423f87561cc20efc98b165506263928266819b3634b0f845b089e36ea01fc677019a145c28c867b16ee062410e841f0c0643fc9c58543007e1fd488989cb081a068c0f786ef02bb1bec3798f48807f150c324851d0a2e146442f8e330c1a1c8c098966921da00fc6be812102d23e5c2288f9c8243238c79c403f84ea00fc7118d8502da359a01fcd8101de08fc048831f1baa361c6b48e190242077c0da803f09721e0c0ae84210f0a21b43bb82e505c638ac0968d008f0b00fc0da80910eda1d3c3d8884b044a363450f8e208f07077c6c087830f0a1e4c3b682df033e029c3d88da106fe0aec99f8d8c863f113c4ca8d6284eb000c5ed8d4e847f36642278d928313150c56d867b16ee19dc066851b0a2e)) (q (ReplayFast.packedGroup 6 0xfc5e742a18eae10f205dc007017634e42e3839305424c2433f42a1817634e400385c70cfe001c2e38e8082af001c1cb821d0c1a217c39480d1020e044c16d82ab0d2e1fc45c8853c825b117405a84b081771a1c04e80070d0a02ec1ab83b681770e5c16882530c8a56a45c8833d22621972030c9670d79001e03082d105aa48a412083970c0608741c98001040202ec0ab85430a7a0f8402d850b0de61bec28d851d092a0a84257860d10be38cc24285b92cd20344003886b082e206c213835f073604b41be867b078a18f442d885d0f421f8c21a8437067e04fc50e8749142910d632d8ec51aca50246a58d770dbe05b45d08b6722ba283a1e2c3c50cb62eac5d68b9f102a2e1a1e2ccc3236246843ec8d1722961d2462c8c7326f230b2150c21d0c16083c06d81ed03de001c1b2415780c20e5c10e81570c16083c15088830e9a578a150c3970541055e1cb806100ae117430180bb24520874306882102ae0a86588888282af0e5ca578495095e527c3218d730fe102ee03083970726055c97f930b0816220a030c397083e180c10e8393078a01844948dd30bb225cc4aa82db25fe0ae401686d680c30a8403080bb072e107c10e839310be1174089801d0ff50a8603080bb072e107c10e83930c161174107801d0572475c16d406181760e5c20f821d00c2182c10781ed03de0e4c1cb82a127d24a5c16d42a1a52e0b6c15c801d005a053403cc4270a79018605d8393072e180c20f83c5043a17e400082bb0c0e4b2c2428079080e183442f80ef02260b6c9f482b9005a59a40a682a106fa0182150c447034e14ac33d86d1247e01a454389f914fa0394150813f00064ef402084091e863cdc7878c951acd0a86ab6865a81cb3b349188d9480f30e5c24280bb0726180c20f83c5043a4b2c30381a700020034072837d054238cc42f87070226029c16d853d27d2237c03c40e5872e181c1c9800109560dec2e880e5086912ae8848e32890b27fc10e443599222f7c656819b1f9d02ee1cb841f0c0608744aa81f1017602d421a879b0c1902ee08380bb25a6150a21ac39708b90f1645995bd02261fca150c1ed26b657c2134c2471691062e8db85de826b303c48840ad815a1c1c34040ada83204d427b86150316041c1978331030602b4717418b826a13dc95685e10c2a2ba437c883112660a840c584ab026a13dc1f984031f2227220c5d5cf031611cc2e58268854345ecb278182826b13dc7c88ae9261e4ab4418868122124e64a0c8ae10b72178466f83e1080610d410c841f0542041c58d8f31078a291c106848508ea2364579885306920eac8a581ab026a142c3a484650b3e2dca21acf91106228a40e782170762377424242a18d024e6427b92ad15c2337c20194190bc22b9c7c88ae9261e111c41884350432107c077810716363cc42428af30e5a0eac1cc880504ba01ac54382a11e463c6c6ad8c951e150a8636f8f071ace0a847874af3a29a0d9434a831895d3178c722958695c345ec086910109652a8e8d381150ee9299e5338311145929fe34b86d094fb1d244f149f98e922ad2034c8eb1e96212c2cc883d100256c403448df91d6008e03588df13f205b4011406b80d6356414582851df528fe493820514ed12668508499212d27fe086885e93f3237ca0449f18cbe495ca3f49ef861a0c4459742f985f2326a4f5caaf02620c34a7449e986220c2c5a949e58e9234524efc74b18f9268e3a48aba93171d1ca6e48e39aa2574244bcc691ff6225c7c148d598d23fea44fd4db14fd07960f28f548fef36bc3fb8f64913b1f44882489b84fa36e243ac9ff198a27e241cd2c911a90da616c81d12969070e1b481c30c05095e014801904ad1d36205850906ee015c22e4551a5fe146458b855088f30ffc2a184f7177a337a22ec1290a850e8e6368e0a863f051c15ac24b067e0a9c47187e0848b0e54a3983ab292e04bc8768af8843f1d1c2fa41f9931605040a289de82b70ddc341407980f22abc0ad95e31041056e28c86032aae2ddc20f86f30a2e1bec336820f10ea0d9410f91710cc2032c5ca9369248e49643684079955e01e429d85430aae056c0f78b77041e087c065415b80f2150c0948057003a14ec3798721253607e41ae85570dee142c98586150c1e4a842dc81fd099e47dc39683470756323c543868328222ec48a0892714fa29da03cc70d0e420d24053853d0dee4bfc4c492f70e42494c03c8aaf0eea1d3493a81ef007e107c3018b77041e08641a3821f22e20344096812f02b6375471f82450513104434142458f06146c37d86f70dde105c11286330c8a4bc40668e43056a0aec08880411345056e2c08d7d063e2b849c78aa2814f0164a57814d147e527a03cc9df051227ac44d889d13ca2abc54384e308ba108c44589ef13d21bcc28d851d0b021c84763868306ce01e4a4f841700aa029c3068e231e7e59a40b48f9c814f578c336803f0ee901e62c083e70a864354707813706ba126c44183a300f201d46f08eaf1f26413486980a702b6091423c91e288bb2a1c14489eb13ca2abc22e853b0a861bdc595445d913e0f8439d89f50e0e0d5402f89e90b7219dc2c0851113e2117441c9158851320c414448f186aa1c1c02f85e30cda178453888f115cb035c1d883c917c52b663a08a86957f1d245434aab8e762a1a54cc747150f) (ReplayFast.packedGroup 6 0x160248395000a51a41dc4005872e1c1c00294d102d605f4650947f2b2a06b41d98104835b1a647234105811a03b440d809101261e947df8955020a0d24412417d800a0e5c0b581ad0f4a024404981cf1f4e074476d817d1f8506b6a6887070122023c8798e470d361a648a681fd2bda25ac45085a9015e17bc72e8e730ab251749af8e6882d70014383839702d6391c34c947f229a0c4caf6416b800a07240478093047a16b40d6816b1c9e049411d423d811e024c650881b1d260d2472781c70477071400181671cf100161cb8005039208ec1cb8707012202540498fc11c8e0bf45be80950122024c7e08397047645041178fb9047a43cc7de87071c8e00143968fd9039e24e47d88fc904fa3f5c2fe88e484770e5c002870701220254049914d04763f047e890f31c8e366c8a18fbd045e073c49c8fb91f623f2413e83bb119d08ee1cb81c9000b1c1c04a808f01263a5c3eb8e47000a32848a6813322862312002c707011e02540498e971c8e1f5c8a095ed005a08ec189881b000a3ae4b0d8ea715ce0d24758831b1caa154c74f8c5d11c11fae1a0914c8f3b17d40a281bc8dd31d2c4b145a78e9624ea1dcc9690e7e270a024c39700910dae41894d285d31b74543404986d60ba433d85a70dd2183c02481c703ee0ee4238877487730e5409581ad2a820592024c60f072a19ec3ce81d10092371c981801b003e1dd43f581fb02ca55041dc47eb81220254915479d92e2024404780931cbe1f5c87988e71cba39cc32784671cd11ba627a808d0122023c049860b039e07144a98a211ce2397c3eb82fd05e61ef47328e611ce61c9c48d89d7061e26122d3c39512e2024404780930c2a18344108217039e071472f87d70f3a43cc7398e5d0c9e39a4ae795410add0dae4ff82e92732085c27b8821283219ec4b88091011e024c1ca81cf038a28f46e584af1cbe000c26a879d12d605148a68e7313421abc4cc42e993fe0e5440d82e9028a27e449e858d11b50ba61ca881b0122023c04982e906d62564483893f25d250943f582470f924b8c374436baa820e5497b929b147a07440e3861521ee1f5a174c39510360dac2d38a0505d225042c0893c8b4f02340488095121623ec97489f90fda04dc42292ff0a7a243c37992e10b4e16e402f891a85d30e54502893b141219dc4a382e90636232c12c8247206d28261ca893d1282024404789710272109475a81c91fa92816048808f01264ba4a1287eb048e1f2437492e3119d236e46d89ff92461d2449848db9036051497789f9128624ec418873f129d0dae048809312b2241c49f836b284a091c46d49f9a5e64ba2289d2dd0a2520fe4b18985106225a20dcc73b18f906860dc883f228d01d600c81a080e701d40398aae8317062c0de44c1879a527a08ec4c1023927d6066878304fa0a044758c871e950aae018862f055526c612e823305570aac180423f847e3ada114c22902990c0634f83010d4526be0de8a0904162812476c49116a908a60b087190452118c9614229805e08a46c481610e324b0c47685230662198a114c01b02c21c6411495f893230a048254005800a558a4b9c3df1391236602d804d08e522ce2a98f92911f11a42a7458b8bfa162a367c8b104161b3a435c5430096117242dc747141d214e524925690a3118c92b47fba1da2c4ca2a853c8c0f181c14147f38cfa26c23abc1510ee91cf62bc857d0be91ca63838ae68dcb0544993839710c11b5e06b91d08d7b4df4568469d82a61dd234bc3930bbd19fe603873b180919d678187fd1e09181e814816d058117667738f0902e63b022e5d253275a150a24ac65f0cce196424a459591d605f4035455182ee060476044ab9b8636fc36e8db4892b37dc33a44858c4e197c2b7869c8677033c376833a84d313fc20990d483c709a40f18b9884d3092c134443586921dd21d1d137264d0dc6458873d0ea90a3e1478da308b2114c834435786ae438c86d844d1c550d5e1ab90cf08a6384a1abc44b08b23872150c30d0049033e1f594f706e102ee6c38e290aa63862041c0cf02ae020c1cb821d0002180c15080bb083e0cf46a88707194208644aa860b01a239bc05380ca867b0e5c096c21d0002180c05d8393019e30240ab8007083e45c4096833d0816180219ec397000204b402c814d072630247198e95067a4b44341433d979e1a5c3849546825b0e5c1c980010a76117409686f728220e8a067c15701060e5ca57800126b604dc10e8603054202ec003841f07260aec100833d03aa07bc0f888211aa21654ad5848f21ee14ec22e86f30dee00d4a0980570e424a5c16d869906ce36042138263019e332c32883571a8a16041af83c517362dc41cf8b64878b092c1a886eb13210d7e67b8beb073e312a1abc49700f637946a78e291c5637bc07a93e4819f2abc4288581019e27d454e8aad2b062bba19ec157072e087430180bb000e107c10c8955022a044ca01809d07260e5c000833d1c66154428c8c6d0dae2c4c310802d024e1ffc447433da95e20c4383848f096601640a6802d2a8e26bc5ea4157872e087430180bb083e14f497f8543067a35444aa803f02ae2624372868282af0e5c30180bb0a7a107c19e8d5112aa00fc10c8115000e1bdc34e86a305a2055c341433d872e087429e86f70a864bfc003841f000238cc87b879b0d3a))) (q (q (ReplayFast.packedGroup 6 0x45ac4308528811b0f7438b80b104d60aec30f832d0dfa4cf41d5808d011e14243ac84c90565142638d883128a10f7605883950aee09dc0f988890fb60de440d861f1676090419f813707ba19e438b871b0a1234f469c45778c3e0f741358b3b057602c438b832d0dfa146c12b8b690e361bbc5d2805328b234e4264c717075624521eec0b10c3e2cec13582bb07aa4cf2135c26b2a590f5630f8717065a1bf41ee83ab011a4b6c047426b872602c633c837903e622243ed881b0afe02c413583d523620e5c2bb8247166d09ae30f8379103607cc44487db17ee46c4120864707c202c41cb857f105a09ac3a08d6b168909ae38d82470e821322058c57f06f207cc44487db103602c403182410b2d02c62bf86792a7607cc44483790afe168c3f3826b1336163c2d383270e822b7c1238b4518821cfc67488310862292c28080b114bd169e5f487491785163e38d826b0afe4fba135c61f0b460904323840f07c219e42c7837903e62224416881b0e3a169a058c9cb01620b3413545a78c3e14c489e850b116a286a2d1c57f06f2206c0f988890fb6165e8d8833f0e82204a2bfc1f311121f6c1bc861f1676206c2a9c24123622fda29fc38b24a6191a1eec6bf0c3e0cb41d583dd19e50d4e4b784310c4e20c477e835311a64bd21a9c6bf25e2165c1a98cb883e71c6c40d8d3928a225e4a9c87110b0503ce0f982292535028640d834d01e5001600280a083d300140f44513800a1d3a286c0050eed020626e872d0101122635d8ac3166a0c445454481881a1bba219d41b04f51056b01894887cf2e045c443b9837a2a942ef4391aa2217d21bac5e112650cee1f5824b10360cea178c625076e556a164c521086650ca150c2470541024e39d8092858b15fcb00423b8e0e227468e41f78e0a12220fac1f503ee32820e4d6950a1a0ae20abc74902ad06b60d680930592055a0ddc35b141906b633b8157035a055c0e4821b02ae06ec22381991a3a08ec10d807b02ae06641ba8707088e16042128e1927162e3cb2b8089275a0e2c929808729061fcc06b83b7003a006c162836d07220d1c178439183321c1c10d824f13e60b6c0d881d314aa27f413a8a18858b086c5b98311058a42620abc21b15da01ec2238c5f02ae0c6c20a839119da16043a58d051d8e37ba1c8c1990436111c1dc82eb8e0e48d494485dd23c20d2457d860c82af000410d8aed00f6206c5d08ced0b02055c1c98bf282af0c9c1cb8a57041204fc3c783388127024c5d0881b0436055c66e858d072218ea049c74901250b162718b848417206c31d409398be2adc0ab8b730436024c125881b2915055e0ab820b05d506ee884819882af055c0e482ea82af066440d821b05d618cc223824b00f62e740dd83551d8e1a0c4b28c470a0216046e08157058a30a20ddc21b05d6206c03d8b9d03750bae62f82eb07731d2c68242eb97420bac1c8c24b150d0bae0cc835519da086c2c089b70c66111c3418aed1d8e140403d8dc102ae333c162cd7507ce383a0abc2590e0e017c2f18a291396220c0ab86148437066416282eb1a1a04c41c883b919ba2e8433e8d0915da092c88483670cf6342c4db88f114ae086ca3a43b987222e8433d8d0b0cfa34245768c5f04960ee41698bf28773317c5d0884d040633b21c8cd050e96317a189c81d09010bae3a28c5e858b066411e87410e923182122cafd0c42091211ec97d041644241b3867b0cfa0b1417581c90622316c62c8f63064e08f2175d4e729be2c9a162d10906ce19ec33e82c504b20c6c0e4874918b6099c5938c59094a40dc24181370f6a55448c98294858b072433d81ad22120d9c33e82c505931d2462c42c59ec60c9c3a4823d87262f1a11dc749188d082e3a48b7283931d2455b41bb8e8e315a0d6c74918b505f603184210a7e2cea0b5c145287104160f689fa812b111c8bc40938e9230da024c7f702e6061c6c54005800a1d1402440918df60c9419c81370d1a0bac19a408f865a0e541c890ed07810236679861f0e2603ac365827928861cdc33c8e34809300143a08976800b02340028049027e248a024c08d000a024404789771526023446780491202023c049830d0591023604680490e92245a046c749011a24c41238a86811b0014048808f0126023416287cb0f4206ea046c30b150d0016002823b115d01260028049011a0124082816b00920004048808f012a25a44af85bb0a22082c9db4095809200040488095011e1d2c0e489a682d71ba44da408d835a22ba024c04902fa1c1c0828005011a024404a91090726017c1b385b902d6211c2d188b9125a250c09f89f882d70e4c0028091011e1e8c3f7816b047a4ba40dd88a2847b024404788ab037708240dd423b8e9222fa0bec17d000a230c4c281051372024404a808f000226cc0e4c511041229620bec73f254e25da0b5c92325d224ea082c17d02d604141c9894e82fb05ac418869702d60e4c2d3416b820a00140b5817d118620c40d6c74b117905f6082817d035a072497f8137047624d20e4c831037a072411dc81b13f10726418813f037906b60be8091011e06b441881bd28ce17d20d6c17d020a012400289c3134220a44d981ad0fd220bc72b41ad820a4ba449a417d820a1d2c0b5c59b000a024441f88af0a26248a082c73f12ee1c8c9534005800a01264bf874913a1) (ReplayFast.packedGroup 6 0x1c1c1208ab522d60c6c65b8bf9052a3a7433e8645258e04c2278cb710fb613c45138397072a2c945e2954f156913c623c8e7518921f146288c270c42258439d8c550e0e20c41f481b1156a0a8459294110b4511e6628874118a50ffe1248c4b0496206c1ff81b108f204dc2a183e10c7221743f191b1178a04fc1ca8a26894b224c62a44799896092c40d84a504910ffe1248619103605141a843e9828e14ac03187131062314c0498a1f178a2ad41e5833f0fbe1f8442c88332ae60fa4625867704890fa61f49475026219ec12443cb848e0e4c59242fb9062024a0cac73b18a905c633d8478827b065450b8145140503e6986813d01f200e433d817105f604f407c803922c2147437d930f0f3e01d427c84f709e2499c5cb803918de3b843c4417182e204f633e837d027905c607c82fb09ee13c427c83ff24ce4c3c0b88c6e863b3fa47d1859d1fc505c60a5822300720884abe8ee12a1632840fd82590636203c20a8a75077a099a09ec67907fe499c29d836106ed03e61ff957d05f64c34987839707962e3429d86f70b22014402b82db055226a427b821d0f3e29c409e837d0cf603e41358c6e827b4c3c1e583ff0a761bdc373886b261a1bcc17d84f71036499c3908681027a17b40b890b91bfa061c7ff417182e20c721b8c25906e2203a17dd30f183a0ffc0e8805108b9086ea3c922c84171c642b686fc835b52bc83c419b9d0636f20abc2fb0261024e0ab80930b9a315a0ccc4410be2229a049c157156e16b4098807b0126316c0cc85cb0336311c2c08425027238620cdc19902ae024c2d68b7312ca206c94d800125ee0f8459381371bc2276462c41998bde055c55b85ad026201ec0498c5b16e6066c0a2858d0416316462f81ad03321abc10d8ec70cd235a4715932729560edc366421b82ae316c2f785ad0262066c55b8b730b1a317c0cc86af028a01ec623821b084a38649a48441289e35b2049c1570bde024c33b8c588127055c62f80930bdd16b622385ac8c3f0ff420889c88b27164c098421bacae02249c58c0082af54942f7872302ad06b6391821b088e17bc17581ac8a83150448e4611912a26c2271c4e30261097e205961d06ee150c28e879f04bd17f61f481308b5b16b410d45efa6661d1476945bfacd2068a2c7c24b0b1d082e125820a8b5b1cec39f8c5e8b4f18bc016801d100a23fc1cc445588aa04c22c1c4db249514d60a28ce885cb1cfc0d8417b82f6213a11ec23d0d6a1aa4696429f9a4216fc691423d961e349a09ac65124a218b2098c29f026a08f44cb8130847b22b433b8583026104d655788ad199604c43a4853518221cec6128635106208f43838b6b12ae206c32482eb14960b942888245177e4fd409a85cb0cda017c2dc8815183e0f245d885a313d60c6c1cc8217082914d64568ccb02621cec3a48c250c6a192429a8245177d14d631a81310e922dac2d38b1f0e763094525895710360dfc13a8399183e14d451445a7915a332c31a81310e761d246128831047a255c44282e50a221c1424b8b6b10360e5c1c985a714462efc30b813f2b3e1f648db45a7915a1c346088bbf160e0c9c9be819a8b47188415587f114b5165e06e947906d9163e40d88548b071d2456443e787ce06f22bfc54f19c9154e8a090f3084d018e0318cda870f026c04e86a2840706f492a85de80c7018c1cb820280c7080c1ca83790e8202c41c381f311121f6c40d855300c50e1e5258203070e4a242ee91e1076225e4210c9cb0dc6184426b81cf095d0e1e38d887b01620234418838703e622243ed88871036080c38991b7236204dc12084210afe1d1464188910f2d15fea3c83c90c420c5c06b80d9042e13ec05789c90dc62d840e940b183e6222440d80b0840707cc44487db10361c6ca94837915e21c74ac48583040621ea2bbd2f12be61cd49e6454f8e9206c2284cdd7155d134e5d88ace8993531c3994479815a11e40a844bb91620f12241c4d10fe90f761db8be2878b06f48d885de84d71c4c13542e785ce3e32124cc4d0e9233e210fc81b1a860a4a0fbcb39167506c6b1e819b836230f433d942118822acc0cd839303ed066e0cd821e83ef58f40fb8c3b164606c461e881b18822acca75824916de120c33d87b52a1e304a0fbd63d036219dc61e41b1a84204d609a8c3b18821d043a38c430bea19f40d88ab3078a304a0d8cab30cfa066a09ad63d284631145b7881b026a1a9c8a683ab17860c9c7b18ab2826b508c6228b6f188218643a385f5106204d460982eb186a224421281f70e0a21fc591832707262f0a0cdcb6f17860c9c609807b1036066c1cb8b230cde31020cdc831186e2f0c3838c1300f6206c5b78a2502a211940d59583033608046a98b8f24a6595c175854f03610f161c98b231af22dbc123881b00f60a543da87db067e0e5423241358cfa3104418895b110a224461a8c3b0e362dbc559824b078a304c33d8c3d09a60c9c09a8bc2878b2dbc61d8ab304960f144ad8885186a111c2c0807b1d8e2e4c6e043c5956630ec40d87470bea2dbc23283dd18261c1c03d83510d060f1430d82eb04c634f461f41359886206c5b78c13026a11941eecb6f0cfa19ec61d8c3d09762aca09acc13188604d410f867b15f904d6383895b11ea1d1c2fa813515ad057e1d9815f0f1109ae1d98be728e102c66498378811f)) (q (ReplayFast.packedGroup 6 0x1c1c07183472542178444a8165223e08fc12982ab159a0bf476e42aba26e22541ae80570a8614a41cb82aa86bb09748918c8f0d05095626184c71c29094e2358db6847f0394a3f80412212072444a81ab1062005c8f09113229a0d1c9cc84b10d06096c31594428393005c072947f0bc245340208645039213ecabe8ee083930394020801728fe0e5c33e864504aa17848a691090a060d2422e81511545039600b80e300824424418870709a2072411f872d01ca19dc33e839704a60954320864505a20d7492c94791bba13ec4508cb90a762044178435d89a2442438386d101ae140c258880929fa19c4178c3450ee9039611f872d002e17742f181c900824894071922d226e05940728683159613ec6ba8397084e0aae29d875681cb08fc2ee85e30082005c44a8045245a20c4383867b159a11ac73e86c70556015c07242ab808208fc2ee85e3226e05940e480e30ee908fe30781c9802e13440208d510c160454aca8a21245a19dc4824017802e010408b88950c1a06ae2ee8852822f19dc33e860d0bba347200bc0e300821c1c065805b0c8a48b444a825d224608cc1188615022e111c99b801705b200fc341411781c6032c0988117008219149168885072e05c208bc0e30196010402d8645112a185420d80411062184400340cb819611cc09840e38082486c8858614808301040718117022618520bac1650ee9038e02082f906410106383817501c60b6c442804100be04d641885e306e901066578397008213f407182db02ea221406b80d501b2442451081ab026a1a0c1c981150e0e07248a6960b14fe0edc18c81a083931a0c1a482f1034306543ba41358e0e04d445281390e5a0d1c647823e82731c1c8a686570cc20c64b184135865e0d044b793e2808305d406b891101c6010488481ab06ce221416d8707026a4da40e481a1027211cc6fd8bf9064a29c41a2944f040a237c54786bd15a504e60988139019507260718393221205d444282db0e0e45341a082f11bf61a0a0d5c0e3072e13ec02084b283431a641b5414f81da25aca8241358cf604c421888310e0e032c306865f090a196433385dd229a323c1c686fc81cb298407240e3872e038a094c28f11d63d2c68f8d450896226a071c175144217842f1888510621c1c8bd8083181e1e6cad5810b126603b407184470726140c05a845d0252297c38388310356111c8848cc7029e02841a4828f026a06842ca81f914720e920d0c723062a11b43d681f91dd5053e2238cc701c904860ec81d71e9d03964b98ae481c728842f1808302161c1c607917b110a04c433e867b09ee0f241ae8a610ee9020e2438614808305d43888a4b041e16e430a87071062020c098867b072606ac33e85f902e2262402096690cda489a020c2db26d204c423182bb2c9e1c6c072815111be01040fc80e281cb08040988175012614ac203800700d20aac5438a5b14fa1d2409b80a517e20682020c151150e07e453e800301ca01042048f3f1d9e05dc6b340838726111c17588310e0e292c30685e105b624cc06b800d2212020c2e0831902421afc330872d0dea0d92090d14d068e517a041d64f088e0bac4188707149618342f082db1266046400680cd26d227d40418a870d06103c31f840b029e07e464581208107593c22382eb0c1a178400693690f0620c43838a4b1266035c04180070391020e2238707014e089c30682eb0bc2003415d964f10621a0c31985770e5a1e140418df503f21eac00187a700820942180c58105db1d2405242cd94ea203c20a89270f9e0794176847d08a634fa162ca75082a249c3e7900b1eba05dc6d4425fa3e2527a0cac075014e272c30a40a590360294625819516e22ad4125858f07fe1ed412f8cb704b20c6c14a8071026240dc22d8459169e40d4500902e84bf092c1c98bc504e20c9c8d88c4f0fb212943f282cc832b2ad45b880a508f219ec1ff40a598a215b40ca81b1156a097c6138b7108f231440528c4f112631541b58831058a19f40498a27026211ec1cb83e5164a0c6c65b824721261914819419584be309c5b880a5189e11e462889611cea312433b82490d5206544188a21012616e49c3869110ca142c37687dd289614f212fcb7118a2029455a825f144e224c62a82c50e9a06c2162c3e90ad9097e6278c51072e0e545928275178902965b882c5144e02943108c5104be504c2b68c51060206c41f481948603493c404425f858a02946288e7518920654513896107d2097c0d842c5872a2dc45e280a5072e2c9423c8c51064e0c048d887e10e761d1c4198c55189219dc41882c512c219144a883c8858b11e4628867d02622c94180862125ea0edc0d8889107c214c455a831b196e0b143374301848e2ad2052cc51032a0294513839708be11e438380a50796289c3108e75189220c41ca89a5148a45ac180445f88f202941e58a2718a20e5c1ca856d0c42396ca68883109a50f2e5138b7108f20edc33e8ab50262593c03d8397164a0c6c65b93f6814b3144052873b18aa11e4383867d02622ad41db81af16e2309c6288961014e593c09f874708be01ec62481b11aae20c420883cb0b460e62052c1af09e22dc43da84790c42224c62a8707014a094c12a95f90b2213e40d8459192c2296a2b6c747189113e61f48e76814b11e433b81af184e2c944a280a508f2) (q (ReplayFast.packedGroup 6 0x1a48a68ca1221200ac022964f1496010400b87070142182c9ce8217017a0d9447589f510960cc4098802322de52ac0678a70817b4534a808661017902860478069229a442401580452c9e010400b88310c2a1efc0708775102e06da047c069194216e48a6910900560114b278a4b07c2010400b883101261c1c2fc808f0eea016440b81b702020d940f086f906620cbc19695f913aa29140d786152bf6137c6e387bf0262249c16288c514f62a1406482cc811f442400b80691942453401580452c9e0104383939d011e19dc1228329083a0e6410b8135124e3b42047c069229a328430580170056593c020808f0262033413387490651023e884939d00560114b27804106ce005c33d8a870146023c0b8840307e624444e48ae4811f1a9c1f088310126023c488821705fe1b1c9b38927150a2a041678a76811f1d2455d8a8d13c629cc09f8de080d34424015964f149601041b3801710620d241d883ab011e51fc2f080a10cfa11ac18d8069065218544aa8ed1124e0a5c04d89110e92099c5468a9f17e25092034c0a1005611ac30a8017221200ac02280a106360d241a3964f0082212c62e80a508d619f4223808f28fe17841d8839b14960f841b3883101261c6c2fc820112aa0f0c3fc882d019e24440b8898900d2237c2879396819f026c493890c8143023ca3f910906820d1c1d8802b008a0d2402080170e0e04c4b278a4b10620c6c0508329019e0c04b278131019a1e0c2f08dd50bb6044448881a112aa173c71f40cf863604c48f8964f1b8e43dc8898775082a205c65b86fd0b0218fc2ed8e6f293d028606789f4811f005c8848347005601141a4964f00821c1c396808f0c1a1efc05080cf90960bb406740a18e5a1834268910906820ec4015834914961c1c0718677120a18fc27d80a081c713441d88a4b0d06028c32b8ee11396028663b8aa2811f1cb4010802a808b177494491e1069213b42b4402ba21201148848707014200ac0908bd68057028401580170636442404780410e0e19ec3948bf90df60cc41a18345003e0392050c0e30056005c18d8a4b011e010438380cb014204c433e867b09fa13d405e811701ba194c3638c0f14c2038208bc13109ea13f452593bb10960bb2071d10901c601162ee928923c20bac1a482c90ad2011495640e3a2121c1c07181170cf60486218865f0fd610a208bc0e30056005c18d9109011e01043838bf915ce00bc00f83d725560d0c072d3db11bd038e01580170636292c04780410e0e032c05081310cfa19ec27e84f5017a033c9dd8a610d8e194a067c31b109626b462e8c0f082902f65ca8273277102868848447025202841a3834302720f74341402b950e00ac05188848057023c88480bd0056032c30681170356033c017801f07ae0d049ed914d0426197c056402b817a1c1c27b84fb01c65a1c5eb802b14bd038e0478017017a13ec4c784f7026220e402080e30d06048452f40e3802e023c05e84fb131e13dc098883900821c1c33b83b7048a391c07140bd811e010400b8707017a19dc33e83b70262347418d8afd1c8e20e4071c0e51da1033e38392a9035502f604780412212005c41880cf03f20c6c52580a31442178407180cb0c2a15bc0d58217003e513c955814f017a28fa071c1f9014628842f08a4b01c6119cb438a9124be513c55140e3802e3b4418d80a314421784525870701c604c433d84fd07923b84530836b17c60f7c0dd41f98a76150c28d849b0377005c04780410e0e0c6c0518a210356032c60781f8819f005c04780410e0e033c5ba8543093601d451085e30356032c60781bb03f33b4420a880f1346072612684ee819f005c4188749112206c40fc82671576033c55841218136039446340f793de2d72071c08f1072010438380e302162884442813501cb039407b8121057a4124229904c824342042298d5e81ef039422c844d1abe0af482840e581ee039415e8ddf0896376a07bcdb9057a3762071c83901c603dc6dc82c31a8d03de07282c31a9e112c6a440e59b76112c6e040e381c611642268f4520a1038e69a845320920b0c75540a3950e1d24468408f811e11a4175888e811f010400b883101261c1c7488d51021a48749c591c5221e469c9418219088e19f433d80ad0a86006c1e48afd035e1c44488831b02ca0dac1438ae5064a023c13386071612028c59f8a77167a0b4c58640a384ce0c6c1f88df902da12640ef8a790db20a32047c017063601042fc80a301c6023c16040e3802e44241b380e30e9202942bc81b081c72d145a5937d1629028e8268e8d20a2414c25c80f6811f05b41414041802e09643228041022e032c90d86148083442c00b8259063619f4098864522d619dc94f88390082218412b88310e0e288444285e30bc2444c65b81651b02023c247850301ae4d8414782e10146507c36883570eea015c39591170b0211746668d5f08fa071c09082bf01c60a148398255259a383a071ca871db21aa454140a3802e09643208677048a396a047c83109f651640a780a28083005c12c86450cfa19dc8b5886104ae20c43838053171e00cca5e82310476032c085888506d2150c047401780820b6400b8041221220c4072914d28fe0d1c0e488950356038c47c868305a239f435040e3808244240e4913701ca51fc8a681fd1062005c8f09113245a) (ReplayFast.packedGroup 6 0x12a418b80e10092105454395910dba38f419c826d88a64022090c67b275a04dc1cb82bb07c219dc384864905ae475c17b9297032a203c1aa959103ca0ce413687ab0eda21dc0908e8486ab00bc19c89af054e297219ccdad1b56113c6d443178952020a0b8c40f29b205c2169c8990e210a36a4f853a849b206c19f4229a06a116c6da41639c3e167471241218242352422d8eb28243113c2298d4c81374a6c169809b0cfa19dc334851708220ff431f85d700524f54105923481e74054806859d1f65026e04d80f312da26f41aa873f138d03ce079809b1ccd03ce97b929b0452000407986b9072a28f4afd868281e70b4c94d923525ee016428b87190519026e97b82d3253608a41f081370e32000440d851701e6185c375861b0242096404d923502c60d541d083170cb60ce43ef885904990e8638c812107c2206c06880dd01be55a41da820b0a4e118c2ff84ed1bc23b5c489409ba5364bdc114809b28390a3637e89e70415026e07986eb25ee04dc40d82d300021c6428b861702420ce43ef88590c364a6c1f09235049a0c5c105809b013a13b4352424d851a18f2079c0f3049a507218bc14900b200041d0831707ea108a126d2f7253604dc12683e1054d093694d83e10002206c5438de11da103ce97b82d325361c6491a80f3049a12840e695fa849b000412c92f701e6052494d871906aa058c02c83e1026e206c28b80f9072a1a0c18d83f901ba4a04126852791ee249448f8db3126d0936153824d118d0fe61fc89c913050dd61ba8a8689cf0bec24b86a706fe149c0d2847b0d520b0c38793b31c8e139c18d82c10e9241ec14e81f28a4f125c17d86a706fe4bc446b87cd0586125c353837f0d52069497895a90e264f2c39788a12bd914963898aa88a3f15640654519813a103a27ec4fd0c1d143e35184d789ae2462164c2c90149140e8ef80ca89fb223423943fb82520334207853b07f6531227cc74903ed05f68b5817c89e31d240f943e987d20ffc20744eb85f6514203dc02d0292150403d445f89ae117a15ecc1b045a00ca126c24d272a008a04bc81b0132025c15e80751cc513a61ef80ce89cf135422f44e1994254041b680e71325137e1fa83f909fd134e3678a5d135e4ce435644c78e7e0292261c1290a79012602487f71f4205bc71544a583e2264a24cc4cb1231124e2678992891f0d5c3604447888e13aa224c44709d10956223825482631124098444f889e04c2226c44d02611146228813088a7114c098445788ae04c222cc459026112362c681308917139c098444b889604c222dc45b0261121e2c08130884b109409844858af604c223cc585026111ce2cd85f688db166c294445f8b36124a20ec59b22cd024e2d98092881f16d404944098916024a201c5a901250ffe246809287f7175404943f38bce024a1f8c5d301250fa6292809287cb149c04943df8a3e024a1eed33b1be50d4e38b835287af19ec4f843d1903644fa1e5c2010b1508a602c822886d314641b4435190360d4209ac5dd026909c640d827085ff0bfc53f43c5802e238a1d8c81b1739088600b822084eb206c13a43a590364642148c81b05210a4e40d8292852b206c14a404187a20102151c71505450e361e6885086f3206ca6043759036553a1b7cac702610dae01d8bd886d3145c5d942a786de0a9a1b0c36f0cdd0d7640d8f6286af1d244374329a09241a413e9090860f1bdc30943018602387c25f8e16860312e425b8e1485fb179404942ed837a1f4c2ef42eb872a206c16cd3f510f50b4ea2888990e2234e2168c1b10e9201a2167c2310e9208f2166c4e10261018e03188268593018c4a542c580c62992161c06318fd0b060318772857f018c2e8418580c6061215ec06311810aae031899e8553018c4e9429f80c62732147c06312f50a1e03189da84ab018c2cc425380c633f2122c06317a508fe0318c88847b018c618423180c6334a0fcc06314d507de0318b5e83e7018c59941e180c6346a0ddc063191906ae0318a34834f018c56041a580c632120d0d4bb03a505f61fd862282e316c4049414f834a024a09cc23d053d04a628c809282430cb437e411781f21a12064c0c9165104060808b5b06222cb2080c30b061a31f2058c6270552559c3618306811b03e43434063a67a018c0588adc80c7018c046810104820de45d181f311121f6c19f87450e820c12080c71b0202069a046c74300c60e54046817d125207da046c24100c607cc44487db0e262e8c38d83c506aa02341cb837d06c25264a5e410181f2102c49740b1903602c2072d49904b9038e97d8092816302c41c9837903e622243ed8bf72362092c56c40cf8b5e024a066cdd3012502c631980b081932d4c4f4889e818f29a450940bd87ca04c2056d01121c902862ba813080f700b4536406999ce018c6754045802e5082020c5391b1100be03d813080570e540a84023849a0cfa00bc02b2212011400b85f1079a118c4f84017a21200ac0228a4b0e0e01a48a6801707de19b40b28319068a006c017863f0cae4974056841a802f02840118069229a3284884802b14961c1c10c80d100820d0c3308cb3036e47c49b4801d21da181400b8398811f2d5458a80c716390106525802304320344034914d273a3284305808f0056593c020870706ca27d437c813114e2363c46f4023811e))))) (q (q (q (ReplayFast.packedGroup 6 0x5ee24584e315a905ae1c9839510e9056655c8c6518ce050e30c8350827705140b5878a826b48d400241318cee0012090c1210262380422c90c48263112c2268e04824343046ff84532179045e43a830d2b2103f62d59007202604c480540c78afa16ec80b40ad843a0bc204bc42521c1024618e83cb015a415c2ce8fba811b14cc515406f800a005c1c9812d0c2a183c2dc87fb00de023427e803901ce07ec048854308ba14ec09b879f00ae014428586f3172212c43908367252e0b6c3de880f14ea105402493fd012e25d436d80c5950e092c5ff4097818e025c1cf8a1d0622278204bc9e3049628b2048c005002e04b430786150ff601bc04684fd03f600e42058091090205743414091800a14f4206814d024e1e7c20580070d050236094840f2c3a1acc29d406f800a005c096860f0ff6185401195e30252130c1f783fb11162c4c0a686212a8e1c7c0624023800a005c30a95e309f9001600287231a710016037808d004649a4002828680df0234011806f1a7200149278b912c3901be03781f310de08fc04b8395048a02440d28275034d0246037808d0046024411e8097072a04840dd80f90136081c342409780de04840dd8091047a04d404b811701f9025e011809b00de029409081bb012208f407c8399090e025c342413580de048427581ba824301bc39d823e8123125c048409981321462037d45100de0bec69c4117811a008c07c83530d0903f6046802301f2026c0cd840b076e0b04342831b137e1f3435f836f288e141c249406f80de02460028d3880df13e407e839501221f2408b80230136023420580f90cd60b040be89bf063609041b782c700de0a5c25884cb153658b469c4117822e008a048c7490fbe1e341ca808d004649a407c809b06e6094c36081f9012234e409081850412121c0c6809702b20eac5f141218d820dcc046802308160edc0c294be81fb34e40468023000a102c07e847509620234011800508160e640e8854281fb0234011800524d2123c43d809b0e920dcc1299451073232a412091b10fb2452c87485b90e26292c76f84210e5d03b6890805e81c7465416f408d811a34e204bc39506fa038c04b83af149d038e1bd8120812f008c1be8005072a294c0718201058a025c17d843101da2a6c06b8f3081c70df41bd839501fa0eb47fe8121041e180c07140fd8e1e0f04264958d01c700140118a5306f63ff409087c312aa0bec54d84ae811b00140468022819f04a439580e280d3102402f4063825238da02fc129019d00e6b1a84fc804734e4011848e804b0fa420783e50065008ea28802305a60b22011d4510046151400287130c1e18542f184fb026a00941d58d8301da0cb4a4983c9130e2f8a012c81b05b20b42011c7130046009444c805e804b15140128039000a0e5c40d87130bc2441c7c8806106fa0b0484640398e2605ec0a88039220e3cfc031938b1ad1018e22884571e720e3479a40398e6639fc937402380460bac1684023800a13dc30685b904020bec012817b02a23cfc011803900d1008e2fc881b092e4fd490b92ed105620d423a84b722961e443d187e30802451c0c6818f00c603f4011844910461e4c3b6819f10ee06fa01cc02502f6001427b81511e7e18342f087130556018436f8f20804b15e41684005862e001415481e10e2206ac0028253035a07dc3608025007204dc09d8143051e06940d08025000a06b40fb829b053208fc0f082fb0a2208c4360829f05520f2406b80d901de085c14e87d922961f9415091b5032206740e984770216302c2cf42a1873a0e0c15041a1800a08fc0d681f703c21b0401282a90792085c14e87df0fb21f243f2838924aa06441de81a0853b00140d681f70d820dd4012428f847e065c5434039800a094c0d681f703c20bec01286c1064e08c41b991b70fbe1f64433914b0fca00e40d2847b053a3ea4ab28bb70d2500e601c800504a606b4012837f0c42081c14795cf1b7a396c405428f800a1b040128373236e1f640f082fb0a220b0c382959f035a1f7c3db81f70d1e091c16183730d1e0c6c16082910c9a0df48454039807206b61cb81ab800a0dcc11f81e105f6009436081f9030a157a002c2bf035a5144167839705f600940d2837b091e1d2414781ab027e001215fc1ad09e20694012835704ea0de20d6c81b28a20bec0d6870f0d7e25bc31393b30b8e0c1c46b9628835b123c1aa82bf004a0c9c161839705f61c4c50f837906ba018ca3c83c901b20b4417d802506fe06b4740891926110de63a481a686ab0d5ca288025064e0bec01c8621059e1d2427381f306360b040d38379048e1f7c3e4875b05960b1c3708297093e1a7c92c86c506fa265484443178bf25142150c4770b4903b63878431159603b41d68730804b0c5c43d82cf0582206c15081f70d822a1c123839503f200943e387dd030a0cfa150c74910de1d240f9874905820a8412381a685431d240d3945105420b0c17d831b00720d5435f81a508be11ec1ea903286ab0eaca7742a1a8a20bec324874905421f7c42183790dda0eaca3985b90b42064457c894c85431f24150839503550c5e1c9887a85ef11e44d542d787fe00ca090c21d058a3ff2072c99309921d42003c497013619dc33d87090cc6197437e82ad07260e5c2e1861701ca14f49d68123000e0d945a1812105b6) (ReplayFast.packedGroup 6 0x1584a5580ca812b00f401b816f01360254088d053036a05dc9ad8f6c812b0a1407d803b012a04420dad053030e3f920b7c0050cfa00dc087c25900c30e5c441403d800a00dc01e809b0cfa018493580f080c3043c01e8037000a2a1c33d82090e3e026c03880f126d20d0c1a680610a76032c6fd86f70a362fe42c184452b9e1a9469d93cf036a0122030c05907ea14e42a680e301ae052442f806081e341d40c381771fda4d6c7b940e3846e10ca030d591225a087480981771ebd00f601b94ff00c208240788005006e00f4030867b150e075c07d9023007601f43b1876d02a252ac0d781230f623dcc747816f03963fb201ec00500c2038c08780fb006e19ec54381d920d6408c01e807d0ec61db483a8151030e06bc7f687b1085e3a3a0ecc00503af2e5454a410f841203c6145902320a60d340bb8f6c81c753fc01b406180c200da042c67d0009018600280478cfa0e8a01bc005008e19f433d829900c2075c79d803704ba236400095ce806f00140eb8f3b021e3c7c0308299008e082479f871f010a00b40189123045a08bc7878f1500ca00dc6b3846908de486c1608f371e663bdc7a087b301fe077426280e2806f0014030822d1e1e00c400e81d71e76043c78f82990576011c33e8085050a2a1c14e8f330836125c2538003006e21dc8e580f083af00140eb810f1e3e0184023867b08ea07646b3825b046608b41178f0f050a2a1c69d86a30d9a06d47a1429d850a03ec01e829d00f9096e00280470cfa01840ec8d67021e3c7c07d847505320aec1048f3f04ba096c01a80531e66000c24e88770ede1d9403e828502ee3c3c1a68ece83b3043c78f82990576011c234846f1e6e3ccc25f81d90eda0ad20ecc10f1e3e01844408f0f05c2082490d8ef701fe011c2348f3700ce14340ec81db1d9e0d2479641d7800a018414c80470cf619f41048f3f0e3e02149168895226e0a84787829f1ace11a423787991e6e3ccc15288030f663d041608f3b057e1dac3dd81d68583100c000846c854b001403080470cfa19ec1508f0f053e359c026825d045e3c541128895226e082438f922d0f32043c78f82e105320aec8cd876d054a1a2415f8f3b29a2598443442bf800a043c78f8061008e19ec1508f0f053e359c2378f3305320aec15ad2cf22f6000a0ebc005021e3c7c023867b00c20a8478782e10cfa0a7c6b3804d04ba089414c82bb045e3c548e3837f054a1a24104921b1dee03fc2378f3308d23cdc44a91370e3e48b43cc8f3f10021ecc7a081332cc23b8c79d81d7097e2932150c87900090a7e0878f1f01f60a6415d8f3f008e0a14543829d000a005c03e8253006e3544a65429d85c21d9c3ea91f4821f018416a829880c3001414c88bb1e0e082479f871f053a3c7c68c829f00c23c7c087824b27f9043e00280470cf643f47a1810f0cfa349409c91111e1e0a043278d6708d23cda087c005008e34648eb8299057619ec33e8723035a43f41258f4302721a248888f0f0502359c234810f1e6e260432782e71e290a7e14e8299117608f40028f1f1a32082479f871f00c3018417c8ac504a6359a14ec29f053a0a8469d429d800a011c14f8a871e0e0a6415d867b04121c7c14e8d6701f600ec03e87610ece1eec3ea82ab1e1e4da45ca8f15068e09cc98c868906d90aae07d82e123e90a760028309008e0a64783867b053a3c3c154c11122f6173c001429f800a0c247838299008e19ec14f42a1800a0c247838299008e19ec555829f851609f46b38f0f053b4da48bd82da85330014023867d06363c7c0ef82591e0e0a3e248874904cd0a360ef824b1542099a042c0470a8611bc6b3853d0a3a3cfc04d80851dee05dc9b88ece810b011c2a1846f1ace061c79f40479e7e02140238f3708a6593c6b34047810a0a3c6b38299051a06640238f07053a0a2c68c8f1e853b021414c819908c23cfc69d829b891a0b9214cc005010a0a3c6b383cd0cce3c3c14c809b098600340bc83d71a323d043068f1f050a34ec2e285bd15c50a6600286671e1e19dc3248085051e359c2768f43079a1064a46841300aa3c1c24b8003050200549ef8f1f0f560c6c3b682bb10ed0a3e00283cd22020364949800d0cee026c48140859e7e3ccc22c8d67010e0a3c78f8f3f1e6611646b38b8f0006112c79b80851e1e007c02689dd1e0e3d0c13e8015150e1924357843f08821f4469d428f9e663cfc22c94831acd0a3679f845908a63ccc9498f36850f001433b81de82cf059c7ce42759ebe404c0b681731ded094e0c381811ded09166d591df1ded059e0b38f3e847f04a414684c2847b2a54543404f8966013c65f939f1c5d08c6221843f0136513a114c48d0b2617d2104d4030009081e9b2872b05b5017e00281290a760fd404d867b10a6573c02f40ed813605e407641fb800a19f43ff840b014d07e612c875509120c6c11482590eaa122418d903683ef00bc1d84199813606620f9c4870491078600293fd002e5072034c5b90b8a183402f806928c906fe30181f108e506ee3908004835b1c8c9fe41ab8cf600120d3c1f1000a180c20f8017043211cc06884091e6106960178d688343113c7a5419f800a06c400b8738808b0014a8880450be90676002870b07be0fc42b5419b903617f415a418d8e8e28720c2c41d0a4604ac2b840f181e201f20bed4c909fd)) (q (ReplayFast.packedGroup 6 0x36406b8115021a032c01d939f0daa0074014802d14224c7408380d50062085c257820f02c6169c54d4163806200a400e840302de2aa201dc11500c2036406a809b02c6183410b803a82c7018463740c3822a04340658107022600c40168029003a0564098939f024e14f44ce8207147901860838115021a089c03081310186032c9cf8769024f010401f40c380620a72030c81b044e005c0888107022a0434089820101b2035406b8031005a00a400e843f0d06032c50886450a4a0874285884900c2026c4ae839709860e544c98319132a51c412886a307360d1c14b80c30e96049a036c06d034223aa093c0a510962a62061c1bd04060ee43f387f901862ca41238ab881870f0c4f494dd150d018600e8031005227241f0801702224c741cb8395095e11d406194cd068e0db4a3884090b72167c42087dd105e01843ce818a818711d400b82971c72239c20493cb255e0e6c2dc859f1082211c41787ef040601863a582f7036100ee23980378f3e130a005c0c302ae00ec1048037275a018411880c30ffe058c29c809b02e61da415682c104261974093834500b227541a0864900da4854077802f1c46385c6e78d851c060c042a5800a80db21b47a5845300d90b061048037007608c403087ff0186058c29c82ad0ed2016409882c10bd60b2416381b5058a0872156c34305590b2604d8659001a037c5b142c780c2082401b803b275a1ffc11880c30262058c16085390ed201641f0836704da06d437c8627058a053400384d2858b3e4435c42c184be130437c83430369058e9d680cb02c631ba05bd4710682518a030c231041200ec01b93ad026210b40658061289e0a7405b8d3a853b197c14e92af279610ec1a083dc80c300dc01d93ad01860182118c0c3007600dc16093ad019608c426c84db05874abc63742c1806e082401d87ff018605e415fc1e30d0509b66d5826d2025078e04d884900b218fc1fe86fd2bf2071c19789c9068226342079479000a31ba05bc2e5016e043e24690d48187005c01d8037021e030c11e410f8412043c0f14245924e1cfc53941e38ffe4eb40bc80cb289e55243064179885a18fcaa394aa821f4eb40cc861501961ffc34180590c7e0734afc40c3802e08249d681590262043c04d860d093618544108245109205e43b48173057e0ab41b292751096463c06181e2857f01640ac86f9024e0cb41a1877b13aa4ae4a9b42458196092429d410f826210b409883a3275a032c33380f1021e091212ac39702a1058e04d81630a75092626c86fb0a3e10a20b9c6452bed058e0cc851b0539055e54387470e922ae205bc15105ca0f6424685fd016e0c6c0ef90a0821f1164704905281e7055c2bf406380c606c2078ce0d132241aa031c5fd017a30b2030c02f0452388a023c9df1a2900ee023802b807600dc030802b0a56026c07c80631b9e388c0878d8501e617e400b81ab0c1a18540b18e1709b203c20b1c54b04aa092441e864f0f02389c9e28d971c5a2332079c0f9021e36142b980f31b55043e04d820902460d141f789872cd21ffc0748d97019a058c9e0891881e705cc71140f18136111491f851b0a75018e01b8085021e00dc015809b106e4a0c8ef80d9238a185402591bb236603e404280f1123a00c41ca80631c6e11a4a8b8993123203cc1cb81e3078e52da078c46f08b900ae078802b006d0ad61c9825884e70e4c18d40f180c200dc01d80f104e50aae00b941c84e7021413942a5842216240d84273874609166df81511b9e09f456d8dec81e3018401b808523be05bc0a895d30246049c1b28de3002e03c41cb91b3074647140f1873d20a60f1c1468ffa83c732dc0f1903481e311a49614061806e01848ef80d701e253fc0d5827a81e3082401b806123be036406b91bb238a026c30a834703560d3c094899328e231ba030c03700760214104926b00c203c43ff81ab04120d0c9b4803b1bda388c07c809b006e0d346c2824501ba035c075827329f2385c065854b00b232dc48e88c905b50916104834d0686026c01d803704f60d3c018879f072a04a429c83691bf60a7c22295cf01b203a49e78163048a545caf240f19c46082417a834d1b0a43fc078406180c206ac17a94ff04f500162708004800f001c0024017802e0012150c2f90009057e0af800483eb07d4002423b8476001214fc85300090a761eb800485330f14002425b8e520012097c12f000900fe01f800484430884002425190d20012119cd510009089e884800483bb540400241d9a9a200120ebd497000907263ca8004836b517c002416f8e1a00120acc70900090446383800480c30014042926b1b7e37b433d8061051903c60b98daa80c349ac9b482db03a2054201dc005007600dc104867b00c203c41a6811100e2346417a8c9904f6212401894ff0196026c222411182224282078d06106360004078411182ee3e02030c03b006e011c14080050cfa044403083a302de40d42b281b482230c6c12c903480c3001433e809b00c2044204ac73f1a65011e543804700fb1d245464047800a2a1c33d867d007a005c54a403d8e921d1c0ac403b800a03ec01e8285008e00ec113807d0ec61d9c3d387d50cfa2a1c04a81c9050a0aaa04ac2510576077a023c095006e00140a88047039a06d20b7c00500e219f41d1860d20a604440bb8f6d0246) (q (ReplayFast.packedGroup 6 0x4f2c911802928e20c0c2f482fd116e00b40b7877f083a026ca7f8ebf033a042c06583e1015d042e08a810b03a502be104881b00e6026c1a388b72796488c0b7877f28e20bf4016841d29fe042401483030bd200440428017046e142c330836d047208d4018801d0b7248941a6841b0d460e5c05784750b3e21043ee88570976181c3a38b5516b618e458a40b784120bf41ef80b6844f08240b78349182e05fa084c0170aca0a8408481d280b7082402d816f22460974098864307ee1bf429283410b2d0676104829922f64a0c0b7819d068e1bdca38813303a653fca27878684270a84562420784120d1ca2093ca84070a8494b41b782de014c1cb94bc82ff005c0bf419d84120d1c0db93ca831f1cec244417f81ca51c208dc4251b49046639f8e06822f2cc4080c15105760464080831b009a2afc08b82591dfe1d240884117857602140178d5b24a62e3c043808907160edc141801d01ae0aca026c30b0099040640d81b102320aec0a8811b020205fc123833f0fc21d744198117005e08a40c7948f0dda0d845754117843a021412c831b1dce3bfc08b8aea82ff040410e8151023206c4ac8817f1571040600b823d1036054408c81b102360aec123833f0fbe21640ce81ab010a0c6c12c8eff02024dcc0ef419d90360cfc3f08833036212348a8819d2706029208dc203002e046c5bf4203843a06f44d7817f8b123be208cc17f023107de1968398839313945bd41bba55e134412841a19a3220320c5cb21168207dc58641858bfa02f4b26417b873e099a0bac633078d05ae24582cd185d05563e8843e82a71d2c4f2411996ae05040d841118b9223b2086c10115062af4026c30f150d00ce90f825722d621840268011006503c63a48d32807700ec66b847919e1038e3a48c66819f1cec64040c1a4a60e2c098860d076e022406c8118810301b411e4073802e055a030c07300c2116c2278e0080e7380c8618453218d01867028451218900ee05084850be90046658800180e60004157801d005200b448480e3013600c419a80d90102035406b80110222005c37e8129132651ca01bc03b00c2062c6f7400180e60e5400e80f1021a020406c80d70da24f2c039839301c6026c067800101aa030427e8036821b0204341807307260074014802d1422038c04d80cf00e6036400080d50756075c09484731cfe03061ca874d09fe0302071c0810d0600b4014801d1422038c3238073003a00a40168a1100020e540aa810d02a600c400e802900e608bc73f860521da075a0a9c43504110436039808101c60364018843f01960e54016801d045e00a450880d501ae13fc0be810d002210240d483ab0c09043607180d90062020421f80cb02fa189400e8a9b18de044412884032979038e98e810d09f60074014802d142201cc0a980d500e605bc0dd83470efe038a0a9c12f18dd04661288c6e821b191498e80cf00e603640188081087e00040168119021a591c30a8153001609fc3ce4153802a26bc0b58aeb2b22091c186848b0f3a3bfa067c27300e703640188081087e00040398175019e032c98e810d0e01033e06a802d0062007401480810d062844067852502ea0f7c20e807302a60004085817a82eb0074016807302a6000406a817481c7000406a802d003a054c0ba40cf98de00740188029139205bc040802d019e038c9b29123299a1a0a067ce7f019e00c4016807308da156c000801d005a01cc34e40cf803a00b403981530002035473f83f102e901ce00e8031005227240b7808100020354016809b00e6005c3368de309fa0d9409480e280e705bc0408031005a00a40c2868308160ddc067818501021a0c20580d9006210fc065817d02160ddc1178543249e0c6c00e8029005a284404d800101aa035c112899315361a24008822728e247741a481af082a32dc243847d017601cc3bc96051fe1062e226909a830b026c00e8029005a03640188081087e13fc0659247142227240b7800101aa31dc0b14135804613fa089c8eb02ad04361cb80af06360462078c6830103044c04080f1013600b400e813506920682078c0810136044c0858277003a00c401489c9005a18a40ac800101aa58c437e855b021a054c1ef947129460614098839304b203c20c2c18502f7074c380408184ee0074018802913920354016808102ca58c2040c27700620364014802d003a18a40e48113026205ec00b808109fd05ee06c91e91bc60ad4199408182f609dc01880d9005200b400e86290392044c27d808102b2272437e80d50632062c0d0c1531545062e08580d90062007409484b108ba2a6c1ca88e91bc505ee0898029005a007431481590062272437e813101aa010418c8aa2822700740188029139204c4016862902b2000406c80d5022610f406586fd008205640b1c3190ee9044e00e8131005a000404d939f0196054c3ba810d8aba1da2078c0d901ae198419986d280c3112c22c8de88077379c8488453212d005619c845b08a2402a000c03101b200ec21e810702260454086843f0cce04c404d939f0c920184259800101e207e412c8015018503c608a803101b200ec21e809b087e04c49cf8107096618042ac8768802b23ac078845508b636e46a38de7002a3722078c00b05ca14bc07840c3950e0f640bd8ead212a41ac00a904a8077018463780c300c2) (ReplayFast.packedGroup 6 0xc9c9c0808c808f0bf488a80b6800b00c401481dd279651c400282ff11ce0244aef80572cd2109c207947103ba4f2c00282ff0122015cb3480470062577c00b821d000e00a40b780e501aa475c3ba964f22f6223c8d391a5112e012c02281b302820aa4606404b802e023442d881b002e07749e5800505fe0244023947100ae59a410e80070eea02344738a31234e45ecb2780291e4e0c9402593811bf22902002c209279651c400b821d000e00a40b7805f000a021403c809d0dfa082c1a289dd003e021c3ba407980be0244a389669000a021400b821d000e14fc3ba4047a8e2001c014809b2cd201e2002c007002e05bc023807f01360014261407f82de011c1b680d72796068479e8683006251c402f80912bbe005c10e800700fe028c530877522f6469416d40a3841251c400b821d000e00a40b7809d0dfa082c1a284690ee902762ad8426808f00c4380804680ff040400b821d000e00a4391831b04b227dc43a8eed1daa3ba47758ef114de3b9a023c05f012251c4b3486832796005c10e8007013a006402383f31a6201fc3ba404790360274014805f01223c9c19294710d0600c4aef85b9002e05bc07291d7014603e4351804708ea02b405a82db04820cdc3ec875f008902b640d8101292a27dca15859e8147027400f805f0a1e4f2a04ec2090052017c0488f27065e51c4003801702de027407280d5044602b204ec6a3013a0b5a048c209005205bc198956f06c9017e9e581dd006200a40b786f70df209ac1b292c100ae089ca7c8f270036017c5308695081d017e00b816f010a18fc310808706da1b5c065405780621c02025c20d0e921192023c017043a001c39181bd008a26bc2c48ff11df23ed480181410ef900c6014816f065a0eaca39812f04d607749e583650dee197417f9493072a50f2003c81b006202140258007150e04440d58137002e399c155833f0fbe2164a3a8046809700c404281ab026e02ba003c00704a900c6003944f002e00a40b78179275a009406586730dca00b61148112804b08240b7829d02aa2fe2003c029002e026c0128007029600b437d851b109204a4135810b255e160c01881ab0d92021c0658a9b02f900c612881bb014500b604d8007072a009409b8029002e05bc29d8eb72c9e05cc01682270062012c07c887d00160e5c2b981d10636203c070892711622a1c2728a76809700c4016816f0a7605cc003809b002e1a0c025876926da281a025c2092c9e04dc014801702de13fc005850904be13041a0806d23ae05fa018c2090a76005c0b7813103c500b60b7853b02e6593c00381490296026c1ca81370052005c02b8099005a51c47939669065e29c44e48a07131a137c207800b257214241f3880f0496399a016c2091036026402b816f0a7605ccb2780070292052c1ca8025026e005c1cd8341069247c4688868301f221f40b8800b03224ae4176880f005a206c3e980c509ca161c5f0402d8e9607245b64007a95e1e7c00b821d004a00a40b7802d0062006c198851d2a8e048c069845d0c7e18c4b2781ab01c2029c003831a806300b403a94af002e087404d8029029a477402c804b16261bec094826b044e042c07092af06b6160c065402da95e1e7c00b821d004a026c014816f150e00b40a691dd00b2012c0288b130dee1bec094812f04d63c9c113810b049e4abc2c180cb25420b6c4c58414805b52bc3cf8017043a00940b7801b06621474aa3812301a6117431f86312c9e06ac4078189000e029a012c09b026e00a400b816f0d1200b41f78031025214ec589809907c2593c0b980570122017c1fa887d14e23604292800b06ca248430b862f075605240928025043a076434a869b1dc203bc1cc82bb101e012425e81e102ae0874153824314ba079414082ef100e10ac6cf40918d0603b447c4057825205bc29d8099010a587431f861f18ed00c6104809b005a0fbc00b816f02fe0e6c1d580310dee146c424951702164abc47480912542031c1a5805704360e5c4e78d3104b2021400840c7a34e00a400b83b70d0603e4a7680e100e5024604d92af0b06005c06585cb22f60a64109886b010a03e41cb84d704b21a8c14b8091078e22c40638cb711a9024640d80910771042e4c98493053e028e06c8502806308240b7802d013605fc1a083ef026e00a400b86fd0a763af431f85fb2c9e1a0c43e800b00624abc4c98d19279e038420a82e9009100c6104816f005a026c0bf834100523af429d86fd0c7e593c1f085fb0c5e0f4c30b8b1307de04dc00b872d0ae600c41cb89cf063603840514031806202be00b8747007a06f2018c09b002e2a1c0f08aeb054e33d40638d12805b082404d8029002e05bc06d8c170766057c9e5842714e21afc15f853a8053082400b816f068e07749e5922306061984912823706da00a4103802d29fe212409483b702fe1a0c06a91bb06d203e4282402d841205bc1a393cb244608dca3880290cc20c0c1b68239046a00c401680af041205bc1a393cb244608dca38802902160e54099866106060db411c823503ba130c2a1817f04661a8c0e984a71329042e104810b068e4f2c911879f0a86593c00b821d069a1dd2085c209068e05bc9e59223046e51c4014866106060db411c8235006200b4057c46d08061a8a014c209068e4f2c0b79223116e1dfc3808209068e)))) (q (q (ReplayFast.packedGroup 6 0x2412c800d206e11646da400d84ce0a3c0064009805a0c6c098825900320024133800d8e922a1c2e48b54801306ac08a8009099a441c0989039205e079c65f800d206613a42ce8fb703d607140d44019826200b412c831b051e40bc10481ab026200248ff80190cbe04540f392d1099a00341e68d89063650dc9c5815900b608541ca8261092a0d24007402d801204c401882590356441c32f92af0636199c9c5848d11d608f2004c2090356441c9c58131005a15a43788005069a0d14004805b28ba0e5c9ce8105235e096415b80dd141602cc039806b006d01ce10481ab220e0564016800900b61bc49c58569068a00141a6945d235e0374098839704b2041415b8a0b0166159c29083df194e13cc54d939d035e17e42a284970c9205e40e2806b00e601e403e859d1d4637c4832836b207101f678e81811bd501e66c884531f8d01ce79090a31d42427c08e8fca80d700c424690291661017e29b85490a8e23ba02ec0a1219a22cc86c402d80b607340d58ca700b60e5c18d8215022a0884883938b00be00b40a7805c80bf06ac653805b042a4e2c0988cbf00bb0594007402d835600dc2448287006232dc01685fd0b8a436202dc1ab194e441c9c581a302a2003a004c11503560024a1b805b02a206ac0049437220e068c9c5800e80b7189c1c38159042a0e541cb8a88809b0514585404b903e2cc2018c1b1009a29e2007c0050062012c02a800f022d015e0178d691ab612346bc400f80ae206c00781310062096418d81ab000a05bc37d805d03f2016c16e836502ba198433380cb07c20e542a98927242200bc04784ab02f62c2202dc209001e00c4098825906360d1c0f7805a80bb082400780310262096418d81ab194e085402e834700b7237c1ca805a80bb012c0d58ca709e6085408a800f026200c412c831b000a05bc16e836504f21ebc4a98395124e0d8a02dc0051a764bac122405784120ab4018831b0262096446f801f950e001454a400f8062012c02a81cf001d006e065816f084e0924306923a801f082408381c302de087405c81f724de086400d801f06ca07c441082ad0cce003c2b4846d012501562a1853d081a417401f404b835604c402585430a7a146c20b805380aa00fa025c03100ae073c0d58131082600940188057000e085c12c831b000a017402d80530f862a440168037196e012c05d4053835604c420980cb0cce448402988df040a2b4202dc1ab0262104c0128031000e096418d82a311e60e043fa8601019615643338a1b00a6237c46e405782620c6c0d580bf0c061fd40148056806306ac0184057882600940658667008a014e209848d008e00bc02b81851c1d011e2098a8707b22de2018c005072e107c1c99545025a0b740188045008e35a4025c02f0479011e002832b027a05041cf8b5680631234022402d800a0a6c65140258356197c24180ca800f31bc002c017000e00c401280050eea0e5c10e4005841200140b78349068a305c9e594710cba195c03c4025805a08cc00b93cf000a14044aa8007004a00a601f853c804b0c6c00281ab006204c412c802900a600b4110811500da0094035402d800a04c40148259063600c40d5801700be00b2018c029000a014c47c81ab026214043248031000e005cb27917b234e0a641098089010e0e2c02f80d50022006c11482b905b640a402d84b303a6012c20e8897008e03240ef80fd02ea030c6bc80f718ba0c4c0c5405b842600140d580170532017c114838b22f600a402988f90a0200c40448011057240a416d800713ee21d477c4053841200140d5816f053a197c0c992a8800b00140038029002e014c14c85650466016c04d85430a7a14740b283972416237c039405b80b60aaa035c07d150d016e00280530532005c2b28221022a0e5c01240579ad23c841428f10804b001c014819f028a01cc035825922d6482c04280250195014e0028007002e0aac029805f00b6593c8bd91a703a6012c13a8391103601c40a2813b00063bcc22a846900ad016e00b805b02ad017e003809b0986150c113964f0ee9014e1558005000e014cb27917b234e074c25981910096001cb278543234e00c400b805f00fe0a94304816680ff206c3ce8c6b077e0bb202fc00500e6001cb278543234e01c4018801700be0c9c1b087490e8e0e5c594405f8bbe08441528bc109ca059a029c007002e2ea40148775009604240e980530b2a055a029c209069251c41a28053011a05842b186ff04b9016e104807f000e00a43ba805f0692012ca388109062a02342b0809d0196016c00a408d84120d24a38816f182e59a4069831880ff0824003802902de469c1018775062a0d2460b804b28e2074c0db86f700f3156c18c405fa026094c6d5404b841207d40188349130e04ac9e49470800b07841048079000a0d2400b821d000e1dd410991a722f6593c025813f0006002c02b805f15d501e610480050692005c10e80070eea0d04234823a80bf04fc00586df112d015e77c8ef30ffa3bd2025c209000a0d2400b821d000e1dd410991a722f6593c1a080310052012c12d889700ae0c9c02f80791456278c51780a50afa0d7453380850716046a03cc017062227b202fc21d15d6298c52882750afa402c80387711d09015e4f08a1506222872025c0170062026c0238045009606342ef404b9036) (ReplayFast.packedGroup 6 0x2a1c042811104b20c6c00d8181030e05dc0258f6b1dfe3f8400c802503da0fbc816901b0e4e193c81c85611e95012e08881df262621743f1824d005b2a845bd401b807e008435b86af0c921a9c0258085150e0c6c12c8111206e077c00d8a8700e245ec8d3964f08d23a34829904d20a203d424f864f088e0e944548822803723ac6e0801b26d20094ab586a107b63dbc407802d02d2107c0e68f088097008435786490d4e2a1c341802f2b524bc4310853f26d20c8c6e8864f1c3100fe3578393007e1cfc5e8403f8d5e2a1c01f802f010a06b45fd824b00c900fe39193fd0d4e00841c986af150e1c0c324873f17a201ac120824b18ea021497886210a7e0edc19183e100ee029404d804b03620f7c0a2803e80ef10942438e1880d71a9c1c98bd1150e1924014821f0fb2192c327959f0a16019463a808525e2188429f83230096386424380a480cb5214014405d9b62193c6dd40218d6a1c8c69b401180220024010805d000a26ea02ec09b09864f3c25282c280430044231853d0a3a1bdc28584c301f2101c1fa840501360f840048017004211bc2dc81f12cd206fc4508d8108e612d426e91251a32089402e8263045a006c9b486a5072a545c16e806500d201ac039c1390496196c4e08b8b176a20545dd406b80d60a2c03b8ec51f9a46a483f406b9ada362c0b68e2a80d3005c11e40658a7a1bdc3528d81002e026c032863d10ba1ee411e8291052603ec2a88ec51b4246a47dd406586be04e49de90590302370a02ec0110a7a1bcc00b809b098600840df81f108e603ac28e96690df60d941ca954480234714008405b855a082202ac1fb0411014e40d813a8097082c104404790360c7a01fc81b152d00ee40d8436805b0d3c1044029903646c2012c34d0411006e1a3820880330d24104401180160fd429c8059003603e400c801102e10066008840f04121ffc04295f7013203e41ac809b26b6001453880190dfa01ec34d86ab05b6249c598401b801611ac00281cd0019006653889208017002c20581cd04121ffc053401183825152007c60d18dd003604d821d037e1832005c683001308240ac813103564e2c004800f001600341c28d750022029c12f84c10d720d0c0da8005273a0202008c1ab0262003c0069247070a002c29e805314b50036005809b001206ac9c5853b0196146c014400b801e00240d5938b0262192420980250196199c00680190036002c016831b21fe343c68c896705e60aec058946d002237646ae82e68023116c86b908300224342016cde708b6425200dd06b08b63722005c019001a06ac9c580090262003c20980cb004a002c7068e1302061b74543827d1b7200b46b0803f1bfe006c26c843b0c1a00ea01fc20903564e2c098800f0826002400680251c26019400c80cb02b219240f48e110492198c1a2816d1afd006e0d58131001e104c9c580090032006c065402d82620e8a00dc2290412225421e834107ba1802005c0190356002422d81810015006600681ab27160024098800f0826032c33380251c1e41b400c8047050a425a00cc1ab2716003c0988413004a003486d80090196199c836864906120c6c87f8d0f1a32259c9a182bb016251b486980118d160b9a006c1ab27160024098800f0826032c3338025001a004400c84571bde3744715831b21fe343c68c896705e60aec0588ddf28da08ac71087c11032556200cc011026206ac00783d9271600240178e22802304c40d5800f001a00249c5845508b2002c6f6852f21fe0b9415080f2801f00b400b800f0032006c080801122d9006e007801903564e2c0a886ab020200444fb8056802306ac007802d0012217c0088083083e1aac306801b003204c42598b510e020b6c0d382b8805b003c10e401b83560064004938b026205443558101000a0e4c0fc89f700ae2aaa007c209003206ac00d83970a2a0c6c004938b02b200140bc802d001e0d34040402d839e0024257801b079a00a400c81ab0262197c0ac8179039e4e7c1cb851500124e2c1ca81c5005a58bc15894e50c1a1584007402d88760e5c002831b035609849ab85610095006e00484b303564e2c00480cb005a10e432c86671a56041c0598a1b0aba006a016c1ab271600240659121095a072c10481ab2716002406580292556003a014c0090356271200cc2090136006402a935b03564e2c0048005026207e48b78259063617ac0e684b31f22529c3a9841f0f3e010447e82b3055a01b4543892715024ea45424019800a06ac19e40098012026c00c85eb2d0e06ac883938b000a329c014854326b600b41cb831b006e122465b848700d202ec870844d21b100b6004809b0356329c014854326b614ec37d8005003217acb438115220e4e2c0ac926f0d5601d41b2803700de19842448cb7090e01a405d8e9b089a4382014c20903560064004809b022a04c40ac84a9081a00a4093935b055a0734937959d2bf1006610481ab001204548838a9109fe1fd424195e301be083cb398b19036a0ab4392803f0a860e5c9b34009826206ac004811515224e2c5d78413006e00343fa84cb09fe120c883805b00320e5c018401983560064246802f1c1d006610480171a7612348668e9b21a6436c1a3834920da0174137400d87b2018c188847f19a202f4672400980120e5c02d4009863606ac9c58131005a)) (q (ReplayFast.packedGroup 6 0x12240088201271647142f9921d08e211a439d802d0006014a008c48900224eb40d5810d010a04dc00f873b009500462448011031e000400f802d0062469c0a280190026096408885d880270004018808502620304246810d2486006c7a3401189120044009847108de11a400e917b0e76000e000808504b200c400f802d02220514015867500050076244801303560434381808508d211bc23880710002077c018801f04b20a341718fe71e124134829905101fe076c1f683e30a5a019c25c83d1233e1434132811f0a25004e0008031003e2e3c01980872c9e022400e848d01ae00840098f09028a01342778b7a802709f41338013076e0acc74c402195420eec82d4013809a099c788813104f5004600f80132c9e400c77880792001003e0008044801b0004a10400b805e37ba004c2e500030004002800b001200342a1400b80020024005800dabf631ba005c00d072a14ec28e800b0df605bc00080f90356003404d879f10d6032c00780e707520e3c13d85bf06c9003e002853b0252002404d84fd18dd002e04d853b000206ac23380090c2a1bec12d8c6e801300040d5816f0136004429d85430df6146c8e28009019637ec9e7844480130004008853b0dee150c0b7800d001200741ca95f88013000407c94ed09ea00442a18115119a088429d851b0252126437d86f703560034004926f083e16dc64e4009872a0032000c5cb004e008400780010016002408a80cb00860a2452d400b8042003c0028023001631ba011c5cb0042003c06a809b02de14f437b81628043026c0cc800d065a05bc002800915ea0082007c00d072a0034196816f00461e7c007800924de086420f81ed1485003e04d80230b96003c24d83ef225a016428380ca801f008c09b85cb001a009401a80370196003c1f0853900aa26bcac88a5d03ae185c1534037804a00d4011879f004e00dc29c86ef00a218da01bc00d072614ec00681d70c7e00142e58370806b026c002885f041e13f43fd812900ba103a012c5cb1b02026c011879f004e0034196800502de039c0ea83a906ca09ec911813100b60c8444180410dde032c01b8121006a014428395e326a60b8c0378497196e077c244880f0092121c2488a3708fa1ac43d440238136172c011802503d6261c3ba4025801a008c1d4832d02de009400481ed15f20d92012c09b0a86003401183932416009c07483a7268e14f428e84c30b9600e401285bf0a0e003c036959080730034013809b01d20e9c1d4832d000a05bc0ff83650ea208d442f84812bc5008e29e851d0136172c0b28022804f003404d85cb004e034406d839502ca01d4011c2190ee9002e00b809b02de003406b80d501b239fc23981290a76002c1ca8194802b05ac61584e318d5003e00a826c801b00140068085001e4ff401f824b0479003e0068085035603e4637800f002214ec37b809b0df605bc2a185571bf613d4094851b093204dc11e93fd007e00e4011403f82322fec63c403984e216dc69b4023849a1f7c42c8023262619fa011c1191795003e637816f001a03e40d5808501361854446860f2bf611c443e85b91142150c28586f70df61474094851b093611cc01c80db01ce0d945e782bd26d21a94034880f00e60122006c00d2cae026c011853d001e0e5c03a806f18dd003e011800d0a7a003c1cc81490a76026c29e800b026a14ec589816f0136587434183f901b613f49b64023801a595c04d8023022a31bc01f8065043100fe1cb816f001a026c37d8af5004631bc10a866d001e496c004831b007e017c244810d0b8a121c04b403f80460024341800d063605bc04d86fb15ea31bc007925b2cae029465b8037081618047a6874917da00fa011c023001a026c007965700c21d44267847300cb036c03783988047003400780610a3a026c3a884cf08e607f4b34802301b6109c5038277045a056a030c60f18dd003e0068129001e130c02e840f038e199202ec129162614ec04c816f079e128c4e4892b047d00360068020801f04a458984c3019a071ca2a400d801a010c261400d80ca003402e938b0012026c02181990a7a003c37b851d03e205942398f4d09ba1354030842726d21a94035807700fa0e7c03d8aa680fb2af403dc02f090e359203bcc03073e31ea035c4250036438c86f845b1c390196006806500ba4e2c004809b18de34ec30688210086066433684730a7a3d3426e84d50dee109c13193690d4a01ac697802f00ed01ae04d806b03e600bc6b2406b8a221c14212861d0caa218c41d84870aa9003602e800d0012026c0528c6f0c1a2084021866d08e614f47a684dd09aa1bdc21393690d4a131c69d8bef173633ec0cb8397169901962dc800e80bb185404d8751001d010e0048199275a002c065403f822a00fc2a1808b05b900fe0048199001628ec09040218c2a31ba00dc6af004200fc00d80430c921a9c543831b0d0656a497886210a7e4da4191802f091a121c02e8031013632da02ed3eb1b89010e01f86af00361adc021807100c9010e54380850222096418d806b03be0f44131864f008601742318db9009601e609b852f0a8635e2021ca87010a044412c831b22f6469cb2784691d16413c19480f50086127c22388230eda02ac054830b035e0c14025406b9b6a45ec8d3964f08d23a1c81a902f0ffa40c2032c03f0d5e) (q (ReplayFast.packedGroup 4 0x2c2fe81ab0006078451781470e76320400b803c8017000400381e1049618f442e87e3036205141264009801e0024005873b1865002e00080070362002c0f0400f8002001c0d881e1185e002e00f81450675002600080070362000c00b800918fa30bc63581ab07d6538423c82688013005c001800903561d1c6334009800206c400b80070bfa104c00a84ff021d001e000800318e206c40f081450356007c246802f0012001c0318413275a383a004c001000631c40d5801f00122e3cb2b804e8013000401781b1091a07840a281a502a20e8c1cb82671b81001e000806308263cd2001c0030026001401f4003800600040028085091a5082001c001003e000c04281e1005e001c763839702a235a40a2800e800700040028003003e004c0f0831b091200245ac8b47010a05142468f21275a002a004c005002600fc00081e10026000c00f80050912091c00880090fbe09340a2854e801302140044011800214d4696824d010a1f7c004c02f0f6e0a52001c01f0032002400d872303c20514000831b010a192400e8241091a00bc008800300ae38ac47594ff19650076000831b010a1924246802f0022000c02b8dc129fe21ca00ccbfb0027003c0f0814503c2050c00f4011802243f4a418e2a802342944388dee80070004038801f0062) (ReplayFast.packedGroup 3 0x10356000c00281b90e7e00160018005000e03c400b8152800b0214000c003000204c400280170012025463e4009800a005c000813100061d240674005800204c4001800501c63452002c0010262000c3a389de8003001401f801f000207840a2819a8003001c00680170e9600042fa400783c2001c004801f0016000412581b1035617f40238a33072a00ec5e8400b8012000c63e4009803e000400380090362000c0f0824b00160f842fe81ab001e0e545e68029072e1f7c18d8259021a2cb43e49037059614bc04f81830079003e00080070362)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34201 : (runProg 6 (evenMask 217) (s34201,get4 s34201 0) p34201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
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
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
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
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h90 h91 h94 h96 h108 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s34201 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,Z7453,(R u1 Z3 1)⟩,⟨Z758,Z4931,Z758,Z758⟩,⟨Z1750,Z5576,Z1750,Z1750⟩,⟨Z2463,Z6849,Z2463,Z2463⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3840,Z7660,(R (R Z188 u76 76) u84 84)⟩,⟨Z973,(R Z5067 u84 84),Z973,Z973⟩,⟨Z1895,(R Z5646 u96 96),Z1895,Z1895⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z6939,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4203 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),(R (R Z5187 u84 84) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2078,Z5816,Z2078,Z2078⟩,⟨(R u57 Z3021 57),Z7086,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4464 u96 96),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1458,(R Z5352 u90 90),Z1458,Z1458⟩,⟨(R u12 Z2251 12),Z6757,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3422,Z7243,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3689,Z7495,(R u65 Z25 65)⟩,⟨(R (R Z809 u76 76) u96 96),Z4978,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1767,(R (R Z5595 u96 96) u120 120),Z1767,Z1767⟩,⟨(R u121 Z2538 121),(R Z6870 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z262,(R Z4058 u90 90),(R Z7723 u108 108),Z262⟩,⟨Z1041,(R Z5104 u84 84),Z1041,Z1041⟩,⟨(R (R Z1945 u46 46) u54 54),Z5678,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6988 u108 108),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4262 u90 90) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5236 u96 96),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R u121 Z2123 121),Z5853,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z7124 u108 108),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z621,Z4587,Z621,Z621⟩,⟨Z1562,(R (R Z5394 u90 90) u120 120),Z1562,Z1562⟩,⟨(R (R Z2318 u46 46) u61 61),Z6782,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3456,(R Z7289 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,Z7531,(R u1 Z41 1)⟩,⟨Z864,Z5002,Z864,Z864⟩,⟨Z1815,(R (R Z5614 u96 96) u120 120),Z1815,Z1815⟩,⟨(R u116 Z2590 116),Z6894,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z298,Z4116,(R Z7772 u108 108),Z298⟩,⟨Z1082,(R (R Z5125 u84 84) u96 96),Z1082,Z1082⟩,⟨(R u7 Z1992 7),(R Z5702 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2863,Z7039,Z2863,Z2863⟩⟩,⟨⟨(R u12 Z453 12),Z4387,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u91 Z1368 91),(R Z5265 u120 120),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6717,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7164,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z679,Z4666,Z679,Z679⟩,⟨Z1623,(R Z5510 u96 96),Z1623,Z1623⟩,⟨Z2408,(R Z6802 u108 108),Z2408,Z2408⟩,⟨Z3522,Z7337,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3786,Z7583,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),Z5038,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1845,(R Z5630 u96 96),Z1845,Z1845⟩,⟨(R u116 Z2646 116),Z6921,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4155 u84 84),(R Z7827 u108 108),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),(R Z5157 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2041,(R Z5771 u120 120),Z2041,Z2041⟩,⟨(R (R Z2901 u52 52) u54 54),Z7061,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4436 u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1390 91),(R Z5311 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2233,Z6740,Z2233,Z2233⟩,⟨Z3351,(R Z7198 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z719 7),(R Z4907 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,Z5536,Z1712,Z1712⟩,⟨Z2435,Z6828,Z2435,Z2435⟩,⟨Z3569,Z7400,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3649,Z7469,(R u1 Z7 1)⟩,⟨(R u12 Z770 12),(R Z4945 u90 90),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1754,Z5583,Z1754,Z1754⟩,⟨(R u64 Z2474 64),Z6856,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3859,Z7689,(R (R Z192 u76 76) u84 84)⟩,⟨Z981,(R Z5071 u84 84),Z981,Z981⟩,⟨Z1903,(R (R Z5650 u96 96) u120 120),Z1903,Z1903⟩,⟨Z2719,Z6950,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z363 71),Z4218,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,(R Z5194 u90 90),Z1182,Z1182⟩,⟨(R Z2082 u120 120),(R Z5825 u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z3046 121),(R Z7091 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z565 12),Z4478,(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5370 u90 90) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u12 Z2255 12),Z6761,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3430,(R Z7253 u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,(R Z7508 u108 108),(R u65 Z29 65)⟩,⟨(R u1 Z817 1),(R Z4983 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1787,(R Z5600 u96 96),Z1787,Z1787⟩,⟨(R u121 Z2547 121),(R Z6878 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z269,Z4066,Z7734,Z269⟩,⟨Z1053,(R Z5111 u84 84),Z1053,Z1053⟩,⟨Z1963,Z5683,Z1963,Z1963⟩,⟨Z2826,(R Z7005 u108 108),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z422 65),(R Z4276 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1244 57),(R Z5240 u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2131,Z5859,Z2131,Z2131⟩,⟨Z3254,Z7137,Z3254,Z3254⟩⟩,⟨⟨Z647,Z4598,Z647,Z647⟩,⟨(R u91 Z1591 91),(R Z5401 u90 90),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2332,Z6786,Z2332,Z2332⟩,⟨Z3498,Z7297,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3752,Z7539,(R u65 Z62 65)⟩,⟨Z877,Z5016,Z877,Z877⟩,⟨Z1819,(R Z5618 u96 96),Z1819,Z1819⟩,⟨Z2613,Z6898,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4126 u84 84) u90 90),(R Z7791 u108 108),(R u7 Z312 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5129 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R Z5706 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2868,Z7044,Z2868,Z2868⟩⟩,⟨⟨Z473,Z4416,Z473,Z473⟩,⟨(R u91 Z1373 91),Z5279,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2196,Z6724,Z2196,Z2196⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7173,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u94 Z686 94),(R Z4699 u120 120),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u1 Z1666 1),(R Z5514 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2423,Z6810,Z2423,Z2423⟩,⟨Z3531,Z7347,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3809,Z7605,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z938 u27 27),Z5046,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u116 Z1854 116),(R Z5634 u96 96),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2651,Z6925,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z331 71),(R Z4170 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),(R Z5165 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2052,(R Z5787 u120 120),Z2052,Z2052⟩,⟨(R u57 Z2945 57),Z7069,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4443 u96 96),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1405,(R Z5339 u90 90),Z1405,Z1405⟩,⟨(R Z2237 u108 108),(R Z6744 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3359,Z7203,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z725 7),(R Z4912 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,(R Z5548 u120 120),Z1726,Z1726⟩,⟨Z2444,Z6832,Z2444,Z2444⟩,⟨Z3593,Z7408,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,Z7476,(R u1 Z15 1)⟩,⟨(R u12 Z777 12),(R Z4950 u90 90),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1758,(R Z5587 u96 96),Z1758,Z1758⟩,⟨(R (R Z2504 u110 110) u128 128),Z6860,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3868,Z7705,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z992 u52 52),(R (R Z5078 u84 84) u90 90),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1920,Z5661,Z1920,Z1920⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6967 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),Z4238,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1200,(R Z5199 u90 90),Z1200,Z1200⟩,⟨(R u57 Z2095 57),Z5837,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3056 121),(R Z7103 u108 108),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z599,Z4530,Z599,Z599⟩,⟨(R Z1499 u125 125),(R Z5377 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2259,Z6768,Z2259,Z2259⟩,⟨Z3439,Z7267,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3712,Z7515,(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R Z4987 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1791,(R Z5606 u96 96),Z1791,Z1791⟩,⟨Z2556,Z6886,Z2556,Z2556⟩⟩,⟨⟨Z289,Z4082,(R Z7744 u108 108),Z289⟩,⟨Z1070,(R (R Z5116 u84 84) u96 96),Z1070,Z1070⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5690 u120 120),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2833,Z7016,Z2833,Z2833⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4303 u90 90) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5244 u96 96) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5866 u120 120),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7146,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z653,Z4618,Z653,Z653⟩,⟨(R u91 Z1597 91),(R Z5407 u90 90),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6793,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3505,Z7301,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R Z7548 u108 108),(R u65 Z66 65)⟩,⟨Z887,(R Z5026 u120 120),Z887,Z887⟩,⟨Z1825,(R (R Z5622 u96 96) u120 120),Z1825,Z1825⟩,⟨(R Z2634 u52 52),Z6906,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4140 u84 84) u96 96),Z7803,(R u71 Z318 71)⟩,⟨(R u94 Z1107 94),(R Z5138 u84 84),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u71 Z2013 71),(R Z5740 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2874 u120 120),(R Z7049 u108 108),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4420,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u91 Z1377 91),Z5292,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2206,Z6731,Z2206,Z2206⟩,⟨Z3321,(R Z7184 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u94 Z695 94),(R Z4723 u120 120),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u65 Z1694 65),(R (R Z5518 u96 96) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2427,(R Z6814 u108 108),Z2427,Z2427⟩,⟨Z3547,Z7364,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z141,Z3822,(R Z7614 u108 108),Z141⟩,⟨(R Z943 u27 27),(R Z5059 u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u116 Z1863 116),(R Z5638 u96 96),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2657,Z6929,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4180 u84 84) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),(R Z5172 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2057,(R Z5799 u120 120),Z2057,Z2057⟩,⟨(R u121 Z2955 121),Z7073,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z552 12),(R Z4451 u96 96),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1409,(R (R Z5343 u90 90) u96 96),Z1409,Z1409⟩,⟨Z2241,Z6749,Z2241,Z2241⟩,⟨Z3378,Z7216,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z740 71),(R Z4916 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1735,Z5559,Z1735,Z1735⟩,⟨Z2450,Z6836,Z2450,Z2450⟩,⟨Z3609,(R Z7430 u108 108),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3668,(R Z7485 u108 108),(R u65 Z20 65)⟩,⟨(R (R Z805 u76 76) u96 96),Z4971,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1762,(R Z5591 u96 96),Z1762,Z1762⟩,⟨(R u57 Z2509 57),(R Z6865 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3939,Z7713,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1025,(R (R (R Z5085 u84 84) u90 90) u120 120),Z1025,Z1025⟩,⟨Z1925,Z5670,Z1925,Z1925⟩,⟨Z2761,(R Z6978 u108 108),Z2761,Z2761⟩⟩,⟨⟨Z386,Z4250,Z386,Z386⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5207 u90 90),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 Z2115 121),Z5848,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u91 Z3060 91) 121),Z7119,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨Z606,(R Z4579 u120 120),Z606,Z606⟩,⟨(R (R u94 (R Z1547 u90 90) 94) u96 96),(R Z5384 u90 90),(R (R u94 (R Z1547 u90 90) 94) u96 96),(R (R u94 (R Z1547 u90 90) 94) u96 96)⟩,⟨Z2263,(R Z6775 u108 108),Z2263,Z2263⟩,⟨Z3447,Z7278,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3721,Z7519,(R u1 Z37 1)⟩,⟨(R u65 Z853 65),Z4992,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1805,(R Z5610 u96 96),Z1805,Z1805⟩,⟨(R (R Z2584 u52 52) u58 58),Z6890,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z294,Z4091,(R Z7763 u108 108),Z294⟩,⟨Z1075,(R (R Z5120 u84 84) u96 96),Z1075,Z1075⟩,⟨(R u7 Z1984 7),Z5696,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2848,Z7024,Z2848,Z2848⟩⟩,⟨⟨(R u12 Z441 12),(R Z4370 u96 96),(R u12 Z441 12),(R u12 Z441 12)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5249,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2171,(R Z5872 u120 120),Z2171,Z2171⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7154 u108 108),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4647,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1612,(R (R Z5415 u90 90) u120 120),Z1612,Z1612⟩,⟨Z2401,Z6798,Z2401,Z2401⟩,⟨Z3515,Z7314,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3780,(R Z7563 u108 108),(R u65 Z70 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5034,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1833,(R Z5626 u96 96),Z1833,Z1833⟩,⟨(R u116 Z2642 116),(R Z6913 u108 108),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4150 u84 84),(R Z7812 u108 108),(R u71 Z322 71)⟩,⟨(R u94 Z1119 94),(R (R Z5145 u84 84) u120 120),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u71 Z2021 71),Z5759,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u64 Z2886 64),Z7055,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z493,(R Z4431 u96 96),Z493,Z493⟩,⟨(R u91 Z1384 91),Z5302,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2226,Z6735,Z2226,Z2226⟩,⟨Z3328,Z7192,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z710 7),Z4730,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),Z5523,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2431,Z6821,Z2431,Z2431⟩,⟨Z3563,Z7385,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3829,Z7634,(R u12 Z159 12)⟩,⟨(R u91 Z961 91),(R Z5063 u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1876,(R Z5642 u96 96),Z1876,Z1876⟩,⟨(R u116 Z2695 116),Z6934,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4198,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),(R Z5181 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2069,(R Z5808 u120 120),Z2069,Z2069⟩,⟨(R u121 Z2962 121),(R Z7078 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z556 12),(R (R Z4460 u96 96) u120 120),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u12 Z1413 12),(R (R Z5348 u90 90) u96 96),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u12 Z2246 12),Z6753,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3385,Z7227,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z748 71),(R Z4924 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,Z5567,Z1743,Z1743⟩,⟨Z2454,Z6843,Z2454,Z2454⟩,⟨Z3615,Z7439,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R Z7457 u108 108),(R u1 Z4 1)⟩,⟨(R u12 Z759 12),(R Z4938 u90 90),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1751,Z5577,Z1751,Z1751⟩,⟨(R u64 Z2464 64),Z6851,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R Z189 u76 76),Z3841,Z7662,(R Z189 u76 76)⟩,⟨Z975,(R Z5068 u84 84),Z975,Z975⟩,⟨Z1897,(R (R Z5647 u96 96) u120 120),Z1897,Z1897⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),Z6941,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4204 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),(R (R Z5190 u84 84) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2079 u120 120),Z5817,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3029 57),Z7087,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u12 Z562 12),(R Z4466 u96 96),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1461,(R (R Z5360 u90 90) u120 120),Z1461,Z1461⟩,⟨(R u12 Z2252 12),Z6758,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3424,(R Z7244 u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3690,Z7496,(R u65 Z26 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4979 u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1771,(R Z5596 u96 96),Z1771,Z1771⟩,⟨(R u121 Z2541 121),(R Z6874 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z265,(R Z4059 u90 90),(R Z7727 u108 108),Z265⟩,⟨Z1044,(R Z5106 u84 84),Z1044,Z1044⟩,⟨Z1951,Z5679,Z1951,Z1951⟩,⟨(R (R Z2770 u118 118) u125 125),Z6989,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4263 u90 90) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z5237 u96 96),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R u121 Z2125 121),(R Z5854 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3211,Z7127,Z3211,Z3211⟩⟩,⟨⟨Z625,Z4590,Z625,Z625⟩,⟨(R Z1574 u27 27),(R Z5396 u90 90),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6783,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3458,Z7293,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3738,Z7532,(R u1 Z42 1)⟩,⟨Z866,Z5012,Z866,Z866⟩,⟨Z1816,(R Z5615 u96 96),Z1816,Z1816⟩,⟨Z2596,Z6895,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z304 7),Z4119,Z7777,(R u7 Z304 7)⟩,⟨Z1088,(R (R Z5126 u84 84) u96 96),Z1088,Z1088⟩,⟨(R u7 Z1993 7),Z5703,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2864,Z7040,Z2864,Z2864⟩⟩,⟨⟨(R u12 Z454 12),Z4391,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R u91 Z1369 91),Z5268,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z6719,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7166,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z680,Z4671,Z680,Z680⟩,⟨(R Z1627 u30 30),(R Z5511 u96 96),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2412,Z6805,Z2412,Z2412⟩,⟨Z3524,(R Z7339 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3791,(R Z7584 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,(R Z5039 u120 120),Z917,Z917⟩,⟨(R u116 Z1847 116),(R Z5631 u96 96),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2647 116),Z6922,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4162 u84 84),(R Z7829 u108 108),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),(R Z5158 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2042,Z5772,Z2042,Z2042⟩,⟨(R u57 Z2939 57),Z7063,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4439 u96 96),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1391 91),(R Z5330 u90 90),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2234,Z6741,Z2234,Z2234⟩,⟨Z3352,Z7199,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4908 u84 84) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1720,Z5541,Z1720,Z1720⟩,⟨Z2437,Z6829,Z2437,Z2437⟩,⟨Z3570,Z7405,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R Z7470 u108 108),(R u1 Z12 1)⟩,⟨(R u12 Z771 12),(R Z4946 u90 90),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1755,(R Z5584 u120 120),Z1755,Z1755⟩,⟨Z2489,Z6857,Z2489,Z2489⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3861,Z7690,(R (R Z193 u76 76) u84 84)⟩,⟨Z982,(R Z5072 u84 84),Z982,Z982⟩,⟨Z1905,(R (R Z5651 u96 96) u120 120),Z1905,Z1905⟩,⟨Z2735,Z6952,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z364 71),Z4219,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1193,(R (R Z5195 u90 90) u96 96),Z1193,Z1193⟩,⟨Z2083,(R Z5829 u120 120),Z2083,Z2083⟩,⟨(R u121 Z3047 121),Z7096,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u12 Z566 12),Z4486,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u94 Z1475 94),(R Z5372 u90 90),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2256,Z6763,Z2256,Z2256⟩,⟨Z3433,(R Z7261 u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3707,Z7512,(R u65 Z30 65)⟩,⟨(R u1 Z823 1),(R Z4984 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,(R Z5601 u96 96),Z1788,Z1788⟩,⟨(R u121 Z2548 121),(R Z6880 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z270,Z4067,Z7736,Z270⟩,⟨Z1056,(R (R Z5112 u84 84) u120 120),Z1056,Z1056⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5684 u120 120),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2827,Z7009,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z424 65),(R Z4278 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1245 57),(R Z5241 u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2136,(R Z5860 u120 120),Z2136,Z2136⟩,⟨Z3255,Z7138,Z3255,Z3255⟩⟩,⟨⟨Z649,(R Z4610 u120 120),Z649,Z649⟩,⟨(R u91 Z1592 91),(R Z5403 u90 90),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2334,Z6788,Z2334,Z2334⟩,⟨Z3500,Z7298,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3754,Z7541,(R u65 Z63 65)⟩,⟨Z879,(R Z5018 u120 120),Z879,Z879⟩,⟨Z1820,(R Z5619 u96 96),Z1820,Z1820⟩,⟨Z2626,Z6900,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z314 7),(R Z4135 u84 84),Z7798,(R u7 Z314 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5131 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R Z5714 u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2869,Z7046,Z2869,Z2869⟩⟩,⟨⟨Z484,Z4417,Z484,Z484⟩,⟨(R u91 Z1374 91),(R Z5282 u120 120),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2198,Z6725,Z2198,Z2198⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7176,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z689,(R Z4710 u120 120),Z689,Z689⟩,⟨(R u1 Z1672 1),(R Z5515 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2424,Z6811,Z2424,Z2424⟩,⟨Z3533,(R Z7349 u108 108),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3818,Z7607,(R u71 (R u65 Z125 65) 71)⟩,⟨Z940,(R Z5054 u120 120),Z940,Z940⟩,⟨(R u116 Z1856 116),(R (R Z5635 u96 96) u120 120),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2652,Z6926,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z332 71),(R Z4172 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),(R Z5168 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2053,Z5788,Z2053,Z2053⟩,⟨(R u57 Z2946 57),Z7070,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z549 12),(R Z4446 u96 96),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u12 Z1406 12),(R (R Z5340 u90 90) u96 96),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R Z2238 u108 108),Z6745,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3372,Z7204,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z733 71),(R Z4913 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1729,Z5553,Z1729,Z1729⟩,⟨Z2446,Z6833,Z2446,Z2446⟩,⟨Z3594,Z7412,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3663,(R Z7479 u108 108),(R u1 Z17 1)⟩,⟨Z782,(R Z4951 u90 90),Z782,Z782⟩,⟨Z1759,(R Z5588 u96 96),Z1759,Z1759⟩,⟨(R (R Z2505 u108 108) u128 128),Z6862,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3875,Z7706,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z994 u52 52),(R (R Z5079 u84 84) u90 90),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1921,Z5663,Z1921,Z1921⟩,⟨(R (R Z2743 u54 54) u61 61),Z6972,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),Z4240,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1203,(R Z5201 u90 90),Z1203,Z1203⟩,⟨(R u57 Z2100 57),(R Z5840 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7107,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z602,Z4554,Z602,Z602⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z5379 u90 90) u120 120),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u12 Z2260 12),Z6772,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3443,(R Z7268 u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,Z7516,(R u65 Z34 65)⟩,⟨(R u65 Z847 65),(R (R Z4988 u96 96) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1793,(R Z5607 u96 96),Z1793,Z1793⟩,⟨Z2560,Z6887,Z2560,Z2560⟩⟩,⟨⟨Z291,Z4084,Z7749,Z291⟩,⟨Z1072,(R (R Z5117 u84 84) u96 96),Z1072,Z1072⟩,⟨(R (R Z1976 u110 110) u118 118),Z5691,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2834,Z7017,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z431 65),(R Z4310 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R Z5245 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5867 u120 120),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7147,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z654,Z4619,Z654,Z654⟩,⟨(R u91 Z1598 91),(R (R Z5409 u90 90) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6794,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3506,Z7302,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3775,(R Z7557 u108 108),(R u65 Z67 65)⟩,⟨Z897,Z5029,Z897,Z897⟩,⟨Z1827,(R Z5623 u96 96),Z1827,Z1827⟩,⟨(R Z2635 u52 52),Z6909,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4142 u84 84),(R Z7804 u108 108),(R u71 Z319 71)⟩,⟨(R u94 Z1110 94),(R Z5139 u84 84),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u71 Z2016 71),(R Z5750 u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2875 u120 120),Z7052,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4421 u96 96),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u91 Z1378 91),(R Z5295 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2207,Z6732,Z2207,Z2207⟩,⟨Z3322,Z7188,Z3322,Z3322⟩⟩,⟨⟨(R Z700 u110 110),(R Z4724 u120 120),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1695 65),(R Z5519 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2428,Z6815,Z2428,Z2428⟩,⟨Z3548,(R Z7366 u108 108),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3823,(R Z7619 u108 108),(R u12 Z155 12)⟩,⟨(R u91 Z954 91),(R (R Z5060 u84 84) u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1866 u108 108),(R Z5639 u96 96),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2658,Z6931,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z336 7),(R Z4182 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),(R (R Z5175 u84 84) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2058,Z5800,Z2058,Z2058⟩,⟨(R u121 Z2956 121),Z7074,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4454 u96 96),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u12 Z1410 12),(R (R Z5344 u90 90) u96 96),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2243,Z6750,Z2243,Z2243⟩,⟨Z3380,Z7222,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4918 u84 84) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1739,(R Z5563 u120 120),Z1739,Z1739⟩,⟨Z2451,Z6838,Z2451,Z2451⟩,⟨Z3610,Z7435,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,Z7490,(R u65 Z21 65)⟩,⟨(R Z806 u76 76),Z4972,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1763,(R Z5592 u96 96),Z1763,Z1763⟩,⟨(R u57 Z2512 57),Z6866,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4049 u84 84),(R Z7714 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1028,(R (R Z5086 u84 84) u90 90),Z1028,Z1028⟩,⟨Z1928,Z5671,Z1928,Z1928⟩,⟨Z2764,Z6983,Z2764,Z2764⟩⟩,⟨⟨Z387,Z4251,Z387,Z387⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z5229,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u121 Z2117 121),(R Z5850 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,Z7121,Z3071,Z3071⟩⟩,⟨⟨Z609,(R Z4580 u120 120),Z609,Z609⟩,⟨Z1553,(R Z5389 u90 90),Z1553,Z1553⟩,⟨Z2295,Z6779,Z2295,Z2295⟩,⟨Z3449,(R Z7279 u108 108),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,Z7526,(R u1 Z38 1)⟩,⟨(R u65 Z854 65),Z4993,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1808,(R Z5611 u96 96),Z1808,Z1808⟩,⟨(R (R Z2585 u54 54) u58 58),Z6891,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z295,Z4092,(R Z7765 u108 108),Z295⟩,⟨Z1076,(R (R Z5121 u84 84) u96 96),Z1076,Z1076⟩,⟨(R u7 Z1986 7),Z5698,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2850,(R Z7027 u108 108),Z2850,Z2850⟩⟩,⟨⟨(R u12 Z443 12),(R Z4371 u96 96),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R Z1312 u58 58),(R Z5255 u120 120),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z6713,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7158,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4650,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1614,(R (R Z5416 u90 90) u120 120),Z1614,Z1614⟩,⟨Z2402,Z6799,Z2402,Z2402⟩,⟨Z3517,(R Z7316 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3782,Z7578,(R u65 Z71 65)⟩,⟨(R Z913 u84 84),Z5035,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1836,(R Z5627 u96 96),Z1836,Z1836⟩,⟨(R u116 Z2643 116),Z6918,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4151 u84 84),(R Z7814 u108 108),(R u71 Z324 71)⟩,⟨(R Z1125 u118 118),(R Z5148 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2022 71),Z5760,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u64 Z2887 64),Z7056,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4432 u96 96),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u91 Z1386 91),(R Z5304 u120 120),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2228,Z6737,Z2228,Z2228⟩,⟨Z3335,Z7193,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z713 7),Z4732,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),Z5525,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2432,Z6822,Z2432,Z2432⟩,⟨Z3564,(R Z7388 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3830,Z7637,(R u12 Z161 12)⟩,⟨(R Z966 u84 84),(R Z5064 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1879,(R Z5643 u96 96),Z1879,Z1879⟩,⟨(R u116 Z2700 116),Z6935,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4199,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),(R Z5182 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2071,Z5813,Z2071,Z2071⟩,⟨(R u121 Z2963 121),Z7082,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4461 u96 96),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u12 Z1414 12),(R (R (R Z5349 u90 90) u96 96) u120 120),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2247,Z6754,Z2247,Z2247⟩,⟨Z3386,(R Z7234 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z749 71),Z4927,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,(R Z5569 u120 120),Z1744,Z1744⟩,⟨Z2459,(R Z6844 u108 108),Z2459,Z2459⟩,⟨Z3620,(R Z7440 u108 108),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,Z7461,(R u1 Z5 1)⟩,⟨(R u12 Z764 12),(R (R Z4939 u90 90) u96 96),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1752,(R Z5578 u120 120),Z1752,Z1752⟩,⟨Z2472,(R Z6852 u108 108),Z2472,Z2472⟩⟩,⟨⟨(R Z190 u84 84),Z3854,(R Z7663 u108 108),(R Z190 u84 84)⟩,⟨Z976,(R Z5069 u84 84),Z976,Z976⟩,⟨Z1898,(R Z5648 u96 96),Z1898,Z1898⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),(R Z6942 u108 108),(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u71 Z361 71),Z4206,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),(R (R Z5191 u84 84) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2080 u120 120),(R Z5820 u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3032 57),Z7088,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z563 12),(R Z4467 u96 96),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5365 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2253,Z6759,Z2253,Z2253⟩,⟨Z3425,Z7245,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3691,(R Z7497 u108 108),(R u65 Z27 65)⟩,⟨Z811,(R Z4981 u96 96),Z811,Z811⟩,⟨Z1773,(R Z5597 u96 96),Z1773,Z1773⟩,⟨(R u121 Z2542 121),Z6875,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z267,(R Z4060 u90 90),(R Z7729 u108 108),Z267⟩,⟨Z1046,(R Z5108 u84 84),Z1046,Z1046⟩,⟨Z1954,Z5680,Z1954,Z1954⟩,⟨(R Z2771 u125 125),Z6992,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4264 u90 90) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,(R Z5238 u96 96),Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z5856,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z3221 64),Z7128,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z632,Z4594,Z632,Z632⟩,⟨(R Z1579 u27 27),(R Z5397 u90 90),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6784,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3472,Z7294,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,Z7534,(R u1 Z43 1)⟩,⟨Z873,Z5013,Z873,Z873⟩,⟨Z1817,(R Z5616 u96 96),Z1817,Z1817⟩,⟨(R u116 Z2602 116),Z6896,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4122 u84 84),(R Z7778 u108 108),(R u7 Z306 7)⟩,⟨(R Z1097 u30 30),(R Z5127 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1995 7),Z5704,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2865,Z7041,Z2865,Z2865⟩⟩,⟨⟨(R u12 Z456 12),(R Z4410 u120 120),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u91 Z1370 91),(R Z5274 u120 120),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2189,Z6720,Z2189,Z2189⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7167 u108 108),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u94 Z681 94),(R Z4682 u120 120),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1659,(R Z5512 u96 96),Z1659,Z1659⟩,⟨Z2413,Z6807,Z2413,Z2413⟩,⟨Z3528,Z7345,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3805,Z7585,(R u7 (R u1 Z100 1) 7)⟩,⟨Z921,Z5040,Z921,Z921⟩,⟨Z1848,(R Z5632 u96 96),Z1848,Z1848⟩,⟨(R u116 Z2648 116),Z6923,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4163 u84 84),(R Z7833 u108 108),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),(R (R Z5162 u84 84) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2044,(R Z5776 u120 120),Z2044,Z2044⟩,⟨(R u57 Z2940 57),(R Z7064 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4440 u96 96),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u91 Z1393 91),(R Z5331 u90 90),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2235,Z6742,Z2235,Z2235⟩,⟨Z3353,Z7201,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z722 7),(R Z4910 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1723,Z5542,Z1723,Z1723⟩,⟨Z2439,Z6830,Z2439,Z2439⟩,⟨Z3589,Z7406,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3653,Z7474,(R u1 Z13 1)⟩,⟨Z773,(R Z4947 u90 90),Z773,Z773⟩,⟨Z1756,(R Z5585 u120 120),Z1756,Z1756⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z6858,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩⟩,⟨⟨Z194,Z3864,(R Z7693 u108 108),Z194⟩,⟨Z984,(R (R (R Z5075 u84 84) u90 90) u96 96),Z984,Z984⟩,⟨Z1914,(R Z5652 u96 96),Z1914,Z1914⟩,⟨Z2738,(R Z6955 u108 108),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z365 71),Z4220,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1195,(R Z5197 u90 90),Z1195,Z1195⟩,⟨(R u57 Z2086 57),(R Z5835 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7098,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4502 u120 120),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1484,(R Z5374 u90 90),Z1484,Z1484⟩,⟨(R u12 Z2257 12),Z6764,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3436,Z7265,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,Z7513,(R u65 Z31 65)⟩,⟨(R u65 Z840 65),(R Z4985 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1789,(R Z5602 u96 96),Z1789,Z1789⟩,⟨(R u121 Z2550 121),Z6884,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z286,Z4068,(R Z7737 u108 108),Z286⟩,⟨Z1058,(R Z5114 u84 84),Z1058,Z1058⟩,⟨(R Z1973 u118 118),Z5685,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2828,Z7011,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z427 65),(R Z4283 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5242 u96 96),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2145,(R Z5861 u120 120),Z2145,Z2145⟩,⟨Z3257,Z7140,Z3257,Z3257⟩⟩,⟨⟨Z651,(R Z4612 u120 120),Z651,Z651⟩,⟨Z1594,(R (R Z5405 u90 90) u120 120),Z1594,Z1594⟩,⟨Z2336,(R Z6789 u108 108),Z2336,Z2336⟩,⟨Z3501,Z7299,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R Z7542 u108 108),(R u65 Z64 65)⟩,⟨Z882,Z5019,Z882,Z882⟩,⟨Z1822,(R Z5620 u96 96),Z1822,Z1822⟩,⟨Z2629,Z6903,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4138 u84 84) u96 96),(R Z7799 u108 108),(R u7 Z316 7)⟩,⟨Z1103,(R Z5132 u84 84),Z1103,Z1103⟩,⟨(R u71 Z2010 71),Z5716,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2872 u120 120),Z7047,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4418,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1375 91),Z5284,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2200,Z6726,Z2200,Z2200⟩,⟨Z3318,Z7179,Z3318,Z3318⟩⟩,⟨⟨(R u94 Z690 94),(R Z4721 u120 120),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u65 Z1689 65),(R Z5516 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2425,Z6812,Z2425,Z2425⟩,⟨Z3545,Z7352,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3820,(R Z7608 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z941 u27 27),(R Z5055 u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1857,(R Z5636 u96 96),Z1857,Z1857⟩,⟨Z2655,Z6927,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z333 71),(R Z4176 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),(R (R Z5169 u84 84) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2054,(R Z5793 u120 120),Z2054,Z2054⟩,⟨(R u57 Z2947 57),Z7071,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4448 u96 96),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1407,(R (R Z5341 u90 90) u96 96),Z1407,Z1407⟩,⟨(R Z2239 u108 108),Z6747,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3373,Z7210,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z736 71),(R Z4914 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1732,(R Z5556 u120 120),Z1732,Z1732⟩,⟨Z2448,Z6834,Z2448,Z2448⟩,⟨Z3595,Z7418,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,Z7480,(R u1 Z18 1)⟩,⟨Z788,(R Z4966 u96 96),Z788,Z788⟩,⟨Z1760,(R Z5589 u96 96),Z1760,Z1760⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z6863,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3881,Z7707,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z996 u52 52),(R (R Z5080 u84 84) u90 90),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1923,Z5665,Z1923,Z1923⟩,⟨Z2757,Z6973,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z369 71),(R Z4242 u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1205,(R (R Z5205 u90 90) u120 120),Z1205,Z1205⟩,⟨(R u57 Z2102 57),(R Z5844 u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3058 121),Z7113,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z603,Z4562,Z603,Z603⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5380 u90 90),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u12 Z2261 12),Z6773,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3445,Z7273,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z35,Z3715,Z7517,Z35⟩,⟨(R u65 Z849 65),(R Z4989 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1796,(R Z5608 u96 96),Z1796,Z1796⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6888,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z292,Z4088,(R Z7750 u108 108),Z292⟩,⟨Z1073,(R (R Z5118 u84 84) u96 96),Z1073,Z1073⟩,⟨Z1977,Z5692,Z1977,Z1977⟩,⟨Z2836,(R Z7018 u108 108),Z2836,Z2836⟩⟩,⟨⟨Z436,(R Z4311 u90 90),Z436,Z436⟩,⟨(R u121 Z1280 121),(R Z5246 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5869 u120 120),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7148 u108 108),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z657,Z4623,Z657,Z657⟩,⟨(R Z1603 u96 96),(R Z5411 u90 90),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6795,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3509,(R Z7303 u108 108),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3776,Z7558,(R u65 Z68 65)⟩,⟨Z909,Z5032,Z909,Z909⟩,⟨Z1829,(R Z5624 u96 96),Z1829,Z1829⟩,⟨(R Z2637 u52 52),Z6911,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4144 u84 84),(R Z7808 u108 108),(R u71 Z320 71)⟩,⟨(R u94 Z1113 94),(R Z5141 u84 84),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u71 Z2018 71),Z5754,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2876 u120 120),Z7053,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4422 u96 96),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u91 Z1379 91),(R Z5300 u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2210,Z6733,Z2210,Z2210⟩,⟨Z3325,Z7189,Z3325,Z3325⟩⟩,⟨⟨Z705,(R Z4726 u120 120),Z705,Z705⟩,⟨(R u65 Z1698 65),(R Z5520 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2429,Z6818,Z2429,Z2429⟩,⟨Z3550,(R Z7379 u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3824,(R Z7623 u108 108),(R u12 Z156 12)⟩,⟨Z956,(R Z5061 u84 84),Z956,Z956⟩,⟨Z1871,(R (R Z5640 u96 96) u120 120),Z1871,Z1871⟩,⟨Z2665,Z6932,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z337 7),(R Z4190 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),(R Z5176 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2061,(R Z5804 u120 120),Z2061,Z2061⟩,⟨(R u121 Z2957 121),Z7075,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z554 12),(R (R Z4458 u96 96) u120 120),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u12 Z1411 12),(R (R Z5345 u90 90) u96 96),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2244,Z6751,Z2244,Z2244⟩,⟨Z3382,(R Z7223 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z745 71),(R Z4920 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1740,Z5565,Z1740,Z1740⟩,⟨Z2452,Z6840,Z2452,Z2452⟩,⟨Z3611,Z7436,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,Z7491,(R u65 Z22 65)⟩,⟨(R (R Z807 u76 76) u96 96),(R Z4976 u120 120),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1764,(R Z5593 u96 96),Z1764,Z1764⟩,⟨(R u57 Z2518 57),Z6868,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4051 u84 84),Z7715,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,(R (R Z5087 u84 84) u90 90),Z1032,Z1032⟩,⟨Z1931,Z5673,Z1931,Z1931⟩,⟨(R (R Z2766 u118 118) u125 125),Z6985,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4252,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5232 u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2119 121),(R Z5851 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3095 u52 52) u58 58),Z7122,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z615,Z4582,Z615,Z615⟩,⟨Z1556,(R Z5390 u90 90),Z1556,Z1556⟩,⟨Z2310,Z6780,Z2310,Z2310⟩,⟨Z3451,(R Z7283 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3725,(R Z7527 u108 108),(R u1 Z39 1)⟩,⟨(R u65 Z856 65),Z4995,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1813,(R Z5612 u96 96),Z1813,Z1813⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6892,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z296,Z4095,Z7769,Z296⟩,⟨Z1077,(R (R Z5122 u84 84) u96 96),Z1077,Z1077⟩,⟨(R u7 Z1987 7),(R Z5699 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2851,(R Z7033 u108 108),Z2851,Z2851⟩⟩,⟨⟨(R u12 Z444 12),Z4375,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5262,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z6714,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7159 u108 108),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4652,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u64 Z1615 64),(R Z5417 u90 90),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2404,Z6800,Z2404,Z2404⟩,⟨Z3519,Z7326,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z87,Z3783,Z7581,Z87⟩,⟨(R (R Z914 u84 84) u90 90),Z5036,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1839 u52 52),(R Z5628 u96 96),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2644 116),Z6919,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4152 u84 84),(R Z7823 u108 108),(R u71 Z325 71)⟩,⟨Z1129,(R Z5151 u84 84),Z1129,Z1129⟩,⟨(R u71 Z2023 71),(R Z5765 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2888,Z7058,Z2888,Z2888⟩⟩,⟨⟨(R Z519 u27 27),(R Z4434 u96 96),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1387 91),(R Z5307 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2230,Z6738,Z2230,Z2230⟩,⟨Z3337,Z7195,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z714 7),(R Z4904 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),(R Z5529 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2433,Z6824,Z2433,Z2433⟩,⟨Z3566,(R Z7394 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z164,Z3833,(R Z7639 u108 108),Z164⟩,⟨Z971,(R Z5065 u84 84),Z971,Z971⟩,⟨Z1893,(R (R Z5644 u96 96) u120 120),Z1893,Z1893⟩,⟨(R u116 Z2706 116),Z6936,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u7 Z341 7),Z4200,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),(R Z5183 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2074,(R Z5814 u120 120),Z2074,Z2074⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7083,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4462 u96 96),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R Z5350 u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R u12 Z2249 12),Z6755,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3388,Z7240,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z751 71),Z4929,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,Z5570,Z1746,Z1746⟩,⟨Z2461,Z6845,Z2461,Z2461⟩,⟨Z3633,(R Z7449 u108 108),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3647,(R Z7464 u108 108),(R u1 Z6 1)⟩,⟨(R u12 Z769 12),(R Z4944 u90 90),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1753,Z5580,Z1753,Z1753⟩,⟨(R u64 Z2473 64),Z6855,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3858,(R Z7669 u108 108),(R (R Z191 u76 76) u84 84)⟩,⟨Z978,(R (R Z5070 u84 84) u120 120),Z978,Z978⟩,⟨Z1900,(R Z5649 u96 96),Z1900,Z1900⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),Z6948,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u71 Z362 71),Z4215,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1177,(R Z5192 u84 84),Z1177,Z1177⟩,⟨(R Z2081 u120 120),Z5821,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z3045 121),Z7090,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u12 Z564 12),Z4474,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5367 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2254,(R Z6760 u108 108),Z2254,Z2254⟩,⟨Z3427,Z7248,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3694,Z7503,(R u65 Z28 65)⟩,⟨(R u1 Z814 1),(R Z4982 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1779,(R Z5599 u96 96),Z1779,Z1779⟩,⟨(R u121 Z2544 121),Z6877,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z268,Z4065,Z7733,Z268⟩,⟨Z1049,(R Z5110 u84 84),Z1049,Z1049⟩,⟨Z1957,Z5682,Z1957,Z1957⟩,⟨Z2825,Z6995,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z421 65),(R Z4274 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R Z5239 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),(R Z5857 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3231,(R Z7133 u108 108),Z3231,Z3231⟩⟩,⟨⟨Z646,Z4595,Z646,Z646⟩,⟨(R u91 Z1590 91),(R (R Z5400 u90 90) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2321 u61 61),Z6785,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3489,Z7295,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3741,(R Z7535 u108 108),(R u1 Z45 1)⟩,⟨Z875,Z5015,Z875,Z875⟩,⟨Z1818,(R Z5617 u96 96),Z1818,Z1818⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6897 u108 108),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4124 u84 84),(R Z7787 u108 108),(R u7 Z309 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5128 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R Z5705 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2866,Z7043,Z2866,Z2866⟩⟩,⟨⟨Z459,(R Z4411 u120 120),Z459,Z459⟩,⟨(R u91 Z1372 91),Z5276,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2194,Z6723,Z2194,Z2194⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7169 u108 108),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u94 Z684 94),Z4692,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u1 Z1663 1),(R Z5513 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2417,Z6808,Z2417,Z2417⟩,⟨Z3530,Z7346,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3806,(R Z7601 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z924,(R Z5044 u120 120),Z924,Z924⟩,⟨(R u116 Z1850 116),(R Z5633 u96 96),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2649 116),Z6924,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4166 u84 84),(R Z7837 u108 108),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R Z5164 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2047,(R Z5786 u120 120),Z2047,Z2047⟩,⟨(R u57 Z2941 57),Z7068,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4442 u96 96),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1394,(R (R Z5337 u90 90) u120 120),Z1394,Z1394⟩,⟨(R Z2236 u108 108),Z6743,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3357,Z7202,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z723 7),(R Z4911 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1724,Z5544,Z1724,Z1724⟩,⟨Z2443,Z6831,Z2443,Z2443⟩,⟨Z3591,(R Z7407 u108 108),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3656,(R Z7475 u108 108),(R u1 Z14 1)⟩,⟨(R u12 Z775 12),(R (R Z4949 u90 90) u120 120),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1757,Z5586,Z1757,Z1757⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z6859 u108 108),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3866,(R Z7701 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z987,(R (R Z5077 u84 84) u90 90),Z987,Z987⟩,⟨Z1919,(R Z5660 u120 120),Z1919,Z1919⟩,⟨(R (R Z2740 u54 54) u61 61),Z6966,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),Z4223,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1197,(R Z5198 u90 90),Z1197,Z1197⟩,⟨(R u57 Z2089 57),(R Z5836 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3055 121),Z7102,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u12 Z572 12),(R Z4504 u120 120),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨Z1487,(R Z5376 u90 90),Z1487,Z1487⟩,⟨(R u12 Z2258 12),Z6767,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3437,Z7266,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,Z7514,(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R Z4986 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1790,(R (R Z5605 u96 96) u120 120),Z1790,Z1790⟩,⟨(R u121 Z2551 121),Z6885,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z288,(R Z4071 u96 96),Z7741,Z288⟩,⟨Z1067,(R (R Z5115 u84 84) u96 96),Z1067,Z1067⟩,⟨(R (R Z1974 u110 110) u118 118),Z5689,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2830,(R Z7012 u108 108),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z428 65),(R Z4286 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5243 u96 96),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2151,Z5865,Z2151,Z2151⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7141 u108 108),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z652,Z4614,Z652,Z652⟩,⟨Z1595,(R Z5406 u90 90),Z1595,Z1595⟩,⟨(R (R Z2342 u110 110) u125 125),Z6792,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3503,Z7300,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3757,Z7547,(R u65 Z65 65)⟩,⟨Z884,Z5020,Z884,Z884⟩,⟨Z1823,(R Z5621 u96 96),Z1823,Z1823⟩,⟨Z2632,Z6905,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4139 u84 84) u96 96),Z7802,(R u7 Z317 7)⟩,⟨(R u94 Z1104 94),(R (R Z5135 u84 84) u120 120),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u71 Z2012 71),(R Z5729 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2873 u120 120),Z7048,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R Z488 u76 76),Z4419,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u91 Z1376 91),(R Z5289 u120 120),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2204,(R Z6727 u108 108),Z2204,Z2204⟩,⟨Z3319,Z7181,Z3319,Z3319⟩⟩,⟨⟨(R u94 Z692 94),(R Z4722 u120 120),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u65 Z1692 65),(R Z5517 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2426,Z6813,Z2426,Z2426⟩,⟨Z3546,Z7356,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3821,Z7613,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z942 u27 27),Z5056,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u116 Z1860 116),(R Z5637 u96 96),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2656,(R Z6928 u108 108),Z2656,Z2656⟩⟩,⟨⟨Z334,(R (R Z4178 u84 84) u120 120),Z334,Z334⟩,⟨(R u7 Z1148 7),(R Z5171 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2055,Z5794,Z2055,Z2055⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7072,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4450 u96 96),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u12 Z1408 12),(R (R Z5342 u90 90) u96 96),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R Z2240 u108 108),Z6748,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3375,(R Z7211 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z739 71),(R Z4915 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1734,Z5558,Z1734,Z1734⟩,⟨Z2449,(R Z6835 u108 108),Z2449,Z2449⟩,⟨Z3596,(R Z7419 u108 108),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3666,(R Z7483 u108 108),(R u65 Z19 65)⟩,⟨Z799,Z4969,Z799,Z799⟩,⟨Z1761,(R Z5590 u96 96),Z1761,Z1761⟩,⟨Z2507,Z6864,Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3903 u84 84),(R Z7708 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,(R (R Z5081 u84 84) u90 90),Z1023,Z1023⟩,⟨Z1924,(R Z5669 u120 120),Z1924,Z1924⟩,⟨Z2758,Z6976,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z370 71),(R Z4243 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1207,(R Z5206 u90 90),Z1207,Z1207⟩,⟨(R u121 Z2112 121),(R Z5847 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7114 u108 108),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z605,Z4566,Z605,Z605⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5381 u90 90),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u12 Z2262 12),Z6774,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3446,(R Z7274 u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R Z7518 u108 108),(R u1 Z36 1)⟩,⟨(R u65 Z851 65),(R Z4990 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1799,(R Z5609 u96 96),Z1799,Z1799⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6889,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z293,Z4090,(R Z7759 u108 108),Z293⟩,⟨Z1074,(R (R Z5119 u84 84) u96 96),Z1074,Z1074⟩,⟨(R u7 Z1981 7),(R Z5695 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2842,(R Z7023 u108 108),Z2842,Z2842⟩⟩,⟨⟨Z440,(R Z4312 u90 90),Z440,Z440⟩,⟨(R (R Z1310 u30 30) u58 58),Z5248,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5870 u120 120),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z3263 u125 125),Z7153,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z663,(R Z4640 u120 120),Z663,Z663⟩,⟨Z1611,(R (R Z5412 u90 90) u120 120),Z1611,Z1611⟩,⟨(R Z2347 u125 125),Z6796,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3512,Z7309,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3778,(R Z7561 u108 108),(R u65 Z69 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5033 u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1831,(R Z5625 u96 96),Z1831,Z1831⟩,⟨(R u116 Z2640 116),Z6912,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4146 u84 84),Z7811,(R u71 Z321 71)⟩,⟨(R u94 Z1116 94),(R Z5142 u84 84),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u71 Z2019 71),(R Z5758 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2877,Z7054,Z2877,Z2877⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4424 u96 96),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u91 Z1381 91),Z5301,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2212,Z6734,Z2212,Z2212⟩,⟨Z3326,Z7191,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z707 7),(R Z4727 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),Z5522,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2430,Z6820,Z2430,Z2430⟩,⟨Z3551,(R Z7384 u108 108),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3825,(R Z7627 u108 108),(R u12 Z158 12)⟩,⟨(R u91 Z958 91),(R Z5062 u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1873,(R Z5641 u96 96),Z1873,Z1873⟩,⟨(R u116 Z2694 116),Z6933,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4192 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),(R (R Z5180 u84 84) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2067,Z5806,Z2067,Z2067⟩,⟨(R u121 Z2961 121),Z7077,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z4459 u96 96) u120 120),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1412,(R (R Z5346 u90 90) u96 96),Z1412,Z1412⟩,⟨Z2245,Z6752,Z2245,Z2245⟩,⟨Z3384,Z7224,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z746 71),(R Z4921 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1741,Z5566,Z1741,Z1741⟩,⟨Z2453,Z6841,Z2453,Z2453⟩,⟨Z3613,Z7437,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,Z7494,(R u65 Z23 65)⟩,⟨(R Z808 u96 96),Z4977,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1765,(R Z5594 u96 96),Z1765,Z1765⟩,⟨(R u121 Z2535 121),Z6869,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z247,(R Z4052 u84 84),(R Z7719 u108 108),Z247⟩,⟨Z1038,(R (R Z5102 u84 84) u96 96),Z1038,Z1038⟩,⟨Z1937,(R Z5677 u120 120),Z1937,Z1937⟩,⟨(R (R Z2767 u118 118) u125 125),Z6986,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4260 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5235 u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u121 Z2121 121),Z5852,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u116 Z3106 116),Z7123,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z620,Z4584,Z620,Z620⟩,⟨Z1557,(R Z5391 u90 90),Z1557,Z1557⟩,⟨(R (R Z2316 u46 46) u61 61),Z6781,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3454,(R Z7287 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,Z7530,(R u1 Z40 1)⟩,⟨Z859,(R Z4999 u120 120),Z859,Z859⟩,⟨Z1814,(R Z5613 u96 96),Z1814,Z1814⟩,⟨(R u116 Z2589 116),Z6893,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z297,(R Z4111 u120 120),Z7771,Z297⟩,⟨Z1079,(R (R (R Z5124 u84 84) u96 96) u120 120),Z1079,Z1079⟩,⟨(R u7 Z1990 7),Z5701,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2862,Z7038,Z2862,Z2862⟩⟩,⟨⟨(R u12 Z452 12),Z4383,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5263,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6716,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7163 u108 108),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4662 u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u64 Z1616 64),(R Z5509 u96 96),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2407,Z6801,Z2407,Z2407⟩,⟨Z3521,Z7333,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z88,Z3784,Z7582,Z88⟩,⟨(R Z915 u90 90),Z5037,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1844 u52 52),(R (R Z5629 u96 96) u120 120),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2645 116),Z6920,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4154 u84 84),Z7826,(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),(R (R Z5154 u84 84) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,Z5767,Z2030,Z2030⟩,⟨(R u64 Z2898 64),Z7060,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4435 u96 96),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1389 91),(R Z5310 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2232,Z6739,Z2232,Z2232⟩,⟨Z3341,Z7197,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4905 u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1706,Z5530,Z1706,Z1706⟩,⟨Z2434,(R Z6825 u108 108),Z2434,Z2434⟩,⟨Z3568,Z7398,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z180,Z3835,Z7642,Z180⟩,⟨Z972,(R Z5066 u84 84),Z972,Z972⟩,⟨Z1894,(R Z5645 u96 96),Z1894,Z1894⟩,⟨(R (R u116 Z2713 116) u120 120),Z6938,(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4202 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R (R Z5184 u84 84) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2077 u120 120),(R Z5815 u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3020 57),Z7084,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z560 12),(R Z4463 u96 96),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1447,(R (R Z5351 u90 90) u96 96),Z1447,Z1447⟩,⟨Z2250,Z6756,Z2250,Z2250⟩,⟨Z3390,Z7241,Z3390,Z3390⟩⟩,⟨⟨Z754,Z4930,Z754,Z754⟩,⟨Z1749,(R Z5574 u120 120),Z1749,Z1749⟩,⟨(R u64 Z2462 64),Z6848,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3635,Z7450,Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34201 ok34201)
