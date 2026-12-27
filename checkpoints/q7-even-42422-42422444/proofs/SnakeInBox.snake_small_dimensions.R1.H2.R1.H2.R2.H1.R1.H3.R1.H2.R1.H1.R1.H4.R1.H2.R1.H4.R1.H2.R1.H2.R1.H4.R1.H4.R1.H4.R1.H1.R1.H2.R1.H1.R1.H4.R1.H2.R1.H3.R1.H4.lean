import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s26326 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 8412535047308448284716) (lf 155659) (lf 155659)) (node (lf 97318121808009) (lf 972862191839690772) (lf 97318121808009) (lf 97318121808009)) (lf 6107603027) (lf 3277083)) (node (node (lf 1695903) (lf 8634058110177997701172) (lf 1695903) (lf 1695903)) (lf 11879686289) (lf 6510321693) (lf 3359063)) (node (node (lf 10330320810210796666888) (lf 1026938369496236104) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 4094074925) (lf 843877) (lf 100063611633671)) (node (node (lf 53328528777233) (lf 128650914381920) (lf 53328528777233) (lf 53328528777233)) (lf 120410416455883) (lf 958547) (lf 1035911485232824344))) (node (node (node (lf 1613989) (lf 8412670155297269645356) (lf 1613989) (lf 1613989)) (node (lf 128655344107691) (lf 972865490508840982) (lf 128655344107691) (lf 128655344107691)) (lf 118761551708308) (lf 3326247)) (node (node (lf 11879456905) (lf 1026920777310076982) (lf 11879456905) (lf 11879456905)) (lf 93091568025196665124454420) (lf 122610177982622) (lf 3514795)) (node (node (lf 85231410240267290920763402) (lf 8043735291414593568844) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12819243169) (lf 61030076801099) (lf 128650914381835)) (node (node (lf 55528357437477) (lf 7231754255613330292744) (lf 55528357437477) (lf 55528357437477)) (lf 44535388872717) (lf 958565) (lf 1035913683047874588))) (node (node (node (lf 221195) (lf 1053936878858616876) (lf 221195) (lf 221195)) (node (lf 95119165653132) (lf 8191291208715307974694) (lf 95119165653132) (lf 95119165653132)) (lf 122609976533143) (lf 3277113)) (node (node (lf 117108525703317) (lf 981884780768084022) (lf 117108525703317) (lf 117108525703317)) (lf 855784546461073558) (lf 15772475619) (lf 3408241)) (node (node (lf 85837127663781805736230924) (lf 963886876543598676) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 125908377247941) (lf 7315742797) (lf 810731503863889944)) (node (node (lf 88858040197222780681601030) (lf 7674737322161552801800) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 6376005711) (lf 1711431637323710524) (lf 7896017203845363302440))) (node (node (node (lf 918828892453732493) (lf 1035926877187407924) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16040468655) (lf 999917878491463760) (lf 16040468655) (lf 16040468655)) (lf 12765570287955625001034) (lf 3260743)) (node (node (lf 118209782161559) (lf 963872582892437562) (lf 118209782161559) (lf 118209782161559)) (lf 1405189058061467672) (lf 61029808365639) (lf 3506557)) (node (node (lf 4228112407) (lf 1026938370838528086) (lf 4228112407) (lf 4228112407)) (lf 44535120453701) (lf 131407411994799) (lf 918817894920978456)) (node (node (lf 22542605918217) (lf 7453151215494289850380) (lf 22542605918217) (lf 22542605918217)) (lf 16040714439) (lf 3293449) (lf 981877085797302312)))) (node (node (node (node (lf 548883) (lf 8412553061706957799468) (lf 548883) (lf 548883)) (node (lf 96768366002312) (lf 8781397857995132813332) (lf 96768366002312) (lf 96768366002312)) (lf 5839151123) (lf 3490077)) (node (node (lf 2214731789) (lf 98964100350004) (lf 2214731789) (lf 2214731789)) (lf 3959857203) (lf 1826911) (lf 3359067)) (node (node (lf 119307280507017) (lf 1053962166686400584) (lf 119307280507017) (lf 119307280507017)) (lf 4228341815) (lf 843849) (lf 8053653511)) (node (node (lf 10805829789) (lf 666609718516678668) (lf 10805829789) (lf 10805829789)) (lf 119860593524939) (lf 811091) (lf 774704905868115996))) (node (node (node (lf 319495) (lf 8412679162496524402732) (lf 319495) (lf 319495)) (node (lf 33538393350187) (lf 972881983183503382) (lf 33538393350187) (lf 33538393350187)) (lf 1761367) (lf 3522861)) (node (node (lf 14027202705) (lf 7822338321638029361206) (lf 14027202705) (lf 14027202705)) (lf 12148048020) (lf 53332555735073) (lf 3457381)) (node (node (lf 120409073885339) (lf 8043744298613848326220) (lf 120409073885339) (lf 120409073885339)) (lf 12752126112) (lf 13355938164705535279146) (lf 6715371531134182948888)) (node (node (lf 10773348927599102173218) (lf 5903624711100845686792) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 100344827939109294114897932) (lf 974951) (lf 954848890963263516))) (node (node (node (lf 42333143965709) (lf 819754094670823476) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719399) (lf 999917876343980080) (lf 3288719399) (lf 3288719399)) (lf 9076798001593970114710) (lf 3522875)) (node (node (lf 12147990677) (lf 1053942375477149750) (lf 12147990677) (lf 12147990677)) (lf 1107989974220062870) (lf 7315693637) (lf 3391859)) (node (node (lf 87971467575444) (lf 1026937269984690260) (lf 87971467575444) (lf 87971467575444)) (lf 125358554316997) (lf 892973) (lf 8633895965198249279512)) (node (node (lf 88859811120685952352403462) (lf 8191291192222633558024) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 7449731147) (lf 210014640521278) (lf 7896026211044618059816))) (node (node (node (lf 647185) (lf 8043699249423435006004) (lf 647185) (lf 647185)) (lf 12819226791) (lf 122610245001371) (lf 3244363)) (node (node (lf 117659959230615) (lf 1035930176930496570) (lf 117659959230615) (lf 117659959230615)) (lf 11584834534455804051482) (lf 131407143526567) (lf 3408255)) (node (node (lf 10805829783) (lf 1026940568519573594) (lf 10805829783) (lf 10805829783)) (lf 44535120453641) (lf 131407344681134) (lf 963853889584152600)) (node (node (lf 2751782921) (lf 8781316788803793485836) (lf 2751782921) (lf 2751782921)) (lf 5436448841) (lf 3211535) (lf 1026913082071089192)))) (node (node (node (node (lf 1220745) (lf 1035922479140896812) (lf 1220745) (lf 1220745)) (node (lf 90068884478223274941366282) (lf 972874286467776532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1744981) (lf 3277089)) (node (node (lf 5435957257) (lf 1035926878395613236) (lf 5435957257) (lf 5435957257)) (lf 12282405043) (lf 6510338127) (lf 3490139)) (node (node (lf 972865490711134356) (lf 128649974775880) (lf 972865490711134356) (lf 972865490711134356)) (lf 11732412989545260630046) (lf 827433) (lf 117655797940235)) (node (node (lf 10805780625) (lf 936836691275677728) (lf 10805780625) (lf 10805780625)) (lf 128657491869899) (lf 2023651) (lf 810733702887145500))) (node (node (node (lf 9740205143287027277830) (lf 981879284820557868) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941055082509) (lf 8781587010278994346006) (lf 26941055082509) (lf 26941055082509)) (lf 119311441748167) (lf 3309873)) (node (node (lf 1220629) (lf 918834387595395126) (lf 1220629) (lf 1220629)) (lf 3691307031) (lf 1585320401323032608) (lf 3359083)) (node (node (lf 119859250954395) (lf 8412697194487219961932) (lf 119859250954395) (lf 119859250954395)) (lf 1613893) (lf 129207851638955) (lf 756688308335345688)) (node (node (lf 12148088997) (lf 6124994647185017716744) (lf 12148088997) (lf 12148088997)) (lf 936861435992506508) (lf 7986667575) (lf 1026906483659112476))) (node (node (node (lf 11611021453) (lf 837768493180338228) (lf 11611021453) (lf 11611021453)) (node (lf 4228243499) (lf 999917877283504190) (lf 4228243499) (lf 4228243499)) (lf 119311374647448) (lf 3309887)) (node (node (lf 954862087519273109) (lf 1035927977907241014) (lf 954862087519273109) (lf 954862087519273109)) (lf 3691323417) (lf 15369781412) (lf 3449251)) (node (node (lf 1302559) (lf 1035944470581657684) (lf 1302559) (lf 1302559)) (lf 98531217785703672605851654) (lf 1957999) (lf 981868287690866712)) (node (node (lf 100067236446375) (lf 5903624713299868942348) (lf 100067236446375) (lf 100067236446375)) (lf 14027448523) (lf 3260675) (lf 1026913080728682536))) (node (node (node (lf 385055) (lf 954862083492184116) (lf 385055) (lf 385055)) (lf 1450033) (lf 122060489179290) (lf 3457357)) (node (node (lf 18143619768341) (lf 112156629106760) (lf 18143619768341) (lf 18143619768341)) (lf 102816351084699) (lf 131407143297191) (lf 3539327)) (node (node (lf 12819095707) (lf 8634103167064992415834) (lf 12819095707) (lf 12819095707)) (lf 4899512329) (lf 909393) (lf 8486484142194890063896)) (node (node (lf 2751766537) (lf 972859992279531532) (lf 2751766537) (lf 2751766537)) (lf 14027440332) (lf 3326223) (lf 7527082324569524437036)))) (node (node (node (node (lf 1351821) (lf 8043699245025388494892) (lf 1351821) (lf 1351821)) (node (lf 129205167038635) (lf 972888580119150612) (lf 129205167038635) (lf 129205167038635)) (lf 12544308438262509879316) (lf 3211559)) (node (node (lf 10805715085) (lf 918834384642572342) (lf 10805715085) (lf 10805715085)) (lf 1482805) (lf 122610245099727) (lf 3375457)) (node (node (lf 32437673631771) (lf 125352379449416) (lf 32437673631771) (lf 32437673631771)) (lf 12819292335) (lf 598057) (lf 125352379449351)) (node (node (lf 2886000675) (lf 999913474338046032) (lf 2886000675) (lf 2886000675)) (lf 44535388921869) (lf 1859763) (lf 837755300651417628))) (node (node (node (lf 11342651529) (lf 8486529189186280128556) (lf 11342651529) (lf 11342651529)) (node (lf 90673421238059478307602444) (lf 999917875270238240) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 135804250415303) (lf 3473717)) (node (node (lf 46732801155093) (lf 8634031089679745056822) (lf 46732801155093) (lf 46732801155093)) (lf 100617327796375) (lf 7181459523) (lf 3506539)) (node (node (lf 18143888187405) (lf 8486529206778466173004) (lf 18143888187405) (lf 18143888187405)) (lf 55531042054213) (lf 129207784521898) (lf 774702706844860440)) (node (node (lf 125906229502117) (lf 7305793433487435923464) (lf 125906229502117) (lf 125906229502117)) (lf 114362968211596) (lf 991351) (lf 1035913684256079900))) (node (node (node (lf 11611119757) (lf 963869282075738164) (lf 11611119757) (lf 11611119757)) (node (lf 7449600047) (lf 8191291225207982391364) (lf 7449600047) (lf 7449600047)) (lf 51133398278219) (lf 3227973)) (node (node (lf 84023517438318590189256710) (lf 1035930175722291258) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8120606761) (lf 1892455) (lf 3391869)) (node (node (lf 6375612447) (lf 1026938369496318038) (lf 6375612447) (lf 6375612447)) (lf 14362984647) (lf 909391) (lf 83570937364504)) (node (node (lf 126456052433063) (lf 6493920523659648335884) (lf 126456052433063) (lf 126456052433063)) (lf 13893198023) (lf 3178761) (lf 954855488033030184))) (node (node (node (lf 1302673) (lf 8412679166894570913844) (lf 1302673) (lf 1302673)) (lf 11879702701) (lf 6241869901) (lf 3391829)) (node (node (lf 1677910025) (lf 1026937269984591944) (lf 1677910025) (lf 1677910025)) (lf 102816283967642) (lf 1071983720075411622) (lf 85769960259595)) (node (node (lf 14966841503) (lf 1035953265466703968) (lf 14966841503) (lf 14966841503)) (lf 58829979623499) (lf 663601) (lf 83570937561112)) (node (node (lf 335881) (lf 999917873928060940) (lf 335881) (lf 335881)) (lf 14027440272) (lf 3277079) (lf 7527091331768779194412))))) (node (node (node (node (node (lf 286731) (lf 8633895976193365557292) (lf 286731) (lf 286731)) (node (lf 792726454291169416) (lf 972865490374623252) (lf 792726454291169416) (lf 792726454291169416)) (lf 5704933443) (lf 3375389)) (node (node (lf 1695919) (lf 981883682867068980) (lf 1695919) (lf 1695919)) (lf 11879653521) (lf 6241820749) (lf 3408215)) (node (node (lf 88520954929301) (lf 1035945568885194824) (lf 88520954929301) (lf 88520954929301)) (lf 4094074909) (lf 8121016421) (lf 100063611633675)) (node (node (lf 53328528744465) (lf 1035953266674679908) (lf 53328528744465) (lf 53328528744465)) (lf 129206509478091) (lf 974947) (lf 1053925883742339096))) (node (node (node (lf 882795696851353736) (lf 8634031084182186917932) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 128655344124075) (lf 972867689532129302) (lf 128655344124075) (lf 128655344124075)) (lf 972894631594852500) (lf 3162411)) (node (node (lf 14026940553) (lf 1035927976699035702) (lf 14026940553) (lf 14026940553)) (lf 12148162724) (lf 122610177917086) (lf 3375461)) (node (node (lf 85232590957989897410068490) (lf 954875277631717452) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 1564849) (lf 61030076604459) (lf 8412417942723020161048)) (node (node (lf 55528894308389) (lf 7453115184498247565320) (lf 55528894308389) (lf 55528894308389)) (lf 100344827939109294114947140) (lf 958549) (lf 85769960620060))) (node (node (node (lf 352267) (lf 819754093060210740) (lf 352267) (lf 352267)) (node (lf 96768634421388) (lf 8781587019075087368230) (lf 96768634421388) (lf 96768634421388)) (lf 9076798002144061571270) (lf 3359035)) (node (node (lf 12147957909) (lf 8412697182392592056374) (lf 12147957909) (lf 12147957909)) (lf 1107989974220161190) (lf 1876069) (lf 3457393)) (node (node (lf 88521223397525) (lf 981901273442500692) (lf 88521223397525) (lf 88521223397525)) (lf 14295867589) (lf 7315742765) (lf 6863008534118911098904)) (node (node (lf 88859811084653856798556166) (lf 972886380290555912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7449747535) (lf 7449862207) (lf 8412526037910170271784))) (node (node (node (lf 139275) (lf 1053941275965325364) (lf 139275) (lf 139275)) (node (lf 11745452199) (lf 8781650092559614853200) (lf 11745452199) (lf 11745452199)) (lf 12765570287955625000986) (lf 3293511)) (node (node (lf 118209782210711) (lf 981886981401952314) (lf 118209782210711) (lf 118209782210711)) (lf 1531963) (lf 61029808136231) (lf 3539325)) (node (node (lf 6375596055) (lf 8634112172065223917654) (lf 6375596055) (lf 6375596055)) (lf 4899528773) (lf 131407344877774) (lf 8412670144302153367576)) (node (node (lf 26940786663433) (lf 7674512144379207122956) (lf 26940786663433) (lf 26940786663433)) (lf 16040845519) (lf 3326217) (lf 1026913080728879144)))) (node (node (node (node (lf 548899) (lf 837764096744439852) (lf 548899) (lf 548899)) (node (lf 96768365985928) (lf 7453250299084138692628) (lf 96768365985928) (lf 96768365985928)) (lf 14430150867) (lf 3522845)) (node (node (lf 3288473613) (lf 8486529193584326639668) (lf 3288473613) (lf 3288473613)) (lf 3557187619) (lf 53332690034775) (lf 3391835)) (node (node (lf 119307280490633) (lf 119854821228616) (lf 119307280490633) (lf 119307280490633)) (lf 4228341791) (lf 843817) (lf 8053653515)) (node (node (lf 10805829785) (lf 936825696159399948) (lf 10805829785) (lf 10805829785)) (lf 128656686547147) (lf 811059) (lf 7822230220953321111580))) (node (node (node (lf 581639) (lf 963864886311043116) (lf 581639) (lf 581639)) (node (lf 33538124898341) (lf 7453367393773962166294) (lf 33538124898341) (lf 33538124898341)) (lf 52232641372183) (lf 3178801)) (node (node (lf 7674638256168252833928) (lf 918834385984782390) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1499191) (lf 1585320401457348688) (lf 3506533)) (node (node (lf 120409073901723) (lf 963882476886474828) (lf 120409073901723) (lf 120409073901723)) (lf 4765294659) (lf 13355929156955920744490) (lf 756688305114120216)) (node (node (lf 99517413531813) (lf 7674512142180183867400) (lf 99517413531813) (lf 99517413531813)) (lf 114912724082885) (lf 974935) (lf 963856090218020892))) (node (node (node (lf 42334217707533) (lf 8412535051706494795828) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228259887) (lf 7674728344649111994430) (lf 4228259887) (lf 4228259887)) (lf 119311441764505) (lf 3162431)) (node (node (lf 14295474325) (lf 100063611977782) (lf 14295474325) (lf 14295474325)) (lf 3691421737) (lf 6778560549) (lf 3424627)) (node (node (lf 87971467575436) (lf 116556286394452) (lf 87971467575436) (lf 87971467575436)) (lf 1630279) (lf 7315693645) (lf 819738703118647320)) (node (node (lf 100617059377319) (lf 999917873659625480) (lf 100617059377319) (lf 100617059377319)) (lf 6375989319) (lf 210014103650366) (lf 8412535045109425029160))) (node (node (node (lf 253963) (lf 8633995059783214399540) (lf 253963) (lf 253963)) (lf 16040452263) (lf 120410684874907) (lf 3342667)) (node (node (lf 963870386419859607) (lf 1053944575440011322) (lf 963870386419859607) (lf 963870386419859607)) (lf 11584834534455803985946) (lf 127008828350631) (lf 3441023)) (node (node (lf 12819112095) (lf 1035947767908532314) (lf 12819112095) (lf 12819112095)) (lf 4899528713) (lf 131407076245678) (lf 963853891194765336)) (node (node (lf 26940786647049) (lf 7231799293808627335180) (lf 26940786647049) (lf 26940786647049)) (lf 6510223437) (lf 3244303) (lf 1035920281325846568)))) (node (node (node (node (lf 1351817) (lf 1053936877918814252) (lf 1351817) (lf 1351817)) (node (lf 90068884532267569981440010) (lf 8781442893991406600212) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 46734814781461) (lf 3195173)) (node (node (lf 3288604689) (lf 1053941276905127988) (lf 3288604689) (lf 3288604689)) (lf 12550840499) (lf 6510338079) (lf 3539291)) (node (node (lf 972865490711134344) (lf 8053850184) (lf 972865490711134344) (lf 972865490711134344)) (lf 12819325111) (lf 8121000009) (lf 119854821228555)) (node (node (lf 725166411895472272) (lf 936853183950094398) (lf 725166411895472272) (lf 725166411895472272)) (lf 1679437) (lf 2023635) (lf 7822239228152575868956))) (node (node (node (lf 9740205152083120300038) (lf 1026915279752134700) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 33538124849165) (lf 999917874599149590) (lf 33538124849165) (lf 33538124849165)) (lf 119311441748119) (lf 3375413)) (node (node (lf 46732801122323) (lf 8043735279319965663286) (lf 46732801122323) (lf 46732801122323)) (lf 34638307581975) (lf 1859683) (lf 3391851)) (node (node (lf 119859250970779) (lf 981896877006602316) (lf 119859250970779) (lf 119859250970779)) (lf 46734412128323) (lf 130857656139978) (lf 8043555118842196099096)) (node (node (lf 125906229469349) (lf 7674521149379438624776) (lf 125906229469349) (lf 125906229469349)) (lf 936861435992506508) (lf 16577781975) (lf 85769960816668))) (node (node (node (lf 95118293082253) (lf 8412553066105004310580) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468971) (lf 7674737355146901635140) (lf 7449468971) (lf 7449468971)) (lf 14564376728) (lf 3350935)) (node (node (lf 1237015) (lf 1053942376416755766) (lf 1237015) (lf 1237015)) (lf 8120623145) (lf 125909249589412) (lf 3187075)) (node (node (lf 2214846491) (lf 1053958869091172436) (lf 2214846491) (lf 2214846491)) (lf 98531217821735768226848774) (lf 7449960551) (lf 83569326751768)) (node (node (lf 126455515512999) (lf 6051198665889813790732) (lf 126455515512999) (lf 126455515512999)) (lf 14027448519) (lf 3318163) (lf 1035920280117641256))) (node (node (node (lf 647199) (lf 8412670159695316156468) (lf 647199) (lf 647199)) (lf 3288703017) (lf 120410617757850) (lf 3490125)) (node (node (lf 1677910037) (lf 1026932871938015304) (lf 1677910037) (lf 1677910037)) (lf 104466155454634) (lf 135805189808295) (lf 756688302966505483)) (node (node (lf 14966579355) (lf 1026940569861783642) (lf 14966579355) (lf 14966579355)) (lf 5436416009) (lf 909361) (lf 981868289704280088)) (node (node (lf 3288670217) (lf 6272586616372495335436) (lf 3288670217) (lf 3288670217)) (lf 114912791199888) (lf 3162391) (lf 8412526040109193527340)))) (node (node (node (node (lf 1613965) (lf 918828888426643500) (lf 1613965) (lf 1613965)) (node (lf 129205167055019) (lf 972891878654083092) (lf 129205167055019) (lf 129205167055019)) (lf 102762974726246480931749908) (lf 3227943)) (node (node (lf 11879456909) (lf 963870381587365942) (lf 11879456909) (lf 11879456909)) (lf 4094074917) (lf 122610245099679) (lf 3408225)) (node (node (lf 32437539397651) (lf 1053968763756265544) (lf 32437539397651) (lf 32437539397651)) (lf 12819292319) (lf 13282196221107966115880) (lf 125352379449355)) (node (node (lf 1351717) (lf 1071971068376105040) (lf 1351717) (lf 1351717)) (lf 59928551710789) (lf 1728691) (lf 981870486714122268))) (node (node (node (lf 92919001391241) (lf 8634103141776224976940) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318390292645) (lf 7674701308757696561188) (lf 97318390292645) (lf 97318390292645)) (lf 119311441649815) (lf 3522869)) (node (node (lf 46732801187861) (lf 954863184614424630) (lf 46732801187861) (lf 46732801187861)) (lf 105015642742935) (lf 7181459491) (lf 3539307)) (node (node (lf 85837127663781805736280084) (lf 1026932873280389196) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 55531042086981) (lf 1071985919098699946) (lf 6715425574329711493144)) (node (node (lf 15369347237) (lf 7453367386077380771848) (lf 15369347237) (lf 15369347237)) (lf 1695823) (lf 893021) (lf 1053928082765594652))) (node (node (node (lf 13758603405) (lf 981883680853655604) (lf 13758603405) (lf 13758603405)) (node (lf 11879702699) (lf 999917877686157380) (lf 11879702699) (lf 11879702699)) (lf 51133398212635) (lf 3162439)) (node (node (lf 84023517546408279848181766) (lf 102262635036730) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 8120606745) (lf 7449927751) (lf 3416479)) (node (node (lf 2080595991) (lf 117655798022230) (lf 2080595991) (lf 2080595991)) (lf 15436726471) (lf 909359) (lf 8043699234030272217112)) (node (node (lf 1384489) (lf 7010429357724455305228) (lf 1384489) (lf 1384489)) (lf 14966972619) (lf 3211529) (lf 8412679160297501147176))) (node (node (node (lf 1433745) (lf 963869284357554228) (lf 1433745) (lf 1433745)) (lf 11879702697) (lf 6241869853) (lf 3424597)) (node (node (lf 2214797333) (lf 1035944469373550664) (lf 2214797333) (lf 2214797333)) (lf 4094124085) (lf 1108012517094375590) (lf 92367030124551)) (node (node (lf 1318945) (lf 1053967664244621408) (lf 1318945) (lf 1318945)) (lf 99739700883462732043010058) (lf 1657385143260282928) (lf 8486529178191163850776)) (node (node (lf 97318121824421) (lf 5903633724897170210836) (lf 97318121824421) (lf 97318121824421)) (lf 14027423888) (lf 3293463) (lf 7822239236948668891180))))) (node (node (node (node (node (lf 548875) (lf 819749698234925100) (lf 548875) (lf 548875)) (node (lf 96768366002340) (lf 7453223277486374420500) (lf 96768366002340) (lf 96768366002340)) (lf 5704933395) (lf 3391773)) (node (node (lf 113261375897744) (lf 1026919677798645812) (lf 113261375897744) (lf 113261375897744)) (lf 1466419) (lf 6241820701) (lf 3424599)) (node (node (lf 88520954929289) (lf 117655797940296) (lf 88520954929289) (lf 88520954929289)) (lf 4094009373) (lf 6913040457) (lf 102262634921995)) (node (node (lf 10625473221738958618640) (lf 1053967665184194660) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 129207314784459) (lf 974931) (lf 8412471988117571960860))) (node (node (node (lf 73735) (lf 954857687056285740) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 972868789043773462) (lf 1417261) (lf 1417261)) (lf 117112082825364) (lf 3195179)) (node (node (lf 11879587985) (lf 1053942375476953142) (lf 11879587985) (lf 11879587985)) (lf 12148162708) (lf 122609909481630) (lf 3391845)) (node (node (lf 102815008792731) (lf 8634031101774372962380) (lf 102815008792731) (lf 102815008792731)) (lf 1564833) (lf 13355938164705535475786) (lf 702645112806801432)) (node (node (lf 55528894341157) (lf 7674476113383164837896) (lf 55528894341157) (lf 55528894341157)) (lf 100344827939109294114947084) (lf 958517) (lf 918820093944234012))) (node (node (node (lf 614411) (lf 7527091336166825705524) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 8191291210914331230250) (lf 1433647) (lf 1433647)) (lf 9076798002144061571222) (lf 3391803)) (node (node (lf 14295441557) (lf 981884782378696758) (lf 14295441557) (lf 14295441557)) (lf 1107989974220161174) (lf 7315693667) (lf 3482023)) (node (node (lf 88521223397517) (lf 8412697198885266473044) (lf 88521223397517) (lf 88521223397517)) (lf 15369609413) (lf 893029) (lf 819738699897421848)) (node (node (lf 88859811120682653817520134) (lf 7674755336560062316552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 5302214727) (lf 210014640652382) (lf 810740299956912168))) (node (node (node (lf 253969) (lf 98964100153396) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 1071978771601277022) (lf 12819226795) (lf 12819226795)) (lf 12765570287955624935450) (lf 3342663)) (node (node (lf 100066162573463) (lf 102262635233338) (lf 100066162573463) (lf 100066162573463)) (lf 34638576050203) (lf 108203214782563297027211302) (lf 3359103)) (node (node (lf 6375858207) (lf 1035945570093285462) (lf 6375858207) (lf 6375858207)) (lf 40136939708425) (lf 131407344877742) (lf 954846691940007960)) (node (node (lf 3288670247) (lf 972858892767887372) (lf 3288670247) (lf 3288670247)) (lf 1712209) (lf 3195149) (lf 92367030583336)))) (node (node (node (node (lf 9518817198302440800262) (lf 918828887084433452) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 1400875) (lf 972870987932844052) (lf 1400875) (lf 1400875)) (lf 14698586323) (lf 3178785)) (node (node (lf 2214731785) (lf 8634103146174271488052) (lf 2214731785) (lf 2214731785)) (lf 3557187603) (lf 6510338139) (lf 3440987)) (node (node (lf 119307817394313) (lf 125351037239368) (lf 119307817394313) (lf 119307817394313)) (lf 4228309039) (lf 991333) (lf 112158239719435)) (node (node (lf 10805813401) (lf 936831193717538838) (lf 10805813401) (lf 10805813401)) (lf 1053962173398221003) (lf 679987) (lf 810733701276532764))) (node (node (node (lf 1122313) (lf 8412697176895033917484) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 7674728322658879438870) (lf 24741897609229) (lf 24741897609229)) (lf 12618104422856248672326) (lf 3211569)) (node (node (lf 1543675923) (lf 8412634131997808754742) (lf 1543675923) (lf 1543675923)) (lf 4228309031) (lf 1585320401457348640) (lf 3457383)) (node (node (lf 102265185861787) (lf 963882478497087564) (lf 102265185861787) (lf 102265185861787)) (lf 5033730115) (lf 131407411962027) (lf 7895963151853741735960)) (node (node (lf 11611218085) (lf 972858892499451912) (lf 11611218085) (lf 11611218085)) (lf 112713566560397) (lf 974903) (lf 8412697168098940895260))) (node (node (node (lf 42334217805837) (lf 819754096281436212) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449485359) (lf 8191291221909447508030) (lf 7449485359) (lf 7449485359)) (lf 14564376788) (lf 3244351)) (node (node (lf 117110136348821) (lf 8634103147273783115830) (lf 117110136348821) (lf 117110136348821)) (lf 3691421721) (lf 107598678076771388835266596) (lf 3506547)) (node (node (lf 86321998758028) (lf 8634103163766457532500) (lf 86321998758028) (lf 86321998758028)) (lf 56630687899719) (lf 7315693613) (lf 837753101628162072)) (node (node (lf 127005338443943) (lf 5534689831825006821388) (lf 127005338443943) (lf 127005338443943)) (lf 7449731143) (lf 3187075) (lf 819747499211669544))) (node (node (node (lf 385035) (lf 918833288083767348) (lf 385035) (lf 385035)) (lf 16040583343) (lf 122060489244874) (lf 3375437)) (node (node (lf 117659959279767) (lf 954875276826345544) (lf 117659959279767) (lf 117659959279767)) (lf 11584825526706189451290) (lf 135805726941383) (lf 3473791)) (node (node (lf 14966595743) (lf 119854821277786) (lf 14966595743) (lf 14966595743)) (lf 5436416069) (lf 1076488969238724782) (lf 981868288093667352)) (node (node (lf 2751766537) (lf 7453160222693544607756) (lf 2751766537) (lf 2751766537)) (lf 6510223433) (lf 3260687) (lf 1053934679835361320)))) (node (node (node (node (lf 1613961) (lf 94566053642284) (lf 1613961) (lf 1613961)) (node (lf 102816082665643) (lf 8781505944386189901844) (lf 102816082665643) (lf 102816082665643)) (lf 51132995510293) (lf 3227941)) (node (node (lf 5436088337) (lf 837769592691966006) (lf 5436088337) (lf 5436088337)) (lf 12550856883) (lf 6376087639) (lf 3277151)) (node (node (lf 972865490711117960) (lf 1035953265466703944) (lf 972865490711117960) (lf 972865490711117960)) (lf 12819325103) (lf 991305) (lf 8053850119)) (node (node (lf 2617548835) (lf 936857581996605510) (lf 2617548835) (lf 2617548835)) (lf 44535388921925) (lf 2023603) (lf 819740900531290140))) (node (node (node (lf 9740205152083657170950) (lf 1053936877919010860) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 90673421238059478307651620) (lf 7674728328156437577760) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 122610110881991) (lf 3391797)) (node (node (lf 29139004497941) (lf 954863183003811894) (lf 29139004497941) (lf 29139004497941)) (lf 105015642841255) (lf 7181475939) (lf 3441003)) (node (node (lf 1286173) (lf 1053954470105055308) (lf 1286173) (lf 1286173)) (lf 46734412161093) (lf 130857656139946) (lf 774702705234247704)) (node (node (lf 15369314469) (lf 972859992011096072) (lf 15369314469) (lf 15369314469)) (lf 114362968260748) (lf 16577781943) (lf 8486529180390187106332))) (node (node (node (lf 112710479126669) (lf 837768494790950964) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243495) (lf 972886384317087812) (lf 4228243495) (lf 4228243495)) (lf 14564360344) (lf 3547567)) (node (node (lf 47832447000599) (lf 918836583665827898) (lf 47832447000599) (lf 47832447000599)) (lf 8120623129) (lf 125909249589412) (lf 3219847)) (node (node (lf 2214846487) (lf 8412697199984778100822) (lf 2214846487) (lf 2214846487)) (lf 98531217821735768159698950) (lf 909419) (lf 1026904284635660312)) (node (node (lf 126456052383911) (lf 6124985642184786214924) (lf 126456052383911) (lf 126456052383911)) (lf 14966989007) (lf 3482023) (lf 92367030386728))) (node (node (node (lf 647215) (lf 8634031088580233429044) (lf 647215) (lf 647215)) (lf 3288702993) (lf 6510321755) (lf 3244369)) (node (node (lf 18143619768329) (lf 112158239719496) (lf 18143619768329) (lf 18143619768329)) (lf 104466155454618) (lf 1108016365720846534) (lf 83567715745803)) (node (node (lf 12819095703) (lf 1035947769116541018) (lf 12819095703) (lf 12819095703)) (lf 1663051) (lf 7449747505) (lf 1026904284635856920)) (node (node (lf 401449) (lf 8781343810401557757964) (lf 401449) (lf 401449)) (lf 114912791199888) (lf 3211543) (lf 8633886968994110799916)))) (node (node (node (node (lf 1351829) (lf 8633995055385167888428) (lf 1351829) (lf 1351829)) (node (lf 102266259734699) (lf 999917874464931860) (lf 102266259734699) (lf 102266259734699)) (lf 12544308438262509764628) (lf 3260711)) (node (node (lf 14026940557) (lf 981884780365283382) (lf 14026940557) (lf 14026940557)) (lf 4094074901) (lf 122610177982670) (lf 3440993)) (node (node (lf 50031738724379) (lf 126451891093576) (lf 50031738724379) (lf 50031738724379)) (lf 105015911309471) (lf 1925227) (lf 126451891093511)) (node (node (lf 55528894275619) (lf 1071978764957499486) (lf 55528894275619) (lf 55528894275619)) (lf 42336231399437) (lf 135255098540210) (lf 85768350007324))) (node (node (node (lf 92369178460297) (lf 1026915281094344748) (lf 92369178460297) (lf 92369178460297)) (node (lf 96768634470564) (lf 999917875538673700) (lf 96768634470564) (lf 96768634470564)) (lf 135804250415255) (lf 3178809)) (node (node (lf 10537345173) (lf 8412679167994082541622) (lf 10537345173) (lf 10537345173)) (lf 135802505322647) (lf 15504023779) (lf 3285391)) (node (node (lf 85837127663781805736280076) (lf 1035940072535146572) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 11953868503918762827842) (lf 893035) (lf 810731500642664472)) (node (node (lf 15369412773) (lf 7674728314962298044424) (lf 15369412773) (lf 15369412773)) (lf 5436465227) (lf 892989) (lf 774711502937882664))) (node (node (node (lf 13758734477) (lf 98962489540660) (lf 13758734477) (lf 13758734477)) (node (lf 11879702695) (lf 972891882009526342) (lf 11879702695) (lf 11879702695)) (lf 52232909840411) (lf 3211591)) (node (node (lf 84023517546408279781031942) (lf 918836586618650682) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 8120508441) (lf 7449927719) (lf 3441021)) (node (node (lf 4228112411) (lf 8486529212276024311894) (lf 4228112411) (lf 4228112411)) (lf 126458200178887) (lf 7449960551) (lf 918817893310365720)) (node (node (lf 26940786663461) (lf 7231790286609372577804) (lf 26940786663461) (lf 26940786663461)) (lf 16040714443) (lf 3227913) (lf 963862687287787560))) (node (node (node (lf 1695889) (lf 981883681256456244) (lf 1695889) (lf 1695889)) (lf 11879686313) (lf 6510321749) (lf 3473749)) (node (node (lf 1677893641) (lf 116556286296136) (lf 1677893641) (lf 1677893641)) (lf 4094124077) (lf 1108016365720617126) (lf 94566053412875)) (node (node (lf 53328528793629) (lf 125352379449440) (lf 53328528793629) (lf 53328528793629)) (lf 99740291233317385855918090) (lf 974965) (lf 8634103130781108699160)) (node (node (lf 92919941079177) (lf 7674521155976508391444) (lf 92919941079177) (lf 92919941079177)) (lf 1728595) (lf 3490073) (lf 8043600165833586163756))))) (node (node (node (node (node (lf 286739) (lf 837764093523214380) (lf 286739) (lf 286739)) (node (lf 92919873962120) (lf 972868788909555732) (lf 92919873962120) (lf 92919873962120)) (lf 6107619411) (lf 3440925)) (node (node (lf 1187857) (lf 1053941275965521972) (lf 1187857) (lf 1187857)) (lf 3691421747) (lf 6241755165) (lf 3490135)) (node (node (lf 119307817394327) (lf 1026940568519524424) (lf 119307817394327) (lf 119307817394327)) (lf 1564735) (lf 991335) (lf 126450682888203)) (node (node (lf 10625756950164884619280) (lf 1053968764695822438) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 129207314800843) (lf 974899) (lf 756690507358601244))) (node (node (node (lf 188423) (lf 8043744281021662281772) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 972874286601994262) (lf 26941055131685) (lf 26941055131685)) (lf 118761551593620) (lf 3457325)) (node (node (lf 14027071633) (lf 100063611781174) (lf 14027071633) (lf 14027071633)) (lf 99517749035156) (lf 53332689952801) (lf 3424613)) (node (node (lf 120407194837147) (lf 954875279242330188) (lf 120407194837147) (lf 120407194837147)) (lf 1450145) (lf 13355938164705535475754) (lf 6641584554839210524696)) (node (node (lf 10773348923201055662114) (lf 5534689829625983565832) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 100344827939107644646129676) (lf 991351) (lf 8412670146501176623132))) (node (node (node (lf 1155085) (lf 7896026217641687826484) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 8191291214212866113584) (lf 3288719403) (lf 3288719403)) (lf 9076770979996205891734) (lf 3473723)) (node (node (lf 117110136316053) (lf 1026920777310273590) (lf 117110136316053) (lf 117110136316053)) (lf 1107986125593821334) (lf 6778806341) (lf 3359091)) (node (node (lf 86322065875085) (lf 981901275053113428) (lf 86322065875085) (lf 86322065875085)) (lf 15369674949) (lf 893005) (lf 8412535036313332006936)) (node (node (lf 88859811120685952419553286) (lf 972891877848776712) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 6375989323) (lf 210014640652350) (lf 819747495990444072))) (node (node (node (lf 385041) (lf 7822338320538517733428) (lf 385041) (lf 385041)) (lf 16040452267) (lf 12765561280206010400794) (lf 3195211)) (node (node (lf 117658348617879) (lf 1026922977675739194) (lf 117658348617879) (lf 117658348617879)) (lf 11584834534455804051498) (lf 131407143526599) (lf 3383707)) (node (node (lf 10805829787) (lf 1053959968602800214) (lf 10805829787) (lf 10805829787)) (lf 5436416071) (lf 1076488969238724782) (lf 8043744270026546003992)) (node (node (lf 2751782921) (lf 8191020978444014092300) (lf 2751782921) (lf 2751782921)) (lf 53331750395977) (lf 3162383) (lf 8486529186987256873000)))) (node (node (node (node (lf 1155209) (lf 1026915279751938092) (lf 1155209) (lf 1155209)) (node (lf 58827831877675) (lf 7453277320681902964756) (lf 58827831877675) (lf 58827831877675)) (lf 14698602707) (lf 3244321)) (node (node (lf 3288473609) (lf 1026919679140855860) (lf 3288473609) (lf 3288473609)) (lf 3959873587) (lf 6510338135) (lf 3473755)) (node (node (lf 720660063086346376) (lf 126450683084872) (lf 720660063086346376) (lf 720660063086346376)) (lf 4228309023) (lf 827465) (lf 116556286296075)) (node (node (lf 10805813393) (lf 936833392740794394) (lf 10805813393) (lf 10805813393)) (lf 128657491853515) (lf 13651122103079349665842) (lf 8412526031313100505116))) (node (node (node (lf 9740061028098951421958) (lf 8634058105779951190060) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 33538124898317) (lf 7674755344256643710998) (lf 33538124898317) (lf 33538124898317)) (lf 12618104422856248672278) (lf 3244337)) (node (node (lf 1812127763) (lf 8633995060882726027318) (lf 1812127763) (lf 1812127763)) (lf 4228309015) (lf 12986944728738600452128) (lf 3309929)) (node (node (lf 119857371906203) (lf 981896875395989580) (lf 119857371906203) (lf 119857371906203)) (lf 5033746499) (lf 131407411765419) (lf 8412471985918548705304)) (node (node (lf 125905692598437) (lf 5903633718300100444168) (lf 125905692598437) (lf 125905692598437)) (lf 114362968260804) (lf 7986798647) (lf 981870488727535644))) (node (node (node (lf 9887652997286160605194) (lf 837768491569725492) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3154468903) (lf 8781587032269226901566) (lf 3154468903) (lf 3154468903)) (lf 119311374647448) (lf 3277119)) (node (node (lf 14295670933) (lf 1026920778652483638) (lf 14295670933) (lf 14295670933)) (lf 8120623157) (lf 15369781444) (lf 3252619)) (node (node (lf 87971467526284) (lf 1026937271326900308) (lf 87971467526284) (lf 87971467526284)) (lf 98530627489893313900199942) (lf 7315497005) (lf 963853888912949272)) (node (node (lf 127005875314855) (lf 5682263784414951669772) (lf 127005875314855) (lf 127005875314855)) (lf 7449862223) (lf 3195139) (lf 837761897721184296))) (node (node (node (lf 647179) (lf 8043735278220454035508) (lf 647179) (lf 647179)) (lf 8781505959783715651750) (lf 122060489244826) (lf 3391821)) (node (node (lf 1253401) (lf 981896874993221704) (lf 1253401) (lf 1253401)) (lf 105015911211163) (lf 135805726941351) (lf 3506559)) (node (node (lf 10671579287) (lf 8486529214475047567450) (lf 10671579287) (lf 10671579287)) (lf 44535120437257) (lf 909421) (lf 8412697165899917639704)) (node (node (lf 335909) (lf 7674521151578461880332) (lf 335909) (lf 335909)) (lf 101553310987325458780586000) (lf 3293455) (lf 810742495758942252)))) (node (node (node (node (lf 1220749) (lf 7822338316140471222316) (lf 1220749) (lf 1220749)) (node (lf 129204361732267) (lf 7674755343157132083220) (lf 129204361732267) (lf 129204361732267)) (lf 12544308438262509879364) (lf 3162407)) (node (node (lf 5436219409) (lf 837769594302578742) (lf 5436219409) (lf 5436219409)) (lf 102266796671155) (lf 105784551419033653416149022) (lf 3318163)) (node (node (lf 1269787) (lf 1053967664244621384) (lf 1269787) (lf 1269787)) (lf 12819325087) (lf 991273) (lf 8053850123)) (node (node (lf 2885984291) (lf 936859781019861066) (lf 2885984291) (lf 2885984291)) (lf 59928820162635) (lf 1859795) (lf 819740902141902876))) (node (node (node (lf 79791760605869320014209030) (lf 94566053838892) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 90673421238057828838834188) (lf 8781587015776552484896) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 122610110881943) (lf 3424565)) (node (node (lf 46731190542357) (lf 8412670160794827784246) (lf 46731190542357) (lf 46731190542357)) (lf 105015642841239) (lf 7181492323) (lf 3457387)) (node (node (lf 18143888236565) (lf 112158239883340) (lf 18143888236565) (lf 18143888236565)) (lf 55530505183301) (lf 130857655943338) (lf 8412490000317058220056)) (node (node (lf 12148121765) (lf 972865489569316872) (lf 12148121765) (lf 12148121765)) (lf 112713499443340) (lf 16577650871) (lf 1026906485001322524))) (node (node (node (lf 112711552868493) (lf 918833285130944564) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 972891881875308612) (lf 7449468967) (lf 7449468967)) (lf 1794139) (lf 3195205)) (node (node (lf 84022336846697872777953286) (lf 1026922976333332538) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3557105689) (lf 15369535652) (lf 3375485)) (node (node (lf 4228128799) (lf 981902374564741206) (lf 4228128799) (lf 4228128799)) (lf 127008023109831) (lf 909415) (lf 1035911484024619032)) (node (node (lf 1035927981531660455) (lf 6272559594774731063308) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 16040730831) (lf 3514795) (lf 918826691014000680))) (node (node (node (lf 81605370723245044590002182) (lf 954862085102796852) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 11215841098488869093392) (lf 6241869909) (lf 3375445)) (node (node (lf 2214797335) (lf 116554675683400) (lf 2214797335) (lf 2214797335)) (lf 104466155389082) (lf 1108016365720846502) (lf 83570936971275)) (node (node (lf 14966579351) (lf 1053962167626055770) (lf 14966579351) (lf 14966579351)) (lf 58829174317131) (lf 893009) (lf 1035911484024815640)) (node (node (lf 3288670217) (lf 972891878117212172) (lf 3288670217) (lf 3288670217)) (lf 114912791199888) (lf 3227927) (lf 810742498980167724)))) (node (node (node (node (lf 1613973) (lf 918828890037256236) (lf 1613973) (lf 1613973)) (node (lf 128654538801323) (lf 1071975468502990868) (lf 128654538801323) (lf 128654538801323)) (lf 118761551708356) (lf 3309863)) (node (node (lf 10805715081) (lf 100062001168438) (lf 10805715081) (lf 10805715081)) (lf 3557072917) (lf 1004422578034032798) (lf 3490145)) (node (node (lf 50031738740763) (lf 128650914381896) (lf 50031738740763) (lf 50031738740763)) (lf 860289795624386718) (lf 59930565173291) (lf 126451891093515)) (node (node (lf 29140078370853) (lf 5460866824533992112136) (lf 29140078370853) (lf 29140078370853)) (lf 59928820162629) (lf 991349) (lf 1026906483658915868))) (node (node (node (lf 106507) (lf 1035922480349102124) (lf 106507) (lf 106507)) (node (lf 96768634470540) (lf 972881984257245222) (lf 96768634470540) (lf 96768634470540)) (lf 118211661586583) (lf 3211577)) (node (node (lf 99516339658901) (lf 963870383869182006) (lf 99516339658901) (lf 99516339658901)) (lf 135801968320663) (lf 15772459235) (lf 3375473)) (node (node (lf 85837127663780156267462668) (lf 1053954471044661324) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 11953940561512800755778) (lf 7315742821) (lf 8412526029114077249560)) (node (node (lf 1368103) (lf 972885280778911752) (lf 1368103) (lf 1368103)) (lf 5436465223) (lf 761917) (lf 6715425583125804515368))) (node (node (node (lf 112711552966797) (lf 1026919677798449204) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819243183) (lf 972891882277961802) (lf 12819243183) (lf 12819243183)) (lf 50033349713947) (lf 3227975)) (node (node (lf 100615985504407) (lf 954865383637680186) (lf 100615985504407) (lf 100615985504407)) (lf 1405152774043533336) (lf 6912794663) (lf 3473789)) (node (node (lf 6375596059) (lf 8634103164865969160278) (lf 6375596059) (lf 6375596059)) (lf 126458200178887) (lf 131407411994831) (lf 8412634115505134338072)) (node (node (lf 2751782949) (lf 7305577262904345001996) (lf 2751782949) (lf 2751782949)) (lf 14966972615) (lf 3260681) (lf 8412697174696010661928))) (node (node (node (lf 1433759) (lf 8412697181293080428596) (lf 1433759) (lf 1433759)) (lf 97318390276241) (lf 6510321741) (lf 3490133)) (node (node (lf 2214797321) (lf 117654187327560) (lf 2214797321) (lf 2214797321)) (lf 4094124061) (lf 9076870067985174806694) (lf 98964099989515)) (node (node (lf 53328528777241) (lf 126451891093600) (lf 53328528777241) (lf 53328528777241)) (lf 99740291233317385788735498) (lf 958563) (lf 1026904285978066968)) (node (node (lf 97318121824393) (lf 972859992816402452) (lf 97318121824393) (lf 97318121824393)) (lf 5839167571) (lf 3195163) (lf 819749696624312364))))))
set_option maxRecDepth 524288 in
private def p26326 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa457b45cd8056173236dc15515e91b660228b408dab09545a546d3878e2c02368c15516b91b3e0aa8b428d8b055459b46bd877e2d1a019c025006500be012802e806b009401a4031804a00c201bc025006d13362d084cc8243010409041c180520702108c0430421048e020812286a300ac1a8434f80560d3a1aac02b06a90d4e0158352838b00a40e241c9805207220e1c0290385071e01481c681bb009c06e40d9804e036206dc02701b5035e01380d686f701141bd437d808a0df235bc3eb14cd0a862d282a0883b168c20e441b8b46106a20cc5a30831084e021821286ff01141bf44178b46105a33dc6d10cf51a1636886848d4f1b4435346a18db61b62337c6db0cdd181636d86048c2b1b3c30a46558da62cfa324c6550c9118ee32a863a8c531954314460b8caa182a34fc6a10d3d1a4635086908d0f1a84343467f8d4219fa339c6a10ce5182635086088d631b1435b46ad8d8a1ab2338c6c50ce11aa636286a88ba31b9c2e846af8dce1ac234bc6970d5d1a5635e86948c831af432046118d7a18422e7c6d50b9d195e36a86568c271b5430945c18dc6170236ec6e10b811b6636c85c08daf1b5c2e046cd8dbe1702363c6dd0b81163e366858e8ba31b1c2c7400d8ba200322e7c5cf00192cbe0468025165d0576172815d04a20c425abc02916ad2bce057802715e52d9e0518a8a96cb029c5474b2f965e00ba081c1690206039231cc2370c72189e362862696c712fc29c410582d204140724b6184962d7e049827695c3078c5704b3d8946129459dc40f08e5194634b865095c3023c59e461b84aa00a40ae8b3b0c362b82335c2b10c3d186e30d86cf0c99194e329866a96bb02b407880d68bdb05cc2fb445f82d2021222dc45f08b629f203bc5ed00ed2d6e05483d3010917de05485eb87aa02122f3c02500ee00942f385eb0da61b3c2ec85f7005e035c0ed82ab03a12d6632d85d8964f2c9c0c34af795ee01da5abc24f15c12d560548b528ccf1b543334b5384b602125a8c0770bce1b4c2ec8030969f09740424b4b82ba01045a54b4d8566187a5a5c0af05662be25a4c52114f92d161de8025065e2d125a3c025168b0da41a845f18be201da5a1c02501ea03625a0c52306fd2c1e0128b06965303d45944b3f8bce01da571cae303852cf607c861e8d931b6c364858e96770b941884b398bba18ba59bc0f5011a078c124861e95db00941b880308c3f009459a86970c3e07040038aec966b00942f0802e95ef2bdc0e3464f8d7a193a2f4c00d00ee17a42e74b3382ee2cc621b80e68cb31b3c32c46658ca61992597cb1303092cb623a84070916118a595c6e90c8b1b6c3224b29804a02340aa818501ae2c9e57d860e964b06340a44b2384ba0742590c6e90d171b6c34545ef8bde01da58fc6870d421bba33cc6db0cf12c760e782c2963716ac24785c8863f05c418f4b19851e0c241744b1787ae0212311c6d30c452c56367861a9627183c2eec6cf0bb92c4607a818495f3009c03b8af901b9190e3738642961f020418f4a7d8b1e170453e86c6961b1b942e44b0b8b3e2b4c372c5c114fa1b92312c6d50c492bde57b861a960700a45814617801e00440a645cd8b9a185a584c5eb00ed2c1e03b85e70b9b17342ec80328cbf1b3c32f4b058c3e1a5c3314b038332070a580c32f08560d5257fc0af0c6118b6013808f03e6179607c8ade809f013c13b85e50daa18b257ec3d1010918c6318807695f71b3c2fb4af98bee2bde36785ea8c6317b455080d68ba7174c31845f38da617ca57ac027011a03d456fc02f00ee2b7c2ec46018d7a1802574cae90c2d2bce0ad80d695e31b4c30b45ff8daa17fa32dc6d30cb517a636a85e895df061403b8adf0c1917e62fc86bd0c392bb606b802f15d717cc574c6d30bb12b9e2e9861e95cb1ba4359c6db0d652b8e30f80770ba617ba570c199038118ae13b80770c562b7e36985e68d8701ec18f45d58baa1b0a56ec3e5075d2a6e54d864295b700ec0894ad9890205fc2564ad781c20b1a56ac11d02752b4e2d385c88c6b1b6c31a4ad1817e2b3e14882a4958717042578ac30db12b362d685c8959702fc564c29305492b1e2558ac58cf22b0e36d869a958303040a44abf8816112c060842095371b9c31946378b822a6c31b46cb818e0a9233dc6cb0b1d181e30385fd8da219ea2ebc5d70bf92af633b86898dce1a22340c6e70d012aee10f82f695731b4431b4ab7831e01540a54ab58b6203542174ab384ca0872558c263043d2abe1a083ae87f70e141d743f187e201f41fd4aad8b460ffc20b4aab85ea0be4132821e95530f641c8493992721404286893c927324ec2838938954f271c1b389c28c971b4c3254aa580fa02040c94aa38cc22a8635e85f8953f0a4c1514a9d8b821a9c54dc6d10db92a661ec8358952f0f8c0424a958b22165c2224a9382da127a548c09f02d204140c94a8f87aa0fe2546c2610ad512861ec8388893b1284040849c95170f4c1fc4a8987a60d6a543c3ab07a20e22542c3d306b12a0e23c83790a822a062308a7f8b821a2453ec6e70dad29ee2a083790a511a9636d86a494f308d453bc5c10c4e1b1436f4a758b36164c0e782c694e711e41bc846694e313c45354a6f88ea118a536c6e70dc929ae13181d894d311d4245840708c1299e2a3847f07450fa61f483ed126d) (q (ReplayFast.packedGroup 6 0x86411e41a9832a07040d486130c3126b64d680f913fd0dee271837a99db11dc200841683bb06540ee4c3f987e12c2675c16319d310ac06c4a5386e20dcc5294ce784921b7a672c4cf19b3165c21249c188aa114c2058424937333644dc836d138133661b38cd899c70acc3624ce186e22952632c1990dc12c0e1278b02938b16dc63241dd83ba32f24d2c9c5073a269266fc1291971337623b8c7e99b70dcc52e4cd986c626f266bc4bd09a133562cb8591088d2d3625e84d489fb09545a644f989fa164427c4cd38be6035a5f8c40b17e133462d385c4999f0e142994ccd80be0ee25cec00b1739332e23a8b0c972b0cac5ca49af8326280a4d3c0f7134d26a64d780f3135127ee07f80fd01f227ea06ec1c90bf20372664cc190d31331e0948148998b2ad434086989987065432e86630c262b9c34b81a9038a0b3c28d4cc183fe074265fc5df06d200c2298c52f0a6213d25cdc157173532f612486e08cd703e433545cd8b9a070a65dc22319730a5417a4659832a0dee12b81c2867b0ef41ca837b067a1964334456d80fa01ec2b64cb7875a0e22577c15715dd32d60ad80af01b932ce0b080ad01e62e22658c16101b932be1c08b8e995b08341ba853a99571b3435885248f1f1e3c655872301721e9a655c0b501761d8a3c7c73f0f1e02dc4394ca98816329e2db859c994b03842db840f08da30b42244ca382d630f2650c53d091a32842c485850a4a2b942e24ca1891a14f46118c968827162420984cc982311f46084c9b860a326a64fc14b002e052264ec385076d1aae33986aa9937153c02683a98d9a19c41d44c998b6e110a64bc475091a1182373c47f0dce1ada64ac553096e1492649c05f047d2ba65748032992316bc25b8a7c991311f42d18c8893df02c420c49eb992227bc1ca89ea99230e641ce8a2c991f0cbc2f44c8d87d62bd2645cc3f0959163e2c7867f082d3226147830918c1321e19884d2990b16641514c8381620532640c5c10c1604fa63fc40108310bb62a1820f05da149c63ec6b10c8d31ee3588526973f0f145cf4c79977e149a63bc6e50b8d318617e8c6098eb151c36e4b4b823a2d2c17446778902047420084190cee1a24639c48d08c531c633d86ea98df09c42bd4bc7978e1b1a636cbff082d31ae13181d295db2bb4634caeb01ad319e12e81fb03a53196070840b088a111c631c3df06b531862a1820f0dae190c1734c5f94d2122c345869b09590fde252807907ed31761e4832f09c60d5262dc4e306a5316602283c70ca9315e12a81651611315606182a898a705c4177812c98a316a42e34c4f814a31360b6808486bb0f841ae423b84b608ec10e4c4b881e2f2a624c4b50999311e1cc839513b92e465c8834e988b2c842314099814e02644f14c43877e0da45ac8352941309241268a08988313c40ec4c3f8d3e1b7261ec265010930ee05680af139d30e603e807b0ad130de1408057047d08461238197044e084261ac3cd09b60d42619c08303a530c60b780ec985f10d41ef835c985b0f641ad4c2b85de2aca614c527184f0c1c612c20d05e5308e34886ef0d1e1ac42aa85251843160c2e24c1f86260a541794c1d80be053a60dcc1b0f8a14444474c1b8a2e14343e14c1994da1712512c2af1449305e1ff841898230ffc6084c158b7e123c58d84ad18271a7c3774c11963610642fe86ea981f02fc1524c0d881e11ba605c5550b8d30262cb84ce980f0a541624c05881a107a601c4b30a65300602f82428e3f2ffc20e47078e0e1c7a5ffc67f0db92ff62468bfb88ea12b25fcc40d08412f5629e8bd497ef10342124bf585260a9a5f9c40d17e30d0421245298a861b5c357852897df16dc2244bed8b6e0b125f5c40b08452fa636686b10a552f9e2688be58042133a5f1c40b08412f8614882a697bf04a45eec38508e52f6e1a084d497b316dc07082c4837306e454f4bd784320be25eac5550a512f4e25f853297a30e142364bcf8d5e19b2383c5150e0d2f3634d84aa979704a42374bc9891a11925e3c5fd08312f161f58bc38a8e0e925e0c0cb08492efe35786d6977b0f942554bbb881a11b25d3c477174d2ee605d813e976f086429a4bb5897e13425d9c6d70512190c1764bb184320bca5d7c29305e52eb614482ec9757011401f83eb07492ea625a852a974f1004233431f84ca0bbc18f4ba58052198c32f8ae71612000c0e14ba3813202125d0c1f7173f0cbc1b58b9d86a22d665ac80328bd705b405385ea9737092c1884b99898214ca5cbc24b0bde19441884b9586ca2e4e1a88b9196b200c25c7c499171b103c2364b8b82de04b25c4c2af01ad2e1e0ab8b2e970b03940768437022913b604183f489cf139c276859c95d32ba40e14b8383ce2d5a5c0c3d70ad52dfe205841e96fb19ec346846096f70a441514b798c6e0a825bbc17501092dd60bb80e496e71b243748acc96e312fc2674b6f862e021254bc179152d2db6195834e857b0f8c5a042b7857a0adc2ce4a9784da2a5a5b5c3d509492da61588af296bb0a241734b4b8c861b5a5a3c43506b12d0e21580dc968309b42b54b3f87c20d6a59bc26d160b0f840424a9d953a1332580c5f315e52bde0178aeb15e52bd636e8ae38d3e12aa533c3a30dcf19cc36e42c981ea2bca160c2c10b2a0b22371c1c7160a0d42027c03f009d1b860148ae28dbf) (ReplayFast.packedGroup 6 0x39862aa8bd51cbe149410683070b120bdc233c11708cd38de14a8e369cbf155429285830b8d39761898dcf983e16dc6e74c838b4a1b1c3668ab90c4e0a8411b80471905396e0bd81489cb317142b884aa9caf170c2bd49098a2a242272ac48f09550e961f5804d074923266e188c89ca716d46ec4e518a92210256cc48f15b1393e25e84ce9b37366c4c24e4d82fe322a60cc6d70b52155c2478c189c970c04420481d8a8e152440e4e498d0a1a32723c50d0a2a245a722c5490a8a20ea720cc1f0626030455884250b26346a1c7ce41071d390e28a88129c830d047218e41099d390e2cd8aab072202041e88e2f025d39062cc8aab072202046cc812e9c7f0c040d28e1692ab12344aa493188fe11d44984e3d9c7a11e423a89369c7b25b423f89329c770c043c44e398182114a71bcdcf05e538d64b9847512f938ce24a848d12b538c63d7896d08f61eca3d7c47509021eba717c05b06860ee2716c87f08ea22123a3c2db0e8d38ae16788c708ea230a3e5c2cf05b21f2a714c3e70955389e2c684cc9c4b0a546544e23860e0bda710c49512b1387e2cc82f29c2f1b1c266cab90d4e0a8470b84cc9c33103470c4e1d859e22aa70dc3311891386620f801f17f1385e19880b10849385644484810f21384e70987a508fe1eca709c487090224da708c77f08962582707c40d1c1b0084705c01d0849382645984751169325664a8ae51be9381e2008e0587fe255a701c2d50e7d38060c6814e9bff12cc26744c7898e29f26fec54b067631b26fdc0b1054137e63748df49bef1bbc6fac55d0b5217126f9c40118d937c616787fe9bdf0b3c46047fd859e1ff26dfc313039e36fa6f6c7c305a6212a6c4c4770b4635a46c48a7e9bd7104c53e4de9860234fa43ec47708fa21f2497c477090611f44974d09822e0bda119c33b09061ad435c86a70ce6342411983a69bcf123c2e24d3f890634fa3cac47d0f29379629f85430fe5378e1a284d69bc30b3c45a4ddf825211bc2cd8aaa9bbb1664555446b88d61672636c5a318d9376e1838b0c9bb3307c1898dce9baf0b3c4664dd5822e04ea6e9c2cf100137462ae88909b9f2ac468d46ab874e1aac2664dcd859e22da454c2cf11511fee16787fa9a7f0cec2a085a30dba1b1c69f86730d4e0e9c1168d089b970b3c4014dc9859e1fe26bfcd7f05411fc62a185410fe1371e02683a69b8b1a9c6844dc3852a0c4c17a4dc1862636fe2da8d1a9b7b29dc11b4db99b720a826ddc1af047936e62c6841a99332fbc64c80e108a936de08b8c0c9b6b123c6454db387b20e2a6d8c59b05e936be2d385a9130536b61798171025d36ae02e823e995712d429f8caa9b530f441fc4da78b6613fa6d2c27d0409368e08e879e9b4316ac24a8b0c9b3f304c2554d9d87220f441dc477d85b61df24aac48f12a9366e286850f123d36661a18bc09b2f167c2d0888e9b2b02040724d938d162f326c8c19b1b19363e3b982cd1189363613e8242853f107420b829f08252ea629f8ba89aef35dc4444d8b824a052a6b6c86f1ada21d26c4c4011ad2361e6bc868c9b0b0cc42674d83858a36060b7812e9aff163420c4c878336321a6beca69157a34d26bdc0a707f135e62fe829d083135de65088829aeb045c17a4d7387da30fa6b8c27d035e090a6b7c5a90aae17126b6cca110e135ae12a866a9ad3100464b4d67992e2af420b4d65930212344bb4d638d121a62089c0ed02252eb617d8bac9ac30a041214d5f8d6a14aa6aec51510c5356e5ea85551ab31ac437685c69aaf0d146aac1bb09a9354e2cf85a310ed35462ab8c509a9f0d141dc4d4d859e231a6a5c98111930b3c464473b85a61cea5dfc53d177d352616782db05b21ca26a3c17b065135162d08d3e9a870b3c45c4d419656171a69fc53f1a7d2ece17d8bb29a7f12d45f44d3d8b460c0c05d8c809a7715144c24c9b84ce15a25dfcbbf17a92e862438c9a970b0f145d0408b82ee2e12027c08b009d2e1e07f8b86997f024465f466b83ce19aa19ec32d06790bb617e82ec98af00a462b43f787aa0fda621c0911885271622589c495c309245704d098a7e342256ac2ff15a9330612e8cc099c30dac6704ca18aaa3282611c53d1845316e1e68c5a9a7305b42524b8982c22e225e4c47517912eae2a38baa8da700ac3694cf1821a33c22b2c1730ac9312629f8c489a6f14f464a4c4184d6310269ac47d182d1b4601386d09a570bec6954d3384c60872698c4e30b9934be09484709a5b11bc2cd82f89a5701040218bac9a530f8c693c26701092d1e1ef8b469a4b0fac2554d238b82182c09e4d218b4a0bec3664d1f834a08da68ec12919e9346e14a82c283af09740eb4b5196a200145c84d198caa00141a74b9d973a071268bc59b058d345614982f49a2707ec5914d11844e2d82687c3dd04ce14bc2b345cd973a1732686c19503be0702685c3e302f2128a684c33b1891341e18183050fed33f62878cfc9a0b143c28485151305340e68185070a2e1f4a681c7d50a162472680c75919b7141c3ab4aa7954e0dac66d4cff99fa246428b87d099fb146428a87e899f7254419d893c99f31404287850d1239245648c8507122917e62fc80da99ef065412a81c099eb10342374cf382e604b256ac47b15a933c604f803c99df03fc046802e8acb0f6c23484a28ac7158c041856493ff))) (q (q (ReplayFast.packedGroup 6 0x2bd2300c3db071516f6058814889770cd4556445b881e39ba1d1c0b919b902ce49788f6801b207400687f1071e39e443483a310da219443b8883112610041bc80b28747003440e8e790746116c28a885a88b721a43f8845b097624ac43144bb88020cd41f380b319da0de433c88811799116e28a88568747003440e8a728243364c64b400d9246207400640b3866a0f9c20b83a30ce219f2006c38f0ff624bc00680b3060204844188841103e20542008379066a359a090c3010ffa048420083010b7a36242468d7906f21a74714881282430c046e440b38b4a02cc39a86dd0cfe04844858933066a0f9c20e8c3f075202c40bd8047029d04862d286d714da1b7434888350242116c19a8df288b71fd448f41218b4a24fc4588e690b5a1234143845b0a421712059c0b3059e04842a78541100512e62598c86824322bc2a187f881670b3c0598515113902ce2d286dd0d3e0b3c6f980b3066a22941bc8d8881672264246836d095500361c787fb026a206c00683011ccd003649785a505c61b7433f8691102e232c49b89130e2e1c5474a896d130224d414383350b5a2a0c53e8e9302be12ec25c80b3024218040064817925e169436e867f059e22ac44f88c1066a33b23fdc86b0ff622cc16789468ff7205c49283010ff62092492c5a5124a254c73f8926924b169445482cf1cfe22e240bc8170a9e15044114817924a150c40b486b9bc2252a3fac3791ad11fc63f8886b0fe929ce1c7886710de21d41bc8d6c928710045374935926e3a544b68a731301248e60f8ab11b8604941898d1b058216dc073818d1ce124862008d87106923de47b847f08ea248247bc92308f2250a476c8ed08fe23da41ac40118e5206e41a85410a86206a41ac9350a9e20d240ece99156e3a3c40e8caf07f2016c6a74e9b8b5a171a74cc12910393a5e23e847712d93a564b6840112953a4e4b6894b08ee106a747c81d0252377c73584a5068a3a3a748cb1b159a22fa747c3d507020eba746c3db094920761a2881c9d1711d44a34e8786b213e2721c4751d0d21766e18313024a039c160481d80b636721c7cd77103a0e3c2068d1d025211cc1ed8e42871f0e3c40e834110b93a261f583ed10ad220624688809d0f2cb42458d928aa712dc2a985269d0b11d42558d6308c938e620f8e3908493a0e2068bc09d03145428488909cef13ec27a81cd0ad139ce28a88929aef0a4c604c0cd054921766bb8d5d10ba145442b892b10b5207640e8e77018230247394e7f86f239a273ec271065139de2138453084a165c73b4e7b8a2a218273cc88910bb145442e4d779126220c43683791aed39de26a818d1ceb00640a74e7388a6107a435c54f10d521a623f847510d12aa64188b2d10551126554838d1b2a11226cecd9d076d398e10682f6871f0e3c206812908e634741ed8e431781398640283eb15c715542d68ae29ca311fc6464d8f9252169449f884107d611fc6c748ef8aaa0fac4774e4b8a2a1d123a4c2cf05b61d22721c3410715363e1808af49a13122c6c98a6895ff009c57f438f868e0e3a628c48f0b5615542e24b1d8ee62afc4ab4ae39b3e17124b1c6dd091e2b8a495c3791941203628a880c8e6712dc2ae8c2918a10e3e399838f125314f472847358e6a15042a1881e8e6b21042a7893e871f1ccc1c78735060220c239ac38f0e661cd42d28b1d12ee1554494848f0b5617143748e3d0d4124a64ab881d88162f0240ccabf1b1d0e3e3998735071e11d4246881d0602392c40c8ca106f2207a40cc8190d361a643598a6d0aaa17142e58583060e149c267820d1c3d207624684750b4a1b3436b86dd0d6229b4344869f103220742aa85c50b96160c417c585060e149c5378827841a342240ec4750b4a1b7434f848d1a4a24fa40ccbbd155d1cce1c787331ce61d6e29e881c8e671cd458e892b0eb616fc180882f103215541f58909104e2afc16d87329213123c477cd9f19a11d6e2d289090aaa1d6c66886e90d4211fc28a88ee8eb7169c2d2848f05b61d6c23f83eb0d9a1b5c2ea8a6d0af6171c13883071a8e30fa3adc929157e1d6a495c963060224ac650851506f22032495c92b12c7123423a85a50dae29b46688555091a11d42d286d70d122c2c18382cf14da123428a8d6f114a370c60f811715622cb468d85b70b6a258a720c0c11c0137be2da81cf097a13da58ec38f1ce529ee36b8a6d12d71554668492b8602390a488c5b516391cd639a896d1bde307c55887ff0b6a141c4b547ff8626346a39ac9110e6a24ac3ff834112221cd429e85a514f60d0471e47ff92221cd41c787ff125614f42d28e3d14f71b3436b86b114da1a2449b855506f229ec72f8525041a0c1c2c482f7022e29ca495c301106d1ffe1db87ff028e33923ffcddd099d1d761eb83f88e6b14f41a3875d06020b3c16d87ff1c821cd23aec5a7071e169473982cf05b61d7436686d70d6229b4344855519a2171c24a8307125622ac1bc8e609257307c1068ab114f6346c2db892a8ebb11e47318e410eb939ce02d83b69ce3087c12d83289223260428a89109cdf13ec27b8e6d87c20d621c7c38f07b615942518e6b80fe05e455d4e6988ea1b5c34486cd0d6212345e48c97022e16242c2852b161a388e1068e229ccf1ffc16788369ccb0b343bc4e619cc22302731c8c108f222aa1c7cd1d071d) (ReplayFast.packedGroup 6 0xe9e11788370d4622241808981096a18cc11485a1113a3a5c74a86a10dae1b1c37486af11de1ccc4658e5312fd08be35186330452168423e822f0fee210425a88a50b360a5440283a710621004477882e874f210425a8633025222bc5e58473091239ac24c837516420c1c18a8acd010a1ba455b818f0cde207c0a5833b008e0e9a452c84108fa22744188401091a229408b88350d1a1a3c34886b10dde1ccc41f88ef1ca62012477c2870b5a19ea452cdc305ea201418382870b5a2dca431c0b11cb63052117c2290d46229414a82850b3611f431985a1045e0c040d285c10dae18ec34482a1016202e443188ef12ee1e0c41a8ae5831a20b2477c1a50b4211f418086cd0d52170431d82a1082612d453e85ad118a2b947348523104d218e0d283010b42170431d82a1016204a44778149041a063417b874b060e218a117c47d0c661684449884d096a16b41178883080219ec417c68d0d6a1bac417422f912612d43198129115e2f2c23984891cd612641ba8baf10da0cec1178d3e975f2adc04283151643398c1c748a5845211f435186330b422274452889312ee0c0424686a10dae1ba43448835022e370c17a88d3060e2b32452c633096a229460f820d15622b946e18117183e083423e8883106a1a3c35885271b823742452c4b50c6611f42d088a5060206942e086d70d9a18ec34486a915ca083453d88c5050e16b46f582a095cb168423e83010dae1abc25a8ad78aaa149a452c47d109a220c24688a51507045c41a86910dde0dda452c48d05ea0c1c56686e90cf22294432494586ae13fa492c5b715ad1a8e35188138a1e244a3fdc293181e204a351c229052611f43518aab022e20d434685fd0ff51a8e4338a9f0a2206c43f046338a9a14fc420431788fa123441a8b21159908a62d0894b0d462094114887706020c5c45d8dc30c6639744a043178602254c18b8945128d0c5e0d284b50b4204a418b82f505ee166c1068bcb09120e3a18bc129060e0c5c18a886308fe249c55b8085070232bc239894107fa2b4c44cc6eb1635218e09485ad050e0c046418b0d041a1224696422992960a4c6078867128e08a445d8813983e0c4c5588e370b6e2172114c48d12a612d441286a3102608a41838baf041a0e3e2aa837704572b942934229822e16b42468475052616845668b0d0dd21a2c5e48379124e1554541822b0452218c1c74233859e21e2117c2330a5608ac11748758b4221d425a884112ee0c04491487591320c0455488751009226636386dd15a61a4459688c490eb2b4c34645bd822e16f2411c5a110e91a8e2a6853f104518ce08b8129124a251a2e8c4071132118a117c22f0d55105625a85a107fe17443518633189210541504c738b56101c24a8c450b9130a634584629843016c0a748ab825222aa5e6c40d115d2b8e46182cd0edd2b761fe84cc95a70a1c2d8867a905b045c0a446a590f22cb408b81490162030469a8872876321fc180882c871f1234650855506ea172c1c7857b0dd20f943528e1b07612a0e4598ae50b9529fe610852694f7123423a82f305f20c1c08b8b0d14e71614537496b87d630fa413c48d0b461a8441386e91841251623a85a10d421b5c37486890d5e20be24684b50aaa172c41785c4904f123423a86a10dae1ba434486af0b9620d42938307104d24d629e8e44925f3324256492588ea248e53f8b2c91ef15542d5873491df06946414767891a123c3b348c99ab222ce25a8526915f04a45e584731cd63a32455c0bd00b60532454c47d08ea2512437c47d08ea21ba452c33919d9227e36684b518f522760948aaa91333924217449f87b6127a440c3dd072121d66e286c690d7111422383df094521a613581d084eb01f4252400d84ea0034433c1291025218e0a382a490b7331425547fd86ea2b72090c47502411fee3fd8cdc871b0f6c1c6400d8ffa003242bc1170956358c41a481d87da12aa40bc48d080211f414988170d1a1bac41a8ad3022e206e1838d14902f17f440b47fd85261ff240bc7fb0831204e1498aaa90071a2423147fd819206f415347fb81620a923adc6bf10691c5634685fd19d91a5e00d814c8a371a5c28d46bf8d2237da1c7c6c10d7e1acc53685c50b96160c6144275801a04a41c7881d04ea1c54444886d07d621dc24188931bbe12246e18ae310991c5638a838f001a04a440e82751aa637746ef84890eb616fc3f8896b0dde1a7c74484aa8fe339cc431475b8eb61fec3fe847d02f61b1c0a485fd0fe11ff63fd847d19151fee433887508fe29ea38ace7904eb20741c7800d0252370c6ef84890e2a1fec13a85bf06022104730881e84eb16943ad82e30ffa11f435086e91b1e09d41bbc5550b5a171213ac6d70d5e1a8437486c111621c04402870307d6155456185cb0b8a15ec0ab858304ea2e5c1bb85248ffb254c49388bb08fe1fe23fdc5a50eb6252c49b88371302232c24183010ff316b43fac5550e6b1a8437485c48e2b00340948ddf0912370c40e87150e6a16fc1808dcb059e23bc3fc47358252370c2d2875b1bba0e3c39a847d0d8e322c2fe817b02921fc60588d8508391cd62d288a908fe29ec6a14715801a04a46e18715060237c238ac00d025220743ad87150b4a377c2448a7b11911c5638a800d0252370c40e84831c391c5600681291b860e3c6f0467d88fa)) (q (ReplayFast.packedGroup 6 0x19f44b88817111a0c04351c935155519f611983b18252370a119c00d045608a44c2894d119a08cc1d3c971102e08ba119c8af0b362272117c2cf111908a61d3822f052a0a4c114822b001a1d24119847d045e0a541498229045600341d843a7846608bc14a82930b3608a4115800d115e38ac716423384660e9c55f800d045e0a541498229045611221d3c00d045e24d414a8293050a08a411583a70b4e167c37583b108021afc35143a7801a08ac114822f052a0a4c49a8233189612242cd812908e60dd464a84990b3e0ec422483a70e7e22ac33e83eb11590e9e14982950892166c09484730b32165416782d311161f0c4558db31ced08ce006822f126a0a54149859b045208ac45786a50b3e1bac1198955089203040c683a702921cfc08b89228d4b08ac006822f0b3622bc1148295052625542d386eb050a167c1d8823307fe11241d386a390961cfc3518d88874f063416786a4845f08ac44e800d045e11d41d388c3183e2ac411487ff0b6a141c4b743a7845208bc115800d113a0e9c1678e2c845f1d1c1898dcf0e8e307c558822f0ff31ffc2c9885d01820634212875b8036053a3a3c3a7001a08bc114822b0e8e1d2655f84488e8f0e9c0068935113a08a4115859f0dd608cc2458aab0d7e1cfe4008301109508ce11988bc874f3024117c22b001a08bc44e88a8845f0e9c72e889d045208ac006822f0dd61cfc1d886bf1002212c1808555104d1afe167851510bd11262248747109511261678e0287633734439422f913a08ba1d3c2290456003422483a70ff6307c558893512aa370c3ff85b5022e167c1d886bf0e922aac283895c8e930c0449088208d7f21cc3ad888a87630ec44b786a11bf10e9e006822b04520e9c35f873f8a86374c6f246bf845600342248229074e255424e859f0d7e1bac39f818d10961a961bb86e90cf21a2c35246eb91860b3c43f46bf8b3e113c0748a330d7e1bac39fc2cf100222f41808aaa8dd721e442580d50e7d1afe571887e874f1124117c00d045608a460783a7045e0b5440b8762889300341158229025222bc17a8dc307fa0c1c49a886708921afc1808821105235e444c46bf96160b3c24788bc8893169c2cf887310f2123c608886316190e9e45b8817118508be46182d50edd08a6006822b107a08bc44783010b4a150c1d3859b052a233c11489731c6a12343fc4229845600344678229115e2afc166877e874f08ac006883d045e223c18085a50a8622744b98e35091a1a8436686d70dd21ac43448a7b041a155453f422f852621d2115c22b05260a54224822f1a96221a117c50d089208ac14988890b3608bc29f8837050a12d435f8b21089208ac14a88cb0b360a1429f84b5045e0a4c44488370602069426686eb074d1a0e23b88c0889314342244521852a166c0948bcb08e60f6c56e80c10e911126224822f0d0608ac14a82850b36168431988d310820c042d6881912ee11d42468b0d0d7e1b1c15782cd0b121a143c1842f0a412066117822b0b3604a44578aa917951126341822b0526224c1498d5c871b0e3422446838a1a1a0a35fc5a11c7d1a0e58e8ab50d0608a41158295050a166c35f84b50a7e16840d28301099a1b1c23a8818963b08ac149838e956b1a0c114822b0b3634740948aa988e612640658adc8d0708a425a822b052a0a142cd85a1115e2c7c402882b106216c424584070d9219ec341868d156a2aa458e8738963f1684115828505260a5425a82290b3622bc58f853f034a0c0426686c71643366471e4b1f909a21ec2d888830916101c364867b0d061a3455a8b2d0e822c7608b80c116492b76212814d075a0e2a115c50d0456204a555c4070dba368434883071aea118a541c12905e9229658f842e90eb3024114482f82f6322a399c82d165908ae286822a85e70c9464f422b8e6608a411582f3081611d431985a1091a0e3c55581170d7e069418086c70dba1a444178a6e8d7f143c40a438f8a1e2192179c22b08ea115c11486330e6616841798c1f1b862ac408b87ff0b2616d4246838f0d7e1a445548a6f034a0c042c4858d1c2d1afe37786dd060221046fa883e871f1234449887b11221afc59642f3845611d411486330e661684452811705e621d44b388bf105612d414385ad034a0c043638add14f90bce246847510f631cc18382f3041a0e3a452c48d08ea18cc2d082f505f20c1c1068e910dd21bac350838f06022104402882b096a101c477438f9126213425a838e90eb11d422b8633080e21d2417c5891c4d08ae114873304562274441882f1cba2312417c429059a2c72115c2290c661ccc5e6883112ee255c25a8883034a0c04247882f118a307c1068ab10ffe16d44ba855d045637d2417c5ab096a0a1c1bb85a10dd21bac56e86c88e6730241174521957e259a117c50d04530034114897d107a253c4c2847d0a86168c117859b050a0a4c14a888f119e0c042d686a10dd214844b984011cd21a8e5a488268a43233c4c283a7979612241bb422f801a08a44a785a3130a20f42a1897d08fa22744b98401045e223c18086d70d8e39a441386890a4220d447781171b86233a117c48d08fa26143fd88cf15062aaa114c2290c661a8c1178981106e22241d38301052a232c2d68285096a16843998e971d2a29f2399c2951196166c094847306ea37a449b88ab1cc9) (ReplayFast.packedGroup 6 0x1e42716c50112a138ae2a583a89c531e0405c88909c4f16b418482ff18ed387626085349c3709fc1214e17886a2a62654c2c3058e05d465480e699e711cc679846c846b0bf411a4e05835e1342701c09f032537e61a0841e982b0f8c60a4d2f870a34ba6fbc3e307b62e62524c17314912ce66eb81eb1671111e20585b701c2111a6fac01f083d37ce184828f05cd37c61568d3184aa071a431c59310c51b8e26f82550dc515fe1e68d308afb14f42be86b10a4a397c2bf86e48afb1bb4366857d0b8d0b96106811705ca0bdc46f4deb839e0812539c48d14da1a2453985c49bd3168c24286a09bcb1fa43e281a50f7906860cf81a1111d1f9e28b850d0a0e1f9a6f0c1f7006d377e1368568936b03dc07f89b49bbb0f6c1c44b39967209da6ebc1eb005d374e1838d469ba315242a2880e9b9f0f441c54dcd86ea11b26e5c28f05d103ae0bb80ea934f03ec0bd89fb134d372615d832893e7010c02089f2964f055459380d69b8b010c12382270c553706051803c9b63098c0e84da187b20d7a148c2911b2f00741524c8389be320c1a846e1974a0d44005c00500161b826c9c27d0479363e00782029b13156424885c4901b203440f4bfb89162fea6c3c481191531c663885c89b0b073c160479d8f3a1eca6bcc18b1aeb0c6c1944d6d83662dea3cec5150f39359e0c683289ac70bfc3504d618d361ba472c489f8b42227a10dc21b042a00326aec167014e2bf26acc16702592e0e1588b829aa7098c0424d4f878a0cbc1a74b4382c62d0a64dc52f1935353625f85349a97023c0194d4389822eda373c5470dcd34fe0948db09a5b09541884409815a10242174d258a6a08345d64d1b86ea14ca68ac47f1a49342608e8b2c99c30a2417d82e8999302340c28b13962600c2662c4850839330e2cc8591058d32fe106823c994f19e45564c95976e086470f4c5f89e22212570c47518bd03c61588ae081b303c406c4c8780be0eda39fc53f0e7d22ce29f88b2975711fc5d54c858b4a365a641c1ef198518c60138630972f055c5cb40d982aa03625c8c0f5197e0da455086cf00122e4263dc4ab18261722627c5a10d413116140827901092b560d78cd68977120c25d4607814e2c5a20cc47b080202dc20c860715a930561308c4e982314f42a3893e981f090c1208279044530262468acc979b014c6b04bb380fe02042b44baf8a6a34cc27f488d83662232457cce1115e26fa5bacc2d15120eba5b9c341099d2dbe2da81cf1cdd2dae23b8df296bb0b040fd84d116a316642c882c48eeb169c3ba4b258802106a478c46d08e62e3c0b9808491db23b423e848311e12c862da84fa963f1034099496d803a053a43fce3310fe25b258ec3e712c52c2e63089668e2b1c546b44235841e08d2175c20d022e0baa571c4751a112b7656e894b08fe249a56ec47d090624da533c3e708fa299a524c17905e928f651e89f90462292255acb3b16d611c2558c47d09612aae2448c0c88b7164c22d480189f2200454c4aa9881e329a53dc8011d0d27be12d821c935b05bc073497b897e2f9a4b8c2d105ae21324afc9ad01fa03cc4da495982de039206cc0ad01b1255e17d8b5c84cb0994111494d819a1094491c59b0549248616382c302ea039a461c5a51aa51dd62d5877491833a3423948bd85fa2c62457c363138522ae3008472845308a47028946914b021444ec49b024e11ba44cc8e5091e2382449c54f0471223664284d0910f02041ad488584d6074a43fc48f12ad21e602f83b490eb03841604867817e0aa2431c59b058521762a3876d8b4a2eca3b3c7670eda12543b4484b80562d421d3c5a7074d04862468120907711e46d0483380a6052a410c4bf043214d440b8821025234b454b82f690432084414c4bf1aad209e1fc83b89043086425f85390a6a0f741c44819862a2dba40bc053050208fa401c40108ee1a92400c5b309ed1fee16587f9859a1cc2221c44716ea110a3bec12908e51dd62d489648e9320fc0d288908e8f06940d187bc8e7f12d429246eb8412004c10246bf83620a8a115c33b0455105618081a508291a9640186d68d4716ac45285c48cfb19e44f743a78b5616b445f42338b5612542038c450b8908be3728d5084570ce447a42298802101c4a0400d84560034114897d074e08bc115800d045225f411988850cfa2afc16d87748cfb0034115822912fa08cc442822f059e231c60f8ab10ff114861678884845f08ac006822912fa0e9c1158229001a08bc4a48477113a25a2117c22b001a08a44be822f074f0a4c14a8d4d110908be1158229001a25f41178959046622141678e5d118d08ce1158229001a08cc4be422f845608a4006822f12d225f44bd88330a86167c24a8aab06022214119c7fb181e231c16a8774845f0034115822912fa04a44338885059e370c463422984560034114822f08ea11f44b88233129908be006822b045226141d3888d045e0a546eb422f801a08ac11483a7111a08bc4c2852112be2afc3be4521801a08ac114883b074e2234180822f046625c44c2859f09161a8a1d3cd77045d08ce006822b0452261420681291a3a11cc1ed8add019a2234290889c845f00341158229046608bc72e88cc845f00341158229130a25341d3800d045608a44c28867045d08ce006822b045226144a6859f1076257c2478233052a)))) (q (q (q (ReplayFast.packedGroup 6 0x7fc4ea40978026274c0f780a1012e00f42fd81ff15ce33dc4ea41a982c2092c0d4899f011e19ac07c81f313aa2cd432885d3062209dc17182251a66275c021862d077615644f4826b039b13c42b541a984e2027c0868ec9002600f44f381cd0102170c1ad89e909e2081204bc161004e32d406d8cb1139e03bc07b80f90002001c4e8899f1d9200540b3809f13ce004c01e89d303b606a432686510c2a2c5467b89d503fe276473f824b034e089c4eb8d5307760f4c2f7809713c506a607c899f01ee274404f80ef007a076c00989d302ce05840698307039a27640ff89d50582095473f81a905320c442e182e313d204cc14b8b3f1cda103c27341cd84e2170c4f483e1167e02140e6820483930f8404f8ca304ce276c042845f04aa059c4e689cf056607242fd8ae71a1a188e00989d2839332d42148e6c81bb137c26e89df166e27a2001c161004e0acc0018b0915f22c5400381c88007000400180dc83bb010c0cc81dd197a274c0f18013133d176e1fc89e284a305540ab8211939a0aec4ed415380fa01e403d8153133e028c58981e19d72278a0a9c197033613c44ef84d9010e01f41b581f100662e7c2ec85db13c2188c0a9861313b2089c10881a70a3a39fc2bc89e307560e2a0a9c0a913c6054c1df83c313be13c44f44153814a274405489e3010e01f403c84d9008607844ef8c430852054c12889db1d8627342158ed09d870aec0764153804a1b6c32a89cd02a6055c4e789db057630c20f0c0a913c60dcc5f084d90bb22bc40f089d509e23aea0f0c197049e07840e14ebf8142267c05289d10152278c043807b02aa03d475f89d51d860ef41df89e113be074c0ec8da103b60aac214802f15d63a62761c0870142267c05289d11d7e275407a815500fa01ec76189df03a607640ed82ab005e17642f980db08520d7a761c0a513a202844cf80f502aa010c01280a913c6021c1b48b91085600c44f385d90bba195475782531d86276a75fc155049e19aa72cc0ef01ea03944e64dc9885210ac75f4cc98cb617cc65d82ab0576273407c80da997729c453589df09b20dac1a94c598cd627525c9c00703852c4e0508084869b0d344f389e5020e27440ac8af11da60aac0778025010e2c4c4ed82bb13aa079c01b85df0c222e4c32a800303812e4e0ac808700fa01e45aa89e3094e061a589c1590c963b4c15580ef004a021c03c806d09d2276405489e3094e2c4c0c3406d808201b44e78311199223fe171856d826a04b21a6c8ff13ca041c5788369069a278c05489d903e615b419448ff93ce3b4c012808711fe0da44f18099015227445c989d902b227840228c5909d2092476389da972723fc1b2836913ba278c1d583f091ff0384769819113a20564077808700fa01e442588ff13c602a45aa8dc913a923fe25388fe9413021c0184881805a02940878ed301c203bc043807d06b2277c197846a8adb0aac15d8e5913aa28240e344e982ae092c32a446b86d62e4a15fc2bb13b609ac15c82bf1da6037c07782ab07ba021404389e5020e274403b89d70a5e15b44408cbb09d211aa03bc1570086094403b8aef0c9e04d40ae8311139e0b8c096456d8a5e15b2757c04304a22c2260ac3c10786279c4f48c151d5e276276ac35913bd3b4e1dd80e101be0d644ef83cb1da312944f34e598576275406f80ef020e04244e8899f03ce023472c4b558492093c4ec8b5513ad39661eb826d0556021405489d904923964767c4d90ad53b361a88c3509b2137c4f489d503fe2212764c10d1d92277c04f8a8f1d97320c4f14ec9886a114a598c15102aa27340848b309d8f0aec4ea4ec582ee039a761c2bd13d13aa675489cc9d8307c45cf4ebf81da273275ec1fd03a533c62ba89e8998333c44f24c838a363ae25f0c0910065146e75d89e5002a2774195810d1d660efc00989d31cfe07bc64189d503fe33045f0888509b22d341a887c30e5e198c16d851a9d7715c44f44eb98af2276275bc32113b53ace1b483611d66267a75ac1f900690cb61968eb3802a2772632c04318c939660e38af11cb13ac604b825703c60da42bf4dcf93ba0eac6e74ae980062ba2078c0f113993abe5b28ead8af2278a755c43713c93aa608489e49d4f004c0ef89d29d4b170c4ed4ea38ae215cc4f189d904be2d6a750c43b13c93a7e2208e9d8b86279a029c053029d2886060812c887310e44df836914ad10e61b08365138d10c621c84310b3926de4db80f914412c460468b1086bb13c41ae4a179d3a285c1ce89e29d3b0e841ca89e09d3303d406d4e9582d2039a749c32b18693a4605686309d1f03842264e8d82aa036a4fdc30918f526a62a586a0934f27ec4d389a89d0f0db452e496b88fe25aa655c5a1195513d62ca859909e9323e0e7820894a70dac52945e9878a323a08dc40708c5046608c811b0bd139fe4e984cb13b939de0e784fb0b320b0a739c1ab10cd33661a08cd917b51ece3d4847d0f651e9e240847d0f4d30760c680c1183935561a38d549ce30c1424086a09cd713fc54c85329cd305645974b2785622c9a733c4a702b2061a732c26d0a69398673088769cc70f8422f4e61867621b2549c4691525397e0d187869cbb017c3b04e5b8432307a439c2cf10e539662ec802e9ca702ec4364e498f6602ec4a54e458a1a23e271fc741034a1dfa71bc7a90172) (ReplayFast.packedGroup 6 0x19742f9831d034e05d459a89cd13be08ec62089e888d719742f9846b0c5e177432b899f0c2a14bc4ef4615812e09c459a83288a5f069c18e852f09e227a411d86148a5f01fc0ec446b863a11ac274c9df18821932235c4e9133e195c2ee80250cba17cc18e815100fe2cd44ed824b03b213645b389e707962c24002846a89d319742f9831d034e2ce403f809703fa27444e9857313d21b8c4eb8a7113be00ac59a89db16c2089410f852f13c201141e284e8966b05440ba817102f2273461d8ce913cd19762ec86570cba267a371c247044e2d7a32ec1a703fe276404080790af2176a32bc1a716721974677803513a20dac0b489df139a13c411d89e8863b1b8c4cf81a7039e0aac59c865d0bb217cc32b831c8cbb00bc01a809106d6278c54489de863b1b8c15585f30e5a274418e89cd01c6037c32e472d82d2059c4e68af3139d195e0b5817502e2274432b89cc8dc7069c04b81ff1ae9197622989e4834f069c371899f0cba037c03c803c8dc7069c0b489d101fe069c0b489d1011a2ce403f802f0bbe18440e881a702d227440bb89e71672054407180df0e5a123c0c341a7834e197437189e9056a22b2371c9cd16722cdc37180f9133d1b8e4e6809701ee27420d3c9cd133e069c4e686e313c9069e07c89d102d6276c0b689e716722cdc0d346e3933e2ce407a86e3166e27a2371c99f0bce03d459c86e3011a054459a802f000231a259acb35004a2ce40a8808d0dc62bdc56f89cf04b205c44ed4b8581020d6259ccb39002607bc4e941f583ea276230ac9cd02ea05dc30a4b3983f2267a59bc07f03a6317c4ef8b371672267c395c36b0e552d9e0bb817902da273418e89d0967300540098b4d1cfe1cba59bc07f03a2037c4e68b390856279c0bc816d13a22cdc18e4b3980fe074406f89cd0556054406d8aa10bbe2ce44cf836b00692ce603f81d101be2cde15a8d78966b03fc4e88169142f03e44e645e7879a0f3c1e489df13ce385c4f0423b942e05ac4e8823b01ea179c4cf4a178bce285a57cc5d90be62e2250bc99f01f2276c18e89d102da3a7211dc23b0bcf07fc456423b82f2279c1e78171139e30ec0a8807f133e023411d85e68dc70aac32ec07f03a10c764cf81f913b60abc18e89e9133e02340a88af7005e273c2ec81730be6279c74c842908560d744ef46578592273a129c99f03ee276c125808d04a6274c59c8225044e275c5388a6b043e277c26c852f173e278218ec99f011a0c744e781730c2b3a744ed431d815e276c4cf831d13a607c41578af6863b05444cf825305562bb401089dc84a705ec68983288477020403c899f00ce094c12c824d13ae276c4ec8ca302ea05c40bc89d1139a30ec4f380f50476274c0f8802f0bb217cc3678ceb08523b5211dcd13063a08ea2f3c0410bcd054e12989e9048e27640a98ebe88630914218860789b20762218c067086227646898ec113a510c60338b84854f10c44ed860713ae01d4033824501522d3c5ad83d707a2277c4f489e109b60cbc153899f0c2636c40ed8b9e8c270aec4e680f908d50a9e0ff8db1054e0ad2218c24b04b210c2303c24704a610c64ec89e901520f5c5a742b583fe09740e98013002a2d3400a89dd002639fc4e989cd012e27440ff80f703de1cbc08887d106da0d8c4f189df09e22a1427589e9086a10c44f382b51d490a9e0ff801504ba0ae40e9801313a639fc1538b4d03de1f0c3f482db13ca042439744a983da274a22fc0a508bd0d3e75d837317c2176432d83dd07c627844f38d4f085610a44f289cd01020dcc5f085df0c22039c08389d1067f024407f8e668353137c0ca81c503521872134c13f0c0629b43218bad0622096466841a9812e274404a80f702aa262455086110c822bcc0c3818505be12a4181813f0c1615dc2e041058002035a04bc00704d2276c04b89df198207f40d4801513ba39fc1b184d7020a22840e4c2af139906a600a80071982072c04b89df1906278c0ff89d9035227340b486e28353001c66081fd13ba025c4ef832b06c639fc64189e3039617ac4f383cb04d2276c04f842b069e197432b833f0726170c1f983d713d1025e003809713b207fc6604097813e001c04b864d04d6398a04bc09713ce3b244f24097800e09a44ed89cd012e069e2e189e8812f001c62f800704d2276c0ff89d9055e06a2003c9d51982076c30a89e5002a3b244f3800713be072400989d713a639fc0cc8b3f1cda136421d8b03139a186430981a7044e27641588096800f279476489e7002a277430a8cc103b6275426f836306560f2c1a8866315ce2c0c4eb8267000e27340b486071d95001e4ea8cc103b6137c4f2801513ba0d8c1958ec913ce0f2c1a8866315ce198455082b1038a001c5a14615802a1852456c57313b118564f489dd13aa137466081db0ae215cc4f189d90402274c32c86210cca279476489e716ce0f3c4ef836306563b3228dc57113c506a60d489e484d309a40b5861503fe276428d89df1906278c371c6070c9b15cc4f4461584d2074c00a89dd0026274c28d8e7f03de2d344ef83630fa1146e04f816b04d202141e989e309cf0f8475d4097802a004c5a68eb7002a04340098e7f13a607bc4ee80a101a60c1c27389df012e00f421481ff15322a1416083b3142e22b2273c10d002a27741e5832b0a360d8c4f186e31b82)) (q (ReplayFast.packedGroup 6 0x5640d489e684b7275426e8551008a1c1c4f083d909f105c62ba89d903fe27540ed809713a20914130825f04b627a44ed89d709ba055c63283c3079e05c44f141d783ae04b22bac57913c6028c2b9875d13d105c60b889e689cf3a844ef410987ba0422083c9df13aa09240e483bb0aea27a41ee83e313c2279c1b3810709be1b82083c15902c627444e68097020e267c5ac8d4e877b05644e8421182c60594108437b89ce09a219fcc2f13c909a60038027169d01de07f808d05560094003826913b2097403b829b067e27a44f183bf077a0f044f289df13c2279c27884351b410cfe054800707762d3a134c2711ba5075e1718b9a815f27640f980ff04a20aac04980071ba6276c15d89cd005e176418985f3015e035a013c0a513a203fc05489e304d2075c0138eba84ff022c4f342698152278c05289d104a20aac63389d3004a021c00381f106e600dc2ec85df0bba192c3088269139a0aec4ed833f00da27944f3823b166627a476980271d5e0dea134c0870152278c1b98c6713a607c401b85d90be602944e882ab1d7e2bcc4eb89cf04d231ac4ed827f1855184e12881868bff12fc26a45f793ae314c4e740f181e2267a2fac0a907f10fce15d8ea4820f001c214810701cd05d650b809313b207244f18007005a00f45ad89df02ea0dac33285e31d690cae04989d9011a0c9c4e8403d933e024c4ec81c913c6021c041826104ba096c4f489d513ae13740f48b030c42199401e89df02ba0cbc19589e1075727741d583f2807b267c04989d904c227a412f89db011a274401e85f5020f041c4f245f5800e3a7c073403d939a024c4ec825d13aa07a413089e909ba097c4ed81c913c6019407c803d08522a120bac007010e07244f1809313b205d44f48b5b010a277c1e8815d065e2782129c25d03a20aec4e680f904a6277c0e984d9000e0cac2fa89e905362e5404686148beb136400385f50246278a2fac1c9077e184a129c00718be3a8c4f441cd8266273a0aec36b1869048e054817480d3001c03482610bed01a64e8899f13b22cbc4ea806913b6094c15589d1133e2c9c03983bb000e129425181cd0852115c61d89cf1d3217d42fd85ff0ca2174c091815d05c6275c10e822503e62d82129c99f164e03d412941cd877615944f083c5039a277a034c9d1133e2cbc4ea83bb00d215944f083c513be13c45a04069800e0eec252842901ea01a461d86cf1542177c0f9802e965f01a403980750cd52c9e135826d13aa338c4ed4b1781f200da574c3e31a712a4e1ed8a9280172e94005835494e30f8c252472d87a6278a371c31f139d1b564ed8c3d13ad1af64f3843513c919760f48ae90dbd13ae275835a8caf3a8c4ed4615864227422fcc1e71d4e267a2f7c00703ca07a44ec8b13133d15b6237839089e7001c25244eb89d613cc2ce446b9d56279a0f0c0a303c10b7e1b58036856b095c4f4800707ae2d5214dc3c3079a278c5ad89de815f03d40aa8c3b0ada2cba013c1db000e0a6c1418b4e801305842ee802703923abc4eb85d90cb6034c0038001001202bc32a8255049627544ec82b5133e11ac6358c6714d6076c4e9829b05562d3c13480a513a10a6e1f0834f13bd09a62ef86410c221764325816101ea2e1c19f82e105be061c240829b04d111ae26c84f10d7a277a15ac1ff056a36c218ec161004e072407a831d0bb2177432d85f301ae0004004823b13d2317c4ef83bf0d7a3abc26c837b98d6275a18ec1c906e600c211dc3c304b22c220efc1e31a95069e1f0800702130984589410593aa06544ef837b0c3a18845738aa10cca069c08289e708563aa2082c9d513be06541bd861d15422c541e6825701de00a404b89d102e2278c0e489e502122cc44e68b09056204120d3c3cd04ae138c014809713a20d540028009034e279c0b889e3039217bc0d4cb3113c9069e0778ceb1d5105d61308b1682e3028c547416b800e09141268b1313b100f615985f91a61001e29789e3000e0ef44f083c113ce00f44ef8e1713c9001e29789e30392001c4e8816b13b605d44e680f702f2279c25381711876069c59389d482d706a401e89df010205ac4e689e508760d620b5c1a713aa14bc4f181c904aa00f44ef800308522e12003c52f13c607240d389d502a2001c0b4816b133e27346b589da8393024404a831c8353136401e888713bd00f60d389d5035227340ba89db04aa14bc4f1816913a2025401e899f06d20efc0ef84e3039227a20efc1e70b990726040807f1d9d00f60d389d5005214bc4f181a9139a05a44e88095077e05bc4e7804102a205d44ed825516122c5432f89e5021200f4155801501d22774214836116d906a629789e3077e069c4ea802902a207244e88095035210ac4f3817902e6276c4e78c3b04aa0acc0208b090c622c5407780f5133e00f60d389d500f2004c01e89d303b633da0d4c52f13c607244e883bf012a2e444cf81a713aa004c4e981df056206a20e4c52f13c60efc0d389d5000e059c0b6816b133e273c4f389db012210ac36a41a78392069c4e8809702d2285c4cf41a78392069c0bd823b133e07fc07b89cd02ea0ca211dc0ff0393069c32e85f308d627640ff899f04762d9c32b89db13ce177c30881c913a20cfc4f1852f810201e41fc41c982d20724396446b88d6024e049808f063b274404b899e8477) (ReplayFast.packedGroup 6 0x1b601e89df000e03b40738ed3055601b44ea84df0006021c014899f04aa02944e881570152278c1b4865c80db000c05289d102ae00f44ef8029133e02a44f18369000e03b407380ef0556021c012802709b222044f08a09057e17642ee89e90c9601b411d403d800601f41ac4003807a02844ef800313c6025c04980a11da9024e05089df1d4202844ef8093139a058c35e40938126275c00189e3007a001c06e808504ce33c206ec03d0142277c00189e3012f0f8467840938006278c06e80a113be00f404b89d5049200a44cf81e30126319426c8b3f19e103c61b78be08007037405089df007a025c4ea82490052267c0f18093000e0f4c001808504ce275c078810918c903c600180a113be0f4c003808504da03c2001c0a113be0f4c0838002820b05544e84003800627844f480a113be0f4c003810501e230f44eb8523012e27540cc80dd007a0924014899f03c62c0c30c86250cce084c17183f507260df422b811f0399041600189e1008a02844ef83d301ba00f404b89d5049200a44cf81e30126001c0918c65020a1b52091c0a113be04261e9810789b20d6a082c0dd007a025c4ea82490052267c0f18093004a001c36f82ab05662b7c0ca89cc81e3276c1e9800702c205944e689e708821292001c0a113be30b426c89e901e2276c05089df1532037401e8093012e2754124842900063a7c4e640f18142277c1e980dd007a025c4ea8093000e30f44eb8a85185a13640ee89e50876385c4e6816313cd03764f283bb01ba279c1e085da81bb02845a389de8143001c050807301e2037421480e71da603b2050c029133e00f4049809713aa09240f184df0141037608283c50796278406e89e6820b00f404b89d5049200a44cf81e30126002e26f800a81bb03744f183d50052267c0038afd020a0d941d54105807a025c4ea82490052267c0f180930afe27a413384df13ae041458140f1807a025c4ea802901e103761a5803d012e2754014899f03c6001c758810713d2037469389d681bb025c4ea8029133e00f40f18249077e024c1b485cd09b23ac44f4834b020e03744ed826d0212048c5bb89cc8247058c15e89e68213025c4ea8043077e00a44cf8369007a09240f18093160d037604b89d5033200a44cf8369007a025c4ea824903c603740e0810595e217640ef40dd812e0ab44ea40a3867e279a04bc09704d627a42b9803c812f025c4f1803d000e02141eb864c812f15e401ec03d13b1019e1b48be080cb39644e8403d8052267c003803d09b2019c03289d504d2025c4ef84db13d2048c08440978052267c1bd872c80cb00f400384dd09be27a44ef8261160900f6014899f03f201944f48029000e025c05189d509f203745a9808513ae00f412f80431606276c58a89e5168e179c62b89e6814701944f48029133e001c5a783bb0146277c1b5810513c60f441ea82a713c2279c197815d0cca178c0b8816b006a05d40cac0ef01c905c6014899f008a0dac1088b0707e605d2082c1c902d5028e12e80070145025e014899f000e04144ea826904ba025c0b589df16b60dec4f1416b8052267c5cf89e107a204261a789e2820b01944f48029133e001c12b80dd010a00f41ad89df079a028206ec2570052267c00380830776025c05089df01472d6c28d40a186d6173204bc0290656267a032c00704c2019404240678052267c0f481f113aa319c4e94065800e048c4f18029133e0f744f083e113be2d1433285e306e607240fc8032805300a426c80a100c900a6050806713be00a44ea84df00cb01944f48097000e028c4ec857913c60f5c042826d0651028e03389df00ca27a404b89d1000e048c130810913c602144f081c9077e0d9c1f1832f13ce0d44253865f0cea0fbc00a8c46805301944f480291109028605081e080cf01944f481a713b2019c0518eac80cf01944f481a713b20f8404b89d1000e0214122826b04ce09b44ea89d713b607940cc806709b2070c58a862f1a22188a033c06513d2069c4ec8a891d590196014806509b2136c4ef84dd13aa30cc1ad406580ca277c00a89dd06c600a400a801313a639fc0f787d1169a1f4a032c06507a6146a032c06503ea019400380a1169e3a9c4ea4065800e01944ea857313b202845a7406580ca279c75280070ae6276412f8b1280cb025c4e8800700ca055c32b4065915a05ac00380a116a62c4c4eb825f13b60ab4581861d0c9e186433380070c360c444e782e30266115c23489e107920cb436c40298aea276405080290392278c54581db0aea276410089d303fe275400380290392278c09189e909ba196430e864f00ca019c050809701ba2d4c58989d704be276c156861b0622273c171814f025903764ef81db0aea276410089d303fe275400380290392278c09189e909ba1964310866507a20f544f089e718ba1b4c21489cd020a039a014c57513b208044e981ff13aa065405081db012e2744003817116260eec0148071056a095c12a824f13c627a44ed89d7034e04241f180dd13be27844f38367065e129c1a886610cc61a5457381c50556372424b845d0dc500a6003857513b205c458983bb03fe27540ed809713a200a44f48123034e0f8c4f189df13ce0d9c26f81590dc100a6003857513b205c458983bb03fe2754014820113a6076c04b89d109ba196458a825b1612))) (q (q (ReplayFast.packedGroup 6 0xcc2744007800e0002033c00100e6002c4e68003010e00a44cf80a913c601960328c58807b0004039800b139a000c043807d00f600a44cf82ab007a275403380a513a203d42f7861e80cf0004155803d13aa019c1f28003005230540554067801627340018029133e278c04c80a913a21b144ec403d855600cc4ef80730016273400180870052267c01e89d300ca278c04c80a913a2276407a8dd70bb217cc06d842900ce0d744f44067800601944f180a91159019601989df07820f0c4f389e909e20cfa01ec03313be000c01e81fb039e01944e880990782028a032c029015e267a01ec00300f600cc4ef81d309e227a42f389e48067002c4e6800300520efc1e683cb13c60264013c9e900d2279a003c00300f600a44cf81db03a6001c0fb89d8800f000c03d800701520a6c4f189e9077e13c44ef402583b600a44cf802103e6277412989d8800300a44cf8001004a275401381db03e607b44ec89d30063008412989dc804f002c4e68029133e03e400589cd004e04140018099000200cc0188eb8804f00040198027000500ce00180430082275c4e78c5318560c9402940258052267c00589cd01f217e4000800b139a000c0438029133e00944c4803313b201942ec85df0bc200f430885d313a209dc0aa8b11030e152432a8481060a010464040658bf2000c0438029005e267a01ecaf10be6002c4e680030052267c0c78b8316d217da019c00b139a000c0438029133e02944e881550cd500c600589cd000602944e88155004f021c014899f004a2b7a000c00b139a000c0438029133e276c0b0803113b202944e880f5000227540f484fc8003002c4e68029133e000c01889d9014a274407a802713b6021c01986db005e000457c40338052267c68984a88063009c01e800b139a276c0b08029133e009400180870bca009c4ed800b139a00a44cf80010062274c01089dd007a00cc2ec85f301f22e2201ec00300f600a44cf81db03c607444ea40338006021c014899f000e03c4017809900c900c64ed8029133e002c4e680f90052267c000800b139a05840018087055e01b2013c00b139a276c0b08003010e00a44cf82ab007a275403380010062277401089d3004e278c04c80a913a2276407a806c804f01144f080030042274c02089cf00020aac00589cd00fa00a41f2802713b202ac01985d90be632c4214835913be2d0c54989e6806700a44cf81eb0006021c1b9803280db035c5758dd6804f002c4e680030052267c052802713a2073c07a810f03da1bca018c06700020aac00589cd02c2000c0438029133e01b44ec80a9014a278c4e8836f01ea31a4018406d80ce01044e780010556002c4e68161000600a44cf800700da02644e880f501ae2ca42fd81350ca2075a036c2ab00162734014899f00da17cc07c80d680db00a44cf85d903e603c2033c2ab001627340b08003010e00a44cf80250caa2c243068afb00ce002c4e681610006021c014899f004a001c4f18099015227444ec82c9172e273c47f8b1080cf002c4e681610052267c033862d13b1019e0018029133e002c4e682ab014a009c4e881cf063900f600581bf0581002e0018029133e002c05289d101fe00f44ea8029133e079c01e89d500ce2bc403682ab16ae275c001800b00f60a0410e803d13aa01b415580670c96000c00580a513a20b8c18989db02ae34b201ec03d00da038415580670c96000c00580a513a200a44cf8027057609440e789db00ee0b8c188825913d213c40fc872b13bd01de014899f0006002c05289d100da0aec4ed807713ae0a044f7406d80da024c4ea406d800e0394001800b014a00f4014806d00ce196c001800b014a274405489e3007a10a40438029133e0da41df8c5b1a9e0d4c4f489e109b2343c4eb824f1096056413f4093800e0394001807b03a2000c014899f0016009c26c80a913c6029401e842903b6310c036c1150876277a033c003001602944e880a913c600f40438029133e001c2ec806713aa279421d89df06d201b45918e5903b600da036c003001602a44f180a513a200f44f2843713ce129c03389d50c1a021c014899f01fe184a033c5d90052267c0f38003001602944e880a913c600f40438029133e279421d89df06d203fc01b400b807a139c00585d913b201b44ea8249007a10a44f284df086e024c4f3400b93b201b44ea803d085211ac1248029133e078c00183cb00160564033400b8006021c005406d93b2000c0438029133e07cc04b89df00da176401780ff00cf2744033809880db025c4ef8029133e2764003806d01ca0aec4ed824b007a10a40018087004a196c1b589e51666279c1e582111a31025e003806d01ca0ae401e800300fa10fc275406d93b200f407084e9007a03840778003010e01ec014899f00da17640e881db05bd01b632d803d01c227642148029133e01b44f383cb012e093412389e91976275a04bc00300f6181c049c3cb0cb6000c0438029133e00941a9835506d2001404c83bd0ca901b601e8429000601ec014808b01323acc0ec83bf09b20d4a01ec003010e00a44cf800701da039c077803d13be01b44ec81f3005e17641a6800300fa13ca036c03d13be001c07680e71da603bc1558003010e00a44cf80a913c60da403689db057627540f380370bb22bc45ce800300fa01ec2718ecf13d1) (ReplayFast.packedGroup 6 0x1de21c807714a903fe36e8b6b0d2203fc23041f188fe26a20f7c4ab0ffa11820f6cdb3177507ae1f8899883d3123c63d41e785e236aa0f2c48f06122c320b6c11708e502660b6809883c7168c5e341e188f6047435241df880231fc2de846283bb12f45ed41d7860a152436341d1851e2d2a0e6c5b51ced01de03b8a5c839309f46dd41c5817633120e1c0bb090a04ea0e0c5550aae261a0dfc221043a1304041835a835323c41c388a4834f0c14026848714ee08e20ccc5a10b4623e20cac5390a66099c2b5418785120bec1504179880e0e5c1cf8461157a2ab20bac00f021d05c6189829517b105ae184880a82cf103c5e841638066165c5ee41618b4a11f405c81610b4a11f405c8b7882c316345e3415d841e2eb20acc483161903ae21b80ea82ab10340a9c38519e505462ff8019193904c618282ff1015048e2d1871e823f04b4098817308d904264de83991375041e4f58a2a820b155445940ff872a0e6c57a40f5803a00640a640f3808a17a2078c20f00d103b60c88ada81bb072c18c887481b7149c63e82e681671234497400b9a0a002a057c219048102b629f889e81570d0c21240a585222dea050c4850f35024e41b83eb103d02461ed8c4c811b0b0404680930122257c050825d03fe074c2da82c5052a028c098816701d90286049808d0122257c160832902ce028c0978133058a04d40a28c1f0b6a098c6878c6b1aba3af40ed80a113e2289c5148a23049608c402740a181e6287c2b88a1a812302442294097812e27f407e89b2812f03cc07c89aa8123024c5f680ab0122028a049c08d0022024c0a1807501961152049c011011a04bc0988167052a029403a408d811a045c1ba82c1012e04bc098808102ce0a541948bed058a1d9c2da809316ba005c06e801f07120ee41f28e850f3a1da43bb847b0aae08ca04bc08d00220b0409a8143028e0ca412e80cb003e025c0e985b5058a028c03c8081104e0e2204bc5650582073c04b8b750941025e0ed809717de1d9c22789cb14a22e1c51c408d811a02b407680a102ce028c5f640ad858202b419481ff012616d46038130815b059c70140a1815e02343b3811706ea0b0404b8b5101da059c0c7814501460b142da80a103fe072c0fe8d5d010a090c26880dd026600340568383084202cc23289f914c2036c1d0893881db003c0a7408d811a024405640db8d1e036c33887790d6e1d8206ec76f0a021dc206dc68f0ce224e428386b70eed02b60568132812302040b38091026202b614a80a597da114a048c097029e32dc2128454811b029405582ab015e1d9c04880db02a2059c4e58a3314b6287451c80ad011a2bb2048c3bb07ba0f441ec8aa70dea272c5198a5114ca287453080ad02c20964048863081b70b040998295183e0b141318d530b6a074c1418329031e04ba057c173093d029605280ab812e16dc5f68445052a05cc09940a5950e045c1ba82ab014a12841c48ddd154e0eec3a887530dea1d3c3b3847518e62874570823314c2272c519815704b2024474840a5950e0eb40108b5109a2029405582c50b6a368455387570eaa140c3ac40ab852a0c9c0a78130814b0b04105832902ce02842da82c501470a5409940a198d6307c0994099954a129204bc5930b360b12049cc6b183e04c203bc43906de270a03ac9b5136d01ce2058df880e3112c5f1406d860a153c02684871b7901a629e855280cf066c6fd4065841e0a3c18482fd05cd014e1ff833b0906105a01ec179094900de10c853880670e1429c40318f661214240894a80533a5c745894a804f168c40140258b321644161400b99f22452004c5630ad60f7429c400787062e62001c2cf10bd000600482ab004e275400589cd0002000c0038d1313a6054c4eb82831b61001e00482ab004e275459c800b139a00a44cf802513a203d400080750006021c4ec80ab049a091c00389e913ae277c535843109b213bc4f08b950a62373a004cb3900162734014899f004a274407a80010006021c00489d9048e092c00389d713b6277c1b58de10066176458089ce8013009c4ea8001001627340018029133e00244ed803713ae054c4e981fb006100de00489db1672002c4e68029133e00944e880f50006021c0198af7139d002600180a913c62ce400589cd0052267c01289d101ea000403a8071010e09644f4802f0bb20024669403398a6014c6154027804a000412a824f13b6275c01389cf029e314a013c00b139a000400182b513c62ce4014899f004a274407a808716d22a842ef8373006d009600080030052267c05289d90492092c4ea89db004e07ac01289d2804f000400180a513b2092c4ed824713ae09344f4824913aa01d4038800b139a00a44cf800713be009c2ec8cc9085210ac57489e6804f000c04c8029133e02944ec800713be0da400589cd010e2c5a003c0010496276c12389d7049a27a412489d500ea01c400589cd0006021c03e8029133e13c41af80f9085200bc66485d88003002c4e68003010e00a44cf800100e6001c01380650131001e03389d90052267c0f1800713a9009e000802900ce000c055802713c2274401989df001627344cf803d13aa01a42ec85f315e22a64616842909b22e4c36740278016273401483c9078e009a034c9d100162734014899f01ea000c043802e807b019c4ec803d0002)) (q (ReplayFast.packedGroup 6 0x1434168434b8f420c0c43042d1800622841e582cf10be094e14986be820f0cc4066c3eb1741028617f83091812123408e834b0dd1014e02f814a8007014c0018919114e236c2d0854501421e8c17f81071216066436b84811225028600188a711b60c2402980a104a603344a682bf80420aa2129c865059a1d640608abf031a24140a489131636045c3748645163106661848a6d0c862b3424481991b9506ae2468cca8333045c67a40a1914e0bf417d881510ca10c4066875903560b443ea40038142158412985610142000a083c11d08f61592063c20f0209028602985610a1a031a029c0530142236c43282fb114e0c242d689190a8a23f40cc8107121615e43248b191be6045c10681d10b5a24642a281990d422c3437484890b8e302c2378551123e165c29a410785f615d2050c053020e0284129c2cf057d041e27a80a1879e014e0cc80a104a6041c48c88a711b623f42a285ad061215e432480528af31bc42e085c71aa2302c2418551123a247c1aa88f480a70c242d68b191be6045c106805303a311f448940538a8a2c3436b86dd091229b433f8c0d08de302c4828597123e014c01988f4820f094c05081d109f639142d3850d0ac20c2400581990f3e041c24286e90b8e302c2a8856f079a1b5c321832b1be5041e32288f911421e7c58c8df31bd2045c106810702c604220e8c25309f6169c1e5856105aa14340e88dd10612203c3aa818d017e219c0a781490336011c08b8b190c8e192431386f1047215cc2e3425384a615e446d82ff0f4515e6153825384a6236c17e881503a20f2a129c3cb09f60bf40e8850d101d074606481aa8143094c0e888a711b61e8c18482ff0141074612984fb0ac239142868309120e074418b890c8acb1b5c3218b1884a70f2c27d8561061215e447e890b04a6100423b82fd102a15940d5867d0dd115e62d68309033239142be82d50a1a241c2bc84770a922c34246890c8afb0bf416a850d0af31d54739880e8aeb16b42a2830908ee2c3424689128acb302448941d19b46241a050c19911fa246445388db12161e8c050854503a1158627a88a084a7066447e8919114e242c14785ad0802094a2a9c55f0ac20212129c47704a513f62a984fd109d09be0e5826e874306940c34395850609ec04240c785a61f4416a8755018e10e21c8ce0f072104262a2853d122d041e2a3854511e503e608380f9021226941ca83a11345154e17d8301100d14ee48c84c989921d52298c3751731039644380e48a47005410344fb89f6236a102c2051626081a1a9c59706a5132616d885e8137026c03044c591ea08ac291891288b704b4238425388b6131426482528a4f12cc667452387d6295a28dc2db059e1d12233c05f190e05341ba84668a0713045d740a188ee028227ec2fd05f61fba0f7c6d70dba2dac344869f066207ba27dc50d11ad13e602f824089eb143445340a9815236a2279c4ff094214ca278c551180513be10c8e1f006d13ae1a18c9c89d3006c00b842489cf006c00c85fe85df34fc3be42bd857a0bbc5ee44e387c62cf215ec385006614dc26082bc89bf2f446978597070a00cc6298470845723f4115891889bb112c5fc44db86ea1ada263c65306fd12a63f482db0f85042608489a0893f0c9c087449787fe078a235c609028111a6066842488cb115c1c44463819a109a230c5431921116e2638c6c83bf11dc0ef4447999e165c5e84441831e20ca21fc01f0d2d0bc62ce82f1043910e60d882a883cb16c40f2443785fa0bfc3c444318d96166c063842b8552008421244178642043a1fac5990b2a13ec43484f484cf14cc29c826704390fce1ba8a6887df0fb41f588d482eb30c40ba43e7868233921ecc11d0ed90f5628788da879f217c16788a0879b391c6cd43cb8796143467f43cb99fa33fc28887d4879325cc246897c878f0134000436386c63a1a1e2c04115fd0efe08e8c72877b15542be43bb8b42168c4a743ab89060cec71543a592fa26146508972820f27ac08389ed074228ba1cfc4bf07370c440ca4399806e0f745db43979112061c472437d85fe0bec3c8437b802a082a1b7c4531c310dae10c823e835706ac154431d863a2a521b4c38708e211cc54b85970a750d961da801b075d0d7e1af893b0a9e20f21afc54d0a96207a1aec633107a150c4c24355870a2e621a9c35909fd0d3e6fc859717b50d362a8826c8697191434582e90b1a29ba19fc0c500e10cb629e87f08657083470e431d98c63352188c56117310b7e16f8e37016e02d443b42df8eca1c9405d874085932394240879885870d0c41342bf8a1a0e3a09ccde90d36168c19a83e7024612c409c83a8857711f43c642b9822e122458c8b2b15990ad621b8b8b18190a9e286851511ae0bfc3cf429b880e1254216429186122c6a140c309159909fe2cc853283870c0c0e1426d8b56379a135c53d15ad08d62a1823484d3165c22d421186020842100c48504010986225844684bf0f7464d425b807e27ca12bc16f026509562d18a6684a7168c2c74251881e23c2127c53f119109362a58822848f12041d242458a961aaa11dc4851a7908c62d288ee8427169456942118a9a347a100c303177107fe23f8bc483fb0b3c3fd41fb88ee20d20fcc0d1003e30120fbc18b065106fe10e81bf010629ec1ad41f586c63a4a0f9c5931a2d) (ReplayFast.packedGroup 6 0x352089c305009a224a072c7b712e6239c20c894e80eb0fc41a4807481ab165c2c8831d01ca110a03ac35906e1004e03a801301a901d6064807481ab0354211844c81ab0afc06a85e300e9035603a811306b203545688acb0005035603a846302260d6427a82d106e6131c4828913114e23f41ff848f01aa15c4351411380ea14bc2628ad1031a044a262c07508c6131445783e5098e13d627a83ca898f0b441b989051226229c47e83ff08fa123c42d44c587e22a641e983b700aa0fe21b8c2d107e213121acc35906da0dc44e3445191ea0fac4894207898e17c203ac0750cb2114403a8021019e081a228c075084710c422942079246108a0d9c1b3001507660ec820686e70b443ac4009801214d21acca5706e626fa158c35905620ab45144359944a28fa074c0e90651078617f81e080eb097403a408f80f6023a074c64b0a5e1b0c1fc408f80fe064a017c08f049209dc31785dd005d01d61ac82a316f62a7c15485990cba1144074801f0022134c03a465d86b23152074c0a501d118ce32a875886b306f40d883ca80ef0f4c2fa40758006195403a8aa50c660d6403b42bf803e0afa32dc961092a25ca32cc0cf055117ee2fd86be8caf0044009c01305511956287877e8ca31dac4ad817f0f55193e10788248c9b2ecc538464b81062c3a319caa51af518c61a38e828c5b33641a080191b3918962e086491179119e66e8ced0162119a311c44b16fd17de2fb88a908ee25a2310c96908f61ec230fc1bd1bc5186e20688ab19e918661068df28b3f2b540d7823d048629ac6c7431d897a0c7214dc5ab05350eee2cf83ba8233010408c41bf9a6606fa0bcc47902f103ce01580f2816711d405942e5860e0b9212ac33504a906a620781a8849b120c12642478a9e091a2f1c1bd0bc5185622a84428c27015c70d44fb84ea0e2c040812d09f5093e2aa824e8c2311d424087ac8bf7166c2fd460d916e11f44634607819e10e22fdc0cf015517e6704847d0d0517de45489488ad306bc13e820a89db13b42b444678662119a290c87308fa14822f7c57b060e39f20f0c407092a07822f4c0b117ed15a61eb85688a1b2554286416f82de051c08745e782561794238859b1491179609584728bc7032415445a78b4e214c17e87f28b7b16f445a84810f2515e619d8ba0879f1e9c1e7894884bb141c28a857904ba002c06b88a305a622343e94575868215d22bbc577047909762bc825d0a2a0b3c06b85790a0e228a2f0c117027d176e25e8b7282eb2afc060818d029e05d40a445d994a626e22e9c5d3059e0b5439345d38f7e0b6c394451781ae145c16787c68aff034400045798ba615e42bf4561890a15822e9ccd70afd16f624287948b4f0bec18088088aff035c28a82d083a731ac0e944fd803225b227bc4bd1cdd133e25e84ce85770aec3c5848110e109762838e7a8213120427b40d781ae04241a3825d021206d426b4417822e05721a5c47f0dca09b206bc10904ba035c2bf85070a2a16f206bc2db01ae1454283857f11f5035e06b82fb06021454283829904ba042420b8d01069620442e988d8882f16d40e78ad50ffe13f206bc25d01ae16e408440d78afe105c28385a70a2a0aac481891b0a7a035c48745d3862609f46b345cd80be35c220bc10904ba164c20b85150a0e097408485bd9ada218220bc2db021209742c98515082e336a2dcc1b51769105e12e8109036a097408484d101c22d4426b8039003e105c1054593836a335a12ec57f0b25074e0e9825d047913b603d84ec8b27145468144cf868e133a2c7c51511d9163625e81bb09a115fe084857d99ae15e625e8be48aeb15d426785971c15037e18d80de8aef006411f4575868e135a2b7c013002a135a1f3c0c507cd159622580728ac30c0c05d81e282770c1409d41f983f22fe2286ce2112d113ee67a83db04e910b60c48127193d1026207889c843b087429b4275881a33ca03cc07904e907d665386e881af11f4247859f0dae1b745868c8b14da1a0433f815704da305c1ff8aad081210b421780d7154607d206fc0df05811326252817308e512a6064814e884337d421042bb890a0aea084c50d02110efe14a83131b06370a0d3c54f034d0b16141832884d311ec1df41098ac2042413480c9159d09a61348515099109a61e582c50212002c0c68515039e12a42dc84fb120209a442f82fb09ed09a623f847508fa23cc48388f904d2030405544f7891e167c27b44a981c202f401c810e858b145c08482950626370c66f81170aca1f9c3ef85b508ea16e425482c50e5e034c070848d0ba21f6a2b2cdc3022e0c4c66f82950a0e36fc445896f08ea12342d3850705b635843bd868b17b22cb44ae453b8a8e25aa084c1090a76145c3f185071b7e25e229dc1090a2e141c29d87851b7e1ed229dc109054e14ec54f801d159114ee2dc84810a2e0a542cf84a918361cbc181831317b21f6c24784f79ac2159435042a79b7e002a084c3cb0a2a1e7c00581cf0a2a16e427b859f0ac2245c08482a709f612042b786a112021ba460584f5060e21d429d44f78796002c28a84c109ea217c16d8755007213da2b7c4810b72167c2478d611ac615962bb856f121113de2da81cf191e13dc13d82830abe159418d80848acb0824160828301be02122b0c515121913d60d88b7a879f1e9c24287b085a3))))) (q (q (q (ReplayFast.packedGroup 6 0x2c6c69a83ff091e16ac659842e8b2b14d401844d38a1e23f2226c0d7018b0fc41a4844d018907d60fa826c899b15142d08c18837f06b432e41498aae0d2a086c5a10d9a1b1c35485fd0a02254414f8890818b07640de8a56805f089407781db0b6a073c08a83f1037a00ec4e48a41005e291a03bc5010f71008e06284cd01ae03bc0ed82ab05c218f45788149098601dc13e80231af2076c15583f1037a002c26c81cf1b7e03b4096861b093a21fc5208a470492071a03bc0d7098613340a4810d001601c426183f51b7e01dc33a8e3110fe16840e780710156218c2ca83070b0e16ac0df44cd8986002c03884c116dd04360a483f101ae130c0de84cd001603bc0ed82ab05c218f457884d9039e36fc06f810d10fe12745208df116ae29345598a44899b130c26e800b039e36fc06f84d2859312d40d285bb081a33cc16483750512083c2668d5e80672f44667803317ba01e40b98d2889bf103405f416f80b239020a4c0c1031a0524720800f02de130c00d84df054e2c7a355c8e511120a2417446a597a20e141b345958b36376c48842a985b60aa2088c0fb17f9042e05e80e1031a165408581108a6b063429a46a389c600321abc5550fe1008e0d68039004509860e78da481db0374070844b04c203b41ab808484cb36fc132869786523a546c24695839e1a3e0d68da48d0716d42608ca90b36108208ac55308d1007600e81148cfb11a42a981ad0c2519d620680c50155008e02e80c50686008a335c01f18410d9e1b3853289c72f7c2cb84e28ccf21f443788708bcf017c6c6838312d90c7e02f814b04fa0c7c2f3445189821142332c409195e0e521c1c18f0312017c13e8d8d1926085c04283830042321a2f3c27d06510c7e18f8c9288a3154c2284535817a3082228c5350a66086c22844e3870a333c69781290bce138a093c385199e049c2a98194824f0e1409384708cc70bec35045138a26130c168466182f6011c09e44eb823a07ea04ec40d17a21984547809d09d519861a183fa8cbb017412146598aa22e6232bc385006e13bc2cb82bc8cab0dd464b464f8676106a325c5511c3918b602682108c4b0b6c3af46218aa614d230fcec51b09185600885d3802a2fda2bcc7cb1bd90b766a485d305ba1cea26fcabf1c7104262d58108878b151c7284139890604e21d5c5a30af10e7e2d183aa82df05140b742bd857a137a0adc15b0789020e041839e83d316ac0f4436980fa0da2057c059015d0dc610c84c706e22fdc30a85991b5a2f5a30ac03707320e22308c37503fd181e1ee8da686a701f461c83528bf702f43ad45e38aa2346a2eec3470bfd16c66028bf7018a114a2cfc5971781134e20684d28b2b063408ac1151d1e043a086c40b089616dc070886a8217042c0864571831235d22b6c27d0b3d13d61988b4c835310245e680b30352311410b823c89a704b405f445b870a333c01b819507c6020422d44c7803602ba243c4871b8d1316493804d104912a63b983790ec1127e2258bea88d313047354463927625cc1bc898488a30e0c04244458a221f5a0bcc1790955110e6d88e1c887308341ba8b62886f165c299443597e618b2215c82b009a24b2211c5490a8e207a20cc6110c410fe63dd848113010fd629e8d3a87d3254c24287ba87a71e24240883687671edc240897c84571ee4243893c83b3076411543738b422a72152c2a513090dc600b80ae86cf0f8c0ca4163841a045c0b143638e4a12043bc435b995e0e140ca4335890637f2127c24f123d0c762aa8782857f15242a2883c855315242a2873681d725640758cf4854b239c107883c8547254c32788de85271b340918c6d0d52104a086c00f021a053a0f1c36314ae0d9c52a41d983b2078c4a7425398920f320f1c335067224ea0ecc3370672249a0dfc8e1161620aa0dec3e908a106de2a38545127506ce4bf848f12c906c628a86548317381c0f141319302123c4b340e990820c143dd40d5905620dc40285b103d102fe460846e81670e1c5c740a5864e052a03ac0b312e5004e32b80a50026178c03a401380ea035403a8013031a02fc73a886680270a4c2ca859b00ea004c129861500060afc18e83d307f235ec04e84a881ab032415240c385fa189203ac0a500e901de21b81310f3101d606a825300ea01dc6168a8901860aa415f8019076501de03a807701aa094c009835703620aa456482a50b36166415f81bd036e006400180e906ae0ecc1ac8455087610d4087818b1ab206442b68553037e14d20d8c0d500ee094c00e801306ae2a7c0d880e99af603a203bc0d504a601dc0d982a915920afc0de800306b20dcc22a41b384a603540d980c3803a004c151859b0b2a030c0ec41b381aa094c00983570bea00740d8ca9f057e135c1b840d581aa01d430f83ca81ab06c40d980d5041506c60d8835b1b2e0fd40d8c2530362004c2d982a90546166c061861484a701d430f825307950d6e1fa82a284a717ec03ac0a500e9076622a8c6306b6365422240d584f6076203ac25301aa01d413d81b303b1094e03a83f10c0e06c412982a9003e2d341b8c0c306e2000a1b9c0130876127a06ac0750872033e00e820a80eb01d415481bd079501d60618013019e115400f8075003a0352067c0cf0026102c215431d863a0dc622a835883db10d40f6431d881611a206ac4d3169a) (q (ReplayFast.packedGroup 6 0x884506407f804a008c06b84c3011e01fc36180aa80ff009401180d7098601fc055c45503b20d240de83f114ad01fe047814f004a01fc06b80230026168426185e7057e1b7434f80b30156033c3b289470222252a067c5011c5102ce6df84c101660c6c0998ab70aa618840038c3c816736fc0e785b71b0a038c12b81ed0c2e03d410140ab829e009404780d70026179c26182bf014738b42ca85a10d8e2ae436e867f021a132c6bf408f80fe009401180d7011e130c153801305be103c06881530145023e01280130046034403f814f01ae0b7c04780a388aa027e0de83f11435023e00982df0b6e0efc068808f19f2073c22a8a0301461a3c01ac5a109860afc363812315720ce401a408f80260b7c068809f039e115434785b7077e35645008041039e281c5528d7b14361364047817b0026076c2d084c3057e1b1c55c80a71916057c1e080ab1b0a2a4422f820881570aac18d8321032628440438ce6813f2a94047801305be16dc1df856b037e168426182bf1c5a087436e86c706ea16543488ab9014e35a43b98831034a058203fc0d7004a130c062809f0d8601fa04fc0d700460094227801305be034404f8a03014619440a78545092d028e3b2894b02fe1ea204fc023154a023c01280d700fe130c04c80c5088e0c9c19286970ad501fe0128023089e053c06b85a1098601fc24e887f013e28e417482290bce0afc36e867f0d0e1a440518765128203dc2d5842e8147077c0c580fb0ee5027e03f887f0b42130c174817b07060afc19383250d2e033a03fc44f0026034416f849d10fe2872012c14f01ae01fc0128c1f1b7e08340e080ad130e141448f402580fe008c06b802519f2027c2ef80a308160d0c05580171b39028e0e78caf1c1e028c18c831b0409028e0098d85056a07e204fccf9013e073c059840b0842028c21280110646323a059c0210a45028e6c2843b0399027e27d82e8804b008c1e9802519f102360a2823e804b008c06b802506363614071842d05d1009603f80d700460094174840b039e16d404682c70146032a046c40b04ae032a012c4c3004a073c0f98427059101fe01180b300fe023404f8cf8819f1a8464586e91ade25fa053c889106e06941cb409f863602040e78d8510c6038c34b83430156005c2fa83b8811b023467c83230b6a073c2608ca90b3602ac00880ce811b33e42da81cf1b0a039c0f683290686023c55281931746029c1dc407f8166008c06b826f013e020418d807f1b8636fc6c08b51011a065203fc12f0636020403f856b041609f46ba816916a20e24299420b810201fc2b58389043904be18d8d8501c60ba204fc26f0166027c0978dc2813f09bc01180d7013e33e4174840b0d2a130415b85b70416099c68584a117dd027e06b8023016609bc1748cf90b6e073c0f683290326027c104426f804602cc261800b081a073c6df868319e6383c1c3861504060e5418d836f056a3612059c0d70046053c137831b062602cc67c84098b6a073c2608ca90266166c065c0cb087e1092174c49d10fe0fc40de845314c109be1378cf9039e218c6cc426f816633e42da81cf1b7e361412b826f0312327a137c4c101ce07b4194818f0aa613ca105c4c104ce128428141ed89820a0c1ca8553128902ce2068d9903da168426185450dae190c005831b060e0ec42da81cf098232a414280b30026137c0f981170aa21aac17488e1069623720f6c42d0986002c05982c8829f008c06b865d03da2b7401886c5006200a41d88add082a32bc33284090c3e09bc18c8085031e01540a7896d0022082a137c3290ac6063c110826f0109187e0e786650dd5105601880290762004c27f8e2d08fa22244c088e5106e256c1448775082913fe0e782c90636109c0f9c1cf0c3e16d40f984fe8c3f165c66189ad017d07ce54c868103e5109e6ef83e307ba07ce23680e703e50b260e78d850c3e218c4d6846e83db197401180d703da0b2421346c584fa181e0d68c00884f38c41e9c3d3081636621e9c453084d0b2632e81ed0046004c13085d3059206fe13e81be859316dc06b8e1507f2376416483d28ba7114c0fc4261881a36620f6c02301ae384c71e84c306de00960f6802484a3098400541ed881a07b421040259c1e002c0e785d3039e1024141827b06460e5412880250c0d197606b865d00522b7401886c38bce1afe1d886bd870a016c1338c9d076a165c3358b6517a1197606b80230cb91ade4bf847f12790dee0658e0f06f62fda32ec65d19f11a061ef84a48cbb073c2da84c11952166c6df85df0cba36640aa8e308cbb38f47098409016702cc1ca865c84c3383c130465d839e383c2e9c0cb0ba6080a2efc1cf0b6a114c2ef44278686032c213461b911211f443b45df8842166c49045958a022242011c595004501de181807686fb0df442a83030f31165667c80d71b7e004c1ea82fb071d134e26987f705fa2152269c30105f6202a01ac86511b620543d181a50176061a011ccf909a6035c0b880e1085203bc0ed82ab05c219042ef863d15e217cc01180130b42073c6c283070b2a151436b86430a1e219446d8ce112ae32d45ab8035007226c206cc34907e207640de8a2d0246036455845958b2a2b72269c0d701de076c15582e10c7a17cc01184c3018a134c2ca85a10a8a1b5c3638a6d0d0217f42878913120a) (ReplayFast.packedGroup 6 0x73c33e40878046027c04380591ae1027e011800104fa027c0058697060e035c49d897d12c206f423f81e8813f008c13e80871926179c132800a810f021c06f844f01a2097416f809e81bf021c12e85d305d1021e06f802304fa0894043810b9ae2003c2b4408781a2113c0ed800105561e3c0058a1109b2073c34b8a07063609240e38b150c5e09dc5af8087135d037e06f80230d2a002a030c0610e71023e48e896512a212ec49e40618ec2034416f8061078e1c92016c5490fed008e06b808f004605243ea802d02e2236c40a88650602067c2d2800112321524085827314f2083c4bd891e8293035c047881510ca0c0401187d5033e169448280011232244c139854902161a8453c86cd0dd208343138c1f11b608d448f834d1a99042e04780011232244c23e847f11fa15d447a402381ae023c489808f10ca023c0a78023011e20540a4814f0b6e24742dc891f0216376446d410b896e16a42ab83010a92169414480f1041e0bb435a86b118f2045c55c86ed02162aac2e240ed902a152407689048293023c432815d011e169440a890500461524180891d01db30640a4847508fa23d448580ed11f90576047814f800224620a1c4bf0011037e22980de826712dc63c412f817619da071c0e306b904462a78b1c81db0d042d840d9880207ba053c4bf16e5023e28c808f014e035c3f240a781ae023c000897d004614244bf408f80020364076847501ae1fa4053808f0c621f82076c0d701b21f143de8549060216941f689630fba170432480010fd214243f584bd01da1f6457a8489091a1f842078aa9052a1f3c08887d71b9a0952088c40f17a2303420b87ec81db00043f48509099e1faa06cc0d901da035c23e848108ea008c28489750f7218c44a8410b88fe11d401487af12662fc41a0859f01621354712819b030e238a07dc40d068238e2076c0d9004603b474040238b6a12f46f781cf16420f8407d8395004613da07dc1b51bd503b606b80ed01b20fb407d85491252108c41f84bf06b620c4246810c81f7036407683ed0216122407d848d0a1232944ba40fb8912123407d84d300fe0c041d8883081f716941f686c7187e170455c86490a1220fc3c0897502fe03ec20787b908da0ec461688e9181a32640c38117033605742ee8986821716940868af5060220fa076c0d707da03b42a4810a81db16941f6810b060203b2085c83f022220aa076caf50a1206ca06fc1b5069d036600080d901ae223a06cc00101be036423a848108fa11fc09981cf004604bc076810a825f00040a1812f05b61c8c3b782610ec504ce06f800102662714085c10b079d04ce23f847d090200040a1812f05b6141c3bd412f800238d44a782610f6d036606f8429190a00040058dbf039e169c011812f01de0384492887501da29d4142830700020aac06c80d7057d03661f685150dba2bd441e88e705c2253c34f8489091a318431e8973130a17cc5e880d8825f0fb409785150dba1b342e087190efe239c34f85d50c76192425584b109121234249849101f6060c4b98187181a045c3b68ce11b8a395a097c2a9057d037e000812f026611f400580df01ae253a06fc1cf01be36fc0a784df144204b45fb801b1c81053e20c8535126104ce64283ed0266053c6df85a702be15244b1415f81ae20f20a7c13307da053c2a4830112c5053e0888838825f0004097847f0016050c2ef88a9079e1afc27f41438c4a24ea097c001190a0fb40058dbf0b4e04bc2a48af5091e04ce28a8960825f1cdc16d883c823b12fc6674111891e04362558c131add04061ba84f08003000426183ca81ef14443c340e78b4207c2071c2890b56120408e8407046634242a8868d0d2619ec32484b31a49034e3dd80bb12a5033e4a880bb0f7102ce2a28c4e814f1f9424087868147254c23e8980811f1f9423e87d880ff341c71d407781761f62027c82501761e2201acccd10f20cc41ba8714805b219416b8758804b34d45628ad880470c6c07182c08003004c06b838f0046009401680d705f6000418983d480030c0c14e82fb04fa08940ed80d706520f546e18dbf0382158c03b8143028a284c50a80010496013a016c01301ae0e3c01280d71cb6008c17d83d4804b008c00980d709a636fc2ca80d70602140441f4023805a01fc012814f0046035c261803504fa0fd40478dbf0146066c05380b30b421b1c353841300260a4c19a86071cc202e43b040b389860fd42d086d70d5e1b1c35386dd0d3e1d944a589530aaa03ec25a8c490a4a12c45fe8d730679029e0cd85a10d8e2ae400980a70b421b1c55c86dd0cfe004c0918d7f0c0e3982053c877030e237a051c27d180202aa047c07f01ae053c26183f5004a008c0478013019e38b2047c013014500d6016807f004a053c011801301ae16842618935001a1b5c3578cf9006a023c05380b90fe2215406387f6814f1e0c3a680c70e71023e151810512a500d600684c3126a16843638ab90dba19fc00980a7006a34d426180ab083a337419c890b0c3e241201ac87711be0e84412402d804a004c01180d100fe053c06b85a109860fd416f8035044a09f436e85d719f21154647802d039e13640ed82ab140e284412481c70c3a2c54320862f05c22d7c0808a0301a60c946c2403580fe00940a7802301ae33e46df801308aa0b7c06880350546))) (q (q (ReplayFast.packedGroup 6 0x66c0d1823d04fa1faa0e5c48112fd05160bd85a5022e011c0a287b90606120469141c7802622420dfc2cd0f0106b62d2866283431e5c05d88ba832b123c6cf826c830f0b64423416d85960b4c43d41698fba0b3c3e0415f809e1fda076c18f0109039e1b3846c80ff379403f81a10e8e1fda03fc7e9034220f2025c07f1a0e1e42001c25d0026061c0af80010006065402580ed11ea061c2d283011226039c194816182f614ea073c1870602169407688f50a8e244c23f86cd0baa06f4138857b0aa2000c00081690aaa12f448f8bd3176a344c400404b8006004c0c3815f0096042c40a404b81da23d4489847f060e000c2a381870002229c2d283010b5a31dc2be8168800703b447a81870002229c143801302be062c2d28003123216b40b681ad102a012c1838913034a151c2d283eb08fe06ac3638b0d12162ae4244848f0542058405884dd189623f41d587a2809724640c385a50316004c0af80ed0002000c45385ad02da06b440a81a511ea151c14383f1122606f423f86cd01ce1b1c35486e915720a8405881bf0096247c1298c510662076424f8160837f28ec0d580211216292c70781d88097069400088a70a02247418685ad0a8e0a1c3858709031603bc2d283eb08fe1b3407386c70c4e17543748ab91b120a8405881bf041a071c13881a70af608e42e1804b15de2b0a0e3c4c1065207dc0c88620837f18b410887a3008e38020d6c8f50a8e09f4489847f0d9a1ac42bb820d043206fa0b6c001114e16b4009815f03160c0c18087a3102a063413e8329060e05b40d6823c82db083410c824e81db004c0c3815f0316000407682d102da0c0c18087a3102a064e0c6831e82db061c00080ed05a2229c14389190a8a000c009815f031616940b688fd1226064c36686c70dba1a843588ab90d221ba40e382a1016201c40b08c5104da247c2a8809d121605a41f98b98838f066c0d2881504fa08f44ff820d037f041448f4193890211d43d1890b031a0304663416d8002229c14385450b4a074436686c70d522ae42fe816d0542132c14f416d831602ec29a87a281db09740c98013030e057c0c585a511fa05b42e688150a920c040e886a10dd203b40df81c681db244c07681c78b262472076c5cd1ade03b42468665121506fe0c6832912260c1c23e822e82db0004009818702be05b40cac56d102905b60c988fd0f4612140c380bb0606000445382870b4a075c55c82a10336335c48e816d176a247a0b6c287060602ec2d2848503ae2ae415085490d9a1ac423080691a6e0ff4200822d06ea242c0b6823a8327061c1f3818b8002146c00088a7059a1d620c3c01304ba21920c1c42f055e2c6a0b7c407092a2df20b5c4c70bfd05a62ab891c80cb01941848d4082c3004c42c800111360b3c482415f8a2e000445387d5059621920aec7cd0ff21f120acc86d059622c20a9c16b10090546184874c829f0c240f441498042006c607412f917611f446540dd81ba05441a088bb066204742a884bf002621340a7879702920c0c05d812f0245053e00988bb1196138c23e81f5029e22fc35285b3052e16720a7c40d081e22ec45f848f04da07d437783310d3e2ef41fd41498902232a097c5470a92151445888051052233a096cbd70b3200da08ac5a302b103962d283030d99038608e88d281bf0694009884c81bb229c28788ce81af0fac4b140b58e72083c3a6402f9c7e1ce2011c46307490006009802f0002163401140ab897a355a04fca9b030d0006011802f000206ec26b8bb509a2074c00d85910ffe303a043c1bb1bc501d60dd834500ba17fc6074057897e355201dc48d158e3372017c0010795002e01d8bfc8003035c011800b000207246b8802f01ba05c42738222805f00bc6b883f1037a01640d78da50396015c16f845501a2286a02bcd71039206bc2db85dd04460d1c1df801717ed00ee5628cdc8003002c21481db00020aac01d897d036e223c49d83eb00ae01d43db80ab01de03840c682e107e207641a4863d145a28d42f98e8c80eb253c4be83030272246202bc001007625f449d83eb08fe008c0db800b067e015c03a8985125609444b940759cb609f42b88001067e2464284898306f6102202bcc85111e1edc18186dd0d3e1dfc0bf84b080770004011827d001632144be888f007601d46bc80dd02e214d4473894f0f6e04bc4b98caf010a015c61b86130446008464e40758002008c0058c8512fa223c01d894f04fa1dfc043805f1802179c0cd896d07ea26140bd81610aaa0bec4738dbf076236bc03a4087800225f401d877f129e11f413e87b70606021c1fa89850ac205842aa8589033632fc63c4087800225f43bf87b702fe396c072840f02a500ee19f8001123209f43bf803b0c0e1eda01dc3ed09020c0c0bf80b51ae612c41fa869b1cb6181431a88e70282061c0238d90805f01746b8400b8046042c005401d8a7a1a82005c00b003a1132005c023010e05bc043802304fa35e4000801d190a002c6df812d09be127428680df01ae00ba00ec0870a6a008c043827d1af2321404f801d001636fc06f8dbf0b6a073c09680bf14ea218c1a9831916ee0e0455a8364803b09f46bc800b0b6a073c08a8613032200ec00e409f8046021c642809f001636fc33a80df8002035c4b087b711ce0fd40f08972813f09f46bc800b0b6a) (ReplayFast.packedGroup 6 0x33a04fc5550b7616fc17380db0c92160c0814091805200c4010822515ba1a8c04880bf0042028c10785bf018e1aec3248df3013d031e05180bf018e0082052c309013f00040974091806200a456e8021044a1a8c35e408f80020372014c0130cce00a416780010bf1008600080e7011e00c404f8091070a21e402b83d700be327408e8021070a0e6c43c805f18022f3405285ed024d0476296802109f1015e02f8c9d070a333c29b8597042e2f7402b80210485027e073808f010e00a428985f6812316fc08e8513025e16b4051809f017e0c24048811716321924081c6f11815027e0188129012304bc01880e7011e017c2df8053088205340c680b10206051404882791926300410682150336032405f861b013e37ca048c0910bd621e208ec0e7011e021c08e860c828b00c40c4818f01ce023c2388c0d0702113c1938325010a0ac41318c928287324c1938052823b039c0478087019e004c290408f84ba023a08ac11d0aa2020a073c58f15b9033e4a7847d12f902fe46f847d11c9023e412847d106d020e2d685bf0612171c37486451be6058c58c4031806200042de8013059e0aea040c1b51bc5015e43c85ed08d9002602b83f1011e020c00480bf00ae0f9400988910f720c0c2d2800111a20b2c3f5827d065225fc0bd81cb187d015e02b88e9011e045410a80e70106002404080cf0f7200044688013112216944bf8481060602fc16687810dae29b419481f7032202140e085ad0b8a06cc2468caf12e904560738013112225fc04080bf011e020c02b88e905ee08fc0a2832881cf023c00088d10026224413e81be819f2ec410c8c9509de0bdc1ee8a8d03cd02fe04785450a7a260c414898681030204004822b127a151c00988910b4a1ee418186d714da1b342ea897f07d6023c02b88e9010602fc4c382250002234438e87070382158c2d68c0b1b1215ec51b830d061e0604165862a817f086464a84ef07ba023654685768103002400988910f720c0c49e85a502c225fa004c08300ae23a40478009042a09e417b808d0106023c004827906510026041805711d2023c48e80090102049417b897f0a5e08641f68567011e015c4748083024a0bdc10c800114d625fc17a859b11a207045218a4f056628c40bb8bcb14c612344ba40098106015c474808f017e261c5d882190b32002205fc91d019e020c02b88e9011e25fc6508975150604a42cd8441017e2f2c24c8084819f020c02b88e9011e0dd427782ef130e25d41bc893d011e341428c85cd0fd5020e02b88e9011e00044688307062a16b467c89830106261c60586e90d66033c106826b0966247428c8e050fd5033e04781c90fd6146448e40838432050a005c17f0015015e067808300ae1ee40e582ff000223442d68309022a039c63b85c10aa2192430c8d4c822b015c3dc808f019e0004468853d0a8e261c49e84bf08b607344ba40838b4a071a02bc1c7011e033c041895100ae261c04189510002234417d85a50a7a039c35b897f04c211d44ba408385f6169400088d112fe11f404181d1130d020e067808f03da25d400088d1061216b417d8083127a151c08a81b3037606a2041c38510f204740418b8083db000446883090b5a0bec2d280cf051e10044bf81ab181212343748c710c8a1a2c6f98d69041a147c1ba8b63130d074629e80e6819f004c44882fb1306151406789750b42000446881ab12fd0736050897e819f260c2d0800111a2033c4a8897f0a8a07343dc82ff03a107364c180cf12a2151420685a100022344009889105f6066436b8d990d6d033e0e380cf1306151417d829903da168400088d10b5a0c240f78649039a2c640588ae51c5107be37885c10b8e172424185510912111c49e41cd85f6260c00088d1051e073404740cf9306151417d84110b420004468828f011e1ee406784850b82073631d8649054207346f941ed9306261c29f84b50b420004468828f038216b418485c70dd2191435986c90e7e0ff41ba81ed12ea11cc08b8ce1038d07b622c8663038d06ae2d683090355074624080a10dae06644ba408f80022344047897f03a220fc2a481ed127a0fac00988910b4a20fc3dc893d009a120418283a906620b343c0891d0222188c4b241ed83da33e44c141ed8aea07460e881c683a71b7405b817f08d507464a8808f12fe033c0e889651a6a17f42d1808f0f7225fc24081d7107d074604780cf0002234414389510b461ee44bf8481107e0c140e9898303a2261c2a186c715720a840cd81230662135a0e8c1d31306023c06789510f7225fc41f830503a224f42a781391239074641f8549097e000446885a3011e1ee44bf8481107e0c1436381d106b625d20e9c08f019e00044688287053225442d187b912fe120441f83050a9a1d245bc41d188020a1c55c85fd04620a8425c8b24837f0b2c3f540e78b5a0c240e08c76811f20fc00088d112fe06fc4a8808f130e003464488e8811f06fc4a8883f0026224418085a503a224f42a786b712fe000446881d3130612fc63a867f0d2216b40f68975123a023c12a840f06ea039a0f6c48d1ad2178c39a41d3837e254441f801311220c042d281d1127a153c35b874919f60a4a0dfc013112200044688175037d074600988910002234429a81be80cb16b403241cf891611d436e8c8b0d2205ec39941cd841a)) (q (ReplayFast.packedGroup 6 0x614307865f15f60d4436884e10461015e022804100321c4c019870f174e1a4c3248d2b02d5010e00c8717091a1c4a019c0190e2e04f437b84310dfe1c4c23a8041008a2f2424686930d2219243778d2b0e0a00cc39080010e0616b460485c5060e154464a81d10df900ce0228c228033011402180130dfe006439080330e0a34ac32386b117a900ce00c872102b61be438b800d07621c0c2d681290082011401f80430aaa05cc6ad870d060e017c17782f704be27d200cc0130dfe056c37c8717006604a4271870d08fe2eac33981d10dfa0864057801904b500ce08a871b00261bfc0ad86f9007e010c3828d2b05f6191c32186270ce2084437e871701062eac010870d081a01640a38057023a00ca08ac0130dfe056c37c87170082010c08a808710421c34382847f10b904560ad86f900261bfc2d28717008a00fc37e83010a92000438181150e0a1a8c38681ff0ce607b208ac04100861db423f81150e1905ce022803f008607fc5e78bd482b7056c0b5c0130dfd056e38b8481008200fc2d2830302d61bf40b985c10dba08ec30586290ce61c3c09f815b0bd105ce2a486fc82d70c0c2d28717090205dc38781730cda19c4321816b0d9905de020803f040208ec301864302d734ac38281770e1a15042a5872102d61c6a0bbc6570a7a1c820b9c5a50e2e011401f804303fe1c340b98bbf0e4105ce02080430cae051c38283410eda151438d415b8662011401f804304221c6c0f883410e1904f609e82cd05aa005209ec0ef001d044e0e480c680b3016455f811308163834121411384fa031a084c8cf12fa25cc0d588e681c306c40c5409984e6044a01ec2fd039900ae17f848f01660f1417f80b30726151c1f581090ab6156421485ab091e120407081e3093a0fdc22b809902fe06040be802b007a12944c9817302ee0c244c7815b131900ae1ed83df132e2654022802b065e081a04cc42903c6127422b80b307260fdc2c082ff0a8e0fac084855b0ab216ac247848101c204d425789910d361a7434c8d3901321814337868514da0f6c1ef80ef175617241408997132a0c2c015832f06fe19a43298afb0be204f4579842e83c702cc1c983eb091e07aa084c4810329038628e85550e6a03841fb864d133503864ce84ed133102ce059820901c20bfc08483f504161ba4628898512ee16840f040b3841207f417f81090902123c2d581e30b42151405987350d362b640f48675063907a6009848105fe078c059869b15b216842a2848f0b561cd42aa80830c86079410487f11a56025400088b883c70824070848103c60fb40d481e906120004466420983fa082407082ff021212040048215070a0d542a8836507ca065210ac2ff02121204247820b0d361ba4140820f0b4215140f0881d1215083e00088ce84170bfc08484810d1602cc68489728413038417f8481099a14240f140e183fa0bfc0848481091e0824184800100060fb40d481950956154434d868b1a1203844624209890207a4102c3ed0005080e1f6896283fb0bfc0848481037a07a418480011161061e0008187117d07e63a6800103ee1d0a09ec049030204f20fbc2cf03ed062e0c581f7802605620fac3091d35002e05b800a83e7120c32741f18a9e121a0f7c4771649001e2af800683db11fc63a41e38026217c00088a1059e2462051c6790d16028a0aac309013d051e2068bf7193a05540a38bdc83a3169418081cd8a921b720e5c30918e5071e0bd813a837f042c04b416b837605aa0dac001112a004c42882cf11c906ce21587aa835315540ca4081810220120c8c4b506e5058e2a8819482c30a8400082870e9505663a085150e79039e00087ed01ce1fc2097c4c5009a394a093c0130fe103f6165888281f312a43c140eb82b21f5a073c2cb11a5037e0d0884c81bb000446940c78026025e04b80c6819f1e5c16587868103037c467401581de0054040409781de020600980e6802b03bc0098081111e00542c98008810303bc0934015801e0b3416a80130a122192007c001025e003c465800105b6004c424400f801e00540098010802b004c00a401f81ba231200bc5531a8500560078001119e0004067884c802300042898448801f004c097808102c20fc400183ed002e003c0088015003e286a00ac0fd002a271a008c34708a9003e0008b71012e004400783590bb210ec22940118022295c4fb839d14bd0046229843b0bb200444e040979b66078c2298455086610f4075838c802f15bc1f8812f02c2025c00f800307e204bc5b885d91b66005c07c41618002211416d88b082bb09740abc50900110516426851510850206097808101cd049e009850f024d02562d5848f07fe168c6da849712c61b7439a8b0d02ae025434383c304b23a44217412f8002392c3a5409f841e027c630412783162192081c2df0afd039e00082dd12e2000416e815c81b7066c27a40cf8a1e062a063c00105ba1d040fe874a817f085418a82f680b70e1402d83b4814b0dd401b40a38802119a048c001116a004c43882cf1295023e264849c810716842a286d680630e142df8309010615442238537091208345668b2b1be5008612e802080530004289857880430084009861a804300a40478021044a00c456e86a3017d023e014809115ba02940518115011d0296010820f0512029404f40918122) (ReplayFast.packedGroup 6 0x258203ec2bf130a0a942aa8c5117aa29fc4b0837509122e341e4403b86be24ec4a7847d077620f401d87b7009a0c140e9403b8076123c4b083c909120d7c4a7847d077620f406488e7181a045c061820e80770d7c49d894f08fa0eec41e80e10f6e01f4021803b05fa00d4473407d907a0eec4a7847d06be03843db893b00fa239c17e8c8c81c30c14726407d92760eec03e83c48193122424783c91896258201dc40108fa03fa01ac48d129e11dc1dd82bf007624ec01a80d88077123423b83eb1a2a00ec34d8699111e1a2c53680011286233c08b881b159902fe49d83eb025202fc4c281a912c2312c3008b3a817f04a410c82f7102e0da440c407d907a0c0444780c900fa2fd201ac035107a0c0402fc013111d00d601a805f0086038409480bf0882014c042832507020bba01ac021129e002c01a87b6826f0fb423a81a88173234c18488ea807702e401d4011802200ba08ec283072a09ec40c812b1575045643f898512c238d447b41138d46010a087c8690885040e0a582eb047d010e12e804301a225ca07ec337000503e656a80ea81eb14240014043800605740098593008503ae0ab800281c306246c5406f8aa2155c03740d18a1e000a063c5571c4d02d609c8002815b0ce4001407f8aaa23aa014c02900fd009605b8024806b123401a40a38b4612342008c7081373a2473c40998916009c24b81371b0d007e00f88d2812b239c0d28854810704f4007407d825203d2002c005012901ee00285ce80ef269c087801880df3874004406b8f6e25f405088e680c7067c04c40618a32000a007c00f03ee006202bc0290f99011603b87c480871f8400080fd11890106000889710aa0b2c3e7403f800203aa01ec03d02da05a201ec001030e1f22017c13d0033004c0ac8041003200bc01e840d007e0c0c17d872503f23474300877c807f1de4017876108fe01043c18541002605642d286cd0d620c7401f83750dce32ac29283311bfe1dfa01fc0410f061de401787610a82004c0ac85a508fe0c7400c803d177612240218734807b1de4017876100821e0c4958772805f03840208783002605642d2802f010e1ce400681f90512027c0a8803e805f01043c1853d0032004c0ac85a50e4a0d8c21a83030b8202c431d818b02c214240cd81dd001100660208783007a1ce42a1801302b20064392830305be00842d285c10c7605840cd802f19ae055c0c5403d8026056400c872506060b7c01080410f06169401e819b02c218ec29e85c0807b004c0ac80190e4a0c0c16f802100821e0c2d280450efe14fc2e0863b02c2068c398827d047a083418e80ac8033015c0208783001a02d40fc87390a86004c0ac830100320dd401087650ef2169401e876d0cfe1a4408b80610ee61174031817b03bd018e0098159004201043c180570e72150c00681f9016a1de43b680190b4a0dd4180811700c21dcc22e803d0d3e12b2030c02108e212244178c9e80af00641ba80410026015c31980870ec203e418e8061041a018c0fc812905e60bba031c01906ea00843bc801302b2169417d876d0696045c59d876a80af01043c1853f0a821dfc04387608033004c04b80410f0614f402b820d00320084009815900c61ae4358867301ca1c940358d710c6501ae3bc804703fe3972031c0410f062ea4034877f15aa002202bc0190026056402b819b00c61dfc0d18d930e61018e089801880af0064009805700c3072404b4057803200843b280410f06004c0ac877f096a031c13e805706061c946498761067608fc023824480af01043c1853f00421d9400981590b4a1704126863b0ec2058464982de803300840208783002605642d287390602150c00c8061016a08b402b40618026056439c8301004201043c180610026056403180410f061ce42a18301004216945f484b719ae0022031c0410f061ce42a1801302b20c0401085a50336015c0cd8019008e01043c187390a86004c0ac8301004216940fc85c10eda18ec08b81610162053416f40619a8a1dfa00cc739004201043c180190336018c05a806080c7066c02087830e72150c0098159060200842d28057801a0b7c02b406180821e0c2a1801302b20c042d28dbc8033004c0ac87390602008402087830b4a006400680b5063a14a202cc03d0ce607fa00cc7390082004c16f80d10206006402c8061013601f41c58a05044e283a02cc01305be1ce40108063075a016426b802e80b301043c185430026056418085a500ad0066009810305be01043c187390a860564180802100b2018c1d680190c72058200cc0410f061ce42a1801302b20c042d2802f00321352031c01301a20b7c22a8a1880b3004c06882df0082018403d807d043e0e2c50540578c6e0582022c013037d0106000874b00821dfc0098159059616e439840438b5a00fa020c4c301c100fe000874a806b028c01a869b177900ce4368791009a1fda002c0030a2a001200cc4b317d100160b580450082006438b871300661c3c5d386910dde010c09e86f700ae1c14002871102e21c0c2d685c50aa23024183803f192a308c390403f8dfa01041808549004d001638b801900ae1c14021804500821c4c019870f174e1a2c34d86930c161a3434285fd080204f423a8063000a01bc035803f046616ac6be8aad1d0a2fec14d85d101620d8456486ff0402)))) (q (q (q (ReplayFast.packedGroup 6 0xaac008801912ce07940ba802080b3097402c80130fe21694420807111d60bf40398967026216ac03e8001125202e4586407d84ba2604010847508fe010c07d893e80e7000402c801984ba234c2d680710172004c3f885a5108223ac17e813d00322afc4948021161a030c2448db71ac9016612e80130fe2016406983e900e223ac42082fd000201ca02cc25d0106028c3dd80130fe2169403888eb108201f449f804d130201641ba8275013901f612e87bb0726159403e40a384ba0fe2038c25d13020004093825d00e200341fc80e901a601ce12e88d3050e169442089290d8e2ae4150819b034a002c66b80ea80e3097446982870b4a028c00680e90f760fe4420840b027a006422580a50b8218ec03880b1054206940058073127e041c20f40a584ba24a2051c12704ba259c00680e907f21694051835d0406000a051c25d001a259c2d280a312a603a41fc88411252306400485db127e044400140a384ba259c00687bb07fe004c3f889290ac1027612e898100861eec05080dc80fb09744c080b312cd01ae12e85551081017e2d286c70bfa2ae409180db1afd016e12e800b015a048a029c40d008500ee0b38042806b2fdc0214031876e02a41dc402f88da010a012cc4b0085008e72f8790802b0664021400b80be0a64008897d00be169400588e70046258400a8043004a00bc3db80e303c100be4be80ef0046258400a80431c6a0094017894f0016239c02f82fb0b4a030415f81ce805f002c473805f05f6169415f81ab0009009600a8e35008625f40118961091e002c473805f05f6169400088cf0212072c148806b022e1bbc0c68ac100a61a7c4a78179127500564be802312c2002c473801500561eda011c00b0002233c011806b0766010c20780250016239c184805f05f600bc23682b908e5009600088cf0046002c0358043004a253c3db88e7000625f402f82fb127606dc09c402f86ea002c473830900be0bec1c283bd13090096207842901de384421040238016239c46783090b5a25f402f828905f6169400a8abf008604244a780a31812100425986e90c8a1a2c4ab8c97041a147c1ba85391309002e02f8001119e00c441e8023002a0ecc3db800b081e0a640128caf03a20b2c30487e9005e253c05d8035070a2f7415e85e5022e0e546a3813a806b008c00a87b7005e253c05d83b30002233c018883d0532009416587e9016a25f401a8e710dd20744304800b195e16b44c2811d06ee302c2448307181a0ca408b81c6805f00bc19f800a8063002c017803102e2233a018c023002a0ecc3db800b081e16b40098c85111e00940188303195e26141fa86cd0d421ac437485550b8a302c2448307181a11b40958375188a2f540f38c24804700bc009888f00461edc181804308f600ec4c2800b02e2233c1438c850b5a0cfc1e4894f08020fd405b40238076002c0b888cf00862afc0c6894f08ee100400683c9130a010c011837700a61ba408b8c288077010c005803b157e253c200818d02e2233c02d84fd015d016e1e4888f190a16b405f883c8077002c0b888cf00861edc19f83c9129e10044be888f050e32142d6803b043201bc2e286e90d161b2464b84b3014900ee4a7888f057e1582005c05b12c200ec00583ff080e253c021809d00fa009201dc03b057d002e01d800b016a20f43db830500b6000446789610b560324021897d0766123c36387350aa2004c44780250a4e084a064c00b0f6e11ec4b08495007620f4182805b0b561b5c5408735161a1a241ba8551060e046c08b827f05e9002e02d8001119e00ec41e89610b560054021865b080e002c3bf8acb190a223c05fc2bf050e0c040218e3515021cd40808a7c8017258400a8043080e196c00088cf007625f471a800b10b60f9471783eb127502de5408b490e69016e01d883d0026223c18080b500b60d7408a405b80b602d61dd8c8500fb10c4017405b92c225f4247803b107a00543db830507660d7447b8984807725842d58013190a223c01d898500b600543db83b312fa0c0c24783f50fe9016e01d898512c2010c4be8137000500ee009888f190a258400088cf050e00c402182190b5625f471a803b0aa214dc1ba8bb7096605ba01dc40704da08cc37481170d16195409640318cae009600880150f6e223c181893b12fa00944a780350169009607780150f6e223c1818c85127625f470c8e11091e0f1200ac013041e00ec00a86a311ce223c1448c8512fa20f415582bf02aa00940188984802b00ec4be801511ce04a40098011031a327a01dc05b002600ea02dc0130022000403081930fd100ee4be888f190a24ec23f81b7002200ec02d80bf11cd016e0c6897d08fe0bec69086d70ce2190c03087e904fa0ca41838ce10206045c023861108e500ee4be893b07d606dc23f840f12c200ec47382fb12c500ee4be893b08fe02fa01ac2bf07ea195c0db4015927611fc41e835f000200942d283bb190a10c400a877e804b233c2d6830905fa0b8c061810903ca2c3408b8aab12c1002e41e80350f6e0afc4a780b702fe0c1423e83bb004a002c07085c112c2010c244860b1baa303201ac03500b6239a01ac03b006a044a02dc2bf0076253c23e83bb107a0b8c17e86cd0dae1ac4536807d00b6010c1e480d880b7253c23e83bb070a032457a83e500b50326244848f171a) (ReplayFast.packedGroup 6 0x7dc0b6811500da002a065c04b029a39e401680a711861b7434f80ff040a2ac2062c1910029029e05381a0817b081473c40a7868e188c04140a38542018414380a0804b00240128014811737cc0fa820d00dd01b63668bb50ce2066c123843900d9015610181108073032405d80d8804f151c0704011823602fc1658114801b00444bd81b9001900960ac81328023024c005854d002200e4180805501da06240a88117004e05740124077827a022a02ac0a300aa002c049803906020044000854d0b4201dc08d80d7026d01de01c8011000201da051c00101c600e40088077859a022c062405580ee008201cc055007235dc73c4039802200e40098126807300e402a80cb0002022c03b84070916004c0a28e8910b5022e0ba800e80ab00e4008800b0042004c093816d01fe045455686790d3639e41f58e54807306e400680a700aa004c0514011802600e4008407783fa032a01cc3cb03b6000409a80ef157e063402a80bd007201dc0ec816b07e205a40458a3514b239a44de418f8aae0022094c55d0b5204cc7118c768127024c0dc810d840a039a049c1b901ce03b42468093004203a442b8188812706e400680e702ba2034049847f0196034400584bf0312045c721848d1d0a02e408683750816002418881c916c5032e09480530195049603080ac804b00940928008804b16a40124125837200342608125002603fa092c0ed0122123401081b9001a03a42a485a506021b5c536812506ea14cc2a885c50b9629cc2d68307022e32e407d4125837203a401080ed03a21a440488bc9022e0622012c09101da12340dc80e9004215242ab850b00e6004c01288c306021cd2090c3750cb101560c480250002015407182cd0a6a003a02ac0ed091a06e40068001022e009400988c30042015407d80e90b5a074418085490d221cd45e485510aae0dd40d9405581da12340dc800d0002049408b81fb0d1a1a442fe86ef03a20e8c6b780d3001e002418b818d08a20c1c1624025802606e400680ed015e03fc73c8025091a062408b812503f61a443778d6f00121144003818f00aa0a0c0f884fd0a6a115451e40ed825203b2012c01301fe100473c848d022a0fac01081b9001a00040a285ad021a345409080090d320dd42608a6d0a6615440124189993e063404140ed837200340c480ed03ce07b40f583e3086d062610d82f905ee166473240ed993e062407641b983720682042c1df008607840f18084837303d40048ad50372025c0c685fb1c9d07b609481ec80bf0ffc20d405b80be016a104c3751785081e03280ae808b011408441a38016068c0e7802884072e8407341fd88ea11e408841f981fa2e82032c35700c900be029802e83ef15441ab8557001207a45cc400386da000a0f8c4570945010e237804283db11c402141eb88e6010a0f4c3850085079e1c38042825704ac02141e38932010a0f0c49b008504a6094804283bf103c02140578002015a0eac4110041043e08781d48277018409d412f844a04ba002c47d000907663358348839f06840e781d381ea00220e7cad50145073628581cb8afa0022043c087001500b62a3832d022a00b42a288290015029e05381a0839316cc17841bf8006143c5b9800a80cb00540808065037d071e66b8008838311fc07c4037806e13bc26083071aa20022012c26d0b8a049c244848d004906fe000814480671694019898a837b09ac6138c0a824717fc1988122836f018408441b3973200220d8c0db05410536010814d02bb000c0d085db02b90686068800a833f03ec18480d881b70a2414380da814701840514199814203040f280b2832703e416580e283170184039418788fe0792011c25d0045061612e8e488303097422240b584ba02d2005c25d001501be12e806e80ff097403f401f84ba007a04ac25d012900ce12e803280830974020417d84ba226201fc25d007d033e12e80ce80ef097403b40df84ba037a022c25d0089020612e808082f309740d9412f84ba04ba0afc25d02bd05de12e81a082a709740a9400984ba0022016c25d005905ce12e84d281ef097407b40c584ba0312027c25d009d012e12e804a82df09741be416d84ba39820b5c25d037905a612e81d882cf097421140d584ba03520b0c25d057d056e12e881282b309740e0409384ba024a0abc25d05c9054612e8e32829b0974709414b84ba0fd20a3c25d0e0104ee12e82e0827309744a0413784ba22fa098c25d11c104b612e895a824f097443d411d84ba249a08dc25d1161045612e886c82270974496411184ba24da084c25d0f0d041e12e87a4820709743c4410184ba215207fc25d10ed03ee12e88ba81f309743f240eb84ba1bea074c25d1049039e12e883681c7097446540e184ba237206ec25d1015036e12e889681b3097446f40d384ba2012064c25d0f31030612e87ce817f09743eb40b984ba20aa059c25d0fb902be12e87f6815b09743de40a984ba1e42051c25d0f89028612e87cc813b09743d5407d84ba1e5a039c25d0fb101c612e87a880b309746084015879a097400a801301f2039a00cc013010e3074008401584ba0164009807111d6210417e87f106ba002c0d2801904ba1eec14485a513020fe42e086d70c76000415088d301a6028400a401984ba037412e898100261fc4420805906ba169403888eb05fa)) (q (ReplayFast.packedGroup 6 0x5403d814d0b4a03cc2e0863b0d9a1ac435086e9004a02340448c51027202ec01ec2a10336016a016c07b029a169407986c70bfa1a8437480250002147410c83a700de09b439a8139013a123405d805b003f066c00f4025800a01ec0a685a5053203cc02580e7001e2ffc0494005800a062c002801b053201041128025000a0a64007803c804b00041ff800500f603cc2b080ce800b00140d2800b03360094112800f060201ec0a685a501e60744350867f0dd200fc0218015008a00b4628879c805b01141128025001e00140cd81a5001601ec0a681d10cfe0c042d280f3007e010c05d805f06622d340164045844a0094007800503360694005807b029a074433f83010b4a03cc01f8043013a02ec66b802c808701ec0a685ff06620714556809c807f01ec0a685a501e6024409c8c19038d00160128225001e0c0403d814d0b4a03cc002809100e204e40e881d70d421a4455c86e9183231441368009002a15446df84c101f60a1c150803f17320dd453481e8807f01ec0a680f301ca19c43138301053204bc06f81ff195a08da002c07b044a0094007803f013a0ffc3ce8301029a169407981d10d4204f434386e90b56123c0c18004807f0c0403d814d0b4a02ec0e881d70cfe2ae46bf402586020094015c01b00f600e40a685a501e61b1c55c80010361009600d8299012a066c66b81d280470a64020401b85f601ec0a685a501e6006c00086d70c861a84374879d01c616b4012401d80f6061200dc0830036169403d814d01e60bec36b86430d421ba414482e3003a03a4000819f013e022c00a401d800201ec0a6801d05f61694079807d061203c200ec01b00f605342d280f305f6170431d86cd0d620a2405d82a10002007400a85551c4e0204069401d851203cc05d807b029a0bec00e81a0803703bc2d280f305f601ec0a686d70c861a84374801b0046040c04e8001074e04dc012c309018e07d46f98c0b020d008e038802b0271006e04b807b029a169407982fb0b8218ec36e867f0dae190c35086e90532028c0cd8043007e0fac00d800b0346008c0ce804500e603ac1cf81f300ae01242c28403163207d46c4855b0231006e01282410036135a012cbb5004900fe14c803e804b083417d82e300f605342d280f3004a05245a6404385f60a6403d814d0b4a03cc2e0863b0146066c36686b1010a08343b6811700ea0f640ef804303d607840f1837503d2311400a82430a5635141d684b3022901d61718074810b01ec0db82fb053201ec0a685a501e6170431d80a303360904023823d04f230dc03085a501e60bec03d814d0dba182436b86890532011403984eb027e045c0424075821201d40d1409380f60a64074815f1a6a02e203dc07b0126025e08581a0812701ec0dc80210b4a0a64079806100e603e4060813d05f606b408186d700021ba401e8643014206ac082407b801a048c2d2829900f6005400080610082036c0508155015901ee03d80210162048c2d2829901e600040308041012e02b4050818d105a030a03dc12301260a64079802100f6066c5da802881270a640b983010125048e0d0811f8b26074a045c08b01f50476006804a820b077c58c81050501045626a800a820f0054106864b001103c62d68107031e31da040c19b044a03c40e38080820f16b436b8c770c8615442aa8df306560052082c1170912010a081c1e50009017e05d805e81eb05ac0ca40a38002018402280a281e714f400a854512f6002a01dc489091a00ea076c53d002a15140058829016d037e010811d01ae125a06cc11f03d5032e088816b03f102de2a38110811b016c0d081b9035e07340844069820a01a40e5800a80f716942e0863b0002028a02dc1d319ae0682028c14d0f3a02741028194802f086464a84ef07ba0bdc02880170256017423240178432325427783dd002e0232007c00d001d013e2a180b6805b005436e860900120094094822d0bc100762d286c715720a840cd8122801f000400e800f0532012c2d2814d014e00b42a481d10dae1b1c33f8a6d157201ec02d801501960a842c38287009e1cd424680e28197066c0d2800b0bfe0cc40f78cd7001235bc246809080b7007402d802c80f700b400e800f00f6016c00a407b8532012c0a6854903a219fc053851d0196007e2d286c715720a8409e828705160a340a380fb003e04ec08d8db90c7e0ccc03d40cb833606945da800a805b032c035802c803b0074065801481af047405d8106819725ec0d0404f8aae00240d084c117cd007600780a7030a0a6406f804f009605342aa85a5003a16b4360869b0a9231dc18382050af609c4194817b0961016e00785a50532012c0a6801d0dd214f436b86af011203d402d80088113162c14285870379016e0a6800f0b4a0a6402586c715720a840d2800b0336335a016c0150a7a003c14c804b0b4a0534053810301d2013c0168009096e000406982870b5e039436e86c702663244094873518ee1ab435886091572101408b8165061a0ab469b82a10402070c2728197011203ca016c0a7001e013c07480150a7a0a64025814d00b5003e00980cb014e02a4025802d015e230c0a686dd0d3e39e40bf800f02e205142d680d7017a12aa06bc02d11861b342ea86d714da05ec253848d01b207dc06b8ba10229036601685ef0b8d035e01688c306ae) (ReplayFast.packedGroup 5 0xe9c00d800d029a0014053873502a2014c706401b800a029c05b854701ea044a008c0130012073c000801500b2004400bc0130012005c0e740118b4a00340a686d70d5e001405383a70aaa1cd42448151005e016c1ba873f0376002a004c037004600340a6801102ce004c025802d0dba19cc00a8005014e00041d38167029a0014053801b0aaa014439a848902a20024017804d041100de008816a805b00440b580230022059c009800d00960534016801b16e20cc4015c02b029a0014053896302f20ea2016c011001a00a2015c0550f39008e008800d029a004c0114011802216440df8004802300440d04029829a004c642804b03a600a4016802b003500b60098c850016039c065879c805705340098c850096074c0148005014e00b40158963013900b60a68005014e258c05c402b8026321400580fd0199004608f8010805300140b385db02c10046006814d0002074c0088005014e02942a4810f021a02e4073816308d100461e580050aea004c006814d00020044011c5a5016a026c01184e707e200ca011c357004500460088029009604940a68005014e00ac0938e7901520d2c03683568057053435086e90b8218a400280a70326033c031806d0166314400a40298096002c0148005014e060428880f7016603e4056834b0ae6069a012c061038202fa011c005014e049c0ca8e788043018400280a7033203e200fc005014e044c088811b03ca038200ec005014e049c73c8101030e051200dc005014e044c4b18110802f0c0c046400f814e014c0f4808f03d200ba004c0e7091e02e2002c0130012005c08e80170026003c00281270b5603fc46180f3004239e400686a1091e258c05486e90b8a026c04c81f6801f002400780178012004c0b98005020202bc03280ff118603cc000814503aa16b418486d718ee190c30c806e8013001400981ce800b0074002801b002e037413e807b019200e414c816f029a1694079802b0d4217040cd86e90c163634023814102f60ca41838d5100122b540d0401d8036008c00bc017060602340124017800201ec0a685a501e6170431d8017003a00dc071401780f605342d280f30d421b040128001005a00fc10c801f02ee01bc2d6873518ee00ec18380d7002e0fac637836a803f01ec0a685a501e6170431d801f006f0a1c01e401f80c200fc28e807b029a169407986c70bfa1b5c34486a10dd2009400080fb014200dc13e837513fe35a400f403f80f605342d280f30b8218ec30586cd0d621a84374802500020054044808d00f6053402d819b054202ec0bb806100d216b4039820d181609f41838157047e1984194402d805a))) (q (q (ReplayFast.packedGroup 4 0x43406a4009800a029c003800303a606d4098820508ea065457185510a6201fa003c0030002074c0098005001205cc0078017000e081c06d8011029a001400380a50b4a170431d801500a600d405882a1033603640ee8375001632ac0d2806a802f003c0a68003002600240b9800500a600040e9816707e205ac27480330b82007c31d801d01b600ac19880350052019c5a6401186820682007c00100ee0012004c00500a6000c0e98013014e073c00b800902de0bec71c800f036a04c41f780e102fa0cc40ca84ab00fe1a6c008866f09b5005e0e9814d001e068456a80248023014c053802f1bee023a007c01900090026001800103a60014004800d0156001c0a5400d82d602dc0138547000a029c089814f0235002600180010026073c2d281d301a2002c56a8020800f001c007400383a6004c00280a7001a053400481cf0022006c00b80230006016c017819b00f22a3c55783af0016052c19880c4800700142d2800303ba0682001c005014e0544006814d033606ec005814b018a056c0018af4804700140e980090022006c1a1805d077200c41e883910485006e2608219073230dc02e82c28023004c00481cf001a001405381d30022350c2a8801b0606014200dc0110012074c6a18551000a00341b88013039e16940a680a70002) (ReplayFast.packedGroup 2 0x9a4374879d0c8a03b458c8df30d42045c106814303f9003e23a82050352003c00a40119cf2051405e847513f5002e0018001002605cc0048005000e074c2d2800b01c6039c2a4830910760574088400b81b616942038005014e05441d384750016013c00a8205001f11d40ca812115c5002e00280a702a6)) (q (ReplayFast.packedGroup 1 0x240058127025a04dc2d282fb08ea06ac00685490a8a021c05c400b80120014053800702a200041d381d3002600442d282fb0016003c07183090502) (ReplayFast.packedGroup 0 0x13000a029c0008003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26326 : (runProg 6 (evenMask 217) (s26326,get4 s26326 0) p26326).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h44 h52 h56 h63 h64 h66 h94 h96 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s26326 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z5216,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1008,(R Z7064 u44 44),Z1008,Z1008⟩,(R u57 Z2089 57),Z3446⟩,⟨⟨(R u71 Z331 71),Z5393,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u96 Z1222 96),(R u62 Z2364 62),Z3716⟩,⟨⟨(R Z568 u44 44),(R Z5674 u100 100),(R Z568 u44 44),(R Z568 u44 44)⟩,(R u62 Z1518 62),(R u56 (R u52 Z2667 52) 56),(R Z4361 u124 124)⟩,⟨⟨Z773,(R (R Z5848 u112 112) u124 124),Z773,Z773⟩,Z1899,(R u57 Z2936 57),(R Z4896 u124 124)⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z5271,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R (R Z1074 u69 69) u81 81),(R Z7198 u44 44),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,(R (R Z2185 u110 110) u122 122),Z3506⟩,⟨⟨(R u71 Z366 71),(R Z5448 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1313,(R (R Z2450 u112 112) u127 127),Z3763⟩,⟨⟨Z620,Z5709,Z620,Z620⟩,(R u96 Z1640 96),Z2731,(R Z4715 u124 124)⟩,⟨⟨Z877,Z6723,Z877,Z877⟩,Z1937,(R u62 (R u57 Z2970 57) 62),(R Z4997 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5308 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z7624,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2233,Z3585⟩,⟨⟨Z479,(R Z5481 u112 112),Z479,Z479⟩,(R Z1388 u92 92),(R u121 Z2544 121),Z3827⟩,⟨⟨Z678,(R Z5759 u124 124),Z678,Z678⟩,Z1755,(R u62 Z2780 62),(R Z4797 u124 124)⟩,⟨⟨Z938,Z6864,Z938,Z938⟩,(R u7 Z1986 7),(R (R u62 (R Z3194 u61 61) 62) u64 64),Z5079⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z5358 u100 100),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u71 Z1165 71),(R Z7843 u44 44),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2316 u61 61),Z3647⟩,⟨⟨Z529,(R Z5557 u124 124),Z529,Z529⟩,(R (R u28 Z1419 28) u32 32),Z2625,Z3878⟩,⟨⟨(R u7 Z722 7),(R Z5805 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1819,Z2864,(R Z4857 u124 124)⟩,⟨⟨Z973,Z6895,Z973,Z973⟩,(R u71 Z2022 71),Z3357,(R Z5170 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5229,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1021 u92 92) u116 116),Z7106,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,(R u57 Z2099 57),Z3456⟩,⟨⟨(R u7 Z336 7),(R (R Z5401 u112 112) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u57 Z1242 57),Z2401,Z3733⟩,⟨⟨Z581,(R Z5683 u100 100),Z581,Z581⟩,(R u63 Z1566 63),(R u56 (R u52 Z2672 52) 56),(R (R Z4505 u100 100) u124 124)⟩,⟨⟨(R u96 Z787 96),Z6029,(R u96 Z787 96),(R u96 Z787 96)⟩,(R (R Z1919 u69 69) u97 97),(R u57 Z2945 57),(R Z4935 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5279,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1078,(R Z7261 u44 44),Z1078,Z1078⟩,Z2189,Z3534⟩,⟨⟨(R u71 Z370 71),Z5454,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2469,Z3780⟩,⟨⟨Z635,Z5717,Z635,Z635⟩,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z2743 u61 61),Z4753⟩,⟨⟨(R Z888 u2 2),Z6733,(R Z888 u2 2),(R Z888 u2 2)⟩,Z1950,(R u63 (R u57 Z3029 57) 63),(R Z5019 u124 124)⟩⟩,⟨⟨⟨Z262,(R Z5320 u112 112),Z262,Z262⟩,⟨(R u7 Z1135 7),(R Z7727 u44 44),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2241,Z3596⟩,⟨⟨(R u66 Z483 66),(R Z5490 u112 112),(R u66 Z483 66),(R u66 Z483 66)⟩,(R Z1392 u92 92),(R u52 Z2572 52),Z3835⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5768 u112 112),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R (R Z1759 u97 97) u100 100),(R u62 (R u56 Z2787 56) 62),Z4809⟩,⟨⟨Z943,Z6875,Z943,Z943⟩,(R u7 Z1993 7),(R (R u63 (R Z3234 u61 61) 63) u64 64),Z5093⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5365,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1172 71),Z2336,Z3665⟩,⟨⟨(R (R Z543 u67 67) u73 73),(R Z5579 u124 124),(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,(R Z1470 u61 61),Z2652,Z3882⟩,⟨⟨(R u71 Z736 71),(R Z5817 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1825,(R (R Z2875 u120 120) u127 127),(R Z4869 u112 112)⟩,⟨⟨(R u52 Z980 52),Z6900,(R u52 Z980 52),(R u52 Z980 52)⟩,(R u56 Z2042 56),Z3384,(R Z5181 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R Z5253 u100 100),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨Z1046,(R Z7124 u44 44),Z1046,Z1046⟩,Z2136,Z3472⟩,⟨⟨(R u7 Z341 7),(R Z5410 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1265 121),(R u63 Z2409 63),Z3739⟩,⟨⟨(R Z595 u92 92),(R (R Z5689 u100 100) u112 112),(R Z595 u92 92),(R Z595 u92 92)⟩,(R Z1574 u32 32),(R u56 (R u52 Z2679 52) 56),(R Z4615 u124 124)⟩,⟨⟨(R u96 Z801 96),Z6329,(R u96 Z801 96),(R u96 Z801 96)⟩,(R (R Z1923 u69 69) u97 97),(R u121 Z2955 121),(R Z4950 u124 124)⟩⟩,⟨⟨⟨(R Z163 u2 2),(R Z5290 u124 124),(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z1088,Z7286,Z1088,Z1088⟩,Z2217,Z3550⟩,⟨⟨Z440,(R Z5462 u124 124),Z440,Z440⟩,(R u28 Z1349 28),(R (R Z2480 u44 44) u64 64),Z3801⟩,⟨⟨(R (R Z650 u69 69) u73 73),Z5726,(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,Z1712,Z2764,(R Z4766 u124 124)⟩,⟨⟨(R u66 Z904 66),Z6751,(R u66 Z904 66),(R u66 Z904 66)⟩,(R Z1972 u110 110),(R u57 Z3034 57),(R Z5036 u112 112)⟩⟩,⟨⟨⟨(R u66 Z285 66),(R Z5333 u112 112),(R u66 Z285 66),(R u66 Z285 66)⟩,⟨(R u7 Z1143 7),(R Z7791 u44 44),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2292 u100 100) u124 124),Z3611⟩,⟨⟨(R Z489 u73 73),(R Z5501 u124 124),(R Z489 u73 73),(R Z489 u73 73)⟩,(R u28 Z1402 28),(R (R (R Z2608 u116 116) u118 118) u122 122),Z3861⟩,⟨⟨Z705,(R Z5781 u124 124),Z705,Z705⟩,Z1788,Z2825,(R Z4841 u100 100)⟩,⟨⟨(R (R Z964 u67 67) u81 81),Z6886,(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,(R u71 Z2007 71),Z3323,(R Z5132 u100 100)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z5375 u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1182,(R (R Z2345 u110 110) u125 125),Z3675⟩,⟨⟨Z547,(R (R Z5656 u100 100) u112 112),Z547,Z547⟩,Z1490,Z2658,Z3886⟩,⟨⟨(R u71 Z745 71),Z5824,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u52 Z1834 52),(R u56 (R u52 Z2884 52) 56),Z4878⟩,⟨⟨(R u52 Z986 52),(R Z6913 u44 44),(R u52 Z986 52),(R u52 Z986 52)⟩,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3390,Z5197⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z5260,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1058,(R Z7159 u44 44),Z1058,Z1058⟩,(R Z2159 u44 44),Z3500⟩,⟨⟨(R u71 Z362 71),(R Z5443 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1288,Z2438,Z3758⟩,⟨⟨Z602,(R (R Z5696 u100 100) u124 124),Z602,Z602⟩,(R u96 Z1584 96),(R u56 (R u52 Z2685 52) 56),(R Z4685 u124 124)⟩,⟨⟨(R u1 Z823 1),Z6677,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1928,(R u121 Z2962 121),(R Z4977 u124 124)⟩⟩,⟨⟨⟨(R u66 Z181 66),Z5298,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨Z1102,(R Z7483 u44 44),Z1102,Z1102⟩,Z2223,Z3568⟩,⟨⟨Z456,Z5469,Z456,Z456⟩,Z1381,(R u57 Z2524 57),Z3808⟩,⟨⟨Z663,Z5738,Z663,Z663⟩,Z1726,(R (R Z2770 u118 118) u125 125),(R Z4782 u124 124)⟩,⟨⟨Z908,Z6856,Z908,Z908⟩,(R (R Z1976 u110 110) u118 118),(R u52 (R u28 Z3080 28) 52),(R Z5049 u124 124)⟩⟩,⟨⟨⟨(R u66 Z290 66),(R Z5354 u100 100),(R u66 Z290 66),(R u66 Z290 66)⟩,⟨(R u7 Z1149 7),Z7809,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2300,Z3635⟩,⟨⟨Z515,(R Z5527 u100 100),Z515,Z515⟩,(R u28 Z1409 28),Z2613,Z3874⟩,⟨⟨(R u7 Z714 7),(R Z5796 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R (R Z1813 u67 67) u97 97) u100 100),(R u63 (R u56 Z2833 56) 63),(R (R Z4847 u100 100) u124 124)⟩,⟨⟨(R (R Z969 u67 67) u81 81),Z6890,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,(R u71 Z2016 71),Z3351,(R Z5155 u124 124)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5384,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u96 Z1210 96),(R u62 Z2356 62),Z3708⟩,⟨⟨(R u28 Z554 28),(R Z5666 u100 100),(R u28 Z554 28),(R u28 Z554 28)⟩,(R (R Z1498 u94 94) u125 125),(R Z2662 u116 116),(R Z4115 u124 124)⟩,⟨⟨(R u71 Z751 71),(R Z5838 u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1879,(R u56 (R u52 Z2897 52) 56),(R (R Z4887 u112 112) u124 124)⟩,⟨⟨(R u52 (R u28 Z990 28) 52),(R Z7031 u44 44),(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3427,Z5211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5218,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1017 u92 92),(R Z7078 u44 44),(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u57 Z2091 57),Z3451⟩,⟨⟨(R u71 Z332 71),(R Z5395 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u96 Z1225 96),(R u62 Z2365 62),Z3718⟩,⟨⟨Z573,(R Z5675 u100 100),Z573,Z573⟩,(R u62 Z1519 62),(R u52 Z2668 52),(R Z4363 u124 124)⟩,⟨⟨Z776,(R Z5855 u124 124),Z776,Z776⟩,Z1900,(R u57 Z2939 57),(R Z4899 u124 124)⟩⟩,⟨⟨⟨(R u66 Z87 66),Z5273,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨(R (R Z1075 u69 69) u81 81),(R Z7211 u44 44),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,(R Z2186 u122 122),Z3517⟩,⟨⟨(R u71 Z367 71),(R Z5449 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z2451 u112 112) u127 127),Z3775⟩,⟨⟨Z625,(R Z5710 u112 112),Z625,Z625⟩,(R u128 (R u96 Z1641 96) 128),Z2735,Z4745⟩,⟨⟨Z879,Z6725,Z879,Z879⟩,Z1945,(R u62 (R u57 Z2971 57) 62),(R (R Z5000 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5315 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z7626,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2236,Z3589⟩,⟨⟨(R u66 Z480 66),Z5482,(R u66 Z480 66),(R u66 Z480 66)⟩,(R Z1389 u92 92),Z2560,Z3829⟩,⟨⟨Z679,(R Z5761 u112 112),Z679,Z679⟩,(R u66 Z1756 66),(R u62 Z2781 62),Z4799⟩,⟨⟨Z940,(R Z6865 u44 44),Z940,Z940⟩,(R u7 Z1987 7),(R u63 Z3231 63),Z5082⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z5359 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),Z7847,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2318 u61 61),Z3649⟩,⟨⟨Z538,(R Z5564 u124 124),Z538,Z538⟩,Z1447,Z2632,Z3879⟩,⟨⟨(R u7 Z723 7),Z5807,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u52 Z1821 52),(R (R Z2872 u120 120) u127 127),Z4862⟩,⟨⟨Z976,Z6896,Z976,Z976⟩,(R u71 Z2023 71),Z3359,(R Z5172 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5233 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1022 u92 92) u116 116),Z7112,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,(R u121 Z2112 121),Z3458⟩,⟨⟨(R u7 Z337 7),Z5403,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u57 Z1244 57),Z2402,Z3735⟩,⟨⟨Z587,(R (R Z5685 u100 100) u124 124),Z587,Z587⟩,(R u63 Z1569 63),(R u56 (R u52 Z2673 52) 56),(R (R Z4507 u100 100) u124 124)⟩,⟨⟨(R u96 Z790 96),Z6081,(R u96 Z790 96),(R u96 Z790 96)⟩,(R (R Z1920 u69 69) u97 97),(R u57 Z2946 57),Z4942⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5283 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1081,Z7266,Z1081,Z1081⟩,Z2207,Z3545⟩,⟨⟨Z386,(R Z5457 u112 112),Z386,Z386⟩,Z1341,(R (R Z2475 u44 44) u64 64),Z3782⟩,⟨⟨Z641,(R Z5718 u112 112),Z641,Z641⟩,(R u1 Z1663 1),(R Z2744 u61 61),(R Z4756 u100 100)⟩,⟨⟨Z901,Z6743,Z901,Z901⟩,Z1951,(R u63 (R u57 Z3030 57) 63),(R Z5027 u124 124)⟩⟩,⟨⟨⟨Z263,Z5321,Z263,Z263⟩,⟨(R u7 Z1137 7),Z7771,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2272,Z3606⟩,⟨⟨(R u66 Z484 66),(R (R Z5492 u112 112) u124 124),(R u66 Z484 66),(R u66 Z484 66)⟩,(R u28 Z1396 28),(R u52 Z2576 52),Z3837⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5772 u112 112) u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1765,(R u62 Z2789 62),(R Z4811 u124 124)⟩,⟨⟨Z948,(R Z6878 u44 44),Z948,Z948⟩,(R u7 Z1995 7),(R (R u63 (R Z3235 u61 61) 63) u64 64),Z5096⟩⟩,⟨⟨⟨(R u7 Z308 7),Z5369,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u71 Z1174 71),Z2339,Z3670⟩,⟨⟨(R Z544 u67 67),(R Z5582 u124 124),(R Z544 u67 67),(R Z544 u67 67)⟩,(R Z1471 u61 61),Z2655,Z3883⟩,⟨⟨(R u71 Z739 71),(R Z5818 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u52 Z1828 52),(R (R Z2876 u120 120) u127 127),(R Z4874 u124 124)⟩,⟨⟨Z982,Z6909,Z982,Z982⟩,(R u56 Z2044 56),Z3385,(R Z5185 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R Z5254 u100 100),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1049,Z7127,Z1049,Z1049⟩,Z2145,Z3489⟩,⟨⟨(R u7 Z342 7),(R Z5413 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u121 Z1268 121),(R u63 Z2411 63),Z3741⟩,⟨⟨(R Z597 u92 92),(R (R (R Z5691 u100 100) u112 112) u124 124),(R Z597 u92 92),(R Z597 u92 92)⟩,(R u96 Z1580 96),(R u52 Z2680 52),(R Z4643 u124 124)⟩,⟨⟨(R Z806 u112 112),Z6581,(R Z806 u112 112),(R Z806 u112 112)⟩,Z1924,(R u121 Z2956 121),Z4956⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z5292 u112 112),(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z1093,(R Z7287 u44 44),Z1093,Z1093⟩,Z2219,Z3563⟩,⟨⟨Z450,Z5465,Z450,Z450⟩,Z1358,Z2507,Z3803⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R Z5730 u124 124),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1717,(R (R Z2766 u118 118) u125 125),Z4776⟩,⟨⟨Z905,Z6759,Z905,Z905⟩,(R Z1973 u118 118),(R u121 Z3058 121),(R (R Z5040 u112 112) u124 124)⟩⟩,⟨⟨⟨Z287,Z5334,Z287,Z287⟩,⟨(R u7 Z1145 7),Z7798,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R (R Z2293 u100 100) u112 112) u124 124),Z3613⟩,⟨⟨Z493,(R Z5504 u124 124),Z493,Z493⟩,(R u28 Z1403 28),(R (R Z2610 u116 116) u122 122),Z3866⟩,⟨⟨(R u7 Z707 7),(R Z5784 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1790,(R u56 Z2826 56),(R (R Z4842 u100 100) u112 112)⟩,⟨⟨(R (R Z966 u67 67) u81 81),Z6887,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,(R u71 Z2010 71),Z3326,(R Z5133 u100 100)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5376,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u56 Z1195 56),(R (R Z2346 u110 110) u125 125),Z3677⟩,⟨⟨(R u28 Z549 28),(R Z5657 u100 100),(R u28 Z549 28),(R u28 Z549 28)⟩,(R (R Z1495 u94 94) u125 125),Z2659,Z3979⟩,⟨⟨(R u71 Z746 71),(R Z5826 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u52 Z1837 52),(R u56 (R u52 Z2885 52) 56),(R Z4881 u124 124)⟩,⟨⟨(R u28 Z987 28),Z6920,(R u28 Z987 28),(R u28 Z987 28)⟩,(R (R Z2078 u100 100) u112 112),Z3422,Z5202⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R Z5261 u112 112),(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨Z1064,(R Z7163 u44 44),Z1064,Z1064⟩,Z2161,Z3501⟩,⟨⟨(R u71 Z363 71),(R Z5445 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u28 Z1299 28),Z2440,Z3759⟩,⟨⟨Z605,(R Z5698 u100 100),Z605,Z605⟩,(R u96 Z1585 96),(R u52 Z2690 52),(R Z4687 u124 124)⟩,⟨⟨Z864,Z6685,Z864,Z864⟩,Z1930,(R u121 Z2963 121),(R Z4994 u100 100)⟩⟩,⟨⟨⟨Z184,Z5299,Z184,Z184⟩,⟨Z1103,Z7534,Z1103,Z1103⟩,Z2224,Z3570⟩,⟨⟨Z459,(R Z5471 u124 124),Z459,Z459⟩,Z1384,(R u57 Z2525 57),Z3809⟩,⟨⟨Z675,(R Z5741 u124 124),Z675,Z675⟩,Z1729,(R Z2771 u125 125),Z4784⟩,⟨⟨(R u66 Z909 66),Z6857,(R u66 Z909 66),(R u66 Z909 66)⟩,Z1977,(R u62 Z3191 62),(R Z5052 u124 124)⟩⟩,⟨⟨⟨(R u66 Z291 66),(R Z5355 u100 100),(R u66 Z291 66),(R u66 Z291 66)⟩,⟨(R u71 Z1158 71),(R Z7812 u44 44),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2304,Z3642⟩,⟨⟨Z518,(R (R Z5530 u100 100) u124 124),Z518,Z518⟩,(R u28 Z1410 28),(R u52 Z2619 52),Z3875⟩,⟨⟨(R u7 Z716 7),(R (R Z5800 u112 112) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R (R Z1814 u67 67) u97 97) u100 100),(R u63 (R u56 Z2834 56) 63),Z4851⟩,⟨⟨Z970,Z6892,Z970,Z970⟩,(R u71 Z2018 71),Z3352,Z5159⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5388 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u96 Z1213 96),(R u62 Z2358 62),Z3710⟩,⟨⟨(R u28 Z558 28),(R Z5667 u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,(R u62 Z1507 62),(R Z2663 u116 116),(R Z4181 u124 124)⟩,⟨⟨Z758,(R Z5839 u112 112),Z758,Z758⟩,Z1893,(R (R u56 Z2902 56) u64 64),Z4889⟩,⟨⟨Z997,Z7038,Z997,Z997⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3428,Z5212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5220 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1018 u92 92) u116 116),Z7089,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,(R u57 Z2093 57),Z3452⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z5397 u112 112),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1235,(R u62 Z2367 62),Z3719⟩,⟨⟨Z577,(R (R Z5678 u100 100) u124 124),Z577,Z577⟩,(R u62 Z1520 62),(R u52 Z2669 52),(R Z4415 u124 124)⟩,⟨⟨(R Z779 u32 32),(R Z5858 u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,Z1905,(R u57 Z2940 57),Z4915⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5275 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R Z7223 u44 44),Z1076,Z1076⟩,(R (R Z2187 u110 110) u122 122),Z3519⟩,⟨⟨(R u71 Z368 71),(R Z5450 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z2452 u112 112) u127 127),Z3776⟩,⟨⟨Z628,Z5713,Z628,Z628⟩,(R u128 (R u96 Z1642 96) 128),(R Z2740 u61 61),(R Z4749 u124 124)⟩,⟨⟨Z882,Z6726,Z882,Z882⟩,Z1948,(R u62 (R u57 Z2972 57) 62),(R Z5010 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5316,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,Z7679,Z1129,Z1129⟩,Z2238,Z3591⟩,⟨⟨(R u66 Z481 66),(R Z5486 u124 124),(R u66 Z481 66),(R u66 Z481 66)⟩,(R Z1390 u92 92),(R u52 Z2561 52),Z3830⟩,⟨⟨Z680,Z5762,Z680,Z680⟩,(R u66 Z1757 66),(R u62 (R u56 Z2783 56) 62),(R Z4801 u100 100)⟩,⟨⟨Z941,Z6869,Z941,Z941⟩,(R u7 Z1990 7),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5086 u124 124)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5361 u100 100) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R Z7850 u44 44),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2319 u61 61),Z3651⟩,⟨⟨(R (R Z540 u67 67) u73 73),(R (R Z5570 u112 112) u124 124),(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,Z1461,Z2639,Z3880⟩,⟨⟨(R u7 Z725 7),(R Z5809 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1822,(R (R Z2873 u120 120) u127 127),(R Z4866 u124 124)⟩,⟨⟨(R u52 Z977 52),(R Z6897 u44 44),(R u52 Z977 52),(R u52 Z977 52)⟩,Z2030,Z3373,(R (R Z5176 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z5247 u100 100),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z1023,(R Z7114 u44 44),Z1023,Z1023⟩,(R u121 Z2115 121),Z3469⟩,⟨⟨(R u7 Z339 7),Z5404,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 Z1245 57),(R u63 Z2404 63),Z3737⟩,⟨⟨Z590,(R (R Z5687 u100 100) u112 112),Z590,Z590⟩,(R u63 Z1571 63),(R u56 (R u52 Z2677 52) 56),(R Z4547 u124 124)⟩,⟨⟨(R u96 Z796 96),Z6213,(R u96 Z796 96),(R u96 Z796 96)⟩,(R Z1921 u69 69),(R u57 Z2947 57),(R Z4945 u112 112)⟩⟩,⟨⟨⟨Z141,Z5286,Z141,Z141⟩,⟨Z1082,Z7267,Z1082,Z1082⟩,(R Z2210 u44 44),Z3546⟩,⟨⟨(R u1 Z389 1),Z5458,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u28 Z1346 28),(R (R Z2477 u44 44) u64 64),Z3789⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R Z5723 u124 124),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R u1 Z1666 1),Z2758,Z4759⟩,⟨⟨(R u66 Z902 66),(R Z6744 u44 44),(R u66 Z902 66),(R u66 Z902 66)⟩,Z1957,(R u63 (R u57 Z3031 57) 63),Z5030⟩⟩,⟨⟨⟨Z267,(R Z5325 u124 124),Z267,Z267⟩,⟨(R u7 Z1139 7),Z7788,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R (R Z2289 u100 100) u112 112) u124 124),Z3609⟩,⟨⟨Z485,Z5495,Z485,Z485⟩,(R u28 Z1397 28),Z2585,Z3840⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5775,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z1773,(R u62 Z2790 62),(R Z4824 u124 124)⟩,⟨⟨Z950,Z6884,Z950,Z950⟩,(R u7 Z1996 7),Z3318,(R Z5100 u124 124)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z5371 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,(R u71 Z1175 71),(R (R Z2342 u110 110) u125 125),Z3671⟩,⟨⟨(R (R Z545 u67 67) u73 73),(R Z5653 u100 100),(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,(R Z1472 u61 61),Z2656,Z3884⟩,⟨⟨(R u71 Z740 71),(R (R Z5821 u112 112) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u52 Z1830 52),(R Z2877 u127 127),(R Z4876 u112 112)⟩,⟨⟨(R u28 Z984 28),Z6911,(R u28 Z984 28),(R u28 Z984 28)⟩,(R u56 Z2047 56),Z3386,(R Z5188 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R (R Z5256 u100 100) u124 124),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨Z1051,Z7144,Z1051,Z1051⟩,Z2154,Z3491⟩,⟨⟨(R u7 Z343 7),(R Z5424 u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 Z1274 121),(R u63 Z2413 63),Z3754⟩,⟨⟨(R Z598 u92 92),(R Z5693 u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,(R u96 Z1581 96),(R u56 (R u52 Z2683 52) 56),(R (R Z4665 u112 112) u124 124)⟩,⟨⟨(R u1 Z814 1),Z6633,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1925,(R u121 Z2957 121),(R Z4959 u112 112)⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z5294 u112 112),(R Z165 u2 2),(R Z165 u2 2)⟩,⟨Z1098,Z7463,Z1098,Z1098⟩,Z2220,Z3564⟩,⟨⟨Z452,(R Z5466 u112 112),Z452,Z452⟩,Z1378,(R u57 Z2512 57),Z3805⟩,⟨⟨Z652,(R Z5734 u112 112),Z652,Z652⟩,Z1723,(R (R Z2767 u118 118) u125 125),(R Z4777 u112 112)⟩,⟨⟨(R u66 Z906 66),(R Z6760 u44 44),(R u66 Z906 66),(R u66 Z906 66)⟩,(R (R Z1974 u110 110) u118 118),(R u121 Z3059 121),Z5042⟩⟩,⟨⟨⟨Z288,(R Z5338 u124 124),Z288,Z288⟩,⟨(R u7 Z1146 7),(R Z7799 u44 44),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R (R Z2294 u100 100) u112 112) u124 124),Z3620⟩,⟨⟨Z503,(R Z5521 u100 100),Z503,Z503⟩,(R u28 Z1404 28),(R (R Z2611 u118 118) u122 122),Z3868⟩,⟨⟨(R u7 Z710 7),Z5790,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1791,(R u63 (R u56 Z2827 56) 63),(R Z4843 u100 100)⟩,⟨⟨(R (R Z967 u67 67) u81 81),Z6888,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,(R u71 Z2012 71),Z3335,(R (R Z5136 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5378,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u56 Z1198 56),(R u62 Z2351 62),Z3691⟩,⟨⟨Z551,(R (R Z5661 u100 100) u124 124),Z551,Z551⟩,(R (R Z1496 u94 94) u125 125),(R Z2660 u116 116),(R Z4003 u100 100)⟩,⟨⟨(R u71 Z748 71),(R Z5830 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1871,(R u56 Z2888 56),(R Z4883 u112 112)⟩,⟨⟨(R u52 (R u28 Z988 28) 52),Z6931,(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,(R (R Z2079 u100 100) u120 120),Z3424,Z5204⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z5264,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R (R Z1070 u69 69) u81 81),(R Z7167 u44 44),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,(R Z2162 u44 44),Z3503⟩,⟨⟨(R u71 Z364 71),(R Z5446 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u28 Z1300 28),(R (R Z2448 u112 112) u127 127),Z3760⟩,⟨⟨Z609,(R (R Z5700 u100 100) u124 124),Z609,Z609⟩,Z1591,Z2719,(R Z4701 u124 124)⟩,⟨⟨Z873,Z6705,Z873,Z873⟩,Z1931,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4995 u100 100) u112 112)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),(R Z5301 u124 124),(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z7561 u44 44),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2225,Z3581⟩,⟨⟨(R u66 Z477 66),Z5475,(R u66 Z477 66),(R u66 Z477 66)⟩,Z1386,(R u121 Z2535 121),Z3823⟩,⟨⟨Z676,(R Z5745 u124 124),Z676,Z676⟩,(R Z1734 u2 2),(R u62 (R u56 Z2774 56) 62),(R Z4787 u100 100)⟩,⟨⟨(R u66 Z910 66),Z6858,(R u66 Z910 66),(R u66 Z910 66)⟩,(R u7 Z1981 7),(R u62 Z3192 62),(R Z5071 u124 124)⟩⟩,⟨⟨⟨(R u66 Z292 66),(R (R Z5356 u100 100) u112 112),(R u66 Z292 66),(R u66 Z292 66)⟩,⟨(R u71 Z1161 71),(R Z7823 u44 44),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2310,Z3644⟩,⟨⟨Z519,(R Z5540 u124 124),Z519,Z519⟩,(R u28 Z1414 28),(R u52 Z2620 52),Z3876⟩,⟨⟨(R u7 Z719 7),Z5802,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1816 u67 67) u100 100),(R u63 Z2836 63),(R Z4852 u112 112)⟩,⟨⟨Z971,Z6893,Z971,Z971⟩,(R u71 Z2019 71),Z3353,(R Z5163 u124 124)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5390 u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u96 Z1219 96),(R u62 Z2360 62),Z3712⟩,⟨⟨(R u28 Z560 28),(R (R Z5670 u100 100) u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,(R u62 Z1509 62),(R Z2664 u116 116),(R Z4247 u124 124)⟩,⟨⟨Z762,(R (R Z5841 u112 112) u124 124),Z762,Z762⟩,Z1895,(R u57 Z2933 57),Z4890⟩,⟨⟨Z999,Z7048,Z999,Z999⟩,Z2083,Z3437,Z5214⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5223 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z7103 u44 44),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,(R u57 Z2095 57),Z3454⟩,⟨⟨Z334,(R Z5399 u112 112),Z334,Z334⟩,(R u57 Z1239 57),(R u62 Z2368 62),Z3722⟩,⟨⟨Z579,(R Z5681 u100 100),Z579,Z579⟩,Z1553,(R u56 (R u52 Z2671 52) 56),(R Z4495 u100 100)⟩,⟨⟨(R Z783 u32 32),(R Z5864 u124 124),(R Z783 u32 32),(R Z783 u32 32)⟩,Z1911,(R u57 Z2941 57),(R Z4919 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5277,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R Z7244 u44 44),Z1077,Z1077⟩,(R (R Z2188 u110 110) u122 122),Z3531⟩,⟨⟨(R u71 Z369 71),(R (R Z5452 u100 100) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1339 u94 94) u122 122),Z2463,Z3778⟩,⟨⟨Z629,(R Z5715 u124 124),Z629,Z629⟩,(R u128 (R u96 Z1652 96) 128),(R Z2741 u61 61),Z4752⟩,⟨⟨(R Z887 u2 2),Z6731,(R Z887 u2 2),(R Z887 u2 2)⟩,Z1949,(R u63 (R u57 Z3019 57) 63),Z5015⟩⟩,⟨⟨⟨Z247,Z5318,Z247,Z247⟩,⟨(R u7 Z1132 7),Z7724,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2239,Z3594⟩,⟨⟨Z482,(R Z5488 u112 112),Z482,Z482⟩,(R Z1391 u92 92),(R u52 Z2563 52),Z3833⟩,⟨⟨Z683,(R Z5766 u124 124),Z683,Z683⟩,(R u66 Z1758 66),(R u62 (R u56 Z2786 56) 62),Z4807⟩,⟨⟨Z942,(R Z6874 u44 44),Z942,Z942⟩,(R u7 Z1992 7),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z5090 u100 100)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5363,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1171 71),(R Z2320 u61 61),Z3663⟩,⟨⟨(R (R Z541 u67 67) u73 73),(R Z5575 u124 124),(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,(R Z1469 u61 61),Z2651,Z3881⟩,⟨⟨(R u71 Z733 71),(R Z5812 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u52 Z1824 52),(R Z2874 u120 120),Z4868⟩,⟨⟨(R u28 Z978 28),Z6898,(R u28 Z978 28),(R u28 Z978 28)⟩,Z2041,Z3382,Z5178⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R Z5252 u100 100),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨Z1032,Z7122,Z1032,Z1032⟩,(R u121 Z2121 121),Z3471⟩,⟨⟨(R u7 Z340 7),(R Z5406 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1248 57),(R u63 Z2407 63),Z3738⟩,⟨⟨(R Z593 u92 92),(R (R Z5688 u100 100) u112 112),(R Z593 u92 92),(R Z593 u92 92)⟩,(R u63 Z1572 63),(R u56 (R u52 Z2678 52) 56),(R Z4583 u124 124)⟩,⟨⟨(R u96 Z798 96),Z6273,(R u96 Z798 96),(R u96 Z798 96)⟩,(R (R Z1922 u69 69) u97 97),(R (R u57 Z2948 57) u61 61),Z4946⟩⟩,⟨⟨⟨(R Z162 u2 2),Z5288,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨Z1084,Z7278,Z1084,Z1084⟩,(R Z2212 u44 44),Z3547⟩,⟨⟨(R u1 Z398 1),Z5460,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u28 Z1347 28),(R Z2478 u64 64),Z3799⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R Z5725 u112 112),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R u1 Z1672 1),Z2761,Z4762⟩,⟨⟨Z903,Z6749,Z903,Z903⟩,(R (R Z1971 u110 110) u118 118),(R u57 Z3033 57),(R Z5034 u124 124)⟩⟩,⟨⟨⟨(R Z268 u2 2),(R Z5328 u100 100),(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u7 Z1141 7),Z7790,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2291 u112 112) u124 124),Z3610⟩,⟨⟨(R u66 Z486 66),(R Z5497 u124 124),(R u66 Z486 66),(R u66 Z486 66)⟩,(R u28 Z1398 28),(R (R (R Z2607 u116 116) u118 118) u122 122),Z3854⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5777 u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z1787,(R u62 Z2792 62),(R Z4840 u100 100)⟩,⟨⟨Z952,Z6885,Z952,Z952⟩,(R u7 Z1997 7),Z3319,(R Z5113 u124 124)⟩⟩,⟨⟨⟨(R u7 Z310 7),Z5374,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1177,(R (R Z2344 u110 110) u125 125),Z3672⟩,⟨⟨Z546,(R Z5655 u100 100),Z546,Z546⟩,Z1487,Z2657,Z3885⟩,⟨⟨(R u71 Z742 71),Z5823,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1831,(R u56 (R u52 Z2879 52) 56),Z4877⟩,⟨⟨(R u52 (R u28 Z985 28) 52),Z6912,(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,Z2052,Z3388,(R Z5196 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z5258,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨Z1053,Z7158,Z1053,Z1053⟩,(R Z2157 u44 44),Z3498⟩,⟨⟨(R u7 Z344 7),(R Z5429 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1282 u73 73) u81 81),Z2423,Z3756⟩,⟨⟨Z599,(R Z5694 u100 100),Z599,Z599⟩,(R u96 Z1582 96),(R u56 (R u52 Z2684 52) 56),(R (R Z4667 u112 112) u124 124)⟩,⟨⟨(R u1 Z817 1),Z6653,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1927,(R u121 Z2961 121),(R Z4964 u124 124)⟩⟩,⟨⟨⟨Z166,(R (R Z5296 u112 112) u124 124),Z166,Z166⟩,⟨Z1101,Z7482,Z1101,Z1101⟩,Z2222,Z3566⟩,⟨⟨Z453,Z5467,Z453,Z453⟩,Z1379,(R u57 Z2518 57),Z3806⟩,⟨⟨Z653,(R (R Z5736 u112 112) u124 124),Z653,Z653⟩,Z1724,(R (R Z2769 u118 118) u125 125),Z4778⟩,⟨⟨(R u66 Z907 66),(R Z6789 u44 44),(R u66 Z907 66),(R u66 Z907 66)⟩,(R (R Z1975 u110 110) u118 118),(R u121 Z3060 121),(R Z5045 u124 124)⟩⟩,⟨⟨⟨Z289,(R Z5352 u100 100),Z289,Z289⟩,⟨(R u7 Z1148 7),(R Z7808 u44 44),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2295,Z3633⟩,⟨⟨Z514,(R Z5526 u100 100),Z514,Z514⟩,(R u28 Z1408 28),(R (R (R Z2612 u116 116) u118 118) u122 122),Z3873⟩,⟨⟨(R u7 Z713 7),(R Z5794 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1808,(R u63 (R u56 Z2830 56) 63),(R Z4844 u100 100)⟩,⟨⟨(R Z968 u67 67),Z6889,(R Z968 u67 67),(R Z968 u67 67)⟩,(R u71 Z2013 71),Z3337,(R Z5146 u124 124)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5380 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,(R Z1203 u32 32),(R u62 Z2354 62),Z3707⟩,⟨⟨(R u28 Z552 28),(R (R Z5665 u100 100) u112 112),(R u28 Z552 28),(R u28 Z552 28)⟩,(R (R Z1497 u94 94) u125 125),(R Z2661 u116 116),(R Z4043 u124 124)⟩,⟨⟨(R u71 Z749 71),(R Z5833 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1874,(R u56 (R u52 Z2890 52) 56),(R Z4884 u112 112)⟩,⟨⟨(R u52 Z989 52),(R Z7027 u44 44),(R u52 Z989 52),(R u52 Z989 52)⟩,(R (R Z2080 u112 112) u120 120),Z3425,(R Z5206 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R Z5266 u124 124),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z7169 u44 44),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,(R (R Z2183 u110 110) u122 122),Z3505⟩,⟨⟨(R u71 Z365 71),(R (R Z5447 u100 100) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u28 Z1302 28),(R Z2449 u112 112),Z3762⟩,⟨⟨Z615,(R (R Z5703 u100 100) u124 124),Z615,Z615⟩,(R Z1605 u127 127),Z2726,(R Z4703 u124 124)⟩,⟨⟨Z875,Z6713,Z875,Z875⟩,Z1936,(R u62 (R u57 Z2966 57) 62),(R Z4996 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5305 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z7601 u44 44),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2230,Z3582⟩,⟨⟨Z478,(R Z5479 u124 124),Z478,Z478⟩,Z1387,(R u121 Z2538 121),Z3826⟩,⟨⟨Z677,(R Z5748 u124 124),Z677,Z677⟩,(R Z1735 u2 2),(R u62 Z2777 62),Z4793⟩,⟨⟨Z917,(R Z6859 u44 44),Z917,Z917⟩,(R u7 Z1984 7),(R u62 Z3193 62),Z5073⟩⟩,⟨⟨⟨Z293,(R Z5357 u100 100),Z293,Z293⟩,⟨(R u71 Z1163 71),(R Z7833 u44 44),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2313,Z3645⟩,⟨⟨Z525,(R Z5549 u124 124),Z525,Z525⟩,(R (R u28 Z1415 28) u32 32),(R u52 Z2623 52),Z3877⟩,⟨⟨(R u7 Z720 7),Z5803,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1817 u67 67) u97 97),Z2863,Z4853⟩,⟨⟨(R u28 Z972 28),Z6894,(R u28 Z972 28),(R u28 Z972 28)⟩,(R u71 Z2021 71),Z3355,Z5166⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5391,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1220,(R u62 Z2362 62),Z3713⟩,⟨⟨(R u28 Z563 28),(R (R Z5673 u100 100) u112 112),(R u28 Z563 28),(R u28 Z563 28)⟩,(R u62 Z1510 62),Z2665,(R Z4307 u124 124)⟩,⟨⟨Z771,(R (R Z5845 u112 112) u124 124),Z771,Z771⟩,Z1897,(R u57 Z2935 57),(R Z4892 u124 124)⟩,⟨⟨Z1002,(R Z7049 u44 44),Z1002,Z1002⟩,(R u57 Z2086 57),Z3443,(R Z5215 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26326 ok26326)
