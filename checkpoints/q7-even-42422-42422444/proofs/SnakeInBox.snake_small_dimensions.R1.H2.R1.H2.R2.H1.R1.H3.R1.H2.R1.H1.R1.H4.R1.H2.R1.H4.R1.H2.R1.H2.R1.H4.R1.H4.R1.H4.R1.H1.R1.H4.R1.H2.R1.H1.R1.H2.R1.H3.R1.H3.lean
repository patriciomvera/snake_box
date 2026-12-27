import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s41487 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522835) (lf 57349) (lf 57349)) (node (lf 12819095707) (lf 8634031073187070640152) (lf 12819095707) (lf 12819095707)) (node (lf 12685058205) (lf 8559955857719852957704) (lf 12685058205) (lf 12685058205)) (node (lf 12691760790363645214744) (lf 891817184522125368) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 13490135177) (lf 3522875) (lf 13490135177) (lf 13490135177)) (node (lf 12282290339) (lf 136352328237110) (lf 12282290339) (lf 12282290339)) (node (lf 125907840344261) (lf 7453178237092054122508) (lf 125907840344261) (lf 125907840344261)) (lf 1876069)) (node (node (lf 1543675923) (lf 3506533) (lf 1543675923) (lf 1543675923)) (node (lf 103915728511117) (lf 1117021364139409484) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044949476249747652) (lf 7453277320681902964756) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16712016073)) (node (node (lf 48932092846103) (lf 136351656099851) (lf 48932092846103) (lf 48932092846103)) (node (lf 1387139475112869924) (lf 134701180977188) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 6375989323) (lf 891797393312776218) (lf 6375989323) (lf 6375989323)) (lf 1108019663920054450))) (node (node (node (lf 1597573) (lf 3244315) (lf 1597573) (lf 1597573)) (node (lf 1253521) (lf 105563585953820) (lf 1253521) (lf 1253521)) (node (lf 12953575599) (lf 936823494652919816) (lf 12953575599) (lf 12953575599)) (node (lf 999920078253867210) (lf 114355115524152) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 95118293049477) (lf 3260743) (lf 95118293049477) (lf 95118293049477)) (node (lf 15637717129) (lf 1117002671233499194) (lf 15637717129) (lf 15637717129)) (node (lf 56630687899719) (lf 792710503989641228) (lf 56630687899719) (lf 56630687899719)) (lf 9003074083391570215076)) (node (node (lf 46731190542357) (lf 3408241) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243499) (lf 1117021365884239974) (lf 4228243499) (lf 4228243499)) (node (lf 129206509478091) (lf 936830092259754004) (lf 129206509478091) (lf 129206509478091)) (lf 1071986469458690218)) (node (node (lf 50031738740763) (lf 16644571147) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339772698647) (lf 1103489672657010736) (lf 31339772698647) (lf 31339772698647)) (node (lf 1712209) (lf 8560054952304818077732) (lf 1712209) (lf 1712209)) (lf 136905708437736))) (node (node (node (lf 2483200005) (lf 3326247) (lf 2483200005) (lf 2483200005)) (node (lf 12013887651) (lf 981890283426496556) (lf 12013887651) (lf 12013887651)) (node (lf 4765294659) (lf 1044909887320686600) (lf 4765294659) (lf 4765294659)) (node (lf 52232909938767) (lf 8560226106682844512324) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 647199) (lf 3178833) (lf 647199) (lf 647199)) (node (lf 129204361732267) (lf 116561118150740) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535120453701) (lf 7674737324360576057356) (lf 44535120453701) (lf 44535120453701)) (lf 128108608643239)) (node (node (lf 117110136316053) (lf 126452897726475) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 1103512759717183496) (lf 1450033) (lf 1450033)) (node (lf 44535388872717) (lf 6494019608349008805910) (lf 44535388872717) (lf 44535388872717)) (lf 16040943823)) (node (node (lf 981886983952629915) (lf 16644104278) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1107989974220062870) (lf 1103496271069052996) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14295916739) (lf 936839987327336486) (lf 14295916739) (lf 14295916739)) (lf 15973728446))) (node (node (node (lf 581639) (lf 3391797) (lf 581639) (lf 581639)) (node (lf 11611185285) (lf 981890283963367476) (lf 11611185285) (lf 11611185285)) (node (lf 55530505183301) (lf 8559955859918876213260) (lf 55530505183301) (lf 55530505183301)) (lf 14899970256)) (node (node (lf 3288473613) (lf 3359067) (lf 3288473613) (lf 3288473613)) (node (lf 24741897609229) (lf 8634031099575349706824) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333810761) (lf 8559964871516177481748) (lf 57730333810761) (lf 57730333810761)) (lf 9076843046387410583718)) (node (node (lf 84023517546404981246148614) (lf 136349911056395) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3959873587) (lf 1103490770289606676) (lf 3959873587) (lf 3959873587)) (node (lf 114912724033677) (lf 8560145016600784257046) (lf 114912724033677) (lf 114912724033677)) (lf 974931)) (node (node (lf 12684861589) (lf 1116978479695626264) (lf 12684861589) (lf 12684861589)) (node (lf 105015911276699) (lf 1103509466953613406) (lf 105015911276699) (lf 105015911276699)) (node (lf 1098995421161226388) (lf 1044928579018096682) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3227913)))) (node (node (node (node (lf 548869) (lf 3326229) (lf 548869) (lf 548869)) (node (lf 14966841503) (lf 136349643096088) (lf 14966841503) (lf 14966841503)) (node (lf 34638576148527) (lf 675614716802023432) (lf 34638576148527) (lf 34638576148527)) (node (lf 1794139) (lf 891820483057057848) (lf 1794139) (lf 1794139))) (node (node (lf 352267) (lf 3277119) (lf 352267) (lf 352267)) (node (lf 15503646887) (lf 136351656362038) (lf 15503646887) (lf 15503646887)) (node (lf 125907571875973) (lf 738667310608580620) (lf 125907571875973) (lf 125907571875973)) (lf 1603338648727339044)) (node (node (lf 10134659219) (lf 3424615) (lf 10134659219) (lf 10134659219)) (node (lf 6936768500368374268044) (lf 1117018066141347924) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044949476249747592) (lf 936830091722686484) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1630363545429098570)) (node (node (lf 48932092846089) (lf 1035930175722176523) (lf 48932092846089) (lf 48932092846089)) (node (lf 103915996995733) (lf 1103489671985922086) (lf 103915996995733) (lf 103915996995733)) (node (lf 7449862223) (lf 7453376403172240179226) (lf 7449862223) (lf 7449862223)) (lf 2007221))) (node (node (node (lf 1335443) (lf 3440925) (lf 1335443) (lf 1335443)) (node (lf 1335331) (lf 8412670146501176623132) (lf 1335331) (lf 1335331)) (node (lf 12819325111) (lf 1071931485487300616) (lf 12819325111) (lf 12819325111)) (node (lf 999919527894007962) (lf 127550328864824) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 774704907479523460) (lf 3408201) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1044931881714614408) (lf 1117012566838296634) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 98531217821732469624815622) (lf 8560081960708442816524) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 61029942616135)) (node (node (lf 83417800140907063963435012) (lf 3391859) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449600047) (lf 1103472077786349576) (lf 7449600047) (lf 7449600047)) (node (lf 129206509461699) (lf 6272586621870053474326) (lf 129206509461699) (lf 129206509461699)) (lf 15906726117)) (node (node (lf 85232590957989897410068490) (lf 954875276826345483) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 93696104730989123407855638) (lf 1103509463866605616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14027448525) (lf 891802890870915108) (lf 14027448525) (lf 14027448525)) (lf 2007229))) (node (node (node (lf 11074084997) (lf 3260715) (lf 11074084997) (lf 11074084997)) (node (lf 29140078338083) (lf 1117004869317263404) (lf 29140078338083) (lf 29140078338083)) (node (lf 13624713411) (lf 6051198665889813790732) (lf 13624713411) (lf 13624713411)) (node (lf 1576312102422429726) (lf 936857580050448454) (lf 1576312102422429726) (lf 1576312102422429726))) (node (node (lf 1302673) (lf 3375445) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 119859653066838) (lf 102816082649251) (lf 102816082649251)) (node (lf 48933703852103) (lf 909804096448970764) (lf 48933703852103) (lf 48933703852103)) (lf 135805324288167)) (node (node (lf 117110136283269) (lf 954846689523597323) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879702701) (lf 1103478675124649996) (lf 11879702701) (lf 11879702701)) (node (lf 1495239061920055308) (lf 792716001547780118) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1076488969238724782)) (node (node (lf 15944730714125) (lf 1053962166686400523) (lf 15944730714125) (lf 15944730714125)) (node (lf 1405154423445291032) (lf 1103496271203270726) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 981901281160872082) (lf 1071947978161717286) (lf 981901281160872082) (lf 981901281160872082)) (lf 3195139))) (node (node (node (lf 1630343) (lf 3522869) (lf 1630343) (lf 1630343)) (node (lf 15369281669) (lf 1117002670830846004) (lf 15369281669) (lf 15369281669)) (node (lf 97926090784102505085681668) (lf 6124994649384040972300) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7181492323)) (node (node (lf 5436219409) (lf 3490139) (lf 5436219409) (lf 5436219409)) (node (lf 1351104630041640972) (lf 136352864321608) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 99135754527527676485877828) (lf 738671708655091732) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7047274597)) (node (node (lf 100615985504407) (lf 954857684640038923) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550840499) (lf 1103478675795738646) (lf 12550840499) (lf 12550840499)) (node (lf 8707854109071898132676) (lf 8560172038198548529174) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 679987)) (node (node (lf 1302559) (lf 8412526029114077249560) (lf 1302559) (lf 1302559)) (node (lf 855787295844221082) (lf 6051162634893771505672) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 52232775720983) (lf 8560226092389193351210) (lf 52232775720983) (lf 52232775720983)) (lf 3178765)))) (node (node (node (node (lf 548875) (lf 3277079) (lf 548875) (lf 548875)) (node (lf 1302681) (lf 1117021360649748504) (lf 1302681) (lf 1302681)) (node (lf 1432179320012783646) (lf 6272631650169745866760) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1558297154224275482) (lf 936857579513495608) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 42334217674757) (lf 3178821) (lf 42334217674757) (lf 42334217674757)) (node (lf 11879637157) (lf 1117021362663014454) (lf 11879637157) (lf 11879637157)) (node (lf 125908377182341) (lf 6494019602851450667020) (lf 125908377182341) (lf 125908377182341)) (lf 128108474425509)) (node (node (lf 10403111059) (lf 3391851) (lf 10403111059) (lf 10403111059)) (node (lf 8707709974640019669132) (lf 136354743484502) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 50032947060803) (lf 7305766418486741418004) (lf 50032947060803) (lf 50032947060803)) (lf 131407546245323)) (node (node (lf 84122774184073) (lf 12886007894) (lf 84122774184073) (lf 84122774184073)) (node (lf 1098981675319574676) (lf 1103512761730449446) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16040730831) (lf 7674755346455666966554) (lf 16040730831) (lf 16040730831)) (lf 7986667575))) (node (node (node (lf 1089541) (lf 3195173) (lf 1089541) (lf 1089541)) (node (lf 3422871587) (lf 1117012564825030684) (lf 3422871587) (lf 3422871587)) (node (lf 12819292319) (lf 882780299661443080) (lf 12819292319) (lf 12819292319)) (node (lf 14832853149) (lf 8560172060188781084734) (lf 14832853149) (lf 14832853149))) (node (node (lf 918828892453707908) (lf 3244363) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1400875) (lf 918844288031883336) (lf 1400875) (lf 1400875)) (node (lf 127007083520195) (lf 909804095509299212) (lf 127007083520195) (lf 127007083520195)) (lf 56631493189671)) (node (node (lf 117108257235091) (lf 3539315) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040468655) (lf 134699301666824) (lf 16040468655) (lf 16040468655)) (node (lf 1053955576194228418) (lf 8781343815899115896854) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 15906676909)) (node (node (lf 120407060603027) (lf 136353132675083) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642742935) (lf 134703730999352) (lf 105015642742935) (lf 105015642742935)) (node (lf 14027432081) (lf 1071946878650089508) (lf 14027432081) (lf 14027432081)) (lf 134156258083004))) (node (node (node (lf 13221601413) (lf 3457325) (lf 13221601413) (lf 13221601413)) (node (lf 10773132750418740527108) (lf 1117018063456993324) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14161600707) (lf 666609714423037964) (lf 14161600707) (lf 14161600707)) (lf 1827035)) (node (node (lf 1433735) (lf 3490133) (lf 1433735) (lf 1433735)) (node (lf 837765199746654370) (lf 136354744238180) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 48933166964745) (lf 8560226075896518934540) (lf 48933166964745) (lf 48933166964745)) (lf 127008828350631)) (node (node (lf 7822230218758660702340) (lf 774704900767711243) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879686289) (lf 1103496267310956556) (lf 11879686289) (lf 11879686289)) (node (lf 114912724082829) (lf 936831191234314262) (lf 114912724082829) (lf 114912724082829)) (lf 909393)) (node (node (lf 1279038238836817932) (lf 136354743771236) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 32439015923739) (lf 1103496271471706186) (lf 32439015923739) (lf 32439015923739)) (node (lf 1531272257522515988) (lf 8560172046994641551398) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3318163))) (node (node (node (lf 79791760533807327459983364) (lf 3178809) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412526040113556504708) (lf 136351522144308) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943860034904068) (lf 7010438364923710062604) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 15369789635)) (node (node (lf 14026940557) (lf 3277151) (lf 14026940557) (lf 14026940557)) (node (lf 97318390292621) (lf 1117018065336041544) (lf 97318390292621) (lf 97318390292621)) (node (lf 110514274869385) (lf 6494019607249497178132) (lf 110514274869385) (lf 110514274869385)) (lf 136904835916005)) (node (node (lf 819742003801809030) (lf 136350984929291) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12282388643) (lf 134700509626394) (lf 12282388643) (lf 12282388643)) (node (lf 8707854107422429315212) (lf 7674755344256643710998) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007251)) (node (node (lf 4228112407) (lf 136352327991320) (lf 4228112407) (lf 4228112407)) (node (lf 12953559227) (lf 7453115184498247565320) (lf 12953559227) (lf 12953559227)) (node (lf 103367511432038939215151174) (lf 96762929283120) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293453)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490073) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1286297) (lf 1116992773615435804) (lf 1286297) (lf 1286297)) (node (lf 106115691405487) (lf 792708307113869320) (lf 106115691405487) (lf 106115691405487)) (node (lf 121510733373595) (lf 1071965570347876408) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 81000834017446539126980612) (lf 3342661) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15637815463) (lf 8043681238323460374586) (lf 15637815463) (lf 15637815463)) (node (lf 8412670170696942895236) (lf 7674611223571009454092) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 130307497435301)) (node (node (lf 14161240211) (lf 3539307) (lf 14161240211) (lf 14161240211)) (node (lf 3288719399) (lf 1117019166055645274) (lf 3288719399) (lf 3288719399)) (node (lf 99740291233317385855918090) (lf 7453376399873705295892) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 131407411962027)) (node (node (lf 1269787) (lf 128655746457706) (lf 1269787) (lf 1269787)) (node (lf 1499191) (lf 1103490771766001706) (lf 1499191) (lf 1499191)) (node (lf 14966972615) (lf 1044919782925336602) (lf 14966972615) (lf 14966972615)) (lf 2023655))) (node (node (node (lf 4630585349) (lf 3211559) (lf 4630585349) (lf 4630585349)) (node (lf 11476967587) (lf 1116991675177533484) (lf 11476967587) (lf 11476967587)) (node (lf 12953575601) (lf 8560181037701221892104) (lf 12953575601) (lf 12953575601)) (node (lf 14832804045) (lf 7674755369545411149892) (lf 14832804045) (lf 14832804045))) (node (node (lf 253963) (lf 3440973) (lf 253963) (lf 253963)) (node (lf 90068884478223274941366282) (lf 1026930679088971848) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1035937878814244998) (lf 1071933684510556172) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 108203214782563847118798918)) (node (node (lf 99516339658901) (lf 3219847) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226791) (lf 1103492968507588616) (lf 12819226791) (lf 12819226791)) (node (lf 1679437) (lf 747680005273993238) (lf 1679437) (lf 1679437)) (lf 7449960551)) (node (node (lf 120409073901723) (lf 136353670029396) (lf 120409073901723) (lf 120409073901723)) (node (lf 855784546461073558) (lf 134705744511032) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5839167571) (lf 855775192826708006) (lf 5839167571) (lf 5839167571)) (lf 16040845503))) (node (node (node (lf 1105927) (lf 3211569) (lf 1105927) (lf 1105927)) (node (lf 15369281699) (lf 1116994974249336884) (lf 15369281699) (lf 15369281699)) (node (lf 8338874188302428700867) (lf 7453151215494289850380) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 14967070879)) (node (node (lf 1695919) (lf 3424599) (lf 1695919) (lf 1695919)) (node (lf 1053944579064422562) (lf 8043699260418551283784) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 44535120437257) (lf 675621311724306452) (lf 44535120437257) (lf 44535120437257)) (lf 135805189808295)) (node (node (lf 30238650343447) (lf 1026906483658555403) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466419) (lf 1103475377126588436) (lf 1466419) (lf 1466419)) (node (lf 121509793849485) (lf 1071939182068695062) (lf 121509793849485) (lf 121509793849485)) (lf 860209)) (node (node (lf 12684861595) (lf 136355146424426) (lf 12684861595) (lf 12684861595)) (node (lf 1414162721943142426) (lf 1103512764549021776) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 117112149942421) (lf 8560081977201117233194) (lf 117112149942421) (lf 117112149942421)) (lf 3514795))) (node (node (node (lf 10268778629) (lf 3391803) (lf 10268778629) (lf 10268778629)) (node (lf 10847144912192639614982) (lf 1117021362528796724) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111747289283) (lf 7674521151578461880332) (lf 117111747289283) (lf 117111747289283)) (lf 15504007331)) (node (node (lf 1450129) (lf 3375461) (lf 1450129) (lf 1450129)) (node (lf 130303739125901) (lf 136353132757068) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035269) (lf 765693306419363860) (lf 128107132035269) (lf 128107132035269)) (lf 16712016103)) (node (node (lf 31337759301653) (lf 136351521865739) (lf 31337759301653) (lf 31337759301653)) (node (lf 6863008549520194945170) (lf 134701180715044) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5436465223) (lf 747682204297248794) (lf 5436465223) (lf 5436465223)) (lf 2023603)) (node (node (lf 1302679) (lf 1117002668951797784) (lf 1302679) (lf 1302679)) (node (lf 12953559221) (lf 666607515399782408) (lf 12953559221) (lf 12953559221)) (node (lf 48934106603545) (lf 891809489148756016) (lf 48934106603545) (lf 48934106603545)) (lf 3244303))))) (node (node (node (node (node (lf 90117) (lf 3178773) (lf 90117) (lf 90117)) (node (lf 14966579355) (lf 1117009266021662744) (lf 14966579355) (lf 14966579355)) (node (lf 12684992669) (lf 6124994647185017716744) (lf 12684992669) (lf 12684992669)) (node (lf 12691760790363645214744) (lf 909831583300042808) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 7379382255801213173892) (lf 3162431) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15503515811) (lf 1117002670965063734) (lf 15503515811) (lf 15503515811)) (node (lf 112713432342661) (lf 8559982881516640485388) (lf 112713432342661) (lf 112713432342661)) (lf 57731139264581)) (node (node (lf 1812111379) (lf 3539301) (lf 1812111379) (lf 1812111379)) (node (lf 130304007577741) (lf 1053958868151484500) (lf 130304007577741) (lf 130304007577741)) (node (lf 936859236700815496) (lf 792714904183635988) (lf 936859236700815496) (lf 936859236700815496)) (lf 1117020816129425608)) (node (node (lf 31337759285257) (lf 105565598990347) (lf 31337759285257) (lf 31337759285257)) (node (lf 1387139475112869908) (lf 1103509463061299236) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 7449731147) (lf 84668301377562) (lf 7449731147) (lf 7449731147)) (lf 2040053))) (node (node (node (lf 1204359) (lf 3277083) (lf 1204359) (lf 1204359)) (node (lf 1581209) (lf 136352328024092) (lf 1581209) (lf 1581209)) (node (lf 12953575583) (lf 74772696727560) (lf 12953575583) (lf 12953575583)) (node (lf 999920078253867162) (lf 1044949469739221048) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 112710479093893) (lf 3293511) (lf 112710479093893) (lf 112710479093893)) (node (lf 15637815433) (lf 1117004870256787514) (lf 15637815433) (lf 15637815433)) (node (lf 56630687883331) (lf 7453277316283856453644) (lf 56630687883331) (lf 56630687883331)) (lf 9003074085041038983332)) (node (node (lf 46732801155093) (lf 3457393) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468971) (lf 1103458883646619656) (lf 7449468971) (lf 7449468971)) (node (lf 120410282221763) (lf 8560226080294565445652) (lf 120410282221763) (lf 120410282221763)) (lf 1071986469458493610)) (node (node (lf 50031738707987) (lf 918844280247222283) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638307680295) (lf 1103490772168654896) (lf 34638307680295) (lf 34638307680295)) (node (lf 5436448841) (lf 792723698129174564) (lf 5436448841) (lf 5436448841)) (lf 16712106216))) (node (node (node (lf 4630683653) (lf 3162411) (lf 4630683653) (lf 4630683653)) (node (lf 15235113123) (lf 136352328155180) (lf 15235113123) (lf 15235113123)) (node (lf 5033730115) (lf 1071931485487562760) (lf 5033730115) (lf 5033730115)) (node (lf 52232909938719) (lf 1044942872669519940) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 647215) (lf 3211601) (lf 647215) (lf 647215)) (node (lf 102815948431523) (lf 981901279884951636) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933166964805) (lf 891789697939456012) (lf 48933166964805) (lf 48933166964805)) (lf 131407277777095)) (node (node (lf 99516339626117) (lf 702645106632753163) (lf 99516339626117) (lf 99516339626117)) (node (lf 3288719405) (lf 1103463281961631756) (lf 3288719405) (lf 3288719405)) (node (lf 1495239061920104516) (lf 765694403783507990) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 16040943791)) (node (node (lf 981886983818403986) (lf 16643702795) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9076653868811560468630) (lf 134703328460868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14295916691) (lf 91265371144230) (lf 14295916691) (lf 14295916691)) (lf 135255903944894))) (node (node (node (lf 1122439) (lf 3424565) (lf 1122439) (lf 1122439)) (node (lf 15369347237) (lf 1035933479491911732) (lf 15369347237) (lf 15369347237)) (node (lf 55531042054213) (lf 8781316788803793485836) (lf 55531042054213) (lf 55531042054213)) (lf 1859683)) (node (node (lf 5435957261) (lf 3391835) (lf 5435957261) (lf 5435957261)) (node (lf 26941055082509) (lf 1117009269242888264) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933703852041) (lf 8781325800401094754324) (lf 48933703852041) (lf 48933703852041)) (lf 9076870068535266164902)) (node (node (lf 84023517546408279848181766) (lf 105564660097068) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3691405347) (lf 1103496267847827476) (lf 3691405347) (lf 3691405347)) (node (lf 130306155323533) (lf 7453367393773962166294) (lf 130306155323533) (lf 130306155323533)) (lf 974899)) (node (node (lf 12684861581) (lf 7822194189957278826520) (lf 12684861581) (lf 12684861581)) (node (lf 105015911211163) (lf 1103512766159634536) (lf 105015911211163) (lf 105015911211163)) (node (lf 9003002017000365523092) (lf 1071950177184972842) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260681)))) (node (node (node (node (lf 155655) (lf 3162391) (lf 155655) (lf 155655)) (node (lf 12953313437) (lf 1117012564556595224) (lf 12953313437) (lf 12953313437)) (node (lf 11732412989545260630046) (lf 8559964864919107715080) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 52232909840411) (lf 909834881834975288) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 614411) (lf 3309887) (lf 614411) (lf 614411)) (node (lf 127005875298467) (lf 1117012566569861174) (lf 127005875298467) (lf 127005875298467)) (node (lf 125908377247941) (lf 8560027917512914272268) (lf 125908377247941) (lf 125908377247941)) (lf 1603336999258325028)) (node (node (lf 10403094675) (lf 3457383) (lf 10403094675) (lf 10403094675)) (node (lf 8707709976289488486564) (lf 1117019165652992084) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044949476249731208) (lf 81369766494228) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1630363545429098538)) (node (node (lf 10330573011789929414664) (lf 136351925198906) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 99517816152213) (lf 1103490771497566246) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027448523) (lf 891797394520850458) (lf 14027448523) (lf 14027448523)) (lf 2023543))) (node (node (node (lf 1597587) (lf 3473693) (lf 1597587) (lf 1597587)) (node (lf 2617548835) (lf 8634031075386093895708) (lf 2617548835) (lf 2617548835)) (node (lf 12819325103) (lf 7305793433487435923464) (lf 12819325103) (lf 12819325103)) (node (lf 1810651) (lf 130849266401336) (lf 1810651) (lf 1810651))) (node (node (lf 918820095555379332) (lf 3457353) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 127554490237064) (lf 1117018064396517434) (lf 127554490237064) (lf 127554490237064)) (node (lf 98531217821735768226848774) (lf 855760899175546892) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 61029942616103)) (node (node (lf 83418980732527781374738436) (lf 3424627) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702699) (lf 1103473177297993736) (lf 11879702699) (lf 11879702699)) (node (lf 129207314800843) (lf 6493947550754970746902) (lf 129207314800843) (lf 129207314800843)) (lf 15906726093)) (node (node (lf 102815008792731) (lf 981896874993221643) (lf 102815008792731) (lf 102815008792731)) (node (lf 93696104703966975552176150) (lf 1103512762401538096) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14027448521) (lf 909817289648832548) (lf 14027448521) (lf 14027448521)) (lf 1941725))) (node (node (node (lf 13221568645) (lf 3309867) (lf 13221568645) (lf 13221568645)) (node (lf 55528894275619) (lf 1117009267363840044) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161584323) (lf 6124985642184786214924) (lf 14161584323) (lf 14161584323)) (node (lf 1576312102153994270) (lf 8560226107782356140102) (lf 1576312102153994270) (lf 1576312102153994270))) (node (node (lf 1433745) (lf 3391829) (lf 1433745) (lf 1433745)) (node (lf 129204361715875) (lf 16644571222) (lf 129204361715875) (lf 129204361715875)) (node (lf 57729796874311) (lf 8560199054298754662412) (lf 57729796874311) (lf 57729796874311)) (lf 128108608413863)) (node (node (lf 6641530511650192507012) (lf 83571944112152) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751783085) (lf 134699570102284) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724082885) (lf 792716003695263766) (lf 114912724082885) (lf 114912724082885)) (lf 909417)) (node (node (lf 1279038238836817932) (lf 136354072682586) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 171527639580696) (lf 134703462678598) (lf 171527639580696) (lf 171527639580696)) (node (lf 1744981) (lf 7453340380972290916390) (lf 1744981) (lf 1744981)) (lf 3227907))) (node (node (node (lf 1122313) (lf 3359031) (lf 1122313) (lf 1122313)) (node (lf 125906229502117) (lf 1117004869854134324) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 6272568601973985820684) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 6913024067)) (node (node (lf 9731940489) (lf 3539291) (lf 9731940489) (lf 9731940489)) (node (lf 1351106279510409228) (lf 8412697192288196706376) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 99135754527527676485877768) (lf 747678905762365460) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7047274569)) (node (node (lf 6715326495144419672198) (lf 981879282806915083) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12148170915) (lf 134700241190934) (lf 12148170915) (lf 12148170915)) (node (lf 8117504253868195217548) (lf 7453376400973216923670) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1666396739890462770)) (node (node (lf 2080595991) (lf 1116991673835356184) (lf 2080595991) (lf 2080595991)) (node (lf 855787295844155546) (lf 6272523563778688778248) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 48934106488855) (lf 1044928579018358826) (lf 48934106488855) (lf 48934106488855)) (lf 3195149)))) (node (node (node (node (lf 286739) (lf 3293463) (lf 286739) (lf 286739)) (node (lf 1581215) (lf 1116987276057215004) (lf 1581215) (lf 1581215)) (node (lf 1432179319744348190) (lf 6493992579054663139336) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1558297154224209946) (lf 108857557303352) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 42334217805837) (lf 3195205) (lf 42334217805837) (lf 42334217805837)) (node (lf 11208532105) (lf 900825491073204282) (lf 11208532105) (lf 11208532105)) (node (lf 8412670172896167502018) (lf 765688906225369100) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 125909316706469)) (node (node (lf 12013723795) (lf 3441003) (lf 12013723795) (lf 12013723795)) (node (lf 8707709976289488437388) (lf 136354877718614) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 58829979623499) (lf 7453367392674450538516) (lf 58829979623499) (lf 58829979623499)) (lf 131407546245291)) (node (node (lf 10268893321) (lf 119859653066763) (lf 10268893321) (lf 10268893321)) (node (lf 1098977826827436180) (lf 1103478677137915946) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 13893198023) (lf 8560199061995336056858) (lf 13893198023) (lf 13893198023)) (lf 2040055))) (node (node (node (lf 872488965) (lf 3227941) (lf 872488965) (lf 872488965)) (node (lf 6644097059) (lf 1117018062383251484) (lf 6644097059) (lf 6644097059)) (node (lf 7084410014100092207262) (lf 8560172030501967134728) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1810645) (lf 7674737355146901635140) (lf 1810645) (lf 1810645))) (node (node (lf 253969) (lf 3342667) (lf 253969) (lf 253969)) (node (lf 58826892337187) (lf 954873085050912840) (lf 58826892337187) (lf 58826892337187)) (node (lf 127007486189767) (lf 936825693676175372) (lf 127007486189767) (lf 127007486189767)) (lf 65428391780423)) (node (node (lf 99516339626131) (lf 3252619) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 1103486371437723656) (lf 11745452199) (lf 11745452199)) (node (lf 1053962173398221003) (lf 6272631657866327261206) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 15906480301)) (node (node (lf 120409073885339) (lf 1026937269984591883) (lf 120409073885339) (lf 120409073885339)) (node (lf 135802505322663) (lf 134704133701688) (lf 135802505322663) (lf 135802505322663)) (node (lf 14027399313) (lf 891802892078989348) (lf 14027399313) (lf 14027399313)) (lf 16577847519))) (node (node (node (lf 11074183301) (lf 3506477) (lf 11074183301) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 1117019162968637484) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235342531) (lf 7010429357724455305228) (lf 15235342531) (lf 15235342531)) (lf 1827023)) (node (node (lf 1695879) (lf 3539285) (lf 1695879) (lf 1695879)) (node (lf 1053937981860438178) (lf 136354878455910) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 57729259986953) (lf 1044912086343942156) (lf 57729259986953) (lf 57729259986953)) (lf 135805726941383)) (node (node (lf 7822230220957683957892) (lf 954848888546885643) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751766673) (lf 134699570364428) (lf 106114751766673) (lf 106114751766673)) (node (lf 121509793849541) (lf 82469278122006) (lf 121509793849541) (lf 121509793849541)) (lf 909361)) (node (node (lf 156132597465100) (lf 136354743484427) (lf 156132597465100) (lf 156132597465100)) (node (lf 1414164371814629418) (lf 1103509465611436106) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12544182333624451366932) (lf 1044926379995103270) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3326211))) (node (node (node (lf 9740205138888510980100) (lf 3277113) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1368103) (lf 1117012566435643444) (lf 1368103) (lf 1368103)) (node (lf 112713432342723) (lf 7231799293808627335180) (lf 112713432342723) (lf 112713432342723)) (lf 15369789603)) (node (node (lf 1187977) (lf 3318163) (lf 1187977) (lf 1187977)) (node (lf 103915460059301) (lf 1117019164847685704) (lf 103915460059301) (lf 103915460059301)) (node (lf 128107132035271) (lf 765693304271880212) (lf 128107132035271) (lf 128107132035271)) (lf 128108608659657)) (node (node (lf 819742003734659206) (lf 1035926877187244043) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12282388627) (lf 1103509462390210586) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 936831191771381782) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2007219)) (node (node (lf 6375596055) (lf 7822320290746845429784) (lf 6375596055) (lf 6375596055)) (node (lf 12685107381) (lf 7674476113383164837896) (lf 12685107381) (lf 12685107381)) (node (lf 103367511432038939215151126) (lf 1044931877552980016) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326221)))) (node (node (node (node (lf 1106053) (lf 3522841) (lf 1106053) (lf 1106053)) (node (lf 12953297041) (lf 7379535384781250838556) (lf 12953297041) (lf 12953297041)) (node (lf 106115691405471) (lf 882780298319167496) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610245066955) (lf 936859778536783928) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 81000834017453136196747268) (lf 3162439) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 15637733513) (lf 8412616119798322495546) (lf 15637733513) (lf 15637733513)) (node (lf 8412670172895966150788) (lf 765688908372852748) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9003074085041039229124)) (node (node (lf 7748434236364146507923) (lf 3162479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228259887) (lf 1117021365078933594) (lf 4228259887) (lf 4228259887)) (node (lf 99740291233317385788735498) (lf 891794095985967124) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 131407411765419)) (node (node (lf 50029859676187) (lf 128655746220043) (lf 50029859676187) (lf 50029859676187)) (node (lf 31339772796967) (lf 1103496269324222506) (lf 31339772796967) (lf 31339772796967)) (node (lf 16040714439) (lf 747687701855387684) (lf 16040714439) (lf 16040714439)) (lf 2023607))) (node (node (node (lf 1409392645) (lf 3227943) (lf 1409392645) (lf 1409392645)) (node (lf 12013838499) (lf 1116992774689177644) (lf 12013838499) (lf 12013838499)) (node (lf 12953559217) (lf 7674755336560062316552) (lf 12953559217) (lf 12953559217)) (node (lf 14832803997) (lf 8560199085085080240196) (lf 14832803997) (lf 14832803997))) (node (node (lf 385035) (lf 3457357) (lf 385035) (lf 385035)) (node (lf 90068884532267569981440010) (lf 1035937878343729224) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1035941177416278150) (lf 7305766414088694906892) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 108203214782563847118798886)) (node (node (lf 117108525703317) (lf 3416479) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 1103496267042521096) (lf 16040452263) (lf 16040452263)) (node (lf 44535388921925) (lf 7453232285785140805654) (lf 44535388921925) (lf 44535388921925)) (lf 13503516619794991923246)) (node (node (lf 120409073868947) (lf 136353669611531) (lf 120409073868947) (lf 120409073868947)) (node (lf 1107989974220161190) (lf 134706147213368) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6107603027) (lf 882796790993584166) (lf 6107603027) (lf 6107603027)) (lf 16510730462))) (node (node (node (lf 73735) (lf 3244337) (lf 73735) (lf 73735)) (node (lf 125905692565667) (lf 900825490670551092) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 7674512144379207122956) (lf 1613893) (lf 1613893)) (lf 1827037)) (node (node (lf 927837191354318982) (lf 3178841) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1417261) (lf 1117004871196311624) (lf 1417261) (lf 1417261)) (node (lf 57730333745221) (lf 7010438369321756573716) (lf 57730333745221) (lf 57730333745221)) (lf 9076870068535266394310)) (node (node (lf 47832447000599) (lf 1035913683047514123) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421747) (lf 1103478675661520916) (lf 3691421747) (lf 3691421747)) (node (lf 130305886871693) (lf 7305766419586253045782) (lf 130305886871693) (lf 130305886871693)) (lf 7047094321)) (node (node (lf 14832345243) (lf 136355146186763) (lf 14832345243) (lf 14832345243)) (node (lf 105016045559979) (lf 134705073340504) (lf 105016045559979) (lf 105016045559979)) (node (lf 121510330671253) (lf 891806189405798442) (lf 121510330671253) (lf 121510330671253)) (lf 3383707))) (node (node (node (lf 13490004101) (lf 3440955) (lf 13490004101) (lf 13490004101)) (node (lf 10847144912193109417990) (lf 1116994974383554614) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125907840311491) (lf 675616915825278988) (lf 125907840311491) (lf 125907840311491)) (lf 15772442819)) (node (node (lf 1712273) (lf 3391845) (lf 1712273) (lf 1712273)) (node (lf 103915728511141) (lf 1117012568046256204) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455598217) (lf 8560054943508725055508) (lf 114912455598217) (lf 114912455598217)) (lf 15638257865)) (node (node (lf 48929945346069) (lf 105565331185718) (lf 48929945346069) (lf 48929945346069)) (node (lf 1482805) (lf 1103489671851704356) (lf 1482805) (lf 1482805)) (node (lf 6376005711) (lf 7453232287984164061210) (lf 6376005711) (lf 6376005711)) (lf 1859795)) (node (node (lf 1564831) (lf 1117004867975086104) (lf 1564831) (lf 1564831)) (node (lf 12953559213) (lf 7231790284410349322248) (lf 12953559213) (lf 12953559213)) (node (lf 48934106505241) (lf 8560199074089963962416) (lf 48934106505241) (lf 48934106505241)) (lf 3260687))))) (node (node (node (node (node (lf 155653) (lf 3195157) (lf 155653) (lf 155653)) (node (lf 12819095703) (lf 1035911484024733720) (lf 12819095703) (lf 12819095703)) (node (lf 7084401006900703232156) (lf 675614714654539784) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1549287205854838808) (lf 104459510726712) (lf 1549287205854838808) (lf 1549287205854838808))) (node (node (lf 106507) (lf 3211583) (lf 106507) (lf 106507)) (node (lf 12282355879) (lf 1117004869988352054) (lf 12282355879) (lf 12282355879)) (node (lf 125908377215173) (lf 738667308461096972) (lf 125908377215173) (lf 125908377215173)) (lf 57731139018789)) (node (node (lf 1812127763) (lf 3359079) (lf 1812127763) (lf 1812127763)) (node (lf 103915460010125) (lf 136353669627988) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560226109437932765320) (lf 8560081965106489327636) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1925227)) (node (node (lf 48929945329673) (lf 102263641784378) (lf 48929945329673) (lf 48929945329673)) (node (lf 1387137825643986964) (lf 1103478676869480486) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6375989319) (lf 1044919782925074458) (lf 6375989319) (lf 6375989319)) (lf 2007269))) (node (node (node (lf 1335431) (lf 3293467) (lf 1335431) (lf 1335431)) (node (lf 1581201) (lf 1117002669220233244) (lf 1581201) (lf 1581201)) (node (lf 105015911309487) (lf 999873890375630856) (lf 105015911309487) (lf 105015911309487)) (node (lf 999920078253801626) (lf 1071971067906097208) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 112711552835717) (lf 3342663) (lf 112711552835717) (lf 112711552835717)) (node (lf 96768164659336) (lf 1117009268303364154) (lf 96768164659336) (lf 96768164659336)) (node (lf 98530627489893313900199942) (lf 7674638245168773726220) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1892455)) (node (node (lf 29139004465157) (lf 3482023) (lf 29139004465157) (lf 29139004465157)) (node (lf 4228243495) (lf 1103463281693196296) (lf 4228243495) (lf 4228243495)) (node (lf 129206375243971) (lf 1044916484390453268) (lf 129206375243971) (lf 129206375243971)) (lf 1062978719843958954)) (node (node (lf 85231410240267290920763402) (lf 1053952271081603083) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638307581975) (lf 1103496269726875696) (lf 34638307581975) (lf 34638307581975)) (node (lf 12396576851988690042896) (lf 792723700276658212) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2007277))) (node (node (node (lf 9463472261) (lf 3195179) (lf 9463472261) (lf 9463472261)) (node (lf 8338730055520019054755) (lf 7822320301741961707564) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033746499) (lf 5534689831825006821388) (lf 5033746499) (lf 5033746499)) (node (lf 1576312102422495310) (lf 8560289157077627813956) (lf 1576312102422495310) (lf 1576312102422495310))) (node (node (lf 81605370723245044590002182) (lf 3244369) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129204227498147) (lf 1035944475413495892) (lf 129204227498147) (lf 129204227498147)) (node (lf 57729259987013) (lf 8560181039900245147660) (lf 57729259987013) (lf 57729259987013)) (lf 131407277777063)) (node (node (lf 117108525670533) (lf 819738704125280280) (lf 117108525670533) (lf 117108525670533)) (node (lf 3288702993) (lf 1103472078054785036) (lf 3288702993) (lf 3288702993)) (node (lf 1495239061920104460) (lf 7453250300183650320406) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16040911055)) (node (node (lf 981886983952621714) (lf 1026940568519524363) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 31339772813337) (lf 1103509465208782916) (lf 31339772813337) (lf 31339772813337)) (node (lf 14698569923) (lf 999890383050047526) (lf 14698569923) (lf 14698569923)) (lf 3162371))) (node (node (node (lf 1237127) (lf 3473717) (lf 1237127) (lf 1237127)) (node (lf 12148056197) (lf 1053947878001426484) (lf 12148056197) (lf 12148056197)) (node (lf 55531042086981) (lf 5682272791614206427148) (lf 55531042086981) (lf 55531042086981)) (lf 6913040483)) (node (node (lf 3288473609) (lf 3440987) (lf 3288473609) (lf 3288473609)) (node (lf 1351106279510458404) (lf 1026930672914841672) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 57729796874249) (lf 7453223277486374420500) (lf 57729796874249) (lf 57729796874249)) (lf 9076870067985174806694)) (node (node (lf 84023517546408279781031942) (lf 105564659351563) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691405331) (lf 134700107235348) (lf 3691405331) (lf 3691405331)) (node (lf 121509793800333) (lf 7674728322658879438870) (lf 121509793800333) (lf 121509793800333)) (lf 811091)) (node (node (lf 14832345229) (lf 1116987275788779544) (lf 14832345229) (lf 14832345229)) (node (lf 102816351084699) (lf 5460866824533992112136) (lf 102816351084699) (lf 102816351084699)) (node (lf 1098999269653250196) (lf 8560172049193664806954) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3293449)))) (node (node (node (node (lf 155659) (lf 3211543) (lf 155659) (lf 155659)) (node (lf 1302685) (lf 1117018062114816024) (lf 1302685) (lf 1302685)) (node (lf 1432179320012849198) (lf 8781325793804024987656) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 50033349713947) (lf 936856480001851448) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 1155085) (lf 3350935) (lf 1155085) (lf 1155085)) (node (lf 127005875364007) (lf 1117018064128081974) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747289221) (lf 6272640659568023879692) (lf 117111747289221) (lf 117111747289221)) (lf 1603338648727093284)) (node (node (lf 12013707411) (lf 3342697) (lf 12013707411) (lf 12013707411)) (node (lf 8707655931444491223180) (lf 1117021364676280404) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663051) (lf 999880487445397524) (lf 1663051) (lf 1663051)) (lf 1630363545428901930)) (node (node (lf 10330573028832560988180) (lf 136351924568075) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 103915996881045) (lf 1103496269055787046) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027448519) (lf 8560181047596826542106) (lf 14027448519) (lf 14027448519)) (lf 7986798679))) (node (node (node (lf 1597603) (lf 3490077) (lf 1597603) (lf 1597603)) (node (lf 2885984291) (lf 1117009266290098204) (lf 2885984291) (lf 2885984291)) (node (lf 12819325087) (lf 7453367386077380771848) (lf 12819325087) (lf 12819325087)) (node (lf 14832853205) (lf 1044957166320730168) (lf 14832853205) (lf 14832853205))) (node (node (lf 918828891648401540) (lf 3162443) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 127555161342088) (lf 1117019163908161594) (lf 127555161342088) (lf 127555161342088)) (node (lf 98531217821735768159698950) (lf 882782497342423052) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 57731273252903)) (node (node (lf 83418980840614172431630340) (lf 3473779) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11879702695) (lf 1103475376321282056) (lf 11879702695) (lf 11879702695)) (node (lf 129207314768067) (lf 693636809745448982) (lf 129207314768067) (lf 129207314768067)) (lf 15906726061)) (node (node (lf 120407194837147) (lf 1026932871938015243) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642841255) (lf 134703328297016) (lf 105015642841255) (lf 105015642841255)) (node (lf 14027432137) (lf 90165859516452) (lf 14027432137) (lf 14027432137)) (lf 1941693))) (node (node (node (lf 10000375941) (lf 3375405) (lf 10000375941) (lf 10000375941)) (node (lf 29140078338053) (lf 136350985273388) (lf 29140078338053) (lf 29140078338053)) (node (lf 15235326147) (lf 6272559594774731063308) (lf 15235326147) (lf 15235326147)) (node (lf 12913148743045081579550) (lf 1044943972181147718) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1695889) (lf 3424597) (lf 1695889) (lf 1695889)) (node (lf 129205167055019) (lf 1053962172457893978) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535120453641) (lf 8781559983183671934988) (lf 44535120453641) (lf 44535120453641)) (lf 131407143526599)) (node (node (lf 7822122132367603810436) (lf 136349642588167) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953460911) (lf 1103489670241091596) (lf 12953460911) (lf 12953460911)) (node (lf 121510062301387) (lf 891795194289520662) (lf 121510062301387) (lf 121510062301387)) (lf 7449944145)) (node (node (lf 156132597514260) (lf 136354072313867) (lf 156132597514260) (lf 156132597514260)) (node (lf 1531963) (lf 1103509465343000646) (lf 1531963) (lf 1531963)) (node (lf 48933972254741) (lf 855775194571587622) (lf 48933972254741) (lf 48933972254741)) (lf 3252619))) (node (node (node (lf 40133852209157) (lf 3408183) (lf 40133852209157) (lf 40133852209157)) (node (lf 125905692565637) (lf 8412670159695316156468) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681115941660810297348) (lf 6493929530858903093260) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15504023779)) (node (node (lf 1187981) (lf 3162463) (lf 1187981) (lf 1187981)) (node (lf 97318390292645) (lf 8486484168583169130568) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614661) (lf 747678907909849108) (lf 114912455614661) (lf 114912455614661)) (lf 7047258185)) (node (node (lf 711652314142883974) (lf 1026915279751708683) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12148170899) (lf 134700241453078) (lf 12148170899) (lf 12148170899)) (node (lf 8707800064226900869260) (lf 891795195497594902) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023669)) (node (node (lf 4228112411) (lf 1116992773347000344) (lf 4228112411) (lf 4228112411)) (node (lf 846779546229620890) (lf 6493884492663606050824) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 52232641470535) (lf 891809487940681776) (lf 52232641470535) (lf 52232641470535)) (lf 3244301)))) (node (node (node (node (lf 548883) (lf 3326231) (lf 548883) (lf 548883)) (node (lf 10537345169) (lf 8412526031313100505116) (lf 10537345169) (lf 10537345169)) (node (lf 11732412989545260630046) (lf 747672308692598792) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1558295504352788506) (lf 999907975236206648) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 80999653353768227677749252) (lf 3227973) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15637733541) (lf 136352328269882) (lf 15637733541) (lf 15637733541)) (node (lf 7822338331541218279556) (lf 7305676342096147333132) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 130307766132901)) (node (node (lf 14161207443) (lf 3457387) (lf 14161207443) (lf 14161207443)) (node (lf 1433647) (lf 136355146186838) (lf 1433647) (lf 1433647)) (node (lf 99739700883462732043010058) (lf 7674728321559367811092) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 130307900137643)) (node (node (lf 10268876937) (lf 125357211287563) (lf 10268876937) (lf 10268876937)) (node (lf 9002857884217955877012) (lf 134701583368234) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14966972619) (lf 8781559990880253329434) (lf 14966972619) (lf 14966972619)) (lf 16712130791))) (node (node (node (lf 1409359877) (lf 3309861) (lf 1409359877) (lf 1409359877)) (node (lf 3422904355) (lf 1117019161894895644) (lf 3422904355) (lf 3422904355)) (node (lf 106115691421873) (lf 7674737322161552801800) (lf 106115691421873) (lf 106115691421873)) (node (lf 1810637) (lf 891820484265033796) (lf 1810637) (lf 1810637))) (node (node (lf 385041) (lf 3375437) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 109964048384072) (lf 58827831877675) (lf 58827831877675)) (node (lf 927851487757353094) (lf 76971719983116) (lf 927851487757353094) (lf 927851487757353094)) (lf 61029808136231)) (node (node (lf 117108525670547) (lf 3449251) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 1103489669972656136) (lf 12819226795) (lf 12819226795)) (node (lf 1053962173263995074) (lf 6493992586751244533782) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 1067481769849749676)) (node (node (lf 102815008776339) (lf 1035944469373550603) (lf 102815008776339) (lf 102815008776339)) (node (lf 135802505322647) (lf 16442392632) (lf 135802505322647) (lf 135802505322647)) (node (lf 941365585509941392) (lf 765703199876530214) (lf 941365585509941392) (lf 941365585509941392)) (lf 16577847487))) (node (node (node (lf 13221666949) (lf 3522861) (lf 13221666949) (lf 13221666949)) (node (lf 11611185315) (lf 1117021361991925804) (lf 11611185315) (lf 11611185315)) (node (lf 14161633475) (lf 7231790286609372577804) (lf 14161633475) (lf 14161633475)) (lf 1826975)) (node (node (lf 1433759) (lf 3359063) (lf 1433759) (lf 1433759)) (node (lf 1053944579064430763) (lf 136355146891370) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 48933703852101) (lf 6124994653782087483412) (lf 48933703852101) (lf 48933703852101)) (lf 135805726941351)) (node (node (lf 7822230220957885309060) (lf 85770967367708) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953460881) (lf 1103509461450686476) (lf 12953460881) (lf 12953460881)) (node (lf 130305886871749) (lf 999881586957025302) (lf 130305886871749) (lf 130305886871749)) (lf 7449747505)) (node (node (lf 10537361557) (lf 136354877988966) (lf 10537361557) (lf 10537361557)) (node (lf 1414164371814629402) (lf 134704133767248) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1531270608053633044) (lf 792726996664057898) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3350935))) (node (node (node (lf 9740205143286557491204) (lf 3309881) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10846928735012479320070) (lf 1117018063993864244) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111478853827) (lf 7305586270103599759372) (lf 117111478853827) (lf 117111478853827)) (lf 15772475619)) (node (node (lf 11879456905) (lf 3342687) (lf 11879456905) (lf 11879456905)) (node (lf 95119232770189) (lf 1117021363870974024) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455614601) (lf 7453250299084138692628) (lf 114912455614601) (lf 114912455614601)) (lf 15638257893)) (node (node (lf 1253401) (lf 136351521865735) (lf 1253401) (lf 1253401)) (node (lf 12550824099) (lf 1103475378200330276) (lf 12550824099) (lf 12550824099)) (node (lf 1695823) (lf 8560226081394077073430) (lf 1695823) (lf 1695823)) (lf 2023651)) (node (node (lf 6375858207) (lf 8412616101106624823320) (lf 6375858207) (lf 6375858207)) (node (lf 12685107373) (lf 630578720528236552) (lf 12685107373) (lf 12685107373)) (node (lf 103367511405016791359471638) (lf 1071953475719856176) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3162383)))) (node (node (node (node (lf 1204357) (lf 3162395) (lf 1204357) (lf 1204357)) (node (lf 1286289) (lf 1116994972638724124) (lf 1286289) (lf 1286289)) (node (lf 12953575611) (lf 891787497708126216) (lf 12953575611) (lf 12953575611)) (node (lf 122610245066907) (lf 111056580591672) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 95118293082253) (lf 3211591) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879620745) (lf 8486403096093294919738) (lf 11879620745) (lf 11879620745)) (node (lf 8412670172896167501956) (lf 8560054939110678544396) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 9003074085041039229092)) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 1117019166726733924) (lf 7449485359) (lf 7449485359)) (node (lf 113813212455107) (lf 8560181044298291658772) (lf 113813212455107) (lf 113813212455107)) (lf 129207851638955)) (node (node (lf 50029725442067) (lf 16644571143) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638441930791) (lf 1103509463463952426) (lf 34638441930791) (lf 34638441930791)) (node (lf 16040845519) (lf 765702100364902436) (lf 16040845519) (lf 16040845519)) (lf 16577781943))) (node (node (node (lf 2483134469) (lf 3260711) (lf 2483134469) (lf 2483134469)) (node (lf 15235063971) (lf 1116994973712465964) (lf 15235063971) (lf 15235063971)) (node (lf 106115624304816) (lf 936823495189987336) (lf 106115624304816) (lf 106115624304816)) (node (lf 14832738461) (lf 8781560013969997512772) (lf 14832738461) (lf 14832738461))) (node (node (lf 385031) (lf 3490125) (lf 385031) (lf 385031)) (node (lf 96218878664867) (lf 136352865189960) (lf 96218878664867) (lf 96218878664867)) (node (lf 1035941177349128326) (lf 8560172032700990390284) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 108203214782563847118569510)) (node (node (lf 99516071190661) (lf 3383707) (lf 99516071190661) (lf 99516071190661)) (node (lf 16040583343) (lf 134699301928968) (lf 16040583343) (lf 16040583343)) (node (lf 44535388921869) (lf 747680007421476886) (lf 44535388921869) (lf 44535388921869)) (lf 16040943847)) (node (node (lf 837756402579759250) (lf 119855827861590) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1107989974220161174) (lf 134702925807678) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6107619411) (lf 891803990382542886) (lf 6107619411) (lf 6107619411)) (lf 16510730430))) (node (node (node (lf 188423) (lf 3309873) (lf 188423) (lf 188423)) (node (lf 125906229436579) (lf 954868686199095348) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042021443) (lf 666609716570521612) (lf 55531042021443) (lf 55531042021443)) (lf 1827025)) (node (node (lf 1187857) (lf 3277145) (lf 1187857) (lf 1187857)) (node (lf 26941055131685) (lf 954873077937373256) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166948361) (lf 7674521155976508391444) (lf 48933166948361) (lf 48933166948361)) (lf 9076870068535266394278)) (node (node (lf 84022336846697872777953286) (lf 1053928081825431563) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959857203) (lf 134700106973204) (lf 3959857203) (lf 3959857203)) (node (lf 121510062301381) (lf 7453340372176197894166) (lf 121510062301381) (lf 121510062301381)) (lf 663601)) (node (node (lf 86322065875085) (lf 8412417942723020161048) (lf 86322065875085) (lf 86322065875085)) (node (lf 105016045559963) (lf 134705744511064) (lf 105016045559963) (lf 105016045559963)) (node (lf 1098999269653364932) (lf 909820588183715882) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3178761))) (node (node (node (lf 10268844169) (lf 3473723) (lf 10268844169) (lf 10268844169)) (node (lf 88859811120685952352403462) (lf 954868686333313078) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377182403) (lf 8559964867118130970636) (lf 125908377182403) (lf 125908377182403)) (lf 15772442787)) (node (node (lf 14027202705) (lf 3424613) (lf 14027202705) (lf 14027202705)) (node (lf 97318390243469) (lf 1117018065604477004) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595131529) (lf 8781415872393642328084) (lf 128106595131529) (lf 128106595131529)) (lf 16712016101)) (node (node (lf 31337759301641) (lf 1035927978913873974) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339638579237) (lf 1103490771363348516) (lf 31339638579237) (lf 31339638579237)) (node (lf 7449747535) (lf 7453250302382673575962) (lf 7449747535) (lf 7449747535)) (lf 1859763)) (node (node (lf 1826975) (lf 954846689658306584) (lf 1826975) (lf 1826975)) (node (lf 12953559197) (lf 7674512142180183867400) (lf 12953559197) (lf 12953559197)) (node (lf 48933972287513) (lf 936845485422542896) (lf 48933972287513) (lf 48933972287513)) (lf 3293455))))) (node (node (node (node (node (lf 286725) (lf 3227925) (lf 286725) (lf 286725)) (node (lf 14966579351) (lf 1053925882802651160) (lf 14966579351) (lf 14966579351)) (node (lf 1564735) (lf 7674521149379438624776) (lf 1564735) (lf 1564735)) (node (lf 1549287205720621080) (lf 1044939574134423608) (lf 1549287205720621080) (lf 1549287205720621080))) (node (node (lf 221195) (lf 3244351) (lf 221195) (lf 221195)) (node (lf 15503581351) (lf 1117009268034928694) (lf 15503581351) (lf 15503581351)) (node (lf 117111478853765) (lf 7453223273088327909388) (lf 117111478853765) (lf 117111478853765)) (lf 1603338648727339076)) (node (node (lf 82814444134824463330082835) (lf 3408231) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 130303739076749) (lf 1117012568583127124) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044945627757707400) (lf 891794094777892884) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 61030076604459)) (node (node (lf 48932092846101) (lf 1026922976333217803) (lf 48932092846101) (lf 48932092846101)) (node (lf 1387139475112755220) (lf 134701314932774) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 7449731143) (lf 8560172040397571784730) (lf 7449731143) (lf 7449731143)) (lf 2007253))) (node (node (node (lf 1597575) (lf 3375389) (lf 1597575) (lf 1597575)) (node (lf 864778000343957648) (lf 1117004868243521564) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 105015911309471) (lf 1044909887320424456) (lf 105015911309471) (lf 105015911309471)) (node (lf 990912328639266970) (lf 122052099637304) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 112711552966797) (lf 3375433) (lf 112711552966797) (lf 112711552966797)) (node (lf 127555161342116) (lf 136351924797498) (lf 127555161342116) (lf 127555161342116)) (node (lf 98531217785703672605851654) (lf 792710506137124876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 57731273482311)) (node (node (lf 46732801187861) (lf 3359091) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468967) (lf 1103464381204840456) (lf 7449468967) (lf 7449468967)) (node (lf 129207314784459) (lf 1071938082557329428) (lf 129207314784459) (lf 129207314784459)) (lf 1071985919098699946)) (node (node (lf 85232590831888008332066826) (lf 136352864723016) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 65425170161703) (lf 134701986283568) (lf 65425170161703) (lf 65425170161703)) (node (lf 114912858317001) (lf 8560081973902582349860) (lf 114912858317001) (lf 114912858317001)) (lf 2007261))) (node (node (node (lf 10000343173) (lf 3244331) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 1117002670293975084) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 5682263784414951669772) (lf 13356277955) (lf 13356277955)) (node (lf 12913148743045081579550) (lf 8781695121958818873412) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1187975) (lf 3342673) (lf 1187975) (lf 1187975)) (node (lf 129205167038635) (lf 136353670496340) (lf 129205167038635) (lf 129205167038635)) (node (lf 40136939708425) (lf 7674755338759085572108) (lf 40136939708425) (lf 40136939708425)) (lf 135805324288199)) (node (node (lf 117110136348821) (lf 900803497418096664) (lf 117110136348821) (lf 117110136348821)) (node (lf 1369121227842879504) (lf 1103475376589717516) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1495237412451287052) (lf 765694405930991638) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16040911023)) (node (node (lf 1286173) (lf 1035947767908483083) (lf 1286173) (lf 1286173)) (node (lf 1405154423445291032) (lf 1103512763743715396) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 14698569875) (lf 1044926379994841126) (lf 14698569875) (lf 14698569875)) (lf 3187075))) (node (node (node (lf 1368199) (lf 3506485) (lf 1368199) (lf 1368199)) (node (lf 15369412773) (lf 136352328220724) (lf 15369412773) (lf 15369412773)) (node (lf 55531042021381) (lf 6051207673089068548108) (lf 55531042021381) (lf 55531042021381)) (lf 7181475939)) (node (node (lf 5435957257) (lf 3473755) (lf 5435957257) (lf 5435957257)) (node (lf 1351106279510458380) (lf 1053952271081717832) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 57730333745161) (lf 7674584206371291693076) (lf 57730333745161) (lf 57730333745161)) (lf 1908841)) (node (node (lf 100615582834835) (lf 900814488306286603) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282405043) (lf 1103512760522489876) (lf 12282405043) (lf 12282405043)) (node (lf 130305886822541) (lf 882787996242837526) (lf 130305886822541) (lf 130305886822541)) (lf 811059)) (node (node (lf 8117414155484147122316) (lf 7379508360984463310872) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 855787295844221098) (lf 5534653800828964536328) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 52232775721031) (lf 7674755355251759988778) (lf 52232775721031) (lf 52232775721031)) (lf 3326217)))) (node (node (node (node (lf 286731) (lf 3227927) (lf 286731) (lf 286731)) (node (lf 12953313433) (lf 1117019161626460184) (lf 12953313433) (lf 12953313433)) (node (lf 1432179320012849182) (lf 693629113164054536) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 1558297154224275530) (lf 107758045659192) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 42334217707533) (lf 3547567) (lf 42334217707533) (lf 42334217707533)) (node (lf 8486322024707295297670) (lf 1117019163639726134) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840311429) (lf 747674507715854348) (lf 125907840311429) (lf 125907840311429)) (lf 128108474425541)) (node (node (lf 14161191059) (lf 3359083) (lf 14161191059) (lf 14161191059)) (node (lf 8707709976289488486540) (lf 136354072313942) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 50033081294923) (lf 1044916484390191124) (lf 50033081294923) (lf 50033081294923)) (lf 1630361895557480490)) (node (node (lf 10268893333) (lf 116561118552148) (lf 10268893333) (lf 10268893333)) (node (lf 1098981675319574692) (lf 1103509463195516966) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14966989007) (lf 8781541976481743814682) (lf 14966989007) (lf 14966989007)) (lf 7986798647))) (node (node (node (lf 873787397950718084) (lf 3522845) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2886000675) (lf 136349911531548) (lf 2886000675) (lf 2886000675)) (node (lf 12819292335) (lf 7674728314962298044424) (lf 12819292335) (lf 12819292335)) (node (lf 14832853197) (lf 1071984262045827128) (lf 14832853197) (lf 14832853197))) (node (node (lf 918828892453732493) (lf 3195211) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 127555161325704) (lf 1117021362931449914) (lf 127555161325704) (lf 127555161325704)) (node (lf 113812943986883) (lf 891789696731381772) (lf 113812943986883) (lf 113812943986883)) (lf 61029808365607)) (node (node (lf 99516071190675) (lf 3506547) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 1103478674856214536) (lf 12819243183) (lf 12819243183)) (node (lf 981897982156300482) (lf 8559982887014198624278) (lf 981897982156300482) (lf 981897982156300482)) (lf 15906676941)) (node (node (lf 102814874558611) (lf 136353133158476) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015642841239) (lf 134703462531128) (lf 105015642841239) (lf 105015642841239)) (node (lf 114912724066449) (lf 1044925280483213348) (lf 114912724066449) (lf 114912724066449)) (lf 1810621))) (node (node (node (lf 11074117765) (lf 3440941) (lf 11074117765) (lf 11074117765)) (node (lf 55528894341157) (lf 1117012565898772524) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729795) (lf 6493920523659648335884) (lf 13624729795) (lf 13624729795)) (node (lf 14967070927) (lf 1044949469739286608) (lf 14967070927) (lf 14967070927))) (node (node (lf 1302663) (lf 3473749) (lf 1302663) (lf 1302663)) (node (lf 129205167022243) (lf 136354073149530) (lf 129205167022243) (lf 129205167022243)) (node (lf 57730333745223) (lf 936825694213242892) (lf 57730333745223) (lf 57730333745223)) (lf 131407143526567)) (node (node (lf 7822230220957885309074) (lf 136349643497496) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953460909) (lf 1103490769752735756) (lf 12953460909) (lf 12953460909)) (node (lf 130306155323595) (lf 909809593067438102) (lf 130306155323595) (lf 130306155323595)) (lf 7449944113)) (node (node (lf 156132597514252) (lf 1053967664244621323) (lf 156132597514252) (lf 156132597514252)) (node (lf 34638576050203) (lf 1103512763877933126) (lf 34638576050203) (lf 34638576050203)) (node (lf 1531272257522516036) (lf 8560145025396877279270) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3260675))) (node (node (node (lf 9739988966106397196292) (lf 3424567) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125906229436549) (lf 1117009267900710964) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115943859833552900) (lf 675616913677795340) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15772459235)) (node (node (lf 11879456909) (lf 3211615) (lf 11879456909) (lf 11879456909)) (node (lf 103915728511147) (lf 1117012567777820744) (lf 103915728511147) (lf 103915728511147)) (node (lf 128106595147973) (lf 8781397857995132813332) (lf 128106595147973) (lf 128106595147973)) (lf 1621353597059760200)) (node (node (lf 819738705199775878) (lf 136350985674796) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12550856883) (lf 1103478676064174106) (lf 12550856883) (lf 12550856883)) (node (lf 8707854109071898132620) (lf 8560181045397803286550) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2007267)) (node (node (lf 6375596059) (lf 1116994972370288664) (lf 6375596059) (lf 6375596059)) (node (lf 855786745484361882) (lf 7231754255613330292744) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52232641372183) (lf 936845484885475376) (lf 52232641372183) (lf 52232641372183)) (lf 3260685)))) (node (node (node (node (lf 548899) (lf 3408153) (lf 548899) (lf 548899)) (node (lf 12953297049) (lf 1116991674103791644) (lf 12953297049) (lf 12953297049)) (node (lf 106115691405495) (lf 6494019600652427411464) (lf 106115691405495) (lf 106115691405495)) (node (lf 122610379350219) (lf 1044943972181000248) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 81000833945388945089052676) (lf 3260741) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879637129) (lf 7822320309438543102010) (lf 11879637129) (lf 11879637129)) (node (lf 8412634141899923931268) (lf 7453250294686092181516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 128108474179749)) (node (node (lf 12013756563) (lf 3506539) (lf 12013756563) (lf 12013756563)) (node (lf 3288719403) (lf 1117018066544001114) (lf 3288719403) (lf 3288719403)) (node (lf 99740291179273090748661770) (lf 8560172037099036901396) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131407411962059)) (node (node (lf 84122707067016) (lf 126456722931723) (lf 84122707067016) (lf 84122707067016)) (node (lf 1098981675319459988) (lf 1103489672254357546) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16040714443) (lf 8560226083593100328986) (lf 16040714443) (lf 16040714443)) (lf 16712130743))) (node (node (node (lf 2483101701) (lf 3162407) (lf 2483101701) (lf 2483101701)) (node (lf 11208532131) (lf 1117021360918183964) (lf 11208532131) (lf 11208532131)) (node (lf 12953575613) (lf 891787498916200456) (lf 12953575613) (lf 12953575613)) (node (lf 1810589) (lf 8560181070686570725444) (lf 1810589) (lf 1810589))) (node (node (lf 647185) (lf 3391821) (lf 647185) (lf 647185)) (node (lf 90067113590792198824411146) (lf 981894682815184968) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8486430125394151096454) (lf 1044912086343680012) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 65427854647335)) (node (node (lf 117110136283283) (lf 3187075) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452267) (lf 1103490769484300296) (lf 16040452267) (lf 16040452267)) (node (lf 1053962173398212802) (lf 738672806019235862) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1957999)) (node (node (lf 120407194820755) (lf 1053958868151468043) (lf 120407194820755) (lf 120407194820755)) (node (lf 135801968320663) (lf 134705073340472) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728595) (lf 792724797640802342) (lf 1728595) (lf 1728595)) (lf 16577716415))) (node (node (node (lf 13221798021) (lf 3178801) (lf 13221798021) (lf 13221798021)) (node (lf 12148056227) (lf 1116992775226048564) (lf 12148056227) (lf 12148056227)) (node (lf 15235375299) (lf 7305577262904345001996) (lf 15235375299) (lf 15235375299)) (lf 14967070927)) (node (node (lf 1695903) (lf 3408215) (lf 1695903) (lf 1695903)) (node (lf 1053944578930204834) (lf 7822338331533634011208) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57729796874309) (lf 6493929535256949604372) (lf 57729796874309) (lf 57729796874309)) (lf 131407143297191)) (node (node (lf 1237015) (lf 981870486713761803) (lf 1237015) (lf 1237015)) (node (lf 864788446912544912) (lf 1103466581033435156) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 112713566560397) (lf 1044917583901818902) (lf 112713566560397) (lf 112713566560397)) (lf 860241)) (node (node (lf 10537361549) (lf 136354877718539) (lf 10537361549) (lf 10537361549)) (node (lf 1414164371814563866) (lf 1103509466014089296) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1531272257522401300) (lf 792726998811541546) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3482023))) (node (node (node (lf 9740205143287027277830) (lf 3359035) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10847144907794593103878) (lf 1117019163505508404) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907571876035) (lf 7453160222693544607756) (lf 125907571876035) (lf 125907571876035)) (lf 15504007363)) (node (node (lf 14026940553) (lf 3514795) (lf 14026940553) (lf 14026940553)) (node (lf 103915460059277) (lf 1117009269511323724) (lf 103915460059277) (lf 103915460059277)) (node (lf 128106595147913) (lf 7674611227969055965204) (lf 128106595147913) (lf 128106595147913)) (lf 136904835915977)) (node (node (lf 13745439023113) (lf 136351522545716) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550824083) (lf 1103478676735262756) (lf 12550824083) (lf 12550824083)) (node (lf 5436465227) (lf 1044917583902081046) (lf 5436465227) (lf 5436465227)) (lf 2023635)) (node (node (lf 1302683) (lf 8633977029991542095896) (lf 1302683) (lf 1302683)) (node (lf 12685107357) (lf 5534689829625983565832) (lf 12685107357) (lf 12685107357)) (node (lf 48934106603593) (lf 7453367408067613327408) (lf 48934106603593) (lf 48934106603593)) (lf 3211535)))) (node (node (node (node (lf 1335429) (lf 3195163) (lf 1335429) (lf 1335429)) (node (lf 1581213) (lf 900825489059938332) (lf 1581213) (lf 1581213)) (node (lf 12953575607) (lf 909801896486043656) (lf 12953575607) (lf 12953575607)) (node (lf 122610245001371) (lf 1044946171204288568) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 112711552868493) (lf 3227975) (lf 112711552868493) (lf 112711552868493)) (node (lf 15637815461) (lf 8633977048683239768122) (lf 15637815461) (lf 15637815461)) (node (lf 1630279) (lf 8781415867995595816972) (lf 1630279) (lf 1630279)) (lf 9003056068993060733092)) (node (node (lf 29139004497941) (lf 3309935) (lf 29139004497941) (lf 29139004497941)) (node (lf 3154468903) (lf 1117021365750022244) (lf 3154468903) (lf 3154468903)) (node (lf 120410416455883) (lf 7674755343157132083220) (lf 120410416455883) (lf 120410416455883)) (lf 1071986469458690250)) (node (node (lf 50031738724379) (lf 16644571271) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638441930775) (lf 134701986021424) (lf 34638441930775) (lf 34638441930775)) (node (lf 8781650092566125297862) (lf 765702102512386084) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16712122612))) (node (node (node (lf 4630618117) (lf 3309863) (lf 4630618117) (lf 4630618117)) (node (lf 11476983971) (lf 954868685662224428) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 8560226073697495678984) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 936856480538820676) (lf 1826911) (lf 1826911))) (node (node (lf 385055) (lf 3539277) (lf 385055) (lf 385055)) (node (lf 102816082665643) (lf 136353133625420) (lf 102816082665643) (lf 102816082665643)) (node (lf 1646665) (lf 7453376395475658784780) (lf 1646665) (lf 1646665)) (lf 128108608643271)) (node (node (lf 117108257235077) (lf 9060401163) (lf 117108257235077) (lf 117108257235077)) (node (lf 8781505959783715651750) (lf 1103509461182251016) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 42336231399437) (lf 8560036930209727168534) (lf 42336231399437) (lf 42336231399437)) (lf 131407411994831)) (node (node (lf 981871590655615122) (lf 126450683002891) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1107986125593821334) (lf 1103490773510832196) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14698586323) (lf 909818389160460326) (lf 14698586323) (lf 14698586323)) (lf 16510599358))) (node (node (node (lf 319495) (lf 3375413) (lf 319495) (lf 319495)) (node (lf 12148121765) (lf 105565196566580) (lf 12148121765) (lf 12148121765)) (node (lf 46734412161093) (lf 8191020978444014092300) (lf 46734412161093) (lf 46734412161093)) (lf 1810641)) (node (node (lf 1140957193) (lf 3342681) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131661) (lf 8043735289215570313288) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259970569) (lf 675621313871790100) (lf 57729259970569) (lf 57729259970569)) (lf 8781695141208057757862)) (node (node (lf 84023517438318590189256710) (lf 136349911932956) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557187619) (lf 1103489670777962516) (lf 3557187619) (lf 3557187619)) (node (lf 130306155323589) (lf 855766398478565398) (lf 130306155323589) (lf 130306155323589)) (lf 1657385142991847472)) (node (node (lf 10537312397) (lf 8633778871607937433624) (lf 10537312397) (lf 10537312397)) (node (lf 105015911276715) (lf 134706147213400) (lf 105015911276715) (lf 105015911276715)) (node (lf 1098999269653364884) (lf 93464394399786) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3211529))) (node (node (node (lf 13490069641) (lf 3506491) (lf 13490069641) (lf 13490069641)) (node (lf 11745419427) (lf 981890284097585206) (lf 11745419427) (lf 11745419427)) (node (lf 117111747322053) (lf 6272586616372495335436) (lf 117111747322053) (lf 117111747322053)) (lf 8634112179769926238370)) (node (node (lf 1204243) (lf 3457381) (lf 1204243) (lf 1204243)) (node (lf 130304007577765) (lf 1117019165116121164) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035209) (lf 792714902036152340) (lf 128107132035209) (lf 128107132035209)) (lf 15638241481)) (node (node (lf 48929945346057) (lf 136351656763446) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339638464533) (lf 1103496268921569316) (lf 31339638464533) (lf 31339638464533)) (node (lf 5302214727) (lf 7453277323980437848090) (lf 5302214727) (lf 5302214727)) (lf 1728691)) (node (node (lf 10671579287) (lf 8412670144302153367576) (lf 10671579287) (lf 10671579287)) (node (lf 12685058221) (lf 666607517547266056) (lf 12685058221) (lf 12685058221)) (node (lf 1549287205854937160) (lf 8560226095687728234544) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3326223))))))
set_option maxRecDepth 524288 in
private def p41487 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe9415d88451272221420a4fb58e6615a27b2c1ed00be0e947b244bd80d212f27d9c0fb0b69222e479888a907f03940be8f1e904b209441f4fb18f5e10f27d7c3a11e3d3c3619281ed079e3c3441dc415107624cc4434d3b9f5e34ec1cf8dbe9f5f0e941ce8d4e91672234459481d926e20727d6c5910add3eae015849a9f53080c7d04fa783f2036a7acc02d093539d67ac82ba8ff7012c73a427780be09da062c7fb01893e9607e8fa38b1a036a7d0c0fd1f3f163c06d4f9d869a036a7cdc0891ea53e6644d87dc8fa3016c04587d11ef93e5e40f889c9f2b1ae449489069f2711147bb4f339e6603127c8c31f1e193e3e07e8f349f132274457c939115d3cd619580da8feb016c06287f5126e1f7403980071e21227e0628f3502bd1fe606287f50ff224dc49987dd113e3e242524f8d80ce0cb406d4f8b89b216927c4c00900e53e1e1d28f1e9f0b0e947a94f7b9ef614da7c1c03301313e063f088469ee703942bf8f729efb15dc02d84451ef93dfe02d8f7d899a129a7bdc02701b51ffe3ff80c49ef303143fa89370fba01ca7bbc7070a353dd63f088c49ee7134c3e6c05b0f993dc63fa80c49e233c4413b4929927624a43b54f6d80b63db27b7c7e110b501de02d80769edb00dc0374f3b80b600e426f80709e3f016c79d88f3107e09d400980071e3d3cee02d87e510263cea799cf3304f5222648e88889ed73cdc4104f238032031479187c8909723cc425489592662252452c88d1149209647988248fef1fdc0624f25879e031479281a49ed3016c06f809500e23d9e3f087ec9ecb04140ae42b7879e0ada7b1c089056d21e649d88789e97231c44687f28fe3212c47987f0945703bc17e8f4a93bf277c08f81231455277e500812713bd238e49d88e29ec313cc2da47fd8ffa0312465c93b11953d7e1ae83829d6b0d741ea484390863ad41a34f5d86ba0e02796c0ed1e59201640289390fbd3d6e2c880da906f03ac41b4f5186ba3d427acc0c51e4621127abc93710853d56499883a8fc324cc3f04f4f80be3d3a7a9c05d018a3cd40b24f5187023be41ea4877927a21da755c0471d553d3e01a806e8fd724e43f54f4d8d123c5e3b58f1711f13d2e02780a89e9324e44224f339e6620ea7a0c05f1e813cbe06280970fea24dc3f44837808a02a23eac045008e079a3e8c8a5018a1f543ff47c7906e20fc3e387d10fba228c7974f478ff203123e6c0c50fea1fe43e387cd0fba227c797cf2f00e53d16499889e9e8720fc47988a29e8308bc13b4f3f83be089a79ec4450bde12b2407c05d01ca05f406287f50ff21f1c3e687dd101e3cee037800502b9216649c88589e73162c06d4f319e62031279bc933101d3cd64078f3392661fe2798c7fb1d4e057242ec7d110b93cbe00484a69e5b077c4914f2b90e2202e49b880a9e1301bc0628f090fb9208e48e88229e373c6c41b4f2983d60572793c937106d207e49c881e913724dc44d4f25903e3c8e49c87f69e2b031478a87fc9e4304240b548119022247441e4f1f82ba01bc78ec80b1e3724dc3ee4f199272201278bc93d124d3c5613a8f138fa220fa488c93b12213c4641f80c50fa21ff2787c33505a93c3611782749e1704440e24857868e031442b8f09926e1fd2491c04d01511f5e3eb89229e0f099c75f4f058b321982781c78708fe18e42ee4ef99df221da780c19f0399218649d88609dff1e2477f45f18f1a12842f84eff86ce0e4277ec7970f3d3bee11e802e90d724f44354ef9927a217a77bc78706d205041c84ef58b761742779c15b07511e7e3c1879e925724ac3b54ef19052233649a88cc91c3238449e882690331e4c3de47d98fb220623edc7db11c2183a777c8e911ee21fa776c8c91dd724f44704ee98c223b9e3b588e5126a24aa772c8c911ab24f446a4ee387d20fac1ba82d29dc30e0c76fc82910c724d44314edd8b7a184276dc029005619fa76cc243066e0b4a76bc3fd0f613b5619a82d09da70ccc1694ed18c721cbc24585689d9f1cac31785270ad13b362fb8ecb8b72173a764c01d00561252763c3e907da08e4762c33505a50bce11c82f305a13b0e20e83e89cfb113c73e4ec18b26113c29b4ebf8f120fe41c74ebd831e3aee084814a9d732bf43748afe9d6f3adc61e84cb186d3ade7568c3f099e30d275ac93710ad3ace1fa83ec9d6324dc4414eaf87f61ec2756c4e1099230e225ac06909693aae03180f3032a020a000c009000a00042bc84c90bd612940af8ea991423a9e48e88109d4b12dc751c6bf0d8e1e02750c3f306d20e3a74fc0d3005d08f611d823d0f013a76034859309693a6e2ca85369d3303cc0fc8193044d3a5e2ce80da9d2b043c2e44e938c6a15ba748c7950f4123b649b88ec9d1f063c746c10902993a2e31a85729d13290c1fa8a948f471e0c3d14e878f061e4c3cf4e8588763a0e07c83569d03169444d8937118139fe3c987990e0539f62c9852e9cf7197c3d84e798f12099c3514e73889239ca73bc58d00d213b422384b69ceb018c07b84fb010539ce2a58e718b1614ba737c58d09ea12d2736c26f04ba00ba735c63d08061ec2734c63d0f61399e19b82d49ccb08fc16848fb927623ea731c7711cc31ccc72fc6350f61397628986149cb71b5c7294e598b5616cc06d4e57823206fa72ac5c10b8600ba729c23f06660a3a728c5bd0c1d) (ReplayFast.packedGroup 6 0x22ec415508580be228c7a28f131e8e003c13b50838116160c47b508181da036a83fc7ad0f5e15a283ec62f0c4d41ee02880aaa0f314cc29b84491d1541de3f5889c994b039c06f80e5194941d622284d320e7129c838cf9900e541be0fe80fb1f3d41b602e85ef125e3aa40b2506b8072039426f8072a0d319d438f5067808a02aa832c3310b221d226aecd3b1ab9418e0888fb69c070e941d08e02a0c3194c32880db004606fa82fc1ff022206f282ec61d1cad416e1cf815ca0b307c41d2815ca0af042c0fb81d5037941562238ffe9f7f1ca47df5053837a070408c8620a0a31f740394f3f81f210ec79f4f15810e017c19281ed1e29413e2f48164a09b00dc0394fc38cfa3f0a825c02b021a043c25e90498d9a1b4c3c0443b887603e479681df009a0c0c17e80ab201e18e43c3903aa08f0cbc1ab50458f361eea821c45308a21e02792c08906423c92820c401071d39d60448321079e39d281fcf1b04ed3d961d28f65102209d27f6cfed07a540f62268494a07710ec3d850398b1a12da80ec1df20393f561818fd4a06f2454472860ea06b0cbc07c843906ad40ce2dd860ea06301a406d502f86621ef2816c367071d40ae27784b6a053019410280daa04f00cc26c854100e240967b38096a0471cac39250218e821eea80fc66f0d3540760c78226a0370e747c84fa780ca3e9a80cc0df006601ba80bc3231e8d40562be88f6a0270824219441b8836036a808c32f04123e8274bc2091d2d403e0a68155021a0e3a806c44109493f1610280651f89402e0b6802b096940261d08f28a00f0e6413d5005876a0ebc3c050038b3212f274bc33d1d2d400603b8f750b493ffe2cc84b49fa73f4c7c84ffd903a069a7fdc35d07a53fe62a080969fef0e642194f7785be3dda7fac58d09691f3e0af8ea70f9d3c360768f0c9fe700b424b4ff18f061ec27f7c5ef02c93fb6440876a9fd704cc12b802e9fd317340954f6b82be3dac0d34fd99fb210ca7f3c44709793f961178f271eae09d415d8399079a10ca7f1c6a509793f8631c87b09fbf08f41384fdd8fc201ca7edc7d310bd3f6619e87ba9faf3ef40554fd58ac602b27e9c83d10e60f1a7e8c33d061b166c06d4309861a1eb41844fcf821e3c0a7e6c44709de12627e5c04f01da0c147e3c1e301513ee60148113072209c27d2c3a11f2220447944f93867a036a7c5c7e100ed3e0e078856101593e0622384989eff1cb41874f77812a1fc415c4f7381120b7411688429e3b3c740374f719f0201ca7b4c1e303ca1ec2226c44d08961e02183c3071f8d3cf60f788f69e6701bc78e8f289e2319c40174f0d9f7a16d21e0c04d03be3ee21dcc3b90ef20f0275bc27b1d5b3d0c2534843862e210a752c05f1e2124f602f8f32927701a4752493981163dca3e8c57f0fa11f1e03087c6926f017c78642b781120ada49ac0e71f1524ce0458f769263022c7c9464d8b121932497c5811e7924b60428f6892571b9c75b492580d23e9248fc5791efd24760428f829237138c756407380b601ca037c05b00dd01d602d807480e3016c03841a5810e069213ac05f04e9026604280988137021404d42b981120ae20d3c087034d06a604381a88953018425444a780c2129a04ac0850129145e0458516894b018425244ad80c212b2255c061095509e602f827884fb017c13e427b80be09ea0b2c05d02c9057e02e815e82c301740b0416380ba058a0aec05d02b9145604585148a33022c28c4097810a025a15dc0890575146e045851a922b24d44954909926a242246cc93511b121be49a886e91fb24d447e48b7927622da3e5c9330f9520ce4998832900f24cc40348f7926e3dc23e2c9370f8922b649b891a911f24dc4564107911e041a440c88f110121a6447886890ab223c42a482f911e20ba40dc88f103523a647b88e891a323dc46848bd91ee22f2416c8f71059243e49289149217249448548bb924a22ea455c925115523fe49288fe8fa724f43e9490d927a243a482c93d12092236446890c91eb223447a48df911a237a463c88d118d2266446889891e723cc48f487591e621d241ac8f3106923c648e88f091bb247446e4873923a21ca3e4c9390f91224e49c8892906324e4418476b92621daa493c92f0ed52006496876a8fa7249c3b541079002041a00cc7d300311f3e3e780188f971f2c00c47c98f9200623e2c7c500313f261e781ed0642102a7c8c05f1f213ca6082805d1e513bde1f98ef69d231e0c7484e6f80d239ba34ec7850d390e4e3c48392872b1e241ca4e5b80ce396a147c067051d177e3c385de896f01a425b416b80ca05aa0b8c06502e105ce03281728107018c041416f80ca05ba0b6c06502d91a6e3c2869a8d471e14351469f8f0a1a7a350c7850d4117963c385e48bc31e1c2f045dd8f0e17722f1c7870bc50e463c48390872f1e241cb438f8f120e3a3d0c7830f4112e603484b8897701a425d4ea18f123a8274ec44f1d39394e0338e529f8f0c143d84fc5867a3d6a421c84305713c86032818f1e413f0e33d802e910724dc44184129f831cac3d84851924a21427a7c0e51e9d3efe33787249f7b158c73d4fb981da02ac05482271f721ccc1fd830a9f771cbc3d84fb981da02ac0548733060a397a7dbc06503f2064c0b5488587fe2166399830a908b21644224415810e07b41e78325045e)) (q (ReplayFast.packedGroup 6 0x3d7c43388d122f5482e8b88f5ea4131cc413590cf071d481e31a90c4a40b01a403392038cda1b82900c06700ca107c1dc51ff86323a927d7c17d1f5d1f1e3e38276a3fb1dec3bf8244a3f70b64169836f23f30fd41f451f78882130c25251f5845647ce19382769fbb16947ee88c4a3e301140758082a3df166c25b51ed8e7e19d436d51eb8aae47a6224852ea3cf040c0e481a6a3cb1e6c3de51e3863a03847a3461d8c3a07128f0c3f71cd1477e30581a8a3bb07ac0828164a3b701740f987fca3b3115c3c051d7831e05b28eac61f1cf9474e18f827ca3a30cb4178823f05a5473e08a817294db07c40b24a298922014c3504a158b2e1c5c22b853093ff243c47349e9921a217a4eec9e913fe27740918a2893ff047c09389fe93d327a450a812114d9473603280da9dd30d840cf8ee8a39723840e751c9812646a28e3c3f10f6147163cc87baa387118c3b1c6670d0d1d863b0876322e947063cd841f0f7d46fe2df865d0c46415c86651bd83f6446286fc66f1f7e437c38f51bb8a4e15c28cac66d232946e62a191b7917a240286ac69d0d36015c86a449d8cce127438451b586da04dc1ca51b38cce23e44868708a3631ce43348708a35f100c39980a7061d46b623b8489005d46ae0408196a353074c77885d49f5700747d551a780a202c28d2cc151b76131c6de51a39b6a36fc3838dc8a343199c34490d1a1a2240a8cfc25f061140fe81f8072a33b378465b82df1be5466e15a815b1a514666090917aa32f19d439e8726a32b1bcc34d4c79880e1ef2639d19518f214ec63951958a7a14fc6b25193924e464646885cea31f2344493518d8c7a15ba8c5c8ff10c946261ad811f0705461e1ad8382a30b143c2888f22a307199c34451818a261c228bfc667056a1c2a8bec5130c1d3bce3c88ef2a2f716e42fc85d09dcb1e440ad85f9024217cc77285d0a2f3199c15a91778a261c3a8bac5d122e70e0c8b8c86911a545be31f87bea2db0ad41ec870b22d7243c43e516991fe1a1a83ac57f20e90f1e1e388750fc943163c490c4a2cf22041ea516585c20f628b1c03300e23d9c48e516180a202b28afc24104861e028aec78104860fb28add0d9080602aa8acc57f088a12b47c4851a8f8b017c11587c4a057111c81551578b06111435a84aca2ab041444f51538116160447b5151864a07d47a34251845609428a7c13d072d453610083e30379452e07c910c8aab18d42aa87b0a29303e48a3c1fd01b5451670784d91c41450e2cd84baa28316342da513f86560bb489ec23905a144ee6f68e01227307ec1978439086544de0248082a26b199c34551338a7a14ec62a5131919a244a897cc5d02fe3112896c7270e5614ba895c59b0f7544a607d80ed18b541c62bc84cd20e212aa677c319063a33ba893c0330a7a025a6b3c4e309b2359a892c05302a1448e36b828ea2431c1c28b511f83d604140d2511d865e10ca88dcf6701293fa60218fe8a2330cd406d51179d8239f488ac72b0e41444e2e68600900b13742e6880500e144460808105188d2016402812aa21f045c0e2510d83f6036a44fc05d113d442e02b802e9ec708b41708f62a2130d4c1fd8733013e0c3a422c317068e21147b151078d421cbc39880b0a20b0c5c11682dd0571440e2c386a9094d44060ff811102e543fe2cc84baa1bb164c86e50fd86ce10041c850fb84020f8c19a8432a1f30f8c76a50f78126152484381d0a1eb0c0c879c0ef015943c66e1839f1a7943be33286889e9b19947a650ed82720e42875c141072143a631987b0a1cf18cc2ee4155821606f20a7c155003a053a872c77b0d35438e2df8f02a1c316fc2ee50df866e0bca86ec44f096d436e37e87a0893b1a1c47e89128927124c010849ca1b303c405650d780a2155c86ac4490929434e3ba869ca1a321a41c050cf8efa1a82866c62d0b7e177a865c5bf0bc543261338392a18f0fe41338396a18b0fe43d850c386ce0e4a860c3f9072142fe24586a0a17b3be47af50bb858e3aca85cc5a10cc142de337871ea16b18bc2938620a16718c485450b18102142a855c5230c4142a60d98622a14f19cc01750a591ca23342e850a3890215ca850c893118542460a285e29e2319cc78849d78b7e18824cbc7770c4125064a088eb105e021c0428997043e429a4e3c08b01121c324dfc3f50f6126d610e820d01b526260a3839492e704ec2ef495b90a221f24a0d0a1137e271c328895b0c4a18843b887770ef61efc3dd833d2152080419e894101160214044874112e61c4c8408c9692e7080439287b107b6428c829495ba14a26d43288087010a42ac84887bf0f761c444eb87830f62265c4c483f907fa21fc4b9895b105a42be09381d0a15b215417450aba15a165c85550ada1221eea855c749067a42443df50a98e92164433050a7839e256a852d0910ca216fc31186210f0e1efc3dd8201067a165c3a487170e221e043d883e1022e06f4851c3fd132d26fe043808b0c2a16f44df50a1810e022c3158633138e422c4da509f90ee209a84ec2c70e41426e337869c9313021c044840707ae10744c45099858e0f9a84bc8bb11cd42561ae83d8a12708e41694e03811602248474dcb869e10f26aec7b707d134ee6ae8d3b1c06372a848c79313ad423e333870ea11b165c3a4508b8b761852844c087011602140e58545210f) (q (ReplayFast.packedGroup 6 0x2436043808b01122134775890d0e1a46c4387873712821d948e2861512cf19444e247959c06093c85689188def26a437b89670e66268c38089b08def26a40428089049e0ba4426890d1c064a6c332894125321e543d086f713461cac4d2529b8112021412782e9109a2434701884f11fa1a2437386e912823a4494cc9db0e5626c24b3c9a912ce1c044b8529786de0eea4d5c12322f526a64d489ab0e663a1c4d849ab9d0e25c24d4c6ed010e022c0428089049e0ba4427884d10c623f4775890d0d121a3470187650ece118c30a8385023a26a439589b7219a27224d4c9ab219a26a294ace8712f11c0638087a2a5271d742a25291811602243a9870ca51f1be4748528d883a1ef2945c41f23c94a262e6812c9f8f03b47e352878efa1b82942c66f0e521a72941d12d0e414a061b483f307d112a622084a8a4ff03c4057527d8b2e0cdc38d87488f8f41cc3e351d3845e474a93dc05302a549e62329134a4ef18cc2ef4bf7830e2fda93ac6ed0dd62c72917c4cd1c4124ae917892aa4670fb41768ec6923748bc61f891b188148be919922ea4e71ba43768af2a23700cc88d461d82321872938c0c3018209d44088162a4df133c3568279107a210475388a502c60304255526d84560c9413a506781d6419a935c047021206440a652698b7e188a933c20302a9499633c802ea4c7111c7fa4515888614ec28a52618d8647ba92fc0f709fe020a769c23f1da54976192839d1279446e06f911b00dd496e0ea8e56a03b07e4076901ca08b4114219520987fe482292cc72b0cf6149438f5257846e0a3a92ac2c70615494e02880a897ff2ffc0be8cdea14313542a080e30af211048508e8123ed492e46285a4a14313542a0803f01c617e423490a10b49490602584fd010548d67578226a3e71ad48f948338fda20cc12952318c72178a915c1d7015548962dd85cea2ab187c0df42f387b60bca89dc39921f537b62e48780929717bc17d8e1480b30164031894b1bda05dc0bd8c229bdb37b40328063180a13446a9494ba48244ec6f68059023a0194031865d1846065c61285e7129544ee9208ded09a201946a98ded09a2018c6f68059023a01940cb865d1c4e17bc4a54e1583e638062f7815e9bdb37b402c806500d235340bb8063023a492c70981970cba380470a4fcb8a9639cc7c3d0cd0929388671084d909be392a710ce3309ca38da704c4df177d38062f4894a9bdb01a40318c1c9bb71a6c6d4c77b0bc50f0679f8f2d05f20f026c0c4cb245530ee3ee806e98370b8c04c4985845609d249fc3f7037d15764698869070d0bee40a88f50c95016625f80270036016492082fb127e15743198494927f01a4031838d871a307426e8e08871b13442618c1a85f7490402c84bf00d2018c6858c231c2648c42638e0e80b30164920423381ca0c6447b889f0fba00140374059846601a491282fb1c4212fc033806500c60164013801b130a342c7098d531b8637c42c284c7246a07cc2f7831901ca383c49f88f7054a1fa434b8fcb071a125c65a82db137b14e448e498580d2489471084bf01a2033c033806500c613742688e091a0e37b46a68dbd175e30ec07281f302fe17a418c8f1f1f0e252c15283991c02088c34b84331cf60fd41c642339c4212fc06980c700d2018c1198c1d18462cc42f384c3183630ec2da80cf018e008c00d8e7b03c22614113920702952616111899092ab133c26d8c2a85f7018c17d8bf905f625542688d0a92ab01a468342fb9c42494c92087a90f5a0d0406880cf018e01a4033806512aa078481d8e85044e0bbc1fa82fb060205d482b89851a9a36f46d48ddb195e360401b822b063e037c7998f65073244ea4c2c06700ca16142688d531b8632d46ef8d8303e617bc04280df22a92556068806900ca018c011801b183a30142f781e11d0a25541ff83f502a646fc82b8985137a067c6075253897e01a4031924124aa30746118b310986494c60d5255a48212fc03492351c262ebc26e92531c1148d692084bf098e134491a8e0f24a730ec73d524180d24904925d24b2492384a928d2511c6a139c71b525189ba137c726524d898e134c2688e42a4872f2426c8bbea467134426684d31c9d3886919924309a213349268e20a49f08bc752524da466490c268865d1c4d0e3600d8025071a09c291ad2351785492e2689247899a3882921d23300d2490c923924989c63842923c0691c253d0618f8f40a48719749214c3b81a6031c61d52458e7a41a2921c0691c2948ce919924180d2018c60e8c2309923082919c65d246548fe61c84c3186548f600a84aca4772cf42678b36a47321741a35155863e455291bc73d0f7948d6013801b0f0e1e1424c523380c63092918c027003615742ed84949877157c2da4bf3987614fc5f94e698f0a1cbc734522fa45e138c2728e4ca45f39242738e4a8467018c5fc4231846608c43e9522d91423d147538f47001a057a915c4c5185d48a6336869c8dc70c947c346df8dc61dd436f52278e663aba912d22509ce134470b52259c26134c71452238e66029c2b95221888a1452839c017000e41ca90fc03900e211ac90ec8930fbd486e33286868be316e42f85077a0ee025a90cc7311d5d485e39887b0a1a343448775215912611a2909c27d10220592908c7970f4139a62008e68a41f18c43d8520d8246) (ReplayFast.packedGroup 6 0xefa96dc0d5044d4b3e1fb81b3259d4b667699296a2e745cc4d552d78332073296ac7930f75151e2a391b70d154b4e02780b0a3b311548ec52d18126151a967c6230ee21ec2966c24f01260ba2965c86907094b262cb80daa58f0fc41b7841707d14b163ce9296a587013c05552c1a3160e1295dc901120621a446892bb07094afe2c58660a57b098c18552bb8ed2175295cc8d10bad4ade22b867ea56b171c0dd8622a5671de44d452b18b1614c2957c429255b1e6c3df52ab88ca3b2a954c44f0b2614c24a1c9430f7d4a9e75983e7040206fa8a8d15121154a9629b858b0ae525a6017814b12d14a8e3768af4a12318e42469090a5430fec7f8529f9dde0f6294ec669222d4a6e015802102a14a66487908ea52b00a40e25293823a0e0a2d7c5af01b54a2622b8536a4b710a43cd87c2a4ab1e6433686e4a4a31754926c8d11201488e2cb8337244548be3cc86e4a4470b640168536a32b12048ca51e3877a477e0ff8111037d475e12386a0a11310748445131a26217428dfc2630d4546ee1a78263062542e63c790b892573a543c0491b9256246a776c5bb21163bb42e75145a28a308a8adc86311c945562318bc2a2a32384857514b8eda1ec28a0d0951df23d72896c4a10d71448e1ae918ea22f2454489870ea1db118c7664fed86ba1e343328feca1d7120c2b950df891e434613686a0a173245448950b783ee036a856c88107b142a611f833305b142263e087bf0f3249f2843c0cb01920b6401481bca0e31e4c3df506d8216054a830c6e921a13f760738fdc9fd709947f54f7781c23dda792c1ed1e4939d60f68e749f7304247dc48438112210a82dc0432511413e04291e2a097017c8a8464b8af6192a813c0e720e13fe60f9906c9fab080c8304f65864a3d92772c59b209520fe18c883e8fa3039c3e84ed98b4248ba761c72d24a9306e01e8c1a9b03134c6c04e65a49a49426f3c7ad21bd36560f791de9b2318bc8dd4d898c6646fa6bec1f3209d094601b82509af7038c7fc4c9f81fa450264cc32f229532562dc8ee4992307c482d4c8d81c6409a15bc321056d24ce2c18932926315fc498464d83ea1932497c061125d24b6019892c92b318c44ac45158aee1452640c20322a9277e20090ec93bb18f491149cf83f2475a4e4c3f921d5271637490ee936f0cec89149b381e2456a4d6c0f11fa9247606f891c93530fc476149a58e5242da30ec2030c390bce19a82f2934704e487e499b840641724cac7191db1264e1998e649307013c138496d8eee1efa4b5c5330a6216fc4b4c4490bc5259e2998531005a115485482d692cb165c3d587bb0f821ddc1f1862292bb0cdc3e0495b8d6a1f1a4acc1b30c49255e3d687ab0366254e311877f07d925460438089212925263d58660909b167437bc33701b51bc63bc87bc83974a540e586f70de2021c045863f109a25243098651139125263788087010a23ac417821f12a11bde94a81cb109a18fc043808b1292184c47388bb0ded2526394872d03964a540428089129222fc42a865112ce261c4b54949a52a072c42686f7843e4a5437b81cb109a1ca4042808b0a8e255c111872d0a72053c11280af12da27742328953023e25224abc08b010a1bdc2a3845b0e5a1eac04380890bca439c0fe8f2d0b7e496c640871518fd2136378863f010e022c4cd872d0e5225744268eeb0c2619444c941cba52a072c4ac89570de2021c044899b13061cb4394835d12ba256c1ec49598dee1eac045808512b242e42a2495992b21ca439688bf10aa2576042808912ca261c4ca49598de2257437b87ab010e022c04286610b42151484381ce92af1bc43d687ab12ae06cc31186250efe0fb438a899a92af1bdc29c89570de2266a4abc0870116021404489570e221c4c64b81d71af9255e4ab821d0e5a1eb404280890f761f043bc842b06ae25641f681d7193e1d546484959810e022c1f187151b2a1d546bf49578e5a021c045808512ae1eec8e287c10ef21dd43cd8941085625641f187151ca632046bd8d911b2a1ad486c80f11b12006c2c691bc92b325043d6808501121c9c1f6911703ae326464f8c950b161ad48968c8d005a0a3a4abc72d010e022c04280890e221c4c3a187411bce325c6be90d901e206ac00d80da92871de41f341cba52a1bc437b87ab010e022c04286610b4203ec109821f0446151445f882f1286255c0e58951839e25720e5c08b010a1bdc2d08545117e215441785390f56021c044872d0e5202bc4b4811d039625644a88987849e0ba24b4c087011602142ef85e5219a395c7398c80928714e494a85cb029e25a439680af12da048c093894292db022c0428089189a1c5462c496992ba277c8444957810e021404489b70e5a1ca44b489b3049e0ba4429882d043e073c4a946f18dee25b4043808b010a02244ab8e030e1a46c4387873712821d948e286f10ea2151432888b5138a3bac30a46f18f321cc44b886f10f41255e37b87ab0116021448b88bd0a8a16844748919105e021c330863f0ca2073c3098957043e264a4b6c08b010a02244b6870d1232245c42a88bd25260b9a4b6c085011225b43a982e692db022c0428853117a1d442a246f78dee1cbc4d8890d8dfa1e8a37bc6f70f5a021c0428089135a1ccc395896d139e24341738341132a4a4448c8881087a101c20e83d7130d)))) (q (q (ReplayFast.packedGroup 6 0x10b40d583e892c7199c1fb863714ce2b4c3748739232244c422d846303322af49d185ad0a1a4b3a3cbc3f70f2e25ec4b18ac715aa3bb455f498f88c62b6a4bdc3f70c6e1cd47f8495d88ca2b623cbc79712c64f744bd878914ce290c56a8acb049e199c4c7819913222574540499187ee4d4a4aec99f07ee1e441ad93ad1002239447f8611138a18fc569895d27bd263e5658a4307ee4cbc9f28a81275a213a4bdc96327ba23649aa83f7272e4f549ec8781085210ac4bd866314862a044cf8acb049e1e441ad880127c623fc4e28ad292f72b1c1fb935511b24e5c9ea896327ba1e0433183f727b210ac0d581990c6e267c56a8a6727b6255c9e493e326ae2b4c11e86e90e720e548c893a303ba4eaa4b1c8d9159d1e5e46c935507ee1e0c3cb939727aa4f643c0842b1482263c51f8a5d12c626644bd93b9132129760d5878311b24f6c9f187010cfe007c24c9362947f1e0c3c08a5d27ae28fc5324a5d804a009c998867e947f16ec3c187810cc60fdc9ec842b035606649eb93e327a6298a4c7ca4107ee23643c193970f2e297451f824f07ee4d5446c939727aa1e0433193d90856263c53e8ac10f220d6c2de93e310022b1447f89c494bb4f5c52e4a4187ee23643c193970f2e2b0c5308acd14fe093c5204a7f94fe4c045644a6191b24f5c53053e78ca61f0256cc46315b12576215895d07cd4f9646c83f707d23b141f6821d272e10ac2168025056244643d2895705d2194c04687bb0b2e3a4a9e9c6e90e7246449d1845b0a1a4f4a9f1d3df27c3194c4da53df8f761d144da53dd8b7616f458253db889a115c9e953c982864f229ecd3410f794f5e1fb81d507214d8e9e993630a6d4f560d583f70eee1724013844d08aa4f4c9a2c42b268a0f9a9e9c63712ae4b3e0eb856a92af16c42d480da91b30fdc31b81b30ca20fa476281b912b24b3c215802512ae087446c80daa74f1dfc9d353d18c76177a4ffc9ff1cb94eee9dd83808c271c244ff8612a4cb19dc93253cf88f2178a3b4c7690c214d1e31f9346a78b10a49e253cd84ae099401753cb8f3a0a2433b84b10dc13d2e7a585a4a2630da476383ed072a0ac408e9130a79309941ca53c785621cdc38553c58f364b622d7c7910b5d4f0e8b885d4a70f4e1c42f4fdb9fb60e122d7c15b0b5d4f063c8835b124d4c3e2db930ea77f086c06d53bd86b60f148b953bba31644d29dcc24f260116be2d78610a6030d6c33385b90f22200447f9301230549369269134a76f425c2a147db8fb623e2994c383265217ca9dac0c511e2191a96cc36f25b14d561fb802926a94ece3e988f923054ec60ad85fb094235b29d7c35b078a048c1c153ad86b61e4448a53ab88b614342b55131a2624ea6333870aa2bb457476253a7a12211e49a851a1849e468240bc861102d4e9640c859d20e1236632b851f0c4916be46c85f28b4f169c2d753a3a1164e864ff8708861b01a4186539f8baa49343b1539d8a26150a975c24f25c53bb62898465244a3bb44678199121e4bac1f653979d8a0fb40149396a7373bac47c5399a08612f29cbc02d0b92457a9cad24d0d1945d61ad85bb22e94e4e3c685b923254e462508e4ca71f04540b7538d8f321ef29c5c2670d3d4e2678c889ca70f3bac308426f828609bc1ca53858ef21e828b9c12322e51e5e2148796a707165429853478e6e1eea959d2b3268d4e0611c9348a6ff19b434f53598c1e4d6430a537d83324d329bdc63f0c1d4de60f380ed01594dde2dd8e5ca6eb007c0168494a6e709a4351537188f61a829b7c67304b21a829b6c48126d71bfc34d536987ee0fa41f5837526b94d9e9a883e6a6bb4d749ab536586d2051c1c853638b2a165c96a535983324d629b0c6690e721c2a9afc6eb14ed4d7606882d2a6b74d441f453598c7e4d329abc3f726a200bc9aac1af1d894d4e214879b25b14d461ba8377005d4d3e3398244a69b4acc99f534b95020f144f852a5a54a15c29a4c32b05a54d1e20e8ee307d64d1619b87bca68716743de534187ce26543c0533f883a1efa99ec9a712fe253c1e28058a677112429853258c764c9299cc79d051219b437a86dca66f1b8436e93358b3612d28cac72f23294cce3c2872f23c11e5e3cb836f07ee4b6696c83e6a6631be43d0532f86de10a41f4532d86de10a41f3532b906e1412994c86111ad4ba6224853491b32364472508987e24224974532783aa06fa992c13b0bc94c8e0498ee0a1c318b487053218916177298fc76707094c7633c8780a637013407780a89d8b0fb476283e8a633056c1278d36a62f138426d84cf1c654c563be83e6a6270d6c1e28380a61b218c47e8385261a1a2a770c35b023e0f1477081d0a62319cc12c869ca61f116c2ee530d88b604742f1530b873a244c48486baa613015c02985e2a60f0dbc1f75191a3221d8a8e1c463238646468c88900a60b16ec981c5b9161d4c0637387a2a5ff119477652fd91e6228a97dc1230ba14be631b8660a5ef015c24c52c585124b1297ac0810a114bce31a8660a5e3024c0e952ef80520b4a976c0ed0151259e3b6876f0db525962f78c5e92af1eac4ab896512cd4bae158908ea5d310744a152e7824e4aec89a52b9a57224020dcc1b9085a25b431143a9880e0ea2972c35b0f1e1f4a853c6a30d3a123c85352e386b60e02970d18b070d4b7e1b792dd8f3a) (q (ReplayFast.packedGroup 6 0x47daa3cc0f700c608247cf54778666036aa3ac57f088a129282ac4ed20a9090e16a82d104861c7aa39c1111901201601a8804a8e310dc3d84fef83e63fbaa37c44109861734234546d81e2162c2a880ab004214ba84dc7290dfe426aa35c72d0dfe19bc131869ca8d319bc39052698c5a49a2454c8cb115138161d28e04a8cf1c44298516f880e45baa32c0e500e5518e37d86dea8c32254235545f8cea4272a2ec19f1395516e76f81cca8b31de43bb81b321660fdc6ae545783660fdc1f44ead8b0e08ac75654558e3614c2a29c24f138951463828748a89f131c720544d86ba1f4a828cc150d6a30723e2c0370f8a4142a25c0ab062542661fa9098a8931cc46d486a0a88f42741639314a13b1cb484e5445866e457c8fd51bb87f646ea1e0c7a5078120fe1d0883ea6bb10049ae49738c7625ca9e5c6fb279509be200826ea1bf1ccc86f52238e36488a85fc72f217d3b0e1fa8ec29837038460d4d918e56364264fc4f3193d06c631881b0a7ff1cc49ff53f387e64fca4e7c109139d461604591849faf03c47eb526f8bd649ba798c05d1e6148b619883569fcb0c7c7f2456d80ba48b22b5c56d0f5615aaa21c39d24d93ab635a8ead23e50d4e26c803900e10d2e1a9834b01b5510602a8ec9029950fe3c987bb067a41c2a1ece87152150ee0238082a8730ffc12f838ea86f1e643a387bca86b1a6c98891aca867049c7af543187fe1ec2a17c055092950b60b9836d072150ae07d8f5aa8533c0476f8f5ea84f1ef419b9345284b0fac08b81bea8470894a0c54218ca21f02778c5bb024217447788f00a83f50643de87bf283b10f4a0dc33122915066211842101b5505e2c887baa82b2ffc6858c2302ee354aa09c72113261b929ebce6518624f5c6205411a1ba40e42b4540f82ce0efaa06c7770ef2046aa05c79d05124cda075c0eb0159375e6eb8ac6a8131df43ba83bca80f19cc12c94058502091236ac6d50f01500e2dd85d4a8030c7c3e353ff8ce6096c34e531983ee071294ac05502a1375e55e85f7159515562aa866085cb0ad41724dd59b5e32dc1708de093d327a43854da587ee44c26cec47d0b82178a649cdd51b3a0b8c6494d9fa52a0b42653cddf1be20b7c65a4c9b84120fa2644cc891bae329c1708da49913322416e82e31935322664482df1b3d06c60d89318a7fb0cac1988720a7f70cac16853f9856a0f4a9fbc1ff02d935ee01f8d7aa7eb08e416b53f386d20e425ffcbff030605e460453f183fe04440b553ef8402071253ecb0f14fa2c529f6c449005d4fae080815ea7d30cd416c53e58e0e0ae29f1c4550a5d4f861df83bb040a05b29efc77b0d414f6e2cc84b6a7b30ad417453d7898a30da998c6310b8e06c499893d5a706189a998c6312662188c29881b11d3d4c0e9ee9303160d4f4e0d68622a7931e749b287809a77144c69d53b9888e4da29d9c3bf275704543c053a78996139460e53a38d3a1df43388673072a4e5e099802ea6d30dac1b6802ea6cb0dc49b24f8380a23e0a9b2c373005d08ce02f8232a6c7051c1cb41358c76395401781350bbd4636053918ca6bb04e41cb535780aa12540a8836708994d56086810f0f014d4e39687b0a14718f4851534b86e60eea998c6310c4139d61178e74a633171c3114953880619bc39682c70e424c640d9863112a61ee41f55319a66619bc39682c70e421c942cb852f0892098c35053018e5a4b3e20191318c6e1ec220dc5bd0c29106620c841aa25b006c013806300d2126c2814eed8b8a14c2573c01b004e018c034849b0a0d0dd610f83749403166428449f793ee2802570d2cf225a17f42fc8ae88a3b147474945558ade147683c851d1d35153e2a787b086eb0dd474385550432281e77689f08aab18dc2aa877f0bba267c9d349f795c2281c2fb89f68aab44c42aa4ae18bfa17e45734a01960628042fd8ae0a59f2c1450185fb15c544b64fc85f7141142465258a4d0bf22792776cac70bf22b2a715cb0f0bf2282a1bac21f06e929fe0ad8d4e94c30b8c88d47618eee17722afca53049e29da1bac6370ec21e1c1fb87b10e6a0dd42aa877f0bbe1774848847903aa4da22aac63707ee25ec1f3855505920cdc3de87770bba424423c935c8aab298489643758c6e1d843c383f70f621cd453f8429085a44c43bf837506ee0f7c2ef85dd212209c40b9813b0aaa157c33087b9249a2b646ef8eed1c561c1c70e524d8ef21e7a898c42d08560fdc89680251d8a075493b87770f3e267a896c63712ae36c69f086609b5736746d887071b553dee22384b89ddb295453c8a91162a4c645084ad9a696299a566c6670e112b262cb8f7a958b0ab489b82a694ff29943b04a7d8a262be2532c3f726c9298e02c89a694c300941694a5d82b6354a520d3cd071d263e2dd85b915911e5e232898e8ec31e5c743821f06de0da41ac877f14822b545338ac70cce2b3c9ee821926961d841c08383049e048c4f24761a696217c3e98761024627c2520c651216528fe39c912c9333493491248c3915e230a4b1c667049e0d6c9d945af8b7a16ba4acc4630dda464246cc3f703663b1410e802501b6147c32789588f2f087c31b83f70f2e1db43d887350f321e6c3c9878b11b22b3c9ee896315aa199c5218a8115a6093c1ad89919e2e27124b1c79311b22b3c9ee8ac70f32258c56a497b87ee) (ReplayFast.packedGroup 6 0xb8416e8c6c98cf319c16f8d34abc32b1c511812714cd4f4e31893d29a2b44cc68a4d1fabc2347c29f8c5aabc3150429d8c58abbf077caec55dd9eda3c6c8fa55db80ae126a8b1c0df22c557660268152aaeb01443c287872ae9575e02a8152aaeb1124aba55d5864e1fd2592c15316495576028955caba7227c2b690a5802a1292759ceb304020f9a307c5bb214a183aae8c117037950ee07b943aab9f4f341c955cd899a130461955cb89ae392230bc5530c2e53a28c0c669230157260cf916cab8f0a2415655c58b7604842e855c38c6643128ddc731237557063a487baa743144c9d0860e9cd71ccc73555bf8ef21df436d4e2181261522609c5bd25c92fb637384d31c412fae3be869e97d32fac6098be905ba2fb2609c2df05c2304a943c779250d56f6624868518a93e5e3be83ba982f0fc41f54c11925e3e5c6ca4beb97d630441718c16aa6f1e6433a9536a14f1cbc8535039a1ba40e42b755bb805a00ac1bc55b98e5e1a6a9aec25f26b953462de8513275a244c38451b587f246d26d4c639091636a485f531d8f324c7283ec02b0b8a41f4a688620ab6f147c3278620ab6b19bc01582c706ee42747df8eb30b2e06ec29750d18e6212448684ec3858e0fd476195b3862203bc05555b18ce6096c85f55af8df63a72ad6c4650ec556ae3c2876f0eda1e0c38182990dc9567659f959d17ad3d9e7b3891cab37566c53755a981e644daac2c4cd09b25612ad3c4cd16f95696290871eab471b9438155a18b363e9aacfc5970c415616ac28bccab3b13345e6559b88ca29aaaccc2a31651564e07380e517495636080816084f308ac13c51b78a9246dc346558b9136236a84bd0970c212886510958b2b1a048cac9559780ea56567cc9474ab271e0c50455918aa203c42c585b4ab1f03a41a3558d8f061e24538558b8f061e1c58255898cca3c5e78b8686ab0f1e143c18702ab0b2f1402b955c9443088c510558389ba138c5e04bab864e0c645d55581845655fe18c8276aafb3e6403a557b91ba1802abcc89b112155de2bc8e819d0251d2abac557093555ce2b0907aaae31994972507781c651d429e9076aadf1e143c1878914ea049c519556d83e24faaab5c0e706a5288610c8a20aad314f47ee5567824e2892ab2c2850775558e0938a2eaac31e143c38bc116762f24aafc04b1f0155763c287871f01556e37689f8aaab1e143c187872aa955664f5824f1419555e5168123142d555658486e91615554e0b58029051d554619d83390f7951be3b7876d050e1d1c36e4a5f808651ba510c7870f122b0452f81271441184e2898612aa9f0d74aa6c2b507b1552e39686750e4155268e0941b2515551e6e38d57074a381aa0ec1fd03ee4d329d2c41d274a41c440c83f12839551633a873d0e41550e22a861b0a6d55069aa802eaa7f1e1ca9ec3bb077e08149d9816c9b970fec20f8dcaaa77107421e5539a0fa499c3104c798e6e31e2a9bc73d0db53fce00f8ff2aa6b1bec1555533809a02c2a98c73d251554be13187310d394c8631c9320a8371674a0d552d8b3a16548344c9b8406326aa95c7990e7a1b7251fc6eb147d54a63c28f690ace1cc48b055279ede3db2a92c7870c5a1ec2a91c62b0c6e06faa4bc63b292d03ae02280ea8fb716ec33384650d0e144c3ed552180aa17728bec5bd22f9547e39682c707d60f9c3be811719021c92a8ec2e301c23d5442d8346aa371cbc35155198216043c31155178c76178aa8ac39d2a19544e19b942aaa231e243c0536b8e524daaa87cb13141e17e4585550d864a09ea75bc6ad064a3adaa85cf431e81542676a82d327e62694138495b8b0e256aa83c0df00e554163a4859d0f7d540e19b82d8aa030ac40cc83cf07d62a92a7fc58d097553f614482a6a9f750643df54f98c721792a7bc0fb0cc120ce01e82e31066306aa7ac029029553ce0198094a9e304140af54ef820a069aa76d15f05a153ae10083e320a553a62ca91e8a9cf18cc10385df0b8605b2a72c609037d538e8af8ed49edf3dbc1a354e18bd61802a6fc4ed24c55376222857f094d536e0198070a9b3032406b85b4a9af162c99d54d581262792a69c1bd29970074a6543d586c20f52a68c2030379533e1038170908b08b416e8844a99b313c6248f731899532e0158496882b314c6228c471896105462654c9805a00ac1bc844c90af022418b82dd10ad531e352822b04ed5316634839d18dd530e44c87f2a98328ac1788244a7ef04449fb4ebb808e3aeaa5fc04702a152f60b8816f0192007404154bb8b26113c25e54b9a10a129ca5bc011002e3a92a5ac449270551a63949468a92719b4a4954b38b121ceaa58c3fb1b9552be8f882a4a95b149c83e54ab8c56194431154a9821205baa53c20502e1529632792bf0c41528e09391869eb3015c7ac8270a70b015c13850d384ce4e141c787ad21a552869b4802f025e0e42a4fc3f307295276133866d071e1eb434e549b828e43f222bc77b0c46189c22b9382a933165429748ef8c8e069c40f88eea92f39542ee50d3a1a61e82a4ac3f92059524e37a869ca923099c816548f8a5a1882a46d28f0dfa484472982a6a917015c9f64eef9dde1842a44c6b50d56385aa43c1f701f63ce2a42c1f70379006645280189ef3016c7bc548387423e42a40c1f30bd24faaa3fc58523ed51f62bc947b8bd6))) (q (ReplayFast.packedGroup 6 0x1c14ade875b0892316c2a58530ac831ee462f563f876205cc9d5c113275558f6116831f04ed58ee78d8072ac7305ac622525f8bde497ab1bd5fb17c958d644d880b2c6a0e641d88c4518a205f40b156359cb6394c62b86a50d8a12acb19c4d318c158c68ee8c449f5f3ebc628562f8e0a0b62b16cc5b01d2589282ac3a118a13e6600a801702be204413b4f979142228c7538f1302be004c13b441580c603d406d43b589a6129c7cc8076875f02241908f46851b05a40328175073215d40c98be518ba58bc1468c570b0e58b46318c4b0676036a146c0650326105462d962f17ca02dc2ba816902ea0e6414684bb29763f9c2798c5918aa31842c18f3b01b6318c3ee833b066e3c9c6258f9118990a360328193082a316c62e8be5016e05a40ba8399076a318c2c1858918b2317c1d7906f051a312a1dac6a52a261b5c3618c4d189631848e984e70769105605b80c10af215dc2bd857d18ae316462f8c632976506c20a8c4e875f09cc1cc81752c62317cb1a8c5729763a7482a96330f3a13cc62a86dd075e3e5ab1ac5a102d205d41cc8065225258b462e56338aea05a403294bb2c5e1d1c06d5631816e030c2c4858518c6315c22794bb1d3a39bc35286d70d8613b45f28c4b18c2315479d8f1b04f53e3e18c831f189e3e3c626562f816e030489480f90af215dc2bd857d189e315c62c8c5f18c61054a5d562d816e030c2ba84d10b0e318c06d8337189a08bc13a83b59e3601da1d7c39918ba0ec41d783b5189601940ba80b7018615d45a1819317ca00e426e80710fba3c9c7c8827b189a1a948de9399225215e462b510b889a442ab15c18918b957c63aa95f0ac470ec46255605840e05b2b01c7b918a5418e115831901d216742cb8c5f18b2022c2bc80612bf2580c4518f451e263d1c13a81f303de0e646229063188d580e2229623094e1ab463055fbabf2313c074803700e61f7444d95fd18c616742cb8c5f18b25854a3a5479806e41d292fc1731889259674b8964a47b1614b028c5e82c33d0c625818102c2497c18a80b5017e030c18b831b063a058c6268c5318c63a9c11f87e31eda2f9491e8c5b099251d42558c590d4a1c6c14784292151058645088a51d4e1f9c0b08163000a02cc0f881f300de314c62f8be506720a6ca3c8c6124e347fc62d525f9e86312c0c0925f17ca03942688f6d0fba202c0b08163002a0304252525fa4be0a6c3258c60a4bf060462d923d0182161c2c2816318c6317c409833b2c0a222c2098c52a47b47dc62a804b09f60a6c63084cf28ea129462c843f1f953d0e0c08319074248f4115898518c649c441e88411e4e3a9c45287dd02c2058c00a8005016607c40f984a500de314c62f95f917ca0cf4b014cef8e6e57ec6778c450546313c7a1817518a2588491ec31d0b0e1ad41d0827b107a210475388a5247a05827a1cf4324be58a63aa8c5a9e8703cc9208c552bf6012462496212bd61ad44518f1323e933be63195fb01e6064c9208c552c52316c150925f18920074151829b1f6e313c6258cef073257ac7a18984ac535894b13c75518c557ee07991cd188a064cafd924108823152afdc1f9032605b400e925f2bf6316ab12c2a3189d588e222857f28ea129c78a8c630d6a588614d8c4a9e2b58848e68c4503f23c528e6c5eb18b93c56079819302da4fdc0b891cd003a311c1cc8331067a0cdc19d925f189e314c6268c4b18b603a41178f14ac431674b0a8c5eac3b03cc0318fa701b631140fe8964ac33039c03951ff98ba192e07995f92c3a004400b844518b2587c325859723fe1ab42518c4b06763e9c622875b189e586462888150302237c30251ff81e657e40318579095617ac2f38c4518be07e40c993f7239a506c74b8c470676313c62981ed189603a48ff561dac3a587e3a68c62ac3b03ccafc85790c96129c25286ad0bd6179c6258c4518be0cec0fc859d2399192e4508ea70c965864b0dc75b189d586607980630662506c64c8c5101b63e9c62f8c5303ee3114888839f1fdd192e4518f13114223c42ce8c5f0bce1d6c627829d18920a5c62586ad045609dc05f864aac2f1aa438391592c2b179c62e56138b2a550a927c089249d58463a78c60ac1f1ad42c38f451eaa129cb06c01723e5582e1508be4ac1303a41939607899a256aa6bc54b29ad58162bc9603a8f2316aaffc61f1d81575635586cd2ba940fe0fa81ed18be187c62346cd8006003c81f44158d4a07f42cc80690dae1b0c6258c6106321d1c83780db18b603cc5f284e50d9a316420a8e9c8d9b022c2bb87f4882b1b0c6308c5b01e62f9427286d718961a940fe8b430f72314c3668c45082a0e9462a950d1e3641aa366c4b10d9a1a9403495ff0732543479387dd00ee01cc0ba803102da04549e44415888e1b5cb01938323aa1c1438d87b90829580e03486c318c2506c627854b0eb6316ab00c0f317c957fe0b991cf02264122afec755189d57ee14d82a11896312475695f989923172afbc2052bee05ac00e8c5d099213442678c5b17ca497c63055f7abe6064c5f255f597ca57ce2688c5cabe31ee463155efa3e6315aaf6c74d0e9e316c627832f124957ae35a84410b0e12b2af4c08309ee0a9a85ed0bd1d69579e1ed84031da957962779260abc7578c61884cd1c7d578e26084c718793ace92b82ae9a6b0fd47594c6798ce) (q (ReplayFast.packedGroup 6 0x587462d4413abd20a44627839903d23ac40fd8c530636104aaf4c16317ca0a2462480372bd2313c14c8c612c42586c3ee562180de01d407384df09a6316c62a961d9cee315ab0dc399101657ee0fc81f7188a3ca462355e982c62f9401b839903d2039403787dd1d6207ec62980e50636549c20582db05ba31341e68992ab7b0a5462455a1806e3122abec815114a12aaaa1c2030f7d49c647888a0a4df07e4897523d8bde12aa805c1fb02c6402c04381f7188d402e5f2900b23ff05f4628500b97ca314c19481f703fa311c62f858923fe00dc62482912016039462751ff83fa317c2c481f722220ca402e81e91e120394627829918c231446488ea70fc601d48fbc4e718b9402e082808703d2192c7984fd18bd231727d2c06901b60cbc7c94eb78d52134cabe84aa9afb186c941954292cb08fc6268237189200946be86d72c02259462b4d7d805a33bc8e68c5699df166c25e4ca5840a05ca4fac0b5062a03f47c689250b22162c62b8c6318b21aa414b8be5052251e4624487585223122206c0f91f4d05862d0829b05320a543628be518a2313c624803710ea315c26696190fba1f947ab8eb110ba57ec5f28ca5189e0cec3a48705220a3134729839902c231141d88c53063610341a383cd05b6264a0b0cc4f02c2317243ac0370d8a16842cd902b10ea315438284d92c321f747ab888f220a313493e8c591a3e24de2bb84430a2d220e14c8c4e90eb0cec2cd874890e30a5cafe416382c63172254c39f1889058e2548293189224dc62a887118ae220c0b18c6123fe316c628927118a6018c43a8c45130b07e4b224875873e21d249bc4a9052e313c1498c4918a221c462b927118a6402c62e8193188a0e7c0b0c5eb02c1220e4388c5702c6318425491ff18b6018c142906f18be220c27d8c5d2422133c2f38ae8910712a4142887118ae058c63091ff18b60a5c6278063110631140fc964a910712a41498c4918aa21c462b816318c2018c8ff8c5b24e2314c1cc8c5118ba21d60f885eb2c62058440a8c4f114a0cb4a3f906f18bd21c62548871052e313a438c0f302c6318425488712c4a0cecad0487182c63184254806301e621c462f81fd0b32036c19d8c631f1a3e4a438c4a924e2314c62281f110ea318c194898518a221c41cf888290eb24dc4098875130b12a49388c5318a20e7c62e8181079524de254927118a603cc031833b0b36036c0fb91111afa192e1cf8c50895331746778c4b02c6318407980631fa2315426d864b18b6164449b8c57088212a462691bd066e314c8378fa718be31142c283a51d6d12a6625816318c224dc62b86ad0c96316c7e88c5509b63d0442088a50952179c78a49378c96316c27a89848c9733bc625816318c203cc031864b18ae166cb0e8c4d13ea036c7d381fb03ee31146298c47074a24da4faccef02c63184198961a930b33bc2cd816301e6261462281931f4e44dc19882a6930b33bc0b18c611fa2315426d80f3130a44dc04195bd004247bc9bf89f5030231424c2cc4b19de5874626859b02ea26146288c4f1f4a0cc462381f708293f46677816318c2402c0408fd118b6192c62b844726693f460b18c612016064c62280810f463f4462b84cf0bd62ba27e8d00b0102498a677c16318c233bc62e900b18a2312c0c98c45074202040ba8c631fa23124115926f18ae1d342238ff518b5402e62e804b02c6318407980830ff613c462d864b18ad3f460b18c6118c60a747c9c74f189d33be6318c5502c6318462586ab0e9e313c14e8c492b7a47d4420888d18ba136c3774985845e0c640ba8193188a31441d08275107a21cc1e5416382c6315c4c28cef18a5058eb1080f309ee0a8462482731f26314c19282a318a2313c1ce9443107a3d54753885b1fa2318cb0e9261189a008416e95e9068e064c62e962d02c631127e8c2a118923e4c6298c51288620f475382a3189e0e743aa8c5b1fa231140b18c5c9fa313dc1518c4f0eaa316c2c68f4383f2064c805416398a2314c0c081f102c617a478ac65d18bd33be14d8fd11895261662e8c5124e207ec15182a118963124b238c4f0632261442088a519de318c19e923d1e2a03cc7a191f7188a3154b0fc193248149c619c81fb01e6018c14b829b189e3184b0f80db18ae58942c89270ac9750acb12c74f18c5587e03180f303f60ce406d858d18b6166cb0f4f9389ee58947c95649897e137c25b844718a958c62f5818102c558762cd80f300c646f419b8c5301b63e9c19281e903fa07dc6228c5f074a44446be88131116104a6becd7d18b93f461508c4918a2510c7aa885b107a222475382a3189e0e741928cef18c63f4462683372c92035c0fb81f92c3a58c46235649866e03cc031951318b6418c06d4fd18542312416e83470166104a7c9c0f300c607ec7e88c5719de3e4c6314fd180c603cc8de8c4d054231241518c4f063e08ac13981fb2c8e09d441c8f49220a3f4463187071d3a3162b12c58d00c603cc0fd8fd118c658a4b1256478732312c62883a1188a59160c98170a4270f3c0d4401383e201741d292131e8e3d4c7aa801304f9484e006800f2425477618a832d065e312c629822f074a09f440891dcac8731141d88c52ac03580411682470dae315c3628c610d4a0374066803709a601cc83a87dd0fbe31647ab80f91062313c16e910504a6) (ReplayFast.packedGroup 6 0x23c43e6944518b6161c0f6858b0b1e316462f860b0c911f362c3887117ca57f426682990f9a1aa463046d1817a0ec4089811516860edc3c0802b0da233bc25e85990f8502f608a811300522d0c14780bd18ae0ed636886d90f0102f65a18115022600a414786cf18c61a940888c470176127c05e816317ca26dc1da81ef18be16542c78c5918b647ecafe49b78b0e03fc01495d501ca316c627858b0b1e0a6462c8c5f18c2111430584d3094e585c44e8c4d103e22bc6ca86d58a360f34b1743b596861b3c0b18be518c6161c03086a5010e4f241da40bd968604540898029051e1b3c63180230826036c05e8be510e203dc62d40bd8046104c06d80dd168604540898029051e1b3c631858700c21a940888c47010e02ec9e480bd076b1f3478484d3006e598205ec0230826036c0f78c5f22524524afe40bb80522d0c18a80bb076a318c36a828f017a311408981150d9d02f64db8c57017e03fc05e816317ca47fc8e6815e895747340b240bd862a008c20980bd076a318c01480bb0daa0a3c39f80db0d8a318435289b718ae030c40a88a52252132c8e684aa8dab0dcc1cc83b518c626dc62b80bd017602fc05a80ff16861b54627831706363134629871907620ecc3c08c4518a20464623961b02fa05747998ea7006e1f8c6248077052a58ca36ac4130da90ed64db8c570176030c05a831500521cdc194831d18a6313c4fa8c59088a47ec1d88c4518a20a5c14c8be518c205f435483b4a3f7315c14782910d4a592c14c8c4917ca51e463049f5863a313c4db80bd01760c5401489f5051e0a64a9b49f5817a0c8c626871d063a313c1948c53017602d45a1839906e60ec41d98781188a314408c8c4705220a5c6248be5006e05f479949b781763044631832918a6008c4db8c590b260c7464c8c4e936f02ec05f80b501fe26dc1cc91fb18a60ec44fa8c4518a230446318323063a3134627913f18920a5c5f2817d1e3b00dc78e815c982300ac60851fb817600ac19491fa93eb586c18a8023082627d462d858d288b44a406d49f5817e26dc05d83b1188a0e6407f8c5102fa057475387e327e6143401589f523f7318c608c6d719dd27d605e80bb003a00a439b8323063a26946268c4f058e597413895a0936f02ec18a802908260a3c4db86cb18c6318419495ed18a502f605d8413017a318c18e8c4f0dab0a6463089f506431d5c62d40bd81760c5407f8029017a16442cd859d0b2e316c62b8c5f18b21b5414783992bf20c8462285ef1fde3aa4a3a4321805202ec18a86d5051e2d0c0888115076e0ec4629944506411b563a280bd81760c5401180290826036c05e82d9189a0c5c62787492c0221d205ec315004602ec015801d16864d4405e87490d9f1b3c36a40bd8056008c00e9351079a02ec18a80ff005204542e38119188a14dc6238c59017a1a9436b8c57063e3044b20431fa3f23b4c1f740bd851e10a48fd93068177008c62583250632314c6278c9918960c9c631859718b2166c62b84450b3a317c18f8c4d0632313c1928c53017a02ec18a80ff00521d0416982d905da0f341f18c49188e08ac6ca88210f9600dcb0d4f8f864e318c20985911f1d59a63da87190f0159563dd87750e3d4f26b348c5c86a701a425f95d503ea314cb3483530fce231cb2a844f0b2632649e48c4eacd3062462853c9897a1b0cb134f6580b601a42bd95d508262d0c7a388f70fc223041a989352caa05d48978539089e164c73e8609097a3d940b886bf003a171c9e44f6580b657542098f47276a1f842f48353188a0a2e0ba816c84fb1cdc114802d0052104c35286792cd20e643ce828b0dba312c0b682a3064e09f40ba8be51e4e1f74b358c5b2baa3d92b35c4f31fe959a6014841302e5599e07c80daac47017402f9623188959962be858718b6598e4928c56acc3312414a8c60ac8f0a64b23565f81f23e32190c32118995976aea807109ca596e14c8c60acb3313462987dd1e4e406e80d8c50acaf1ad42535655abaa168462c8d1f2ca715dc2d25651866210527adc3311eb5593e39b849f0dbe312c352816317ca31442688587031259348fa926cac9b210479388a50fba129c0048074ac970a8c14b86deac8f1d5c63053e586464f92b18d6312c8b0a64625563185462f94aea84130d6a318c2ce83310f72314c06d962d864a01947d7cc4503e23eba2b6c56d0949588678991d2ac3b138c62e55fb8042020aaeac0e72c3549be260900c8827586c209961c9ecb3db49364413882607e46224413a4de104c62583a51eca57ea936c29f18913d964098f130826312c1d28f6518c207a4371926d01ca312414f8c4e9ecb104c62581f903ee07ec6228c4718a60e9493795fb1eca204c75380071e261f8cb1086a52a19444619395d4a017457c16c4eb18cea1c6c36e4e018a9616d2209c41302c607e4254d12f17c9104e758880b0826314462981f9095257ea4b2c0e52c35104e758880b082607a410282011c0231148888c572016057c6318965136d58760fd8c529c0307a41028201041231148888e0118bd3ac63ee8eb12c37058c5f24eb19d62318414c8295189e3124af4c0e51ed93ac67588c4f0522312401b962100ea134c0fc8c57188a1b5c8058c629d6303948fb807688270a240b18be52bd20a4414a8c4f18c2039420987dd20d601dc62a84e509a6))))) (q (q (q (ReplayFast.packedGroup 6 0x259419e8c5301b204446238115022602ec5a186a52092315c1db882504ed18a605e8629189e0cac1968c4d1896208c41c88450d4a3d02422c823107202f43148c4f065a312c1958c4d045e57bc05e80d9005612f2411c111188e02f43148c4f065e314c1958c4d079e0cb4625822f0746036405d80ff00563d2440f82bb03521c1438387f58c1214dc62c46298c52312c0888c47017a0ce46298333189a0f3c4b288450e9e598236ac7f51ef24444352803918c240ac62a4629805618a42be858718b6315cb3596108c532594b0d83a300be0444623808701763d1c05e80d9005618a462b95f32c1d18a625e84b50d4a12fc3fa43a3817a03640658111188e045408980bb0056008c05981ef03da317c6298e9702c60ce46318be518960e8c62b83a7abe6256a1d1c41316863e946308ea3097902f63148c630046104c1d380db017a312c05d83a318ae03740b191290c9357e44ad8be4874718a46318413074e0e8c6298115022600ac5a184bd0f321e0435f95ed18c118a60118413074e036c06e83a318a602f4625805f0222311c0438115022602ec07f802b00522d0c3da87b90f02317c0f7862918b2160430580c50ffe208c4598d95079a192416c8c4d249e1a943a446498e0a19d493846298e2e47ea1d3c0bd1896222c1d38c4d045e15d402f8111188e021c08a80bb0c92315c2cc85930b36317c3148c5918c607bc30590830e0e1ffc75288890fba22cc35586d518c21bf458d464995da316c05e8c4b11160e9c626857500be04446238087017623cc631859d0b2e317c62c81ef0c160314478864891e708bc2ba8111188e02ec8f986b51082493c45281ef11e6317c222859518b12bb644583a7189a15d406683a318a602f46258111188e02ec2c68fc50b1e315c6318c5f0d6a07bc927488b817a312c0888c47022a57543268c5b18c616342c7858b18ae317c3148c590d6a182c0b18be501ca313c62e84d12c9e16ac57643a78aea02f46258111188e02ec1d381ef18be16742cc858f02c6318c62b8c5b17ca1ad4afc87c6874f15d405e8c4b00be04446238087017603143fe8f470ffe208c7898f4511660e9c631888b0b26162c62b8c5b0d6a5834479c5752bf2129a445c111188e021c05d8575017a312c02f80c510461ffc45983a718c63d1c7a280cd0746314c07f801d0052316444482d9079a365462f85990b1e315c62d86b5088a3df42538be5097e57dc0b38082911331646318575010e02ec02f87ff11663d1c3f08f450e0a269436a860b18be16642c78c5718b61ad422284a70b46145a36ac5750056007428d8519088a110c29c8c5718aa125c25f84f10da32f94205d3c900ed0e9e2ba80ff0052166c2ce859718ae317c62c860b1b2a111436a43a3817a312c02f8111188e021c08980bb01fe00a420381ed081619344798823074615d42cd859d0b2e1ffc62b8c5f18b222cc3058d95088a0f3c368851a874723cc411840b0c9a04446238407017a312c08a811300522d0c1d186a52092315c1db83a718990ede0f680bb01fe00ac11783cf249e3d040d4857f1072182462c8f490a6e1c1415d43a78e7a0eda1d1c8f31046102c3268111188e07b420380bd1896045408980ff005600a4445925d0746316479983b71d3631343049212874700ac205925d0c9a044462381ed017a312c02f8113022a222c47988891046101c07f8029168639d41db8c4d0f660f3c7928fc90f0206a41d383a30cc6183448a882903a539d602f8b430e0a1ecc3c087191ce94976205864d0222311c04380bb03da02f4625805f0056044c08a888b0ffe22cc4798823080e03fc0148c5f24ba31643058d95079e31341db870524e3146c22289f4a4bb311c79991fb8a6e14c431786229e67017c382871b1ceb39d4626488b9116317c2c289f599de315a445cb4319de315c445857f18b123ce205864d0222311c0f680bd1896017c0438115022602ec5a180c511e615e42bb8c5718b24124a5d48f38816044462381ed010e02ec05e8c4b00be19340628023082615d4a22488b8e9221c638b88498f661e02326c02308260374aea80db0b22316a205c111188e02f462580230826318c20580dd2baa036c62d858d0b1e162c62b8c5f18b2182cb0a864c8da31c141db8c4c8c9b455c938864c8817318c3688111188e021c05d81ed017a312c02f88490ffe22cc3fe88f3005621c462f840b0d6a1aac62b8c61297612e4b358c5909de316c305851518a9102e05d94b30e0a102a438c0bd18960444623808703da2124015900318ae1ad492e8c509093161c2c18c5729763162368c7990da1102e0888c4703da101c05e8c4b00be044c05d802908151b463528c630222311c0f68407017a312c02f8115022602ec0148b430f0219d4205c3b7189a08bc1e7840b05761c1c62c924f0056008c20985750afa161c2988c5b18ae169c7fa440b810e02ec07f88491e92208c3fb81a90b0e160c3048c571d8231621dbc2d923f20b4a05ec0bd07620edc011841308160374aea80db18b616442c787c288171b4462b80610222311c05e83b118a607b4089811516860edc3c08399010e02ec4388c6313ea316c2bc87fd111607b405d80291f92102c62683cd0e32540a4fac111188e02f41d88c530da2315c4388c63136f008c209942a90e301840f680870176008c2098587018a) (q (ReplayFast.packedGroup 6 0x44c62f805f188a03fc05995d512ca316c627882106620cac0b28c63189a203445780c5188e0edc62b86090c3e24c462c44ab80be31141db8c57239a058c5f28629065a313c4b2805f188a0ce462981f10666313404480bb095518a60898c5f018a311c08c811700be311405d80ff00522d0c1d7864d0c52318c3678889051e0e647a9871d83e2580a314c6292c8e57f2326c3b718ae017c8e68c448c53044c62f8023095341bc62d43af8046104c06e95d501b6163c62d4113818a311c31f83af09520e64014811318960ce41478b430232045c36791c48953044c62583af0672017c62281f3076e315c2f780c5188e046408b80bb01fe00a45a18fef102a22942548f530112022c0088c4d18b212b41f186a521520a3c38e83b30f0112a61db8c5712ca19342548c4f0f9a318a1d7c11318960edc62b80230826314c31483af01ba57544b28c5b189e3d6c1968c6309521f36354965a875f314c1db8c5701fe017c62286291fde20544528f370226312c0f985ef018a311c08b805d017600a47a983af0022313425683330d4a0a3c3cd83bc82271f3462783b718ae23cc63186b502260edc62b805f188a03fc195832f189a314c1d288111fdd044e02f8c4511e20edc62b88f318c61ad402f8c4503e617bc05d811291e71f34627805f188a07cc1db8c570bde031462380bb01fe104c198864d1112227c7a9817507320e94629843901f210cc0d7822691130314623802b005202240458c4d111231623e6c7cd2c35222e35a81128f9b259402f8c4503e60edc62b85ef018a311c05d802b0052044c35a8c630f9a02240458c4d18b20cdc444c5970e360b640dd85368f9b017c62280bb03e60edc62b85ef095703fc897889e82274214a5b84ac818b03143e68c630046104c198864d2cce1f34631805f188a07ac04383b718ae017405d85750b2e16742c887ff18b2317c62d88a5088a17bcafc84a4818b017c62280c51896415408941a98e3614da089cc4f02260edc62b8023082612ac627896511e5044e4b287cd18c60314625805f188a07ac1db8c57017603fc01580d9067a0cdc6298c4d074a0f3c08988f3035215fc3048c590e8614da3e6c0c51896017c62281eb076e315c05d86b50b0e22244ad8c4f12ca1f341d2888b18a5256e44483b718ae031462586b500be31141958c4d239a4772444c3b718ae031462586b500be311444488f1a0aa12a2444c05f188a031462590550f9b0edc62b858700be31140f580bb010e031462586b5127912a61db8c5700be311407f802308260374aea80db18b6163c2c58c5f1ff23162062c3b718ae017c62280ff004600a420980c509520374aea896518b6313c1968f8d1eb63e84147858b18c6317c1cc829918b231843548ff8895312a402f8c450f9a0ce4629864b11e51f36043805f188a07ac05d80c509520edc62b80ff00520a3c1cc888889530edc62b80230826161c2bc8c6318b60ceca1540c58332031419c88f100be31140f58087076e315c02e80bb0f9a318c25481630b0e0a545f288f718a231243ee817d1ed91f363e68c5b018a0ce44db47cd8332031419c88f10d4a017c62281eb010e0edc62b805d017615e43e687ff18c622943628c61099648f4b2048f1876e017c4b2864d189e0a6425440c5818a31844788965110523c602f8c4518a6031463086c518c618a41db8c570b0e23c2479c3b718ae017c62288f1810e07ac07f80bb111347347a940c598a606641db8c5700be008c20986e709520cec06284ab8aea15e4a2240c580be0edc0cc86e709520cec3268c4503d6021c62b805d017603fc0628ea70c5212aa254d40d2b7e1b6c3bd811a876f0edc254862918a512a6254888918961b2c63086d718c6104caf648b38b1a316a445c32f066a313c6268965249d222602f8c4520aa0eda422cc5322323132410c05f188a008c2098820895300ac25484bc9043404407e8c531f1a0e9462544a980be311405d80ff0aea16642c9858d18be316462d81f30116575441084a9113d208602f8c450b323f4462f43b780be311405d80ff076e15d42cc85930b1a317c62c8c5b03e6022caea8fd11ea50ede01584b500be12fc4108ea70fc6058c5f2884518960edc627912f12ca01da3fac4f309da44bc6308f3b18a90ede20983b7065a59943fa484582c62f944108ea70fc6204c78984bf017620944228c4f016e0eda422c4bf0176208e4118072904b5194411c00704e9208602f8c450056104c5a1882318a6208406081eb188e045c08c84bd104a412462d912918c613cc7d28c60904b0edc627802b168612f482496269043017c62280ff1041208e02f8c4501fe07c4410c15d0953058c25443b780be311402e80bb01fe00ac4108331065a0cbc1958c631896314c62681f101120edc7a395d518b612d42798c610d56474c78984f510262f948979058902320448e948218046104cb3347f59822318a314c05f0c9631121dbcf551fc6474a1d1d12f00ed044e4108f55045e02f61d2827480bf00ac3148c63022627d405e862918c60cec625833d18a60cdc626805f203504561ce8c5080bf02f43148c630676312c02f8111188e0cf46298337189a0f3c1178331189e25941d180d9010e02ec07f802b10723d547a4881f1e8e0aec0d4857f0e0a1fd2089c0bd0c52318c19d8c4b066e31341178331189e) (ReplayFast.packedGroup 6 0x58c5f2803720ea31642c583208da30bcc631816317ca104c19384a91e6a036c62681131e823c9c3ee86d118ae161c41146d182c62f94b2481630da112a6193816317ca104c06c85750952208c62b883f924a1d3462d482389a61f1a254c16317ca004c20983b7095202d445181751e26401c0b542f382c62f94209805f0662316c06d95d50aea166c2cb859d18ae316462f8f7d0116228c7a28f1320ea00dc62482911896412c7a08c53189a1d0489f82f307c60f7c91948218b2e5942364cc5718961b24624882118c65824b0d46c986320184aea85750026104c3aa8c630b2e167462c8c5f01161114afc86c929721ff447b8f470d5a3c4c3ee8f4518c2129492f83991046582a364c013082607cc62281632c2a2f94a3a88a3114a3c4c3f38077104605d436448218682418cb1b481383e607d4b2148118f9a166c63182990e9a3182360c5990f9a166462784bd088e315401c844f18b2317427185992baa01cc3ad875518c2318c19d86c08f9b104cb2f471d8026104c2f58c45076205ca377c31912ca004c20987e11eaa01dc4128175225e1b261cc816a8d831f7444785772056315489984430eaa145ca288c628c9b134426e8c5718aa163481546498cde1a82229c6c3205649843a4870308a61ca43504629a4fa3162253cc4d229a311a05bc0b7189e259463085910826314432484bf09fe13cc27c8be518ae317462a818900ee18a43ee8f5711363c9c07d864d18961b0462695131f4e129c62280c128f51b0607d859129063e9c622464d8826019c3629477052a1d246268c490e0a4412324c0b718c219242d091288c93314462785910826317431480db18ba018c032806917ca065c8978c5709a2251a314c965062a0cf419b833b18a63134625839d1f223d54793885b0fba0d1c16e8c4905422f940c4807709ba134462a8c570957111caf244a780c601945f2883f18890f2631a85b4816f3a1c05b806300ca2f940cb912f129d02de209805e816b01940358965189e575462d80b7016a037420981131eb624947d084a918c6315c62f88a30d523c4cb0a8eb7000e00dc13b8c490522312a1dbc965189e575462d841300d6044c4928c57188a47348978c4512ca313caea8c5b082601ac089892518ae134c05b80b3016a0edc62f8fa100ce312c3568f991f2e129a1dbd12f188a259462795d518b6104c0358113124a315c26980b7076e12a491e80670d5a312a1dbc4d31142229475387e71c2a001403a411397ca259462780b70026104c198832d0656318c6258c4d0d563d041db8c5709a6044cb2643b797ca2594627832f18a60edc13e8c50876f31148978965189e0cb4625832f18a60e941988c630d560cac6268f411e4e1f7441e8ea72baa316c059815d000a01d425f84df24c6315213ecbe50dce0edc1558c4b073a259462795d518b602dc06e841300ca3d6c63186ab2a2a20f44208f2710e6229444687dd09520d2462e818909ce01d41e486ef2c9a00c401c837b0d02315c62a827104fa39da254c41301ba575462d8965189e3d6c631892501b6315c2c58119088a31621dbc965189e575462d80dd0826019c1968291052e3e347ad892518922f942c58c6318ae00dc62c84d3088a046445287e72c5601d20b2cf57076e059462643b78b06220c11f83390116004c1a08965076e0a5472983b12c46311447b81eb188e45341f190f92bce0b643968312876f0ce4033889b08262d0c35286cb0d821b2462b8445094e58fc622892f18be57e425441658e0e059444143af838a311a0b2d1052b7904662699102818b07d478a40bb89e601a420980bb18c6017c15640bb817631640348c4b1f1e13b462a84f3097e163420980c5124a0ab2062cc6118961aac2218be50072104c0658fa518a60314626832b05590316209822f1e821c1c41c8f271e9222bc3ee82bb126601d41e683cf0c1244bc7858c468177312c5f284ed18aa00e42798c61097e004c20980bb18c61aac0629611189e0cac6268f411e4e1f7403a811382ea05b489740c589e6318420989251f2502ee227806909e631842768c5517ca104c02f8c4f20d61f7479380c50b4e4aa438d80ba818b2f942798c6109da3154209806900be313c83587dd1e4e0cdc05dcc4d1e821a94677405f81fa3d6a009cb4300560edc62b80c5188e045c08c80130aea161c2c2857f18c6317c62c861f10e214da009c0230826044c62f801302ca318c2ce80db22520edc62b95f902ca318c0898c5f02c62f9402f8c45017601743268013075e222438e87f882cb004c0898c5f004603146238165189e3ea462d83b718ae12ac62583af0176058c3244165876e315c2558c4b0226317c009802302c641bc5f2960918b5004e32684ab18960edc62b805f188a02ec31481650f9a318c35a801318a60cbc19a8c4f189a1d547a08c5b108222948ab95eb18b239cc62a416581b219342558c4b0226317c1db8c5700be311407f80b32baa259462d8c4f10420cc4195816518c6313440986b52c411f3632684ab1896017c62280bb01fe0cf419b8c53189a07c41d28f9a8c5319342558c4b0226317c0628c4700be311405d80ff0c3e316404586290f9a318c19e8c5303e23e123e6c629018a311c0898c5f0c3e3164304864d0956312c1db8c5700be311405d86b5002645646298707066a3132314c0d90c9a))) (q (ReplayFast.packedGroup 6 0x5d40ad8160820f02ec625822f011215e40b18be5099a02d418c896500b6004c209810711ee3d1c3ee8f5500ee09d40ba83a502c305b4622410782c62f9426680b50176312c18c89650026104c0f88c45020e09d479387dd051601da083c0bb022a312a05dc0bb0676318c05a9629017602d408384bf06663134044833918a60cec631831512ca058c5f2874f18c213cc27c8c5718aa161c01c80c51ef1041e05d833b18c602d4b0880bb0666313419d8c63016a041c62b86cb21ba058462c410781760ccc62680890672314c19d8c63062a02d44b2816317ca016c2c3810702ca3164a6b84490a9639cc3829469092e40fc02b87fd1892212c882416581760ccc626833b18c602d40b0c96506821c1c14a94cc820f02ec1998c4d062a02d40b18be518aa00e4263896502c62f9414a807318921f9416e92388177019c20980bb18b63ce462c8161020e315a0b0c0bb18b6019c2098fa2820f02ec62d80670826041c7cf8c5e820f058c5f295f30afe022c05d8c5b00ce02d44b2816317ca041c63080b718c60c740b08f79006e56f20b0c16317ca004c209881303ea07cc6298c4502ca05ac3ee817500ed041e05a841301b61644b1240bb816a02ec3ad8c60817702d41a095fd02c2318a05ac27d18b6313c0838069017602d46308413053e0a646248c4b05e61f74793963d23ea3134631859b1e690bce0b18be5006e5874b0c427d989e041c03480bb016a31840b18be5082602dc2c68c631e6a31341918299189608bc14f827718a2312479380370fba197462e818900ea471432641198b6a0f249134107816a3184b2280b518c204640838c5702c62f9413e8c59061a31542638c57016a3184083811904fa31641868c55088202dc1798c62861b13e4700427d98ae02d408c80b718c63184222827d05e73ab4936427d82c657d213cd5f30f8d04660838c570176058c5f2841318b65754266827918b209f46268f351f1a312c08c8065188a058c5f282f30fa20c941a942f383e20d4a13ec27918b2315c62d80b518c2591405d816317ca542c7be427998ae316c2bc816317ca1334aea81070176104c7c68c4b04f20464a008c4c823302ec0b18be508260cac79a835700ca0bb46228c5118920e8408c4279820e104c7c68c4b18ae575405d816317ca09e4631833101b6009413e8c4d0e360b6420e962d18a509f62bc816317ca1334aea940084f30c9c13c410798ae02ec05a810684f3058c5f295d52c0d041e06c80d318c2058c5f28413053e0a646248c4b006e041c63191f510823c9c45287dd04a2316c7d0858b18be3164b0a915684a31334b0c410782c62f9401b8013082602dc2ce8c5b18be575481384cd24be0e6408c40bb816a31840b18be50026104c13c8c4b053e3144624803704fa02ec62b86b50d6e1ac41db8c63016e48b462d82db2baa13342bc963105e6586462f87dd0fbe226c793888f1062510c1288c5306fa0c342cb8c5901161114a3a87c50bda17bc92f88010ed60e6448781071f220ec2186c6b518c60cc4352841316861d24382872d1fca1ec41778c4c817709e43528163061a316c05d94fe861b058c5f280b518c20a7c624803704f2312c35283210aea164c2cd8c5918c60c9c186840b1ef63152205c5a109b2347c22196190e721f7444785168643058c5f280b518c20a7c624803704f2312c62886a5082640ac62a84d92c321f74793944318a60cbc818427d816a318414f8c4918a209e4625841306420d3413e8c5b076e315c81895d50aea16642c98c5f18b2022c21c8c5320963d54a2143b7816a09e4625834d04fa316c0b18be518c20a7c624803718a21334b0c87dd1e4e510c1a9c43918a50c863d787ab02c62f9405a8c61053e312401b8c5104f2312c19080d90aea09f462d95d506ae0b6c18882b106a6315c35a86b70d621334b188c632c320bcc62f85970fba1f7c62c889b111e20c4045844528ea09443e285ed0bde0df4400876b121e041c1d8d3a90c16146a1a9cc5b0b361d4463143218642316c3d787ab02c62f9405a8c61053e312401b827918961a94209835318ae01a48158f3518aa0c4426c83572c320cbcb2c43538642316c3d787ab02c62f9405a8c61053e312401b827918961a9420986b5099a58c4631961918be48b43ee831111363cd493e806518b231142f79474864309e462580b518c202dc63183c90d6a13cc62b430d8b32164c62f8c59011613bc62a8c5d097e058c5f283531ec90bce11580372c32094c41a87e484fb104c05b8c630d6a598a13cd65b016b104c05a82791896019c3e6827d18ae1aa4631805f064109f640888b284f302d420986ab0d5a318c62b811386620c3205ac0b500ca019c6228c4b022609e482a897c84f302d408986e724222752089c0b500d2019c03286e7250e4b74089411984f200dcb1d4113816a019c0b18be5189601946228c5102fa0e840cb8944816b0bcc631816317ca104c05a8c4b09523cd406d8c4d02263d0479387dd0816058c8fb8be4816b02d41798c6302c62f9400984131f1a09f462b84d30762316c2c58c59088a046445287e705120a44624803710b601d41db86d182ea05aa1d8d5d510b621d213ec32d082620fa05ac4130da2312c3e6832d0522312405a885b18ae24944088c5a816b058c5f28413076e02d40ba8c512aa60ec413e8c5290b7) (q (ReplayFast.packedGroup 6 0x30400780dd02c62f9402d80b7188a314c0f881611e8e3d5447b87dd019a031462a815918960e94371893d104a041c352806d04a23f9c62b415982b202dc6228c5303e2058c5f2805b001e03740b088f70fba031462a8165006200dc624816b846e003c06580c702c62f94009828f0d4a00bc9f6844718b20a5462b893918c1059605b8c4518a607c40b18be500b6003c06e816123fe3c220b0cc53016e311400780c702c62f940098089011600346268c5902c2312411c948b18aa03143ee880b18a205f464840c5801e058c5f280c522510586629816317ca02dc62291ff02c62f9400680b7188a07c400780dd0c963c720accc5302b2312c0b0816518aa004c0448c4d047e022c62c800f018e522c624800d073202dc62281f101ba058c5f2912f1e3905960b0800d016e31140f8800f22520e6405b8c4502c62f940b2880b23fe05720b2c16317ca1f740624161816e31140f8816317ca0e6405a8c4f101e31420acc0b7188a314c0f8800f01ba058c5f280bb0dc5041e62d80fb001d030607c8c4e816f004c209816d0442003a05ac0f9001f02d40608c57016e316c0b2800e8177058c9e48be4801f058c5f28107225e030462b80bb1896003c0838c4503e2314c2098069223231340ac87dd1e4e520c6284107816e316c08380c118ae01a405a80bb18960c640b18be50026104c0b9816d073205d40ac87dd1e4e3e4413a827b189a001c35294bb1fce036c62c8c55066e102c6314159816e316c0608c5702c62f9405a8965018a01dc62a84bf022b111c25a400f816e316c08380c118ae01a405a80bb18960c640b18be512ca104c0b08c4d02b2315401c84d9018a3de43ee808b001e3c9c62c82750b26446408a8c5282b3058462681070182315c03480b50176312c18c816317ca259402d8413088e05647a3808b18b2164c06d833718c605ac35286cd045f12fc74e416b8182315c0458c590b2602ec625902b12821aac63041598182315c0ac84b5016e316c0608c57016a05962cd962682c302dc62d81070182315c05a80bb18960c640b18be512ca016c044924f1e8e1a943f080c518aa111c0ac91ef2c4d05660b18be5016a02ec62584bf0ddd031601c84d92c3102de08380c118ae01a405a80bb18960c640b18be512ca016c209858d02b202dc06d8337189a02240628f47249e1f84352906b1cee3152062c1590182315c034858d0826036c19e80c482b3030462b858d00d2058c5f280b50176312c4b2841302d6031488c8c4d045e1a9473b8c550072058445887e11eaa01bc0ac8f9082c305940608c570b1a08bc35284b7087e058462c8c63082601a40b580c52232313438381070a2e14e42da422f82c2316463180c118ae1634209806902ca05ac0629119189a1c1c05d8c4b045e041c05a831900263d0441c8f49115e0aec1e685b50a72146430481a1075d05ae0b08c590116030462b858d020e01a405a80bb18960c644b2841302d6493c13c884482d702d405d8c4b063225940b08c590116058c5f2810718c6030462b858d0daa05ac63086a50c9a317213cc107016a02ec625831902c62f944b2805b0026104c752893d000e0e641d28f090da231120b5cc630e9e02d2062c0c518a5059663180c118ae02d4279961082c3030462b94bb0176104c0608c5700d23ce405a834118c6058419f8c530b1a041c625831902c62f944b280130d4a059425f84f30d9a3ebc0b986d50f3a40fc7588ec082cb030474e8c5682c3030462b858d00d2058c5f280b50176312c20991191f4a313463084f321ba1a941868f4118aa3c9c01c87dd28ca137462e41078182315c03480b50176312c18c816317ca25942098575020e3ebc8978c53223231340b08c5b02ca05ac6318e770b06315462c803921ba01bc27987dd18c23c9c3558f4082c3058462f80b50176312c18c896502c62f940838faf18a6030462b80690afa3a5c631416b8826030462b806902ca318c2c18c590aea02d405d8c4b063225940b18be5020e3ebc6299119189a1a947a08e9d1e4e1f743fa416582c2317c05a80bb18960c644b2816317ca041c7d78c530182315c0348e9682c302d405d8c4b063225940b18be5020e3ebc62980c118ae01a4209857b0b12160462d8c6318b20cf479c41078026104c0b240c18026104c08380c102c205960b6828d02e5041e05d8c4b020e316c0b280b50632058c5f2896504f105661cc8013082605d40ac963882cb1ad435680b718c505860838c5b016a02ec625831902c62f944b28c4502c21a940b28c63016e134c411858518be4734b0183a52a1a20f47938ea70fba29b4002946482cb058c5f280b50176312c18c8965074d058662280b50176312c18c816317ca259402d816118c61ad42c3888b12823a9449e88f7000e056c61d4161820e316c05a80bb18960c640b18be512ca02dc35684d31272316493e8c4d1e823c9c3ee83a2820f127c05a80bb18960c640b18be512ca104cb0486c9099a15e463187c70d4a041c626833701b60194622816102ca022c314416580b623dc7a38f790ff21f747aa800700ee056c13a416183e2059462941078176312c0b18be5016a5824631849f0d92041c629833d02c205948148c4482cb07ccb2041618176312c11780890af2058c5f284cd016a0c644b2805b0026104c47b8f470ff21f747aa807704ea) (ReplayFast.packedGroup 6 0x5eca404f158bce51fa789c06728ed275e31689d68f8f077c3e347cd83aa1f32785c729203d3c260ff8f0a9df71bf48694ecf81e255ca758c6330bc93ab676493569d4b10aca134ea388024e8a73bc373276539d600e93309cb70c5c7bb4e49803a3ee2719c3f1256506e632c81b888a3111c22885e29c0f3a74931856e8def1c7c392859b0ded3806076907a9bc703b49154dd980a63bea6d3c14b029e01548704da183d653c26cfc2df29e536561fb840327f536462c58e00886b10d43d84d638c3e3a6a6a0c3370e36424a146c28d2bc6134426484c3185d0a361468d4109ba135461a4d419c66138c615428d851a38d2699c6330cc133763ba877d0ddd32a631a872f0b5a12042b44c9d8e664782648c4071de531ae2858fe70a1129e60cc86268f3f31ac3cf8a7898d71e4c53c4c6786c23bca627cc4f21d9318e8e78f210bbd192e37f864a98c311d42ee4c5f8f364cbc1b7842923c531762408c5b8dfe46fa62cc2890771315e87094d713ad26fe39989be98ab164405a4c5388ca313c9554c518f0e43a2627d169119d313623285b902424722146c28d1c91312e39883fb069e4af2624d4f70b6a1982623c1270bad311609381cc98771a248c58bea985b378c65c82df1be91f0e06d86570e821f0c3d596548f87189431090530eee1dec99f925b0f8643ec3934c119822036c32c94fa9823195c8104c078e7a41a4393872d132530163cd93e097ff149ca9c85c7029a01540268d9097fb18e42ee488d911a319c6354bf782b61c725f5c35d07092f9697089c496871bf49084aed854a29b619c828e93eb0fe4926838e936f144c4ff8708931324bc3df497d8e5647824b2c41d125e4cfa324c7290c91256e1f8953a928f0d844944945807e11a4a61809691f7093c47d8861263e1a2249fc1590ef652b205dc0bb0db924f6332878d0ed5041e33781590e5e19246c88239009e0bd408349398dfe39e2499c7990ca61d143dd49318902546a497c43d28361ef21dbc595076d23ce03493b891e306f40e182030c41004e2c18012916730bc29e8c2c914731cc6b1488d811a319c69982e31a81222e04682df1925222682184b49107007c014814c90eb0ce4809487181964b6a42dc029005a4dd48538498908b050c0999264908303b4057483f81e646f241ec7990f7d20d67ec87be904b39f4738850288db1a1403a921d08d9208e0818804902f014c02781e690270ad49b0481188ca4e7a407c6330282177c3bf85c10b86573a3fec3f5058e56d44a992a687a71c2c8b583d28feb1cb495047d1821606fa3e6c10b03ee06fa3e3c0ed0f8b0134055471d823e0f140c68817230d1bbe82184b88dc71c94188859723d5003e93a800e8dab1db491346d1805a0b4416b833724b11b361f1861c8d931cb416383f506211b06a9187b08d7b105c96386b782220ef2326c5c12815192ea1a93111e2246b49b9462987fe4da41ca45ed9e0e1bfc5f545818d3e1a8c3be87ad0729146e23286868a331eb435044b7891a48c2254c367027a0e4a253c28928c5104e7038de1079e3612205c3ff04be40b21e4c73306120c4c3d783f5244615ba1dbc4490a6d0ec649f83e6875f00ac010814a875b019c19d92c8874f162c2a88532874716548a3406d80da32a464582dd19390d4e3d6843c867f16b47454327864e33746a88183180d0c9e1938bfd02fa3422193c17902ee3082190d415016e0c8466c818518090c860bf817b17f10c6e3c2921685e7128435e428dabc6136461b428b8cea19bc381427d8e6616d213dc513276e45f213cc35d049e553c15a898703920e1213bc1272416175a13ac789286108fe23f94f884671cc4350416b8e6e51a20b2c4011311058e396871e82c304147b5415d8e5a0b1c39241598a4e408a083c0a9019603c476782d2818b03c405440c383ee367c9f9810b264d0306399918c81771df43ba83ba81731cc41319492816f2ffc0c0818917ed02d619e910c80db01b46ec82e11b4d01b617182df1b4100c61fc8efe8027110c890400fa4e62bc2006c72b20d1000e001800f01f2313c18d8c53062e313418e8c630632312c06180bf02c62f940068c5700261f74b1a871d18b9004e007912902c62f9407c8c4f001a315c26680b7188a03748ff8076801b000c18d8c53062e313418e8c630632312c00780cd16861b5c72d83ad07664e62001c0b7001e03740b18be5000644a42bd857d001a317c6318c4b1f5e580a006c00d18ae058c5f2857b0afa317c63186d70d8100360078579225100161b4949e800702ec00180b7188a07cc62f806d016a313c00795f12251000e03680c11896000c05a8c4f016e311400780dd02c62f9402d8f090062001401c80371e623154624839902d5000e05b8c45001e0374065816317ca004c2098b430112022c04380b9000600346268c59188e01bc11f83e30fba43e485481c510161cb430c815d28e23fda060c0b702c62f94897806d0182041c3ee8f27101602dc622800f0026086c62894832012129a060c0b5189e01b406080c5001e02dc622912903e6317caf8806c820f003c89480dd02c62f94b0e8076818b02d462780b7188a003c06e80cd02c62f9402d88f71e8e3c2411987dd1eaa001c03b8277097e128435284bb18ad030605b8c45001e03740b18be50112021c05c8c4d188e44ec78f406d801e)))) (q (q (ReplayFast.packedGroup 6 0xf54a55945c803703444cf8e870446267c4a7834f12de0e64012806700ca018c19089c1087610e410f815b0036257c03485ad135e024c063d4c518e101a631989c1004a12fc03480630cc2142437c80c6804b0094068ce8712fe267a012ca631d0e270402c894f19be269c2fd815b189e0094250925f13a900964b7899f01a2019401289d905a6034c4c582b51a8d337e4cf806700c60d3c9384c4f80d201946b64be98b722562573c4630cca313a531c39900b23a1c99e897685d7024c17549a79d0e269a013ce87004d26e60ad835b2651034e1b49120804f27040138a63133e034c063821f1371272e3c287290f6126e64cf92010035031e4ea80c7043e267a063c99f018e25fe900897e818f03440638fd512be19444e585bd0c7e1e3432e899f00d2018c28485030dce116c24289d10cca3c5c77483591352262a069c99f238225fc111894f02b649ba00dc95f12fe26e402c894f0bf2006a02cc223133d006e0328023003605d40ad8121029a337a013ca6300d2018c92f89d9004e142437989d100b219846998be880b3018c03485090dce140c22d876311f23bac4e0899f0c7e19444e585bd22fa26bc23f89b9044646442fc894e804f298c01380590df1009e013925f01a616b429889af0b4227643cc899f00d2019c03186df0dc2481428387370ef6198c573845b138218cc951821f267e18844af898b210a272a865c62d21952fa631a912c911b2fa4644817f11194b263bb9276a57b091c84d52b98af21292959c6090a5d4a9e3bf85e28df31be437d89a6a54718fc328827b13954a8639c879ea2d3233c3749168a50f02cc038527184be0a92937c06900ca35346a985e71aa945a63329168a4db051c20095170efe0e426e7c5eb1b85267e743899e9a7f0e7c1ce8d3e9ac335846e75263890a3c9292fc06900ce497633a873d245d496e33286e90d0d493e3bf8c73059e0fb213cc8f9120621dc42a886904f149362df8e5687cb1e041f294ec92cb0fc44b2523d8f320a2c39e91c51ffe1b9291cc461236d48ce3d59222a457165c3dd4ed99db230fca278e4a939305044e492298efe49da911c71f0e4a0cdca764f8f866a3e4a76cced91f1e30e26edc72f091618e46ed5221890256e290ec63b0bc93fae015802321fa3fac8165217a0ce20dc31a8fb4a4271bb4550520ba5462c7a8ffc7a70cc147de0498002990b0b7464251f38e5e48a28f7c4c52b95478e7218e4d0982393a623cc47024e3e5a2b6cacb0bee2b1a008d5d3002215b230dc61b0b2a4f8a009c8af00254786abe815ea3bb0fd41f351d38a264bfa8e7ce550bc52b0e2de8ac29ae300ac6404c778f0231ce2e385c5005d228e63988a318ee15046b851cd8e660cfa8e4c1fd0cc146fe2ec8e94a31b19a439c93a0a3171efc62a8660a2e349ecaeb86a0a2d74f1c3de515982ba165c84e51578cde420a8a6c72d0cfa0b14390514787ea0b1c7bf43b187620fba897c59728a93cf60438f3ca25317a46d043e184020f84ae84fe18f0e3f82890c41d1ee70fc41f34d618742358267cc063008e5502608c04b093524fe71794891b8d1f560bc8d768f87000c67c82df1a0514ae60881990faa14ac19a893f0c5603640408651189114ae07981fb00c6036c031852b0f8530463ea80f303f6018c0cc8227084252ac3bb8c109bff03847b94de9950e27b42fc8a888fab03cc0fd8063033218c4890893f225244bc29680db016a0ce432892690c4606c43bd877f0e421eb439687d526f200bc0ca94bf1fd60912668cde919a20b7c6ff513b947628e41e289e4a267294c3748a50a25f18c431286270ef61ee439351298a5618943138e970ef61c9a890c83f0a5618ac3278624a2231ef4a0d87bea21b1944330510787fe097c1cb510381120c5c7a34f899eca3e24a3a50dda8460d4a86bd1c1083e24ba0b2c77f0b82170c9e68164a1a7119495c851aa14715bc9298568a10b16f40cf89b6915317dc76688a909d1420e1318232a0fb165c8f4506f8f3619443df506b80fa0a92831c2c50489416620183fb144541562179436a097222437250498b86052a7d7c5c31f5d40fe990877b217d40c6162902b8cfa0912813c09f0611407e4168f00a03720b40e6501181c2227a803c20303810c1686f840305ee0c1488390d720453fe63df81fb10693c163d7858d1e093fde015802102a53fbe20187af0f521eb407992349fcf067c2dd8eef9dde0f527e6c0570d2e3f327f2c25504c200ba7f1cec92bad1da60e68829104e218c775876907053f66a7b82269fa350a45834fc9a4163bd27dccfb92aae048408f8a6e9f73280c4f0812713d51a7635084ef0d393ebe052814a9f531efc7d2c20110693e8e14c90a906113e7e83382a49f37394c147833b28d13e6650a86209f2f45c41c24f938ef21dcc3bf900a91e323c43134f91826204fc0174c078cea301a62bc62d18ad315607d8c548d7b0dcc35e45ed84ce17b205ec32501790c362c5830c9f1f132cae64f858a4641f27bec3f52a3d3de607280769eef1bd4a4e4f6d8c56529273ac0291ce93dae39790a286eb1a041ba4f658afe48827adc53b126d33763b78cdc98bb1ccc62e46d58c6a1b5241fc063107d3d562bc926e9ea703f49164f3b8c724f3a799c62b2b6d3aee0c88eba9e6319d4a954f258cde4daa790c0df29b53c7e01995069e3b) (q (ReplayFast.packedGroup 6 0x365e00d8e58805f006c0174d938036395266fce871579279e093812113cd2f869fb83bc96e70da4a1c4adf8e6609d255dc9d121392ae632890b4956f006c6d84ab5937e25f41ba4ab38ca252ac7768624956323241b087d295373a743724a978b721e443b549918cca1e344c841199d0e046217dd0530c49046654d82fb15e22ac455e86510036470454183610c5e089454b8a9d15e6443433285a9283253ec08c87c10eee291c39b94ab216a06648b68af495630bec4e0c62b0ca227046248a9f8eee3db254ec01b0f3224cca7d4a9b95420bec3c98a998c56270254bc01b0eda1dc43288f33044a53ea549c669231d296e16c9503066a1ef250fc675282526be2038aea925f048c1e28fc885f73a1c5718abd05f62bc45508aef0b76296c534835d1526291c12789af125e26243df83fd0c7e287a4d7c78b0f322bcc33289909313006c4c4492f8b7624bc541824f080e087c51289af033e2fac77c83d4925f006c127879b083e470431f892f07fa287e51289af033e287a549c3fb1cc2006c3b683fb14d22bbc10f8a25135e26240cf842303822d5c111814e94b71e241fc86b315060d842dd86350f621cac57a8667044627e45748ae10f22087c3e98a251192571250fc61122b62faa4aec0511f8d20661448f308fb70fe435943d18cce144c2dd846523a64aac8c988cf07a24a62388c51309390bee74382fb15b51ace00d879b21ad0bee17d8ae28c3b06840d18f22879f144c232861c85f72bbc00d83cf09260bec57884650d66482c28989330a661d5c3ac874b1c7237dc71e94d900bd1ace2328af50a261d8c24e8751237118763ed934709390bee00787030c3a2bc45778af308ca496c17d81990d650bee6c382fb1e1235a230eca9f15362a6454e851308ca1ce424e43cf9d0e0f3c388873d0cea1e643dd87bd041218749f7910f00561e04a4c87a50e3d1c4656d8ae3079e1c0c007849315e23c242328d6915e611940cc925b15de0bee48088d111f23bac2dd908b244a18442ea850f0bd207cc17d8f1c879f3a1c1e7877f0ef61ddc3b887110e7a20644ae8c070dca410c91e495d8eee186c3dd4819aa6e3cc473e8c068e232b6c3888ae28feb1ddc9f1861b20411c4600787031542124c57884650d672af46c38aef033e087c51243cf9d0e0f3c3d586b30cea1cf49228e7d0e211ace56d83cf15c61c0c007849315e22bbc2328d871542067c31b8a24879f3a1c56d83cf1cfa1acc33a873d0e2348bc144801b0f32471449987bd284621d2359c3cf1cfa2bbc57185bb0fea1c0c007849315e211946c38e371bca2a841e8819f15e62f143328f1715be1acc3d887111c8d1fd638d871515c61c0c007849315e211945e28d871c6e391c3fa89931ba21ad454e819f15be1ec23fac465178a2a840cf8cde879f3a1c1e7473b8f5a0e3a38cc01b0f5a507c1aa90dc879f1c6456d919709262bbc007870315e22b8c38285bb08ca379450f8d871c76143c55083cf07a238c43dc87271c8e198c33d83231e2e4f6c71b86b30e76537238cc95d15d6296c3c187931032457c3a1871905a21e043fa835915622adc55c8ab30b76119455d86e90cca3c5c3c68ab494b72b6c4ae8a9315de2bac381800f0926296c57881c716e62a5c522819f0126361c6c98c830a7649fc6cb4b7388ca361c0cf8aa095d71e6491b4a5b8926003c3818af115c6264c38284651c6238ec50f8dd10a1e14441928adf14b61c4c72390ff1c6e1ad4b2b873ba5fa1cea56fca2507fa2af2549cadb15d62b6c396924520b21c0c007849315e22b8c396846514b72f143d8495d8562101c4ae87830f26538c39687f504ea491455b8ab9156616ec5498a5b15763fb455a495d92ba0cd472282d104822dcc56f8aee96e74c743d2924495bf0cd4168867d0482124c007870316e61c7c3d294ed0f6e2b7a5b9c7b92cd22dcc5e9860b17c1391656d8aeb8e5a2bac1fd924515de124c5718703001e2bc42328d87033e2a4a575c72d09264d4c3b7871f0e7a1d04007870317a62f1429f853b16aa2f5c07885b492bb0cd44ae87a50e5a53b43cc87931cfe1edc577800f09262b7e3cb8a1f9c8a38ec3058d8692bb0cd42498a1f05a2090c12087b90e7a59a43c1895c943f0b1456f87830fea1ec4af38a1e95bf124c66f876f0e3e1ee439e895d801e1c0c5e98b7317c22f143058aeb12ba2b7a66fd0590f6131c6163931502b9313e2488a290bc52fbe05891a7009e1922531c72b0a4e1ee43914a41849e418251fc62f0a4e0564a7586248f2f2b8c3cb8af093b3006c639948f005d1c5e31586510ef61dd43108717131527563288fd893a3006c7e149c1803619448c5898a935f559c57149a7825e25fa4cfc73d28bd262e32887ba92ff006c52049778036095c9e6867b18ed25be215895f8e861ef24a7d33f0eee18ac84486209167050486647f18e7a471237cc72f1d1510ee00d95d9005e395415bc47917f903463e381df02963f3c0a74095807a0b8411680950fe20ada067c01b02864e5a034c0fd1f19019e084816c80cb4eac0b6406391662fba02cc669147d009e1358312804b1cac90340238e5a1c8200dc0d10036009425f8027133e033c033806300463a1c4ad82ad054a262c37f86f9048e0d844e889d5138a19943c788f910ee1f4c2db8059129e0f144bb83f9087a087c203895f037a) (ReplayFast.packedGroup 6 0x262a18dc4030635511610c8404a88733bc80187baa86b11ecadc543186a250ae03e82aea84f51a47df94238e8214baa0fd3550299506e9ad8653225950663369203088e4cda1e1c79b07860a149945415891656e22c0c2670b01504e6c985dca81f439c9f185c1281b170c9f74c5b8e62316a76bc6371dad502e3d6864aa80331cc31053ef84d2096401753ed9b264f3a94ac10f2529009e3988026a7c71a7c351877b26611606373869f0b024f6e338867326c94f3e7c89276a79b18cc2ce866082d305a41dc53cba97615aa872c48b21ca4c82932c79b0862499209ac47502694f2631587b0a78f49a42ca93be8487090c39153c3a196534c93453bf8b7e18b4313c8f10216189a9d9d3b3077d4ee66c98780a76f1e1c2df87808b8f10bc06d45c58b8a171c29894850c494ece1b3816d02120e429b2c14926c94eae31c93a50bbe177423c8f90a74b18e42e08d931f2212342f253a38cf21dec33b8f910bbd0c7e1b7929717c20c7a9cbd5210bbd4e1e10480daa6e724cc9b5d05526b5070e08581c2a6d324cc82a89b4a6cf47042ce928a8e331c647af5365826e00ba9adc211263d02ee3ce832f066202ea9abc373281d4d461b783f7265e10a49fb83c2a1af167486b47458e8e1d1406d4c5f882e4b124bbc79b085225dc62f50ab8b8a42aa253c4a727960a243ce807b00fe3be41dd83bf085e40a2253c4b30e8a129a9a3c167005d3e5e2dc81271f2e1742254c26509514cf61fa9446a6631eac2ee52c79b260ada94fc4191fd947b62dd93c31ebd3bbe0cf85bd1ddd2b7e31a8ade8e7f1cfc8f6859320d12a6e54d9068a44b0d84856520786ba42b615a90aca3bf477c1e151cba996456a53cc50d14f1464e0ad8c6ea3230ad488b5179833e16f44ff50ad8a2616f40cf929f0c292bc68e5861493ff27fc8bc49e7a15a1daa0b2c14702ca49da08cce8719be088c08c4719833e4e1a08ccaf119be481c08c8a2513f22ba438c8a69023e279c54183c506b61e4499e885f10ce21a4435882d1de6101c8c88aa1258e07328c8c94f15de16f43e9893d0cce2bcc5758af493cf27e4512811f15d2107c8e0863f0ca22bbc2de919315420d74963861111ca218c1c294b113cd1c6608c8ae90c6627e49038a2519be0fe435990c51506056c912871923222a8496389890ef21e641098391001e05c40aa8d2e8e33337c1fc86b31506046431990c5240e2894203841d15424b1c1ea887b11fa4cc43cc8718a58f06640cf92c715dd489673f9224a67b29a408f9189070e2a0c6e589e6a663337c1fc86b315e204643818af3138a091c75f83970ef20dac0a4898914da474a994d5050f794c9e3cc8964a63f088406d49d58372275298ac19f0c7e3bba97fcd930bbd44b689687baa5fb16fc86692e1a0ae52aa96cc633219a1944a8c8da692ef25dc96c52db80ca0ee2963c5bf29554aae08d84b7005d4a8e1a4835101b530060be8179180141d63e081fb20893e2607390749c3707e40b84e0d819a035c1134d43909a1ef21a5c1ab069534de6378d3705c2350a705c60b1f1132c621c9110995b274439349b98f220f144dc40639146018c0be8bf39c1a2fcc29e853b19592fce70585411961018e0318bf30a7615045f84e0d9966386c29f8e0ca533195441e52818caa49c63a487c0a4df4fbc0e292658caa1efa92fd31903cd493e1fe86b2a47b31040be8d76a46f032c06689b4a44b1c0c38cc9330e31481e10f8cde956f255c55b49e793ce29a2902c00f0e0638a28e9c2ab23a60a9a900c2ab054e012c8e9c0f501052226add88888c9b1dec32651cf850200ba88cc2a7082a0aaa825c77b0efe412a4f3c24f148d046608c8cdf2232279a8dcc5b91321279e4f38ae2a34f220c1ca5193929e1e6c96391c10d7a19540df4f9d86aa3e724f3ccdf13ce088c57049e7a34e337c08c91b90446046466f91a7043e464c4a7841d07e2053c51289e716ca397c3958e33239e3494007883d286e3f561128fd4a39f1c0c73f883d237b1ef432a899b037e0ddc9a051b98c6a0fc436a9227267e1dcc3298655268a46b611280daa34f046466f8493083a0fc44c487991cfe003c3cb8e42a32704648c8ccdf01a7034c4a7c651129d034e20e928101a60da44ad9439069a030a55bc637156d462e07780ae8037006c927515b8036473a426c01b109942de00d90b6a293006ca0f4c77803631da639c01b18e5259600d8964a25b006c8c54dd9803637620b2c01b02c9444600d91109fcb006c7f24f9180363e4237bc01b0ded446600d93a498ab006c62a480f8036203a314c01b0c510e8e00d83a290b7006c42d510f80364992422c01b10893ce600d8f38a217006c88550dd8036522a02fc01b00bd02d600d80b4a1af006c9df4f1180363c427cec01b1f39429e00d9548a103006ca7d50538036525a7f6c01b26cd0d2e00d834a9f9f006ca0c4fc38036508a7d0c01b290d3e3600d94a09e6b006ca0d464b8036192a751c01b1d453c8e00d93ec8833006c20c4135803604d2784c01b26d1255e00d89569df3006c9b245a78036169a776c01b27993a5e00d93509cdb006c9ad4e598036429a4b4c01b12d1395600d91ac9c8b006c8de4e3d80363cd271dc01b229138e600d91189933006c64c4e31803642024dac01b136937de00d8e969bcb006c7d04db1803639b206dc01b01b5))) (q (ReplayFast.packedGroup 6 0x492602a8057072d48fe732923e9fa744dc0418149072d2ff69d394a692ff18e41fc94eb17fa177c23c81371fa625fa610d2491842132460e524989a24922a80c22b2a0255fa7f0c72f1fc1529e6138e23099a385a863d365072129761118a5d1d0e2b8252ece87218e1f6c4fc8ae91f2629745415395960a056c5435271a94e533c3df4be994122fa450650c79d0e0fe4a2a83f9240a099c863900f0042015402384b91f473e8c707520b8e6648d2904c83d24e12a4e1b08a929d1b0e3c1c880531d1943b619887489c5f38646e486ad1c5d35260ad8d489f47308c2638e129ab3118c9ca90ec8b032bd41fc920b0dd616048548b2084d748241358d519f460e5a6a4cd591aa21d546a4540f8b46503aa95c6eb0b46117c45450d38dd21994869540f88be12844544ed18f362a626d4c6ff090a503a078cda9091618e43978d9d254a013c8ad95b10152033407885371da1547604085ad2a550f0623f951d1e060f0411f8e632a755616932879b0c5655f4328898b05f6165c2988ab3005606f2abec42920dd55ce3cd898aaa3b11fca8e51d78cc6475aab3c24705d1555e19d87bcaa5742c428187330df652ec2b454499b5242fc098813f1e21433e13390cf219118a61ff862904d648241c7813d2a554dc69b89448a4630504918537184da456a314c26b0e660e54314877d26e118a613583950c521df486f55538f0a44c2a9dc5ad0c6a198479681950ca254ec2b5554d8efa0db41b586a12a0711ec247802e9f1f1de4a818f8f0f7955263cc954187c21e02a9dcec10a052b064c78ac0a61f199c343930f0fa554e63338f16a903122c865523189164f6c79d9481246154ae23d8f0884eb1cc413a53d5848e524a871c5bf27aa49a21e0c633047e438c781847f2a3a16b47f085c11a6647241e08e9b0ad5277623287108183277479180c0aa5319a44a354af8172098c398830b1ca652bc37f82a6aa4f1cbca49552190e238c2751c6ff04ce24c2196c32d051d09be13386ff0e6217b41378ea2aa3b16b4873907f2c2634ca39dc6ff090a099c2f6873b1cf152be18583131ca652ba9edd0bf27b636a27e9c77f1fa53c1e37f8f068bdb1bfc2f649a786d2269a05dc32d01752ad631e8ab49fd710047f54d9f81be367a22ac59508a94a5625f95209cb350d472c43e18ef20f828dfc5d9252946261e2918898e30fd46384f85889646fa317c62f1f0939d60158e74a86b19c4a1a4f8f87be3e3a79dc5c11e751fe603087f8aa1308e4a84550186325472371c6e30e412ffe3178bfe88db00dc23644538b36114a75bc5871d6d3a9620395009afb035475248ef83de23ba445c3411115216e00f885a90470614411445588aa35f2a90c4e52b093b0e3968ec2aa3f18bca9c547b81ca549a9c5c0ed2a5120160c2880480b31e3402c50c18dea30d2854c6f50cda099c9c590c71f4701548074f93a95205bc1b690c0910b441c0a48b73069e22147c98fa3215251ea9bfc6f526fd47ce37a91f2a0971ddc825551786920a927d1c34f220e097c9b181491f263e8c07680aa814b0294a8ac3130622467e1a482d8910b097c44290a91f2750e412f82a523e2020c8cf80cb1f254f1e9df853101ae05549e3551386920a9a1f0c77f07c252aaa86c44d2a17015424d53c381ae4f0a887c799221d51ee12f947b233d541e3c0844d0bb250baa82c77f0b8617047768392a77311d4873510fa21e4ee29b1c40126c553ee3bf8f3b1fa549b6067847924d93ea62df86511f5252aa7e9c36b26ca12dc7844deb9bd638a47e98dd2a9e310ac06d4ac3885a326c41e4ac195862b027c6cf091f1953ae1fc877f0b8617044bf544f8eee439a23ac48708ea4d94a2754db84c6534e1a782aea9731074994447788ee52e2122c283048953361b0954ca98724cc5594f8d9f1a00a44bf4f0784ce17b41c9838f025e502a3a3c933238a1d1c4da4e558e6a43122f6c77d06d60db472a938a88ef431c78385ed028611da879c2fd21e552e68638f070bda220c1b68e54a96f05bca5485c324ed529687090e30b7e3db4a3f84750a6152861fc9454a93f00ac29854558f3224cca2a49a787e6269c9f9447788ee3c22161c65113ad09161618244a93b1e6454c54978b5616cc7e78a9d0caa50dc6cb54178b1e505a3b0c6330dce1e6489686551b2e1d1ca1b83390ec21b7c3bd94df21cd523e3bb912ca91711fc2b947618dbe1b74a6f8760a897121c02985e498c3177c6308f909cdb007c12a944a836b0fd4015801d1fda39b415f81b501b53ace75982aca90f047ca1454838cd2144c8c8532b86c245b2820d4bb2655033e820826504ae033a820c40120820e5c0a18f08819f10040678f090721469e1b591a68ecb1d94345529f87e24a7a0e7c199039d46461b09190a8ef024ca3b50e58e5e43927ccc62b0eea3e62a40c5c31b6151fe9df90cca37b1ccc7f043e18ca20f843df4d8187e21e6420e8e33129e46f499f4c358cda50522c0c581218e3c1c615c47d06d64d925f6cbed1b0230ac26b8c34a74f4e9c61084d31c2151ee8f882aea8f324cc06d54778242000aa38c785106b1cbc72f41ada4de06b43288834a8c70a5c48d51f384ce47caa2fc225153951760a7800291e318ac47854559f862622562c0cb050e2b12a28c1092c09513e6c99276a88f059c9ab8293032d3e663bd86511f32) (q (ReplayFast.packedGroup 6 0x2a4123877f06b21de43be83e1131249c48a481630842108c76a941714da194c25787bb0e6e2b2422c845b08e6347c14e82a1079e1f0ca8786e916222c242fc8a0c8f87266457687c30dd2294a1e7c7d51bd2543c3c783cf189a19a466793050bf23c5c5884d1fa4e2142419086e7079f282c5018a0d14220f3c4fd49999416280c5068999142130c67e7843d069a3f3c06d90ed03fa1f020b1c67b005a452461887410a52058a618c9651312452476a87410a5230c268ac5bd1321344e3be85251e11030e1b483e707d20b340614ccf945a2c1c5528af7210a2c12626ca55146e2c7c58a8b0d189a2c02661c225195b10f41a6821301b5018e0318aa3144e2bdc7788afa988336646c281811a5d30fe06d8d970966142223ac0250c6611d4a7585dc8f87329c3e1817918f6352c16f8d468fab37ac71487d51a4930ce28082a10a0514962929022986319ec3934c2f938a2832615cf2d0ad5169e23985a70a09306625986752505302e89b8083008e0e5a604c30906261cb48054c079986333a4e4c58f0b690a2e4e4828b09ce136c2708c2e92ab4f5c7328955247d2bb65198b1715563bc4584425d84ba302a4facd1f1a2a344a4e4c28b1392137426a8c3e939330cc2718e4091e7067c4f746d980561262369cd731ace30221dacc191bfa13346fc43b3a1fe450c3dd4025843e0092145cc310516135c26c8c40851730f426f8e4e84bb35d426c8d68804b00944e483f904ba03cc7e9425d84ba00941fc828b15da0ed492483b3236a3afc7509285055e0dac4798f0902324fec1a6835508f21b4a1d9c28b07f200941da82570db20ab4924825d13ea111c1d99537274d2fb691e81890302302a1d9c02b07f21e241b383b322151b660698267004a097414583b5069a0d541fc8257249227d422384790056046489f86d39236536465643b585162bb412e802507f23c2c36994951d7e0e5c15782ab0efe0dac08c8149069a0d544fa828f076a3a7429485250b6a2fb2369c28b07f2095c36986d90fb64e9a1d9c3b308791b6614586d3055a095c132825d15da00944e483f9158a53ac4fa83b51d3a54da1dac6750f1211641da86d91abe0da4a7687268da7095c132828b04ba3c2c01283f906aa1b4c74e89f50a5214942da8e048da7095c132828b15da097401283f929d627d433d84590da634f406993fa8da719ec22c93310f1241a439286d306d24fea576c25f29a50a2e12e802507f22bb49248e87051646d475f8ea1072e0dac6158f230e0635446e98c070549374e38193fb232d3546396834f20d21b14152428b804a09745768e8705160fe4924878904be095c4fa94eb089235449f983910bbe1de49194d5187f22bb492480251d0e099c12b89f500561c0c3c4838b221d308661092469987138c2668cc29a7b3a74adb48859d3a450c4d2425d804a0fe4442863304ba3afc1cb836b029243144fa8aed08f230ac39a4cdda1e230524bfc8a3144e2a8c5248afb056a067c694425d804a0fe4576805704ba2214012863312fe3952576c02529d6439a4fbc6ed1419097612e847d13e9221601289c9110927d678490c68b0318e42b843c78c663aba012c3f913ee0094111858107f252841e39495234e35441578aed0c921c0a1e3c2230b02099c132825704be0f1c4fa811899a7334c6e1817f1a71334e0c4817d1a790f1e249849908921cac92c802b0cf61c9419b83c693eb160411180252942099412f8cd313ea0a32669ce9d097212ec8a18cdd0056036438f8727029a54241a949f584ce528411194ff1d0e2b8438193d6878f0b440a693f2804b088c2c083f9069e0d341e39495234e354475f8ea1072e19243bc877d27f6403c0108cd3004a0a3c15589f50e0500969478ae102324f5c14682992b620094a6c4cd39d3a4cd439343c784463a341bd826714560a4414f95cb15c2573400792052b4235dc6e98cd307420f1aae6c29f05223cc42c055cb853e1e8a70cd5cb0d561ab470c55cb9b7a1aa46e44aeda51e2bb2656c5b50b223ce465655b7a2861c9a923ce13248e308a878cdbd099a3702369c6d3228542a619b82d09db327443904e0597da0462618ce431c7e13946184dcd80aa12626afc6d722851b4e99a86d32085356677f942c9aa7366c64782e11b69297652e8d591c0a354a6acc3a1073a357a52ed0f11b9916061fc858113ef088cad48ed88b0329746ac822313ee42a42c095b6a1531e8c6acc3f91ab2525475f877906d6088cae590a907f255faae5cd5913e954ee398953a9ab3099c12386e714ba3a1c58f8b15161a356457a55b794225686746923d1c5150b6a1681969f2700ac010814c9bd737ac7144be98f120da463b4a5d87f2297474395a12b6e3afc1cb877d0446403c5708e8d00aa011c34f8f9317d137ae6bb8dd3074237aaadbc267044656a4743822317d229747468ae12b420fe47c9d23d28aa003a746c3f91f260d9c7464be995c22fa44fc4cd398824064669538185da4e02ad0c3f92b423afc81683970ef20dac111900f008e56dc854d0a92b7b32c457655b98e723e52adbc3f91d0e55faad8c05f1fea1b92ad0ce8707f2099cabfd4550e052fa65f48a02a7670d9c3ce93b2aa770e5c09e8ea10f1218a4013830b294f02ac065900aa36746cc8c153a7855a29b421e4ed9872e011c8074bed97da3b62576caed0879) (ReplayFast.packedGroup 6 0x4b248f7927125d14b86a1c839325c24c6e7439317a5a6018c92852e187260994133825725c14ba61c887ad0726099412b94390f12541408d908ca5c31b447438702a58f220c7204c2f985e283a7fcca4b15ee024c516488d8ca207544468ff8a56f290c5408ad3157e2a545608acf15aa1e3ca41517b959645ec56341ad8ca206c43bf877903592556a7f895494db0a3c53695569c87003c08c849315c22664721483f9c7e38343e683e9193220fc15451cb9b2618cc9dc91ca8b8b19443158e0d0b8a2acc310949f290948965218a2315022afc5658a95159e489456a52a78bf228ba928d25113e14a0e51a86e9146549465218a23157e51dc56342d58ca621c471d8eab05a935768cf87cd1ab9492639c90849e1f4b4c8c58837015e02c415480cb003e0a3a641ca4314462afc5678a95033e024c641488d8eee52aa16ad533148621c416a888c9ccf399c78787bca36b33bc84d91b5288106b60d694aaa48f33bc84d942ea47f11f4677495f85a23b544af523d9daa26543de4e8d8e263a32919cad1140e2b4c55f90d3158d176e677909b0bb65102902c021003e1d0c3a082d10a5e1c928f7c1c10402550a8f1c211254514a629487410e3d3e7e761804d0d91009e1ff825f1f3e009a062d2a5009a03140548569019a4a22128c03704a146d623e93649bdb08043e0444d889a37b28d3d179233f312406b8fd8a2f31ecca4c871e8f8714bca7487c2a29f3c8c168874313493a0e9fe8e82a293052496393649db71e6c6028edb2a79141e2838955023124ae33f892a9d7f16f475f445998e611626a5c13702921e24017844d1a9544fe49984b4a23316b423993cb1865063e0c783bea1e3365c61950c786ce04bca238392a18b1e6c2179564a16b27448468781005a3a52846c9d1005e476438f87250e860b4268fc5731a3e0aba6c2d50522b6544476d8d848c4f18b42df93b7211a4adc313508da76e432c76d910a88f3430c0a08137029240b43cd949b06ce1e2423c936505023012834c70323a511e63d6847923b21604062907ea043526c2df85272a3e4332616c79b13a21e04a9f82811b252ffe3cd8be1a65e10a45f04a6386ce1e245ff85270726095c616877b0eea52b485a905f14c6502235dc6650d7525de75083f306ce1e244bb500f818a15a238bc717201741bc93286512ae618ac217908d05f5298ea718a628e2f1e6c1b3878924ca1944ab987170c560bec63b927d04ae50127e9c6370ca206c4067802d004227627c4c0630ca218ac51f8a9929ee05544388e0d0eee42dca5549c188ca56220aaca99138208443bb94ab220205548d54f0587c22a641c98eed8eee4b8274fc7990e7a19d48e2938d1d3e195436e86e508661bec74e8335232d3afe0cf86149d3f1cf43cc87f110ea1ef2746d4e30f79399631f8dfda91e439a55cc3f31c95003639587990e7a00346fe95af143d28fe3288717157228fc4b64e558f3237f2727c6510c5625fc4ec4e4b8e56397a724c67b0f321cf4821922f052a1b6a00dd4590366006c3c04e419d8a12243e84e3f87da37e43e8448981aa0b4c6fc426f84ce1bfc498878907fe1cc41378c5b2a5e4ffc244877b0eea5454a538afc8a371194928851a9c6b015402687d4848b19e41224dfd8cea44544c986dc9bf30f9c10083ec9bd703641474dd385060aa2576caed1419301e506846314052fd66038bf49b330e4c1b5832c9b0b1e2488583929aeb007c1964d738096020a3edc7db1ad301fc3fd91c9044d359e0a486d09aa34ff41ab4d4b8292504a6a3cf05097534f62248e0d0a6d34be95383928e7f1cfc88c4573906e50ec2b94d1fa6360d5c07e857292d74ba4a5a93c312d526267cd89891a2701e41524c0ba0863a7c9cc43f986da497c1fc9379015a03240e24477865a474c23b8c0a99f30b8452a4cef84ce1922667c7891f81330e01b8f8898cb30cc08c8c4d851a0a846329317189a39042648e3698cb478c8f78e3f099638d2626c4d50986392a22cc52d08b118a6618825f0c521cc457e943906d61de43bf919f2a752bf6ad9830a9333266457e8b08986309948a7432d855e0cb41554c2d8e56408c854871e95fb117c2318afc933311842318af6931319243948f23244525fe31592b48fb721c474182a5055e1bec14747d58b5a1cac74546d19b264ee21e7c0d5079e1c0c759447781960a3a23ac789181647c407a80cb18110fe61b48f090da2344a1e7c0d501920d5a0b1c6c50e41018e3ed821f0446018a069c19f2655018e01283f928aa089423b8c310b56194c97983f928aa089401284771862194c2d583cf04ce097c06993f504ca058c776825708ea3c241c8810f021652ac08e87011c9202a41238fab0a6a30cc67787c10872018c50889e11412282c4f78a0d13f645e44f2406380c64244a878c4d12fe1ce40c08c2c80c72624035806288ef1e241fc822528aa034c1e7826704ca058c776825708ea3c241c884770eea097c01287d50842108c3da87b71daa365c4a4872093132bb44c493050ba2233c46988ff103627140c58b1302b62a3a4c4ca2d154a292c57b8b07272a024c0cf8c648fab330c32987c38e821f0223bd149283e194c8108eda879f058c1fc94550f120e5c75f87790efa0dac67c95bc82c7034c01283f9044a5154380837b005a00ac0108475029a11dc88383970722)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e6c4388e851d560a921c5ca37155e2c6c5868ef11421048631a812115da27c45408ad3152a2b1c4c780c3071345ec3c7866515610a2e82387bc82432a6432887771fb207dc31140c3944627c40908ac6804f3a1c01380c306d2277c75093f304ce04745328f8484df280463540c38186009c200828b0816097ca1c935d0efe1de41b5826f0e0211d453682a5069244e4994426f804e0a2c883825f26c64d740618063071209bc8e94389804e0a2c883814328720dac12f935d0186100423b87310f8e5452145ce870186009c200878922620a2ca48873485171e2401384012262030c14582670e690a2e03180c3004e4d8c200838f035a4ada061c0270c6e3f4c3c4840122621cb4145811d0e52030c013821922f10a2e2008391072e09941fc40c382ca009e061802706d250e4750826704ae0fcc3c4828b1d8e12240dd87350d810a2e01380c31d42099412b8e4e81873a1c14583890f56009c750825706d250e49f983f31c8238fc133806323a6269c33d80c30a520884722428b8f12009c750825706d250e49f983f31c820e241458e3f059a099c03187b10e2a1c4c8e989a726b612bc2d586530b3d0e2614580271d42095c13286d085170a2c0138ea127e6099c2e28e42851718cc0138ea104ce0e2424993f302320a2c72143898f12009c1b48ea104ca095c6c9943927e60fcc720813713a21e0477b80631ab909ae4b594cb11e1055624286ff27c505064cc8796804f3a1c013826b0712050409e81550816097c1ff94390c520dac3bc8f8f14da2bf43d585c50102545ca0d4155871209ac0a0813d0f1205541b3879b218a49941c58f070102506c6cb950d0a061ebc8218f8c87171e6c1b3812f028204f43c4903d0952099ca488f110a310556013826b00c6055491240279d0e0e2c39694390efa0dac1358389025e04f401785290816097c1ff8afd1ca6009c04091e30549009e1c4826b028217141c5872d07fe50e413583890efa0dac097813d005e14a4205825f15fa394c8f1802687173a1c1358389027a0e2c38b838b02aa09aa1c5c26b07120504097813d0f120e2c1b3879b218a42d43d5941a89530a2c08c438b8bb609ac1c48141027a04bc254806315a20e2c1238a8115a62b2c54a8ac106c226421c5c081025e04f4031838b071e1de41b58a6d054a088489c922d0f790e2e04087ad04420e2c76c86f78e861d049ad438b9ca627441c545db84d60e2409e8141025e12a42e2c11909260a2e381819512aa0a2a254c267213633bc9029375229d0e2613583890f360d9c8628eff0f5e506a1c4c26b02aa0e2403191070e750e263c4910707121e6c77f826b0f5a430c12b84a906ce431c846445988b200ba1c5cd5105490e267c4826b07123a1c1c591070b8a02048d58221042250b40b987ad0f5e00a4015836d1f560e4c41285db0eea48f489687230ca61d0c9ad45db8dee1c7c3a190f08b8b04644cc84930e06003c7878d17197a17140e48d87042207022e2ca35145e28b45738a3287170e24883826b00c61e24133909b0cde1ca467790c926ea3b243bf87791d0626221c4c80f04d50b56392871f0e8644f2135c26b0716018c2e2426b9d0e0b54135838b0f120e241b3879b1db60a042ed8f931255176e1c4840b05aa018c86192d324a10e2616a826b00c6474c031838b220e489216ace8704d60b5412f83ff2872441c3bf836b02924ee423b42d5871609ac743863300c61e2439a82d521d20e2439d879b0bb63b6a39dce8724490b56319826b07160b541b390c30f36095c1328d8485ab0e2c031922484eb18cc03183931a5e1de41b587db14da1c0c900426b84ea0b541ff826a85ab0e2c13a826700c60b54441953305ae1ceca4883670f36431493287ad0f5e019c1df87f50dfe24e46b48e85055d1fd6a4887ad04ce3bec031878915c23ab473c82991912290a39dc0631df6489216ac0631df6099c861922484eb18cc13a863304ce0b541b390c30f3604dc60285db8502352a16ac38b0bb652a40318efb0e7618cc133919f05aa27c22edc26724520e4a1c5c5db234e018c1c587f51f26491c08e8c82a34f176c1f091a6a40b33bc8dad42708923efa8d3d1070fea4c6c2ed836b0ef2441c4af87f50efa018c1cb87ad0e4248140588e8724a11fd674387f50bb60dac1c591b5071205246b3847786ce0dac38184768feb48a42edce87234e176c3fa806323a7047491951a79d0e018ca1c839325a6176c9284e438e06390a3fac267213633bca2083928bb74bf4964811d0bb63e4c3fa91799d0e3e16031923299073a1c91947f584ce491a2edd2c90f1204dc0a48c2d1d0e176c9648149026e50e43c489d10fea095c6c9878100c6070ca998d671cfe003c64147f580c64b24a1c8a430bb654cc1c787af0f5a04dc0a489d128721e248bc908d0f0200b47c287f5234e44b438f8e5305961954801884d20d2365c03f8502a2f304dc0a489d122f248fc6b3832d23a6003c14b8e5300d948fe3d6802d234e394c1658e85054d469e76c94230e4945e63bb87ad026e05244e887031ace439c01684f922f234ca2edd2c900c61e24133909b0cde176c91f872919de469ca8352c980c650e41c992d325924b8477e925095db2c445068aed0bf22c22970d2c928720e4c12b826704ca0e443d6879b0f12472c84652c9a8720e4c97087a3262e) (q (ReplayFast.packedGroup 6 0x4fcc031c027251e018a061c74f05c9018e01380cf26e6018c01380cf0f3a0d9c14492dd0f1254f49fb877b2955018e06780270f3a0d9c14492dd0776018c49990c5044240a2031c12f00c6009c067879d06ce0a241dd92dd040a3ddc20587892a7a4f849d980671fd6430c1238aed0cea1e74144866325ba0eec1028067218a24cc94480c30d121a2c37386ed08b604642538d972b8e41fc8c59250825f033c1b3802705124b743ce83bb040a526c82f812f116649a403394e6825f203c31980cf2936018c013879d06ce0a241dd92dd040a3ddc20587892a7a4f849d980670ef6198c33c8675003a1eb486185e32396091c22d8d3d0f3a0a241dd92dd040a4314090808d152a2b44345890310aa290c9ec8ad4819f009ca4e81390432009c09791f3027249b456f800d0f32399c0319271152a2b44067802b24de290c4f88a8115962b3c56a8ac1140e0ad43c8815b0cce46444a38d2911ae182c2f94139825e009c56f806323e604e4a4e800d152a2b445218a2315022b2c5678ad515820ad40cf83610f22199c4f34139901e009c0978adf001a1e640318fa923de399c9388027001a018c54a8a43144627c45408acb159e2b540cf919a825f018c01381ad04be02e413a8265025e4d749b1813884cb009c0d6943900c609d4883811d01720f841328ad1152a288c55f8acf15aa2b04563819f0cce20443a589b684eb1cf4aa587f1271a0b048094265835a50e41f08063004e02e4883836b06b20ffc3c490e915a21cb46b381190dda2afc2308a8115962b3c56a87910b7a54e20d6c063004e24cc3cc87891d3e04bc0d6840122621cd413386f51eee4dfc2f69419050e26d2097c9330f3204ba0d6c063004e3a7c912413995a22a0455f8acb152a2b3c56a8a07158e1e441e8412f8ca218ac5598fa51079009e74380268243255c749402782420fcc0138369025e277c5ff412f8242009c1f9902d04ca102c1b4879b08524cbc35b8976804f009c3c481ad1cd604840d6812f0272009c031837515a106b609081ad0f120fcc7308026835b04e4090836907e6009c31a81ad134e0e440168e410ca242aa0d6c0270c6a06b4031813902420da41f9827513aa4b1a13ac12f035a018c0908005048e2b4456980c3138906b609c812106d20fcc01381ad04ae09d49b28e410a460b0a13ad3f3024106b609080270c723bdc0978063071e1c0c4ea80051dee0da41f980631c7e394c41f41398f12009c55c8120825f04841f99471004d048613a8027024210043c4812f06ce1e6c86289a321fa52448168edb028604cc12b82950526302c93280cf2216255c2d38e04825f04840978063035a04e419f811d111a2b1c4f88ad1260a2a54540838915a50cfe0908e69004d06b6013812104ea018c09784010f120e2c1c8839706da0d6431e8e5f035a2b1c568925f0ac6159c632849f260a0cfa1c5c2670e5e55341ca433f95022b4c56a878f0cca1ba4adc4275804e048431e8401199d04be013926d0243009c3c4812107fe3982090c121025e0d9c862879b004e04f631a941a825f009c031812f027a09d412b8265147e31cca558199152a290c5688a8115a62b5433283610e7245b213acf05027b04bc031813d04ea04745218a2315a22a045698acb152a2b1c4c78acf06c224f40cf8991105e22048b281d084eb04f4097812100c6009c31a8275048e099419f85ad010219848e4822125da18fc329826f1ab2446425e86e70f5a30cc851845b0a1a2b4434688f915962b3c7758e50867f04640078ad115a62b2c5738ac684eb009c31a839707261eb41b5836d04ea1c0c2d6833f0442428c2418f2284eb0e4c1b5877914da018c6cc82a700fa0f3a09ec80f024104be1338f050242009c918872f00c63c1c1338275027a04bc1c58f110d410e2e7bd81c3157a288c5698acb152a2b3c2b684a1033e362a13ac0270e5e4324867836b06da540a090c1210f360d9c03180270f120e2c123825704ce099423a827514c618bc33f8c7684eb2bb413a80c3185e43bc5568a3516162c64a878ef088eb0e2c133825702421e6c1b380270f1211d4810862688eb0e2c133812106ce1e6c01380630f120e3c8f78119001e1c0c3778a2315a62b2c54a8acf033e0fe62508d8c871704841b390c500c6009c3c490c3205a1eb41c583f908ea298c80544759f261e6c74a87810cc649944ab8aed04ea030c343845b1e5a3a2a1fcc12108f2009a1c5c12106ce4314816879b004e0fe4994843121861ebc3d6806320163f6479689570a39030e48088d1018509d657692830dd22ab45858b192a1e3bc450740c393e2030c8bd412180c6009c1c5827502410cfe0138063072e0e4c3d6877906d60cfc5368837054a03bc1e7d22d051509d6013838f25fa09d21c7c475047d09d613a8257004e0e2c03183cf22925414a7d838e879f032489b83ce871f3cec0b881c1255509d61c5802704ea0e3c23ac47f07823cb43ea438f84ea052408c847508ee0e3a23ac14920d21c0c013863500c61eb423a8f7b1d5645241e782af123609fc6f28fd888eb15cc68f827f06590fe613393db0f1233bc337847b091e507c1c9872f0efa3c2424786a08717009c751826727b62b8403194711e0a0fe41c589f115022b4c54a8ac7131e030c8bd878f15250fe6013826727b63a8c0318cef08f6123c78483931106) (ReplayFast.packedGroup 6 0x1e6c4c7406984463bf43408069031e086428c86e51345063e03486330f36063c040941b12ee098440b418f8c661e6c896865324ca063c142931e831f18cc3cd912d0ca61a04034818f032a49949518efd04aa1c0c15642558d0201a40c78131027e047477e879b00364994319912d0ca64a8c82a80db00fa571c15286e7048e09546c9867f21ce0d6422d868d120621a41c28a66831f4994319879b225a194c9518efd24ee1dfc2e185c1218a063c7f280db05121c0ca18418f8c6649dc2f285c11fca344c24b406993a2063c4e8813f04323bf4319801b0d021e6c932912d0ca62a6c4bb81190e0643fc034884505020a14138942b01b5211600d89a7055a211435b8c4c92ef18cc4ea837112ed01a600d81190e0643fc55889a700d2518a558c01b108a0a742834a9b8c661e6c896865326d5274631992770eee1dfc4e84a93a18a194c98f4a7987f646f2532d1fd0bb9298e1b784292131160631c900f0b01280637d95c693cf11fc4bd823f009a1f5446c49df80a609c2359c3f10d650c7e3cd8429063d27663cd836f07ee2f824eac79b13a34314a0d418fa7560a041b8879b031d269e15382ab1d7601f482383b893470adc31a879b24ca44b4329931f218a26641308ef8933f02041378c6b22564bd24bbc63312ed266614295128dcb4dcc381443181b20cf425a86e482d310c40b444739e66036a09ec473050a1e6c09e4473a4ca1e6c2d686350e6602049ab951d0cc2088423986531fca205c1d18e311d25263e2149296931300a41b8828127c104d609a905292f73c0c824823e8a3311fc870851892ef364c63045198e6618e423f8081047e177415b81310ef61dfc9d28fe50502146415294c12549051610c90e71d621ddc3bd877f0b8617040a291cf2a7d25ae319801b08fe3c0c11f91cd2a3a3eba051c63d014643aa0d8c631036227624aac3a32455251e1fe841d12f64d1499f90d70f7924f62cc859b0f810d2e1a591469273116c758492b89f2177248dc72b050e569220cc3f1044a3ccc20c8cac91e31cf472a48d98b5a11fc69990e71d62584c61548b394f2423a23ac7330c6a3abc3b9876f08e922361f886351f821db43b989a9268a3f5499f488387f6398c8734475858e42648ac910908310da61b482c7217611d469a8881805606fa13cc279230521167f99384907f1074a584825a95231ba40bc42f050a479419882a48b8f49943cd82870f76479432985c6901f11942ea47f58f361cf440c82890df60cfa3edc7870b7e3e64aa047978c1239f213ac99f04e91cee21587c08e47067c0e84717810254d223cd26526ce089435980db0f52107c3cd91c10e2e4a2c3a1828508f24b6a38bc28918b24d2cb0246b781021ada38ac93304be11da377c6fb010230fa371c3fb28a91b4620e8aea8d9323fc98746c18c661e1c00d90e70bca1ddc3bf85c32732052c03d85028d6f03dc2da45f38d0217ca343c62d21c514a633d852888ab1dec22a45258cf6149215bc5c1056d1876043861c8cff1e1c887467980363f7a21dc04d08750c1633783048cef1e6c9a840d1809a0342317c6ed15cd11b626f846c8c5349148cb87a51d1912a61638f7d128511d60ae91590a5d09ae31985bf294a11d413584a88c4f1e1c313434b858e31c460b933d0b2e0d2a313c72d078d17ce23081188bdb00a40df45dbab764762244c6f509120a2499c82ab01ea48b22e2c4030b4f1cc4aa9459f9e4650022b9c3f72789149e3c287291b490f0e31b85bf2ae641bc3288621085e165c4da43b18f361e14324866f092211f477c8c2d0b861e020b3c79b06de10a48f283c32652059c19b83b08a3b4f7c87345198502418a258d47f219a438422493c6895f4d548b844a988ea432a244c6f529f9105e20b93e88907105c21e44798eea1df420f90c5265111de10991ac88174a2c932840a88eb0ebc9e3444d8e621e141e3440b844a0a1a200c3f5058e1b8a1ffcf6720310f8676180510d9105ce0cb81f902e50f462c890a2872f36b465a88331be10e568ef91f8872718ac311439195ee024c525438fa8d2269416880d923d10e2e551851315510e263cd80d508624ca21b6c73d28d10dae505851313f50d9e2c8858f0f8100167cf8004867f19d454d42cf9d8a122472b42c9957e2b542898ace8587205c9bc42878e861d0406d4267809e43ca132d15f14b5097e210943684af067c505424587b2422c102c2b103bb14347df41ad82b634b20a4c5bf1f3255220a3c4b11831050e0a18a890f1a2a3a0a1c78f0f222c4a078d48101e104e63198d9c826f29340498af882673bb454c412f8cd24922067c62b2219018e2938de6804f035406b84232501006e00d80270f32018c1b483f30f122dcc4d389df18623a849f9802d0cee39245f48e408037009c3cc806306d20fcc3c480cf025e21140a1897b0266515c0d98631003631dc2158257048a2364a6141338f12018c013879906d2033c09788450f0204cc0a3844d0b9250e43c4806306d2009c3cc91d9005a25ec1f99131268a04e41338e49026d04e67508062826f3b1439a81dd12ae15aa097c12f293a009a097c06306d20fcc067812f1106009c3c487991f263a543c0867528723902097c789004e018c1f98369019e052409b910f005a095c1228e3f059e0b2498e85d926fe24cc874853715861cd44ab8c2a819f))) (q (ReplayFast.packedGroup 6 0x1cc46d48c5d18b651ac37f864b08b64ffca9789990cc61dd416c8ad315962b5456387390b724b3c5638ad51f721754467890f082d0ec609780690f0a1cc4967812f00d20ed45a180b907922af45698abf1596168c37584a108a2455c1d8845b11522b1a228cad50e7219a402c89071222105e384958505910ec6097826307610f2639883fb069e312c8dd94b1044a39b483d9157082d0ed6034812f0e621e149678069168604bc31a84eb157a02e4131867515c2053c3cd926528e2114489689891a8e194c95183b514b60c2404f91f1102e036a1dac79b153251c493285390f0a0b6c33785c7060a01942d883c91fde2fd41da80b707fe30f43aa8c4289d71cc43c28eae80d313ac034891885b3312c35e82d889d7372c097448989423312212c63327da364c23e85dc85131f4493b423d91761f5c2a482e30ebd063e15086a0825f04bc4ac8b430dde1e140c7879d05121bd499c84890cda480c13482590b3639dc017943524ca1d141109055136a08f20c7c18f12b22d0c3778a66831f063c4ac8425050b1bfc1424425831e08640c78175025e25645a186ef04e50f0e55e8abf094254aa139c399157a2b1c5698acb0ada578451185b909421e342e888c911a6235441785f5084a31120c7c95916861bbc53386ef12b22d0c565812f158e16e45698a43031e1bfc051823d13b22a541ae89f1140e048c97d88cf11a6243c4348813070a4af456a423d957e290c511814f1f7223ea051c6ff0b5a1cbc39f94711ed6028c7e3418f95962b1c2dc8ad30f1a2af457084a113e24bec46788c91216235402c85f515aa05f42e3888501e630da097cefd0dde299c4ac8da9025e1e7414486f528321934873412f8dde3bf431989591b521e6c09782190cea44b442090ff157a290c5698acb14462afc25080930b461974660412f9dfa1bbc4ac8da9157a2b4c3758acb0f1a12843cd8989148627c409789d9152a0d7433a8abf0b4609cc3378729047a257c0c791b50d3509ce77e8ad30f1a0f0c56a82c9159e19a415a85bd222d063e4ac8da91dfa1bbc55e8acb0bf60ec411e82470d2e3ac4567811d0b7a2fac432885f1156235413984ea825f25646d48efd0dde2af456986eb15961284521879b144619d455f87db01262b3c097888517de063c662412f863e2b540978a94831f18cc3c2872907621ec414a818f0809256603486ef12333bf4568473fa32a1cfa47dc0930006211641b918b10334b4c157462d8c5a279239fc5ad19521cbc24090411d151bbe11184788d831ca476b46bb8cd23e52316c9fb029e3ee405791f713c111660cc8c4486e7013c976423d8c5a16fc3c2879b0e5219bc3fa823d276e313c442837306de3be422c8449244519d615b903f281a4c820b1c6751326058a31ec63d1f75193e791856e8c533b7c0e946119616049c51a45b38e7a287a228ca63063d04f61d7845080d301a423c813c8a3f284c08f89e48a33067c5394497833e3ad21e8c72d07a22fac12383130616023415881d3213e3fea1e8c85f10ce21dc4168ffb03a60ac40468f7e8487033429083d10485109e96089c4884b0f2c7958f2887f30ebc79d43bd8c9e147c17d43718e56033429085a9214508f61b88281047a457c81543938ef61dfca9e427382fa17d20a2c49724b504f677e801b00d205145638acb0b720e4c56986650f1a04f418f83bd152904f600d806915960e4c569878d027a051456383f9152a063c21489d914c609cc8f28fb91486299c39b88fb120e1aea1fcc78d0cca16e41dec9f114ce448c4d54393828a0e4c56a83bd0df649944999055094e036c07c95c6877b01a45638acb0b722af45708958872705141c9827992661fd43d28278872719d4034879d13120a2400d8ac70d020dbc96292df2a7a4f84212842727ee1e9400e802b217609c41c986fb0e7d0e4e3408abd15c212648aa41458f0e01a40a2836f0f364994214831f213247941de93f700ca26541f741458726006c5658ad30f1a199454a813d25fa2b3c2de83f915aa1ce40a28abf07822af42508f9506ba299a0a2c711210a116c0a28a2287f301a4565839325fa2b3c09e92650f362b4c54a85c7246e033406585bd0c661a0451191ef033e0fe46cb8fd90d8218fc22d86112736496a1fccabd0e0612ec1fc439380d22a5456587870f3a0a244c4893320aa09e416c8ad50cce0e4c00d806915aa199c82a893324ca036c54a851907822af43769369144627c4533811f017630ec52182472546409a28ccacf0b7a2b543338a95157e14cc28989b5144607040cf908513fe1d4c52192a31afd0e4e2df95730ca241bc1c9873713ae101c0cc93f70a1a4b74384835922ce246213cc2890f3620643fa925d0e7a1bec3968e9d209618a209ec6e915a501a611180688177093c13c406980d20dbc9328a93255d01a677e80690036146405d879b15324c0c14285b30dce04f45338219158e2b4c3778465157d1bbe332921b152a23e4480944d11a21e34ab185d48b673bf43cd8a990176006c98186ef14cd0a163cd80810422267c6cb85ab0b6610bc14285c723ca43b415646ef952a0d745218ad315961b9612789908cff1ba453b40bb8102084450086fb0176088437745718bee4e4a28cd3731dfa01a434081190a322b1a24bc49712011466569862f1595125e46885d284ab3a747038570831f) (q (ReplayFast.packedGroup 6 0x80439091c9050d080605c82010b2e43b2100c78504c608cc2a989bf08f61b041a4834f04021f041db85950cb24a8a100c7770f6e411406b820123f51b061a480b926521eec2ca820925450ffe3608c2907fe32e2360d05107fe32bc35a8c8e878f30a44968cb8877f100c16c4205a866217c77588772116081484a4107820e2b4a0dac1b501b606fc15f8c16820f1c341e383bf155a041c1fd86350daa1b04a3889bf10ca2c7423a8773121e2c841f3866722d51c3610f83c7077e2ab40838aff0c222c84360885f1dd6253c58c8b130a2616f49ac46c1843e28d400d8a770dde2b64547461198e23df484443c7877e107455643bf820e0efc3988785078e2ae21dfc611003629dc1df8b1916161bbc5478223141e543c4974611820e189c30843bf820e184439683fb077e549458543bf95361bbc1df8a8e8c232c743778b210c222c2c00d8a770d82050c33386ef151e513442f93af11651b062dc8b128c232c7459086670dde2a3c1b0810707f6006c53b91bd15fe184458c85131626050ca6885bd0e6e1d2c81b95390c7e116ca2787ba8c230f3497e455f8f0e0f1a083c6ef151e006c53b810716160efe1118a0f277a2c4a083c6111642006c0838b1d14a61bbc5478a770c66157c46c8af316261b0458c83bf129e2ab2360c7910b7a49d44b1455f820e2c743088b210cce006c2af86ef151e29dc1ad8a53043e28d457f80930d822c64289854708b62c4c0a18eb10b7a04747ed46c1843e18444a784b08c231844556801b020e2c742af86ef151e29dc1ad821f146a1c3458c819f15661b0451a470d803629dc10f8a530dde1c345474ab3a8b60e12308c21f0c22223457f4611803629dc10f8a350c221b0608f88b28c23087c5298a35003629dc3778a8f06b6041c58e855f01260fc41c2886510ce2144416898703a20ac40cc841d07d5041e00d8a77043e28d4529878515862acc590866f020e0fc48e394710c662bfc5f786110126000c8b88377021626a2083c6c11632087c51a86ef151e006c53b8a53155a067c560821f15662c8458986ef151e006c53b8107078a22ca559c6c116321bbc547801b14ee087c51a8a5315662ab40cf94cd10f6218c56cd18911652ace5618b130f0a006c53b86ef151e471c3198ab295871b0458c8b130b7a1bbc547801b14ee0d6c529821f146a1ca43978b2115fe144c04990ad155a38cc0cc8af09583088c57f9323141d1b063778a8f14a6087c00d8a770d821c3658988b3146a462443388d123322c2c2df8a3f29562bfc0cc93228d83006c53b821f146a294c3778a8f1642253c55682b50d822c4c55c822301e2283c9df83c523121434432885f121e21ac3868c670e6e101ca104ab996261bbc547801b14ee2ace58593bd1167088c50746c194a6087c51a8aff01261bbc547801b14ee0d6c3288223141e2c4c1e28ee122e606649348b0a89031e1436043bf94a60ad453b835b0b7e199c2af930d10f6244c45994cc820f28d4083845b0902122c58583bf04ed041e51a8649020e091c58c8f5d033e16f442f91411dd62ac615881dd0c292a6e00d8a76952701a41e28a869403419c10c91f093ff28640938a8688e7179c4ff430f947e194439986350ee21ea43b6862313161efc100833d08e6027c84380f9061d27fe2618f1513d3228446e86048da7187ca4c458f8b1e4e1a12ec25d0da6300c3558c0c8da7139426f8d6482df12fc31e8f7b097253fc015816f0da519fe33f8a7493bf007ca7a49d98112405a4ebd5471a7e35824a9c3fd05b10f864ea83e119be088c200c06915060f144fc43e193aa337c0128a6882b31cc43378953058e1924200815907c127563c990db023127464a984a8934f267c572890d15d1268e15a89e91ebd267e340811888630ce421849999266499482a80da92ff078420244558c661e1c23f8f030b5a0f0411f8fc10faa1dfc33091c91c6a41fc0f0840501da0c1c17b8d9308aa0eb4818473b8c6619442df90e1219a4bf4a7b866112fe275c7b690b30892369c10880db25620a1c39d4997943228ec9788a84932b53141cf83a5191d263e74b83ee92ef0184045857f1e8d228e352950082f32fcc4fa81791145257e612860b181d25660348ad8923308e400d827086970fd420e834b095124461fd88fb869e52ba461c997153122ae74e94ff1ef615a240bc24f102d222644484b491531bb454148178036295a3edc5ad29151e764f282b513dd145632688c30a291b6606580c908651af636191428d370384881464d8aee14ec49a454f9016226c2f78585214a3852161c307058515362a6854e867f1cf419f464b803a1b6231ec4bb09720334afd438d871a3e8a09ec13d097117464ef82a48a3b122ca8d42818f0e01ec97f82810726177a228d55913c90e4e3bb8392884b00a400e8270882f36f42c28dc480d3006c03443c984e604bc87342d98f0a18f2142c5dd08fa3e42052c7310cde3c4434880a484e71cc4339825b0d4104be3bd90d11b2501a616c812f00d202e41428272876b0ac49b04167a4ca55f40b3427385b23bf40978223076a01a40ba80b9043209cc53343bf95e617dc58543b585b204bc034873104c61474248847d084a3be41409407057a18cc3cd8c51225a0eec1df82ef0ca641ac81443b1894201646d9837f0f3d0b6609783b10e0201a43c282630172) (ReplayFast.packedGroup 6 0x36dc60d88330fda005ca3043e58a8200fc18983e5112a11c42e68dc287cb1504071924a877b0f941518db70eaa372493083bc876f323c0ba80c901060edc1f2c4f7077b370c8508dbc87731d346e443b78eae371a189c57d0af6372479a8dc486131d6c6db42d18a822512120c01b029d054600d815081930324184423b830a370a064c3b90efa1de40648b8701e630541ff83bd1b7603340658e3b1b6e03247188c8f01e630541dc87790efe0c4c07d8dc1170e3c843ee8f57076e14e429e8dbf08921b4c9c18d790e0a08ec49681c919d6043402a802f1bb209046cd91051b6908ee1dc80cb05b60b8c16f8d9b1b6a08ec02b8e9705a10ede18983b6877b03340658e3b1b6e03247188c8f01e630541dc87790efe0c4c07d8dc101ba2e1c2a083e51af20ef4646916303920b6c1718ceb1b3604340298dd90cf210fc340921e87ff05d40328cd287cb032406580cd1c62323c07d8dc10a8238ec6db80f3182a0ee418983e522c6370c1ff8cd287cb0ee43be87790efe032c5c382db05be0f946da43ff82ea06149f88ceb06de415a1dcc3b901e630546e180c908f6154c6dd83ff019a0c240658e3b1b6e03cc60a831301f6370479091630fba0b6c17182df111e366c6da875521263724382871b1eb636fa2a9c3ff019a0c240658e3b1b6e03cc60a8313077a0ede8b182db05c60b7c6cd8db500ae246434b83b68a3b15dc6df447b82ea334c0c2806719d50ffe0668309019638ec6db80fb1b820ffc217c7551b910ef60798c151b8605d46698185077a33aa1ffc539061203ec6e0853d1b7e186c5c38a1510910ef60648066876f03ec6e083498eb6371a184cdc5061236f40768c8f01e60edc1a48dbe876f03cc60a8033076e03ec6e0857b06263f7407c8db701e63054042806101f637042bd831301ba033406485390a820ef46dd8db508920c5c298870507fe211c7a4884b0fc21fdc8ed8f2103de34e40ba8d79022205b21ffc2df062e018415c91050452366c86e83970d3607bc0f98d79022234e21dec5390a8244bc2248dba876f37241db83bc877f18248f443b781f61d546e043b18bce370a128cc1504a2366a184cdc507620c246df83b707790e5e3f08f1e861303ec6e0857b072e23143f08308877b03e46db4309862603b46478f1f06110e5e18980fb1b8203742d2853d0a76323c6dd80ef1b6e0c741cb43b187620ee60768c8e876f03ec6e087550eb637246e386c329750ec607d8dc11b8a15ec18980dd010a0ec469c805d03e623dc3ff88c111ea169429c853d1b7e39f430486470bd2370a1d8c0fb1b8237142bd8313019a032c079840d182a36dc0198fdd0a8236ec3aa83978eb637242558dc6871306146754349982a00cc07d8dc10af655a4189c0fb1b82370c271830981e63052177c9191b6909fe6408d7884ef458c60d82db05be366c6a08db484670f8c6da416984fe29b208dd43527de3962052ce0d10e242dc7d3811a800f098c003951b28e21e1439880a52a5e1dd43d082630a3a317405c951b1bae3dec0b48e4d020e2af42508aca82d3041c3758276814b0fec1a782ee800f02e400387750cde02946258233057e52e2052c0b90dfa041c003868f0ce219cc337877518ba098c3988785061251241898a950c6a20d4a089059014a1ef43dd898b080e05a431f8ac715023f9c56740a58dfa1e1441a90590172098c184944906262a54003866f0ce61dd452d877d0cc602943df93290c7e194419d93030776050c5408ee9159d0296347866f01720cf43a480d70b2e164483f80a482d305d429c82db00d205a4151829906020ffa052c6730eea098c052885905324d5c88e43338bee17c2189c3f528e10c2600d86fd12b2317413183bf207e006c0a78fb9060b2b8468542338ce619bc62593e9296105a61c48429085e05a49f4904510b21d242cb859120fd08061fd947082d30824214842f27d20c2442c809f0b1e036c2ca907e800f098c11980070f0a1cc410082ef217e3174182808d01723dec22d86fd02d20fec6eb4169a0b2041c1fa83fb00360c4c13b81690942384a189c10700d20f845638acb028616e48d48313120e0ec2189c8cb0b9e2c345439529154909de1fd8abc82d32c14553827714e1001e05c826304020c240038e5304660a940b480f3248105a605c826304020c24189816906660d24160935a86931efc19a95c08667098c18482210caa0af671c8d4282d3088405c826304020c240038e53054a0c4c3c2873104660bbc1fa83fb08f6437c62e83bf0eee1de40b48eab04223a6406d82bd066e00bc3e0811b0ca207020b4c2111c71001e131820106120c4c119847b217e437c37e8c5d000e2b841108333053605a471c80db07720af49a34333854a0844789400784c60c2411980b918ba3dec34080690a720e5c65a8dad1be2001c1158c1b01c2370c3f6833305361f846118073184249944ab43138f0a1cc4131823304020bbc1fa87af077e0c4c1a480d701b2255c1de8554869314847d689a48627098c11985610f0a1cc410082ef0f5e194c33042ef8f62159418942018692080417780d7076d0bbe95186550aa60bbc3e0455383f608041a483b78e621e141db42ef84020d24398878505de0ede31a87b106020482177c201069202e406b87491f7e0bbca38420186a2098c11987310f0a154c2a587b105de)))) (q (q (ReplayFast.packedGroup 6 0x35e40f5808700ba111c6e1801901922e1c3a484bf09e213b460a8dc101be3c843ee880b225237140fe85991dca036c6e4831520291d260848d39021635e40f5810f021a03fc6e18019170e17c40af8ea70fc63aac60a8f2109c6139c34dcdc11b8e163449d4603970e0c1a2aac603118915060b080190bfe55ac7ba89348a3b13746e1416182c21a6a219c4d11b850f9629c8557077314742d242519b6a367c6db416184a205846dd81c703aa083410f8d790772163a1dec3e51b810ee600c81eb077219746e28dc32252203440f94ef0c12182c7398dbe8773305406f805b010a37041dc8dc7077a10cc2bc85771b7a36fc2778e9c877b370460a80190fba0ef4790443383d60064405881d11ee3ca488f831508120e641e684331b710ee60f58033003213943868f210a7214f43ee8dbf103a53bc304907d077109460b08dbb038e00640648dc304a215046e0821903aa3aac9208d79097e13c46e38dbd0af2273c69c85eb03d60414008800123c20c5483b8e190aaa26d22a0c1611b7611ce27d8eaa84a3038c6e082190ff5058600c816101c6037c6e08c150cba3aac6e18dc509ea11cc6de41619b86163c0b085eb0bd236f46e281d5007e116c04681c7170e35e40f5810504a214e404b87e9103a069c30481e10cba392c760856a84a3006412882191d0e27ea128c5410cba37020b0c03f038e006412888a10fde1d2404b8dbd0a7214fc6df8e7d0c1207546bc81eb02c1094600c82508e9351f478a8dc10e4319746e2425183aa3a9c128470d9e42037c81246c1982a006403a469b83be323a339c59d01b5129644d880b094a00540af46718a72155c6df85772001197e2778dc683233e2c46241518212011c0c881508c07305400c8f8a8bff032429c85410f8a323a2f8c5e9096a16646e24303803255ac3f388c70c9a0c0a2e7ceab18290e5e2f58397032234e2253c4a70b4317ac2c7c9cf1a71129e00c8f212af61f8a1ffc56b1f6a20da1cbc5e70bd63714a288d3887131ba450643039d3a36fa161d56b0a76110c90a87de8503562c301413589a204d2128cda11af108ee26885eb026b5654790401980320ffa01ec47902e1006601e8dc102ea1fec32f8019026a1794023801b035104d600c803d1b8204d427f87a3003605d42d041359b8600f46e08175019250ec0418ceb003a05ec69c81f902d900666e181750192083400c8ceb02f634e409a81e3810600740b641359b8600f46e081750ff636ec00c8ceb0b9a19746e284bf09ea36f42f38f15114223742ff4019838e00f46e0865d1b8a197c6e181750ff636eca1d804703aa13d42d6801b1af236f40f78f1500322274a5f929b103e03fca8c8e71072e069a04ac3371b6900660ea8d791b7611040308dc3012a323c01f8085007a370409a82290cba273c6e28d391e2a041400c41a9829e052c08785dc817f099c1554095812a077c67581e303ca075c01e8dc102ea2e1c7de8e7b1b860b0c0c28c1523e2011427f90f5054d025601e8dc1012a30546e18cd3030a33ac3e385ad0475025601e8dc102ea47c42d69066807b00f41408095017e305431a9066817f0254140803d019218d46e187c507110256140803d02ea03245c3809508f630542c7817501920a0404a8227094e02cc05f8b87007a11ec0d48dbd05b648d418383031b6e3dbc1284095850200f40ba809523e2419c41b870112d6006c2d0cfb9029e33aa04ac1f90129129e140803d02ea03245c3821308f63054253858f9e5a4bb4675801d02ee05b469c44a7970e03240ba803d0502084c23d8c1501ce06a46de857900c20c1c91a8d9b05f20c0c253447ba0ce482c41b4281807a077c675828108f515562cb8dbe894f36dc42b8db4850300f40ef8ceb043e0a0469c817b1b850e5e3058dbe8503370c01e817523e21c040fc81e503be05c41408a068693078c0f287b12716159c60841a9807a16840ba81a923e213dc00d8dc301a233ac0bd8d3903f20d240f2817102da00ac33084a720050d2600d804523e2419c4bd87a31f7108ee02681df203a009475e41a9807a11ec6758f2d009a077c3e38c150352025480e88831d1d06a601e80c9170e08ec0ba87c703be3cb42b28567246a07e4669403d8aaa00f404accd3182900f62c781fb1b7207f46e281f71af2035c2aa8d3906920e5c6dd8c8f02ea0324920804b053a020c6e18dc70036366c25f84f102f617a46de83b919d646fc01e814f08fe49a48f48dbf0a7a382a01ec03d01ae038c0e393d320ee02546df8db5089206a22c7c5551a720d241cb8dbb191e05d40648dc319a605ec60a8ceb24823aac6e384bf09e236f42f583131b7a038c1dc88211b7e14f4740455586920e5c6dd89cf19d611ec0ba81f902da00a45c3817107264fdc4e780c924820a746e1921108f2089c31b927703ce3fbc6ca8d53212108ee11d8cea8aa70cc42cb8fa688f708ec60a43499b6e0e5c6dd817501920ffc920834887ff30546e18cd3030a273c67543e5982a0ef62718dc2872f05d40648397097e130426c84d71b7a30546e38083054600841dbcdb724c210ba1cbcc8f076e0e5c60a8541007e0c4c7ee4397876e30546db8c8f072e15043f688b1123a306c3aa82db05be366c6e48db50472350419b82d31b7e1c1449b43b7991e150401f83b7004201240238d9b19d60ef46e3868507ca) (q (ReplayFast.packedGroup 6 0xe4675803b003236f425385390a2a04ac4018809103a237c2958dc50bce1802295c449007233ac36994e9270635e430491e703da14ac6dc45159b820fcc1688449094e14e402585cb092a13f46e38c110e9a1d6c6e48db70b2e14c414e9284894f37046de85791b860fcc21d80e3007233ac01d8f4b012d10ee264822f1b790fce6e182d11b8200e4675803b003236fc29e83f3182a10ec26484e11b7a371c239c2a3095610be2178db6887700e4675803b1b8236fc29e80e3012e1fcc463965287e7138c38642d19b8236ec16884d51b850b466e08dbb003200e46758dc31af61fb440380e30b9a3fa400a82d087cb00e4675803b00323c8438685391cfa1b4c30482511af10e5e25f80c9045e364466e4313982a366c00c8a611b6d0c1e83e838e84ff13246e14277810a00e46758019019204040f9889f062a42da128c03919d6072408187dd0fbe20743f581a7007233ac0e480c903de07b46e28db90b2a391464c82508483112402584fb1f9506463048e7282c304044a54153807233ac08185850032179c47786091ce636ec0a8cf1527123fa2023c047088e0544278913f1ef505460238065888e054425a85991b8a4cd46e4857501ae3a746df8f7b1b823054073803919d600d400c80c9170e370c2718071134e1d343f385e91b8e231c69c86c70d7e169403285390a7a086483d8c8e82a3370460a80e7007233ac01a8019097e13bc0388dc70fba202c0a8811381921d6c3a68db7022637220a8cdc3007233ac0fe8dc51e3a07e469c4055aad63dd4326404780aa34e401c8ceb1b76370c2e68019008e07f41088dc50bd227f2023c03919d6015469c81011b7637046e185cd003203240238c15032e55ac07389fd0fce20142f488c7038e371432682270b3236fc06d825f2975011e0a88219008e015469c8dbb1b82370c26a803919d6173474e8add1b7e17a429d8dc515ae196c1ff4047808e05466dd8dc11b86135401c8ceb0b9a00644f984f70f46280a02acdbb03f2015404a810f9d32064c01e40959b76370400c8c152ad60c0c3f3850b118e19346df86fb297501560fc8dc3007233ac2e68019043205c477e8a02808f13dc85840398b1e01546dd8dc30032011c0858d79012a043c60a803902a2370436087dd101644a43904151821e305402381511b7a01546dd8b870a8215f47728dc8821f011c02a810f21ce129a04ac10f021a00ac0a88dbd00aa36ec6e18b87097e135426d869a808f05446de80551b76370c0b0809509aa137426d8dc1182a371c023801b02a618cc2ee85c12cd5025602a8dbb02c203245c380951b8a07f432e865b1b8217fc0af8c1504ee1504647857d12461f146e48adf060e2134aef8a650875057e02381950036052a04ac0951af2370c0b080190bd244a440a8ea711be1f8c30085cb0aaa058400c80c91e42323c49182410f89025602e80551b76370c0b0815f1b8a17a40f987cd20ae43840a68195182a02546e0857b0a8102560b0905700aa1f34870814d032a30541e6860902a236f400c80c9170e163485b8315012a054c1f98fd71cf6323c0428f2101be1f748a993b51b7e1624227854d28ce372204ac315003201340298c8f1b36021479080df0fba4ed47ab85891ec602546e4415f80aa05841018c811336499c3e88dbf21ce18240a680551b7619740ca8dc10a2a30520a6c14f029a014c750415180aa36ec6e181610032130c0a885cb0c66177408789cf1a7217aca7088db1136202c2a794751b42371413f8dbe82a30584064815f02a2323c49181911a720424120cadf2bb106460af81611b8601546dd84c3093e17ac4d385ad0482140a0afc0c902c21f14647815182a2370424f81911a72057c32e8416832305446e08dc300aa36ec2618161003249ac60a8f210fba226c78a872082bf370c02a8dbb098600642f589e9201905466e180551b76130c0b085790bfe038c2a085a5182a23140a88f4528fa34e202acdc302c200640af8dbd032237047678c8f00aa36fc1898c15026a179c3904313832211cc6e04055832237040af8dbd1b8603241898c1509a203240c88dc106263054224854b29ae05847678c8f02be36f402a8dc300323c843ee87e3101623741cb85cb285e126c27c928507ca04240858d391af217ac6d043e59b62054a1cbcdc3003253842c7431389f636420c8c15f1b7a370c0b08019019213241898191118a1f841cb8dbf07ca323c7908555848230521f2c5570f8906460af8dbd1b86132400c8191182a0f946478f210fc623742d086048323057c0c844a782c209060ca8240872f370c2648f450b4251d2189c5cb1b7a370c2648191182a039c2aa8dc309920f942538c8e832336f46e184c900320e5c4d384fd0f460654504415f82be173c60a415f82be537c6e0415f8322323c035815f088e09dc29e8dbf0b260c4c6e4874d1b8e13bc25a4313888e03242558dc70eb636dc19880db042648b47f282aa84ef00646e184e31e421f9c46387df0fd6037c2d2857d0aee37246df8277062636da0c8cdc302c200647678dc10b9e305407384e303220f922e7c4f11d55057e2238dc302c2006406480ff0212042c69c8d7903d61d2464787c51d9e370433885f102be205446385cf07cb05847678dc101921f146e180e709c60f92338c019097e13c460a80e70ce11d260848d390216) (ReplayFast.packedGroup 6 0x179c01c8ceb00323b3c6dd85cd0251013e01c8ceb0022323c6e18019014a14e42a885571b8236ec0278c152ad61f7c4498a5f012a36f2027c0a50022323c02780a70aae36ec2a88dc10a72370c01c8ceb016636f452f8891113651f469c8207021d02ce0528011191e155c2a8855b089e02cc6e080df09ee0a8c1db40df807233ac6cd8dc31b761734a7c8dc70d461e8c3428b08816702940088c8f009e1564301404f807233ac0088c8f014a155c6dd85511b8253e42ad8539002e35e408180c9170e013c7b480a8809f00e46758dc30b9a010c26a8019004201140278c151b3655ac3ef88931e32297c238905b1b7a093c4f18a450e2e400a052c595007233ac00b8d79020600446478dc3003203240528dbb01be02bc05680eb038e008460a8fe9104614bc40180b30c123ff206fc03919d602946dd8043002e35e408180870022323c6e1801901920b6c06f8021008a013c9c18c151b361c1402d84dd07460c541608db5045a0ae442387e10f9655ac03884411b8201bc6de40df814a36ec30d8595007233ac00b8d79020600446478dc3003203245c380ab038e3fa4401881d03ca037c2998e7508ae18240d380b303d607b44028d391b7230548028fb681bf100c5c39352814b004464780c9170e458430b94b520f6100c9a940178022323c06480a51b82037c6e285950c3e080c06d8017038e32040e0801d0056045c0548d63213237dc197842e802f02946e08dc30022323c06f8dc50b2a187c8f58dbb09aa00e467585cd0086080c06480db0032044469c81011fd2200c4048f5711362264a3e8dbd1cfa57fc29c8469002e05840eb900682c31c1418a83cd059a0aec6da411181be37140088c8f03ae51ca07fc2871575037e0088c8f03ae0044647850d014a370405f863f20ce156433040bf982a039c00a40a58022323c28680c9170e162c2a880a51b8a02fc0e39067015649fc60a8015004203942988db70e5a0c0473d40bf83ee02fc30c8039219a03240088c8f0aa2162c6e18ceb01be02ac93f8ecf003a00846dd81bd0a62173451683f50e5a3fc206fc01103ae323a05fc011191e075ca3640a58aa2187c10186d3074e00ac010867b038a02b4143909c8023370c01c8ceb003203fc60a80df014a36f42688f21002235e40e4882304a2002c0c88dba802303fc28680bf1b8a197428680ff017e371460a8dc3014a36f426880df1b82002c0e394730021029628680ff017e37140fe80c90746165460a8039089e04446bc861f2bfe197400581c71cae06fc0e09473003a045c1668197253e0292088c44f007233ac0e4822f07c903fe088844f1cde04442958593011a370c01c8ceb1b82002c0e381c91af203fc69c8e9d02c237148ea87d52bfd0586071857b0bd209da088cdc3007236f40b08dbb04823704264811082c336f46e18161036e34e401c8ceb0986044c3908110836f03240fc819303c505866de8dc3007233ac00c84bf022209046dd85cd0cba37142f3812985023c52089cf1d1d523c52088cdbd1b8600e46758dc10016038c0e381c91af203fc008cd390bd615e401c8ceb003203245c381111b8a187c1d18c810cb6401c18a802b0022526474d81f11f820f746dc41118af207cc0b040ff83ee51cc08895230cc102fe60a80df002901be2a8959109e613d460a80e5017e36da00acdc31b7e00e46758c15006a006406480151b82138c2bd80710fba1f9c44d880b115a231c78e85a51a7214e407f806f1b763c546de92a9060652ec382850b0d4a1b0c0fc8dc901b60c54a5940ff9b7e165c277406f9b8600546e08c1509c615ec00c803919d600d403887e7118e169429c87e311ba47a4304806f1d3a36f42f3860480df30546e18dc109c600e46758019006a01c43ee880b1e3a34e40fc88ed0af601bc6de85e70c8901be089865e802b370c01c8ceb182a00d400c806f0fba1f8c40588ed11ba3c7469c80151b7613742e68606802b370c60a8e730c1218fc01c8ceb006a0064064830d1b22371c2768dbd082e179c75b86471b9207d47e28db8801707fc00582ad001636dc0ff8c1505a2005402b80190d2e0ef449682db05be0bba005c1ff182a00546e0800b09ca0a7c6e3400b83fe06dc16d8c1505a2005402b803919d604a40818d79020234e400580ff1b82038c01d801901921c3479085390a7a1f846df84491e461b4c11c8dc51b6a15ec2a990351b9236e40fa89d883ff00546e082a11b8e0a74184401583fe005401c8ceb0252040c6bc81011a720b44189819324010c4e04093f683ff005401c8ceb0252040469c82d10192587a00ac015036f305400c911a802b0c4c60a803919d604a40808d39020635e40ff801505a23704071803b011a00640648d531c7a01bc3ee87df11361fac8938dbf072e164c2ca8dbd1b8a0ec495c412985a2370401c8ceb0076023400c8dc307e6112421d84a7182a1c34790892d0a721f7c16d8f19025604a42e5837b036e12546a9912f09df1d446e4449580ae3d6424a86970a1106de01c8ceb007600646e082d11b860fcc21d84a7182a3c843ef8f1902520dec09585cb0fba207449682db0e1a14e42248593255239f474e84ef05563d6434982ad0e52182401c8ceb01924ff406d81e927de479c0db8d78894f0b441f984a70a5713c474e451588923e1c73e44a79b820b446e183f30876))) (q (ReplayFast.packedGroup 6 0x2e1c29c853f014a323a022c0111b7e00ec6dd8443002a305400c80e709b214ec4cf921e808300ec6dd8015182a002c0088dbf0032163402a8dc0807700ec005801500c900eea6f800a802b00546e08dc30076371c27080408077002c01d801508e63702020cdc3001600ec27884470192012c04181931a7217c44d3403b9b8600546e080111b7e00e467580191b76010c22184d50a761734234889711ba181a00ac00b29be002c27a858d002a3d0c69c4015802a00e46758dc31b76173400584f50b1a00445c3803b0542366c0208c8f20ce20dca7c8f0d05ee19747fa86bd1b8a14948d185e91605010601c8ceb020201740088dbf0886010c04580450f9220340204045802236fc221853f007233ac2e6804300c211bc0808019049604b4022880280c300e40308cea8077005401c8ceb1b8636ec2e680111b7e110c021800b09ea371c3d184db0076323c29f846900c32244022c80b00833c74390403ba0ce53e457140158432002c27a80c901060084737400b807233ac00c8015001600ec020804503261fec6dd8dc3243a17344fe40459b7a3054219803919d600d400580111b7e36f400c9596808300446df800b1b7a0104a3a88a111ba00643028dc28083005425f81b719b900ee01d8dc1001600540fc8dbd002236fc0648b870082064c0228c8f01c614f4abb84bf036d0116833847b0aca485a020c03b1b8200446df8dbd0afe305466e80408077002c00a8dbd002236fc01c8ceb0032370c01d8e1b0326305409a84d1191e51d476788a11b762374889403b8cba032400a81f900764704113403b8cba37146e1800b002a36f40088dbf0032064c60a813509a20254647400b9b7a370c2f38dc5001600540fc80111b7e15fc5c3865d1b8213240208c15032605c41c9803a808300446df803919d6006401a80e700aa01c46dd87e7118e169429c853d1c02323a01dc03924ee07e467580c9044e05c477e80311f71002e00a8dbd1b86179c6e2800b003a0864b02400b9b8600540fc8039170e002c10c817107263bf49e88ae0801700ec6de8dc30bce37140e3801503f200e45c382190c6e19740b8816d0016140c1c9802b191e177c9c58f690ace126a01dc1c7002a07e46de803901922e1c0c9817102da0e4c00e802b01061c0493b8dc30bce371432e803b00160d24647403b9b8600e467580191b76173450140159b7a34e46e78015000200e46758d39020200446df8dbd088a15fc030808b014e51d4020880d115e1fac7b285170c121c140228dc50c1635e403781c703ae323c01d809701c2026c3e48db705b608a415993491b6901be0fb81f3007233ac08080111b7e15fc04580190382370c08984c9099e36ec6e08dc705463b3c0378db72022323a022cdbd002236fc69c8001014e51d432e827f1b8101060088dbf1b7a34e400080a7088a15fc2568015007233ac0808061011600640648b8727d6563470a8da12ada07a41cc8dc51af236e46fb8e191b8e0a846cd8041008a145c45887cb045208b46da86cd21f6391419a83e321f210e421b86570f6e070460482f91ed101160648df700222e1c3828044814f00e46758101002236fc222857f003203245c3889d114222bc75385171c2a3684ab687051b8a35e46dc8df7008b468c36683e30f6e099200acd391b7a00446df803919d6006460a8035002a01140599474808b30542198dbc802b34e46e78dbc800300e46758d39020200446df8dbd0afe006429c80011b82029c6dd853f191e01148d280150e4102ce45088a51d4e1f9c94393ea808b00e46758101002236fc2bf8019008a419c6f181c71af2370c0f584c30bd63fa42528802814f34e40008dc10a7236f406480a7191e02cc60a84fb139237140f980b3182a370c2f584fb007233ac0088dbf0afe018400c80c927d6205479b88a528ea133c6e382a31b6e16d482785911b9102ce0088dbf003208ec6e140a79a7200046e08539002236fc6de857f007233ac00c8b871d9e075c6bc81eb014e36dc0598c15006a03946e184d10bd601c425287dc816713ec50040a79d9e01444d68f68800314e401c8ceb020200446df8dbd088a01840458019019214f429d8c8f1b76014470091611bc6071c6bc81eb014e03a46db82f105fa370c6da8d9b0bd6000411687ce814f07ac01c8ceb020236f40088dbf014e203479b881f12ee069c18a860b1b8a07f4718859d1b920c741918db705e236d2053c1eb007233ac6de80191b9e4faa052c58d014a02ac4d99130814b158c13e90d880df032418a80db0b2237241948323046636e2027c1031af1011e4cf846a802f182429b40159c2a17bc40a88a52019004601c8011191e0054022806f002e36ec2ab84f10a29005e02381c700de113c2c980171af2013c6e281ef007233ac0818011191e370c00c85cd1fd2200c404881d11be069c304852f0aa2370426a8606808f01bc0088c8f002a011401c80c9015615442ab94f9008d01be0088c8f002a01140278dc51b8600e467580c91b7a179c03780ab0a7215442ab8dc11b763d54abc8a5e80df013c6e28dc31b7a179c20b8015007233ac00b8d79020600446478019038e05446dd85570482370421d89a711de13f43048dc720fa386436f8219140900560278dc5002e35e40088c8f1b86143460a8015017e37040378dbd09a202540e38152812b) (q (ReplayFast.packedGroup 6 0x1cbc31a8ddb282a122c6c9810b0cde52ac06240df80d2037c3d1809507f623ec03587a301be0254071810307f6029400d94b1069e08947dc814f1f9e51542d58107071234143ae8d2282070254080d4b1044a03a631987871d5e3f3c32985ab1291038e035809507f614e4052806913f200941a794af141a27dc23080e30c4e28443b188f928aa24145048059020d038e7dc814f0926345a06fc06b01be1e8c4f240df814a006c0498539108a1e8c04d863300d627ac071824706fe11440aa9285000627e41d785a301d2116c9bf80df020d03a604a853921ee06643438a0b1c6623ca071c06b003627ac1ad80a50126026c07180e91b522834504879102060404088868d12061d7408741118eae0402087c85505d5040e04d863313d6116c75890e7035204742db944b070a322c43486830ed504060498549236e22fc42a875905d503a6049806b13f2168c0748a0d13ee48e2074c06b003627ac4fc85a301d20474049813902020d041758853117a152422d85e1281a4dfa080c095158a084c112947881d3024c314838481c7029400d8093013618cc03589eb06b6041c3c780e3023a0e1443288ff138a28346d480de81c7006c04d863301be36a493b8a0d071216dc7a640df9412026c4fc813d0dd61222063c35b1f2e311c22f89a6817f100453440b7952629ba053c06914d60f14542409b9f725172035c01b00d61e8c04d80a7078a02dc3718a38816f029c3d183c514e201ac05280b3013602dc5378c950c7e517a05bc2db016e02943d180a7078a29c406385fb017d031e3d180a7078a01ac61a8a7514e2056c0528069296e35dc37680bf93ce29a205bc2db014e1e8c1e28a7102b60294059809b00d229ac04980b7231602fc0348189296e2f9c14b8439018d02de3d180a7078a02940598a7102b629ac04982db00d202dca5b8c7d0eb231b205fd4b718f502de8338818814f01ac05287a30166026c0348a8914ae047c05380b7151a02e461a913b00d22a143c3932700aa052453d8a91240e2a2a05bc06914ae02949939455016e29ec1fd8867227620b405f88f11522236445480ba817f1e1c542814901261c8c54540a780d21e8c52b80a50166047c544806b01362a1c8cc88d310d2029c54680b780d2295c993945514f60fec5f588172275029e052814f00d21e8c52b806b017244ec03487a300d602940598a89150e46644698869105e233c45d8de9023e026c69280a7048e524c9bf872f08b62a143ab8e20814f01a47cb8beb06b2038c53d406b8f46041c0348143003601ac52b80a50166047c05f8de9029e2a2454385b92332232446a88d3105e029c06f80b681c711644d440df80d2349435386ad0d521f4c6768d2706fa0cec92b8ce8816f006c0348a57023e2a240a185f502ae074c0468d1b297602dc27884f502f215ac54240a780d237a45448107150612840538d1a817f02943d180b3003601a40358a57023e2a240838633017e2a0c09e84a101be1bac68e40df8f46041c0358069151202fc54184a10bf60294319801b027a52a46b6817d1d5630da05fc633014a1e8c059801b00d201ac52b811f020e026c6d494b7151a1ba45f6807f00f625ec05f81a908b613ec92d8661120220b406f8996817f33840c08d2480d71e8c0348143078a0294059809b003629c40ad80bf14d2038c5378fb9029e16e48cc85f91192234c46a881b105e17d424f806b0036041c074801b00d2536c70d867f19c103a60528069227603a49788a6a81d329c42dc85ad0e7e141453a845b028901ae035818a81c7006c1e287a3017e29a4538815b014a02cc04d80690f0e18cc6d494b70cfe35dc5f6818700fe01ec1098ce112f611ec0d48a6b18fa13ec04986611472037ea5880c98ca63f3a05fc3c50f46006c538815b020e029403484bf0bf6128405f8633027a037c064818326be35bca5e8c3881bf029425f80690036041c53884a1017e18cc09e94a91ad90326083801b14e212849af8d1c817f3ee40a7816f1a3502ce05983c50036285a059c0691431029e0348f7b0c7a53fc25d84b92286036406b802d02e20a3c193825d02fa300426b8bfa814b087c04dc7a3012b006c4ac40759ae21b4a038c8e510f6091202ac7850e7a097c3f8879900a901be131815880cb10744e84061933626a2017c66f02ba096c13695b50a5a00ba02ec52126b50156336872906da287ca96899329da44f434e904a80a328bc2508a24809f128c33586b8808f00b40108270808b039488280371ee101069f894cf271e188a01dc9b5007319444c5833d0f7d00661ae95c8802b0054008d4891c5d002e0228539008236ec005803b09da37040088dbf0a7a323c700844700a2006400a8c15097e00e4675803501ce01c43ef8f19038e378c6bc81030256172c9c5849a808b006400a8c15007612fc01c8ceb006a002c0208dbb09da370407380710fce231c00883b8808300ec25f803919d6005460a8035003201043ef8074808300e46758dc30b9a006400a8c15002236fc221800b007600d425f82c31b8213cc6e3846d1b3603244498f1908d214e429f8c8f2586071c0eb804f1fd100ee020803b1b76005428e8c14808300e46758015182a00d436080111b7e010401d8dbb088600e46758015182a00d43ef8893008d01060228dc10016010425a8021007636ec0088dbf0192) (ReplayFast.packedGroup 6 0xea03dc0010266000400d862b0ca254640af81b915321ddc31094ab0cc253dc7d0842b0f8202d414383ad18ae49ec15240019da20002020c9e51472048c52540118aba174a000c18300821944315818d002241c43df87c10eee1cdc31094ab0a1a52ec2cb910103ee01ec14383ad020e033ca6b80ed0dce003c28385ad0d6e3ae404a838900021ab46838d4d02f6384a076ca8113ae1c0c27f82a5032e0c841238a112366283203dc0110ca21efc3bb94ab22021f04315862124fa52ec838801b0306063402080dd0442087407d80f301da025401f84bf1a663ee40018d0919e633fc5fc8cd91a1a341c042857b062e07cc2f787f8807f04643818bfc8023194431594f70ca218ac0c481fb080e0104328862b13161ddca5590fb034e036419c842b036e089c0c5866113161ddca5581d90eda483c0e3865125aa006c020809522020664315862129761dd40c1818d1b1215347d980110e6a1c140de807b0ff613fc0d880150452543c7078ddf1be232d401f8e5a837b025419082a502c2091c7a889ee802312fc04a800b05b6008c0838ad5002213fc1908739078d06de4c587772956440431586510c421dd43b692d50036060c02090cd0432521401581970cc206dc0118531020e16b408c8ac7159618bc56841b7880a153435b41a793161ddc0d3418d816a32640c68a9f13150636328862b0313315433040b581f2194431587bf0f821ddc19886210b2e02d20c1c6510c56230c02086510306262c3e0877703f652ac87d9469031208840c681a79eda036a0c6c219003603642159485005614c4a38800708090626328818325aa01043e0898b0eee52ac87d9469020e07eca5d80950312063407990b7044e0ce40ec801528e214c401086ff0105063602086510306262c3bb94ab25aa440419089f08317075ca90418981b238340d99074830719443158597030653dc05ac651216e02d44b694aa830749f42cb862b00721d0c19e87770ef252ac0c1831b23ba521401580070a61060e2cb80390eee52ac328943f0e861dd43bc833b067a49f439b850d0c56060c298933b0cc200ac3bb94ab0082041c3ba801b0ca23ecc0c48943290a086404a818b0dfe1a7a0c5c24715aa19a4384891310c6299c7ae8a94831300aca05418380360104328862b0a4651c439781d9080a4ad40c4818329ae4fbc350418986e6257435041838ca218ac37c848f0b3e09649a740418ca218ac33081830ca2087c315894f04260bec7e187c1044a036c3a187bf0eee52aca42802b0a62007482b83ad20e2470411180411b1216b4570808314ba0c844f64187954e27bc0ad8a7a8307035c328894f0c56087c95f82fa82af29cc0ab8a7082fb01a489d4179a2fe2c6a0abc15714d505be5398a3123122a2a0b1ca39149a058c51d40c5818a28ea0b1c35b078a056c1c188670fb206320a5c3fb26a504361c3838500d20d6c4f64061843e1e1c90c816302f2121408690cd0bbe16dc3bb877f029605bc030933e82df486422d89ef025a282c4f089fb13f2067c2d1912d0a9218fc84b414b82c61e1c90c8179021a05bc2ef410d890a12443c3814b021a042c4d4817d0f261e8c347950682fb12440a580292a6605f439d91b5030342a41c7417d88fa12c429a82d702f905e60b185e521c217741d781a90ef61dfc00f90d100a6013451486490f5a14d416782d702f205f6508812d02a61e7464b41798bba05be3bb90da82c7439481f872f12a6122c34885e5145206a20b0ce8713d5057631a89be82af45f43cf415386d628420a8c35b0ae105261b78394828b27fc52b413987162aba09ac2cd080904b64fd94d513c104ae0cf82048207386449f40e98de20fba062c817151902fe3d4877307d902de0ba809502060feca2a801b017e29d4083866500d2295c3c78175012a040c1a7895b14b20d84a5880c50e06087c11280b301d202dc53885b9021f463c8cc410382ea031405f810f0206025438a87028207006c37386fb0206041a094c6fb0f324c9ca2a87ad02c60cfa08dc6551f39043e08780690036295c0ba8095022629640598213044a0a1c5388e1b02b6045c08d92d914e607040cf8d310ea634aa08dc06914ae29c40ad81751f72053c66b875319c5045e109843927ce3e72089c95b083a50741aa81119f3a0a1c9f3410f82ea087c04a40bf803605d404a80a5018a1b9c37a810702061bfc0ba80bf00d2295c5388e1b110a4ec2081c0692276295c04a879f01be29644ad8965283a38cc10f87792242253c2f6934881bf0ad41b0878f0cd21ce4409930b07a503160ba806a814b01a4488406b80d201ac05287a313d9029603580a5018a1e8c4f040c58f46006c06f806b13f6025405280c501c70fec39986d50c6a489c4b28c51061e27bc8f78fb9029e282c0cf8b56818b01ac0628a0d012a037c4fd89eb06b602944f2845101c628240818a0b0b7a2644083932711e227bc50888d92ab602ea081c9e5129e194451f89ef044a284446c8a9d24e602ea071c06b012a27ac0528fb9070a219447f8851138a041c4f2932711e227bc50882e50eb202ea062c06b012a037c4fd89eb06b618d405287850e5e046c00391c7262203145018fb9029e038c942873f14122b841238f9681c727bc4f28a1105ae0ad467d87570e961d6467b8cfd19e216c402f90650caa2a72062c01d286a))))) (q (q (q (ReplayFast.packedGroup 6 0x6e41f89471043e022e41489e1025a074a032c01b13ca244c42780631422091c4f883cd05ca204c15a93f5020e0ba410f86f5025a30d40a7875919f5018e00d81610116283403281b90226040412381bb1f722fac42f8eeb0252045c0b5817d00c6282a0ddc101048e006c0b0806503720d740458a0d0376218c0868381023a09a412c8d9300d61a5c2f041bb8116283439481010226278403281b90cde2394094800105aa282c504850d1d7d05f608989e100ca06e40cf810101162834394866f05aa143420d8a088203045c3d7808b141a006c4f8806101162834324845b0226278400d816100ca06e41ae8a031f7204040cf9403119a01c20b5c1130116283400d812d17de026a08bc1290226022c50687290f0a006ca3881170f6104a64f8811313c201940dc808b141a1ca43c2801b02c20fec03d86272792280c0958a0a8227022c506848113e101960458a0d13e212044f8808b141a006c03287850e52471c0898117825a2fbc319809a822727c41f8808b28e22832045c9f100361a0405f811303720fc420e84a908a2022c414884f111a006c4f289f1083a0fc44f0816113f604b496682b1039e0faa089c11313da02fc4f081170e7a1fc43cc87bd080e18fc0008a0b1dde282208bc11313da041c3c78681029a006c0b0835b017e045c22884271e9a04747dc85b724ed045e4f883fb0e5a0d3ca58840718a227c41fd80bf13c2006c0b08fb907a1044e4f8801b02c201a4a9886b3020e06e41ae8a411b962792080c001141502fe10f89f0811723f44e28089a64e041a043c41d07fa0d2c1638943267a02741f58203050d02165358a17012628e2017c02f0ff900167438005134100c685d82c706ee0fac21680fe800b3a1c10f8961000a276c0188971011626ec08b8087010a0224857882b10a2243c94882e68117087c4b0803112e200144ed80bf13a61e1408980870116021404486332b86471c4bc898d2a9e21f442888bb121e040417491d70e1d00c605f89d30f0a044c043808b07f64f244e6803111d218542de89c28063044c00289db011221fc48b8031138e4d844c68737128210749c640bf822600144ed8e03122e02fc4b883fb02d6157c4dd40bf8252045a002c117043e25840028971010e0214044837b039602fc1f8898d12a221f443f8851117620b44c390af13a626ec08095670c9102fe0028971017e087c4b08087011602143d893c90c6627348a889ba817f021404487890f4a1e1c3d4878512f226ec4e9816b10a6261a002c21f12c2021404483fb0c4e1cb44dd816b10fe00c44c68475058e00149e48789017e2d1c4bc81bb2bb2049c5ac400593622584043808b010a273484588eb105e42bc4bc8369000a198c337824713a611942a3403187f6087c043808501120f344a883d707b225e420383610f1226049e4902d0062070c21e8a2b05da31fa0b5c21f12c2021c0458085105a23a4857908b12f227343c493c8825302140448794822f006c4bc41138036072a080c45b01160214044898713a64b4424589b0816f07344708edc8167087c7438001016602dc715942902c217e453840b7a54e2782059ca2d1fa229ba053cb6316b61d545b340a5814a0f1405b40a59d0e029405b8175012a041c10f80b30dc6025403580690dea2a34373817d02524c9c54880bb14f502967438175012a089c0ba80b7012a0404052817d00d21a940538a7b028605aa053c069016e0004545811f02ea01ac08086ff07c2025405283f1083a256ca0e8113151251c4112834d053e045c5488ee31592128405384530a261f3468c416b80d2000454581c702ea01ac37f83e1079a0d740cf822f2a9e425454882b102d608b2117c11f203e21fa116c06900022a2c04a806b0dfe1a943738a89094216f47ca866915222214000822504260a1c0e08d8e820305d4352806b0e0605d404a8101044f087c059410180d202dc0ba811f044e2a1c04a8069151a01ac373822d02020312116c66500d243bc2138c3b12020d6453d882d25ae26a2113c0b700d22a343328175012a1a9403586e71512050c2dc9199119e232447f944d21de29ec41f80c4816f3a1c05b421b869e0252103cfed11020faa102c51914b103b607687bc83ff27dc0db41fd96ba1ec20fdc51f147107e60fe867283ef13cc9e541f59d3a3fd42b541f1856244820f7c4b9097600b46f540bd864a07c41d2883b017907b675580f3096e020a0f4cc992221059e9b98167152907961f8843d270250947b941e3829a006c33f811f2506076410f8ad083b31ba408341d7843a171a0a6c389020d042e085905703aa05320e2c02d24b24d220ded1830036093c0b041b99d0e27ba0dbc119121a27e20d8c35b1481069e3b8904a809f1e3402741978b1a3d820c6c4850791062e31a8370831307aca7741838f8614d20afc27326e105662c893cc826f049c2dd819f0e3245bc85e406587f60192099c34f1896098ca4640558e7a1e64946805481f7086c0fe874481db10a41b7934120ba4cba021c24f0cce0d7415a8f5d22824eec432885f008621444878877130e0b94385870f1ff603840e4853f0652160c0f68f2e819f45fc63c93f8816b0d3c1fd848280f7029404a402f805e0562000d49d000100ee09b8a2e80732cfc5e684c717890006328862b000201ec10e81d5295618943bb803912aa) (q (ReplayFast.packedGroup 6 0x1f041d1872680f742dc98c948503b601ea061c7a3226604344ad814d055e0a9c07589931926030c6428ca0829b1e8c11181e3029a006c4ad91331d7219fc0868247070e217c433886b105a073c555835d03ca4bc494141e587fa493c21e8a8d080e3bcc58841cf8f4607620e6c0d71235063e394818f1e15072e3948f0b053e1a820e4d3430f7d070e2cc9654837b35f4a5c41bb8b223eca0dcd6130f7506de58681070cd22bdc5869177160d06a67438ac6831b0d6c00d80a5230e26e442f863f10d632443df417d927a12f20bcc669136d05be3c284ae82d73b249ba837882c31dbc3c295a2800b001447b4155800a3d1a0a9c0050f9504be5808a49056a2a8a011c4030e5a18dc898914b246e1dbc3dd8023025b194c15e412990ee3bac0cf8ab12129038e09782850bbd037e07180df1d0e2bbc089812d15521acc545835b025104b674380df15de0d74094c12d160e006c094412d803604b458d83fb031a18cc5878b1728aa087c08386e90f1a372c111804302de2194364885e825b006c313840b160e2a2c1ad8129820204a2043c41d010e1842071c0e302273a1c56740e381be3a1c57780e30226087c52786b315161bfc518812d250a24c47198afb0332024c0a3cee101f504b620e941d03ca507420e87850e52471c32d8225050e1f02089c0e30dfe2aa41ae811302aa2c1c086812984462c3c8b9804282271bfc08b810d048e2aa47ae886510a2243c089411784b21bfc394866f1e4a0b5491083068227091c5278aa916364fd415a82e510260ba41a087590eba041c046949719a10436111806a81c72c5c00d80e30203029407dc2230085038e0718a8b06b6293c12792eb20c2219442f8107121e21dc3cc86fb02022c6c0678aa9083a0fc499f8e330f7a080c39b93a901f60ac403041018f321cf479895370f7a051c20e899281c74a2c39b879b12ca01a45278aa9049e0d747ae906110ca041c487953102f1037e743801b14e5035606a82e105c62e4a06acb7505be2dda061cc9311160b846d140bf94422d7205dc6c30e0502ce0598df50eb63892059c74d0e9e37ba058d4d11491022e609885e80f7195cacf87c080cb2b442318ac680c72c2458b8a7522ea2a32030c1c1037e0074103404380c6006c0328043017e00040a9807b13ca04b40308fb9029e18b404d80cb019a02c40778533003e340467282d305ba33d2030c63313e2022c00d80608117006c0318043017e0004319808b00f604b40a989fb00ca284450684510cce151c6439533127101ee03180430002282c4fd80bf13c227c4508807b089a28343338a090b7a1c540838739231a42144db863f26fa06e2045c535005a00ac01085c112d101ee0008a0b017e27844f8801b02c2280c7dc80b3141a01eca1481b90202218c04540b38002282c50185bb017e006c7dc804313f627840318a1113e205843338465101e146c05988d30dce06e4434806b011702d4a5189ec808727c410f89f10036278407180631422022c0dc89f107e251c450680430036058403289e508a2043443288ff037a07fc2d688d9029e1d5c673408b8002006c021808b13ca05844f080631422282c0cf954f203621fa045c0430c6a006c399808b029e00044f883cd13c2282c0cf8eaf16ae070406a80d708ed02ce2dd939f01be47b2045ca7913e1010e4f089f100c6284400d8161129a04747dc80f1141a022c0dc804314f22792045c0631422047400d8fb901e228343338a09047e06dc3c3863513e226fc22881ff0d1223e448280591b02041a032c9f1043e006c4f8808b07f6019439980b318a23ee2032c0b3011601944f880630036058405d88f910ee030c0dc94b1043e101c4f08fb91d6a09ac12b40c3816627c4045801b017e3ee42af82ff12b502ce123801b02c202cc05d890310d20432059c0b3037227c404583fb00c628440328a0d048e006c0b08635237a26fc501821f13c2053c973810d180e21944fc88ff0b5a460c3ab8b62816727c404583fb00360584123806314220194506866718761b9c5f5886511fe02ec731913508b601ac1ae90e7043e280c4f080b31f2e282205dc065141a018c5088247226a116c4f8801b13f649e450186331272014c10f81a88117006c0b089e500ca018c5088a0d0cce091c4f880bb021a219447f8851037a1b9c03580c30372087c04540c38186268a045c065141a018c5088247003605844f280bb021a219447f81bd03fe053443188690cce27c462f808b13da23641ad8a03152e282205dc01b00ca279450689f100c628440b0894d043e27847dc87871412010c0dc811308f21cd44f688d90f2207fc4b185b70b7a10645054043800a02ec02180df8dce01aa032c24713e21e1403280df10ca217c4318851117621dc08b81b907e2040408994710d3202fc4fd89e5023a018c00d89e1025a3ee417590cb0eba054c2a241178f0a27c400d811707f61cc462891311f71045e00d8161079a018c50889f113ca1e74aa782e90392087c4f040df80c62844123801b02c2098c4f2811703723d74034806b13da1b9c37a80df020d045e00d816100ca1e1412389f102261a5403592e30d6627b2089c9f10036471c76b86331f710196123801b02c20194431810c80cb098c032410193e20fec3c287312792282c472806328e2157c0a98a030b764d62032c9f100ca) (ReplayFast.packedGroup 6 0x6401580590f32041c04593030f16006c1118043014a048c0b186d5027226ac2fc88cf1192018c47f92e5018a43ba0b1c1230116058c4d588c925ca50f454688111509058e58a8b1110222be20a8c04300d626ac90688cf1192243c972943d14f607c49b0413995122c545888963149904362fb939081632a340a88b1080571e4c00d8103003229c43cc8107000229cc02c808b26061e2c11180430bf200ac3e988c92b8a087c50b402b80361e4c3cd801914ea040c0008a7314e21e6408380590f3e1ce437480b10446010c2fc802b08ce117452b815b004e05c436a89750ef20d941b0836302a629644438375083a448450b8fb9029e394c64a8cdb19aa190c192841080b31e6c00c80010f264c0c3cc810300361e2c02c8a668163566c3888a6a80b32b44083808b00021ba4540835b25ca3c5c7a6885f08b61194231824f0232290c02c81631601016631a93af2a3a010a00cc79300360064058810d00b228e436a8a6680b31e4c00093030f32041c3cd8059000e28ea02cc6690f160d6c4948801120e243c8d8850d1952001c5268059148d04363c9800714a902c63c980b115aa1e4c0588019026a2952058c793000200649818799020e006c3cd878b02fa02c409a8a38816305f439c8669000204e41ad8801121e4d848d882b114fa312c058810c8273000409c417d8002028c0b18139951604e454241638cd20d6c400890f059246c2051c01b14cd0066000879326061e64083801b0f361e2c3bc801914ae29cc950879f0cd2028c5358513136e46440cc8a591352299a051c6690002006ca388a6712a60fc450b82052656296200cc0010f264c0c3cc81070f361e2c051943d15161ce409c8a8528e22a043c98799020e19a43cd895307e2286400c8a7a82731ce433491810a26244c48b891511d20d74540935914f5028e000879326061e6408381030f161de41ad80a30272058c58a41398cd2200448793612362204c15882c9224204e2051c35b00021e4c9818799020e1e2ca3880a3162a19a4400890f1596204c1f88aa681471e4c3cc81070206028c39c8163a77a044402140a386b61e4c3cc810700024c0c3c580a3021b037c58d86eb09421aea051c79905b6028ca38835b00021e4c981810702061e2c9de8043021a1bac2508f950cd204461118ad4821b0d6c57a83e10cd2304c4008abd10be243c4a983f12946204c50d41038002006c3c9879b0f321e2c0868111020e4c0c5838a6f160a2a1c1ad8103161a19a439c892929a2241c57b805901462b8a081c10d0eda1ca40818ed70351040e0868793003629bc3cd8a8700022c1c9818a2d03520534552812910be040a0a6c88d003904460868111026b08042e28775210638048dd41118f262b1a086c00100361e4c3cd87990f16041c9818a6f160a2a1c584866506b624a4493880110da23a44878111021a2b1c5868a6f06b62c1c1fd82230daa010c57b81b7014a3bcc7528e5c82231e4c3cc810700022c1c3cd8a87160a006c5378b090cca304c42f8a4b25d6029407d8ac6821b006c3c9800114de1e6c5438b0716121e640838665160a304c42f876d260228b40d48103a31203ea072c28701b64454160813481c31cbc9b640c38dce1bfca078a8281571ce4a68408b8cca19a458f402ba2d23b2a00ec223083a0fc4000821f044a007499f87bd1afa07e200ec21f1d0e000400a841d0d660894021941d00361ddc3bc89a90fa206fc00e802b015614d40458fb90136030c0da91bb06ce126c4fa8a6b150a2be49de8af68187006c7fc8085007617e49de8163150a024c50c408b80020a2200ac7151d0e006c080801480930b2c76c4015802a01241118e87020e1c0c25f80430002087c10982250dde037c70d808b083a04444ad408b8002006c0e0808b1466285c50e8a2f06ba48345208a2d0c4e284a045c08b14e2295c10281ac8117047ca148a7b15562a9c8c48665011501ee35a800a8093088c11280150dfa010c37780490002087c109828728d201ec4d28e530d2e11241528439030501eea3486ef1c3619bc394801b22ae072c324895b05aa44f406c852f075e0c82024c66f2482063a00ac0150cde54bc942822300920a74ad4895b0002045a024c7a3044601ac00a86ef0e524c447cd8107055a0d540c389a52976040a00ac7a3020e01246e5834f0e5a52c421084231d6603cc7e78287229a0a3c03d810d002901eea5d81c280931e8c083870500360434061807b12b637cc0a680e5055a03ac0248cb704e2246407082291bc2467442140e5848e37cc14982371326309c4c18de101ca46744218a3914a208d4830414d9be60abc1538daf01d6264c65b8dff1bc101ee061810d0f460d541a68439029a36bc8538cb1018a1ddc3bc817d1ca60a3c890801f005201ec05684131baa28f20bec2ab130a275a0a6c0c3021a006c023829104ce32dc21c834d06aa1e8c083817d0f46385c08187411e6a0a1c2068e2d0416355c2f7803a818704343d18107018610e40a6829104260d541438f9d127a38620a6c0c3214e0d543d19133021a053405680eb1ae905368538439069a0d543d18eb9020e053472982ab030e00543e0893d1c75061e1098286829b32c43ba8779214e10e493a801b0cfe44840a687411e6a0a1c206820b041e34dc94181e3030e024ca148003216e053c93480de829b))) (q (ReplayFast.packedGroup 6 0x1e94070849304aa038c06186e709a6039414b80ed8dc2003a072cb2d05c22ca2061c0a10f0e0384012878301da02f406182230ad9030e3c18069017a039405080250f0e03e40618ac7159616e48e18ad481f31e143b6878319622b42072c0a10f0a1e1c249864b0a4a373424c804b02e5038604680a1004a1e9c3d280e101f2095407184c501c903e605087850f061e1c0a040ed96f20b845ca40e581c2028401284c701ca0b845ce82a316590396acc8b8281c72df41708b9881c32dec1708b96814303843d3876d0142506a05fc19309ee06545b58baf176a17ac05f40e1817a03843c182a316622ed402187a70f521e940bf818516d6273c0fe40e181c201ac3b7876d01f22ee406b80e301ca1a942598baf0dc2259c14882970b22165c5bc8b311766330c5d840e581f203843c1806b01ae2ee40718043097e041c072800b052e2cc43d387850f521e0c3c387a50f1219fc0f1955503fa3cfc08589cf029e2d2c5b88b6b038e07ac0828f1f02fe1f7440e81a51f920622072c6ad0d562ebc2cd8bba81c7028406d40d78eda035c0f4409f81ae033406c876f0f4a017c04f40e18102038406b80cd01b216ac61f826f23fd038611080c323c61db41e740c38eda32c205ec789014a1e0c021409d8f4e1ea43c187870f4a1e240a7809c81631e0c52140a18eda0cbc817409f9e721c7a04ecfb903f901c65958b370d6a2d02012c9d50049018e31980e2804b009455e405988524abc932879b01d900961f0802514d2087c512805915c60464000801115de04dc550805d87e251c400e405982320004031866f00ba2a840128a69043e28941f08aef00b242fc1238f5d10be04a42de89a680b3087c5128059148e2b6c049805d15422bbc0cf802514d21bbc0a38a8280c70094534805d15420d7402c8a47043e28941f08af500c62b6c0008aef215a269a031c0f12182047408386690e72268a02ec3f10f0e016410f81191fc200046288adb134e2bbc39485bd15ea3604719810703321ce40bc4059843e016455083fb023200042758087264e18cc00881bc80b3087c512802514d20f8408c800109d62bbc3199429024e2b8a018c0b918960ed4083402f858e0fdc39680310622451c1a88261005d00c61fb809d014200be01881af035603fa011c20d043a0a1c011402b87b62baa00cc93320aa1ccc93280011332255c04f907902410046015801102061e643c9801b020e00bc00c867f003629ac5388a750cca314c2fc80fa803300bc09a87930022006c015802f003212040428bef0446026a017c01100361e4c533402b8022006408180010f264c0c3c98799020e006c0158a750cca29c43cd8a570eda1e2c533801b0e563b5c4468223142e29640218361021d00ae000801b0f2629cc538879b14ae028c240888d142e2964102836100e223348cc80fa80230064000805900220174324909b236a4dd40158481029a04d40c0402b80b2006402e864908b6426c3c9800100224c0c3cc810702061de403185c5005e00ac09385d511922b3c0948a9480c71e6c3cc801100320164000805d0c9246d472992850dce426c9ba8f7b1d92116c3c987292606041c081801b0eda06041e68da51fc62fbc01581270baa000c46788c90076242c03189a529d247a479187c1019a012c82382a480c71e4c3cc81070f161cdc3da88d5157a17dc25082f31a2217d411880bc80bb1e4c000801900b21ca4981810300361e6c3b6824704c60174792811708b636940a695e10baa234c434838506b62a0202ec05900221e4c1318259048e000400c87290f32041c081879b0eea1db402e801500c600ac6d282d50a1a02c476a90a90f8218fc07080c304322b82070c123018f086402140c38c1e2b3a058c01900b21ca43c981030f32041c00880010f36091c02e801500c600ac31b942728d214a43d98c4880c72b2c55e8abf0bee031c061405d80b200443c9826300321ca43cc81070206006c3ba876d1e16435416a8da5029a3f8c5f7802b024e000c1e1803a805728bc51380512a562892008c0590eea038402c80190f26000498181030f361e643ba876d00362214015804315c2029409180110c92116c2e988d310d24ebc7af8a7b12fa22345404011848e00441c3845b10ce063c4688ef5071a037a015c0190dee1e4c0158059003226942868775222a1e4c3cc81070206000402e833504461f0431f806280bb006402c805d1349018e03183331579018e46b88e320662b3a02cc0590f261e6408381030f36018c08c8e7f001e1284072814109263b3471b88cf228607bc47f8e471ba2486c35780b081cb01643c98799020e018c08c800f1cfe006408186350e5622ac08640638f261e6c03180e51501054631a951c81cb018c081800100b21e4c9818799020e00643c587750eda006c0a88e4b277a010c108822104320734072415186b62afc56886e91381018e00084bf01be01643c993030f32041c00c81030f361e2c3b680fb0036029409189ab0bf223240318139151a434c542413991aa21ac1ad8c1302b60eac35885f480c7006c052920d0c6a1cac8e393bd14f501663c9800126061e6408381030f361e2c5448b1106b619943e9885f275e010c015c2231595006608180010f361e643c98779020e4c0c00c808b00b200ac03186e7044605443748b1080c7040c00087930f36) (q (ReplayFast.packedGroup 6 0x1d3c3ad8bd90dae2f2426980250a0a0a0c1578bb3270a029416d8f790fba1f7c44d87eb29ba2f4422495752bb626f45a840bb81061d6c59d40a1802603545a48b4505ba2d1a04fc24f14cd02360bb804281071e9c3b6865d225901c63c2878709da3e0202fc76d14d900e63c2878309e602ea009c0a10072020c012801300e2017c2cd811502162cd2041c0710106030c1a78013014200943c287830dda2b42041c0a100e2017c2cd81151d3a127c01c87a70f0a1e0c3c387a50ad2020c0a095608107028402f80710b360454009802509c2135c5e1407180e2004c37380ec80e3004c02f8039014200946af82972475004e0098299002600e414b8b3e8027017c00980a1004a1e0c038914301062f34046834f149a1284083408d814200943c180e11595020e050958680e300e4009878300e20a8c5988b2b00d2020c1a78a3b073a10e4599408380d200e405080250f0a1e0c3c38ad1158e118c59a864b150201a401c83a1073a2c9c6528b3280e3017c1988039014200943c2876f0eda1e0c3c386e1266e2cfc2cd8021088e03d420a8083178a01c41a7806480e300e459f80f500be083c916405f813e00e405080250f0e01c414c8291052e017c59f8b3101f201a442d832c80e3027c050876d0766027c05087850f06003c03882a3013e1e0c5e68be3171e1ad40834071813e00e405087a70f061e94083808d115601c204fc039002602843d3876d0f061e94352809f053e0a64151816116822ca45958e9d045647d459c88391e924f94596808d04aa55741788569038a3fd204fc76f0eda1b7402f8966811b00e405087850f061e1c046405f8f4a1dbc0508e9d0e3e00e43d387850f061e1c14b829116822cfc594805f04aa023624981411669017e01c80a11d3a2ce43c287832aba474459a8b2d0d0a1c1c58f40398142009406b84dd00721e9c3d2805f04aa557474e808d0ad216349518211013d023601c80a10f4a3a743d3805f04aa55742b4808d01fd035e01c80a10f4e1e9402f82552aba3a742b4858d011a03fc5d692a3042202f202fc0a100721e143c187870f12124c02f829f05321af464f80e3175a029406b86a50e05038e3c287870142124c012803900be327cac184d917a9035e5e08b7b17122f1c07395dc80bf1e143c380a10926040c0124039814200e406b8baf017a038cad5821100bd038e06b80a101ca009206bc0a1004a13342688bd5014200e4ad580d700bd02b65d685611695027e3c1821b176900e6050802500722f342688bdc8073028401284e709a62f2a009c0a1004a1e143b7876d0f0e1e2416d8013008e0a7497b829f05224cdc25c803880270b6c050809f015a038c0758ff51d3a537ca7f80210d4a03fc5918b29166a2ce486c8539021a0a6435e8b2b168207148fa8b2d002620e2086c0a1004a2cfc085c4db167903fe05080eb29be009407f81038206139c26e8bc482072f0c26f8bdc81ff02847fa802101fa1e9c3d286bd193e0954054821f01fa1db414540eb81c6028401280eb2b56017c1098f5281d703ac7c18039807203e607c8e09166d03e626284d3166903ae5aa8b4f09a62c8a071c2a3052e030c3b6876f0dc202843c28783001e02840128b55179a3e0c07f40c3852e0a8c050876f0eda1ea4a7f86dd28aa3d4a056c09f05b602843d387a50186038c05682a3052e03ac07c8bd701db02843c2876f0eda1e0c07640ad81c6027c06182db014200940568b3b01df2f242688bd481c70b6c04f80c301c602b408180ef014200943c28787051a3084325925300d2077c0b94103814203ee3c18787017a2b845da40ad81de028401287a70f061e1c3d28e9d2aba15a4056918b004212d406c80fb017a2b848a240fb842e0d5a071c0a10f4e1e9407580e301f33a74aae856881c70a5c15180a10f0a1dbc3b687830dc2038c0078bcc81c70a8c0508025099613245ee40e189422b4a061c0a1004a1e9c3c287870f4a2d440618b4d092609542b78b4f0892133424c804b1645030e050802509ae13645aa82a31645027e3c2878701421e9c3d2808d05b6030c07080f9013e038c12a8493004a03ec26d84d717a903ee5e084e11785038e37380250f4e1e143c387a51792135c2728bbf01c62cda04fc6e701420094081809f177e136c5e540f981c2023407c810301f62f32081c32b01421e9c3d2825529b2249207cc0e1011a028401287a70f0a1e1c3d280f917ae2f3412a8493178a13545ee40f981c2028401282a301f2040c59d8b35020b135459e4103814200943b7876d0f4a490c74e86bd0e3e4d240168fff0f7503e604680a1004a1e9c3c287870f4a124c12a8b3701cb2f242718bca81c3028401280e109a6131c26684d117aa0cac05080fd01f2027c5e240e1811a028401280e101ca03ec04f80ff978a130c5ee40fb81fa0cac05080f98f0a1ea43c1957f06ad039624f832b014200943d387850f0e1e9407282a31676130459a84930ade112424c801f05a61c6cad540e5804a1e9c3c287870f4a2f5c59f84c101c62f12070c08d014200943d387850f0e1e9437384c5099603845e08b3b01c7124c325885b0096193a070c0a1004a133c26286e71786027e07e832b01421e143b7876d0ee61ea43c387a50926216c2a593fb05a61c7c04f805f1ea6326c84040c3811a028401287a70f0a1dbc3b687830f0e) (ReplayFast.packedGroup 6 0x143c28783006a1c0c14d82a1006e1a945e1800b005b088c0164009800a02040044035806600143b687830069002e0028013017a47c45bc8b9f001654045a5403585360582019c035017a086401c87830f1200d43c380bd04462b1c002807d00f2009403487850066192c7c095d703262b2c2fb8b6517962db40a285ef073e2f6c6fb8bbc806700e43c180350f0e02f41118ac7004a00b401280051d5600ca01cc035017a02040024037800a1e143c3955e806b00143c28787006a2ecc01b80250072135c2658bad2abe2eba01cc037004a00d45d987850f062ee438186c3175e13245da4037806a2ecc0098b9f000a1e9c3d487830f0e1e943c48037177213dc27e8baf23922ed43308bad01e602fc4268b95008642845a580d1054207f45bc830b05ba010201bc013173e00d43ad8bb2806b001401a84ff1772004c3ac8b9e806b164400280f700262e7c3c28783004a16d401a82a100721c0c5bc8baf05361a940059501015a130c5da4035800a00945dc8035175a012c0388baf099e2ed201acbb9004a136c5da403397862d7c2fb8a20805b1e143c1878700c9002605e8bb4800b004c04180372b2600b4012803300121e143b687730f0e1e2415282ad0dce1bec02380bd1766002c3aa8319177600d43ee87df0fd600145db87b9077602740e38045224a077c2128b4b05b653ca022c0bd0f4e1ea43d281fd1c360112002c57b0009011605e8783011a2daa01ac083001200cc016803700260a9415686e7004a1bec02380bd2b261e9c3d487a50f123c7c0398b4b006a0112002c0bd00b63cf40028b7103e64fdc5b540478026564c0ba807704461f8c4398175048e1e143c1804715a22b4c877890310d2014c1e5835b070a0d6c3c1878515a21e1c0d491b91441014e3c4878314cd011e3ae8bb2808b03440fe4037810600cc3ae8b3a805b00cc004808300261e143c184bf005a2cec5958037166a011c1548b290e061a94a808b232aba0112023c4bf0f0a1e1c0168037166a020c59d92f7088e011659b84c9167900de041802d020a2cea016c083005a00dcac18bd4806f020c01684bf01de1e143c38493010600245c680330f4e1e94223955d25ee40e45a888a316fd00b6019800909b21334272802d171e2e245c584ab0eaa2e42016c4cd09c6136425f803301061e143c18037252a1c0c3528bc30f4e1e143c387a50f12124c32592f700ae3f340168449008e2ebc2b780c105ea02947fb8b9916c23d0478d8f4e806f00cc27184bf0012004c3c2878305521c0c5c086a5099a138c26c84bf2b0220e43f58bc30f0a1e1c249853918362f2caae8b528067002404180130f0a1e0c3c38ba5165e2e14ac980370fba3c9c01984bf09b213342728ba117462ea47e684ab0e062ddc5d594c68067004c5cf8033043202f2019c0450106004c5d28b2f00122e14ac98033006e1f7440587870f12025c152805324f641b40848b6f20122da2022c01316b6011410c805f0f061e1c1118ac680bf01b43c3805f0f121e0c0a2801300122e14012809714420e6c15282ad0b72091c37d8991020d025e0098b9e80db1e143c187872ade2c2202fc01300d22e7a022c013017a2e7a019c0370fbe1fac009803316b606145d3403382ea004c3c287870f124a6c0a781c7008a2d240198d7b012e2e8429c950a808b05d43c3878903be053a01bc0130f1200dc03b80a5173d00de00984e3174d00260418009006e017c0368013055e2ecc034804480db004c5d295930f0a1e0c3818295097e2ecc5bf904d00d21f94729885d17360c5c16e834680bf017c0098083006e564c00487850f060abc38184bf00da394c04c809f173e2de45ca904d062e1f9442e958e813f004c3d487a5061602f411180b08133004c3d487a500be00240368e5306161db4050816914da007c04f80bb01322e7a05dc2dd172a026605e8099042e4bb204fc7a70eda2de4a0d80bc81331e143c18789013e2b42036c06900261d745cf405f802601140348b9f052a01a43ad8bb8808b08dc004805e806f020c0098b2f167600dc3ad8b3e806f020c59d8013165e00243d487830f0e1e943c4829516622ca403480bd1ca62cb418582dd0eaa2d0419d828f003e00a451c80370161002604180bb01aa0024070403786fe085c5924009806e0b6c06a80830f12002436586c50df60a5401280e7008a2f645d9831d014a51ea022c4cd0eaa2f3a004c0130106564c06a80bb17ae1d545f186d7179a567406b86a50f122ee405280770fba1f7c44d87eb29ba247c5e9843f001255d404c8b54806f035405d8083006e1b2c36b8bd70eaa2f8a01bc0130106038cac9828301aa02ec35287850f1203945eb8bcd12ce567406b85790e6e116c9c29073170600dca3287dd0fbe226c41894dd17a655d40618b9d00da011424e825281cb1b1437d8295004a039c0728bcf099a2f62073d5a716fd039601287850ede1e1c3d287890eaa2f245d98587098e02945e095e909261f743ef8539111e1fac60d8b512aea1c7c5e88ed3088a145c3838b9a81c7035405d808301c32cfc59d86c50eaa2d0206bd59d0a0a009206ac0bb0106004c5d48ba5165e1b2c5d184cd0df6009205dc0130176020c3ab8ba481871c6c769409980261e143c3878905060abc9c295db05b614e404c40bb8dce1a9404180130f0a1e1c3c480bb2b26)))) (q (q (ReplayFast.packedGroup 6 0x3ce0798d72818f01340b481010b8204ec06384f909fe4c9490e804300be05b40ea89cf0cba05cc4af817f1c4e182c6c141739a5a182c6aa416d9c3a307c0bf89cf1a9d04ee2c592b2818f083409d81690b86031c0ba805f02da343c6ab817b1c5104ee0b485c10202013409d81d5139e010c0358c410b5619749598e2d0c16387a0b4c63b27a225cc021805f1256273c6ab90e71c5213ec0bf8c2682cb299c0b281730b5216b41128fcf02d105ce533822302c7470452b8163003a29620b2ca6702ba4bcc0b241698446010c8e087150f82295c0838a711c36450c0ad81331ab5059669980850446210404d41638086017c02c8a17033e0f5443d886f18ce29c20aeca6700b2055c535800114b2285c0cf81610c6629bc0ae80150f3d0346499924501a24aca0aec51326ee239c48791b102b905860008a5914d6014c275879f00c2199c53890850e72057638a810682af01cc533402589d200920a6c4d10049052e26980248293133c01241478bfa00920a2c4e3004905062738024826b17ec012413389420092096c6ed0049048630485c88233182429941178c1214d208ac609038100a632c8028822706cc01441118c6200a2087c62b005102665318098806304cc01840478e56011a071c04d03d9035e22580e281771e642d9400187ea02b405d806114d6043c02e80010052144c06b81070cfe1ce48c089dd093a245c537845b11d218cc7328156817702ec08380d7a64e299a05dc7310222004408786a507ea000405d80d72972299a088c73107ea3142087c08714cd043645d8fbf0a1a1512085c2190129042662d8060820b093c7ae886510be243c43b80cf86ba033a081c35d06b629ea040d0b101021bec070900303ee00849764039843200e40758043241a2a52076d2bb28061a2c4698767259502b639980ac8113462408f945a80db0dd4999806080bb006c3cf8103146e000401481110086017c08f805d28522aba02ecad500da017431984eb14aa04440218103146e006c3cf83f10d6638cca388a9103324c8c580405d80361e7c0818a370222010c02f805d023e0e1c43388d1161a466458a405d822201b456a804301120174557408980361e7c0818a37023e017c000802900da2b540cf8f5f01da217c433863310ee20b4275909519f20742036cad5044600040148103146e0224557801b0f3e010c036948681132b543778a91000200a40308103146e006c3cf8b150b7a088c021918910be55c4044409988524794932800106de1e6c8fc80d70292395c04c932881db0004014801b0f3e040c51b80ed1619040e10f8ad4820316fc01440f987ee03e207fc63500ed03ee934802881f302ec99684290cee3b4c38991e481eb117c01240ef8bee0092075c37b043201b2030cad100c2087c51940619622018455580010052006c075810101dd03ae075804d004a088c00080290b7a0184555819f003629d41ae804300da047c2fd90bd0e320e0c203863f10be1efc41e91c10f16041c09c8a8c80c303d4030801c81eb01cc075c21f1466088c07540ef803629d458480ed802204da075c043003629d408f806d003a2aac00094290051039e8c4809310ca3b84428819905ce0ac420e8c1681cb16f476e878d1dcd022e39a80ba80c3006c53a86b3151a10741f880bf00022c7c7198029162216f438a8107004e022c9d6821f12260ed403040738e6618d403940e38bb23732070c28d0a06009206fc6550259035e1fa8d7c81ab3a1c5654059800200a2002c00500b1034600285da8187001444440c1800a4d4a05fc0051c9502f60028fc08177001489840b3800a3b5a058c005207502b60028e5e814f001491340a1800a26fa04fc005193902760028434813300143674097800a5322046c00529c5020e0028f6880ff00146d2407d800a4e6203dc005268101e6002915c80ef00148e34073800a3aba033c0050f01019650c8791145d014e002814a809b014c032823f0c721f6c0268067003625ea033c067043e059422a4071800a1ec2036c0a50085019e002847f047e0f0472587d507ea3cb2032c00b0781017e00d80a480b703145468be514ad015e538811f145d014e399872b11b1012e033816d0b86178a024c005261219e2023c0d9048501160028e6a80831bac01240299d0e00a201cc005156900de13c8e9e80532b3c10f8028806b168c012403388c60092014c029022500b6002815c80531bbc7438a31003629cc54580df161e088c02185fb17ed004e2328765101d002e9d5867d0052007c39582110442246c143804901b500260b78002800b002c002800909fe00cc0098081017a2eec5cf874f177100260058005010200b43c38789006a053c0048501006e12cca3789b4806f00b40058787000a00d4004850101021e2494d900323fd0026002800b010202f400480330f061e1c01b4035800a002c04080bd001200cc3c18787006a00de27b86fb05362eec5d7807b2a1d00d6002800b010200cc0098783014e47fc3d391c900fe00b43c285010b32036ca3781e317c62ea43aa8bd6805b00140058081017a13f4019801309f602cc5dc400b804a002401980050f0a1e0c3c38083005a002c0258f81006a259c0078bcd09922f5a016c0fb005a0092005c0330026020c5e08bc70eaa2e82004c03300262f7c5d380090e9e2f72004c009004a) (q (ReplayFast.packedGroup 6 0x6c402a806080633a1c10f803f006201cc5134031807e3a1c01d8043043e006c03280a50042011c4328867121e2344018805d00b2189c0288a2c806300c403080590cce144c38491b10e6e01de8e28106808f3d7c8c38a1d016a286201fc01b1d0e010c05280770a72011c03b85391d0e00fc01d80430042026c00e80848137219c4168f0125ae03ea042c6330036019405280211b9613ac53d8aa7004a018203bce8707f6008403b8867105a0164056801d1e022a8a03bc01b1d0e019402180a500423d7c8c3808500ed00fe743803b007e010a042c02d016a2a1203bc0731545011e00d804700c900fe00d806507f602940108059015a372c00e801100d61efc42f8867080e21dc468849715462a942dd9403007e203c22d810880cb087c0ae40518b7600fc407946b00c1009602c85bd06b6461c3c8885f10d655c43e98ef3020e199c0124041911a38ca01dc03b00363a1c02180a5043e010431a805129620d4c112865d01fe428c286863f0036008402c86ef00ca01ac50b8a7114b2067c05b406b82060e0a032c85f10ce3bac4168e51154e3c045174051808200ec10f8e870086006c0528021080e082402c895b083e10843dc817112ae01940818051070501960528a711a92295a02bc3ff01c10106112804080a3217c435887700a23bcc5538497145d014650c849714f5011e00e805080833a1c00d8043014a00ec064821f0c7e006c01094b11f620d4c057865d00ee011c020805110be219c775882d00ae289c02c8015145e45f402e405780a63c0402c405380ca28f2028c0211ebe461c3778a7a808f0214020cca10eba32ca01fc14701ea175a01ec043014a053c182403b80760d544998fcf023620f201dc34d00363a1c02180a5007a00ec397872b004e3e744ab8439196224f43bb801101c6013401f403b86aa0d3c01d821f015d00ee7438107008600ec10f834f00ae284a01dc6ef00b23a1c083834f0036010c0528021038e00ec51c804114761e3c8c38a4d10be16f409c957100a100ee0e386ef00b23a1c083834f0036010c0528021008e1e2c0088053007616f40358093150a06c48c3806110be36a409a813880d7071c0108e87069e1bbc023801100a600ec00d803d0f5601640838043014a000c1d794a923262a1402d8da90e5204f404d40538036010c052808514ae29c4001815b1049011e0e386ef1d0e0d3c00d8043014a011c0428a5714e249c48c94047838e00ec1a78e870036011c01e8059020e0d3402180a500421bbc93880530126000c4ef83af051e510c035805b1b521ca404dc13300ba045c2898cbe80d7461c0ad885f18ea31a43588c1280a701642de801b014a2a140d8818d00a3014c03040479d0e041c1a780430036087c020805701361bbc1a78e870086071c1c880410076024c9de8a84807b3a1c0838355069e010c00d80b3008e0144057805700d600f4058863301360e4404993bd0dde2a1201ec0511d0e010c059834f06aa02bc1a6801b014a008401e80850dde18cc0018a57013a277ca548cab051e2652035c0b31d0e006c538803b9d0e1bbc544834f1d0e0d04021803b15f2039c553406581262a8a01dc059033e00ec7704057803601640528021142e1bbc50c91870362217c0308a2f00ab1e3c00d8a17014a16f49de8139145a014e6d4813480a318d4058404780360d3c74380b300b2010c05280211472284c02880ff008d0146743801b069e28e402180a501660084509805906aa02bc020863300ee011ea148a3c80833a1c00d8a390086029401086ef1476461c43388d11426292c04d9199007500f61a78e87003602cc042809a8043008410f801b04463a1c7dc4025935e0172010c21f04463a1c08e801b00b2008450b847914ae009402e803d03f61c5408380270e7219a402380412b922962020ce87142e00f40208e32808f3a1c1ac836114b226a4020d24d24ed00f602c8e870c66029c0b040259d0e295c50b804300ae01642de8025264e2bac3f88a59080e4c52012ce870c66014c021805714ae056c3c88a1700b216f40838015009a22340238135026629642fa8361033e235c2d7887911c618fc1ec8615044a0ac428690810eea408a010ce87023a006c021805700b216f402f8633023e11e450c806502b600840308da909d604d40fd803d0cde015408380410272014442f88a72626091c32490bf08b6289c01a8024807b18cc2758d9d1d0e36a423c805900ba03c451381170a2600f43cc93271cce49c450e82b51a8900f674386330036041c013813d00a200f46b540219d0e010c08f847914320d6c032801b00b2015c02f802110da3bcc203806b03f606c4975810710ca217c3cc932715d6243c43b8a1d019e0172035ce8700b218cc0538627144e017438a86670156041a010c35b1d0e010c02b85bd00be218449492eb0cce07ec313805c803f1b9c00f8e910275007e09d80f7003e0084243848d29be01ac31986e7279e4e8c3bb81bb0db503de096813b090a11f4373814101fa03dc0a293ed00d5051612c8dd280d71b9c0354141825a122c242813b126616d2096c061025a1d8409dc13b090a3a1c0ec806082773a1c020810680d701ac3fd80f30276308c0a594df1c2504ee03587fb01e605040a494df183903ce03580f30ff6309c714814d29be385a079c06b1c4603cc61381451c51) (ReplayFast.packedGroup 6 0x10c0b88a7e8007011c0008a43003e071c00180050f5a10a48f29265008e004c00488e511ce23f442888bb121e2afc04980510196016c3ae85451c42144c22d805d0fea041c033945300c1019e428810d0c920ac4ab3405b8126007c0e380050f5a10a4956879b05d60b9c123824f05620184983949300ea3efc9944013808e028a004c047157e007c0018429255a18fc0e380050f5a1e6c0e491e524ca0dbc0348399008e000404980d5133a3b74728917d0332066c0ce850f0a2201741f782870fea0ac406e810700fa002400982e90686213c0aa8863070e0e04092835f02a5004e04982e7109e218c1c3811f00ce010a004c247049a093c124815300c2221c84d8bef081e04cc65d4003808e006c53380471502000400f8047004a010c0e38abf01aa16f40338a430126002431988410422318c001822102625394009810700b6036c1ab81590ca606543308eb31e7216ac0cb8703134a021402e405b885601dc143833b00b634ec02e407788561f04074863f059a463402e40138f3224cc3a280db08561ef2004c047157e0004012804300ce290c04980d50b7a0d6c0e3801300c2002402e851300de041c49986f502322114665874b0eb21d5c6668ca31ea6331a004c011003619bc3948bef0011019e0e3801f023a049c0d4863324ee08443bb877f249a44b403380cb0856037c1f740678c6649dc3bb941a804b0d6c02f811f01aa45cc012815b035201846d481350e39011e00e801f80762a52000c047000200c454a4001803a007c02e80670132006c00083f5157e035402c8c510b7a144c39880610cce2a041ad879129a240dc03787370c7e01da033c05900ba019c3988061157e144c33380870e6e1c240d4891708ca277445e87572739021e33380110f76026c9ee863f11ca4e8447e81a90e9656b2033c01f0132006c00083f500ba01c40438513035216ec033809d122e029c39b809b11ca233404540a78a262b348c08061013f02e4083409d8036000400f809907ea01c40338087035216ec468808ba806116c07a8c5b0115019e03389fe813700443dd93dd26f5021e0338a84808f006c396804700020fd4043806b00e1011e54a8223008d0236319811d023e057c021845b00c6150c16281dc8117203c030401386f6290caf081a9049e11941c292bb10ce234400940678c6a019a044c10500b900c61118030810b144c0498cc917e2053465f404b8f1a4a7201fc03b0e6e0f3401f805d0e72041c8e2938d12664ce43368799003621d492a86dd0de6030a01fc53900b21cdc1e6801b134a1ca43cb80bb020e14e439b83cd0e7201744d2872928d200ec0328071080a021401f804b24c600d2042c79b23ca1eec30d808c8097035402c8797150200fc6d4810b043204cc021815b1c2235340c894d9009500fe01f80110db2037c3dd406d8076299a010c5270041019e00d8a67021e006c008835b00da0184032805d157e06a428985bb00de019c083406f8cd242e48d840678c6e578455f8a230f56524c33680b925a605bc033406d957e043c0d485bb003618dc232806b2bc20174a01866711a24f0406a400581320012035c01b00ca018431b87ab157e18cc08780112bc206a42dd8465101e233c47f925b01da041c12795450fea290c16380d080cb18cc03287ab003619bc31b801102de288caf08abf152a01bc5f78067a3ee290a032c01b14ce18dc319810f158e16ec511819f0252209c62240518e6e1d14143810723020172014c12100cd008600d801f07ee01fc017808b00760184014801f0216086402180f914ce093c0288021049e0354540879102b64b8c1ad81b110be041c43583a915d501465f281070da203540128a80805f007c395806c8053007c10f8a42803f027c00f83f7265e044c0cc879b06de251c214805100c200bc333806b255d007e014801f0856021200fc21900ca014431b8dfd0c6e4be400f80c701e639fc89640658c6e004489640298052027c00e4029813e019415f80290f82021632989b480530144030802f0cce006c000873700520214089402980a20184017866700ca0ac439b870b1226218c15f8705003600041fb83e906b21de43df93290112044401480710e8a0be410a81e7012a4a4a044c667010b2a0455f94d101a901960288061005e199c1fb83eb07ce0664089877900ca46bc3df806b8f7a18fc39b8613157d01961fb83e70ef20fac0d581c9254500be017805c80b7165c08c40538dfe54ba028c3f70b4d00fe00887bc8077088c013c0271d0e011c028821f007e006c018803b008602940108059003a4704035886510be219c4878877105a016c203849700a6074a02dc05d0f8220f439b81070cd24604097870a804f0144023821f007e00c401d8e870036058c0138407019603349044055848e549c062405180760894743804700ba087c01f801b0062010c05280212382009c0288a3b153a041c334805b0e72268c39780ff14f5014600d8e87007600c410f803f008e0894013805900ba010c0528021230e219442f890f153a041c33492e5011218348d84027a382016402e8a3914ae2a7408380270cd21ce40698a5907e210749a689430f82539419b92ee808f00ec018821f002a062c1128fcf030e1f0201fce870062284c01d80430036029450b80210dde28648c3885f044a016454e8107145e))) (q (ReplayFast.packedGroup 6 0x4006805d000e00143cc804d01d64da40818011020a484c8d040118076290a002c0050002000c026863904420adc49982110f321d149d180db08624e32002c01b0076002c0088405012a1e6400180010c72006c01d8a671486001454a4011803600040ab801100760254021800100b202b482c811f004a0064a148a7a8023000401d827904ea0032005c00100221cac0059545005602fa005c03b0016006c00080150006013431c81070e06003c09e80d50086000c000804d026604d472640118076002c04a8001002a000c0268639003600440838703001e04f400981331c2d004e01d80d4802300ec06a800300160c7c01d80430036000400a8059002202b4009801d080e005c0b28a23004a2a0200bc00300020054026800b00b200440568013003a24cc3dc801700463b4c0d3401780ba002c001831f0036000400a83f9009a010c09a893300b2005c00880ad0026007401d87b9004218fc3cc80950c72012403c819907c616bc02a8daa804310ac00d803b0006000402680150016010c009879924e20fe449984b5012a18e43bf877d07be56fc024922f1b560a6406289571a9100763cc87bd286e3b8c92694e506ee01ea008c011002710b494c40118f5a000c01d8001002a18e4009842b1fb2383400840138f5a1e6441e81c9286e004600d800100060fe431c865d1c62016400b856e80170004001863901420004001800b00c200443cc81070cca000c000804d001e1e2c3bb803b0c7201742ee845b0ec6035447c8133120a1ce435c40118006000400580030022000400a8639003a53e42468221225a037c009401d800600443bf8001002a013409f80d70042084492683e9003a10ac98f401d8b82013431c80cd015207d400e941700ad008e3bf8df9249a0fb2010c5c102021eb42c08017003b165c0dc40138b8218e41108211225a493432994f1131d00460008015000618e42ef82b7272e04c402c8221042244b474b94e501be194ca7883ee8007000c003c01b00d9000e0018223000d00160008071017a1cbc002400780260074051837b000e00040088003017e18d4202896f2835001e00382db0026288c0d480a3003a00040088059017e04dc74440078352028c00e8069012a2a041ad800100b209d400385bb020e050c03086650dd23c5c22d815100650076009801b0022000402e81a91446299caf0800300b218d406a801d0042500c77a845b1bae44b42d6863f016e067c54a802d0101008602c85bb0036299c46988d110d24f0454080692866059a00ec7670cce19a403081070e5e465407793d51f2d0056017807e8027028c10c8003804e000c06a400581120182001c0430022000c002821f002a004c09181a8802b000431a912c8027006c0098005041a0874000804500b24f74021805f002218fc32980df13722adc0f48d0b03c23aac0ef955105b2174465389891475001600d8fb90079000e00a80010b5a087c00180610072001200ac01300363ee400085ad029e348431a86610ca600440f4875d1a05004e021805f0002006c57085f900b218d42d686610c7e00147dc8a2d28521da40d48aa5033201cc0204005843e06a2001c72f01063daa000c0050062001400180d500020174009806100362afc533835d00b2144c33385bd002a4e84384863f122624543c681070e8e4214511401580b2017428987370e721d4c3a8874b020e24cc8e281190c7e195413d92a30be61bec6fd4013957e171402e809f0002016433487391446421406a4005800600ec521805d0002028c1e68059157e144c0028095056a0d7406a85bd0096041c3cc89331cce04646ee40058002016455f835d0432288c85680d48007000c00280010076018402c83cd148600dc08380a306ba093c68a8aca80130d7437240058036000c0308059000a01a4000802302ba0d7401882750012288c08381d90f5e067c00e4003800a000c00a866f00b2006c052804300d200041e68a4300a6455c00980630dee4532009c01b0022025c764816b0051000e00d8005014a010c00083cd05b60054a228002800b00540028001079a004c13c827480270014011801b02ba041c0028059002a00041ae80090f5e41640cf801300c2076400ec66500b22afc06a878d0b7a039478b89c10c7e116c6fe81a8802704aca3581a9157e035401a85bd0252217c45a808d1ebd002603580c0800b005400d8a6700020f3400280130dce0022009c7290cde01649428f0b05aa0efc06c86530e8241d2004c0010012004c7ae88650fae290c4ce8637000a2afc01f80030e5201641ae83cd00361bfc01a875f068a0d0c00e845b01ea19249b781a904d225fc8ad401d90be21dc43288bb0e5219bc1e685490a860b7c048850d0a1e14441ec89a50e4a187411490a8802700041e68037020e290c4ce8005157e00fc02c835d048e09341248649250a426c22d86e7006a08f443e81d71502004c3af8921116e15242a1808f05c2143c28883d91ff6102430e4013847a239c43e8249049a0164000835d068a0d0c16e82e307b215240d081a31172461448480d5009e3944320861c800b00041ae83cd00090026000835d079a006c2028003000b018401b81071482290a001c0651395000602c801f00060074009800114462afc06a80210b7a083402e85130ae62a041ad806f020e24cc08c82190216) (q (ReplayFast.packedGroup 2 0x24030801b0002001c0ab800b000a000c0268703001e18e439988ab020e1e341ae86650076288c02c85bd033e3e546c68737022a080c6f640098016007a003c03b00162a540038005020e0184006803b14860d74001824f0012109c2db811d24ed003601d8aca800b0014006804500010036030800b0006) (ReplayFast.packedGroup 1 0x7438001000619d401d8003000201340028107000e04cc06a40078002001c022803b01aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41487 : (runProg 6 (evenMask 217) (s41487,get4 s41487 0) p41487).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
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
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h56 h64 h69 h80 h84 h92 h107 h108 h112 h120 h127
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u48 := (R u112 Z2454 112)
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
  have u60 := (R u64 (R u62 (R u56 Z3275 56) 62) 64)
  have u32 := (R u64 (R u62 (R u56 Z3279 56) 62) 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s41487 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3410,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z745 71),Z4864,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1545 126),Z6746,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2264 u48 48),(R Z7734 u92 92),(R Z2264 u48 48),(R Z2264 u48 48)⟩⟩,⟨⟨(R u84 Z187 84),Z3596,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z945 84),(R (R Z5441 u32 32) u60 60),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1750,Z6926,Z1750,Z1750⟩,Z2560⟩,⟨⟨(R u1 Z389 1),Z3782,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1116,(R Z5748 u60 60),Z1116,Z1116⟩,⟨(R Z1865 u108 108),Z7122,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u84 Z2712 84)⟩,⟨⟨Z556,(R Z4363 u60 60),Z556,Z556⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z6386 u108 108),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u7 Z1992 7),(R Z7355 u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3445,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u112 (R u80 Z802 80) 112),(R (R Z4982 u32 32) u107 107),(R u112 (R u80 Z802 80) 112),(R u112 (R u80 Z802 80) 112)⟩,⟨(R u127 Z1588 127),(R Z6843 u92 92),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2342 u125 125),(R (R Z7759 u92 92) u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨Z290,Z3647,Z290,Z290⟩,⟨(R u84 Z1012 84),(R Z5530 u60 60),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1773,(R Z6982 u92 92),Z1773,Z1773⟩,Z2611⟩,⟨⟨Z453,Z3827,Z453,Z453⟩,⟨(R u7 Z1143 7),(R Z5864 u60 60),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1900,(R Z7163 u108 108),Z1900,Z1900⟩,(R Z2767 u125 125)⟩,⟨⟨Z615,(R (R Z4463 u32 32) u60 60),Z615,Z615⟩,⟨Z1349,Z6502,Z1349,Z1349⟩,⟨Z2030,Z7510,Z2030,Z2030⟩,(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3506,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z854 65),(R Z5239 u32 32),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1663 1),(R Z6879 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2412,Z7810,Z2412,Z2412⟩⟩,⟨⟨(R u7 Z315 7),Z3689,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1053,(R (R Z5608 u32 32) u107 107),Z1053,Z1053⟩,⟨Z1819,Z7017,Z1819,Z1819⟩,Z2643⟩,⟨⟨Z482,Z3955,Z482,Z482⟩,⟨Z1182,Z6026,Z1182,Z1182⟩,⟨Z1937,Z7227,Z1937,Z1937⟩,(R u127 Z2865 127)⟩,⟨⟨(R Z649 u69 69),(R (R Z4614 u60 60) u107 107),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1392 u92 92),Z6610,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u121 Z2117 121),(R Z7592 u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3564,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z902 84),(R Z5344 u32 32),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1724,Z6899,Z1724,Z1724⟩,(R (R u112 (R Z2501 u108 108) 112) u128 128)⟩,⟨⟨(R u7 Z337 7),Z3733,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1082,Z5668,Z1082,Z1082⟩,⟨Z1835,Z7051,Z1835,Z1835⟩,Z2663⟩,⟨⟨Z517,(R Z4115 u60 60),Z517,Z517⟩,⟨(R u57 Z1248 57),Z6142,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1963,Z7263,Z1963,Z1963⟩,(R u57 Z2940 57)⟩,⟨⟨(R u80 Z690 80),(R Z4749 u60 60),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1485,Z6702,Z1485,Z1485⟩,⟨(R Z2186 u108 108),(R Z7650 u92 92),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3420,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z751 71),(R (R Z4874 u60 60) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1564,(R Z6760 u108 108),Z1564,Z1564⟩,⟨Z2295,(R Z7741 u92 92),Z2295,Z2295⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3610,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z952 84),(R (R Z5479 u60 60) u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1754,(R Z6955 u108 108),Z1754,Z1754⟩,(R (R Z2582 u54 54) u58 58)⟩,⟨⟨(R u65 Z415 65),Z3787,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1123,(R Z5777 u60 60),Z1123,Z1123⟩,⟨(R Z1869 u108 108),(R Z7132 u92 92),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨Z566,Z4403,Z566,Z566⟩,⟨Z1320,Z6418,Z1320,Z1320⟩,⟨(R u7 Z1997 7),Z7377,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3454,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,Z5015,Z811,Z811⟩,⟨(R u127 Z1592 127),(R Z6847 u92 92),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2347 u125 125),(R (R Z7764 u92 92) u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R Z294 u69 69),Z3653,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z1019 84),(R Z5564 u60 60),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1789,Z6990,Z1789,Z1789⟩,Z2619⟩,⟨⟨Z461,Z3835,Z461,Z461⟩,⟨(R u7 Z1149 7),Z5974,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1909,Z7176,Z1909,Z1909⟩,(R u126 Z2803 126)⟩,⟨⟨Z625,Z4515,Z625,Z625⟩,⟨Z1364,Z6526,Z1364,Z1364⟩,⟨(R u112 Z2058 112),(R Z7524 u92 92),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u126 Z3206 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3522,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z869,(R Z5266 u60 60),Z869,Z869⟩,⟨(R u65 Z1692 65),Z6887,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2425 u48 48) u63 63),(R Z7823 u108 108),(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩⟩,⟨⟨(R u71 Z320 71),Z3707,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1060,(R (R Z5617 u32 32) u107 107),Z1060,Z1060⟩,⟨Z1823,(R Z7023 u108 108),Z1823,Z1823⟩,Z2648⟩,⟨⟨Z486,Z4011,Z486,Z486⟩,⟨(R u84 Z1209 84),Z6058,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7238 u92 92),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R Z2874 u120 120)⟩,⟨⟨Z657,Z4635,Z657,Z657⟩,⟨(R (R Z1418 u20 20) u60 60),Z6634,(R (R Z1418 u20 20) u60 60),(R (R Z1418 u20 20) u60 60)⟩,⟨(R Z2131 u107 107),(R Z7596 u92 92),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3570,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z906 84),(R Z5361 u60 60),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1734,Z6904,Z1734,Z1734⟩,(R u57 Z2518 57)⟩,⟨⟨(R u7 Z344 7),Z3739,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5678 u60 60) u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1839,(R Z7091 u108 108),Z1839,Z1839⟩,(R u56 Z2667 56)⟩,⟨⟨Z525,Z4215,Z525,Z525⟩,⟨(R u121 Z1268 121),Z6190,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1971,Z7270,Z1971,Z1971⟩,(R u57 Z2947 57)⟩,⟨⟨Z705,Z4793,Z705,Z705⟩,⟨(R Z1496 u125 125),Z6717,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2196,Z7680,Z2196,Z2196⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3427,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u112 (R u80 Z791 80) 112),(R Z4899 u60 60),(R u112 (R u80 Z791 80) 112),(R u112 (R u80 Z791 80) 112)⟩,⟨(R (R Z1577 u32 32) u63 63),Z6794,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7749 u92 92),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨Z266,Z3632,Z266,Z266⟩,⟨(R u84 Z997 84),(R Z5504 u60 60),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1758,Z6971,Z1758,Z1758⟩,Z2590⟩,⟨⟨(R u65 Z424 65),Z3803,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1127,(R (R Z5805 u60 60) u107 107),Z1127,Z1127⟩,⟨Z1876,Z7138,Z1876,Z1876⟩,Z2748⟩,⟨⟨Z574,(R (R Z4434 u32 32) u107 107),Z574,Z574⟩,⟨(R Z1337 u92 92),Z6446,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u71 Z2013 71),Z7383,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3034 57)⟩⟩,⟨⟨⟨Z35,Z3489,Z35,Z35⟩,⟨(R u1 Z825 1),(R Z5034 u60 60),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u127 Z1598 127),(R Z6859 u108 108),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2384 126),Z7774,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R Z298 u69 69),Z3665,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1023,(R Z5587 u32 32),Z1023,Z1023⟩,⟨Z1794,(R Z6995 u92 92),Z1794,Z1794⟩,Z2629⟩,⟨⟨Z470,Z3841,Z470,Z470⟩,⟨(R u71 Z1165 71),(R Z5990 u92 92),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1920 u69 69),Z7187,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u126 Z2816 126)⟩,⟨⟨Z632,(R Z4547 u60 60),Z632,Z632⟩,⟨Z1384,(R Z6546 u92 92),Z1384,Z1384⟩,⟨(R u112 Z2071 112),(R Z7530 u92 92),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3531,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z885 u20 20),(R Z5301 u60 60),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1700 65),(R Z6891 u92 92),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u127 (R u112 Z2430 112) 127)⟩,⟨⟨(R u71 Z328 71),Z3713,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1070 u69 69),(R (R Z5641 u32 32) u60 60),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1827,Z7029,Z1827,Z1827⟩,Z2655⟩,⟨⟨Z490,Z4055,Z490,Z490⟩,⟨(R u84 Z1220 84),Z6082,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1954,(R Z7252 u92 92),Z1954,Z1954⟩,(R u64 (R u56 Z2886 56) 64)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4686 u60 60),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1464,Z6654,Z1464,Z1464⟩,⟨(R (R Z2159 u46 46) u58 58),Z7610,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3326⟩⟩,⟨⟨⟨Z163,Z3581,Z163,Z163⟩,⟨Z915,(R (R Z5388 u60 60) u107 107),Z915,Z915⟩,⟨Z1738,Z6908,Z1738,Z1738⟩,(R u121 Z2541 121)⟩,⟨⟨(R u71 Z364 71),Z3754,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1105,(R Z5696 u60 60),Z1105,Z1105⟩,⟨Z1848,Z7107,Z1848,Z1848⟩,Z2694⟩,⟨⟨(R Z544 u107 107),(R Z4247 u60 60),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u121 Z1276 121),(R Z6254 u92 92),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1975,Z7278,Z1975,Z1975⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z722 7),(R (R Z4836 u32 32) u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1530 126),Z6725,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2210,(R (R Z7693 u92 92) u108 108),Z2210,Z2210⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3437,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u112 (R u80 Z797 80) 112),(R Z4964 u60 60),(R u112 (R u80 Z797 80) 112),(R u112 (R u80 Z797 80) 112)⟩,⟨Z1581,(R Z6835 u108 108),Z1581,Z1581⟩,⟨Z2330,(R Z7753 u92 92),Z2330,Z2330⟩⟩,⟨⟨Z270,Z3641,Z270,Z270⟩,⟨(R u84 Z1003 84),Z5524,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1762,Z6977,Z1762,Z1762⟩,Z2605⟩,⟨⟨(R u65 Z431 65),Z3809,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1135 7),(R Z5830 u60 60),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1895,Z7152,Z1895,Z1895⟩,Z2758⟩,⟨⟨Z599,(R Z4454 u32 32),Z599,Z599⟩,⟨Z1341,Z6466,Z1341,Z1341⟩,⟨(R u71 Z2021 71),(R Z7393 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3500,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z843 65),(R Z5206 u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u80 Z1640 80),Z6867,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u126 Z2391 126),Z7803,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 Z308 7),Z3674,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1046,(R Z5592 u32 32),Z1046,Z1046⟩,⟨(R Z1815 u107 107),(R Z7000 u92 92),(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2634⟩,⟨⟨Z478,Z3868,Z478,Z478⟩,⟨(R u71 Z1172 71),Z6006,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1924,(R Z7217 u92 92),Z1924,Z1924⟩,(R u56 Z2826 56)⟩,⟨⟨Z641,(R Z4582 u60 60),Z641,Z641⟩,⟨(R Z1388 u92 92),(R Z6562 u92 92),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u57 Z2086 57),(R Z7588 u92 92),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨Z88,Z3546,Z88,Z88⟩,⟨(R u84 Z894 84),(R Z5338 u60 60),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1706,Z6895,Z1706,Z1706⟩,(R u127 Z2443 127)⟩,⟨⟨(R u71 Z332 71),Z3719,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1075 u69 69),Z5655,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1831,(R Z7043 u92 92),Z1831,Z1831⟩,Z2659⟩,⟨⟨Z499,Z4099,Z499,Z499⟩,⟨Z1235,Z6122,Z1235,Z1235⟩,⟨Z1959,(R Z7256 u92 92),Z1959,Z1959⟩,(R u64 (R u56 Z2896 56) 64)⟩,⟨⟨(R u80 Z681 80),(R Z4714 u60 60),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6686,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2171,Z7641,Z2171,Z2171⟩,Z3337⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3591,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z941 u20 20),(R Z5413 u60 60),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1743,Z6912,Z1743,Z1743⟩,(R u121 Z2548 121)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z3775,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1112,(R (R Z5723 u60 60) u107 107),Z1112,Z1112⟩,⟨Z1856,(R Z7114 u108 108),Z1856,Z1856⟩,(R u84 Z2701 84)⟩,⟨⟨Z549,(R Z4307 u60 60),Z549,Z549⟩,⟨Z1282,(R Z6362 u92 92),Z1282,Z1282⟩,⟨(R u7 Z1984 7),(R Z7322 u92 92),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4847 u60 60),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u126 Z1539 126),(R Z6738 u92 92),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2246,(R Z7714 u108 108),Z2246,Z2246⟩,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3412,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z746 71),(R Z4866 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1546 126),Z6751,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2266 u60 60),(R Z7735 u92 92),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z189,Z3606,Z189,Z189⟩,⟨(R u84 Z947 84),(R Z5452 u60 60),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1751,Z6930,Z1751,Z1751⟩,Z2563⟩,⟨⟨(R u1 Z392 1),Z3783,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1118,(R Z5757 u107 107),Z1118,Z1118⟩,⟨(R Z1866 u108 108),(R Z7124 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R Z2713 u120 120)⟩,⟨⟨Z560,(R Z4371 u32 32),Z560,Z560⟩,⟨(R (R Z1311 u30 30) u58 58),Z6394,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u7 Z1993 7),(R (R Z7358 u92 92) u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3446,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u112 (R u80 Z803 80) 112),(R (R Z4989 u32 32) u60 60),(R u112 (R u80 Z803 80) 112),(R u112 (R u80 Z803 80) 112)⟩,⟨(R u127 Z1589 127),(R (R Z6844 u92 92) u108 108),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2344 u125 125),(R Z7761 u92 92),(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨Z291,Z3649,Z291,Z291⟩,⟨(R u84 Z1015 84),(R Z5540 u60 60),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1779,Z6986,Z1779,Z1779⟩,Z2612⟩,⟨⟨Z456,Z3829,Z456,Z456⟩,⟨(R u7 Z1145 7),Z5954,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1902,Z7165,Z1902,Z1902⟩,(R Z2769 u125 125)⟩,⟨⟨Z618,Z4471,Z618,Z618⟩,⟨Z1352,Z6506,Z1352,Z1352⟩,⟨(R u56 Z2042 56),(R Z7512 u92 92),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R (R (R Z3123 u92 92) u108 108) u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3517,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z856 65),(R (R Z5245 u32 32) u60 60),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1666 1),(R Z6880 u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2414,(R Z7813 u108 108),Z2414,Z2414⟩⟩,⟨⟨(R u7 Z316 7),Z3690,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1054,(R Z5609 u32 32),Z1054,Z1054⟩,⟨Z1820,(R Z7018 u108 108),Z1820,Z1820⟩,Z2645⟩,⟨⟨Z483,Z3975,Z483,Z483⟩,⟨(R u56 Z1186 56),Z6030,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7228 u92 92),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u127 Z2866 127)⟩,⟨⟨(R Z650 u69 69),(R (R Z4615 u60 60) u107 107),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1393,(R Z6614 u108 108),Z1393,Z1393⟩,⟨(R u121 Z2119 121),(R (R Z7593 u92 92) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3566,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z903 84),(R Z5347 u32 32),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1726,Z6900,Z1726,Z1726⟩,Z2507⟩,⟨⟨(R u7 Z338 7),Z3735,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1088,(R Z5670 u60 60),Z1088,Z1088⟩,⟨Z1836,Z7052,Z1836,Z1836⟩,Z2664⟩,⟨⟨Z518,(R Z4202 u32 32),Z518,Z518⟩,⟨(R u57 Z1250 57),Z6150,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z1966,Z7266,Z1966,Z1966⟩,(R u57 Z2941 57)⟩,⟨⟨(R u80 Z692 80),Z4774,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1487,Z6710,Z1487,Z1487⟩,⟨Z2187,(R Z7651 u92 92),Z2187,Z2187⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3422,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u80 Z787 80),(R Z4881 u60 60),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R Z1574 u32 32),Z6762,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2310,(R Z7742 u92 92),Z2310,Z2310⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3611,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z958,(R Z5486 u60 60),Z958,Z958⟩,⟨Z1755,Z6957,Z1755,Z1755⟩,(R (R Z2585 u54 54) u58 58)⟩,⟨⟨(R u65 Z418 65),Z3789,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1124,(R Z5781 u60 60),Z1124,Z1124⟩,⟨(R Z1870 u108 108),(R (R Z7133 u92 92) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R Z568 u16 16),(R Z4414 u60 60),(R Z568 u16 16),(R Z568 u16 16)⟩,⟨Z1322,Z6422,Z1322,Z1322⟩,⟨(R u71 Z2007 71),(R Z7379 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3018⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3455,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z814 1),Z5017,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 Z1594 127),Z6856,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R (R Z7765 u92 92) u108 108),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩⟩,⟨⟨(R Z295 u69 69),Z3656,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5575 u60 60),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1790,(R Z6992 u92 92),Z1790,Z1790⟩,Z2620⟩,⟨⟨Z462,Z3837,Z462,Z462⟩,⟨(R u71 Z1158 71),Z5978,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1911,Z7177,Z1911,Z1911⟩,(R u126 Z2806 126)⟩,⟨⟨Z628,Z4523,Z628,Z628⟩,⟨Z1365,Z6530,Z1365,Z1365⟩,⟨(R u112 Z2061 112),(R Z7525 u92 92),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u126 Z3207 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3524,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z873,(R Z5275 u60 60),Z873,Z873⟩,⟨(R u65 Z1694 65),Z6888,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2426 u48 48) u63 63),Z7825,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩⟩,⟨⟨(R u71 Z321 71),Z3708,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1062,(R (R (R Z5623 u32 32) u60 60) u107 107),Z1062,Z1062⟩,⟨Z1824,Z7025,Z1824,Z1824⟩,Z2649⟩,⟨⟨Z487,(R Z4014 u107 107),Z487,Z487⟩,⟨Z1210,(R Z6062 u92 92),Z1210,Z1210⟩,⟨Z1951,(R Z7244 u108 108),Z1951,Z1951⟩,(R u64 (R u56 Z2883 56) 64)⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R Z4642 u60 60),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨(R (R (R Z1419 u20 20) u32 32) u60 60),(R Z6638 u108 108),(R (R (R Z1419 u20 20) u32 32) u60 60),(R (R (R Z1419 u20 20) u32 32) u60 60)⟩,⟨Z2136,Z7599,Z2136,Z2136⟩,Z3321⟩⟩,⟨⟨⟨Z141,Z3572,Z141,Z141⟩,⟨Z908,(R Z5371 u60 60),Z908,Z908⟩,⟨Z1735,Z6905,Z1735,Z1735⟩,(R u57 Z2521 57)⟩,⟨⟨(R u71 Z361 71),Z3741,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5681,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1843,(R Z7097 u92 92),Z1843,Z1843⟩,(R u56 Z2672 56)⟩,⟨⟨Z540,Z4223,Z540,Z540⟩,⟨(R u121 Z1270 121),(R Z6194 u92 92),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1972,Z7272,Z1972,Z1972⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z716 7),(R Z4797 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1497 u125 125),Z6719,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2198,(R Z7683 u108 108),Z2198,Z2198⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3428,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u112 (R u80 Z794 80) 112),(R Z4935 u60 60),(R u112 (R u80 Z794 80) 112),(R u112 (R u80 Z794 80) 112)⟩,⟨(R (R Z1578 u32 32) u63 63),Z6795,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z7750 u92 92) u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨Z267,Z3633,Z267,Z267⟩,⟨(R u84 Z999 84),(R Z5509 u32 32),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1759,(R Z6972 u92 92),Z1759,Z1759⟩,Z2596⟩,⟨⟨(R u65 Z427 65),Z3805,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1128,(R (R Z5809 u60 60) u107 107),Z1128,Z1128⟩,⟨Z1879,Z7146,Z1879,Z1879⟩,Z2749⟩,⟨⟨(R u80 Z577 80),(R Z4439 u32 32),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R Z1338 u92 92),Z6450,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u71 Z2016 71),Z7386,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3491,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z827 1),(R Z5045 u60 60),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1600,Z6861,Z1600,Z1600⟩,⟨(R u126 (R u112 Z2386 112) 126),Z7798,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩⟩,⟨⟨(R u7 Z304 7),Z3670,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1030,(R Z5588 u32 32),Z1030,Z1030⟩,⟨Z1797,(R Z6996 u92 92),Z1797,Z1797⟩,Z2630⟩,⟨⟨Z472,Z3854,Z472,Z472⟩,⟨(R u71 Z1167 71),Z5994,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1921 u69 69),Z7203,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u126 Z2818 126)⟩,⟨⟨Z635,Z4567,Z635,Z635⟩,⟨Z1385,(R Z6550 u92 92),Z1385,Z1385⟩,⟨(R u112 Z2074 112),(R Z7548 u108 108),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3533,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z887 u20 20),(R Z5305 u60 60),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1701 65),Z6892,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u127 (R u112 Z2435 112) 127)⟩,⟨⟨(R u71 Z329 71),Z3715,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1072 u69 69),(R (R Z5645 u32 32) u60 60),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1828,(R Z7032 u108 108),Z1828,Z1828⟩,Z2656⟩,⟨⟨Z491,Z4083,Z491,Z491⟩,⟨Z1222,(R Z6086 u108 108),Z1222,Z1222⟩,⟨Z1955,(R (R Z7253 u92 92) u108 108),Z1955,Z1955⟩,(R u64 (R u56 Z2887 56) 64)⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4687 u60 60),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6666,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2160 u58 58),(R Z7628 u108 108),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3327⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3585,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z917,(R Z5395 u60 60),Z917,Z917⟩,⟨Z1739,Z6909,Z1739,Z1739⟩,(R u121 Z2542 121)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z3756,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1107,(R Z5700 u60 60),Z1107,Z1107⟩,⟨Z1850,(R Z7108 u92 92),Z1850,Z1850⟩,Z2695⟩,⟨⟨(R Z545 u107 107),Z4295,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u121 Z1277 121),Z6286,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1976,(R Z7283 u108 108),Z1976,Z1976⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z723 7),Z4839,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1533 126),Z6726,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2212,(R Z7695 u92 92),Z2212,Z2212⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3439,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 Z798 80),Z4967,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1582,(R Z6840 u92 92),Z1582,Z1582⟩,⟨Z2332,(R Z7754 u92 92),Z2332,Z2332⟩⟩,⟨⟨Z272,Z3642,Z272,Z272⟩,⟨(R u84 Z1006 84),Z5526,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1763,(R Z6978 u108 108),Z1763,Z1763⟩,Z2607⟩,⟨⟨Z436,Z3818,Z436,Z436⟩,⟨(R u7 Z1137 7),(R Z5833 u60 60),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1897,(R Z7154 u108 108),Z1897,Z1897⟩,Z2761⟩,⟨⟨Z603,(R Z4455 u32 32),Z603,Z603⟩,⟨Z1343,Z6474,Z1343,Z1343⟩,⟨(R u71 Z2022 71),(R Z7491 u92 92),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3501,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z845 65),(R Z5220 u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u80 Z1646 80),Z6869,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u126 Z2393 126),Z7806,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 Z309 7),Z3675,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1049,(R Z5593 u32 32),Z1049,Z1049⟩,⟨(R Z1816 u107 107),Z7002,(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2635⟩,⟨⟨Z479,Z3875,Z479,Z479⟩,⟨(R u71 Z1174 71),Z6010,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1925,Z7221,Z1925,Z1925⟩,(R Z2851 u63 63)⟩,⟨⟨Z644,(R Z4583 u60 60),Z644,Z644⟩,⟨(R Z1389 u92 92),(R Z6566 u92 92),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u57 Z2089 57),(R Z7589 u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3547,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,(R Z5340 u32 32),Z897,Z897⟩,⟨Z1712,Z6896,Z1712,Z1712⟩,(R u112 (R u80 Z2484 80) 112)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3725,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1076,(R Z5661 u60 60),Z1076,Z1076⟩,⟨Z1832,Z7044,Z1832,Z1832⟩,Z2660⟩,⟨⟨Z503,Z4103,Z503,Z503⟩,⟨(R u57 Z1239 57),Z6126,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1960,Z7258,Z1960,Z1960⟩,(R u56 Z2897 56)⟩,⟨⟨(R u80 Z682 80),(R Z4715 u60 60),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1475,(R Z6690 u108 108),Z1475,Z1475⟩,⟨Z2180,(R Z7645 u92 92),Z2180,Z2180⟩,Z3341⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3593,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z942 u20 20),(R Z5429 u60 60),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1744,(R Z6913 u108 108),Z1744,Z1744⟩,(R u121 Z2550 121)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z3776,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1113,(R Z5730 u60 60),Z1113,Z1113⟩,⟨Z1857,Z7116,Z1857,Z1857⟩,(R u84 Z2702 84)⟩,⟨⟨Z550,(R Z4318 u32 32),Z550,Z550⟩,⟨Z1288,Z6370,Z1288,Z1288⟩,⟨(R u7 Z1986 7),Z7326,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4857 u60 60),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u126 Z1541 126),Z6740,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2251,Z7721,Z2251,Z2251⟩,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3413,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z748 71),(R Z4871 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1547,(R Z6754 u92 92),Z1547,Z1547⟩,⟨(R (R Z2267 u48 48) u60 60),(R (R Z7737 u92 92) u108 108),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3608,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z948 84),(R Z5462 u60 60),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1752,(R Z6949 u92 92),Z1752,Z1752⟩,Z2576⟩,⟨⟨(R u1 Z398 1),Z3784,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1119,(R (R Z5759 u60 60) u107 107),Z1119,Z1119⟩,⟨Z1867,Z7126,Z1867,Z1867⟩,Z2719⟩,⟨⟨Z561,(R Z4386 u107 107),Z561,Z561⟩,⟨(R (R Z1313 u30 30) u58 58),Z6406,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u7 Z1995 7),(R Z7360 u92 92),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3447,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u112 (R u80 Z804 80) 112),(R Z5000 u60 60),(R u112 (R u80 Z804 80) 112),(R u112 (R u80 Z804 80) 112)⟩,⟨Z1590,(R Z6845 u92 92),Z1590,Z1590⟩,⟨(R Z2345 u125 125),(R Z7762 u92 92),(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨Z292,Z3651,Z292,Z292⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5549 u60 60),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1787,Z6987,Z1787,Z1787⟩,Z2613⟩,⟨⟨Z457,Z3830,Z457,Z457⟩,⟨(R u7 Z1146 7),Z5958,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1903,(R Z7168 u108 108),Z1903,Z1903⟩,(R Z2770 u125 125)⟩,⟨⟨Z620,Z4499,Z620,Z620⟩,⟨Z1358,Z6514,Z1358,Z1358⟩,⟨(R Z2052 u48 48),(R Z7518 u108 108),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3519,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z859,Z5248,Z859,Z859⟩,⟨(R u1 Z1672 1),Z6884,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2422 u48 48) u63 63),Z7815,(R (R Z2422 u48 48) u63 63),(R (R Z2422 u48 48) u63 63)⟩⟩,⟨⟨(R u7 Z317 7),Z3691,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1056,(R Z5612 u32 32),Z1056,Z1056⟩,⟨Z1821,Z7020,Z1821,Z1821⟩,Z2646⟩,⟨⟨Z484,Z3990,Z484,Z484⟩,⟨(R u56 Z1198 56),Z6046,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7232,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u127 Z2868 127)⟩,⟨⟨(R Z651 u69 69),Z4627,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1397,Z6622,Z1397,Z1397⟩,⟨(R u121 Z2126 121),(R Z7594 u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3568,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z904 84),(R Z5348 u32 32),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1729,Z6901,Z1729,Z1729⟩,(R u57 Z2509 57)⟩,⟨⟨(R u7 Z340 7),Z3737,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5674 u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1837,Z7089,Z1837,Z1837⟩,Z2665⟩,⟨⟨Z519,(R Z4203 u32 32),Z519,Z519⟩,⟨(R u57 Z1251 57),(R Z6154 u108 108),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1968,Z7267,Z1968,Z1968⟩,(R u57 Z2945 57)⟩,⟨⟨(R u80 Z693 80),(R Z4782 u60 60),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1490,Z6713,Z1490,Z1490⟩,⟨(R Z2188 u108 108),Z7665,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3424,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u112 (R u80 Z788 80) 112),(R Z4892 u60 60),(R u112 (R u80 Z788 80) 112),(R u112 (R u80 Z788 80) 112)⟩,⟨(R (R Z1575 u32 32) u63 63),Z6763,(R (R Z1575 u32 32) u63 63),(R (R Z1575 u32 32) u63 63)⟩,⟨Z2313,(R Z7743 u92 92),Z2313,Z2313⟩⟩,⟨⟨Z247,Z3613,Z247,Z247⟩,⟨Z961,(R Z5497 u60 60),Z961,Z961⟩,⟨Z1756,Z6959,Z1756,Z1756⟩,(R (R Z2586 u54 54) u58 58)⟩,⟨⟨(R u65 Z421 65),Z3800,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1125,(R Z5784 u60 60),Z1125,Z1125⟩,⟨Z1871,(R Z7134 u92 92),Z1871,Z1871⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R Z569 u16 16),(R Z4415 u60 60),(R Z569 u16 16),(R Z569 u16 16)⟩,⟨Z1331,Z6430,Z1331,Z1331⟩,⟨(R u71 Z2010 71),Z7381,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3032 57)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3456,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z817 1),(R Z5019 u60 60),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u127 Z1595 127),Z6857,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2380 126),(R Z7766 u92 92),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R Z296 u69 69),Z3661,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5579 u60 60),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1791,(R Z6993 u92 92),Z1791,Z1791⟩,Z2623⟩,⟨⟨Z464,Z3839,Z464,Z464⟩,⟨(R u71 Z1161 71),Z5982,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1914,(R Z7178 u92 92),Z1914,Z1914⟩,(R u126 Z2807 126)⟩,⟨⟨Z629,Z4531,Z629,Z629⟩,⟨Z1378,(R Z6538 u92 92),Z1378,Z1378⟩,⟨(R u112 Z2067 112),(R (R Z7527 u92 92) u108 108),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u126 Z3208 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3527,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z881,(R (R Z5283 u60 60) u107 107),Z881,Z881⟩,⟨(R u65 Z1695 65),Z6889,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2427 u63 63),(R Z7828 u108 108),(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u71 Z322 71),Z3710,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1064,(R Z5628 u32 32),Z1064,Z1064⟩,⟨Z1825,Z7026,Z1825,Z1825⟩,Z2651⟩,⟨⟨Z488,(R Z4041 u60 60),Z488,Z488⟩,⟨(R u84 Z1213 84),Z6070,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1952,(R Z7250 u92 92),Z1952,Z1952⟩,(R u56 Z2884 56)⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4643 u60 60),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1447,Z6646,Z1447,Z1447⟩,⟨Z2151,(R Z7601 u108 108),Z2151,Z2151⟩,Z3322⟩⟩,⟨⟨⟨Z156,Z3574,Z156,Z156⟩,⟨Z909,Z5376,Z909,Z909⟩,⟨Z1736,Z6906,Z1736,Z1736⟩,(R u121 Z2535 121)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3750,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1103,Z5682,Z1103,Z1103⟩,⟨Z1845,(R Z7103 u108 108),Z1845,Z1845⟩,(R u56 Z2678 56)⟩,⟨⟨(R Z541 u107 107),Z4231,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u121 Z1271 121),(R Z6218 u108 108),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1973,(R Z7274 u108 108),Z1973,Z1973⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z719 7),(R Z4811 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1498 u125 125),Z6720,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2200,(R Z7690 u92 92),Z2200,Z2200⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3430,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u80 Z795 80),Z4946,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R Z1579 u63 63),(R Z6808 u92 92),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7751 u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨Z268,Z3635,Z268,Z268⟩,⟨(R u84 Z1000 84),(R (R Z5519 u32 32) u60 60),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1760,Z6975,Z1760,Z1760⟩,Z2599⟩,⟨⟨(R u65 Z428 65),Z3806,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1129,(R (R Z5812 u60 60) u107 107),Z1129,Z1129⟩,⟨Z1893,Z7147,Z1893,Z1893⟩,Z2755⟩,⟨⟨(R u80 Z583 80),(R Z4447 u32 32),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1339,(R Z6454 u92 92),Z1339,Z1339⟩,⟨(R u71 Z2018 71),Z7387,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3046 121)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3495,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z828 1),(R Z5049 u60 60),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1634,Z6864,Z1634,Z1634⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z7799 u108 108),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩⟩,⟨⟨(R u7 Z305 7),Z3671,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1032,(R (R Z5589 u32 32) u107 107),Z1032,Z1032⟩,⟨(R Z1813 u107 107),(R (R Z6997 u92 92) u108 108),(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2632⟩,⟨⟨Z473,Z3861,Z473,Z473⟩,⟨(R u71 Z1169 71),Z5998,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1922 u69 69),Z7204,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R Z2821 u120 120)⟩,⟨⟨Z637,Z4571,Z637,Z637⟩,⟨Z1386,(R (R Z6554 u92 92) u108 108),Z1386,Z1386⟩,⟨(R Z2079 u120 120),(R Z7568 u92 92),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3534,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z891 84),(R Z5308 u60 60),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1703 65),Z6893,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u127 (R u112 Z2437 112) 127)⟩,⟨⟨(R u71 Z330 71),Z3716,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1073 u69 69),(R (R Z5648 u32 32) u60 60),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1829,Z7040,Z1829,Z1829⟩,Z2657⟩,⟨⟨Z492,(R Z4086 u107 107),Z492,Z492⟩,⟨(R u84 Z1225 84),Z6094,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1956,(R Z7254 u92 92),Z1956,Z1956⟩,(R u56 Z2888 56)⟩,⟨⟨(R u80 Z679 80),(R Z4702 u60 60),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6674 u108 108),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7633 u92 92),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3328⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3586,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z938 u20 20),(R Z5406 u60 60),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1740,Z6910,Z1740,Z1740⟩,(R u121 Z2544 121)⟩,⟨⟨(R u71 Z366 71),Z3757,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1108,(R Z5703 u60 60),Z1108,Z1108⟩,⟨Z1851,Z7112,Z1851,Z1851⟩,(R u84 Z2696 84)⟩,⟨⟨Z546,(R Z4305 u60 60),Z546,Z546⟩,⟨(R u121 Z1279 121),Z6354,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1977,Z7285,Z1977,Z1977⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z725 7),Z4843,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1535 126),(R Z6727 u108 108),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2213,(R Z7696 u92 92),Z2213,Z2213⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3441,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u112 (R u80 Z799 80) 112),(R Z4977 u60 60),(R u112 (R u80 Z799 80) 112),(R u112 (R u80 Z799 80) 112)⟩,⟨(R u127 Z1583 127),(R Z6841 u92 92),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2334,(R (R Z7755 u92 92) u108 108),Z2334,Z2334⟩⟩,⟨⟨Z287,Z3644,Z287,Z287⟩,⟨(R u84 Z1008 84),Z5527,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1764,Z6980,Z1764,Z1764⟩,Z2608⟩,⟨⟨Z440,Z3823,Z440,Z440⟩,⟨(R u7 Z1139 7),(R Z5855 u60 60),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1898,Z7156,Z1898,Z1898⟩,Z2764⟩,⟨⟨Z606,(R (R Z4461 u32 32) u60 60),Z606,Z606⟩,⟨Z1346,Z6486,Z1346,Z1346⟩,⟨(R u71 Z2023 71),(R Z7502 u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3059 121)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3503,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z847 65),(R Z5233 u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1654 u92 92) u128 128),(R Z6874 u108 108),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u126 Z2394 126),Z7807,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u7 Z312 7),Z3677,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1050,(R (R Z5596 u32 32) u60 60),Z1050,Z1050⟩,⟨(R Z1817 u107 107),Z7014,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2638⟩,⟨⟨Z480,Z3881,Z480,Z480⟩,⟨(R u71 Z1175 71),(R Z6014 u108 108),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1928,(R Z7223 u108 108),Z1928,Z1928⟩,(R u127 Z2862 127)⟩,⟨⟨(R Z646 u69 69),(R Z4590 u107 107),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1390 u92 92),(R Z6586 u108 108),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u57 Z2095 57),(R Z7590 u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3550,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z899,(R Z5342 u32 32),Z899,Z899⟩,⟨Z1720,(R Z6897 u108 108),Z1720,Z1720⟩,(R u112 (R u80 Z2489 80) 112)⟩,⟨⟨Z334,Z3729,Z334,Z334⟩,⟨Z1077,(R Z5663 u107 107),Z1077,Z1077⟩,⟨Z1833,Z7048,Z1833,Z1833⟩,Z2661⟩,⟨⟨Z514,Z4107,Z514,Z514⟩,⟨(R u57 Z1242 57),(R Z6130 u92 92),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1961,Z7259,Z1961,Z1961⟩,(R u64 (R u56 Z2898 56) 64)⟩,⟨⟨Z683,Z4745,Z683,Z683⟩,⟨Z1476,(R Z6694 u108 108),Z1476,Z1476⟩,⟨(R Z2183 u108 108),(R Z7646 u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3351⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3594,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z943,(R Z5433 u32 32),Z943,Z943⟩,⟨Z1746,Z6915,Z1746,Z1746⟩,(R u121 Z2551 121)⟩,⟨⟨(R u71 Z370 71),Z3778,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1114,(R Z5741 u60 60),Z1114,Z1114⟩,⟨Z1860,Z7117,Z1860,Z1860⟩,(R u84 Z2707 84)⟩,⟨⟨Z554,Z4350,Z554,Z554⟩,⟨Z1290,Z6374,Z1290,Z1290⟩,⟨(R u7 Z1987 7),Z7337,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4859 u107 107),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u126 Z1542 126),Z6743,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2257,(R Z7723 u108 108),Z2257,Z2257⟩,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3415,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),(R Z4872 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1553,Z6759,Z1553,Z1553⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z7739 u92 92),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3609,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z950 84),(R Z5471 u60 60),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1753,Z6953,Z1753,Z1753⟩,(R (R Z2581 u54 54) u58 58)⟩,⟨⟨Z410,Z3786,Z410,Z410⟩,⟨Z1121,(R Z5766 u60 60),Z1121,Z1121⟩,⟨(R Z1868 u108 108),(R Z7130 u92 92),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2735⟩,⟨⟨Z562,Z4399,Z562,Z562⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z6410 u92 92),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u7 Z1996 7),Z7375,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3451,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u80 Z805 80),(R Z5010 u60 60),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1591,(R Z6846 u92 92),Z1591,Z1591⟩,⟨(R Z2346 u125 125),(R (R Z7763 u92 92) u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨Z293,Z3652,Z293,Z293⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R Z5557 u60 60) u107 107),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1788,(R Z6988 u108 108),Z1788,Z1788⟩,Z2616⟩,⟨⟨Z459,Z3833,Z459,Z459⟩,⟨(R u7 Z1148 7),Z5962,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1905,(R Z7169 u108 108),Z1905,Z1905⟩,(R Z2771 u125 125)⟩,⟨⟨Z621,(R Z4506 u60 60),Z621,Z621⟩,⟨Z1359,(R Z6518 u108 108),Z1359,Z1359⟩,⟨Z2057,Z7520,Z2057,Z2057⟩,(R u126 Z3205 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3521,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z864,(R Z5256 u60 60),Z864,Z864⟩,⟨(R u65 Z1689 65),Z6885,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2423 u48 48),Z7817,(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨(R u71 Z319 71),Z3696,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1058,(R (R Z5615 u32 32) u60 60),Z1058,Z1058⟩,⟨Z1822,Z7022,Z1822,Z1822⟩,Z2647⟩,⟨⟨Z485,Z4002,Z485,Z485⟩,⟨(R (R Z1203 u20 20) u32 32),Z6054,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7234 u108 108),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u127 Z2869 127)⟩,⟨⟨Z652,Z4631,Z652,Z652⟩,⟨(R (R Z1415 u20 20) u32 32),Z6626,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u121 Z2128 121),(R Z7595 u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3318⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3569,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z905 84),(R (R Z5350 u32 32) u60 60),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1732,Z6903,Z1732,Z1732⟩,(R u57 Z2512 57)⟩,⟨⟨(R u7 Z341 7),Z3738,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5676 u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1838,Z7090,Z1838,Z1838⟩,Z2666⟩,⟨⟨Z522,Z4207,Z522,Z522⟩,⟨(R u121 Z1265 121),Z6166,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1969,(R Z7268 u108 108),Z1969,Z1969⟩,(R u57 Z2946 57)⟩,⟨⟨Z703,Z4787,Z703,Z703⟩,⟨(R Z1495 u125 125),Z6714,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2194,Z7673,Z2194,Z2194⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3425,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u80 Z790 80),(R Z4896 u60 60),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R (R Z1576 u32 32) u63 63),(R Z6769 u92 92),(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7744 u92 92) u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨Z263,Z3620,Z263,Z263⟩,⟨Z969,(R Z5501 u60 60),Z969,Z969⟩,⟨Z1757,(R Z6961 u92 92),Z1757,Z1757⟩,Z2589⟩,⟨⟨(R u65 Z422 65),Z3801,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1126,(R (R Z5794 u60 60) u107 107),Z1126,Z1126⟩,⟨Z1873,(R Z7135 u92 92),Z1873,Z1873⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u80 Z573 80),(R Z4430 u32 32),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R Z1336 u92 92),Z6442,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u71 Z2012 71),Z7382,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3033 57)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3458,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z823 1),(R (R Z5027 u60 60) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u127 Z1597 127),Z6858,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2382 126),(R Z7768 u92 92),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R Z297 u69 69),Z3663,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z5582 u60 60),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1792,(R Z6994 u92 92),Z1792,Z1792⟩,Z2626⟩,⟨⟨Z469,Z3840,Z469,Z469⟩,⟨(R u71 Z1163 71),Z5986,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1919 u69 69),Z7186,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u126 Z2815 126)⟩,⟨⟨Z631,(R Z4546 u60 60),Z631,Z631⟩,⟨Z1379,(R Z6542 u92 92),Z1379,Z1379⟩,⟨Z2069,(R Z7529 u92 92),Z2069,Z2069⟩,(R u126 Z3209 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3530,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z882,(R Z5290 u60 60),Z882,Z882⟩,⟨(R u65 Z1698 65),Z6890,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 Z2429 112),(R Z7844 u108 108),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R u71 Z327 71),Z3712,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1067,(R (R Z5630 u32 32) u60 60),Z1067,Z1067⟩,⟨Z1826,(R Z7027 u108 108),Z1826,Z1826⟩,Z2652⟩,⟨⟨Z489,(R Z4042 u60 60),Z489,Z489⟩,⟨(R u84 Z1219 84),Z6074,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1953,(R Z7251 u92 92),Z1953,Z1953⟩,(R u56 Z2885 56)⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4679,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1461,Z6650,Z1461,Z1461⟩,⟨(R (R Z2157 u46 46) u58 58),Z7603,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3323⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3575,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z910,(R Z5380 u60 60),Z910,Z910⟩,⟨Z1737,(R Z6907 u92 92),Z1737,Z1737⟩,(R u121 Z2538 121)⟩,⟨⟨(R u71 Z363 71),Z3752,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1104,(R Z5685 u60 60),Z1104,Z1104⟩,⟨Z1847,Z7106,Z1847,Z1847⟩,(R (R Z2690 u20 20) u60 60)⟩,⟨⟨(R Z543 u107 107),(R Z4246 u60 60),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u121 Z1274 121),Z6250,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1974,Z7276,Z1974,Z1974⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z720 7),(R Z4824 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1499 u125 125),Z6723,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2207,(R Z7692 u92 92),Z2207,Z2207⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3433,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u80 Z796 80),(R Z4950 u60 60),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1580,Z6818,Z1580,Z1580⟩,⟨Z2323,(R Z7752 u92 92),Z2323,Z2323⟩⟩,⟨⟨Z269,Z3637,Z269,Z269⟩,⟨(R u84 Z1002 84),Z5522,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1761,Z6976,Z1761,Z1761⟩,Z2602⟩,⟨⟨(R u65 Z430 65),Z3808,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1132 7),(R Z5826 u60 60),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1894,Z7150,Z1894,Z1894⟩,Z2757⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R Z4451 u32 32),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R Z1340 u92 92),Z6462,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u71 Z2019 71),Z7390,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3048 121)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3498,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z840 65),(R Z5052 u60 60),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u80 Z1635 80),(R Z6865 u108 108),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z7801,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩⟩,⟨⟨(R u7 Z306 7),Z3672,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1044,(R Z5590 u32 32),Z1044,Z1044⟩,⟨Z1814,(R Z6999 u92 92),Z1814,Z1814⟩,Z2633⟩,⟨⟨Z476,Z3866,Z476,Z476⟩,⟨(R u71 Z1171 71),Z6002,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1923 u69 69),(R Z7205 u92 92),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2825⟩,⟨⟨Z638,Z4575,Z638,Z638⟩,⟨Z1387,(R Z6558 u92 92),Z1387,Z1387⟩,⟨Z2083,(R Z7578 u92 92),Z2083,Z2083⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3545,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z892 84),(R Z5325 u60 60),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1704 65),Z6894,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u127 Z2441 127)⟩,⟨⟨(R u71 Z331 71),Z3718,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1074 u69 69),Z5653,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1830,Z7042,Z1830,Z1830⟩,Z2658⟩,⟨⟨Z493,Z4091,Z493,Z493⟩,⟨(R Z1232 u120 120),Z6106,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z1957,(R Z7255 u92 92),Z1957,Z1957⟩,(R u64 (R u56 Z2895 56) 64)⟩,⟨⟨(R u80 Z680 80),(R Z4703 u60 60),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6682,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7639 u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3335⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3589,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z940 u20 20),(R Z5410 u60 60),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1741,Z6911,Z1741,Z1741⟩,(R u121 Z2547 121)⟩,⟨⟨(R u71 Z367 71),Z3763,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1110,(R Z5715 u60 60),Z1110,Z1110⟩,⟨Z1854,Z7113,Z1854,Z1854⟩,Z2700⟩,⟨⟨Z548,(R Z4306 u60 60),Z548,Z548⟩,⟨(R u121 Z1280 121),Z6358,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1981 7),(R Z7288 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4845,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u126 Z1536 126),Z6731,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2244,Z7706,Z2244,Z2244⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3443,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u112 (R u80 Z800 80) 112),(R Z4979 u32 32),(R u112 (R u80 Z800 80) 112),(R u112 (R u80 Z800 80) 112)⟩,⟨(R u127 Z1586 127),(R Z6842 u92 92),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2336,(R Z7757 u92 92),Z2336,Z2336⟩⟩,⟨⟨Z289,Z3645,Z289,Z289⟩,⟨(R u84 Z1009 84),Z5528,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1765,Z6981,Z1765,Z1765⟩,Z2610⟩,⟨⟨Z452,Z3824,Z452,Z452⟩,⟨(R u7 Z1141 7),(R Z5858 u60 60),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1899,Z7158,Z1899,Z1899⟩,(R Z2766 u125 125)⟩,⟨⟨Z609,(R (R Z4462 u32 32) u60 60),Z609,Z609⟩,⟨Z1347,(R Z6494 u92 92),Z1347,Z1347⟩,⟨Z2024,(R Z7508 u108 108),Z2024,Z2024⟩,(R (R (R Z3120 u92 92) u108 108) u128 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3505,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z849 65),(R Z5237 u32 32),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,Z6876,Z1659,Z1659⟩,⟨Z2401,(R Z7808 u108 108),Z2401,Z2401⟩⟩,⟨⟨(R u7 Z314 7),Z3679,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1051,(R (R Z5606 u32 32) u60 60),Z1051,Z1051⟩,⟨Z1818,Z7016,Z1818,Z1818⟩,Z2642⟩,⟨⟨Z481,(R Z3939 u107 107),Z481,Z481⟩,⟨Z1177,Z6022,Z1177,Z1177⟩,⟨Z1931,Z7225,Z1931,Z1931⟩,Z2863⟩,⟨⟨(R Z647 u69 69),(R Z4603 u107 107),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1391 u92 92),Z6602,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u121 Z2115 121),(R Z7591 u92 92),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3563,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z901 84),(R (R Z5343 u32 32) u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1723,Z6898,Z1723,Z1723⟩,(R u112 (R u80 Z2495 80) 112)⟩,⟨⟨(R u7 Z335 7),Z3732,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1079,Z5664,Z1079,Z1079⟩,⟨Z1834,(R Z7049 u108 108),Z1834,Z1834⟩,Z2662⟩,⟨⟨Z515,(R Z4114 u60 60),Z515,Z515⟩,⟨(R u57 Z1244 57),Z6138,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1962,(R Z7261 u108 108),Z1962,Z1962⟩,(R u56 (R Z2901 u54 54) 56)⟩,⟨⟨(R u80 Z689 80),Z4747,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1484,(R Z6698 u108 108),Z1484,Z1484⟩,⟨(R Z2185 u108 108),(R (R Z7648 u92 92) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3352⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3595,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z944 84),(R Z5435 u32 32),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1749,Z6920,Z1749,Z1749⟩,Z2556⟩,⟨⟨Z387,Z3780,Z387,Z387⟩,⟨Z1115,(R Z5745 u60 60),Z1115,Z1115⟩,⟨Z1863,(R Z7118 u92 92),Z1863,Z1863⟩,(R u84 Z2708 84)⟩,⟨⟨Z555,(R Z4362 u60 60),Z555,Z555⟩,⟨Z1302,Z6382,Z1302,Z1302⟩,⟨(R u7 Z1990 7),Z7347,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z742 71),Z4862,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1544 126),(R Z6744 u108 108),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2263 u48 48) u60 60),Z7725,(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,Z3390⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41487 ok41487)
