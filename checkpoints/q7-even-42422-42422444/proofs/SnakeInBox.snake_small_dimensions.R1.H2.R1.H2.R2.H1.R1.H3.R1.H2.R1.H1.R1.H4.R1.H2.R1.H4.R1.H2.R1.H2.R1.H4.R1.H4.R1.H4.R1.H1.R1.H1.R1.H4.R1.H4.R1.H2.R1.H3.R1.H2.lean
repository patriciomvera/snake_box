import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def s16731 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8412724220483030745172) (lf 155653) (lf 155653)) (lf 135802505322647) (lf 9076870068535266394278) (lf 1008922873824018516)) (node (node (lf 385055) (lf 16845438984) (lf 385055) (lf 385055)) (lf 56630687883331) (lf 1126035161941164210) (lf 1035911484024733720)) (node (node (lf 720660063086346376) (lf 1130512369127571492) (lf 720660063086346376) (lf 720660063086346376)) (lf 14027448523) (lf 3211535) (lf 8486529180390187106332)) (node (node (lf 2886000675) (lf 114359142055956) (lf 2886000675) (lf 2886000675)) (lf 1117015867454554264) (lf 3244399) (lf 139646433361964))) (node (node (node (lf 1335443) (lf 1026943867054456918) (lf 1335443) (lf 1335443)) (lf 483373) (lf 2040041) (lf 1117015861950873696)) (node (node (lf 10403094675) (lf 1130512367516958732) (lf 10403094675) (lf 10403094675)) (lf 15638143185) (lf 17114783927) (lf 837755296490553372)) (node (node (lf 837756402579759250) (lf 1130534359763107882) (lf 837756402579759250) (lf 837756402579759250)) (lf 15101206735) (lf 3162407) (lf 1026920777309929516)) (node (node (lf 15503646887) (lf 7969714100451206758426) (lf 15503646887) (lf 15503646887)) (lf 17114603739) (lf 3473785) (lf 8486511180285328752694))) (node (node (node (lf 13221601413) (lf 9150612001129799385178) (lf 13221601413) (lf 13221601413)) (lf 1144019321196298398) (lf 69826572574827) (lf 6862891440528599253016)) (node (node (lf 10537312389) (lf 1130491477466808342) (lf 10537312389) (lf 10537312389)) (lf 120410416439491) (lf 2056429) (lf 7822257242551085383708)) (node (node (lf 990879889489084556) (lf 1130531063778312272) (lf 990879889489084556) (lf 990879889489084556)) (lf 1531272257522515988) (lf 3211591) (lf 1117004865827602476)) (node (node (lf 129205167022243) (lf 127554355527716) (lf 129205167022243) (lf 129205167022243)) (lf 9445746396616225063072) (lf 954846692946640920) (lf 102262098280506))) (node (node (node (lf 1188959098322862084) (lf 1035953266137808996) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 15235375299) (lf 1657386792662138960) (lf 9371765728147973521432)) (node (node (lf 18143619768329) (lf 1130514567479771162) (lf 18143619768329) (lf 18143619768329)) (lf 112713566560397) (lf 2105569) (lf 8412670146501176623132)) (node (node (lf 1302679) (lf 7969660049559096819724) (lf 1302679) (lf 1302679)) (lf 53332287348821) (lf 3391835) (lf 1053965465221333036)) (node (node (lf 1499315) (lf 114362765934666) (lf 1499315) (lf 1499315)) (lf 1603338648727339044) (lf 102258474057735) (lf 9150593979034708475980)))) (node (node (node (node (lf 548875) (lf 1026937270790029396) (lf 548875) (lf 548875)) (lf 1107986125593821334) (lf 9076870067985174806694) (lf 1117009264881107028)) (node (node (lf 1695903) (lf 1130531058946473992) (lf 1695903) (lf 1695903)) (lf 15503777987) (lf 8121147479) (lf 8412724187497681911832)) (node (node (lf 1269787) (lf 1130512369261789222) (lf 1269787) (lf 1269787)) (lf 13893198023) (lf 3326223) (lf 9371972895929856196636)) (node (node (lf 15235113123) (lf 90170020102166) (lf 15235113123) (lf 15235113123)) (lf 9224362949183415074970) (lf 3441009) (lf 8412553067204515938358))) (node (node (node (lf 1089541) (lf 1053967664244621398) (lf 1089541) (lf 1089541)) (lf 69823216705591) (lf 1630363545429098538) (lf 1117018060974129252)) (node (node (lf 12013723795) (lf 1130485979774369812) (lf 12013723795) (lf 12013723795)) (lf 1044953874094915720) (lf 1693419988264484952) (lf 1026906483658686492)) (node (node (lf 1286173) (lf 16846028880) (lf 1286173) (lf 1286173)) (lf 5839167571) (lf 3309863) (lf 1144014369366392876)) (node (node (lf 1368201) (lf 90170691190816) (lf 1368201) (lf 1368201)) (lf 123159933730974) (lf 3219847) (lf 9150611981338590085174))) (node (node (node (lf 1105927) (lf 1053962167089184858) (lf 1105927) (lf 1105927)) (lf 17181425824) (lf 69826438324303) (lf 9150287705672744402968)) (node (node (lf 47832447000599) (lf 1130507970141470742) (lf 47832447000599) (lf 47832447000599)) (lf 1053955576194228418) (lf 1941725) (lf 8486340029205837201436)) (node (node (lf 2214846487) (lf 82472499068936) (lf 2214846487) (lf 2214846487)) (lf 121510599237781) (lf 3195211) (lf 1026937269984591916)) (node (node (lf 128655344099490) (lf 8560262118987189125158) (lf 128655344099490) (lf 128655344099490)) (lf 7181492323) (lf 1035911486239457304) (lf 8634085135074296856634))) (node (node (node (lf 352267) (lf 1144039658134306916) (lf 352267) (lf 352267)) (lf 11953868503918561476612) (lf 811091) (lf 9150422813661565763608)) (node (node (lf 48929945329673) (lf 1130493677161185312) (lf 48929945329673) (lf 48929945329673)) (lf 8707854109071898132676) (lf 3318163) (lf 1026906483659030556)) (node (node (lf 10625473221738958618640) (lf 7969714092754625363980) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 53332287348761) (lf 3408225) (lf 1053967664244621356)) (node (node (lf 12550856883) (lf 130856380121176) (lf 12550856883) (lf 12550856883)) (lf 130307766132901) (lf 918834388602028086) (lf 1035940071998275660)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150621005030519259220) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 3959775259) (lf 66528037642343) (lf 9060614230)) (node (node (lf 2214731785) (lf 1130488178260787212) (lf 2214731785) (lf 2214731785)) (lf 13356277897) (lf 8523800631) (lf 1026904285441196056)) (node (node (lf 85232590831888008332066826) (lf 1130534359494672422) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 16040714439) (lf 3227927) (lf 1053928082228723740)) (node (node (lf 1351813) (lf 114359276273686) (lf 1351813) (lf 1351813)) (lf 15101305045) (lf 3359091) (lf 8486421108292781178934))) (node (node (node (lf 4630585349) (lf 1117019159478976598) (lf 4630585349) (lf 4630585349)) (lf 11732696719070832476190) (lf 9224444023324234498218) (lf 1117019160485757030)) (node (node (lf 10182728842672787832836) (lf 1130494775867523092) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 58829979623499) (lf 140754200477928) (lf 1116978477548273692)) (node (node (lf 15944730714125) (lf 1130517868430622782) (lf 15944730714125) (lf 15944730714125)) (lf 5839151123) (lf 3359031) (lf 1035930175722176556)) (node (node (lf 15637717129) (lf 114359947362336) (lf 15637717129) (lf 15637717129)) (lf 139652608147614) (lf 3408255) (lf 9150620988537844842550))) (node (node (node (lf 581639) (lf 8486529217773582450784) (lf 581639) (lf 581639)) (lf 13356277955) (lf 140203773485263) (lf 1053925882802307096)) (node (node (lf 711652314142883974) (lf 1130534358420930582) (lf 711652314142883974) (lf 711652314142883974)) (lf 44535388921925) (lf 210015244697662) (lf 9371783744745506291740)) (node (node (lf 4228112407) (lf 91268592222216) (lf 4228112407) (lf 4228112407)) (lf 972894631594852500) (lf 3391829) (lf 123151745466412)) (node (node (lf 3154468903) (lf 8560262121186212380714) (lf 3154468903) (lf 3154468903)) (lf 15772475619) (lf 819740903148535836) (lf 1035930176393625658))) (node (node (node (lf 81000833945388945089052676) (lf 1144040757645934694) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 117111747289283) (lf 2023651) (lf 8265096191712208519192)) (node (node (lf 10330573011789929414664) (lf 1130507970812559392) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 8707854107422429315212) (lf 3547567) (lf 8265123215508996046876)) (node (node (lf 15100813471) (lf 118756651761676) (lf 15100813471) (lf 15100813471)) (lf 66526426865689) (lf 3375461) (lf 1053968763756265516)) (node (node (lf 11946721428) (lf 8781560015069509140550) (lf 11946721428) (lf 11946721428)) (lf 1892455) (lf 1035927978913873974) (lf 9372062994310682837068)))) (node (node (node (node (lf 1597573) (lf 9372062998708729348180) (lf 1597573) (lf 1597573)) (lf 105015911211163) (lf 16712016103) (lf 1026943869403299936)) (node (node (lf 1543675923) (lf 1130496974353940492) (lf 1543675923) (lf 1543675923)) (lf 15638077637) (lf 17114800375) (lf 9150638986443679940632)) (node (node (lf 120407194837147) (lf 1130512369530224682) (lf 120407194837147) (lf 120407194837147)) (lf 62128917192721) (lf 3195163) (lf 1144000075715706908)) (node (node (lf 10847144907794593103878) (lf 8560145016600784257046) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14832803997) (lf 3375481) (lf 1116992771199778870))) (node (node (node (lf 9463472261) (lf 136347495825494) (lf 9463472261) (lf 9463472261)) (lf 12819292319) (lf 15906726093) (lf 136348502524016)) (node (node (lf 10537345173) (lf 1130512368053829652) (lf 10537345173) (lf 10537345173)) (lf 113813212455107) (lf 2056427) (lf 8264961085922410414108)) (node (node (lf 88521223348365) (lf 1130534361642156102) (lf 88521223348365) (lf 88521223348365)) (lf 14698569923) (lf 3350935) (lf 1026932871938015276)) (node (node (lf 58827831877675) (lf 91270471270436) (lf 58827831877675) (lf 58827831877675)) (lf 1585320401054597152) (lf 702645113813434392) (lf 1116992771199991862))) (node (node (node (lf 1630343) (lf 9150621011627589025888) (lf 1630343) (lf 1630343)) (lf 13624729795) (lf 139654017663182) (lf 8412535036313332006936)) (node (node (lf 1253401) (lf 16845586458) (lf 1253401) (lf 1253401)) (lf 114912724082885) (lf 9445881521099734106302) (lf 8633995046589074866204)) (node (node (lf 10671579287) (lf 118756383326216) (lf 10671579287) (lf 10671579287)) (lf 12618104419557713788998) (lf 3359063) (lf 136347495612460)) (node (node (lf 7449468967) (lf 114362363281476) (lf 7449468967) (lf 7449468967)) (lf 15772442787) (lf 1035913685262712860) (lf 9371999934020294885434))) (node (node (node (lf 13691486349) (lf 1144050653250650224) (lf 13691486349) (lf 13691486349)) (lf 15369543813) (lf 2056371) (lf 9150539907251877609496)) (node (node (lf 84122774184073) (lf 1130517866417356832) (lf 84122774184073) (lf 84122774184073)) (lf 7449747535) (lf 3227913) (lf 8634085118581622439964)) (node (node (lf 1008894837821505688) (lf 82473304375316) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 14564368537) (lf 3506533) (lf 128650377510956)) (node (lf 11437512784544503578646) (lf 56631493189671) (lf 1053944576446644282) (lf 1053958868151484500))))) (node (node (node (node (node (lf 286725) (lf 1008922872280514644) (lf 286725) (lf 286725)) (lf 855784546461073558) (lf 8781695141208057757862) (lf 1026937272333533268)) (node (node (lf 81605370723245044590002182) (lf 1130507969201946632) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 12027664488512300269574) (lf 2023543) (lf 83570400608280)) (node (node (lf 972861642219094152) (lf 1130496976098770982) (lf 972861642219094152) (lf 972861642219094152)) (lf 14027448519) (lf 3244303) (lf 8634103132980131954716)) (node (node (lf 11476967587) (lf 118757188632596) (lf 11476967587) (lf 11476967587)) (lf 190221619183642) (lf 3285391) (lf 1144050653250650156))) (node (node (node (lf 1597587) (lf 123152819290198) (lf 1597587) (lf 1597587)) (lf 483357) (lf 1925227) (lf 1035953267681312868)) (node (node (lf 12013707411) (lf 1130514566540247052) (lf 12013707411) (lf 12013707411)) (lf 1044953874766020804) (lf 16577781943) (lf 954848888547016732)) (node (node (lf 981871590655615122) (lf 16845881406) (lf 981871590655615122) (lf 981871590655615122)) (lf 15101206733) (lf 3211559) (lf 1053942375476805676)) (node (node (lf 1035927981061849222) (lf 90170288537626) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 17114603727) (lf 3506553) (lf 9150593966940080570422))) (node (node (node (lf 11074183301) (lf 8634112174264247173210) (lf 11074183301) (lf 11074183301)) (lf 1564833) (lf 69826572574823) (lf 8412417942723020161048)) (node (node (lf 14295474325) (lf 1130494776001740822) (lf 14295474325) (lf 14295474325)) (lf 129206509461699) (lf 2056413) (lf 837755298369716252)) (node (node (lf 990879889489035404) (lf 1130534362313244752) (lf 990879889489035404) (lf 990879889489035404)) (lf 1531270608053633044) (lf 3227975) (lf 1144026463994478636)) (node (node (lf 12483649698) (lf 118758396592166) (lf 12483649698) (lf 12483649698)) (lf 1859683) (lf 83571944112152) (lf 1144016568389910586))) (node (node (node (lf 1122437) (lf 1053967664647323748) (lf 1122437) (lf 1122437)) (lf 8338874188302428700867) (lf 202317723713640) (lf 7822257240352062128152)) (node (node (lf 48930482233367) (lf 1130517866014703642) (lf 48930482233367) (lf 48930482233367)) (lf 121510062301381) (lf 3162371) (lf 8634031075386093895708)) (node (node (lf 1564831) (lf 82472767504396) (lf 1564831) (lf 1564831)) (lf 66526426882133) (lf 3440987) (lf 123152819290156)) (node (node (lf 1532083) (lf 118760812511306) (lf 1532083) (lf 1532083)) (lf 13134550210374361710628) (lf 112159246352428) (lf 8486529206778466173004)))) (node (node (node (node (lf 286739) (lf 9150611997831264501844) (lf 286739) (lf 286739)) (lf 1107989974220062870) (lf 1908841) (lf 123154362794070)) (node (node (lf 13825720454) (lf 1130534357481406472) (lf 13825720454) (lf 13825720454)) (lf 15503843527) (lf 8121147447) (lf 1008889886931681304)) (node (node (lf 50031738724379) (lf 1130514568285077542) (lf 50031738724379) (lf 50031738724379)) (lf 1695947) (lf 3195157) (lf 8634112140179386712092)) (node (node (lf 8338730055520019054755) (lf 91269531746326) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14832853205) (lf 3457393) (lf 8486340043499488362550))) (node (node (node (lf 872488965) (lf 125351842578518) (lf 872488965) (lf 872488965)) (lf 69823216672815) (lf 1630361895557480490) (lf 1144039658738401380)) (node (node (lf 12013756563) (lf 1130488178797658132) (lf 12013756563) (lf 12013756563)) (lf 1044953874766020744) (lf 206716307161192) (lf 1035913683047645212)) (node (node (lf 18143888236565) (lf 16846274670) (lf 18143888236565) (lf 18143888236565)) (lf 6107603027) (lf 3326247) (lf 954865381221548076)) (node (node (lf 1908903) (lf 91270202834976) (lf 1908903) (lf 1908903)) (lf 139653010899102) (lf 3416479) (lf 9371972910223507357750))) (node (node (node (lf 73735) (lf 9371999951612480929882) (lf 73735) (lf 73735)) (lf 1597507) (lf 69826438291535) (lf 819738698689380376)) (node (node (lf 84022336846697872777953286) (lf 1130511268676403222) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1053962173398221003) (lf 140754267504860) (lf 8633913981795782049820)) (node (node (lf 4228128799) (lf 8559964864919107715080) (lf 4228128799) (lf 4228128799)) (lf 119311307415701) (lf 3178833) (lf 1053958868151468076)) (node (node (lf 128655344099490) (lf 118758665027626) (lf 128655344099490) (lf 128655344099490)) (lf 7181459523) (lf 83571944325144) (lf 8486529196882861523002))) (node (node (node (lf 614411) (lf 9372063007504822370404) (lf 614411) (lf 614411)) (lf 13758931139) (lf 679987) (lf 9371783742546483036184)) (node (node (lf 48930482233353) (lf 1130494776672829472) (lf 48930482233353) (lf 48930482233353)) (lf 8117504253868195217548) (lf 3350935) (lf 1053928081825906716)) (node (node (lf 87046200935750735069642768) (lf 107761535320076) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 66526426882073) (lf 3440993) (lf 125351842578476)) (node (node (lf 12013838485) (lf 130857453863016) (lf 12013838485) (lf 12013838485)) (lf 1062977070778040516) (lf 100064618528822) (lf 9150621000632472748108)))) (node (node (node (node (lf 1106053) (lf 9371981933915436531796) (lf 1106053) (lf 1106053)) (lf 34638576050203) (lf 66528037642341) (lf 136348502523990)) (node (node (lf 5435957257) (lf 1130491476795719692) (lf 5435957257) (lf 5435957257)) (lf 15638077639) (lf 7986798679) (lf 9150611964845915668504)) (node (node (lf 85232590957989897477251082) (lf 16845717546) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 1958095) (lf 3277079) (lf 9150638988642703196188)) (node (node (lf 1876133) (lf 118757322850326) (lf 1876133) (lf 1876133)) (lf 15101305037) (lf 3391859) (lf 9150503894947532996662))) (node (node (node (lf 2483134469) (lf 1144040757645852758) (lf 2483134469) (lf 2483134469)) (lf 12819325111) (lf 9224444023324234301610) (lf 1144040758250029158)) (node (node (lf 10268876947) (lf 1130496974890811412) (lf 10268876947) (lf 10268876947)) (lf 58829979607107) (lf 140754200477912) (lf 1144000075715149852)) (node (node (lf 18143888187405) (lf 1130534361105285182) (lf 18143888187405) (lf 18143888187405)) (lf 14698586323) (lf 3522871) (lf 1053944574500093996)) (node (node (lf 1908873) (lf 118757993938976) (lf 1908873) (lf 1908873)) (lf 1843297) (lf 3441023) (lf 9371981917422762115126))) (node (node (node (lf 1122439) (lf 1026943867859796064) (lf 1122439) (lf 1122439)) (lf 13624713411) (lf 140203773452495) (lf 83570400264216)) (node (node (lf 819738705199775878) (lf 1130491477735243802) (lf 819738705199775878) (lf 819738705199775878)) (lf 44535388921869) (lf 140204310388927) (lf 8265060165114212745244)) (node (node (lf 10805829787) (lf 107761266884616) (lf 10805829787) (lf 10805829787)) (lf 990909030104334484) (lf 3424597) (lf 125351037157420)) (node (node (lf 4228243499) (lf 118760007204926) (lf 4228243499) (lf 4228243499)) (lf 15504007363) (lf 954848891969896476) (lf 9371981919621785370682))) (node (node (node (lf 10470137988) (lf 9372063008604333998182) (lf 10470137988) (lf 10470137988)) (lf 14295867589) (lf 2023635) (lf 8412670144302153367576)) (node (node (lf 10330573015638421454856) (lf 1130511269347491872) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1695823) (lf 3383707) (lf 8486484144393913319452)) (node (node (lf 10805813401) (lf 127552744914956) (lf 10805813401) (lf 10805813401)) (lf 66526963769369) (lf 3391845) (lf 126451354222636)) (node (node (lf 1343636) (lf 7969930299621600002122) (lf 1343636) (lf 1343636)) (lf 61029942616135) (lf 100064618741814) (lf 1008922871206690900)))) (node (node (node (node (lf 1204359) (lf 1053962166686400598) (lf 1204359) (lf 1204359)) (lf 1126004372998078634) (lf 1908967) (lf 1035951068658057312)) (node (node (lf 1812111379) (lf 16845471756) (lf 1812111379) (lf 1812111379)) (lf 14027366537) (lf 16712130791) (lf 1116976278525575192)) (node (node (lf 120409073885339) (lf 1130514568553513002) (lf 120409073885339) (lf 120409073885339)) (lf 12396644407632502292496) (lf 3178785) (lf 9372062967922403770396)) (node (node (lf 10847144912193109417990) (lf 8560181045397803286550) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 14832738461) (lf 3408249) (lf 1144014369366655030))) (node (node (node (lf 10000343173) (lf 139646433362006) (lf 10000343173) (lf 10000343173)) (lf 17114325175) (lf 130307833233612) (lf 1144050653854679160)) (node (node (lf 10268876933) (lf 1130514567077117972) (lf 10268876933) (lf 10268876933)) (lf 120410282221763) (lf 2056411) (lf 8412535038512355262492)) (node (node (lf 121506840682645) (lf 1130517869235929162) (lf 121506840682645) (lf 121506840682645)) (lf 14698569875) (lf 3178821) (lf 1035940071326973996)) (node (node (lf 90067113590792198824411146) (lf 93469494558756) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 15101272273) (lf 83571943768088) (lf 1144014369366868022))) (node (node (node (lf 1122313) (lf 9150639026026098540640) (lf 1122313) (lf 1122313)) (lf 14161600707) (lf 139654017630414) (lf 8486322012608304431128)) (node (node (lf 18143619768341) (lf 1130507970409906202) (lf 18143619768341) (lf 18143619768341)) (lf 130306155323595) (lf 2105599) (lf 918820093407363100)) (node (node (lf 12819095707) (lf 127552476479496) (lf 12819095707) (lf 12819095707)) (lf 12618104419557713788950) (lf 3408215) (lf 139646433148972)) (node (node (lf 7449600047) (lf 118760409858116) (lf 7449600047) (lf 7449600047)) (lf 8634112179769926238370) (lf 85770967580700) (lf 1116994970223247418))) (node (node (node (lf 112160656171140) (lf 1130485978969063432) (lf 112160656171140) (lf 112160656171140)) (lf 117111747289221) (lf 1859795) (lf 9371900836136794882072)) (node (node (lf 119307280507029) (lf 1130534359092019232) (lf 119307280507029) (lf 119307280507029)) (lf 5302214727) (lf 3293449) (lf 1008892085954936860)) (node (node (lf 1335331) (lf 7969687075554907602964) (lf 1335331) (lf 1335331)) (lf 16711950553) (lf 3391851) (lf 1117021358502264876)) (node (lf 11437512780695877238806) (lf 61029808136231) (lf 1116994971229945914) (lf 116555749441620))))) (node (node (node (node (node (lf 548869) (lf 9150593983432754987092) (lf 548869) (lf 548869)) (lf 1107989974220161190) (lf 9076843046387410583718) (lf 1035944471588290644)) (node (node (lf 1302663) (lf 1130512367248523272) (lf 1302663) (lf 1302663)) (lf 12027736546106338197510) (lf 8523817079) (lf 1116976278525362200)) (node (node (lf 972865490711134344) (lf 16845684774) (lf 972865490711134344) (lf 972865490711134344)) (lf 1712335) (lf 3260687) (lf 1026906484464451612)) (node (node (lf 11476983971) (lf 8560262109091584475156) (lf 11476983971) (lf 11476983971)) (lf 1558295504352788506) (lf 3375473) (lf 7527109351664846848054))) (node (node (node (lf 1597603) (lf 1117015860944044118) (lf 1597603) (lf 1597603)) (lf 368669) (lf 61030076604459) (lf 125353386180708)) (node (node (lf 14161191059) (lf 1130517865075179532) (lf 14161191059) (lf 14161191059)) (lf 972891882010476680) (lf 1144050661371723958) (lf 85767678689308)) (node (node (lf 981886983952629915) (lf 16845946950) (lf 981886983952629915) (lf 981886983952629915)) (lf 123159329751244) (lf 3227943) (lf 100063074762796)) (node (node (lf 1368229) (lf 7969903251635556663322) (lf 1368229) (lf 1368229)) (lf 17114554575) (lf 3539321) (lf 8486529194683838267446))) (node (node (node (lf 13221666949) (lf 1035947768579670106) (lf 13221666949) (lf 13221666949)) (lf 2105535) (lf 62129856897103) (lf 8633778871607937433624)) (node (node (lf 14295408773) (lf 1130496975025029142) (lf 14295408773) (lf 14295408773)) (lf 129207314768067) (lf 2105581) (lf 8264979100320919928860)) (node (node (lf 1302559) (lf 1130534363923857512) (lf 1302559) (lf 1302559)) (lf 1531272257522401300) (lf 3293511) (lf 116554004594732)) (node (node (lf 15704875170) (lf 127554489745446) (lf 15704875170) (lf 15704875170)) (lf 6913040483) (lf 1008889888475185176) (lf 8634058113476532584506))) (node (node (node (lf 1253513) (lf 9150639028225121796196) (lf 1253513) (lf 1253513)) (lf 1613893) (lf 1657386792662138960) (lf 8412553050711841521688)) (node (node (lf 48929945346057) (lf 1130531060154433562) (lf 48929945346057) (lf 48929945346057)) (lf 130306155323589) (lf 3187075) (lf 954848890426392604)) (node (node (lf 1318945) (lf 7969687071156861091852) (lf 1318945) (lf 1318945)) (lf 48934106603545) (lf 3318163) (lf 1144037459110920236)) (node (node (lf 1466531) (lf 118761215164496) (lf 1466531) (lf 1466531)) (lf 1603336999258325028) (lf 9060401196) (lf 1026932872743518284)))) (node (node (node (node (lf 548883) (lf 9371972926716181774420) (lf 548883) (lf 548883)) (lf 9076653868811560468630) (lf 62129454243941) (lf 125353386082390)) (node (node (lf 1140957193) (lf 1130484879725854732) (lf 1140957193) (lf 1140957193)) (lf 1035941177349128326) (lf 8523800679) (lf 9150593950447406153752)) (node (node (lf 50031738740763) (lf 1130517866820010022) (lf 50031738740763) (lf 50031738740763)) (lf 16040714443) (lf 3227925) (lf 1035913683719208988)) (node (node (lf 1351717) (lf 107762206408726) (lf 1351717) (lf 1351717)) (lf 14832853197) (lf 3482023) (lf 8633913996089433210934))) (node (node (node (lf 1409359877) (lf 1117018059967332438) (lf 1409359877) (lf 1409359877)) (lf 69823216672799) (lf 131407546245323) (lf 1053968765702455398)) (node (node (lf 1220629) (lf 1130491477332590612) (lf 1220629) (lf 1220629)) (lf 1044953874766004360) (lf 206716307161176) (lf 1053928081825562652)) (node (node (lf 18143888236557) (lf 1130512370872401982) (lf 18143888236557) (lf 18143888236557)) (lf 6107619411) (lf 3195179) (lf 102260353220652)) (node (node (lf 1351817) (lf 107762877497376) (lf 1351817) (lf 1351817)) (lf 1144037465285836958) (lf 3359103) (lf 8634112154473037873206))) (node (node (node (lf 188423) (lf 1117012562409291866) (lf 188423) (lf 188423)) (lf 4765294659) (lf 110620845065368920025317422) (lf 837753097467297816)) (node (node (lf 100615985504407) (lf 1130512368188047382) (lf 100615985504407) (lf 100615985504407)) (lf 1053962173398212802) (lf 210015244697710) (lf 837755300114546716)) (node (node (lf 2080595991) (lf 87970057289736) (lf 2080595991) (lf 2080595991)) (lf 990910679573217476) (lf 3244369) (lf 116555749425196)) (node (node (lf 3020251173) (lf 127554758180906) (lf 3020251173) (lf 3020251173)) (lf 15504023779) (lf 1116976279532273688) (lf 1026922977138868282))) (node (node (node (lf 1155085) (lf 9150639029324633423974) (lf 1155085) (lf 1155085)) (lf 14295802051) (lf 1666396739890462770) (lf 9150503878454858579992)) (node (node (lf 84628054144109948558278664) (lf 1130496975696117792) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 8707800064226900869260) (lf 3482023) (lf 85769423863836)) (node (node (lf 10805829789) (lf 111060070252556) (lf 10805829789) (lf 10805829789)) (lf 66526963769429) (lf 3490145) (lf 1117018059967332396)) (node (node (lf 1458340) (lf 8560262132181328658494) (lf 1458340) (lf 1458340)) (lf 1062977070778040484) (lf 1008906381149601846) (lf 9150639015030982262860)))) (node (node (node (node (lf 1204357) (lf 9150639019429028773972) (lf 1204357) (lf 1204357)) (lf 32439015923739) (lf 15638257893) (lf 139647037456470)) (node (node (lf 5436088337) (lf 1130493675819008012) (lf 5436088337) (lf 5436088337)) (lf 14027382921) (lf 7986798647) (lf 1035911484695953432)) (node (node (lf 85232590957989897410068490) (lf 1130507971483648042) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 1712209) (lf 3293463) (lf 9371999917527620468764)) (node (node (lf 56628540137507) (lf 127553416003606) (lf 56628540137507) (lf 56628540137507)) (lf 15101304989) (lf 3506547) (lf 9150539923744552026166))) (node (node (node (lf 4630683653) (lf 128650377510998) (lf 4630683653) (lf 4630683653)) (lf 12819325087) (lf 9224435015574619766954) (lf 128650377510923)) (node (node (lf 10537312403) (lf 1130507970007253012) (lf 10537312403) (lf 10537312403)) (lf 99740291179273090748661770) (lf 140754200363224) (lf 6863008536317934354460)) (node (node (lf 88521223397525) (lf 1130514570432561222) (lf 88521223397525) (lf 88521223397525)) (lf 14295916739) (lf 3211583) (lf 102262098051116)) (node (node (lf 127554490237064) (lf 127554087092256) (lf 127554490237064) (lf 127554490237064)) (lf 193520556769360) (lf 3506559) (lf 1053942375879884854))) (node (node (node (lf 1237127) (lf 9150612004428334268512) (lf 1237127) (lf 1237127)) (lf 14161584323) (lf 139654017663206) (lf 1116976278525018136)) (node (node (lf 819742003801809030) (lf 1130494776270176282) (lf 819742003801809030) (lf 819742003801809030)) (lf 42336231399437) (lf 17114783935) (lf 8412634117704157593628)) (node (node (lf 10805829783) (lf 108860778528776) (lf 10805829783) (lf 10805829783)) (lf 990910679573102740) (lf 3473749) (lf 128649974693932)) (node (node (lf 7449468971) (lf 127556100358206) (lf 7449468971) (lf 7449468971)) (lf 15504007331) (lf 85770967367708) (lf 1053944574903140410))) (node (node (node (lf 112160656171140) (lf 1117021358502314090) (lf 112160656171140) (lf 112160656171140)) (lf 15369674949) (lf 2023603) (lf 8486457120597125791768)) (node (node (lf 10330573015638421438472) (lf 1130512368859136032) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 5436465227) (lf 3178761) (lf 8412724189696705167388)) (node (node (lf 15100813469) (lf 7969903243938975268876) (lf 15100813469) (lf 15100813469)) (lf 15101272277) (lf 3424613) (lf 1117019159478976556)) (node (lf 1499191) (lf 61029942616103) (lf 1116992772206690358) (lf 1026937269984608340)))) (node (node (node (node (lf 1335431) (lf 1117012562409111638) (lf 1335431) (lf 1335431)) (lf 1126004372998078618) (lf 16712016101) (lf 1053965467167572064)) (node (node (lf 1812127763) (lf 1130507969470382092) (lf 1812127763) (lf 1812127763)) (lf 15638143173) (lf 16712130743) (lf 9372062965723380514840)) (node (node (lf 120407194820755) (lf 1130517867088445482) (lf 120407194820755) (lf 120407194820755)) (lf 12396716465226540220432) (lf 3211553) (lf 837769590141796396)) (node (node (lf 88859811120685952352403462) (lf 7969903249436533407766) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8265136760400524181660) (lf 3424633) (lf 8486484158687564480566))) (node (node (node (lf 10000375941) (lf 1144050653250650198) (lf 10000375941) (lf 10000375941)) (lf 17114325151) (lf 1957999) (lf 702645107706527768)) (node (node (lf 117108257235077) (lf 1130534358286712852) (lf 117108257235077) (lf 117108257235077)) (lf 129206375243971) (lf 2056379) (lf 8633895967397272535068)) (node (node (lf 720662262378037388) (lf 1130531063375659082) (lf 720662262378037388) (lf 720662262378037388)) (lf 1744981) (lf 3195205) (lf 1053954470104891436)) (node (node (lf 90068884532267570048622602) (lf 104464611000356) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 15101272225) (lf 819738704125280280) (lf 8633995063081749282874))) (node (node (node (lf 9739988966106397196292) (lf 1117015860944175200) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 15235342531) (lf 1144045712696983758) (lf 819738702581776408)) (node (node (lf 13745439023113) (lf 1130511268944838682) (lf 13745439023113) (lf 13745439023113)) (lf 114912724082829) (lf 17249018081) (lf 954848888681562140)) (node (node (lf 1302683) (lf 130851011411976) (lf 1302683) (lf 1302683)) (lf 12618104419557713690646) (lf 3424599) (lf 1117012562409111596)) (node (node (lf 1466419) (lf 118760544075846) (lf 1466419) (lf 1466419)) (lf 1876069) (lf 1116978478555529244) (lf 1053954470104973388))) (node (node (node (lf 253969) (lf 1130494775062216712) (lf 253969) (lf 253969)) (lf 8412670172895966150788) (lf 1859763) (lf 1008889885857857560)) (node (node (lf 88520954929289) (lf 1130496975964553252) (lf 88520954929289) (lf 88520954929289)) (lf 7449731147) (lf 3178765) (lf 9150593952646429409308)) (node (node (lf 2617548835) (lf 87970862596116) (lf 2617548835) (lf 2617548835)) (lf 15101272217) (lf 3441003) (lf 1144042956669141036)) (node (lf 105015642841239) (lf 131407143297191) (lf 1117004866834595916) (lf 1117009263874195540))))) (node (node (node (node (node (lf 286731) (lf 8486529211176512684116) (lf 286731) (lf 286731)) (lf 1107989974220161174) (lf 9076870068535266164902) (lf 116557293158484)) (node (node (lf 1695879) (lf 1130514566271811592) (lf 1695879) (lf 1695879)) (lf 13893165251) (lf 8121147495) (lf 1143997876692238360)) (node (node (lf 972865490711117960) (lf 1130507971215212582) (lf 972865490711117960) (lf 972865490711117960)) (lf 16040730831) (lf 3293455) (lf 9150611967044938924060)) (node (node (lf 12013887651) (lf 87970996813846) (lf 12013887651) (lf 12013887651)) (lf 1558295504352788506) (lf 3408241) (lf 8043618185729653817398))) (node (node (node (lf 873787397950718084) (lf 1035953265466703958) (lf 873787397950718084) (lf 873787397950718084)) (lf 1564735) (lf 1630363545429098570) (lf 125351842578443)) (node (node (lf 10403111059) (lf 1130534357749841932) (lf 10403111059) (lf 10403111059)) (lf 1044949476048404616) (lf 2039929) (lf 1008892084880769052)) (node (node (lf 981886983952621714) (lf 16845979722) (lf 981886983952621714) (lf 981886983952621714)) (lf 1728595) (lf 3260711) (lf 1116992771199516716)) (node (node (lf 15637733541) (lf 8560262112390119358490) (lf 15637733541) (lf 15637733541)) (lf 139653010899150) (lf 3187075) (lf 1026920778115612726))) (node (node (node (lf 13221798021) (lf 9150621008329054142554) (lf 13221798021) (lf 13221798021)) (lf 2105505) (lf 69826438324327) (lf 702645112269930520)) (node (node (lf 7822122132367603810436) (lf 16845553686) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 981897982156300482) (lf 2105565) (lf 8412553052910864777244)) (node (node (lf 2214846491) (lf 81372987424776) (lf 2214846491) (lf 2214846491)) (lf 119311307530389) (lf 3342663) (lf 1008922871206674476)) (node (node (lf 15704998059) (lf 7969903258232626429990) (lf 15704998059) (lf 15704998059)) (lf 7181475939) (lf 1026904286984699928) (lf 9371927876426256826426))) (node (node (node (lf 221195) (lf 1117018059967430756) (lf 221195) (lf 221195)) (lf 55531042086981) (lf 202317723664464) (lf 837753101091291160)) (node (node (lf 18143619751945) (lf 1130534358689366042) (lf 18143619751945) (lf 18143619751945)) (lf 130305886822541) (lf 3195139) (lf 1008892084881113116)) (node (node (lf 53328528777241) (lf 87970325725196) (lf 53328528777241) (lf 53328528777241)) (lf 66526963769431) (lf 3375457) (lf 1035953265466703916)) (node (node (lf 1466515) (lf 127557845188696) (lf 1466515) (lf 1466515)) (lf 1603338648727093284) (lf 136348502523948) (lf 9150611993433217990732)))) (node (node (node (node (lf 548899) (lf 1035944470044786772) (lf 548899) (lf 548899)) (lf 4228341787) (lf 66527500755045) (lf 126452897726550)) (node (node (lf 5435957261) (lf 1130485979237498892) (lf 5435957261) (lf 5435957261)) (lf 15637995717) (lf 8523800663) (lf 8486529178191163850776)) (node (node (lf 85231410240267290920763402) (lf 1130531060959739942) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1695943) (lf 3162391) (lf 9150620974244193681436)) (node (node (lf 1351843) (lf 108861718052886) (lf 1351843) (lf 1351843)) (lf 14832853149) (lf 3506545) (lf 837769593765707830))) (node (node (node (lf 2483101701) (lf 126451354222678) (lf 2483101701) (lf 2483101701)) (lf 11732412989545260630046) (lf 9224444023324234498250) (lf 126452897808486)) (node (node (lf 46731190542357) (lf 1130493676355878932) (lf 46731190542357) (lf 46731190542357)) (lf 1663051) (lf 206716307046488) (lf 85769423519772)) (node (node (lf 2214830107) (lf 1130514569895690302) (lf 2214830107) (lf 2214830107)) (lf 5839151171) (lf 3244331) (lf 1026922976333217836)) (node (node (lf 1908901) (lf 108862389141536) (lf 1908901) (lf 1908901)) (lf 139653010800798) (lf 3383707) (lf 1035927977370370102))) (node (node (node (lf 319495) (lf 1144034160576168026) (lf 319495) (lf 319495)) (lf 5033746499) (lf 131407411994831) (lf 1026904284635430936)) (node (node (lf 6715326495144419672198) (lf 1130514567211335702) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1679437) (lf 1720444884563640382) (lf 9150422815860589019164)) (node (node (lf 4228112411) (lf 90169080578056) (lf 4228112411) (lf 4228112411)) (lf 990910679573217428) (lf 3375445) (lf 1144030862041055276)) (node (node (lf 24741897609229) (lf 7969903260431649685546) (lf 24741897609229) (lf 24741897609229)) (lf 15772459235) (lf 1143997877296545816) (lf 8634112156672061128762))) (node (node (node (lf 42334217805837) (lf 1117019159479058534) (lf 42334217805837) (lf 42334217805837)) (lf 15369543875) (lf 2056439) (lf 954846689658306584)) (node (node (lf 10330573015638421454868) (lf 16845635616) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 8707854109071898132620) (lf 3514795) (lf 1144000075715493916)) (node (node (lf 10805829785) (lf 114358605185036) (lf 10805829785) (lf 10805829785)) (lf 53332287332377) (lf 3514795) (lf 1144039658134208556)) (node (node (lf 1458324) (lf 7969903275824812474438) (lf 1458324) (lf 1458324)) (lf 1044961022799544484) (lf 1026920779659116598) (lf 1117004865827897420)))) (node (node (node (node (lf 1335429) (lf 1117009263874408532) (lf 1335429) (lf 1335429)) (lf 105015911276699) (lf 15638257893) (lf 1008926172358901850)) (node (node (lf 1204243) (lf 1130494775330652172) (lf 1204243) (lf 1204243)) (lf 14564253833) (lf 7986667575) (lf 9150620972045170425880)) (node (node (lf 102815008792731) (lf 1130511270018580522) (lf 102815008792731) (lf 102815008792731)) (lf 62128917192781) (lf 3490073) (lf 1116978477548830748)) (node (node (lf 10846928735012479320070) (lf 130851950936086) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 14832804045) (lf 3252619) (lf 1035927976699150390))) (node (node (node (lf 4630814725) (lf 1117021358502264918) (lf 4630814725) (lf 4630814725)) (lf 17114325179) (lf 9224444022773874507946) (lf 1117021358502264843)) (node (node (lf 14295408787) (lf 1130511268542185492) (lf 14295408787) (lf 14295408787)) (lf 99740291233317385788735498) (lf 2089211) (lf 819740899860201500)) (node (node (lf 88521223397517) (lf 1130517868967493702) (lf 88521223397517) (lf 88521223397517)) (lf 14295916691) (lf 3244351) (lf 1116994970222805036)) (node (node (lf 1400875) (lf 8560262115688654241824) (lf 1400875) (lf 1400875)) (lf 193520556769312) (lf 123154362793995) (lf 9371999931821271629878))) (node (node (node (lf 1368199) (lf 1035951067114553440) (lf 1368199) (lf 1368199)) (lf 15235326147) (lf 131407344877774) (lf 1143997876691894296)) (node (node (lf 819742003734659206) (lf 1130496975293464602) (lf 819742003734659206) (lf 819742003734659206)) (lf 44535388872717) (lf 17114718399) (lf 8486421093999130017820)) (node (node (lf 1319071) (lf 114358336749576) (lf 1319071) (lf 1319071)) (lf 48934106488855) (lf 3490133) (lf 7516897324)) (node (node (lf 4228243495) (lf 111063828348996) (lf 4228243495) (lf 4228243495)) (lf 15772442819) (lf 1026906486007955484) (lf 9150639005135377612858))) (node (node (node (lf 13691363460) (lf 9372063010803357253738) (lf 13691363460) (lf 13691363460)) (lf 14295801989) (lf 2056419) (lf 954846691403137048)) (node (node (lf 88520954929301) (lf 1130514567882424352) (lf 88520954929301) (lf 88520954929301)) (lf 5436465223) (lf 3211529) (lf 8486511165991677591580)) (node (node (lf 15100813465) (lf 8560262104693537964044) (lf 15100813465) (lf 15100813465)) (lf 16711885013) (lf 3457381) (lf 1144040757645852716)) (node (lf 34638307581975) (lf 57731273252903) (lf 954865384644313146) (lf 1035944469373567060)))) (node (node (node (node (lf 1597575) (lf 1144034160575987798) (lf 1597575) (lf 1597575)) (lf 1126002723126591642) (lf 1908965) (lf 123154362925152)) (node (node (lf 10134659219) (lf 1130511268005314572) (lf 10134659219) (lf 10134659219)) (lf 14564237449) (lf 17114783975) (lf 819740897712635932)) (node (node (lf 120409073901723) (lf 1130531061228175402) (lf 120409073901723) (lf 120409073901723)) (lf 14027448525) (lf 3244321) (lf 100061329932332)) (node (node (lf 15503515811) (lf 8560262110191096102934) (lf 15503515811) (lf 15503515811)) (lf 15101288655) (lf 3449251) (lf 8412724203990356328502))) (node (node (node (lf 11074117765) (lf 1026940569324912730) (lf 11074117765) (lf 11074117765)) (lf 140200551866551) (lf 62129856929895) (lf 6715317487938654404632)) (node (node (lf 14295441557) (lf 1130488178931875862) (lf 14295441557) (lf 14295441557)) (lf 129207314784459) (lf 2105595) (lf 819740901605031964)) (node (node (lf 990879889489084564) (lf 1130534361910591562) (lf 990879889489084564) (lf 990879889489084564)) (lf 1531272257522516036) (lf 3162439) (lf 112157702848556)) (node (node (lf 90068884532267569981440010) (lf 118758262374436) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 15101206689) (lf 837753102634795032) (lf 1026922976333447226))) (node (node (node (lf 9739988966106397196292) (lf 9372063005305799114848) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 14161633475) (lf 62129856913489) (lf 9150404799263056248856)) (node (node (lf 48929945346069) (lf 1130512368456482842) (lf 48929945346069) (lf 48929945346069)) (lf 121509793849541) (lf 2105593) (lf 8265096193911231774748)) (node (node (lf 12819095703) (lf 8560262102494514708488) (lf 12819095703) (lf 12819095703)) (lf 1777753) (lf 3359067) (lf 1026943867054456876)) (node (node (lf 3959873587) (lf 127556637229126) (lf 3959873587) (lf 3959873587)) (lf 1603338648727339076) (lf 100064618266668) (lf 1117004865827684428))) (node (node (node (lf 647185) (lf 1130496974085505032) (lf 647185) (lf 647185)) (lf 1630279) (lf 1728691) (lf 1026904284635775000)) (node (node (lf 119307817394325) (lf 1130507971080994852) (lf 119307817394325) (lf 119307817394325)) (lf 7449731143) (lf 3162383) (lf 9371954881531346681884)) (node (node (lf 2885984291) (lf 7969714097152671875092) (lf 2885984291) (lf 2885984291)) (lf 16711884953) (lf 3457387) (lf 136347495825452)) (node (lf 105015642742935) (lf 9076870068535266394310) (lf 116557292945492) (lf 1144030862041071700))))))
set_option maxRecDepth 524288 in
private def p16731 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10940df417b897212f40bd8181039623120cbc1610196055c460809102ba22fc03388c302c623240eb8145009614a42b28507010614942cb85370a5e022425b84b9149223140c08213046206fc224845911a1032e0a2804b019613ec45881d703ee143c0ab81970a4a29242cb88ed0a6e08ba472c02f00c1235625d84b905fa0bfc472450f82ba143a458c0cb112f055c0b188f08b57001403045938b56164c236450f82ae234a27dc0cb02ae23aa065c16301c202440ae81450096298c27d88db013a032c092850f025204b42d3889d09ea017c541802f11fd13ee0a28a63112e038404881d709f5225e531815d01c22354483809d14e2049444b8129025628f4458422f842608ba531c15d14c62354483812f02ba23540708091028a12e425e8a6894e3057446a80e10122051425c84bd025a29a65328213038e240a532c09d00ce14740874a6383ee248a28ec4bb096e14642d4851d02d705ac528c3b3074d1fae02587ea94870ff422e4a358062017a494c1db1241145602688fc832f12e425e8a47032e29c447644fb809613ec2b28529032e002c0018a5089f7012c27d851514d1066e531819a91cb23dc3f188f48a8f239c10989208a7314e42a3450b805a012c048812b00be142c05848af951e05a2188c47708de12dc25c83109153084c087488d805600b44578a831119032e04e80ca830b12e425e8184824b012c048814902d2032c532851e80db12ec25e8125098628d4050814300da291454c88a901ce23020c2c18503951fae521805e89df13bc2ab47c98fd60eda3bec485095515862d585608b3b167c2ce45f9948a23622a8c5ab0aa10eae1d5847908de12dc25c85f90efa23645228a9f041206843bc845515361dc23bec4b709721df22fcc7c911b617e423c847708de12dc26084b90efa08a43918779040a06940d581a111ca0fb43b8840d0ed11f2652285f908f211bc25b84b9040e1df43918229124517e625c84bd0e650c462008405062211621d5c47908de12dc25c84bd04420eac2fc88d9148a2a7c10481a10faa1f3c22a8a9a8bf308842fc88d88f7b069410245f9897212f42fc84bb098612fc260824902a61f540928137011605d43e4830506160bbc49483170f792a8e24784d0954324bc17e8932953f12dc25e815b04812a760188060948b05645224a9b888624aa54cc0e101ba22b409b888c8b5b16bc2d68a268a17142c2d484f6952f235c21288e091570c4c22c4891860e022a3dbc0a114a5149e29387b7111a04ac44847b7826604b44554527915a234c09888928a2723dc0a488ce8a0b1edc45f81471181112e0a288ed028e052446b8a4511890676289804f0a0a149c041844b03392a5625d84b912361f8c48c4a938b2e1492548c0dd01952a3e28f84f98b2e13e2546c42512152a2e0708168926f022412042dd897612e43f182cb11420b7449b47b78292053446947b5897212dc3db87b508861eb2544c90b07f624d2543c9f90ae12a165408936950700fc0394a6394c61492540c30f14d529fe0a3812d010601c427f85a709f929860208076949f00e403947d3897a12e425b87d308821f3a290ca05112514261808a4e89d70bf417f893489d3151c04184eb0a111396290852909ca13a427a854514c129f6182808a94f7140c0414a6194c2018253cc083050a140c53bc5970a8529d629485650a8929ce0278051121129c60bd81ca94df093c1424a4f897612e45274a6d8042072a535c4bb096e0ec2534c05d0002032a533c301011529962cb851094c7165c28145138a26032a530c0050509297e21288ce94bb019c03488d694b704a40958073007a22ba026c04d005e0244070805d0106290e52184f4826f04dc52a4a598b4e148229fc5a70a7d295e04582f302d2020c521851a94ab12f425d8124947711e4237805500ae082451d4a5382b628d2528c0cb00ba143c2d384f4949f0b741654a4d89d214a22bdc5ab0af5292e294808309d2141a522c4bd09762912524c4bd0972071a523c181032d291605381269487169c27f4a41897a12dc5174a3f825204ac09688bd114e28f601e8072947712f425b80850481162e23184ed89da162a51cc485099e27ee4fd84a8946f064c0f64a35897a12ec0934a33861e0ec24fec48513f928c61af84ac945f058c1204a2d84e614ce1cb834c89e313c42994a2b84461aa2277c4ef0b4513ce27985ac9453059c1db4a27890a1342279c4f30b3212b2512c1e103dd288e24284ac9443124426845318b5e14c250fc32d0705287603282aa943703240fc45538b3e154a28bc4ef0a2d157e2a785af0abd15662d7855887b7008401183da9433125c1b480c906b5285e26684610b5a16bc2c247ef876a1fae2ce859f0ad51fa6194833e8fcf087c3f2c18303891f8e18482590599137626e87e3081a104c3f547e38fde103c3f444dd8fce1f9420887e2896b137425a421f897a087a2c1c08902f1144e2c18512942b078c0f64a13810e009a508c30b0599283e24c83a6941b0c4c0454a0b89be12d2504c0f7140f027c06343ab896e12e425e87d8874f0eac04483a6940b055c1df83050759280e24583730959280625583e113ff166c2b9c5ab0ae50c86190808a93fb12ac26789fb8b3227e62d785ac93ef12241b584ac900727dc4018363104527de1b3836d0ff527d619a8337004d) (q (ReplayFast.packedGroup 6 0xfcc3e74111881203661fd87ce81970fcc0d58940813b06ac1ff407980f2090c47c4079897612e4180800b80160b3203ac4b90882110c3e9810b0e1501c6048824311ed017e0d5893c809b0bd40258a6e801b012c142400b803e022a000c1570002024447740018196057404484bb0972000400588df0fc60acc461400b82ae002c000815d0196061452e81450112012c25d84b7097212f40b1816101b201e4006817f0fc6013402f85190b52140404181bd1542084c3e387c50aca112447d405f8222044c04e82131191013604480cb0002058c06c815d030a29740a2804b025e01c4041400d80f2058c0058001011212ec25b84b9097a04a403a800d009a1f8c55082130f8e1f14224892a809b24e447a82fb05f204b416e400d825201d403c8089019600040b180d902c2002c0ae818514ba051402584bb0972020c27f85010b4e16a427a85190a5a1524026816b0fc6003404e8115042623c449780e100be0ada006c8c9119e003415b407580f20224065800102c603640b08185025e01d203cc08901960acc03c817e80bf001402f404d947e23ea005c1570002032c0a28089097612e40b18161009a036400581bb02fe1f8c1598aa1042606f42b28196837b234417e88ce82ff05840b1800102ba032c0c28a5d028a23d4466817f01c214720ddc18512320acc09740d981b2074c0ea892d056624ca06cc185122a2464159853a801701340b0816300020574065818514ba0514044804b097612e404185010b521464296817f0fc60acc03880d9021e002c04e81bf14be234206cc04d00e213fc2d3851b02c6051425d84b704260364478407189fe169c28d80cb030a01c20bfc8cd123224b404e88a8809b013403c817f032f13ac47d417f800204a4044812b025a28fc17c82fd05ba22ec51e88a2825f2a5417e892080f300040658089056605aa026c16102c6032c0c2804d00f214ec0bf407982c60584026810b025200040ae80cb030a29740a2804b097612e404185010b521464296854900ea05ac3f1812f11f6225c47b800d084a0ad40de82cf00de01e4449416b825223d4095812d117228f4450407582ba032c0c28a5d028a012c04184ff0b4e146c47688c511362a0c28a404d825200040ae80cb030a29740a28089056623d44668919125a04b40e988a11506013448040418096065a000c15d0196061452e8145009614bc458800111ce235c02081d50105000603a8001116214bc0ae80cb030a29740a2804b02d6020c0b1817f922a0754499416b8002051425d84b709fe169c28d8163112e036627d80e102d501d60ab816302520004478812b025a22d451e889c800322c4297815d0196061452e8145009614ec041804102ae0002020c52f02ba022425d84b911860b3406c825311b900060ae80cb030a29744588145009614bc29d808309fe169c28d8041000201c644788ec80830574065818514ba22c40a2804b0a5e14ec04185010b521464094817f00e2149c03a821309fa045404d88b7008201ca03ac8ed025622ca038c001025201c40ae80cb030a29744588145009614bc29d808309fe169c2a584f5123a23b40968899150600f403a88fd059e00bc18d816700bd05fe094815d0196061452e88b1028a012c297853b010614042d4852d0216232c0bf81bb005e223451e889483770574065818514ba22c40a2804b0a5e14ec04184ff0b4e13d40b081bb025e230445680dd00bd06ee03881bb0766032c0c2815d14ba14bc29d88b1028a012c04185010b5214b408588cb02fe04a427f85a70a96227c09788f9112601d4167831a837712ec25b83a682ff04b447688e902fe073c0dd489f81960614297853b1162057452e8145008a00f427e889e91970694065407182ba032c0c28a5d11620514025852f0a76020c27f85a70a3601c40ab88ed1136223c27f85a709ea032c0c2804b02522a0c47288fc80e3055c297807111860006109815d0196061452e88b1028a012c297853b010614042d4851909fe169c27a81a500c20004015802f021e23a452d889489fb012c27e4029809600a403048c3819606140ae88bf87562a5c47342b7884a0ada447c0cb030a0514447489b81960614476815d11ae051444c812d111f058454588c48a77074c4944071916214bc0ae80cb030a29740a28089009612ec25c82cb059a0b6428482cf00e2248448b81db09fb0364041407184960064011807081b313fc2d384f500962a72038c15702ba032c0c28a5d1162051402581d3010613fc2d3853b09ea13f42618141111e23cc449803104d201c402f833d0a4e0364063488f82c2074c458815d0196061452e804b1136232c44788bf006229fa44dc15d0196061452e88b1028a012c0e9808309fe169c27a80e1113628d446e489b84262994096889a916314bc17f892a8acb0384532452f811214a625b850f89721162283c425037e06f40058225021d0ace25b84b9148500360e98213001a003c08a82b3037d13ae0ab88d4824b038409242fb89d624e417d893e89f70584464445d830205ea118c23103b2076c48342319222075c4994197810613fc2d384f500c105ee52581988197032c0b088c302f6057445f806702c623240eb8157118202440a28089009612ec25b84b9032e06641f8845d11a20fec46687e3119e0bf404185010b5214b452488c50426) (ReplayFast.packedGroup 6 0x12e425e887d10f605ac445406d825e22fc23c846f0052083425d84b7122a240c46281f71466017e23b846f097a24642048509041e1e2a014c071117e00a402a808a805301c4489807900da00a2026c425005b05fc3ea4029922601c4179802d14ba2a041828a730052242c49a805f022a24fa014c07114ba244c03c8a8114e60c14179802d0052241c496804d00fd00a6109808300522a12041c21308de11dc2048a7305e612e425e8097084a04443e785a90a02020c04a88eb07f623d204bc2f300aa11e423788fb012a020c28085a90a3228fc0878097013622f407c8205019d01e6000847708de12e425e887d1106221c4458213084a2a0420480d9110901c602a8a0c80db03f402a847908de081406a405f9276025447b404d92620254478402d805a074c0e88906805b13f448a400d86221152000c4b7097a0004026802d033a09040ff800d048614141858124801b06ec026819d000212dc25e824103fe0614121812504fe00b400683ab08961094289402d809a01b4038819d000212dc25e824103fe07d40c284bb048606ec52a8127005a04940948097061a017c0ea892a80e301340008091012601e2036c04d001a0eac00084bb096e12f40ce8185048207d40ff806d09d601c40de8a55024e04a404b824305ba017c212892a80db01340ce8001096e12f412081ff030a01b425d84bd013a0004093809714aa04a402684b7048207d4121812500be075413fc3131255027625b84b911560272036c19d037600b625d84bd0002049c04b8a55025201343db84b7048207fc0fa818500ae012c121812500da017c179806914ae020c456802d0fd5072e5228209153d06f6048804d001a090c46941bb801a23620cec04d001a000423c846f096e12f412085f9041105460ce88d0809b00341d58001097612e425e812f009a236c4958127004605442128a11125d054617e804d809a0ad2092c4bb097a13ea04ec00d117d017e462812511d90136026800d0756000425d84b9097a0c140dd830b11c624ec09384250042072c48e404d809a021c00683ab0002017c0de830b08ba109449a404d88de04bc2838a45009a021c25d84bd0002049c010847704fe027427f404d897a12e425d8001024e00840e580a1012e291400683ab08f211bc106830b009a054446888cf033b1094462404d8a76024c179800d0756012c026850900d2020c28185970a220adc02583fb11a222f40fb8a90809b09fc23784770812024c179804b096e013449f890b0892233c45d818100d207dc06e819d0f65142649083fb1205141e00688e7075629241858a9689ff11e42378207034513f60eb890289f7049c00d808a89d700340008091011a024c47c88a5026e238a274c53f09e90bf60068001097612e425e88db05fa245222ec00d000212ec25c84bd11be0bf448c4449801a000425d84b9097a238448d82fd94da049a026c04b00d613a402642fb920e24ac25d847708de12e4204892d07f6210a16ec3070a510ade54689108567106c202419b897612dc25c884f1092111c42241978336020a03fc92b049e0fec53c400d8002003403f809101260acc12188f9060a065a159c4bb096e24c450288f0842312ec25c82cc832f28ec045407f80fe0ad20bfc4b7097212f43ec844302fd01fe18789250616249c0cb8313125601fc18784b7097212f421287d904221f3c22187d4842311dc237841b07fd065e108807e82ff12f43e987d080ff01fc0c2891280ff0034189892b06160bcc033804b00fe292448a8903048607640bf844b09d101fe524891a801b000425d84b7001a0244049807f150a281454088f482d707dc065c4250f1901fe0068091011a024c0cb80cb0426000402d84bb096e12e413f807f075a0acc0b58509059623e417083bd05490ace02b808a80ff0c2c03f4197897612dc29088a482d709fc25d847708de12dc25c84bd0a5210240148a0511ee23ec475842501b100a649d8943084a00a2065c4bb096e032c5028a4911d9032e524891c80ff0034049807f00960c1418981bb1276093c524891d0426109401481110b5215040658284822314642968196805309fc23b846f097212f4088890c801b0004006830b097612e4005400d800212ec25b800d05e60ec2006c16b03a6053c0338001009612ec25b80830a0216a428c852d001a00a40cb8a331269017e1878313127100360b581d300ce053c02580830a0216a428c852d0052065c1598067029e012c04185030b2e150c27f85a709ea0adc00683f300bd0ade02585aa856700a413f816b03a6019c0a7804b010614042d4852d0a32065c4858a8908b9065e10981d3029e019c2834029896e12e415b816b03a6019c0a7804b010613fc2d3854b09ea000425d84b70566065c16782d300520ec41898077114d0ade455893e8567000425d84b7076206ee18283131285065e25d84b714a20c6a0b5c16b06160ad20b5c001025e05ac17d8059037905ae0b581db029e019c000804b097612dc04185030b2e150c0dd81851236065c15982b5800229aa159c185060a247402683f30356247a0ddc16b149206ea0dec30f011506ee0ed8067029e012c04185030b2e150c00084bb096e246c481817f032f28cc48c417f800212ec25b83fb009a247418283b082d704bc5248920825f12dc189850e822b06041fd817a8227))) (q (q (ReplayFast.packedGroup 6 0x13218dc1d9009905ee18d817b0a99147e22783d107fd1476130848081ef03dc065451b8cb6103c32c45198b3615cc1ef4515897a132a289c48709510676154819d055914461e383de8a1f12dc25c84551255143624284a88a171324274c14109d204fa178c2bf05e10fae1e683ea8a1310fc1e48426805309bc13c8026802b0054014414f829e1622283c49b082b137c25843eb882a0faa281c0ad0681126626f84990a05141626f8503884212c2280c59913ed13fe4fc84ce8227044c27ec12f067d13ee1ba834c89f30f1c1f044f186560d02275c497143507e61948365068106262648140830f07e427885a4826304c44b44091830e0624240404f809e05f404840bb817607ca274c03d00ed139e24684ce89cb055c04544e38306070a26cc5ad0b310e0e19583828987104c1f389ff09550f961e383e48983118c25fc4ed0b4112d62cd855106810b1e04b8439058d11de21c810e88db02ac093445d802213da023c047004d11360ac80a701a5112e2148227036e01fa224c2490276132a21bc23303d201fa21ac9f9099910ce0ff83c0886305941db442f878a0f82215c32906c20d02212c1af09691006194836115460d042a985b287eb02e40f743d9817e07ba1d5c0a102410e2622084ce870b0ccc1a6431189da119a17ec5510ae60f7c234833e85f70ccc1a942ef832607ca173c17504910b763f784ac856f019415641f1818607c2035c1e300fd01a6035806905210ad62ce857c853f135407c42958b3a12b2148c3c708550a3627084ca850b0cac1c24007809e151453b8a4d14f6001c0264283871a035a13fc16909d2012a12dc3d10105095e1ca814284ab117c1f9844c848b02840a98135024101b61ec806c8463097412d8480845f0b9410ec2470995086e0f081ec84270c3c02f420f88720362106c2450995082e1cb84ca840708d404541ff82c629f20fac1631419075606380a303d9074e04f80d2828f0c4c0a341cb87a210120a3c4d708b50176015812d028e01720dfc4f5009506f605a818f004d06ee128805e834709340b4419d8606017a067c15f013e033a0cdc3c51401066605481ee832f095c12a8480807f00fc1738076830b04dc1da4181840611d4105417f94ea05a20bdc4f9009505ae027817a8137014427240618136142a025c04b00c105a6028828482c3014414141518b3e15720a7c59f0ae905162cb850c8123169c04841378ade15b2097c56f0aad04a62c6857e824b16342bb41118b5e0442008c5a9002104562d4853c8227165423641118b2211b2008c4e700210246271801080bb0244025805c821f12e4218410d80ae068a07ec4b709b103e625e821c81b312e421a40d789760e22067c055019d035602a80d481a7015406b40d180aa034a065c05501a1027625c8432812f12e421b4083897210ba03fc4bd04350036157800c80030004443407580022222038c51f02d10176457805c80db0f5c013406780ce053c10981d7030207dc0df852d0b5214d4117405f80b20a32016c1d7009e053c1178a470a4a165c29b400d801a11e423781cb005a2904006402d949201e4006846f08f208240af8243098611dc036814100be0eac540812f081224ac25d84b7097201c401684b70972042c38a80750e2100b625c84bd005901c6425819b0886210a036c00d08de11e4104815f1476090c01c8a7d00e1017e006846f08f208240af8a3b0486130c25d847709820504540812f081224ac45f8425120623b444c8919025a0fec3798a7d05620bbc36b400d800200340d488808053008c13e400d8052291423c846f041a020c49184bf148a054c09b84bb097a049c2378079036612c423b81ad09820fb403f801b01160034188892700be0c7c036892a80bf130c26082ef00da017a03fc07f118d020e25f8248801b12dc25c800c80ff07dc4824029805206a403cc001110101c626184bb096e12fc260807705d20a7c1e083a6809b013c0cc4029897212f4014804d0a5e071c45f404d9246249c25e84b9038e013202fc943114e251416984dc809b00a423c846f0106083404b823100be01c414a807108ee11bc25c84bd0366100403f8213009a1304261891111a207dc03c407f9242240c03f83f5123d025e297802880ff055c0338145123a23b448188c505ea025402781f7032d01e603c829105d101e625d84b9097a1e343c382b10f09017e491846f005202242948477081211e425b84b900be242c49f8a8902c201fa02fc029011214a42378479097212f4041820d012e071c2378477081212e425e807100be06cc03c89091206243c10984250225025e23784770812000425e888b1222234449c81b303ee25141fb878b1492151a041c161005101fe10688cf03ee1eb43d984410f5d01e60fb807f0426231202fc4b9097a017c10980ca80e3000443f821300e101b625b806d0f6a111c21f87ba80db12ec25c879d0f5a0ac43c84029949211dc23784b9097a00a409788bf029e24bc483891512562a042128409125a0bec1fd810d0f9d00a6540892308de04bc23b840900da22fc23c8029041a12f410980791216233c49f8a8903ee1e2a03cc06d025e22fc23c846f00520834109807100f211bc23b8409120a01fe25c84bd03ee2334468815101b101e62378477081212e425e878d0f161094488893907ee06cc4a240718002) (ReplayFast.packedGroup 6 0xbe30e861b11320a0442283fb07f2226c0ca852f112e0e042e2862106be122425485a30a2e1684276859b0ae6164c1938331065a185c1c5889d005e119430f402f8b6e01640298049062a03cc017845d00620f8c30c841f04ea0a9a017c02f009e06fa44ec35f00aa014c078894b015a0a741a940f381260254079461d8a5e225c310835f091212a42d084ed0b3615ec2b98087010a016402a80530836266c4a5861d1087127c1d7461d8a5e188430f805708360164201843d0a4a101430c83c307a2187421483df08c2109c01782f71085226e02a889b0c36106c4ca489b8bda211444c83fb07e2015c02a8181028e265a44cc05500b2263a44bc52f0c42015444b85c506d6264a44bc52f0c42015444a85451325225602a8053017e040a422c05700aa262a22ec45d00951276210849c896b12d42544529894614a2304c5450c120d8431044e789b6139a3ecc38f10890e1620d87d881cf10e407342ed87160e1207bc09f01ed0bae17684c905d505fe1fd817f06351c8e1128722862312a418885a09127079c0f7488f847a022a446c98312b203744c944d989b21432226c13d089a040212bc17504ad20ce25184048927124c41941cf938225cc0e789cc8b6b16d40e1488b82c603e20acc159019522260f181ee903b056c09347df903a1f7c41b488783c60fd2442c253004d220e104820502be032a246c4d114421232440c7b501ad1e762c4879c830f12140c38a2284a3094443e487f816a009a43ec1e503ce009a099c485026521ee05c81f2891b12343d840a3814602942404491890a1242419c4871065212e1ca828c9093004c00f805300b209f41544847861e0aaa33bc36b0ced04fe226813e908b046c06b484385a205ea213c3c7084d002e186800a8fbf0ac43ef455b8f5a12a2281c0c91325125e3f181ec82a30ca424b80c902a20d6c084855b027e15442814491891e12443cc4821908e0736206843f03991a26344836b1041060e0f181828f870d9c421418383061f0c1d3484386e619fa3f7c3670fe90f561e983d48fd7046c07c45b384e20d4a214c42907c10a4655182910b6516a624285a88e8b0d9c1b687448fc7063c0c880268fb3128c0d083d3051210123e2c18d03d904c613386d7026114f63f2806a8853049429e41cd88c6161c2b9857b09f207342144183846e078c03587c5030607b233ec4a913fe13e22c2c37106c619f20a8c4970192054227fc4ff0b091f5654384f88fa70d8433747cf815a03ba21ac435076d10a61e384288f97032424b832d02a3287c0a8835a863f0c7c04547c98c9e03243a947c78462017a27ec26709f91f0e08d87c28f8b08dc0e2806a8b1f163c1da456381120c921c1c4870c650c060c983ee85970c041654295890a0db414a85630b660e0c5138109044e03523e1c7e703d91eee1bf8a0a8b1f04dc2c747b78886118a164c30b059106de0db84288f6b0c2c1d747ad890a122c24387b28f3b032c0c04791867e098a273c2370491112e220827e87930f24223844b09cd06161b3818504fd1e3624284430822285a0a8c1510ac51e2e09a8122843f071410f47878f9212b23c2c9ff095113f628884fd0af10a1613382848eb7099c17e4577834215da394c7290eb6032432b4715838a01fa36bc6d70af11c2e1bf85748de7100c0d482a68a3b097c28e46ef86c60db441046e783d208cc07c4577894615da36bc12f068919be13387e88bf30d8c373454b8882152a148c485052904a609482908b6b008409342cd803e021c1664509825e15e215ac487056a14222d7c4110a2516b62218411147116ae0ac80a70245157e2098462867f0c3422c428586560a142af833e8137026c08245a989b212b22d3c41707d916962208a388b3f110c273459782a6022a2cac59b0951164620d84028a330d9c337417b812605ea0dec1910379066604f8198871b103c28c42f1860a0c9212ac2ff04a9039e1c682f080c3039c0304155872213ea07bc15501ed1636206842e8b1302e4512400387f6000a2bfc4ef13ed15de0f482048aeb10845054507891e133220cc4190a0d0ad615a84ac8adf11f420242c7858e043a0e9c467097e12ba06ac1e301f1026e06a81d3020d000e001809a8adb0c4c0b184d70759159e37782230f85159620984110f9504c613383e4825704ac09889a08abb0e441a74493892612242478872829f053c23145578b9e28e42e6455382ba0eaa1eac3d5004d152e24289fb0999152626d82488a8f0d941b4836b1009146624383c50a3212aa2a2c5450c020d9c2ff454586da0d8c3054543810e0164029801f0026107c13e8325054915062e2836d0a5e173218dc3fb0635115e04384568a7f0e5c1a9413389e61332095c1330256259229ec5a1095d14ee24484ac8423021c02b8053003e08440068000880f0f341f64403880e11c42014537931a03844d6427f890a1332001c00f000609fa29ac05500a614d20b0c4f50a7e058224ec49d0829115e21c845681c7256407189488a6b14d429b894700aa014c06d89488a6f015429a8053129914d629a80e101ce25e229ac97d01ba261a297c499010e02141d74435886a159a0c2c1850b6914b602c805500a6263c4aa80e1135d14a602b805503c20822293c05500a626444ab80e11361149602c8057079a1012290c05700aa08ec0c0409b8136)) (q (ReplayFast.packedGroup 6 0x117c12a831d02d2108c16782d304960b244f140db89be12ca058c31508cd02661e287d3081a14242c24095819212ba038c88f0c3900d6194848906da12b4079859b0b32168c2a88559026e04b43f4835b01320ed401a814901b602c404a814500e1130615681bb05550d460ab85ec817b02f413b835083bf077c275443389c20e5421982e689571304255450386d6140a057c0af0afe04b2223c67110de111c43a46718882110c43644bf90e621e421f887681cf0e94045403d857e12fc19d80c7008a00f407346698ffe0dc434344ff88b6020a230c4ff08c118864d5898b01c22542259c1ed08ea12ca2b6c2370c3914ee05c8106876316d423d83ea86270d9c29d41f7937226f40fb8988823707d40a3856d0282106c0a3805900ae135c0b183130762046c12084a302fd15b61c783950ad9187e26f82488c3b136c12484b1896203f230dc22504461cda128c05904a1005e00b8021018d1866270851482c3012c17b81608b23028409141538142054c09143ef946e107c1f7458584ce0f7a13dc27b0a7d151e10d8043144914660d08590895f12bc07785170b4503a62a380e906e20dcc3f9436f86161392074c547104a151c1b787fc81bb26444c080dd12ad039628c868d0cf20d8434240df911a037c4bc80e91291037e07280df128d146628c85850ce114661b685188bdb160c1d742e789c20b9a071c0e30bd9185e1b185a8830f08a40ef80c906d6061a12dc439093e11cc1f5811904b504fe09f81008c17182c3ec425b84b60eba305c49b0f6916d615f820e861b054c2da888901421e2a0d1c45508b60c3406c409385ee068a020c093008118060af80d2808f065c023404b8126012a2fcc1ed144a010c06345f3844219a22f6c9b3129a03944c345e98f061d941b6874e8a37146c32f42e987360ba229bc53712a5047e08f80d482430afc04e40ab81560482096c32906c60d02095c12b0259178e1ba855c8b8b11d423e83fe87df11f41f7456f88ea15ba2dbc0230672101c14145118f0a14422d3c40f0d29167e18980828213042437f45458a8a184a2b0c173020d154e404840f101d14961b8867e899f1f541c444cd938a26540fb89d48987028c01344bf8aa60a0a258c31309c9096e189830b04b5126e0ae888a88d7104c3804039807201da210c39906a51076418869706ca20421fbc2bb04c5001e1fb800680070bfc00141cb811a012a0bfc4590396116a096c96112f604b44bf40eb85fe05f4126817e8093012423340e381c603ac0708992812302440e1440782ba04820acc5350b71029e0538158801f0c2412c805e800f001c0b48009001e05aa1f6c2f907690fae15f828284f3027c06841b784f21d0426f840b04f21d040db87390962126c39d840d0e7d09e613c873b08221cfa13cc2790e72104c39f429186ce0a421e6c87d004e02cc0f742798816178c0c983cd07de09e4137887d03d9081e25081e107ea086c51284db04760f640218207141209221e7c0bf06f20d420e9c0c31449053e221814e821304240e986a7142a088436241d3899200bc0c681930dea0f3c37b84190dfa121437d84c30826099450083c70df210e436982670dbe06440c7841b13ea01ec1a6897306be0b5c0e943cf8df60e1e22184be82130fac2d084ed0212106437b83870dea1bec20687b6870f10740dbc41508ea28da084c6fd02121bd420383eb0b3227e424286c5070e133c113859b0af606dc0c9841f07d906de1e1847d079e01fc0db86f8880f042437a84070dfa10844fe838783260e1c37d442182121bd411481c10d710e1e22084430df21bdc1e785a68383064c10d41098dfa0fac2cc89f904fe1bf424284070df60fac2cc89f90b3615842b9843d0882110c37c86f707a2096c08784210d8a222450a81c1008606341f0846909a20abc017822701aa04240508387004e0b14378442184421a9a203c6fd080e1bd420986fa880f1bf437d840b08221bdc1e6819307d90fae1f586fb0842133437e877d08d6104c37b84070de9133620a847503d91086205877d08421bf21f5c6fb07d61bdc0c6844303261bd425fc40d029f053c2c6446b88221df21f5c4190dfa1df451186fb08261bd41f5827508cb17e436f445d8b3e2a1c2c644458ad216c41da845f099910a64e181f713a50fe621e83e380b2015c2c8429f88ea046c14f409981320cc41ad435d85fe05f40bf43578be60c5c2f4432786520d620dfc1bf0c710a061328315054906fe18b85fc81e70db43c3402f8c1614bc310805900ae014c244802f0c36106c201843d036a064c30c861f0826157c024c4bf095500be079802f009214bc310805900ae014c0da818d032627144ef861906ae0fe42144195832606d2079c52f0c42104430f404f80ae015423e84710411012602485ed081614bc31084890956166c20f85730c3e18642c6818d0435012601780c90b8a14bc3108489081614bc310805900ae014c255859b0b42107c2b984ed0c3e18642c6855f071a119c2228265006e0c5415283790c02099c0bd895107f62552017c02f0092186a017c52f112e0d7c3108489095a16642ac802f108a0fdc1ae4049810e0214421802f081614bc31085250c32104c30f402f912e0d7c2978621091212a42cc8559005e0de4300832906b500be2978621112e0d7c24484a90b321564017846b06b5) (ReplayFast.packedGroup 6 0x2f42e685bd0a42013c223802a80df02f401780dd00de0e02075c08708b6051c2a4406f80ae014c0c681b501ba0a84020801d142a070c0f6847d0836086c0018211010e021402c801f07660e540ba82e7051a0fbc2938241028e0e8401b846d058e142c16682cf05ea05ec077806f01d62572077c05900a6255206ec18d03da11d4020805700a606d420d800303e600bc1088087010a01540718243048e05d4224854308ae03f41d740bf805e000c02a805306be038c0ba83e88083285405e85bb044216fa017c003084209cc009807700060e64043805900ae015402980c3144a07cc0f7814304ae06bc2b78243005e0c9402080dd06ae06fc0d7805700aa0e342664041817a173402480410b7900ae02b80550302089c05e805909ae128c2048833087a102c2ab4003817a016402b80550006289417781f303de06bc2b7802b0b9a18e430985f50c5214d4064828104860f3c4cc402b800607cc0d7805700b207bc2b7818d05de28941ad838d0056090c4ea83cf0bde066c2f8402b817a14d40ac82250b75000e043805700aa00ac0e08181043614842948227031a06bc22d807d071a000c4f5407d8c7218a431d845d0c61000e015805700aa060410d81af031a090c11385290a42070405e8053071a000c1af84af01c6172c2e3814f0b91000e0098073017a135c029806f0a5a25cc001895a80df015c02a80530c41000e0ec8002809302f42e5805700a6102c20981b50326171a015c0bd0036004c063833d00e6016402a8053009217342f385dd0c2617d4064898f1292258c015807d00de13dc2fe811504e626341268268809302f400d8013018e0d6c05f835f01de172c2e18367005e09d42e38049082617241fc83d881df0d7c1ad805700aa014c1b9836b01c600bc2f58611048609d430680490826183c20d84cc817f0d6c25685a10b4613b428b8137017e174411285de817f02f42a680bd0036004c06380ad00aa014c05f80f500ae059412180ef06ea10a207ac37501c502fe05e801b0026031c0568073010a015c02a8053005e05e407186210a5a0d2c0a283ef049a02fc0b3898712ce03d41dc80c90056058205fc5db0bae157c21e83fb07c6176204ac36b012902f625f802f05c60654205805500a606bc21584ab017a0de42d18137017e10c408040bd897e0d7c05e83e8817f02fc2e98a15096510ae0ca81af097e0b8c20584ab005e0db41bc859b0aa210ac05681f2885710ac28444b3844617da1bcc4c30a1a12a429084890c2906560ca82e38bce12ac27a419580aa014c1bc8195017a0414117c21100b2014c15582a910920b8c117419580ae014c0ca4379897e00bc1bc835f00b2015c02981b50326151405685130a52100c21e856b0b3616842a884ed0a7210ac259456b86b628c229cc6110abe1832289c193031a0e3429c859b0986143428985210c6514e62b985510a7210ac308860d0b1a183a1c6c1930b0a15fc2c2838c8a8b015c02981b506f212fc017835f00b20154512810103de0d6c0b2856f076e064c0c6856b0a8a16742c286230b5e15fa2c2c40f082618ba2c0c4e102ee09222bfc1930c490e0e24283828a9b16ec11285b88a8b15a42b585730b3a12a41b685398c06181c2c686048a6f0844295c43907260a32284c5d5044a179227ac2250bb9135e2e685cb0b9e16b42e444c386b612a21f4c6090a890f662e685bd07b2172a093c4e7024d09d6270821100b2014c1c8827509960554154847f07d207b225fc37d097d12ae02a805302e612aa25fc05500a605dc0824447888e170c1b185c0863b078c18e44bb873a132a17dc38b05f512ce303855f0c0512be2e7836b0c290e3620886228503104c20686308093104402c8053071a0a04024437986f22252255c0b90201124e2148992891b078c3f5444786e20dac2ff44218186108423f81ee880f02b409643ef80aa014c29b43d9891612aa1e7c2270083015c02a84cc806300c4020436586f202f21aec4a90b3615cc33e842f0c590d6e244848b0bd50cee244848b0e3e089435b40bd817e02f40298055020502f61ec847f067602f2048c09101b10d661578262865b1cbc11286c6817b02f41e6826d06590cee0f283d885ff1d143a883630e8d0a16011801b144a06f410d414985620a12074c48902910146126805081cb03a4072405180a20bfc53c42f989760be2196c9f5079d0be624082f786760ce401342f585ee0be417a89f0842f200c42e883906c2205a055c3630ced02360ad82170155000e0468002863b08dc03f431b80a600ec26142e18eda1dfc3c1845d0ee90b261eb82c5012d095611182250e55093e30d86cf04421ac2125c87310f21034435413d827a050c1c7881c800b27a44df89e513ba00144e1423b888e12fa0f8c23b0c39072e23f8335066e1f8c0f8416b84ce1b5c2c240a9815218020b4c40701ad054e196835882a308a45514149891612143cd414583260fba079c2bb0b6d02f61bc80bc81270e5c2d9408189ae22aa03ec02b039500262538008809704d40a9403986ca0542019ca27091900262428492800b05f418d8a5909ea14ac29c83fb05fe024c4ed800912e205a4002824f0096278c4ac82e100710026004817d0636296427a852b0a722a4c1fd81d905fe00cc047804b02d6256403e81b313cd0026004835c80fb01f404085810a9a)))) (q (q (q (ReplayFast.packedGroup 6 0xaac156828904f908a637782288503121c14042d58cca088432742d1806a0b42169c0350f56103c3d942d18f42103c3cf415b82b61aac111873082b7089411086c8811b02340ad83ab03dd0b3e061842103de0b3613b826d01090b1e15b8191031e0a8215fc0650a750ade0f681f301820212150c013010a07ba14ec1e3142a1f9403f4295838a0a1611a806a85031224245879684ff1bd4112875e84eb089c24f80f484d31c94110878e84b71c9411286be84af08d429e411d8242047414140ff81fe0922051c0a3018d00d60e0803481ef060405380f70a15033611c80cd030106fe0df85250fe9093612687f706d619d2126c37106c61a02123c16d071e0464274423f86660e2c0b4c1690142035a10ac215041108de1c583a6807709dc156803b06a908a63f78800843b0054153421583c2032c04f81ee83a70314114419b8cd20d8c1b5867a82a708240cc85f8815f09b40134035815e104c207803503b21dcc0a9877309c205d410882210fa1054e112870c806b02bc209840f03b2050c057840f0826076442b882f0e1a074c01a880e828708943b941338266208c1b5868a82670dcc1b38682815f0874057802d10d102be10e882b03361a441b581d910c2050c09980af107e140424489f90ab209fc1f98152815f1a4438280af042a2022117c231055108a605b80268337087409984e102ee08443e681430335087620881d9028607a43804215944a0dd405b82ed04da06f20ddc40b02ee0df40328105019a012415b8a1d04260a1c0dd4211846609220dfc36b06c619ca0a1c02d028604cc0df882b10d213840ba824901fa089c1ba8617101106fe20884e102ea092411981be83f309b4176414382660b9c11c804f0516015c28c4133828604cc429841103f221420a1c133028628940618809005a21a410587cd04660a54246883e841708843b541f9894616240f082850342220a0f8c1f90aa211120a1c1330b121044512821b015a01640618385100e209c208868f028607e20cac047054d04ce09981f110a610440ca8850840708cc2bb41f183e207fe38281f7844a1daa0f8c13303e210443808577044e08fc38482910dd107c60998411032a07a61128766832b28540c881e9097a102c25181a10412066400d80dd046220ca099c1f10e0a065438186f5005a1c2422081330dd107c60ec81f103eb088c2b241f184461f320ecc1a109460e140f08a25037a027c10441cb8d8e088435441bf8ece08842b2413386ce04ca0dec06f043506560de81950436289425c84a307a20e14051806e837b1f340cdc2230e090656208856504461c020bfc1e303da06443f3888902f70284063417987260f0208ac0c3022a157207ec17501f90586227804e8217042c3e541498192265209ac1350291056621c820a829f0d1c05b80dd0901044e26d82430225039e073814f05a60b444b5414f93ae0b5c4b640e792de278416a89d8809708dc06a84e7111205bc073804a829308dc09484e7023e05e20a1c4ef062504d61d08129846e035418e830d09cd000e001859680e3000c038412780060be2090c00305ed045600181ca8227000c25840e78006039a07ec003086503d6001861c81df000c2b640eb80060dba06ec00307a9036e0018a66808f000c02340bf8006223a05ec0031121027600183cc8117000c44240878006080a042c00310f901f6001831e80df000c3f14029800600a2036c00309c9016600181bc80af000c0fa4055800607fa029c00314f9013e001808a8093000c19040278006009a020c00313e900fe3ad8594805f0f1c158832b04ce052433781130aaa0854094402d800612840f8402b805608641f5402b88720afc2da809d07a2051a00fc00300d90076059801b8006125a009c003018221fa001c0030026006c1bd80da803714bc0014013800614bc001837b084a000e02c805500a6007c00980bd005e00ac027827d008206bc024800306be038c15585c106461502001c0bf07c60124020818d0056004c017801f009e09f4001805700aa007400d818104920b9c26284db00de00fc24681c3005a0e0c1c6812106b900fe024800305ce092426d8087010a0eb200dc0490082000c0158013005e007c027827d0736006c1088085041a00fc0c480dd00fa0e84093407d800600ac009802f003e013c13e839b0422083421c8227017e0f8c020818d00fa0e0c1c6835d09b218aa06ec05300b201040d7802b002600bc00f804f04fa000c1cd8211017a08341728381055502fe05f8049008206bc0158013005e007c027827d0006021c042805900ae03ac06e824909b60eb4455825b02fd03760248041000600ac009802f003e013c13e839b0422083401f811a817f00ac009802f003e013c13e800305ce14dc040406f80aa02f4017804900a6013c2e3838101c5012602081af000600bc02780bd02ea0122020c0030056004c017801f009e09f41cd821100b2015c02a8053036a010420d8299053a02fc071821d08ae0012027c05700a6064c20f81b480930e04117402d8bea17ec03e82290c7500ae02c805300de00ac01681af054e0aa401780bd07760e02016c00300ae0154029801d03e628544c489b9129e070c07089bb1352090c09a89bd03ee00b44d1402b817a016402985cd0b960124020802b091606bc15382a9062a0d7c188402b805e) (ReplayFast.packedGroup 6 0x99405882a6802300c4254859b0aa200940f18a151112087c14a818d015a1644008826f0cfa059c0eb812d044a1d2a008c13f05ea04b4112875280170764005835f094e0324008806901fa0b3c072401180160d7c0f18a150fce00440a781088023285444480a100de095c1af80c303f21642005c00b0022005c040841b0062129c099408188360202008c2cf0017002c00884a303c206840a940d1808a075204ac2550d82088435140118016025401b8031094e0cec064806907020cac00b81510cfa06340f681dd0021002e0ec841b012a002c1a5815080170cec04a80370062062c1ee803b0836025401b803103da07cc23a847d03ca0b340e98279051201a41ff8263069210f415784270afa1674254800b01d1032613c889301a101a603482250442190435a85030d8501a603482230c9a1cb4281871c80d31a7c35285030c7900460748095006e0fc4018867d0022089411086d10a96044201bc0c9044a08843654011806203a4254859b0af616640648511078e01a401b859300221c74111869e8023052411185e10c9a004439641498d421a9431e81870d65032639982230d5902560f18a15146e02540cf8182812b078c4448a150fce028400d820304f202b40c68a37006205fc09a803b01d212a42cd85990ae6156420d826d02aa025413f80c9044a190c37481490d75032639080c90d51025601884f907c211a404a87230d79025604a82250df21bac50c8644812b00c432887610d5a02543aa41678aa21fe43ad84f10fba09bc40d409582ce02520ebc0310db200fc37141cb84c611cc20241c988a601c20e3ca37082e00a20dcc04102a9067e0d780808317063433e414f81fa05fa0a2c191008a07ca008c3310021050e0e9806f03e504de0f281d304f60212030c9a7130a26dc030895e82670e044f34115878611f43e283e080430214010400b896e136c005843b0995002e1398397096e00ec1a980c5069a127c005811501e6021201dc47f066e0cd400d400b8836127c07a823d00fa00ec08a847f08fa079429f81d30512098c00583fe822b07b40f78191029d00ee20d8a2d007611ec23f8337066a009c0378114808309dc13681d30082178a08ac19f038e062a01cc2cb054500c601c80308213129c072403988160d2a00bc145002d00c6099810905f200c409b8311022a03f4173855306be089c1be83330b5200e2084c133006200d4205808102120442099c03102861044209803503721e94099848b0aca078c1fa868f022a201c1b884ad0b3615444448407104d06e60a18031081602020a1c413006200d40a88109867a05fc04ec06506fa0c7a018c031013a042401a818304d1042601a825a813b00c404e80350826060c3c482210e41027601a84130d7608943904031806a00c404e8109028605f603280b910f60644026c04d07360d520a1c311026f08940a1840f0ed5042609b809d806204240be809d06ca08a408881e3142a222400e818d0fce095c056859104de06140db81310e2208943bc41b78db6089439f41858dca08943a6417d821200c410587cd03c607dc1fa8704821300c404e841302a2078c50a8889003a063c3f3804b052a1644137827f02fa089436a8317021105f620987530ed206dc3b78317030905461968221145504fe3a482250dc100c6018813f02a2103c0a1870d02fa060c3e8417d881e08843b94151827e00c410587cd10c2218c1998313140616644fc859b0af6078c1e488690306082c09a87cc827f00c409bc1330aca04dc0c18310826f104420981e88267104420982210ecd00c62538031059e0e040c182290266104c09b86530442199a09bc2c7004a072418089cb106a1f040dc875682670b1c01281c905aa0c044e588290ea606e43df411182221b3411086ae8223088c112873481e3104c0e58413044608943974031822200c4088841304fe122c256859913f2032437486a904421b1c09a81090e12117c28340c9891612b42d1851704460894397864f0f9222240b387ce806304cc24584ad0b3616642d185730af627e42988517026e0a3409f86470e221bb438280c902a21b3409a8889142a1c64056818d0522141c116822b01e20f941f6803105b905460a881df04ea1c6209fc48b095a168c09b82251452194a099c6fb044a1d8a088c13308261f0c344404d82e604fa008c531019213ac0fd817d03ae0134291801107960cbc088426f87a60a24135833907ed020613782c705ce0c8c144826b01021bca1aac17300ee113204ec87b08160fd41638289034a15ba010c09d0042006a1a5c193005207b208ac37502290c0601a82c70a06008c068428d8c6a01a4313426f872a05d417382c70046006421d8077051a294c0a04039872a05d41738163009e0e7c1d1884f007220ea014c47d03ca079c0148300828b0bbc51b8145018209ba00bc2ef146e051400b81e700510cf61c8837509c2145450a843b031e06440208a2c8667169c348432b893e0c861d18070803b0074444431f82ee160404dc09b02be0412137c26f010902ee0c880ba86230c44208846a815702ac3fd83710d050c4e429840f10ad0c46386840f0e090be601a87a7081e1eba17bc177020d0bd6370812d0dd1042608487090e061ba40c2c4410309027e083809f02090b9618384588453200c209822885c713c4096881e85af)) (q (ReplayFast.packedGroup 6 0x11d423e81e50436001418d85050052079c23f80ad142a06cc0d481c3001a00dc167806701ea01c4067821f070203944f383a500620a1c179881d0072098c135829b14c2137400387df01b6205c3dc88670fb621344378875092a00ba06dc08f05621d744108840811f2054436814910c9001e4e389cf134a25d44f7899d13e607440a6808f000d00e612982b90071019e01b82cf03da00140f9847908ea11f40f2831b001a06cc2828067070203944f380310249019e01b82cf03da00140f9847908ea11f40f2821b0636003450a81c3035206cc282802908fe02b4211810f098a132421c80c9070203940608097087a116c04489370492124c0b28067048a035a033c0e5070211b403380db04961e6432f87950f461ee424881f081b70a04169843505a1019e4e489d1133e269c03389ec8183003c12982c3064a0a8a01bc1ed03ca07cc23c847508fa001418d806308fe07541668223000a018c0f681f303aa0b3401b82ed074d00e6007803880b700c4127403783da00140f9847908ea11f40f2821b0636003450a80ad0052141402d81b30386293c03181d5059a0d7c23f829704c600dc08782c5057a1314060824f018b0c440fa8110818303040b2824f0ab6082c2d085a3028a04440ad84ed0a2e118c221872901d90306124822700ae073c0eb408b8e2e20e434d87b90fb6042c42640578ab6082c2d0811102b613b42d684670e860c5c3b2400d8512068a002c1ed08ea141410d81e508fa07cc50a81c3018a0b3c15b80c100ae07a420580c907020394002800f051e0a4c1438071009e116c0b6809701c6003417482eb098a04e4124822709b20684110866a801b091c1d34005818a0b3c0f684750a0a03941c0821b019207cc0f38a1503ca070c15b80c100ae07a4205802908fa11fc056800501ea08f40388113043e038c045826304ca09ac00686990d0a1a4c3368679065213f2006c28109520b542cd82fd0a22003411086628117094c06d82a4800b11d428280e50702070c02b810d08fa11fc056808b08aa050413182990009050623c8253054a050418a80db07360b6c0b6820d01c6124c330865f0cba1e3432d408b881604340e1847d021e10e40a0808b012e10f422d89370926050c3c987b90f621e540a487a88287156c2d0858b04d1050623e847f054a098c2b180da80af11d423e841b051217140e488ab02c205b402b815d0492131426380d902820af403b40c583da11d428280c501a3160c0364037855e00dc12740c583da11d410d80c503d2034403881c905161712068c0c5036a086c0f48a1503da07940e1847d02860e0406882a9055a0a2c1fe832508ee07ea0a1c21b03d207b40f281e708fa11fc0a182cd05120a9c2e2826305ca061e18382bd064905160c3863c818b07cc50a81ed03ca070c10d802908ea102c20d81ab0192081c00c80c5028a0e04071818b01ea08f410980530549087e23e84510616025a0c5c0e50702087c0c58493044e080c0d0421f88fa043c262821e840f07b423e847508fe07cc0ea8085059a081c111c071050e0c2c131420783da086c0f981d5059a28540f281c308fa11fc103821f945e092201bc111006e0ad40ad4215849e082e2ad85a1022205440ad8225044213b42af84430da1081e20d840b098a131c087834d06be0816127816b8ab616840b58036840704440a88037039a056a0fec439021d04fe1eb843a801b1dc43a5813f0e79000600081a5001907ee005824e83f3090430f41f782ce156a0f4c1ed036a079408641df926e160c30f41a18342195202ec95f133e26dc4bb89a701c201720eec21b142a090205cc0b90ac104e605681390492038c11386790d1a1a74200868482e705cc05c809283b700dc33e815083b3072c21684028343194432985a50cad029e3738233014e0602080c1a10201075e32a875d0e4e1cdc3ac810b0d6105560428154834706cc0d4856e821f068c08741d3838e116c0d183d71425071e00f810e808b0114051419f89a612920c5c63f044a192a049c0930491026e04d824882f728942a3817b0dcd05ae276816a830f088c326416b82b6044421f846282cf166c2a883450129041e0f1812682070f4c3c8840282030784251820504720784251821481a707bc083810303ce05bc069409383de024c08041098882118200dc397007614cc1a78271016e042400d415583a607ba0a9c2250efd052e38b82230fb504b62c78466808707b40f78043140d049611d812c80a30d9440a83290c6e0d042aa854f0aa204944fc85590ad2088c3eb804b142a21dc0c6848f0802141c1f383b5064e0edc0a581db0632110c028414f8e2608943bd40d181a207ca0a4c40d027f0f140b541378ae615441ef8469068504d615d80d6826711a425a412d88aa27a2084c47f026d03f620f834a8053107c014401d83c60072058c04b026902a625c852a812707f40544081866a024a034c1e10bf10046126841c801700c400583650022128c0f081a10382086c5128589040e080c102818d015a025401b8151044e13e40888579025e04b42b38485099d0046008835f001601a40b982be80d300441af800b06ca019418f804d85fe0894232836d06ce1b72008c00b01760194008801781720132008c00b0176008414481c700ca106c1b28031067612a42d084ed0022054401b81110a22) (ReplayFast.packedGroup 6 0x252020c00f0176008400983d7004a070c07080ad06be03fc1138937064a07b423a8505049e003c1b280fd00ca02ec01080e9022201040f4840b00ad0106144841b054e09940b3803d81e212a2009c1ed08ea11fc00780bb00420f5c25c84c501220b141d34011831a0d7c127803101d2076a007c013001e07cc0c88a25111207bc03584750a0a0bbc0c78041010a029c127818d002203a40c6802f818a03b200cc4e1049205c40274013801e00640c781eb005e00f405a82e702ea004c1198239034a06bc0d680cb009e0124104828708de0a9c015839f1096298440e8188807b00bc00c81eb001e138403b8043015e08e4024803d00b6090c0bc405b805e003c00c849d0326063c037806d031a0d7c080824f006a00240ed403d805e01dc034800f003207ac02180af04720124027849d0326063c037818d002a016c06b828b049e004401e405b803206340c98077001e00bc0f58043015e089c080818f00de0d7c0348015047201240278a83093a06bc0d68243054e0c2402d803d0be60b82037c04102f501b600780a9005e00640f5819300de01dc0348043002a02bc11c804f009201b203bc00f0032063c020406f8032064c017849d031a0d7c080824f007b00d400480ec805f00640c9818f001e00bc1738395002606bc0d6807700d601bc0438619050e00f203bc17505ce064425c80a900d6212c03b808703120b0c10c811b012d00be00c81ad005d01b618780d680c72054267880a805f00640c9800f031e01040f5806302fe02a40c880c7014200bc024801500da03e4043830f054d016e02d80e709b901b60d7801880230044055819b070e06fa031c019001e030c0d784e1145e09241df884700d90116027804905160aaa020c391008200ec27d401983da11f4007847f03ca285410d81b908ea11e403580a300c6006402280d5145e1384124817100920ab4152841b0425035610d8a15018728bc00784e1077a0922035ca2f05cd003e0078a25111228bc0078a25019207bc23a8505000a0644042819301860b3c05380d5050e013c03583a681ab0e040d280d48187003c51280c903de11d42828005032202144448193031e030c053810d035e06b406a8251050e0ab419280f3074d03560d781ad0552037c13680e50926146c4f340a78512069405340c3801e07bc23a850507020b3417d83a6814f11f423a82b280f321dc3f88819026221aa007c00f000a029c05a8079046601bc0d2879c80f3029c06180b5001e12740028193031e04041c080e501ee00d40de80db0472070c06a810b074e0e3c03c843b0419036e080849d03d6063c09281c301b503de002800f014e030c24e838101ca03da085c26b00fa035c143804e80f3051c1644053801212a42cc89f90b3615442b9805309b20b8c03c880c81ef06bc4f340db8f7a11c408781fd034a03da06bc2a303620a9206ac4b90476143a053c005001e029c0bd81eb00860354113849d01ca0e040808193031a035c06d82090906042a06dc005034e279a06ac005015f06940c040a7815e003c00281a5014d02be06a80b7001e00140c8818f01b611cc11b80af0699036e00281eb0f7a08e406580da822f063c0de8047045d038615e820e81ab0ddc1a3834906be003c08080050326038424180d502170634081c24f01db0444075c4a90b3615cc0a8858d02b50386002800f03d61ef411c808d11020e9a06dc1a50411035e01a814b05c2017c12540d5806a093a067c0cf10b9025e1eb809680a71344029408f811e1fb2067c8050fc221540a48858814b01f454182ea80bf017c22e803880f316341f08133102500fe0c281b7007e07fa02fc2250e1d0166112871a80a721c42178868801f00140d681af001e016402f806f009e0a1c0298005059e06bc0f58381082a11cc3058a0e80df045c017405f800a003c02c82cf034a06bc0d681930192017c2ba80e513ce019c07183a700d60904249865f0cba104c32c406b86720e3c08c8135048d019e0b6804f050e014e02982aa80bf00140078059059e06bc1c0841508e6017c1c7806703f2013c12282c101ad019e0b681630c3d017e00281af001e0b3c1c08a0f082900f621d802b84d601f4153400f800a003c03780a1005600f406a830f010d016e4ad89b501c2265201ec02b001e00f420c81df00bd00f6002802b001e01bc0c98199031e06440aa81a5035e06b41c080e513ce0e9c10980a1014a0a2c027805b007a0a0c01880eb02c6038c249865e80b70c9416b40558eda00e61128706806f054c38b402f846a0352015c005001e01bc0c9818f032205540d781ad00560aa4155827d05b201f408e83a680570014007806f014a063c0c88155035e06b40c9838109be0d441d38249145e01540bf802b043900a61128716803f07dc127400f800a06bc0d681eb0322008c063803b04da003c2ba80010551003e00281910046031c136803b034a06bc0d681eb06ee0004153800d094a003c01487e5003e098a007c0050322008c0638377035e069401d826d03d606b400082a7001a12941a4835f032600bc25e806b050a1204106807d027d0006144800f04ba12940008480805f008c063826d034a06bc0d682a7001a1294014826307ae08fc02d816b042a075a014c26100f21202006c02301ba100c08181870395001e13582b904c500160f981ed08f2))) (q (q (ReplayFast.packedGroup 6 0x2c00684e301c1002e012800a801b136c004849f01fe09240b784e3035e013c0608451012d002601280088007000424c8005031e000c16782c707020074004c0ef00e2070c00640038012102c00281910326000426d8499096e02c4001847508e2127c0f7800f0702031c01181ad033a138c13e8439041e0b7c265400f800a000426d8191000601cc05880090326063c24c84b702aa09b40ac849f09b6002c26e840b0492160c0d68325054e09640734003800202c4004840b000a06440c9818f093212dc0d681c3001e0e0400f80a303de087c001832505ae130200fc0f5047a0f5c1e8819d04fa01f44238070801f063c00080f50386064425b815500760f5c240821f017d0026002818f00021264004800f059e0b1c1c0801d803a0a7c094401d89b6004c005c4d30386002c05f4013849206b40d78066801f003c00080b10932093a008c08b10ba20e41b4869a801f001400080090162127c2418193031a126400780e501d9003e00280010322002423a81ef0162064c0c78155016e09b424f848308e60634088800f09a6070c0e384c9069a0d7c075400f89b603441244009800a063c00080ef038600241638071001b1144005c2c3012d00260008005035a03bc07a808d047a063c0e181910192126400480e5070200341d8807300160ea2006c001093200241c080e5000a06b407780f5011a0644064807b017e002e2c181af00b9002600080f5047a00140c780ef0386064425b8155007609b41eb848103d6087c17d83a8800711f407080848003003c032800106fa05dc2c0810502be07740d78003001201140dd4009801e00041be858100ca05dc082815f03ba000c10082f703d606bc04f8075022d000e007809d0003003c0018009003a009400081c5086d00060078365001203f43858003030602ec00e8a151112095c01181e30fce048c0068025024202b40c680650002002c0188037038a01fc11380130922004406e805f05c1004e41e885f10320d8403c4011829e11041c485b10ae615ec02a83e5084e09941ac400b8016000c0048183001e02ec00e8a1504ae008c0f187e702460034012812101fa1c2c1b28065002228540c68023004a22240f184bd0002129411d8037008e004c1af8029054a124418a8461044e0a72009c0ad00f2023c2488715044e0b8426780388023002c007800901fa000c05d8183003a285412b802303c61f9c091800d06ca00940328419083603740938483006e00441af82d7062a0a7411380290212053a008c00b001e002407e80030306007450a888904ae008c0f187e7024600341b280ad031a009403c8715044e018c0088855080220b2008c0110ae215e44fc812f07120d1413387ec802313e442d871300a220da005c00f0012000c0c18365009a003c1b280030012060c07e8a150176007444482570046078c3f38123001a002c3d68011094e00942528107015a12a42cd85990ae615444fc811505ea08943b4844b0edd00462538217007d003615d80168013003c0068589093a093c007800d04360634001858903820d9400580350012044402680ea801b004c007800301fa019400680b906ca15d41278031002205aa009c00f01760084032800d01720e9c07980fd06ca106c015401184060bfa006c00f06fe03f4001800d02fa0042006c00f0176008401283a70242000c0f981ed10f628bc079837f06be019407f84c702d2096412982c1067e0c9400682a708160812006c28908361712001c00f00ca0034443801d142a22241eb8013046610dc37381af005e00cc162811f002e00f40018287003d00f610884c50b3e013a019c30d0b560412017c0fb015d00ae17882d6805301642f44013802615d4006800f003a0f5c01280bb00ca0e9c08384a50512106c137801f85e20aaa00bc26b0149004e007837f06ca003407e888906be02b450a818d003a0f5c012888703c612e405d8065034a06bc00984c5087203fc1138235010e0a1c00b84a5020e065c1538315003e033c170802900be092c096401f81d2014c1888225003e1ddc2088780803f13cc019401782c2100a009c3d7004a12e40098235010e083414382c30056020c1ce844f033e041a009c3d7004600940f184b901f2004c25281070a3a048c04484fe8027078c144840309360582006c00f001a2894059821b031e02ec0138013001a086c00783d7070a01940d281af09c607f406680c1009e025c14383070555004e007800d144a02cc10d818f0176009c0068385144a003c07d835f093a070410d818d03c216240d282090906093c01a80ec801b003c05d8065002e003c032801301a60d7c009800f01fa07bc23a850503e6063405d802100ca06bc00684c5012605bc02782870a3e093c074802e8027003c05d802101fa0d9400981eb003e0f5c03281a5035e138c00680e1007a026c0b7804f050e0b0c50e80bd012d00f63dd80ad0046009425c835f01fe24dc192803d094a1f1c0ca403d87ae0a2420281d9090609940b3824f007a044200fc013001e02ec0108065098a00361eb81a5035e138c00f80d90512094c12f800d054d007e011802509c6074a009c0ad001e02ec010802500ca004c0e18041013605bc027800f06ca02ec01083d701fa07b423a850508fe019414382c3012e098c21e844f04ca07a4205801f042e118c2c38151026e) (ReplayFast.packedGroup 4 0x2c0aa82a101ca0e040d6800d001e279c2c183a50062038c00881d70d261a5c0e68698801b127c0728483031a102c081400b8002136c002849900160b3c1c08013001a08f4085400d80021264004800b059e0e0407280c908ea07bc24f84db000a000c0c984b70876132c09d81ad035e038c4f380310019002e0118001001211d40f78005000606440c981ad018e09b400b801b035e002c15640178046031c26d84b70692132c21d8015801e022415c8016801f136c05f804f02ae0922004c001000a000c0c781910326126425b80f5047a00240138155054202141c081ad03de028c1ed841b001e01f4155828b017d003e00a82d700170aa418183248013000407a80050006063c0e2831d093212dc0118009059e0e040388287060a035c135804714c207ac121813c8013000407a823d000a12640d680090702002c135807d035e0ab2005c0050322008c00480c70192000424c83810006063c0e2831d035a037c07280f5011a01ec005400d8d0a1a3433c86930d2e19b404c869a8017044c0d78061025600c432440098002001400181ad007609b400481ef01020bec23e81af00e20a1c15382cb04c50026136800101ea08f40c984db096e07ac118851d002e10ec2658349035e0aa2001c001000602ec025802107ae002423a81ed03de)) (q (ReplayFast.packedGroup 2 0x140328173000a000405d802101fa0d940018007002a0d9400084db01fa02ec0108007096e00240058475093e07bc1d284db00ca0c9405f80ff035e1302005c3a500e1001e00084db096e07b423f847508fa01c414383a5000e002621d84ba800b000c0008499000a063c0c98191038a0c74004849f0192) (ReplayFast.packedGroup 0 0x802d0002000c19084d507460062001c00109b6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16731 : (runProg 6 (evenMask 217) (s16731,get4 s16731 0) p16731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h84 h88 h90 h96 h100 h107 h111
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u86 := (R u96 (R u88 (R u84 Z1219 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u96 (R u90 (R u84 Z1431 84) 90) 96)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s16731 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5768,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1386,Z2661,Z4562⟩,⟨⟨(R u7 Z314 7),(R (R Z5992 u28 28) u92 92),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1779,(R (R u121 Z2964 121) u122 122),(R Z4871 u107 107)⟩,⟨⟨(R Z593 u92 92),Z6376,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u71 Z2007 71),Z3384,Z5042⟩,⟨⟨(R u1 Z823 1),(R (R Z7132 u28 28) u92 92),(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z2291 u107 107),Z3821,(R (R Z5311 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5796 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u62 (R u30 Z1509 30) 62),(R u100 (R u84 Z2712 84) 100),Z4666⟩,⟨⟨(R u65 Z418 65),Z6076,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u100 Z1861 100),(R u121 Z3057 121),(R Z4923 u86 86)⟩,⟨⟨(R Z646 u69 69),Z6492,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u100 Z2061 100),Z3498,(R Z5216 u86 86)⟩,⟨⟨(R u84 Z952 84),Z7303,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u111 Z2430 111),Z3862,Z5489⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5826,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1605 u87 87),Z2827,Z4737⟩,⟨⟨(R u90 Z483 90),Z6176,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1908,(R u126 Z3197 126),Z4969⟩,⟨⟨(R Z702 u94 94),Z6684,(R Z702 u94 94),(R Z702 u94 94)⟩,(R (R Z2159 u46 46) u58 58),Z3644,(R Z5266 u86 86)⟩,⟨⟨Z1067,(R (R Z7529 u28 28) u92 92),Z1067,Z1067⟩,Z2506,Z4010,(R (R Z5556 u107 107) u120 120)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z5854 u120 120),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u65 Z1704 65),(R (R Z2899 u54 54) u64 64),Z4812⟩,⟨⟨Z551,Z6272,Z551,Z551⟩,Z1957,(R u126 (R u96 Z3306 96) 126),Z5015⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z6897,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,Z2243,Z3735,(R Z5294 u86 86)⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),(R (R Z7754 u28 28) u92 92),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R (R Z2582 u54 54) u58 58),(R Z4197 u86 86),Z5736⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5776 u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,(R Z1391 u92 92),Z2665,Z4582⟩,⟨⟨(R u71 Z331 71),Z6024,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u100 Z1794 100),(R u57 Z3021 57),Z4883⟩,⟨⟨Z599,Z6424,Z599,Z599⟩,(R u71 Z2016 71),Z3390,Z5046⟩,⟨⟨(R u65 Z856 65),(R (R Z7205 u28 28) u92 92),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2346,Z3828,Z5425⟩⟩,⟨⟨⟨Z35,(R Z5803 u107 107),Z35,Z35⟩,Z1566,(R (R Z2741 u54 54) u61 61),Z4686⟩,⟨⟨(R u65 Z427 65),Z6104,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u100 Z1868 100),(R (R Z3092 u58 58) u64 64),(R Z4931 u86 86)⟩,⟨⟨Z652,(R (R Z6552 u28 28) u92 92),Z652,Z652⟩,(R u57 Z2086 57),Z3505,(R Z5221 u86 86)⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R (R Z7401 u28 28) u92 92),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,(R u111 (R Z2449 u107 107) 111),Z3868,Z5497⟩⟩,⟨⟨⟨Z88,(R Z5832 u120 120),Z88,Z88⟩,(R u96 (R (R Z1655 u92 92) u94 94) 96),Z2839,Z4749⟩,⟨⟨Z503,Z6200,Z503,Z503⟩,(R Z1920 u69 69),(R u126 Z3207 126),Z4974⟩,⟨⟨(R u7 Z710 7),(R (R Z6754 u28 28) u92 92),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2175,Z3663,(R Z5271 u86 86)⟩,⟨⟨(R (R Z1074 u69 69) u86 86),Z7628,(R (R Z1074 u69 69) u86 86),(R (R Z1074 u69 69) u86 86)⟩,(R u57 Z2518 57),Z4030,Z5568⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5861 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1734 u36 36),(R u57 Z2945 57),Z4824⟩,⟨⟨Z561,Z6296,Z561,Z561⟩,Z1971,Z3326,(R Z5023 u107 107)⟩,⟨⟨(R Z779 u32 32),Z6942,(R Z779 u32 32),(R Z779 u32 32)⟩,Z2249,Z3759,(R Z5299 u86 86)⟩,⟨⟨(R u121 Z1274 121),(R (R Z7765 u28 28) u92 92),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2599,Z4326,(R Z5744 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5781,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u30 Z1455 30),Z2671,(R (R Z4610 u107 107) u120 120)⟩,⟨⟨(R u7 Z339 7),Z6040,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u100 Z1848 100),(R u57 Z3031 57),(R Z4891 u120 120)⟩,⟨⟨Z621,Z6448,Z621,Z621⟩,(R u71 Z2022 71),Z3425,(R Z5051 u120 120)⟩,⟨⟨(R u90 (R u84 Z904 84) 90),(R (R Z7252 u28 28) u92 92),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,(R u126 Z2386 126),Z3833,Z5459⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5809 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1577 u32 32),Z2767,Z4702⟩,⟨⟨(R Z461 u26 26),Z6120,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1879,(R (R Z3119 u92 92) u122 122),(R Z4935 u86 86)⟩,⟨⟨Z657,Z6584,Z657,Z657⟩,(R u57 Z2099 57),Z3572,(R Z5230 u86 86)⟩,⟨⟨(R u84 Z1012 84),(R (R Z7448 u28 28) u92 92),(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u111 (R Z2453 u107 107) 111),Z3882,Z5501⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5838,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u65 Z1689 65),Z2865,(R Z4780 u86 86)⟩,⟨⟨(R Z541 u107 107),Z6232,(R Z541 u107 107),(R Z541 u107 107)⟩,Z1925,(R (R (R Z3234 u47 47) u61 61) u64 64),Z4978⟩,⟨⟨(R u7 Z722 7),(R (R Z6808 u28 28) u92 92),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z2186 u122 122),Z3708,(R (R Z5278 u86 86) u107 107)⟩,⟨⟨(R u7 Z1141 7),Z7683,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2544 121),Z4062,(R Z5578 u120 120)⟩⟩,⟨⟨⟨Z269,(R Z5867 u120 120),Z269,Z269⟩,Z1743,(R u121 Z2955 121),Z4861⟩,⟨⟨(R Z570 u28 28),Z6316,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1975,Z3339,Z5029⟩,⟨⟨(R u96 Z794 96),(R (R Z6997 u28 28) u92 92),(R u96 Z794 96),(R u96 Z794 96)⟩,Z2258,Z3775,(R Z5303 u86 86)⟩,⟨⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z7822,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,Z2613,Z4350,Z5752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5788,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1487,(R u84 Z2701 84),Z4650⟩,⟨⟨(R u1 Z389 1),Z6056,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u100 Z1856 100),(R u121 Z3045 121),Z4899⟩,⟨⟨Z629,Z6468,Z629,Z629⟩,Z2050,Z3443,(R Z5055 u120 120)⟩,⟨⟨(R Z940 u20 20),Z7263,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u126 Z2393 126),Z3858,(R Z5479 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5814 u107 107) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u96 Z1585 96),(R u126 Z2806 126),(R Z4722 u120 120)⟩,⟨⟨(R u90 Z478 90),Z6144,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1898,(R u126 (R u121 Z3155 121) 126),Z4959⟩,⟨⟨Z689,Z6652,Z689,Z689⟩,(R u121 Z2126 121),Z3613,(R Z5262 u86 86)⟩,⟨⟨Z1032,(R (R Z7491 u28 28) u92 92),Z1032,Z1032⟩,(R (R Z2480 u46 46) u64 64),Z3974,(R Z5506 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5845,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u65 Z1698 65),(R (R Z2875 u87 87) u120 120),Z4807⟩,⟨⟨Z546,(R (R Z6256 u28 28) u92 92),Z546,Z546⟩,Z1951,Z3259,Z5008⟩,⟨⟨(R u71 Z742 71),(R (R Z6844 u28 28) u92 92),(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z2210 u47 47),Z3716,(R (R Z5283 u86 86) u107 107)⟩,⟨⟨(R u7 Z1148 7),(R (R Z7743 u28 28) u92 92),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2551 121),Z4102,Z5583⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u86 86),(R Z5872 u120 120),(R (R (R Z297 u69 69) u72 72) u86 86),(R (R (R Z297 u69 69) u72 72) u86 86)⟩,(R u100 Z1754 100),(R u121 Z2960 121),Z4866⟩,⟨⟨Z574,Z6332,Z574,Z574⟩,(R u7 Z1987 7),Z3353,Z5038⟩,⟨⟨(R Z806 u72 72),(R (R Z7043 u28 28) u92 92),(R Z806 u72 72),(R Z806 u72 72)⟩,(R u100 Z2283 100),Z3782,(R (R Z5307 u86 86) u120 120)⟩,⟨(R Z1364 u28 28),Z2629,Z4406,(R Z5757 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5771 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1388 u92 92),Z2662,Z4566⟩,⟨⟨(R u7 Z317 7),Z5996,(R u7 Z317 7),(R u7 Z317 7)⟩,(R Z1787 u36 36),Z3018,(R (R Z4873 u107 107) u120 120)⟩,⟨⟨(R Z596 u92 92),Z6404,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u71 Z2010 71),Z3385,Z5043⟩,⟨⟨(R u65 Z843 65),(R (R Z7133 u28 28) u92 92),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R (R Z2318 u46 46) u47 47) u61 61),Z3823,(R Z5312 u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5799 u107 107) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u62 (R u30 Z1510 30) 62),Z2719,Z4674⟩,⟨⟨(R u65 Z421 65),Z6080,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u100 Z1865 100),(R u121 Z3059 121),(R Z4927 u86 86)⟩,⟨⟨(R Z647 u69 69),(R (R Z6536 u28 28) u92 92),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u100 Z2067 100),Z3500,(R Z5218 u86 86)⟩,⟨⟨(R Z969 u87 87),(R (R Z7310 u28 28) u92 92),(R Z969 u87 87),(R Z969 u87 87)⟩,(R u111 Z2435 111),Z3863,Z5492⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5828,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u96 (R u88 Z1640 88) 96),Z2830,Z4745⟩,⟨⟨(R u90 Z485 90),Z6184,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1909,(R u126 Z3198 126),(R Z4970 u107 107)⟩,⟨⟨(R Z704 u94 94),Z6688,(R Z704 u94 94),(R Z704 u94 94)⟩,(R (R Z2161 u46 46) u58 58),Z3645,(R Z5267 u86 86)⟩,⟨⟨(R (R (R Z1070 u69 69) u86 86) u87 87),(R (R Z7593 u28 28) u92 92),(R (R (R Z1070 u69 69) u86 86) u87 87),(R (R (R Z1070 u69 69) u86 86) u87 87)⟩,Z2507,(R Z4014 u107 107),(R Z5558 u107 107)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z5857 u120 120),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,Z1706,(R (R (R Z2900 u24 24) u54 54) u64 64),Z4816⟩,⟨⟨Z553,Z6276,Z553,Z553⟩,Z1961,Z3317,Z5017⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z6907 u28 28) u92 92),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,Z2245,Z3737,(R (R Z5295 u86 86) u120 120)⟩,⟨⟨(R u121 (R u90 Z1268 90) 121),(R (R Z7755 u28 28) u92 92),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,(R Z2584 u58 58),(R Z4210 u86 86),Z5738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5777,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1392 u92 92),Z2666,(R Z4594 u107 107)⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87),Z6028,(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87),(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87)⟩,(R u100 Z1797 100),(R u57 Z3022 57),(R Z4886 u120 120)⟩,⟨⟨Z609,Z6428,Z609,Z609⟩,(R u111 (R u71 Z2018 71) 111),Z3413,Z5047⟩,⟨⟨Z859,(R (R Z7217 u28 28) u92 92),Z859,Z859⟩,(R u126 Z2380 126),Z3829,Z5426⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5804 u107 107) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1571,(R (R Z2744 u54 54) u61 61),Z4690⟩,⟨⟨(R u65 Z430 65),Z6108,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u100 Z1869 100),(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4932 u86 86)⟩,⟨⟨Z653,(R (R Z6568 u28 28) u92 92),Z653,Z653⟩,(R u57 Z2089 57),Z3506,(R Z5225 u86 86)⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R (R Z7413 u28 28) u92 92),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,(R u111 (R Z2450 u107 107) 111),Z3875,Z5498⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5834,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1659,Z2842,(R Z4769 u86 86)⟩,⟨⟨Z514,Z6204,Z514,Z514⟩,(R Z1921 u69 69),(R u126 (R (R Z3210 u94 94) u122 122) 126),Z4975⟩,⟨⟨(R u7 Z713 7),Z6762,(R u7 Z713 7),(R u7 Z713 7)⟩,Z2177,Z3689,(R Z5273 u86 86)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R (R Z7648 u28 28) u92 92),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,(R u57 Z2524 57),(R Z4038 u120 120),Z5572⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5862,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u100 Z1739 100),(R u57 Z2947 57),Z4825⟩,⟨⟨Z564,Z6300,Z564,Z564⟩,Z1972,Z3328,(R Z5025 u107 107)⟩,⟨⟨Z780,(R (R Z6993 u28 28) u92 92),Z780,Z780⟩,Z2252,Z3760,(R (R Z5300 u86 86) u120 120)⟩,⟨⟨(R u90 Z1322 90),(R (R Z7768 u28 28) u92 92),(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R Z2607 u122 122),(R Z4334 u107 107),Z5745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5782,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1461,Z2677,(R Z4614 u107 107)⟩,⟨⟨(R u7 Z341 7),Z6044,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u100 Z1850 100),(R u57 Z3032 57),Z4892⟩,⟨⟨Z623,(R (R Z6456 u28 28) u92 92),Z623,Z623⟩,(R u111 (R u71 Z2023 71) 111),Z3427,Z5052⟩,⟨⟨(R u90 (R u84 Z905 84) 90),(R (R Z7253 u28 28) u92 92),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,(R u126 Z2388 126),Z3835,Z5462⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5810 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u96 Z1580 96),Z2769,Z4706⟩,⟨⟨(R u90 Z469 90),Z6124,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1888,(R (R Z3120 u92 92) u122 122),(R Z4936 u86 86)⟩,⟨⟨Z663,Z6600,Z663,Z663⟩,(R u121 Z2115 121),Z3579,(R Z5231 u86 86)⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),(R (R Z7449 u28 28) u92 92),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,Z2454,Z3883,Z5502⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5840 u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u65 Z1692 65),Z2868,(R (R Z4781 u86 86) u120 120)⟩,⟨⟨(R Z543 u107 107),Z6236,(R Z543 u107 107),(R Z543 u107 107)⟩,Z1928,Z3255,Z5005⟩,⟨⟨(R u71 Z733 71),(R (R Z6840 u28 28) u92 92),(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z2187 u122 122),Z3710,(R (R Z5279 u86 86) u107 107)⟩,⟨⟨(R u7 Z1143 7),(R (R Z7737 u28 28) u92 92),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2547 121),Z4082,Z5580⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u86 86),Z5868,(R (R (R Z294 u69 69) u72 72) u86 86),(R (R (R Z294 u69 69) u72 72) u86 86)⟩,(R u100 Z1749 100),(R u121 Z2956 121),Z4862⟩,⟨⟨(R Z571 u28 28),Z6320,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1977,Z3341,Z5031⟩,⟨⟨(R u96 Z796 96),(R (R Z6999 u28 28) u92 92),(R u96 Z796 96),(R u96 Z796 96)⟩,Z2261,Z3776,(R (R Z5304 u86 86) u120 120)⟩,⟨⟨(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),Z7833,(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122)⟩,Z2619,(R Z4358 u120 120),(R Z5754 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5792 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1495 u94 94),(R u100 (R u84 Z2702 84) 100),Z4654⟩,⟨⟨(R u1 Z392 1),(R (R Z6064 u28 28) u92 92),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u100 Z1857 100),(R u121 Z3046 121),(R Z4901 u120 120)⟩,⟨⟨Z635,Z6472,Z635,Z635⟩,(R Z2052 u36 36),Z3469,Z5056⟩,⟨⟨(R Z942 u20 20),Z7276,(R Z942 u20 20),(R Z942 u20 20)⟩,(R u126 Z2394 126),Z3859,(R Z5480 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5815 u107 107) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u96 Z1586 96),(R (R Z2821 u86 86) u120 120),Z4730⟩,⟨⟨(R u90 Z480 90),Z6148,(R u90 Z480 90),(R u90 Z480 90)⟩,Z1902,(R u126 (R u121 Z3156 121) 126),Z4960⟩,⟨⟨Z691,Z6656,Z691,Z691⟩,(R u121 Z2128 121),Z3632,(R Z5263 u86 86)⟩,⟨⟨Z1044,(R (R Z7502 u28 28) u92 92),Z1044,Z1044⟩,(R u111 Z2485 111),(R Z3982 u86 86),(R Z5507 u120 120)⟩⟩,⟨⟨⟨Z141,Z5848,Z141,Z141⟩,(R u65 Z1700 65),(R (R Z2876 u87 87) u120 120),Z4808⟩,⟨⟨Z547,Z6260,Z547,Z547⟩,Z1953,(R u126 (R u96 Z3294 96) 126),(R Z5009 u120 120)⟩,⟨⟨(R u71 Z745 71),(R (R Z6846 u28 28) u92 92),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z2212 u47 47),Z3718,(R (R Z5284 u86 86) u107 107)⟩,⟨⟨(R u7 Z1149 7),(R (R Z7744 u28 28) u92 92),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2556,(R Z4110 u120 120),(R Z5584 u120 120)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u86 86),Z5964,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,Z1756,(R u121 Z2961 121),Z4867⟩,⟨⟨Z576,Z6348,Z576,Z576⟩,(R u7 Z1990 7),Z3357,(R Z5039 u120 120)⟩,⟨⟨Z811,Z7064,Z811,Z811⟩,(R u100 Z2285 100),Z3803,(R Z5308 u86 86)⟩,⟨(R Z1365 u28 28),Z2632,Z4414,(R (R Z5758 u107 107) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5772,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1389 u92 92),Z2663,Z4570⟩,⟨⟨(R u71 Z327 71),Z6004,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1788 u36 36),(R u57 Z3019 57),(R Z4874 u107 107)⟩,⟨⟨(R Z597 u92 92),(R (R Z6412 u28 28) u92 92),(R Z597 u92 92),(R Z597 u92 92)⟩,(R u111 (R u71 Z2012 71) 111),Z3386,(R Z5044 u120 120)⟩,⟨⟨(R u65 Z849 65),Z7168,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z2320 u46 46) u61 61),Z3826,Z5420⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5800 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u62 (R u30 Z1520 30) 62),Z2735,(R Z4682 u120 120)⟩,⟨⟨(R u65 Z422 65),Z6084,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u100 Z1866 100),(R Z3069 u107 107),(R (R Z4928 u86 86) u107 107)⟩,⟨⟨(R Z649 u69 69),(R (R Z6544 u28 28) u92 92),(R Z649 u69 69),(R Z649 u69 69)⟩,(R (R Z2080 u72 72) u120 120),Z3501,(R (R Z5219 u86 86) u120 120)⟩,⟨⟨(R u88 (R u84 Z997 84) 88),Z7384,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,(R u111 Z2441 111),Z3864,Z5494⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5829 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u96 (R u88 Z1641 88) 96),Z2831,Z4747⟩,⟨⟨(R u90 Z486 90),Z6188,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1914,(R u126 Z3201 126),Z4972⟩,⟨⟨Z705,Z6712,Z705,Z705⟩,(R (R Z2162 u46 46) u58 58),Z3649,(R (R Z5268 u86 86) u107 107)⟩,⟨⟨(R (R (R Z1072 u69 69) u86 86) u87 87),(R (R Z7595 u28 28) u92 92),(R (R (R Z1072 u69 69) u86 86) u87 87),(R (R (R Z1072 u69 69) u86 86) u87 87)⟩,(R u57 Z2509 57),Z4022,Z5562⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z5858,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,Z1712,(R (R Z2903 u24 24) u64 64),Z4820⟩,⟨⟨Z555,Z6288,Z555,Z555⟩,Z1962,Z3318,(R Z5018 u120 120)⟩,⟨⟨Z758,Z6928,Z758,Z758⟩,Z2246,Z3756,(R Z5297 u86 86)⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),(R (R Z7759 u28 28) u92 92),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R (R Z2585 u54 54) u58 58),(R (R Z4218 u86 86) u107 107),(R Z5740 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5778,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1393,Z2667,(R Z4598 u107 107)⟩,⟨⟨(R u7 Z335 7),Z6032,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1817 u107 107),(R u57 Z3029 57),Z4887⟩,⟨⟨Z615,Z6432,Z615,Z615⟩,(R u71 Z2019 71),Z3415,(R Z5048 u120 120)⟩,⟨⟨Z864,(R (R Z7249 u28 28) u92 92),Z864,Z864⟩,(R u126 Z2382 126),Z3830,Z5427⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5805 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1572,Z2748,Z4694⟩,⟨⟨Z440,Z6112,Z440,Z440⟩,(R u100 Z1870 100),(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4933 u86 86)⟩,⟨⟨Z654,Z6576,Z654,Z654⟩,(R u57 Z2095 57),Z3519,(R (R Z5226 u86 86) u107 107)⟩,⟨⟨(R u88 (R u84 Z1008 84) 88),(R (R Z7445 u28 28) u92 92),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,(R u111 Z2451 111),Z3880,Z5499⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5835 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u1 Z1663 1),Z2848,(R Z4770 u86 86)⟩,⟨⟨Z525,Z6208,Z525,Z525⟩,(R Z1923 u69 69),(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z4976 u120 120)⟩,⟨⟨(R u7 Z716 7),(R (R Z6783 u28 28) u92 92),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z2183 u122 122),Z3691,(R (R Z5274 u86 86) u120 120)⟩,⟨⟨(R u30 Z1081 30),(R (R Z7650 u28 28) u92 92),(R u30 Z1081 30),(R u30 Z1081 30)⟩,(R u121 Z2535 121),Z4042,(R Z5574 u120 120)⟩⟩,⟨⟨⟨Z247,Z5864,Z247,Z247⟩,(R u100 Z1740 100),(R (R (R u57 Z2948 57) u58 58) u61 61),Z4857⟩,⟨⟨Z568,Z6304,Z568,Z568⟩,Z1973,Z3335,(R (R Z5026 u107 107) u120 120)⟩,⟨⟨(R u96 Z787 96),(R (R Z6995 u28 28) u92 92),(R u96 Z787 96),(R u96 Z787 96)⟩,Z2254,Z3762,(R Z5301 u86 86)⟩,⟨⟨(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),Z7792,(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122)⟩,(R Z2608 u122 122),Z4342,Z5748⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5784,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1464,(R u100 Z2695 100),(R Z4618 u107 107)⟩,⟨⟨(R u7 Z343 7),Z6048,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u100 Z1851 100),(R u57 Z3033 57),(R Z4895 u120 120)⟩,⟨⟨Z625,Z6460,Z625,Z625⟩,Z2030,Z3428,Z5053⟩,⟨⟨Z932,(R (R Z7255 u28 28) u92 92),Z932,Z932⟩,(R u126 Z2390 126),Z3840,Z5471⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5811 u107 107) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u96 Z1582 96),Z2770,(R Z4711 u120 120)⟩,⟨⟨(R u90 Z472 90),Z6136,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1894,(R (R Z3123 u92 92) u122 122),Z4952⟩,⟨⟨Z679,Z6632,Z679,Z679⟩,(R u121 Z2117 121),Z3608,(R (R Z5232 u86 86) u120 120)⟩,⟨⟨(R (R u84 Z1020 84) u92 92),(R (R Z7451 u28 28) u92 92),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3885,(R Z5503 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5841,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u65 Z1694 65),(R (R Z2873 u87 87) u120 120),(R Z4782 u86 86)⟩,⟨⟨(R Z544 u107 107),Z6244,(R Z544 u107 107),(R Z544 u107 107)⟩,Z1931,(R u111 Z3256 111),Z5006⟩,⟨⟨(R u71 Z736 71),(R (R Z6841 u28 28) u92 92),(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z2188 u122 122),Z3712,(R (R Z5281 u86 86) u107 107)⟩,⟨⟨(R u7 Z1145 7),(R (R Z7739 u28 28) u92 92),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2548 121),(R Z4086 u107 107),(R Z5581 u120 120)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5869 u120 120),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,(R u100 Z1752 100),(R u121 Z2957 121),Z4863⟩,⟨⟨(R Z572 u28 28),Z6324,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u7 Z1981 7),Z3351,Z5036⟩,⟨⟨(R u96 Z800 96),Z7023,(R u96 Z800 96),(R u96 Z800 96)⟩,(R u100 Z2279 100),Z3778,(R Z5305 u86 86)⟩,⟨Z1341,Z2620,Z4362,(R Z5755 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5794 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1496 u94 94),(R u84 Z2707 84),Z4658⟩,⟨⟨(R u1 Z398 1),Z6068,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u100 Z1858 100),(R u121 Z3048 121),Z4903⟩,⟨⟨Z638,Z6476,Z638,Z638⟩,(R Z2053 u36 36),Z3470,(R Z5208 u86 86)⟩,⟨⟨Z943,Z7279,Z943,Z943⟩,Z2396,Z3860,Z5483⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5816 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u96 Z1589 96),Z2825,(R Z4734 u86 86)⟩,⟨⟨Z481,Z6168,Z481,Z481⟩,Z1903,(R u126 (R u121 Z3157 121) 126),Z4962⟩,⟨⟨(R Z699 u94 94),Z6668,(R Z699 u94 94),(R Z699 u94 94)⟩,Z2136,Z3633,(R Z5264 u86 86)⟩,⟨⟨Z1047,(R (R Z7522 u28 28) u92 92),Z1047,Z1047⟩,(R u111 Z2487 111),Z3990,Z5538⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5850 u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u65 Z1701 65),(R Z2877 u87 87),(R Z4810 u120 120)⟩,⟨⟨Z548,Z6264,Z548,Z548⟩,Z1954,(R u126 Z3302 126),(R Z5012 u107 107)⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z6847 u28 28) u92 92),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,(R Z2214 u47 47),Z3719,(R Z5290 u86 86)⟩,⟨⟨Z1235,(R (R Z7750 u28 28) u92 92),Z1235,Z1235⟩,Z2560,Z4114,(R Z5721 u107 107)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5980,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1763,(R u121 Z2962 121),(R Z4869 u107 107)⟩,⟨⟨Z577,Z6356,Z577,Z577⟩,(R u7 Z1993 7),Z3372,Z5040⟩,⟨⟨(R u1 Z814 1),(R (R Z7072 u28 28) u92 92),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u100 Z2286 100),Z3805,(R Z5309 u86 86)⟩,⟨Z1379,Z2658,Z4546,(R Z5759 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5774,(R u1 Z13 1),(R u1 Z13 1)⟩,(R Z1390 u92 92),Z2664,(R Z4578 u120 120)⟩,⟨⟨(R u71 Z329 71),Z6008,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u100 Z1792 100),(R u57 Z3020 57),(R Z4875 u107 107)⟩,⟨⟨(R Z598 u92 92),Z6416,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u71 Z2013 71),Z3388,Z5045⟩,⟨⟨(R u65 Z854 65),(R (R Z7192 u28 28) u92 92),(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z2321 u47 47) u61 61),Z3827,Z5423⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5802 u107 107),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1553,(R (R Z2740 u54 54) u61 61),(R Z4683 u120 120)⟩,⟨⟨(R u65 Z424 65),Z6100,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u100 Z1867 100),Z3071,(R Z4930 u86 86)⟩,⟨⟨(R Z651 u69 69),(R (R Z6548 u28 28) u92 92),(R Z651 u69 69),(R Z651 u69 69)⟩,Z2083,Z3503,(R Z5220 u86 86)⟩,⟨⟨(R u84 Z1000 84),Z7393,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u111 (R Z2448 u107 107) 111),Z3866,(R Z5496 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5830,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 (R u88 Z1652 88) 96),Z2836,(R Z4748 u120 120)⟩,⟨⟨Z488,(R (R Z6196 u28 28) u92 92),Z488,Z488⟩,(R Z1919 u69 69),(R u126 Z3202 126),Z4973⟩,⟨⟨(R u7 Z707 7),(R (R Z6738 u28 28) u92 92),(R u7 Z707 7),(R u7 Z707 7)⟩,Z2166,Z3651,(R Z5270 u86 86)⟩,⟨⟨(R (R (R Z1073 u69 69) u86 86) u87 87),Z7619,(R (R (R Z1073 u69 69) u86 86) u87 87),(R (R (R Z1073 u69 69) u86 86) u87 87)⟩,(R u57 Z2512 57),Z4026,Z5565⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5860 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1729,(R (R (R Z2904 u24 24) u54 54) u64 64),(R Z4823 u120 120)⟩,⟨⟨Z557,Z6292,Z557,Z557⟩,Z1969,Z3319,(R Z5022 u107 107)⟩,⟨⟨Z771,(R (R Z6936 u28 28) u92 92),Z771,Z771⟩,Z2248,Z3758,(R Z5298 u86 86)⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),(R (R Z7764 u28 28) u92 92),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R (R Z2586 u54 54) u58 58),(R Z4246 u86 86),Z5741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5780 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u30 Z1450 30),Z2668,(R Z4602 u107 107)⟩,⟨⟨(R u7 Z338 7),Z6036,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u100 Z1847 100),(R u57 Z3030 57),Z4889⟩,⟨⟨Z620,Z6444,Z620,Z620⟩,(R u111 (R u71 Z2021 71) 111),Z3422,Z5049⟩,⟨⟨(R u90 (R u84 Z892 84) 90),(R (R Z7250 u28 28) u92 92),(R u90 (R u84 Z892 84) 90),(R u90 (R u84 Z892 84) 90)⟩,(R u126 Z2384 126),Z3831,(R Z5428 u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5808 u107 107) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1574 u32 32),Z2766,(R Z4698 u120 120)⟩,⟨⟨Z453,Z6116,Z453,Z453⟩,Z1871,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z4934 u86 86) u120 120)⟩,⟨⟨(R u30 Z655 30),Z6580,(R u30 Z655 30),(R u30 Z655 30)⟩,(R u57 Z2097 57),Z3521,(R Z5229 u86 86)⟩,⟨⟨(R u88 (R u84 Z1009 84) 88),(R (R Z7446 u28 28) u92 92),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,(R u111 (R Z2452 u107 107) 111),Z3881,(R Z5500 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5836 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u1 Z1672 1),Z2863,(R Z4778 u86 86)⟩,⟨⟨Z540,Z6212,Z540,Z540⟩,Z1924,(R (R Z3233 u61 61) u64 64),Z4977⟩,⟨⟨(R u7 Z719 7),(R (R Z6796 u28 28) u92 92),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z2185 u122 122),Z3707,(R Z5276 u86 86)⟩,⟨⟨Z1082,Z7674,Z1082,Z1082⟩,(R u121 Z2538 121),Z4046,Z5577⟩⟩,⟨⟨⟨Z267,(R Z5866 u120 120),Z267,Z267⟩,(R u100 Z1741 100),(R u121 Z2954 121),(R Z4859 u107 107)⟩,⟨⟨(R Z569 u28 28),(R (R Z6312 u28 28) u92 92),(R Z569 u28 28),(R Z569 u28 28)⟩,Z1974,Z3337,(R Z5028 u107 107)⟩,⟨⟨(R u96 Z790 96),(R (R Z6996 u28 28) u92 92),(R u96 Z790 96),(R u96 Z790 96)⟩,Z2255,Z3763,(R Z5302 u86 86)⟩,⟨⟨(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),Z7819,(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122)⟩,(R Z2610 u122 122),Z4346,(R Z5750 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5786 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1485,(R u84 Z2696 84),Z4622⟩,⟨⟨Z387,Z6052,Z387,Z387⟩,(R u100 Z1853 100),(R u57 Z3034 57),Z4896⟩,⟨⟨Z628,Z6464,Z628,Z628⟩,Z2044,Z3437,(R Z5054 u120 120)⟩,⟨⟨(R Z938 u20 20),(R (R Z7256 u28 28) u92 92),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u126 Z2391 126),Z3854,(R Z5476 u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5812 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u96 Z1583 96),Z2771,Z4715⟩,⟨⟨(R u90 Z476 90),Z6140,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1897,(R u126 (R u121 Z3151 121) 126),(R Z4957 u107 107)⟩,⟨⟨Z680,Z6636,Z680,Z680⟩,(R u121 Z2119 121),Z3609,(R Z5233 u86 86)⟩,⟨⟨Z1023,Z7484,Z1023,Z1023⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3947,Z5505⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5844 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u65 Z1695 65),(R (R Z2874 u87 87) u120 120),(R Z4783 u86 86)⟩,⟨⟨(R Z545 u107 107),Z6248,(R Z545 u107 107),(R Z545 u107 107)⟩,Z1937,(R u111 Z3257 111),Z5007⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z6843 u28 28) u92 92),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,Z2198,Z3713,(R (R (R Z5282 u86 86) u107 107) u120 120)⟩,⟨⟨(R u7 Z1146 7),(R (R Z7742 u28 28) u92 92),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2550 121),Z4098,Z5582⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),Z5871,(R (R (R Z296 u69 69) u72 72) u86 86),(R (R (R Z296 u69 69) u72 72) u86 86)⟩,(R u100 Z1753 100),(R u121 Z2958 121),(R Z4865 u120 120)⟩,⟨⟨Z573,Z6328,Z573,Z573⟩,(R u7 Z1984 7),Z3352,Z5037⟩,⟨⟨(R u96 Z803 96),Z7032,(R u96 Z803 96),(R u96 Z803 96)⟩,(R u100 Z2282 100),Z3780,(R Z5306 u86 86)⟩,⟨Z1358,Z2623,Z4382,(R Z5756 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5795 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1498 u94 94),(R u100 (R u84 Z2708 84) 100),(R Z4662 u120 120)⟩,⟨⟨(R u65 Z415 65),Z6072,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u100 Z1859 100),(R u121 Z3055 121),(R Z4922 u86 86)⟩,⟨⟨Z641,Z6488,Z641,Z641⟩,(R u100 Z2057 100),Z3471,(R (R Z5213 u86 86) u107 107)⟩,⟨⟨(R u84 Z947 84),Z7288,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u111 Z2429 111),Z3861,Z5488⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5825 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1592,Z2826,Z4736⟩,⟨⟨(R u90 Z482 90),Z6172,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1905,(R u126 Z3195 126),(R Z4963 u120 120)⟩,⟨⟨(R Z701 u94 94),Z6672,(R Z701 u94 94),(R Z701 u94 94)⟩,(R (R Z2157 u46 46) u58 58),Z3642,(R (R Z5265 u86 86) u120 120)⟩,⟨⟨Z1049,(R (R Z7527 u28 28) u92 92),Z1049,Z1049⟩,(R u111 Z2489 111),Z3994,(R Z5553 u107 107)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5852,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u65 Z1703 65),Z2884,Z4811⟩,⟨⟨Z550,Z6268,Z550,Z550⟩,Z1955,(R u126 (R u96 Z3303 96) 126),Z5014⟩,⟨⟨(R u71 Z748 71),Z6879,(R u71 Z748 71),(R u71 Z748 71)⟩,Z2242,Z3733,(R Z5292 u86 86)⟩,⟨⟨(R u57 Z1248 57),(R (R Z7752 u28 28) u92 92),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2581 u54 54) u58 58),(R Z4194 u86 86),(R Z5723 u107 107)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5984,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1765,(R u121 Z2963 121),(R Z4870 u107 107)⟩,⟨⟨Z585,Z6368,Z585,Z585⟩,(R u7 Z1996 7),Z3382,Z5041⟩,⟨⟨(R u1 Z817 1),Z7078,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u100 Z2288 100),Z3806,(R (R Z5310 u86 86) u120 120)⟩,⟨Z1384,Z2660,(R Z4554 u107 107),(R Z5760 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16731 ok16731)
