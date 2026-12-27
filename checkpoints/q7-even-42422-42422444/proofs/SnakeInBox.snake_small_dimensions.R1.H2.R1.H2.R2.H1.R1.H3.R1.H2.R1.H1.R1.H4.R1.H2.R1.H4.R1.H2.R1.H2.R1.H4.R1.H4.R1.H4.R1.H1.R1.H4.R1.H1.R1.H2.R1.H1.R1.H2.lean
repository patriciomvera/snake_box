import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s16855 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1035947768177016922) (lf 155653) (lf 155653)) (lf 12685107381) (lf 61029942616103) (lf 963880281621315656)) (node (node (lf 5435957257) (lf 138001057775642) (lf 5435957257) (lf 5435957257)) (lf 127008023044291) (lf 1728691) (lf 819749694476828716)) (node (node (lf 2617548835) (lf 138001997414462) (lf 2617548835) (lf 2617548835)) (lf 8707854109071898083468) (lf 3195149) (lf 100062672191542)) (node (node (lf 3288719403) (lf 96760244731930) (lf 3288719403) (lf 3288719403)) (lf 12691792317210438565960) (lf 3359067) (lf 1080981565829988416))) (node (node (node (lf 2483101701) (lf 131949851967594) (lf 2483101701) (lf 2483101701)) (lf 4362592305) (lf 61030076604459) (lf 1008926173499752538)) (node (node (lf 99516339658901) (lf 138001997414432) (lf 99516339658901) (lf 99516339658901)) (lf 57729796874309) (lf 16577650871) (lf 9150611975841031946284)) (node (node (lf 12148121765) (lf 138002266046538) (lf 12148121765) (lf 12148121765)) (lf 123709085556937) (lf 3178785) (lf 100064014712886)) (node (node (lf 16174686381) (lf 7453313359374526644262) (lf 16174686381) (lf 16174686381)) (lf 14832804045) (lf 3391851) (lf 126450951569472))) (node (node (node (lf 73735) (lf 1130534357481406472) (lf 73735) (lf 73735)) (lf 14161633475) (lf 69826438324327) (lf 6715425576528734748700)) (node (node (lf 1499289) (lf 1130504672680280102) (lf 1499289) (lf 1499289)) (lf 110514207752328) (lf 2056381) (lf 963869282075672628)) (node (node (lf 12416589991) (lf 891787498916200456) (lf 12416589991) (lf 12416589991)) (lf 14698602707) (lf 3522869) (lf 8265123232001670463546)) (node (node (lf 1387139475112869908) (lf 828759095439196208) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 6510338081) (lf 3539321) (lf 9150548940839411433544))) (node (node (node (lf 42334217805837) (lf 137998641610772) (lf 42334217805837) (lf 42334217805837)) (lf 125907571875973) (lf 811059) (lf 9150503880653881835548)) (node (node (lf 1286173) (lf 138000118513706) (lf 1286173) (lf 1286173)) (lf 42336231399437) (lf 991297) (lf 1035926877456089140)) (node (node (lf 12483657899) (lf 828739304229896204) (lf 12483657899) (lf 12483657899)) (lf 9003002017000365523092) (lf 3457357) (lf 1080973869248479296)) (node (lf 66524816023607) (lf 1035953273856082082) (lf 100065759199286) (lf 963886876946251860)))) (node (node (node (node (lf 548883) (lf 1117012562812010586) (lf 548883) (lf 548883)) (lf 12685058205) (lf 131407143526599) (lf 954875281389813836)) (node (node (lf 1812111379) (lf 138002265882650) (lf 1812111379) (lf 1812111379)) (lf 126458200121538) (lf 2007253) (lf 7379535393577343860780)) (node (node (lf 12013838499) (lf 16845176894) (lf 12013838499) (lf 12013838499)) (lf 7449747535) (lf 3162383) (lf 9150485880549023481910)) (node (node (lf 3154468903) (lf 891813885987192858) (lf 3154468903) (lf 3154468903)) (lf 1558297154224275530) (lf 3211615) (lf 119853881704512))) (node (node (node (lf 4630618117) (lf 137997836304392) (lf 4630618117) (lf 4630618117)) (lf 4362477601) (lf 16175177957) (lf 1035951069798908000)) (node (node (lf 117110136316053) (lf 16845176864) (lf 117110136316053) (lf 117110136316053)) (lf 57729259970569) (lf 8120901689) (lf 7527091336166825705524)) (node (node (lf 15369412773) (lf 138002668781648) (lf 15369412773) (lf 15369412773)) (lf 123159329734856) (lf 3162407) (lf 918836583665762362)) (node (node (lf 3959857203) (lf 828753597881057318) (lf 3959857203) (lf 3959857203)) (lf 69825498701915) (lf 3285391) (lf 131948912394304))) (node (node (node (lf 1188959098322862084) (lf 1130493675819008012) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 46734412161093) (lf 1966319) (lf 9150404801462079504412)) (node (node (lf 1761463) (lf 1130514568285077542) (lf 1761463) (lf 1761463)) (lf 58829979623499) (lf 1941693) (lf 98963160563764)) (node (node (lf 11879620745) (lf 6789068428839538032652) (lf 11879620745) (lf 11879620745)) (lf 14698569875) (lf 3547567) (lf 1008908579568877626)) (node (node (lf 9002857885867424759972) (lf 107759119401022) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15101296848) (lf 3383707) (lf 9150593976835685220424))) (node (node (node (lf 94568470126724) (lf 1130500273425743892) (lf 94568470126724) (lf 94568470126724)) (lf 7822338331541218279556) (lf 2056437) (lf 9150539909450900865052)) (node (node (lf 18143888187405) (lf 138000520953904) (lf 18143888187405) (lf 18143888187405)) (lf 114912724082885) (lf 3187075) (lf 1116991672091082804)) (node (node (lf 26941055131685) (lf 909804097522712588) (lf 26941055131685) (lf 26941055131685)) (lf 14430134471) (lf 3260753) (lf 1080976068271767616)) (node (lf 136901614297269) (lf 1603338648727339076) (lf 102264782962746) (lf 9150621005030519259220)))) (node (node (node (node (lf 1597573) (lf 1080987064327864416) (lf 1597573) (lf 1597573)) (lf 69823350956091) (lf 1108012517094375590) (lf 963886878691082324)) (node (node (lf 1220629) (lf 16845176858) (lf 1220629) (lf 1220629)) (lf 57729259987013) (lf 7986798679) (lf 963864884029161516)) (node (node (lf 15235113123) (lf 1130534361507938372) (lf 15235113123) (lf 15235113123)) (lf 6375989319) (lf 3293455) (lf 9150548930943806783542)) (node (node (lf 7449468967) (lf 891813885987192864) (lf 7449468967) (lf 7449468967)) (lf 137453719216330) (lf 3375461) (lf 123152416636992))) (node (node (node (lf 11074084997) (lf 1130500272620437512) (lf 11074084997) (lf 11074084997)) (lf 5033746499) (lf 15906676909) (lf 125354527146084)) (node (node (lf 6641530511650192507012) (lf 137999715647524) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 57730333745161) (lf 136905708437688) (lf 8855256909476329340980)) (node (node (lf 10846928735012479320070) (lf 7453151213295266594824) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1728595) (lf 3178801) (lf 102261695447098)) (node (node (lf 12148170915) (lf 1071947978162028582) (lf 12148170915) (lf 12148170915)) (lf 12913153249393756520526) (lf 3391859) (lf 131949851967552))) (node (node (node (lf 1188989885118226438) (lf 137998105034764) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 97926090784102505085681668) (lf 62129856716849) (lf 9150422815860589019164)) (node (node (lf 12416393353) (lf 1130534359494672422) (lf 12416393353) (lf 12416393353)) (lf 119860459299010) (lf 8523735103) (lf 8265042163909842763828)) (node (node (lf 101166882259080) (lf 76969974906892) (lf 101166882259080) (lf 101166882259080)) (lf 1531272257522515988) (lf 3162439) (lf 1035930177333149754)) (node (node (lf 9002857885867424645268) (lf 891820485338775620) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6913040483) (lf 1116978479696379932) (lf 1117002667207360584))) (node (node (node (lf 918828892453707908) (lf 1130517865612050452) (lf 918828892453707908) (lf 918828892453707908)) (lf 8412670172896167501956) (lf 2023651) (lf 9150566931048665137180)) (node (node (lf 990895282651824268) (lf 138000521216048) (lf 990895282651824268) (lf 990895282651824268)) (lf 130306155323589) (lf 3350935) (lf 9150422830154240180278)) (node (node (lf 97318390292621) (lf 747678904554356756) (lf 97318390292621) (lf 97318390292621)) (lf 66526426882133) (lf 3424597) (lf 1008922871206674496)) (node (lf 16711622837) (lf 125909316706469) (lf 119856968712256) (lf 9150566962934502342742)))) (node (node (node (node (lf 106663500726404) (lf 1117018060370149476) (lf 106663500726404) (lf 106663500726404)) (lf 11732696719620923932718) (lf 57731273498697) (lf 981902376712224854)) (node (node (lf 99516071190675) (lf 138000118136864) (lf 99516071190675) (lf 99516071190675)) (lf 57730333745223) (lf 16712130775) (lf 8412670155297269645356)) (node (node (lf 12148056227) (lf 138001997692998) (lf 12148056227) (lf 12148056227)) (lf 101553310987325458780586000) (lf 3227925) (lf 1008906380545622070)) (node (node (lf 11215908654132681342992) (lf 6789167522324991524902) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14832853149) (lf 3506533) (lf 125351439925312))) (node (node (node (lf 13221601413) (lf 1130514566271811592) (lf 13221601413) (lf 13221601413)) (lf 15235326147) (lf 69826572574827) (lf 136349643423864)) (node (node (lf 7822230220957683957892) (lf 1130534359360454692) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 114912455614601) (lf 2056411) (lf 9150422829054728552500)) (node (node (lf 126456052375714) (lf 74773770518536) (lf 126456052375714) (lf 126456052375714)) (lf 14430150867) (lf 3391797) (lf 9150485882748046737466)) (node (node (lf 12550824083) (lf 882798990016888874) (lf 12550824083) (lf 12550824083)) (lf 1843297) (lf 3375481) (lf 8265096218100487585864))) (node (node (node (lf 221195) (lf 1130517865075179532) (lf 221195) (lf 221195)) (lf 125908377182403) (lf 132507124990160) (lf 1080949679992602652)) (node (node (lf 10404224881745549475850) (lf 1130511270018580522) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 14631395522) (lf 1040481) (lf 9150548929844295155764)) (node (node (lf 90067113590792198824411146) (lf 76969974956044) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 121510330671253) (lf 3457353) (lf 1116994970625966138)) (node (node (lf 1107986675685277862) (lf 1071965570348073030) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 15369789635) (lf 98966247571508) (lf 1117004865827848268))) (node (node (node (lf 3288473613) (lf 137999715434522) (lf 3288473613) (lf 3288473613)) (lf 98531217785703672605851654) (lf 2056403) (lf 1035913684658733084)) (node (node (lf 1297089471455658000) (lf 1130514569493037112) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 8707854109071898132676) (lf 3260681) (lf 954863182198341686)) (node (node (lf 8707709976289488486564) (lf 6789149498030877360148) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 53332287332425) (lf 3178841) (lf 1117009263874179136)) (node (lf 1414164371814629402) (lf 9003074083391570215076) (lf 131951596798016) (lf 9150621006130030886998))))) (node (node (node (node (node (lf 286725) (lf 1035947769519194202) (lf 286725) (lf 286725)) (lf 12685107373) (lf 57731273252903) (lf 1008916277895102536)) (node (node (lf 3288604689) (lf 16844832794) (lf 3288604689) (lf 3288604689)) (lf 117661167575234) (lf 9224480056518695862450) (lf 819749697295401004)) (node (node (lf 2885984291) (lf 138002265882686) (lf 2885984291) (lf 2885984291)) (lf 5436465227) (lf 3244301) (lf 1080963973643763766)) (node (node (lf 3288719399) (lf 101158828113946) (lf 3288719399) (lf 3288719399)) (lf 12691900407449987481672) (lf 3440987) (lf 1117010363385823296))) (node (node (node (lf 4630585349) (lf 136347898544234) (lf 4630585349) (lf 4630585349)) (lf 4362592289) (lf 1630363545429098570) (lf 1117012564556841050)) (node (node (lf 117108525703317) (lf 138002265882656) (lf 117108525703317) (lf 117108525703317)) (lf 44535120437257) (lf 2039929) (lf 1080958476085968940)) (node (node (lf 11611185285) (lf 138002266128458) (lf 11611185285) (lf 11611185285)) (lf 132505178579145) (lf 3211553) (lf 9150666024534118629430)) (node (node (lf 16107577516) (lf 7674674288259443916838) (lf 16107577516) (lf 16107577516)) (lf 14832803997) (lf 3441003) (lf 1080990361923141696))) (node (node (node (lf 319495) (lf 1130484879725854732) (lf 319495) (lf 319495)) (lf 15235375299) (lf 69826438324303) (lf 9150395794262824747036)) (node (node (lf 1761433) (lf 137999849865254) (lf 1761433) (lf 1761433)) (lf 114362699792520) (lf 2007261) (lf 981883680853590068)) (node (node (lf 11879637129) (lf 891787499989942280) (lf 11879637129) (lf 11879637129)) (lf 14430134467) (lf 3359035) (lf 8412697184591615311930)) (node (node (lf 1387137825643986964) (lf 909828284765159480) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 53332287299617) (lf 3187075) (lf 963880279876485192))) (node (node (node (lf 80999653353768227677749252) (lf 137998641659924) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 125908377247941) (lf 679987) (lf 918820094346887196)) (node (node (lf 18143888236565) (lf 138000118562858) (lf 18143888236565) (lf 18143888236565)) (lf 44535388872717) (lf 925793) (lf 1116991671688314932)) (node (node (lf 102266125508770) (lf 882782497342472204) (lf 102266125508770) (lf 102266125508770)) (lf 1098999269653250196) (lf 3490125) (lf 1117002666804314176)) (node (lf 66524816023605) (lf 1876069) (lf 100065759707190) (lf 9150593983432754987092)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026943868799320160) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12684992669) (lf 135805726941383) (lf 1008918476918358092)) (node (node (lf 1220755) (lf 138002668584986) (lf 1220755) (lf 1220755)) (lf 1646665) (lf 2007221) (lf 8043618180232095678508)) (node (node (lf 15235063971) (lf 138004682096702) (lf 15235063971) (lf 15235063971)) (lf 5302214727) (lf 3211535) (lf 9150503894947532996662)) (node (node (lf 4228243499) (lf 909828284765110298) (lf 4228243499) (lf 4228243499)) (lf 1558295504352788506) (lf 3277151) (lf 1117012562409111616))) (node (node (node (lf 4630683653) (lf 137997836353544) (lf 4630683653) (lf 4630683653)) (lf 1597507) (lf 16175177933) (lf 1117015863091724384)) (node (node (lf 99516339626117) (lf 138004682096672) (lf 99516339626117) (lf 99516339626117)) (lf 57730333810761) (lf 66527500640313) (lf 7822239241346715402292)) (node (node (lf 15369281669) (lf 1130534362313244752) (lf 15369281669) (lf 15369281669)) (lf 131955422757064) (lf 3227943) (lf 981886979388473402)) (node (node (lf 3959873587) (lf 8781478932684030279718) (lf 3959873587) (lf 3959873587)) (lf 69825498701911) (lf 3309935) (lf 136347495776320))) (node (node (node (lf 9740205138888510980100) (lf 1130494775330652172) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 55530505183301) (lf 1958118) (lf 819740902544556060)) (node (node (lf 117659959230610) (lf 1130517866820010022) (lf 117659959230610) (lf 117659959230610)) (lf 58829979639883) (lf 1810621) (lf 1080962874132135988)) (node (node (lf 12416491657) (lf 666609714825691148) (lf 12416491657) (lf 12416491657)) (lf 1744981) (lf 3178821) (lf 1026922976736215098)) (node (node (lf 9002857885867424759956) (lf 108858631045182) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1843408) (lf 7114063883) (lf 1008916276150272072))) (node (node (node (lf 112160656171140) (lf 137998641905684) (lf 112160656171140) (lf 112160656171140)) (lf 8412634141899923931268) (lf 2007267) (lf 8265105201110486532124)) (node (node (lf 121506572181645) (lf 1130511270421233712) (lf 121506572181645) (lf 121506572181645)) (lf 114912724082829) (lf 3195139) (lf 7527109351664846848054)) (node (node (lf 26941055131661) (lf 747678904554307604) (lf 26941055131661) (lf 26941055131661)) (lf 135254360342726) (lf 3342673) (lf 1117004865827602496)) (node (lf 12416639129) (lf 1603338648727339044) (lf 109961363914816) (lf 1117009263874359380)))) (node (node (node (node (lf 1335443) (lf 1117015861346893920) (lf 1335443) (lf 1335443)) (lf 69823350956087) (lf 9076870067985174806694) (lf 1008922874964869204)) (node (node (lf 46732801187861) (lf 138004682096666) (lf 46732801187861) (lf 46732801187861)) (lf 40136939708425) (lf 7986798647) (lf 94565114052652)) (node (node (lf 1351717) (lf 1130514570432561222) (lf 1351717) (lf 1351717)) (lf 7449731143) (lf 3326223) (lf 8265123229802647207990)) (node (node (lf 7449600047) (lf 101162049536032) (lf 7449600047) (lf 7449600047)) (lf 15101305051) (lf 3391845) (lf 1080987063388209216))) (node (node (node (lf 13221568645) (lf 137997836599304) (lf 13221568645) (lf 13221568645)) (lf 13356277955) (lf 15906480301) (lf 126454038773862)) (node (node (lf 7822122132367603810436) (lf 1130512369127571492) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 99135754527527676485877828) (lf 136905708437688) (lf 819754096684089396)) (node (node (lf 10847144907794593103878) (lf 6789149491433807593480) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 5839167571) (lf 3244337) (lf 1080966172667019322)) (node (node (lf 12148170899) (lf 7453313361573549899818) (lf 12148170899) (lf 12148170899)) (lf 12913288357932669026382) (lf 3424627) (lf 136347898544192))) (node (node (node (lf 13490135177) (lf 1130511268005314572) (lf 13490135177) (lf 13490135177)) (lf 117111478853827) (lf 62129454063665) (lf 963856087936139292)) (node (node (lf 101165338624136) (lf 1130500274902138922) (lf 101165338624136) (lf 101165338624136)) (lf 13691871426) (lf 69826438225983) (lf 9150485879449511854132)) (node (node (lf 1400875) (lf 747674506507845644) (lf 1400875) (lf 1400875)) (lf 1531270608053633044) (lf 3211591) (lf 1080966172667363386)) (node (node (lf 1499191) (lf 107759119564868) (lf 1499191) (lf 1499191)) (lf 7181475939) (lf 94568201060396) (lf 9150539935839179931724))) (node (node (node (lf 9961593105863934033926) (lf 137998642167828) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 1630279) (lf 2023635) (lf 981870489130188828)) (node (node (lf 990895282651824268) (lf 138000521297968) (lf 990895282651824268) (lf 990895282651824268)) (lf 114912724033677) (lf 3178761) (lf 837769594705231926)) (node (node (lf 95119232770189) (lf 792714901499150356) (lf 95119232770189) (lf 95119232770189)) (lf 53332287348809) (lf 3473749) (lf 1026937269984591936)) (node (lf 136901614280857) (lf 1099008066820260036) (lf 123155503644736) (lf 9150593984532266614870)))) (node (node (node (node (lf 1089541) (lf 1117019159479009382) (lf 1089541) (lf 1089541)) (lf 35738356228145) (lf 66527500755017) (lf 1008923974476496982)) (node (node (lf 117108257235091) (lf 138000520839200) (lf 117108257235091) (lf 117108257235091)) (lf 48933166964745) (lf 16712130743) (lf 9150539918246993887276)) (node (node (lf 15369281699) (lf 1130534361642156102) (lf 15369281699) (lf 15369281699)) (lf 101553901283135817486237712) (lf 3162395) (lf 1026920779055136822)) (node (node (lf 11216124826914795126800) (lf 6789194543922755797030) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 15101305045) (lf 3539301) (lf 1080989262411497536))) (node (node (node (lf 11074183301) (lf 1130517864806744072) (lf 11074183301) (lf 11074183301)) (lf 13624729795) (lf 62129856929871) (lf 7379472334386467536924)) (node (node (lf 7822230220957885309060) (lf 1130496976098770982) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 114912455598217) (lf 2056379) (lf 900818886352961588)) (node (node (lf 11879637157) (lf 7305793433487435923464) (lf 11879637157) (lf 11879637157)) (lf 14698586323) (lf 3424565) (lf 8412670162993851039802)) (node (node (lf 6863008549520194945170) (lf 93464394448938) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 53332690018385) (lf 3408249) (lf 9150539933640156676168))) (node (node (node (lf 352267) (lf 137998105296908) (lf 352267) (lf 352267)) (lf 117111747322053) (lf 132507124990128) (lf 1116978477548437532)) (node (node (lf 10404368996933625331722) (lf 1130512369530224682) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 1679437) (lf 1040449) (lf 9150566944242804670516)) (node (node (lf 90068884532267570048622602) (lf 6789149493632830849036) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 1098999269653364932) (lf 3195211) (lf 954873077803057216)) (node (node (lf 1515577) (lf 130849266532446) (lf 1515577) (lf 1515577)) (lf 15369789603) (lf 1116991673835913268) (lf 1117004866230616140))) (node (node (node (lf 5435957261) (lf 137999849668634) (lf 5435957261) (lf 5435957261)) (lf 118210990497987) (lf 2056371) (lf 1116978477548781596)) (node (node (lf 10625756967207516209168) (lf 138001058086968) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 8117504253868195217548) (lf 3293449) (lf 963870381587300406)) (node (node (lf 8707655931444491223180) (lf 6789194534027151147028) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 66526963769429) (lf 3211609) (lf 116556688949312)) (node (lf 137451571470506) (lf 1099008066820014244) (lf 136349643374656) (lf 1117010363788755030))))) (node (node (node (node (node (lf 548869) (lf 119855224012890) (lf 548869) (lf 548869)) (lf 12685107357) (lf 61029808136231) (lf 1117002668952191048)) (node (node (lf 5436088337) (lf 138001863180314) (lf 5436088337) (lf 5436088337)) (lf 126457260597442) (lf 2040053) (lf 819749698637578284)) (node (node (lf 2886000675) (lf 138002668585022) (lf 2886000675) (lf 2886000675)) (lf 5436465223) (lf 3293453) (lf 1116992771199598646)) (node (node (lf 4228259887) (lf 4161011738) (lf 4228259887) (lf 4228259887)) (lf 1794139) (lf 3473755) (lf 117656200593472))) (node (node (node (lf 1409392645) (lf 1117024657439916144) (lf 1409392645) (lf 1409392645)) (lf 35737953509409) (lf 1630363545429098538) (lf 119856969007194)) (node (node (lf 99516071190661) (lf 138002668584992) (lf 99516071190661) (lf 99516071190661)) (lf 57730333745221) (lf 8121032793) (lf 94566456573996)) (node (node (lf 15369347237) (lf 1130534361910591562) (lf 15369347237) (lf 15369347237)) (lf 132506252353741) (lf 3244321) (lf 1116992771602710582)) (node (node (lf 1466419) (lf 828753596807315494) (lf 1466419) (lf 1466419)) (lf 14832738461) (lf 3457387) (lf 1117019159478976576))) (node (node (node (lf 581639) (lf 137998104739852) (lf 581639) (lf 581639)) (lf 8338874188302428700867) (lf 110621361578709332299202606) (lf 6863008536317934354460)) (node (node (lf 14429905049) (lf 1130511269750145062) (lf 14429905049) (lf 14429905049)) (lf 114362699776136) (lf 2007229) (lf 1008905279020466228)) (node (node (lf 12416508041) (lf 74773770731528) (lf 12416508041) (lf 12416508041)) (lf 14430134419) (lf 3277119) (lf 981886980462428218)) (node (node (lf 1387139475112755220) (lf 891820483057057854) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 15101296848) (lf 3219847) (lf 8265123239698251857992))) (node (node (node (lf 81000833945388945089052676) (lf 1130493676355878932) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 125908377182341) (lf 1666396739890462770) (lf 7896161312436369653788)) (node (node (lf 18143888236557) (lf 138000118644778) (lf 18143888236557) (lf 18143888236557)) (lf 1495239061920104516) (lf 925761) (lf 98964503085108)) (node (node (lf 12483649698) (lf 7453367388276404027404) (lf 12483649698) (lf 12483649698)) (lf 1761367) (lf 3178833) (lf 109959619084352)) (node (lf 12416639157) (lf 57731139264581) (lf 102264782454842) (lf 1008922873220038740)))) (node (node (node (node (lf 1204357) (lf 123153758896224) (lf 1204357) (lf 1204357)) (lf 851282596235411612) (lf 131407143297191) (lf 1117004867975446604)) (node (node (lf 12013707411) (lf 16845045786) (lf 12013707411) (lf 12013707411)) (lf 44535120453701) (lf 8121147447) (lf 837764095804915756)) (node (node (lf 11476983971) (lf 1130512371275055172) (lf 11476983971) (lf 11476983971)) (lf 6375989323) (lf 3244303) (lf 918834387998048310)) (node (node (lf 7449468971) (lf 101162049536026) (lf 7449468971) (lf 7449468971)) (lf 1126020867820241098) (lf 3318163) (lf 119855223881792))) (node (node (node (lf 9463472261) (lf 1130494775062216712) (lf 9463472261) (lf 9463472261)) (lf 4765294659) (lf 16175177901) (lf 123155503890528)) (node (node (lf 117110136348821) (lf 1130496975964553252) (lf 117110136348821) (lf 117110136348821)) (lf 48933703852041) (lf 13872496543862660726840) (lf 7896026217641687826484)) (node (node (lf 125906229436549) (lf 138004682096734) (lf 125906229436549) (lf 125906229436549)) (lf 131956429430988) (lf 3309863) (lf 1008908577555349562)) (node (node (lf 12282405043) (lf 891803991993270310) (lf 12282405043) (lf 12282405043)) (lf 69825364451415) (lf 3482023) (lf 8456585280))) (node (node (node (lf 9740205138888510980100) (lf 1130496974353940492) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 55531042054213) (lf 1974385) (lf 8043618171436002656284)) (node (node (lf 10268876937) (lf 137999850127398) (lf 10268876937) (lf 10268876937)) (lf 99740291233317385855918090) (lf 1126034063100707004) (lf 1116991671687970868)) (node (node (lf 12416589961) (lf 747674506507796492) (lf 12416589961) (lf 12416589961)) (lf 48933972254741) (lf 3227973) (lf 9150611983537613340730)) (node (node (lf 9002839869819446395028) (lf 111056580591678) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15101296848) (lf 8456241163) (lf 9150611991234194735176))) (node (node (node (lf 112161729912964) (lf 1130511268542185492) (lf 112161729912964) (lf 112161729912964)) (lf 8412670170696942895236) (lf 2007219) (lf 9150548916650155622428)) (node (node (lf 120958896808084) (lf 1130512369932877872) (lf 120958896808084) (lf 120958896808084)) (lf 130305886871749) (lf 3252619) (lf 8043618185729653817398)) (node (node (lf 24741897609229) (lf 828743699054936084) (lf 24741897609229) (lf 24741897609229)) (lf 53332287348821) (lf 3375445) (lf 112158642372672)) (node (lf 16711622839) (lf 1603336999258325028) (lf 116558433779776) (lf 1080980467258097748)))) (node (node (node (node (lf 1597587) (lf 1117018059967381604) (lf 1597587) (lf 1597587)) (lf 69823216705591) (lf 62129454243941) (lf 1117009266021957716)) (node (node (lf 10182981046450943836164) (lf 137999715434528) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 48933703852103) (lf 7986667575) (lf 1116987273641459756)) (node (node (lf 55528894341157) (lf 1130517868967493702) (lf 55528894341157) (lf 55528894341157)) (lf 7449862223) (lf 3178773) (lf 9150566945342316298294)) (node (node (lf 1450033) (lf 107758045659168) (lf 1450033) (lf 1450033)) (lf 14832853205) (lf 3424613) (lf 1117015860944044096))) (node (node (node (lf 10000375941) (lf 1130511267736879112) (lf 10000375941) (lf 10000375941)) (lf 13624713411) (lf 1957999) (lf 136349643374698)) (node (node (lf 7822230220957885309074) (lf 137999715909668) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 114912455614661) (lf 136905708437688) (lf 837768491032854580)) (node (node (lf 10847144912193109417990) (lf 882780298319216648) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 6107603027) (lf 3309873) (lf 1116994970222854202)) (node (node (lf 12282388627) (lf 828755795830571050) (lf 12282388627) (lf 12282388627)) (lf 12913288357932668993614) (lf 3506547) (lf 9150503904843137646664))) (node (node (node (lf 109961364447364) (lf 1130512367516958732) (lf 109961364447364) (lf 109961364447364)) (lf 125907571876035) (lf 132507192107217) (lf 981870486714056732)) (node (node (lf 50029725442067) (lf 1130504672948715562) (lf 50029725442067) (lf 50029725442067)) (lf 14631403723) (lf 1040505) (lf 9150503893848021368884)) (node (node (lf 32438747504683) (lf 792710503452639244) (lf 32438747504683) (lf 32438747504683)) (lf 1531272257522401300) (lf 3227975) (lf 1116994970223198266)) (node (node (lf 34638441930791) (lf 108858631192646) (lf 34638441930791) (lf 34638441930791)) (lf 7181492323) (lf 1116987275789402156) (lf 1008918475173527628))) (node (node (node (lf 1140957193) (lf 1130534358286712852) (lf 1140957193) (lf 1140957193)) (lf 56630687899719) (lf 2023603) (lf 9150593952646429409308)) (node (node (lf 53330676293661) (lf 1130534360165761072) (lf 53330676293661) (lf 53330676293661)) (lf 121510062301325) (lf 3211529) (lf 900819985864589366)) (node (node (lf 97318390243469) (lf 828743699054985236) (lf 97318390243469) (lf 97318390243469)) (lf 66526963769431) (lf 3490133) (lf 1035944469373550656)) (node (lf 16711622809) (lf 1099008066820260004) (lf 125354526933056) (lf 1008923972731666518)))) (node (node (node (node (lf 872488965) (lf 126452293779558) (lf 872488965) (lf 872488965)) (lf 35738356228129) (lf 66528037642341) (lf 1117010365533585494)) (node (node (lf 99516339626131) (lf 16844832800) (lf 99516339626131) (lf 99516339626131)) (lf 57729259986953) (lf 16577781975) (lf 954857687458938924)) (node (node (lf 125905692565667) (lf 1130517869235929162) (lf 125905692565667) (lf 125905692565667)) (lf 101553901350691461298487312) (lf 3195163) (lf 9150620988537844842550)) (node (node (lf 91882494649641645491191824) (lf 7231952430489609371686) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 15101305037) (lf 3457383) (lf 1117018059967332416))) (node (node (node (lf 13221666949) (lf 137997836861448) (lf 13221666949) (lf 13221666949)) (lf 14161600707) (lf 69826572574823) (lf 8855211860285916020764)) (node (node (lf 12282175635) (lf 1130500274633703462) (lf 12282175635) (lf 12282175635)) (lf 114362699792580) (lf 2056429) (lf 918833285130879028)) (node (node (lf 12416508069) (lf 882780299661443080) (lf 12416508069) (lf 12416508069)) (lf 14295916739) (lf 3473717) (lf 9150539925943575281722)) (node (node (lf 1482805) (lf 7453367404769078444074) (lf 1482805) (lf 1482805)) (lf 53332690018337) (lf 3449251) (lf 954873080621727816))) (node (node (node (lf 614411) (lf 137998105378828) (lf 614411) (lf 614411)) (lf 125908377215173) (lf 132506990543024) (lf 85770363207708)) (node (node (lf 10404369013426366930954) (lf 1130514568553513002) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 44535388921925) (lf 991345) (lf 1008905281033994292)) (node (node (lf 90068884532267569981440010) (lf 7305676342096147333132) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1098999269653364884) (lf 3375437) (lf 963880277192015936)) (node (lf 35737953558581) (lf 15504007363) (lf 98966248079412) (lf 8265105231896812109908))) (node (node (node (lf 2214731785) (lf 138000118136858) (lf 2214731785) (lf 2214731785)) (lf 127007083520195) (lf 1859795) (lf 85770363551772)) (node (node (lf 1297089473536073744) (lf 1130534360702631992) (lf 1297089473536073744) (lf 1297089473536073744)) (lf 8707800064226900869260) (lf 3326217) (lf 981884780365217846)) (node (node (lf 8707709976289488486540) (lf 828743702276407316) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 66526426865737) (lf 3227993) (lf 1008923970718318656)) (node (lf 1126003273486450858) (lf 1892455) (lf 10201579584) (lf 9150593986731289870426))))) (node (node (node (node (node (lf 286739) (lf 1080983765792981082) (lf 286739) (lf 286739)) (lf 12685058221) (lf 108203214782563847118798918) (lf 109961364357192)) (node (node (lf 5436219409) (lf 138001997414426) (lf 5436219409) (lf 5436219409)) (lf 126458200129735) (lf 2007269) (lf 837764092986343468)) (node (node (lf 11476967587) (lf 16845094974) (lf 11476967587) (lf 11476967587)) (lf 6376005711) (lf 3326221) (lf 100064014368822)) (node (node (lf 7449485359) (lf 828753594659684378) (lf 7449485359) (lf 7449485359)) (lf 52232909840411) (lf 3162463) (lf 1008926169741606976))) (node (node (node (lf 2483134469) (lf 1130480481410842632) (lf 2483134469) (lf 2483134469)) (lf 4362543137) (lf 1630361895557480490) (lf 1026943870544150624)) (node (node (lf 117108257235077) (lf 16845094944) (lf 117108257235077) (lf 117108257235077)) (lf 48933166948361) (lf 8121032761) (lf 1116987274044571692)) (node (node (lf 12148056197) (lf 138002668699728) (lf 12148056197) (lf 12148056197)) (lf 132506252353737) (lf 3277089) (lf 900822184887844922)) (node (node (lf 3691421747) (lf 828753597209968678) (lf 3691421747) (lf 3691421747)) (lf 53332690034775) (lf 3506539) (lf 126452293746752))) (node (node (node (lf 1122313) (lf 137998104789004) (lf 1122313) (lf 1122313)) (lf 1613893) (lf 16108085478) (lf 819740898383806492)) (node (node (lf 1761427) (lf 1130512369261789222) (lf 1761427) (lf 1761427)) (lf 1663051) (lf 1941725) (lf 1026919677798383668)) (node (node (lf 12416589989) (lf 6124985642184786214924) (lf 12416589989) (lf 12416589989)) (lf 14698569923) (lf 3350935) (lf 981886981804605498)) (node (node (lf 99517816152213) (lf 107758045659198) (lf 99517816152213) (lf 99517816152213)) (lf 1843420) (lf 3416479) (lf 9150566955237920948296))) (node (node (node (lf 81000834017446539126980612) (lf 1130496974890811412) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 8412670172896167502018) (lf 2023669) (lf 8265096193911231774748)) (node (node (lf 15944730714125) (lf 1130534359763107882) (lf 15944730714125) (lf 15944730714125)) (lf 1495237412451287052) (lf 794689) (lf 9150666023434607001652)) (node (node (lf 1417261) (lf 882782498684698636) (lf 1417261) (lf 1417261)) (lf 52232775721031) (lf 3244369) (lf 1008918473160097856)) (node (lf 101717107974297) (lf 57731139018789) (lf 1116994972370796602) (lf 9150611997831264501844)))) (node (node (node (node (lf 1335429) (lf 9150666047623862812768) (lf 1335429) (lf 1335429)) (lf 35738356244535) (lf 1108016365720846502) (lf 112160387612748)) (node (node (lf 14161191059) (lf 16845094938) (lf 14161191059) (lf 14161191059)) (lf 48933166964805) (lf 8523800663) (lf 954857684640202796)) (node (node (lf 12013887651) (lf 138001863393348) (lf 12013887651) (lf 12013887651)) (lf 7449731147) (lf 3260687) (lf 9150539923744552026166)) (node (node (lf 4228243495) (lf 828753594659684384) (lf 4228243495) (lf 4228243495)) (lf 137453719216338) (lf 3514795) (lf 1026943867054456896))) (node (node (node (lf 10000343173) (lf 1130496974085505032) (lf 10000343173) (lf 10000343173)) (lf 5033730115) (lf 15906676941) (lf 1117018062114979940)) (node (node (lf 117110136283269) (lf 1130500274499485732) (lf 117110136283269) (lf 117110136283269)) (lf 57729796874249) (lf 16712122612) (lf 8043600170231632674868)) (node (node (lf 8412526040113556504708) (lf 138004682096744) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 131956429430984) (lf 3195179) (lf 1026922976333267002)) (node (node (lf 12550840499) (lf 91266445197350) (lf 12550840499) (lf 12550840499)) (lf 69825364451407) (lf 3359091) (lf 1117024657037197376))) (node (node (node (lf 1188989884648439812) (lf 1130500272888872972) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 55531042086981) (lf 62129856913457) (lf 837755299711893532)) (node (node (lf 12416393365) (lf 137999850209318) (lf 12416393365) (lf 12416393365)) (lf 99740291233317385788735498) (lf 8523735135) (lf 98964502741044)) (node (node (lf 101166211170440) (lf 828739301008424972) (lf 101166211170440) (lf 101166211170440)) (lf 1531272257522516036) (lf 3342661) (lf 1026922978078392378)) (node (node (lf 9002857884217955877012) (lf 891820484265033796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1859683) (lf 1008916274136809479) (lf 1080973870188331080))) (node (node (node (lf 112161730035853) (lf 1130512368053829652) (lf 112161730035853) (lf 112161730035853)) (lf 8412670172895966150788) (lf 2056439) (lf 8486484144393913319452)) (node (node (lf 120958896808076) (lf 1130514568956166192) (lf 120958896808076) (lf 120958896808076)) (lf 112713566560397) (lf 3318163) (lf 837769593363054646)) (node (node (lf 97318390292645) (lf 81368021418004) (lf 97318390292645) (lf 97318390292645)) (lf 48934106603593) (lf 3391829) (lf 963886874261880896)) (node (lf 12416622745) (lf 1603338648727093284) (lf 117657945423936) (lf 1117009264277127252)))) (node (node (node (node (lf 1597603) (lf 125352782151780) (lf 1597603) (lf 1597603)) (lf 11732417495893935570990) (lf 66527500755045) (lf 116558434123860)) (node (node (lf 86321931657363) (lf 137999849668640) (lf 86321931657363) (lf 86321931657363)) (lf 44535120453641) (lf 16712130791) (lf 94566456229932)) (node (node (lf 11611185315) (lf 138001997611078) (lf 11611185315) (lf 11611185315)) (lf 1712209) (lf 3195157) (lf 981884782781349942)) (node (node (lf 62126769446957) (lf 6789149506826970382372) (lf 62126769446957) (lf 62126769446957)) (lf 14832853197) (lf 3457381) (lf 123153758814272))) (node (node (node (lf 11074117765) (lf 1130512367248523272) (lf 11074117765) (lf 11074117765)) (lf 14161584323) (lf 62129856929895) (lf 131951596912752)) (node (node (lf 7822230218758660702340) (lf 137999715991588) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 110514274869385) (lf 16712106168) (lf 837768493851426868)) (node (node (lf 15503646887) (lf 891787497708175368) (lf 15503646887) (lf 15503646887)) (lf 6107619411) (lf 3375413) (lf 102263037624378)) (node (node (lf 12550824099) (lf 828755796904312874) (lf 12550824099) (lf 12550824099)) (lf 12913288357382577635406) (lf 3252619) (lf 7896161336625625464904))) (node (node (node (lf 106507) (lf 1130514566540247052) (lf 106507) (lf 106507)) (lf 117111747289283) (lf 132507191877809) (lf 1026906483658850332)) (node (node (lf 50031738724379) (lf 138000118300714) (lf 50031738724379) (lf 50031738724379)) (lf 119860459299010) (lf 1040497) (lf 9150539922645040398388)) (node (node (lf 58827831877675) (lf 828739301008474124) (lf 58827831877675) (lf 58827831877675)) (lf 117112149942421) (lf 3260743) (lf 102263037968442)) (node (node (lf 12416639155) (lf 108858631241798) (lf 12416639155) (lf 12416639155)) (lf 15504023779) (lf 94568201568300) (lf 9150611993433217990732))) (node (node (node (lf 2214731789) (lf 16844587034) (lf 2214731789) (lf 2214731789)) (lf 98530627489893313900199942) (lf 2056419) (lf 1026906485403975708)) (node (node (lf 1297071879269613584) (lf 138001057824824) (lf 1297071879269613584) (lf 1297071879269613584)) (lf 121509793800333) (lf 3227913) (lf 918834384642506806)) (node (node (lf 6936768500368374268044) (lf 81368021467156) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 66526426882121) (lf 3539285) (lf 1080980466318344256)) (node (lf 34638576050203) (lf 1099004218327990436) (lf 126454038577216) (lf 1026938371241181270)))) (node (node (node (node (lf 1409359877) (lf 1117019159881777254) (lf 1409359877) (lf 1409359877)) (lf 35738356162593) (lf 66527500738633) (lf 117657945751638)) (node (node (lf 117110136283283) (lf 138001863180320) (lf 117110136283283) (lf 117110136283283)) (lf 48933703852101) (lf 16577781943) (lf 1008900882987483180)) (node (node (lf 125906229436579) (lf 138002265997386) (lf 125906229436579) (lf 125906229436579)) (lf 101553901350691461298454544) (lf 3244315) (lf 1035927978309894198)) (node (node (lf 11216124835161333678096) (lf 7305739406784581795878) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 15101304989) (lf 3359083) (lf 125352782102592))) (node (node (node (lf 13221798021) (lf 137997836943368) (lf 13221798021) (lf 13221798021)) (lf 15235342531) (lf 69826572574799) (lf 774704906270769180)) (node (node (lf 14429659283) (lf 1103483074916057126) (lf 14429659283) (lf 14429659283)) (lf 936859236700815496) (lf 2056413) (lf 954862082686713908)) (node (node (lf 11208532105) (lf 882780300735184904) (lf 11208532105) (lf 11208532105)) (lf 14295916691) (lf 3506485) (lf 8043744288718243676218)) (node (node (lf 1387139475112869924) (lf 882798991359115306) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 53332689952801) (lf 3473785) (lf 8265105225299742343240))) (node (node (node (lf 1155085) (lf 1130534357749841932) (lf 1155085) (lf 1155085)) (lf 117111478853765) (lf 811091) (lf 9150485866255372320796)) (node (node (lf 10404369013426299748362) (lf 1130517867088445482) (lf 10404369013426299748362) (lf 10404369013426299748362)) (lf 44535388921869) (lf 991329) (lf 1026919678201331764)) (node (node (lf 11544125602) (lf 7305739392490930634764) (lf 11544125602) (lf 11544125602)) (lf 1098995421161226388) (lf 3440973) (lf 1008916274136809536)) (node (lf 66524279136309) (lf 15504007331) (lf 837769596450062390) (lf 9150548947436481200212))) (node (node (node (lf 3288473609) (lf 138000520839194) (lf 3288473609) (lf 3288473609)) (lf 127008023060679) (lf 1859763) (lf 1116978477951549468)) (node (node (lf 1335331) (lf 138001863180350) (lf 1335331) (lf 1335331)) (lf 8707854109071898132620) (lf 3178765) (lf 1008906378532094006)) (node (node (lf 8707709976289488437388) (lf 91262015504410) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 66526963769417) (lf 3277145) (lf 1026938369496236096)) (node (lf 137451504287914) (lf 61029942616135) (lf 954873082366558280) (lf 1008926171754922074))))))
set_option maxRecDepth 524288 in
private def p16855 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x112c47a489183160604474488186160c3c48b892d10d31034225486588422482371c0410dc5150e25c85429087064c4734821821a12f4226845b081a236c47688a11202062c03f881d843e067a40bc29304f120361df831e8f43294c4714799862a287238bc4b909761c5c10886ec8f13228c4ff88a08eab22640b788948ea712ec4578a3911a51d2e3a5889282df041c0b7474b83ee239a380c2d911dd15362db854c8dc312ec0b881608d6f2964039416f897605bc0b146a5803a007c43288430d0621a2349c8c70a051a362b585470a0d14162c685048d0705d452e44ed89da15aa2e5c457089115be273880c8963171c2b744478352070220ac4151215107616c8902882b113c48443af82ca235a0aac4bb083905060a08155075e220c25d810d082a04dc22386930d19111e43f8883098211a423784bd02f204f409288810962224410d87990dc21e8220ac87f1106130425e84bb082a05e409e8881043610763808730882b12ec341868c875f21dc43d8043028221fc441818502aa12e410f80830b961e243d68199075e223a0a0c1550d6e11a423d847708de12f444186a503421c040a08211104210740ec813b026e22441fa881d082a205a20ec46908ee12f40a381ed11220fd4411841d102d050635b88830d4a1c040d0847b08de111c09b81d902822242223c44714ca224a352c8830d6e1a4e35282110d251a0e35282150d051c0653f872104221c020a0c47708d2051c25e83f5028211bc349879903421ea420a874b0f411ade25d868d03421d4c35b87308e97112420746b793e211a423b84bd0976220c10986ef0d6e051c0f6889107ea1d5420e874a8d6f220c35b888082ab055454146b793e21304234847b08de12ec10986ef03b204ec0e484b10d6e078c3aa4a8393e212ec26d8730950306a40df4a7b827a0504458816911d1223653589028dbf240c187890a8957041c0b14155910605540b384bb02c221f20aac16702aa29fc54082110dbe12ac53d813d028e20a443d889110fe010403f8a2b02d614b429488450b1a170c01b84fb0a62067c229888b00da0bcc44286e38552008c02644ab910211a423784b111221eac255888c8dc3105c3d546df898211a423d847708de12f443c8a8503921c040ec8137096222441fa8a830dbe1b8420b86e2950b11a423b84bd07ea1c040f286c9150704543cc4a8188d211dc25e8721150621e454281e515012a16260846908f611dc25e81c915012a0e23d846f15060764440813b10fe086c3d64a83828e21fc3d6821f10ed2a06372811507ea205a53fc215041e1eb253ec4e1104529ee0a6814b10fe29e60b4887894ef0bcc0364a7590fa108444449ef93de20a2539c45d0891295623b846f0822112a431ca551176236c09a840311c9150e188830d0a85218643188611086038c422486181d20394430486390c621dc073884683f3035c0d481f894e312e446e89ff11b529be25c82d514d60b6c00e806494db1494463c5b709ed150e46489ff118d07e60df854303f129ae25c89ff05aa2154175891494d3020c03f882a94cf1eac26a87ac94cb1e84277843d0f59298e4648405122514062e28500945328a40cd4a61880a100448c4a5f897221ec444840513fe221a518c50900e520162328a310b21133e267880494bb00dc0344a5b81ca01cc0328a598a12170c27f4a47805a01a2278c4c1097e13c402a80cd01d913c626084bf005a00bc07844ed80e613c428944e980e6142428684e909da13cc2aa8a470099295e2db855494ab010c02288c694a703fc0b24a51820a04ca517c4b9145d293e2028278949b12e4187831311de27fc4764a4b884208c41c382ce949327fc48b47a3910e27fc444419d833a01ca277c7b10f5211043d1419d8a2206742778534948f001413c4a4580b2016c43e4a4381c2038c034803510c928960248073144a13ca520c44f11c9043625d810d02c928fe15a826a947b28dc2904a3b8b8a147251cc10702c928de2e18550946b0c1402280730a12143427484ed0aca155418c83a704ed03de02d8181044a020c07b8073144a1482519c5230a2f171428b4a318b9216ba517c2eb05a916862e385a0945b14b403984ef0a2128ae082813083330664514c073144f14c4512c5c30a11288e25c8087033214c4274850900e60c0c1828a1a9443038407180e510ea217c50fc03500d1287625c8311061a286e48d89ff12492866225845a9427122412d83a106b5150e50985428967122425945398b8e14e250bc48b035a072a50ac10b003107ce10280a1090a06bc0f981ca9427172429b45b38b6611922b8c5bd0ae1284624284b08b0317242c04a0f890a12ba29dc5bd0a752836009801507c111ae238846b095d282e1b78a0986660d3a503c00d002a09a2502c9f91407041c0af4a0184760b424ffc23b05b127f604580b093f714a42e1853083fb12ec10181fc93f312ec0fe49f7850a127414149f5840206bc0e4410b8212042c24144b5892e12d22c3c5c30b0d27ce1ce8300896f121425b49f189761d5a4f7c839070e20f24f6c48b02520fea4f1c23513c527ae15a89e984660a124f3c2b90509279615d805493c70ba4168432f85720a0a096c2b9065d047e096811f0031164e2e3859293c30e74266438b85920e2a4efc33d067e00624eec3a7066e0e22159c2750565) (ReplayFast.packedGroup 6 0xc560838315021a238a27dc107062a043447184bd020e1174260810d09f605f45178315089a0604083844b081a04345228041122e24841858a2889f7041c225844d021a12ec2a184fb043e1a1c34b8215026e1a0227dc10708961034020890912020a740cd853500a2163427d463b843e07dc3434315820e043426084bf097212f43d08307062a0c341888753143a29c4225840d08ba244c48c82d5145e278c535832301de05f448680e502d60aa431d47a1889a041c0868a450082150c03984ff0a12170c298881d033e089409e88f68a8722440c288d689ff01cc51485090b8614c440e88d702d222c221ec10d11ca060403985090b8614c440e8908820f01040838449089a10f427f887b112e230c466854300b201f403985090b8614c43d0881d11791e8627f889700fa21ec02c843d008223342a180730a12170c2b281070892113422b88cf119616c61df82af063d13fe21e810708960ff402084bb09fe16c444788a700b201f43d0884b11e2087c4fd80ff020a1e8a425c449089612e423b846f08ae104449389ff060624823d0c0730a1a16dc29584bb145a29443d047a382ca238a2d8c43d020e112c1fe8041097212ec2d8887700fa1d4c3c48165002e03fc16c8a2d00ba22223c4ca4510fa0414516475389720c3418887a28b6310f4083844b07fa112402084b900b21d4c2d88817145a0c341888788902f01fc040889b08ae22922d8c4bb01fe04142d8475380b213fc21e810708960ff42248041097211dc23784bb00fa104413989ff0ea603fc001810502ca29c41868a248ea711345168133060e0c34294891d0b86115c298881d11dd1736039821f144e067a27fc43d020e112c1fe8041110622741d7890700b201f451684b9061a0c4448189ff120110f60838449097610f40c781830312235c1db88e8887b041c22484bb1186062c0c288bb117a0ede0d08160820f041c0c8c3b70322064c46143b791a2063c48541079522010425d83b711a2224c455890b125a287402c80730a12170c279843d11ce05940838a83117110f6449805900822874039850b0b8a14bc28e84b903ee04140ac81671442036406e800900020e1c49289ff05aa0b6448d82db046a296c488885f052628bc51a892a876f2a4425c83b7119a241c447843d11c607dc27f830f062614b6524892089ff10f44718105111e016402084b900e6142c28685c50b6e14bc2aa815d084224844ff82d9122e08ac11a8405099f205c487443d911e016402084b90976059400b80ff020e0b6445a892100420c3c516807307fa101428489170b8614b21dbca91008212e418a84ff099e173402c80730a1a16dc2aa884b076e225c46188c9117a134c21e43b7876e12e425d80ff02020ebc0b2875309a6226446e843d843e2a1a1dbc31500820164039850f0b52162c28685b70a5614242e18531145a04c420281d3076e134c51c88c511460e1c38b43b787fa0c5425d89031202235c474838702ca058400b81670512066c1b2843d076d28e626988c5043e1d5438b48c580b20c5425c878d151a1d561c388ee8b9b0c5425d887b110621dc43f887d09a6087c0b285cd01fe2a32267c4ff062a016c267887b110621dc43f8105043e2a3227fc3151522010425c84ff028221ec3aa8a4510fa29d4039842113fe0b642868a5f110e08ac11a85b7110a155440b4755808212ec0b286e1002e03fc4228057003a01cc516850907fa10142e188870a5b13cc29644ff862a2a44020805900e614242e184f3099e13fc541875489ff0c54548804100b201cc28685b70aaa133c425850f0b52162c28485c309e613fc25d8a6f09a623141c388dd02c21b840b38a3910ad29be02c84bb11ae0584370816714722142462ca9107660ef446288e0949f103c14348c5898212fc25c86e102de03bc33980e5150621221e0c4d3070e0f041d9484b808212e425d82c705b2005c115823502ca236445d8a9514e1133e18a8a9100820164039850f0b52151428685b70a56155428485c309fe12e423b846f099e27fc16a82d908260b6c1158a4f046a0c5c5178a9710962a6442a80e514dd212e02c88c51096008c0728064953301042028a50952f010444b88a1113e2a562028816949f12e418a804100b201cc28785a90a8a133c16c822b13fe14342db8555152a225c45288a1052e293a54ac4bf079212e418a804100b201cc28785a90a8a133c16a82db13fe14242e1856509fe12ec54a84d303ee08643a8874901ea0efc537840511952a564828901077e0a5c18c44cf89722a3c54a84cf12052a5626981f704460862547c4b909762a3c44e4a9388421d12548c4b9097601f403f8075010221dc44e88a71156226c42388a50dc228bc44c8a8f914607dc21083870e8928b65168132899f0e1c21084ce8b8f12e418783130f1104d6225844907fa11342e38134951b0644020807f00e6142428685c30b6e14c4295819f0266113421b83fd14c927ee0c1844b08920ff422681330b8f27ec0cf45b182ca2262296c28505160132282c5c70b621192031c0630a0a14b2545c16702b11c5e25c84bb0e2e083c1098746951312e425d86fd0f1a08543954a87870e1e32542c167143d2a0e0208a52842f07dc10b43af897603fc08283ae94ff0bcc0354a5d84660a0a52cc04100a1294e010804894730074072806293e3)) (q (ReplayFast.packedGroup 6 0x8d444240038626041c0868a4504f2010409e840d00e6143c2d4858b0006239c46f88990016238c26983bf0765000e0018107021a291413c8041027a1034039850b0b8a14bc28e85090b8613cc00d81f701b2001c0ac81670885002e1898107021a291413c8041027a103403985090b86159425c88df11320a5c4718387077e237418c82db05a9000e083810d148a09e4020813d081a01cc28585c50a5e147407080030016218406781f7062a037c003808902b221b40b38069807201a2067c89901c6219a005c00301c20c4c083810d148a09e4020813d081a01cc28585c50a5e147400d800b03ee0f0406f80cf000e13a40ac816700d210f414b8858801703841898107021a291413c8041027a103403985090b8613cc00d88df11320a5c072884d0d0622b4010804a80070384083810d148a09e4020813d081a01cc28585c50a5e006c0ca80d70782033c005800300421a944568849150a0562005c313020e04345228279008204f420680730a12170c279800b0772040c45282970095040e083810d148a09e4020813d081a01cc28485c30a42088c07e40d582062a2a067c0e511322254081816d02b1002e00d813d04f2041c0868a4500821034039831301ae0f0406a80e10a16171429784eb097e11a425c84bd08f2133c07180e50a26022c27484fb019e0d6c12b82d900320bfc07f8a1f0016059c118815911b9033e04584c108d211ec05980b9019e0722289c4bb10e221d443983bf09a61d2227dc4b905aa01ac42b838710b513a6083810d027a103413c8a45007a00d418a8852899f041c086813d081a09e452284b9115622644538315151e227c11a82d8878304ec0834313820e04345228279008204f420680730a1e16a42c583130876133c47388dd07822262267c13d062610ec083810d148a09e4020840d00e6142c2e2852f03ee13a40ac8167099d13a609e8107021a291413c8041081a01cc28485c309e6006c001843f053a0132267c13d062610ec0fb8107021a291413c8041081a01cc28485c309e6006c221c43d053a10fe020813b14a622da21ec107021a291413c8041027a1034039850b0b8a147428485c309e6006c09d804d0002007401080d9112a290c424431580820c5221dc107021a10e60a08a7511250b3e21082ce87830f04471441d81ca238c20ac4b909a60e1c339440d8316210a189c279027a041c0868a45008212e416a82e9145e0b6c18988e711b2064c18ac30900e50c4e13c8107021a2914020818b00e60c244428853003a296c44f43098a12170c279804100460a4c0254279827a0c4c188892c827b006c2248457027a0c441828926827b006c2248457089a112c1fe8107021a291402084b9062a04f4472892903160a5c039840d0a1a0c6c2db82db0aaa0b5413c8231124504f618a844b07fa041c086804109720a7409e830904f208ac11882d911450c2652285550b6e1434039818b113104f60208107021a291422583fd062a0a74184813d0aaa16dc28680730316238a09ec04102790c260208107021a291422583fd062a0a74206801b0892115c226880d11be062c184440d8972159c2b585b70a8e1554289827900e608ac118818b05b2237218ac909113a0a7422583fd00820c5402884f30b86154409ec279046204f218ac29d0036112422b844d08960ff402084b9120a0efc18f85670b6e155413c822b046210720aac8c70acd006e00d88e9020e006c0aa8a4d11ea21a4476831111e10556083810d0036234c43f81f7097212ec0aa88ed13fe23bc43488f5032f1084268875682ab041c0868a450036234c0c5804100e614342db8555097223cc14e815504f208ac118870082ab0ff41ff89f08037065c0c28155089212f4083845d089610341fe801b021a291426084b9097621dc44c88a9114207dc14e83090616228c16a8a2f064605f4423816b0d110c2602084e8832f006c44e4155803622740cb8107021a150c00d8a45008212ec45585c700e6143443b88990b6e07dc39b87310aaa10840aa41978036088444e41558b8e134c220813d808212e449089ff05b2245c1158235099d03de4ff89208037006c224830901ee087c20a40f78036041c22484c1061203dc0868543148a010425c84bd0976055409e889311ce1d2c31d872b0e6205f40cc8a23059624ac5178924827b041c0868a45008204f20aac107021a2914020890b027b066421d843f0f5903de2248415032e1124083810d097603dc39881550e9604dc53240f7832e059c2248107021a010425c84bb062a1cac39b84391126239c510816902d622e442f813d125e23f4229892b01ee28bc1658924862b1124083810d0e96055c5204309820e006c224810d09760c2418a87b10e661ea40ab88e711ae134c4714315821a087c11288d714f623da184c107021a006c22485430982010425f84bd062a087c184888300be0394077817d0c790c5652284bb033a1ec439987a908861d2c4854309843e242c18a8309061e0c4c4464315820e043452280411451006e25e845b09f60c540b58167097a041c22e844b081a11340868a45008214cc00d8919087a21741858a2f124514ce27d831502d6060425e810708ba112c226810d148a010427984f70b8616dc284853300e6208440e830b10a228bc481401b808201443718049053a243400d8a7710a9) (ReplayFast.packedGroup 6 0x222c1fe8303019e1b840b2884501fe037a067c8890b96222c181844b07fa21ec067808510ed033e0c780430f11002e000847708de12ec02c80d5001620cc4618043075e03640c8890b0dbe033c46b815d02ca005c207890913ce100406f8904819f002c06c890b12060354210890b118609cc25c847708de033c20789090802200206fc07b1459036600589030b962414181844908960ff402c84bb06120edc46183af00860624516400b82da002c49280011072130425f83c11146248426980d903ee2374370885701de053407280df08850366000883909761bcc0a680de801705b406a82730976002c08182b909e20564007802d02ca03620acc47708de01540618a4e81b312e425d815903ee03640ca81970c9a10f445540d989760e1c06c88a710b61084072864e82b3239c426841d1131040e00084c1097e21044f7883d1056065c41786e101de0614413400b82da035413984c1097e12f40c983c100161b8417f80ef02b20862005c00b02060e1c0cb843a878311ec2378414832712fc1e48001097221044f7883d107620ac26983bf0ffd05b606a80590b96112422681931192248c021818f123a09cc45183c1124205b403985090b86159440682ab123d086613c821901ae110a0c9c44909760edc2e580d504e601640c48193001610fc4668105081910fe1c38278881b010c22583fd0b96212c453840d124d002e25f83c9097212ec46f88990016238c1df87130ffe08543a042cd897e0f2400084b9097627bc41e883b10560efc3a04219897212ec37786ed05921baa0c9c5cb097e0f2423d846f019207640a6800113de20f441781f70325035606a8903118629544858901080a11bc23b8413098212fc25c8907113a0e1c166842111ae057437080e501de19ba06ac21914aa2494531846f08ee104c26084bf0972248426980d5100607dc06b88dd0cf21b84077421988de295423b841308f608640a681d904f20e1c46688fb03aa0e1c4968a61087d110e25d864b0c8a0844323421988de11dc2098001097220b4420883713de086441e40678d6e019a21fc4d10e3d10f6072885e887724b425f83c9087624aa081c103125910ee25c84bb03ee065c3a083bf115510560a681d8881b021451643c1923a02144514309920a021444e41898612062c0c488c286130c2446b415983a6000413c89ef029a037c1c388cd03aa23ea06fc8c903aa23e2003c159000e041406f88c9070e23321d9c30b10d2240218ac32708b90c4e448854311a50c260c788ba859f28dc27942cd9186242c25c847708de104c480840510010abe10f872a84f31c5c5444257843e2a22111c44f100d08860b088d68433134c2028802833f12f45394197897212ec0fb84d30e8d065625c84bb122e238c49689ff03ee2a4c4904193897212ec3a3874107561cfa0c2c0e5082905b625c8307060614b20aec8510dc2235a0adc4b905b104f615183188277087c3984107864a117207bc0ff145903d60c2818f117901460c980730a12170c02840dd803a019a06ac92508ee11bc25d841314c61d42028c5310442067a001c16b0c750006000807f00ea0204001887f108a222c51785cb08750136471884d11be0e1c51788dc8037115c42788f1145e1d52001c00100fa01d44238081114a28bc083810d1132000c4558a8f114d000e000807d102e1122000c1070972000c000888713fe21a421d40018006041c06a804d020e006c00180f700020434522804100e6143c2d4858b0a1617142ad852f0a3a291425c805101ba036c00480f503ee240448589ff059e240a07ac50f0b52162c46b889911c6239c26983b3077a2382028c4b901c203d409d8051120222744ff80e301ca240c4358851084200d416682db00d5014625c84bb03ee01443a3874513fe134c432413b9156242c51081f702ce037c003815881eb12e446b889911c6239c26983b301ea1e32081c1f70976065a06cc92d070e04f206ac0d50316063448088691215035608688d711b621a4206405181c2228407180e510de21543418a1f01aa22ca026c01b020e000c07b8041089221a408184571232159c48a85b7055e13dc0284001820e006c00180f7021a002c52280410972033c0fb818b00e6056c284850b0b8617142b2851d0a5e040c06c8001000e05640ae8167009a245c49689ff10c90136083810d148a010403985110b1a16ac28485c309e6000c00d846908ee12f425d8387027a134c0d1813b087e113402683f5088a10643a740f7897205b43cc8917110203da0b6c44910d2115c48b83071229056e0708107021a000c00580cf031607dc5228041097201cc284850b0a1e170c2e285a90aca14bc2a2810302da245c49688a713fe038c072892110e6216c2108a1f02ce056a0b6c0cf031607dc25c8387027a134c10c816d114227fc547416d897e12ec07a83c70e9104f625c8a1a8207000c00d8107089221a42268457122e228448c85b11229033e25c8901120e27fc1c38902801729c41c388e28007041c0868a45008204f413c8003112621f4005818d00e5000e0018279027a041c0868a450082241c46b890b031a01cc28585c50ab6033c5258902819f041c0868a4504f20104001813d1216235c0c6807309720b64184823511fd000e13c813d020e04345228041081a01cc001800b827a12e421d82d90612))) (q (q (ReplayFast.packedGroup 6 0x2520fdc233051104be1d084cc8217042c097417b82d614da0bbc17b099205da0e8c32308b904f6119826c80af08e411b8482804f015c01340dd810204f206dc05701b901260208048809f0104027404b8082012a02cc05901b50116022827680cb015c0324073890a01ca0e7c5bd0b6507362de8594839716dc2be41c98b6e14620cfc5c3146106762a485408337163c2ba41998b1e158a0cbc5ad0b4906562d6859c832716b42b041918b5a15620c7c5ad0b2d05ae2e4816a831717242cf41898a8e15aa0c2c5470a9d060e2d4857e82df16a4293416d8b6a11920b5c5af08c905a601c8a7e82bb12642594159890a12d20a6c48707e9051624581cc8287122c0e7414189120d7209dc4b9071d04d625c8390826712e41c64131890e0fca096c48707f5043624383f6820b121c1fc410389120d8a080c48906bd03fe244835a81f712241b040f78916072a07ac48b03a103be24581c881bf12ec0ff40d5897607ea068c497141d033e24589f4810708ec1414001800220d203cc001106501ce24c84ae80cf10cc17c406386460be2026c5c30a35009e0c18079145605ac031400b802a09ba003c4e501f9000e003810d0006222421c8869110e0c2c005887f10d2221c0228883021a21f40c580011052291443b8083043e04fc53c81988017000c0038001028620a2001c007021a291400580031206235c013890b0842242c08688d711d2000441984c1097a04fc22d8909116205e422781690d45009e474889d01060004419810d062621a41d98901008a1124226813f09fd006e3ff84db0f0d000e0058007021a000c47788a311ba087c0fb814c8007001c0058003003604340a280668037001c0058003004e1124226844b062e21a40868313148a12ec06a805f026e09e41c3804d0036229c48b888103ee087c04180450e62067416481670e52291c19184f0804f002c0cf4003821a000425c84bb105e20c4415800303ee009c10f88690e621cac0cf8449106e0b24394883f06460bcc39382911069002e00380010016050c419400b800e000400581431071002e003800b0286040a033c067114e238c47d81f7043a0342033c38700ce07dc0cb80d11156087447e40678972239c44c88d509a608743c6400b800e04342e58143000220bc0fb82cc800f001c43d804311120174005888301ea21fc0a084bb10ee087c04180670872224c18780730a12170c2988199103a059c21b80f702c5019e0418883043e21ec021814100ce0b2c12b81d30269019e02e8067089a1122033c08300861732028c03313c9001e003800b113a014448588e908ee11bc25e845b081e2424227822909dd0146474889d1186014447b8225075e020c02189fa80a323a444e80831186060c0218001106612ec0a588b102021124226844b07fa04cc29485c30a62066c0b381690441001e003800b01ea014446488ef1146010c10f808300ce2482028c00b000e0004028883111ea033c47840d1897212ec3958731070e108449640679146249402c84b909761e6426980730f1a1cdc28480d70b86148407d83bd123d0146005800701a2019c02888d1019e2332033c4b9097a22ac453838709a6116c11188a880a3019c02c8083008603d418780730a12170c2988521019e087c06f805101fa20741dc844d02590146187804300b2249c228805081bf11dc2378413122e101426887a680cf020c02180f500b224b43cc838700e6019c12b850d03a616dc295814b0262040445c40d1800212e4420882b13de20f410f84d30f19033e25c838709a6019c0688624804f000425d8841105e20ac21081f70275001e00384bb02ca03fc00580cf004e2322067c00b000e12ec0b0816502ce112c2248017001e03d402c847708de12f406f80cf08ba104415c832f01860152067c001107a0c3406740df802e000423b846f097a20c4478838708ba104413c80c9065d033e000882d105629a4021821f0331001e0058007119223740828027808623bc451821f010627ea003c0070891000e26084bd02fa000441780031061001e00584bd019e035401381f708ba001c07788cd070e037a013c00b1176001c013414d897212ec3958737097e24841d483c70e59000e00084bb1056000c41340d98a1e01ca003c043001603d402c84bb019e035406c81f701de037c1c388a7043e020c39882cb00e6142c28785c50b5214742978545000e085c0b481d5116a052c47d40df805a11a425c8477097a12ec033872b043e03444f2814b07f2227c44a80df115103be0168469097211dc25e84bb11e20e1c03380d113ca052c47583f9115e23cc06fc3e70e850366016805f062e03d402c88d31132238c026808304ae0c34033807303a6143406885b700aa14ac15c886281ab130425f84bd097605f407780d503ee036406f8387114e000c42d40df897212ec395868b043e05ac42340d9897212ec44d884f11e203941c3864c81ab12e4469884d1132238c072821f070e1952067c001097212ec4178831105627bc0fb82ae80cf11ec23781d904f1009e25f83c90972234c44c88e311be087c1c383bf0f0d002e25d800b1106222443d805d0086063c0678439112605bc3708161061e21e44228167004e0354033807710ed0356000882905b60b8416f888511160aec0d0832a819f21ec0c780431112017425d85cb0896) (ReplayFast.packedGroup 6 0xdcc3dd41b7836e06e400c44e9890e13a2121c24302611c7e216838e88270e54209426384c603fa29dc3ad07521fca0e6c15f13f1070e2c0863c81f714ec0e681c301f60fb238bc395067603fc2068235007a09aa08dc3db02360532389c42909e11c063b680610d2d1bce12380fe8d471a8c22246ef86760e5409d40fb848e024407d46ed88521162375c1a102fd0d3e1a784f689f70ccc12684fb069f0d3c2cc46e5866a0ccc3f846e389be13843c746e18fa213643e446df8792193a364c81909b61e72362c05305851ade07382e68803138434787730eea1be408a8417034e077c200447988f20d5232ac6550b3116760d3817b0b391a960d381be8d4712f40e2468b864a1162344c41f09f51a1e0d381dd037d1a0e0d381dd022a06fa277c2e709de0fb201bc03700e11436251857e881f103c2a7424184821432340c4a30b9919e637284db0d9111061ea8441084519ce03082e68cdf06740e1464f8c9e16c627085b088c716642cd819d0336118c0e1466b806e01aa231c46306a519560cd835487c3090c1f0464f8cfe136c32d43f387e60b92326c76b09b61f6a323c15106b605fa322c23505a5165604985948c7b1e344ee87848c770dc4335438f89760e3a300c60109b613543c546018f1a1384404457f8c02136c2bf46018ef613843f744e389c6139427084e7101d138e27184df09ba1e4a271c7af09c61e522c7c39d0b1d173653384db14f917262e485cb89be138426a87968b93172426d84e7102517263d984d90f29171e2e3822389c2088a2e3c6e909b61b322e2c19b0b31170e1218235026116f623e847106d516de12381308b6b0dd41bf87b68b670d1424145b189aa1972233c467099916be2d784db09ce202a2d7c79f09b21e3a2d6c4db09c21d622d5c5ab0ef6135c3bb45ab89b613943f645a98b52136c27387e48b531dc426c877a8b4b1dbc26d87e08b1b169427284e70b1916962d284d909ae1e4a2d2c7b109c61e5a2cbc78509b21df22bac5750dba136c362456f8b2e136c2b745978b2e1e422cfc1db142116760ee81c08b2f13643d64595833a07022c7c325078907460d081d08b1b204426d87928b170de41bd865e8a6314c41aa45858ef615fe26a87788afb13543cf457589ce1364367456b92e6086c4bb456586f20dec1b687c08ac70de41b686008ac31b34111c4d50d9d010e0408222804f010c013429781020a5a296c07d01f10a4e149852c844301ec11041d18856074221cc2090871036e03a80da83cf02840f340eb806a03aa2aec2d505a6090409d455b898e0f122acc03700d915562398a0e8aa300ec05c454f849e11122a4c39b0281151e017808b019a02ca1efc3df003114a61cf820b0a5115160b880688a870ba44f18541881a09a229ac147029914ce03e80488a3f072428f44ed89da0c72298c577033a0712297c299054a24ea296c52d139e0ac44e8452d854e0aa44ea429385260a7414d89d28a57250c147893e8a5310b42664527928224f414889448a470f5c0a6451d87420fda1f7c11507dd146e214813086bb0d74032440588621332200c40f087907d60fa84b687ff10044d789ad07fe26c2200c40513ae10044ec4405880610144ed429789f2155c14b8045000a012a28cc22d051e0112289c02d00a9144611a82d08a1f022407380588a1b090c241450b84860b4a0cbc1970b091426163842287cb14dc0ce816b0b820f9425645018942120a27fc33d04d507b624d81ed142113ee12684f787a60fa21e4c39f0791079e0f3843e87f709341fd44f187ae04c2277c1990b3113ae12a82610031002e006800a87d70f4c1f5840f881e166a080c247020105b60b6834f83360d3a274c4290999134e1d282fe89a325d44b680e51291133e1f584bd831e14f20e0c1a7038112d61cd83f689670f4c1f544af87a6055c213c2c9084d11e60e0819d0aed11a623c846912ee039c4ac447988f2261224cc341026511e64b780e912a111a607180e51295044624c8a10821f043c088848285b30b4c16c83970175029605280f488cb2584012897c88bf00c402a445189aa13843d3444f8892113c26b84db0f5d113e41284e50f65112626e84d509c21ec21b1c39f06720d8a222c3d307d9110e2b885a283ff00ac0ff443f835a082407b41e9893607a4508443d87a20faa21dc39f078d10e605080f6886f0e6c2664421873603fa20ec49b142102ee1a0813a816b02ec00680b4882b0cec5094413867603fa208c23b05090ece214845c823b0f6c08e814c84e30ecc173426784ce0044138440f833a06fa206c395067605021fdc4b10b260fa422f834e87f30c9c1e6423788fa0534098803f046e09a21fbc33902810fd60d6814487e70c5c1e243c1873204ea1dbc05305890ece0c5855c875f0f6c1ec801887230cec099438f840613321c6c0ad02850e261e9842686c702b40a04361807201aa1afc2d505b208d44f9435d8a02154a079c39f01e50d6e016806a86270d04187c393026508fe11f823d09050c2610480ee85eb015c13442cd867203fa165c58307110abe0d680ee833f0c1c0cf42898d26019213cc075003a012213bc339142509ce1e1831884af08b4022422981f201942808522844b29640aa831884470ab41e18a5914da03e2110c2e300c908661e180f881d703ac17a806a842f121426641ff869a)) (q (ReplayFast.packedGroup 6 0x87410f878912f51f0618283c3052a0c7a3dfc03501711a3601e80b88c0f0204156831f02aa012a18dc68d0635084610885e08bd7181c26d85ea840b08140a246ed886a0c5c37647bd873e0fe21a8c33306e20d423dcc1290e551ede4aa80e713011ed607389528f63039407c45a3802e00540dd41cf866e0b240e785a308451ea626e87808d27093c27b40db8d26036a3d3c1dd0e111e8e26a87848f4328dc2bc42cf859e0c2a3cec6390e9f136c2fd470f900a0fa22d7ca370a950d7603d830b05be0d72151c0810545130e261874e8acb16bc2b2870f03ba1de23ccc62b09b218e2261c4c3078d1d3e24285c88c23136c3fd43a980561d3a131c3a90c2218b20c0c03500e103660928431029901fe1d082628083010403f818101b11e5e016806c8f2b00f407f47898f2a1e240738982855f0794157479581d21e22382c0e901c625320eac1d50e091e4e26a85fc8c3711cc30d479180ea012a3c7c3a102051e364a3896b01ca25c23c4c95701c6253a010c02100951e1e15a8a5c8efb0e6c1e3477180c21752006c00d002a09aa3b3c1850a0d086604282188ec300bc4fe4273852a09ca37bc08b01951aa63b086f703c61aa23b0c1e103be1af22c4c093038108e60f782388a1718dc00c809901ed08e62148129023627b40a68145047200f404c801888fb11f4285813287630ec402c8a3b0b111d6626581408eaf0e1c4c34755803e0224071807d00b21714025451986221462185c30b046201123a9c08900b11d461de852c8e9f08b41478621869a09420d4c1a902d506960d2816a89e310a412e84f0852f0c1414b42fd84121882031c3a100c502ee1c980ba823b10c408e42fb85fa131c17d42a38546008c025474b834204840a8474987360f323a3c03d140e02ca3a2c02f00a91c96103812101dd1c66098811b09d51c5604984468dfb081c26646c3807a09a222cc44b08b1149e14985268d671acc38381df0d9d1abe35786c303be1bf2357c1e303c21aba37fc7250f66077437446f387b20964098412d825a05341ec82688d6707840f186b28b5f16bc2b246f18852099436b46dd8f4e0f543d645c5947613d22c1c58309aa17122efc33506a514ee21d85c8842308442ef437f89b60dfa1d5c53b07561ff22fcc5f90f65165e2cb837106fa1d72355c4d509c217f22e0c19d0b8212b22d9c49d0b651a9e214814c8a030d0428046a3807e04c2110c0290441056e0ad80028d3f1a7c35345f98eb2083c39245e98bf217a234fc82302ae1d62341c14d08fe03ba31ec09d003118de0d881b30031186601c8a768bd31cd410a870487570eac3f84345815a03d20dac4a1068a06d4241437f8c3217a41bf4621814203d230dc48103b116d62fe863903c617721bcc5b50ec61de41bc87948b6b16d41be837b0ebd18663e887ef06f2204a2f4c37d06f61f2a2b1c20f0bd10ea61d48621075a186a1b9c56306e5184631283a70c3d015e01e8269016e06b402b45f984260844378408f811a023c24145c58c2e181c1b7861e89af135c27284db0c6d135e2fc84d70bf9160e2c186148b5f1aac25181df0ac9165e3ad83770edd163630f84db0bdd160e302836f0c390e2e13d82c2803710ec00d415d82ba0e2a2bac2d3026515be4ef85488abb09fc19382bc8a9f069c3a244b3840a03ba1edc24f07b510e6127864c87cb1f3c26d876087bf1a5426d86a687bb1f4426d876287b709343da43a5892a1d1c3414197832e0e2a165c49d09060f741ef40638856096c03141bf891a06fa10bc78b03ba1c52102c119024e006200dc01b0b9107ce12786550a9d06fe0d381df02d605b41f285b9037e0f9c25641c383de10e20a1c593096212cc0a1835082bb1844222413586621bca07dc5c50a9d006e1ed85af00e605741d280fb026a15bc2ae801b059207b400d81c303e6136c19b877c83e70f4c2ba801b0386136c3be86ff075a0b2a0e1c69f0f2d05760ae84db03e603ec316415d81f607cc2f940fb89b2139c0e183a3040a04d43c6876d0ade1a5c16486a30d9e045407d815d03b6186207dc4d909ce1a5c36781150ade0f4c2cb863d0b0603ec0f68706840b070c1d182050976085a0e1c4e709b20e942d4858d0dba1e343b686cf0ade1a5c12782c907a604541f680730386164236ec4e709b21a8a2c6c135074b081425d83a5042f085c2c642cb839e0b2a34fc7ff0d3e0f4c38c87f50dba04540d38337092a05ec3434747834e05ea07dc1a7039e0cc407d41cf834e12540e741438122044c0a146a383e617f230cc2cd07ee091c04886a287530ea41d58618842f10ac10b442587a610923a2c11507d51d0e1a985c509ed10f620c843c85cb0b241724741822a1a92308c5810b2117fe127834e87b7172410283db0b1915763b384db0fa90f6e1ed8475141d0dce1b985fe8733184430141358732157409a43db88520f6a086c1290219154e28b85528c230dbc30d437386e6184239fc47514210986130810c8e630924505472d84fe0b0a395c4290a451ca6214812c8ae7064c2b94727866a0e2a37cc00f002e09a21edc3db140a053236bc12b02591aae0f186f886ff1f941bf87bc87b711fc1ed81cc8b6b1dc41bf875a8acb1b5c35f81e10d5506e639385650b6a06e2393c72b0e521c9a395c7dd0fc60ddc3dc472986e20df43df47278f920dbc3f941b98fbe) (ReplayFast.packedGroup 6 0x1db217ec2090689006614c8018802707bc31b801284bf097c12984310add0bee3bf83510ee5004e2858013096506ce05484b4821b014c1db838b04dd0266094810d03de051407780990dad043623f81b1036613ac08642bf81961bdc19f8548840308043994261825609820dfc371066606fa0fec1a703f90a6604580d280c7128c031844e84fb068429942658ab2172206fc2c3058a09f4137406381be018c2ac85ca84471e3438287b512fd0836193845880c7018c2e580df064e156c22c406381be018c3de85ca82c30834093811902c1087e240836a841b082418480f5015618da0b0c2090c7a18dc07b406389c2018c0b081f303de1e4a0b0c4a502c2018c25384d50e6e1a5c3d681570bfa07bc4da41f3835e080450280ce80c7088c06f80630e56044c389824709e2128c13281df094a05f60be857e80c7018c06f84a30b8a1722031c50d044607cc031821f09fe08341a181a703be1354331840f0cf9087e0f98343022a087a106c4d50c9507ce0f981df00c60834252809309c21354298879f049e1db2106c09303be162429f819b06a2037c25281a703be135423c824707ce1b8c2ae87f683e7018c10684ff094a024c26a871b0e4207cc386420d89fe135434281150e35018e06f8063041909fe34781150ee50836251857f0946193c13284a30b8e077c0d38589012614fc0cd8351041a091c2528478841b037c191820d148e0afc13f84e10f45099627f821389c21354383420d864610ac17d8301072e199a031c32304b6018c20a8666823b10b408e41fd812611e206fc33701be106c22841c3894614ea06fc3370892037c109841e82b70a6449b40df8386107c39585cb140604a421486f30e260994251853b02b606dc06f415b841a056c21b41c38892128c2bf84af0f72129425184af0a761cac0898713048e129c0bec5c70f9e193a079c203085a12ec0fe817902fa11b4294866a8143122c0e1820901420bf423d80f28f23077c3c8441f883e15f23c8c1e10d8d1b5e26486d68b6f0f3c2db470182520aba345c523023604ac00c409b93be026a333c9ff057918ee27087010b61026e04d854883af075c17a45098c76199a034c68b085614240344765834210b450c475f850e01bc4af401b8976006a2bec4e10af907ee19386c503f60eda2fcc44b0d15142621a8508836b06b42fc8a0d036913361c984cc87830d041e04431815e10c2345c42b0d1519de3ca81408ad7131c22d44af89c213542574559834215aa27fc4e101821e4a257c765083e1e7a218c09f00310d0e26a867685970d0c16543f7866e0f72083c42b020d03ce07985290dfa156219bc4d509c21d920cbc39d0861043e087816281af035c19b8197095d083e39c8763041e1c22056c0ad05f10e361d180ad071a0fdc2a4803f09fd168e2d1823e803714a400d444388860d4a219c1af03de1c92218c43308611b86199849107a205b226fc6e109c2137c3af44e589ca1d6a1edc7bb07b61f3231ec0ab0c790e36056838d090205023bdc4810a911b3618280448c7f10b421845c587360fe21fbc3a30205019e1ad8a47073a019a10fc4d50c7d087610e83f70a3a131c291826a843b09b4134842f0a45086e234821b043a087a1d6c67f0ce20eb4336456b885a0c52299c42d08b50d2625c8483068f0d241a340ed873e03b21a3c347003110fe26a86cc85ef0bdc1b042ff872a171417f421b843a086c3db856a825f122409742ff803e14ca034c39d064a01a217cc1e5087d01a617f806905f1108e19b80d7084519060fa85ec8b8301cc0ec85c887671704223411d824a0684394811d076605a40b244c5802a004405c44c1898a130439583d704b2023c01d41238c82078c3244117822e048c00c4761940e1a323a9c33908411c2e30a85d10126176a36ac4d90be51aa635486d50ed6077438540a78756202204dc09b014e0062391c0230f95016e04287c08083016c0204257860a095a381c0cd0ec11b6e00e87908a330d9c28c439581c61d4a1c8c3950721015e50380568a0312e428046af856a0ca210bc6af042e1b6a01dc03b14291bfe03b87b08dcf08cc51f46b3858a07ec161438f88660e3a21bc489086d1ac6123871286ab024c1aa465d8cba1b2c37381e10d61197632e870303c61c8a32ec1dd03be1eba1ccc6b30dfd05de3bd80930cb905960bf8177040605921b9c3730732184a1d0c3a101fd1cfe39f80ee88470b240cb84228fab06ac2824767805209443b38064847f08fc14147d1801e004c05947cf812614c23d0c311077a0d9c02287a107011f2e153875114da0a323e4c219146607fa3a1c24f0e850cf60f7839b01520504102c481067a0cfc1024789806a01aa3a5c48b0c6e056c24147198756204a17ec1ef05f91bf621589e08dd710b409186ea8daf1c6408d83af09d61b5a2f2c24f07d109861eb826081db082c07641d989960f1a09bc13703b1158e1038121055d101624384048863122c37e43b583de1d2a1c6c209071908560e48094842710c40928522842308442b18213042a17920cfc085033d0cbe1df83b4851b01f40254257851a095a16cc2d901050c7e11f832e810f021c229831e8c8b0ba4322417582ea18622fcc0ef142e00ec05944d18f1213422b1c2110ac617f2108c2110bc517a62f485f88d9b1de432d80930d99087e3c48974843b)))) (q (q (q (ReplayFast.packedGroup 6 0x4c0d2848b04aa006408885e90142027421586fd064a06fc00180790a260d7a04ec1a5022202ac09483f70026095400c85e906c6048425581270226028413380711372040407780f70122027407880bb00e2058c0bd859903360d4c19a862281e323fc245819281df049c090839f038e01b407840ab802606941cf848b04aa028407782fd090211ec23a85290dfa13a4508810f015600642f487bd01eb099c1fb8583020502ae00981a5073e0954077847b09d211d424586fd090203d405580a103660b5410f80ef090206c423f82fd04ce063c0be828102c1063e0ca818e83670c4c0b0823b06d504063f581010e7905f61228160821b097c4b340a58f4a136c40f40138382004c21981f28027004c090873f00261c9423d85c9032e004c09081fd089d01c610982390fcd004e12a84b7002604a40be401384aa069424580130dfa0c9421584b9000600641af85e9148e01e2009c1c1014a06940d98255002604341fb826700e200640b185e90426258c13f84ab04f509fe10988ff091603bc2408475021e09ea086c327021a07ea06fc57d0d91004e12a81c1034a06cc052801300a60c9c06f4013838206940d9816304ce004c1fb416380321b22009c0190bd207040528071034a06cc10989630026005c0b1827b9372098634f825f8c9e136c34a80610ed5095625b844e836702a40d940a5824e0292081c9c7020626ea0bdc213087a111440d410382f6084c0818239849209343eb4213849609343e942078d561e72100c9df04bd07f60d0842d0c8d070e0d7872503e5070625b80190f3906fe25c84cc83671dec07b41ab8e2e0e420d2c4b70b91035e31a85d10c3a188c2f3862f0c1a035c2ea40a787561c6405383a70ff5065622f8055005e03d20c9c2cb02c1051e29382930a5e051a0c8c3af0d4d063e09c814e82fb10a4341417b8fd609243ec4015802a004405940fd80fa03f20a3c2930a55040e39d81570d3104060ab869a813703944c440198032084a034c1e30df5006634084490032163c2e540198892138400c85cb0d5601a405080bb0366018c11c810280d3112427080190b96070c05d809b091a018c251810100d213542bf83990d9e180431d864f0eda069c2c48335059214f429b819302d60b9c35886dc80d3018c35585cb013601a4080c4a309aa0e641ba409b89c2128c22780630b96026c08084a30a760472080c4a30202113c21d827b02071354251857f0f3e16c43b686010d26093c19a82c90b2216643a1858103321adc3934101894610ec26e81030d9619743bb81010cb216542cd41038946135421d8559066e15fc36783990f3e16c41be824d03f904063bb879b0d261da204dc77d0b950066270844902021aac11c84a309aa0e6400c40698852026a00cc1010b96070c3558063023a05ec24684a30032165c25685bb0b7e14e40c88195028e040c2d084b1085205f40c7838b0e6211840d380690d79063e35f8775080e0f54159417d8eb61aec0d3838a828f1c4c3958247022605f200cc42902360c9c02981fb062a0edc395826104aa051c00c417b820210a42e586ab01371bc408d86f30135040e3b783e70d8104062be84a3089e135408085cb02061e1425486ab00c60ccc1cb834f066e091c0a1c327076d040e081850c820315f40818101091a018c1e984dd02f61ddc3c0837b06660dc42dd85b90faa08040a1417b8d56070c2e58101020605ec26a848d00c614340c785bb095a0dc43c2418f89aa0f4c2c985a10bca0c020bdc4dd091a018c103817b0eee1e041bd8371034905ee24680630a1a05ec2dd84ad076a165a0bdc5930d120cdc09ac3270795040e08085cb067a1aaa080c5cb0d56018c25181010206077c3c885650d820e5c1998371069e1aec2ff82470d520c841db41038202070c09a86c70cae1dcc08180930a7e066c17d413580c6040424684a3026a165c19b84ad0b760fec2bf413580c6172c08084a3026a0d442e383d3034e0fac0df827e826b137425185c707a604d40df85590f0104d62ac877682071b1c32b85890ee50406251810103be171a080c5cb091a018c251817b066e040c1a88377095a16ec29c81350122107c080857c826b128c207410389ba0e6c24681ab026a02442a481030662091c20d413583560e6c244848d0862063c09a877f0d8e1e6c1bb871f07661cba09ac3d307d204d40b5418f891a166c0c7819d0b7e0702218c48d0a6e16e40e0c1c1095a0ddc360417b8b9613741cd848d00c6128c0bd854902060cc4123841f0837106c2be441f834e171a0bdc39b02f60fe43cd417b81220e6c0bd859b033a07041fc86ca88370f4c38741ab873612240d381ab0e3e1b2a0bdc3d309ee091c0bd440f8382171a0bdc091073603fc19885c50d96069c0bd81c0847308e4094847f0d4d0ed602983b4880f14e435243e78b12194a080c3d30b26141427b833102010e5e1bb84fa871712c41998a090b6e1412159c1130566091c394437b895a0dc43d4437589aa128c2e3857d0a9e1a5a1a8c6c10d22153c3bf41ab834e06aa13dc4b9072618fa0d5c1ab0d69087e23a821f04f618da1a2c42913d90ace13a82b30dda101a197c307065d09ce042830504e50d0e284837b06ea19920d2c5bb0b72050e1e98333034a050a19fc42d086d0c8e169839086130934125860884bf097c210430180d2) (ReplayFast.packedGroup 6 0x187206bc029015204bc4d289a3069605ec0a880d7058505461b0895b06ca0a2c15b89330db6054427c417b822200a4054812f04ba26a44d289a302f61cb44c783c30c4e18a420b862a82f70d9401480a9025e094c14589a513460d2c15b899f02f626841e082d082f70c2c2ab8151830603ac1c0412f934a268c4ce8413057a28044d082dd0c1603ae1e1898e815309dc20a817a814f020c4d04029814e0ca4097899d02a2268411780a706960a2c07580a901461e244ad802905c209440c284fd0db61c0c49940eb825e05444d080eb082605ea075c28b133a08bc1a58365059a03ac4ad802905c209442a58185146e13f418586db133e0ae4499415182a226920bdc263134d05460538329025e0d2c20982d1140208ac4cf828b02ad04be09786ef13c504be097828b014e1abc4cf89a5069626844d382310f42263a097c329014f23040a8899f014e0bc43c385c1025d029e1d0841308e60ce450889a70c3600640534151934a0d2c4c7817b133a0a3c116815082f7263c4d2834b05d22684118817712660a6c0a84177819a01420b1c29b02c30b3c36d4157931e05463d089a6820304040a2c367134d050603d831b00c904ee15089a8826f0b8c3b34133801602d205bc00b016d04a63aa8986824f0c0c4d0412186ce269208cc2ab1351043e4d282b11351043619a80930b3901a606080690db21c440ee878281b300e402882bb05e605a430c80970146099c1d780d88217002c2e3410581120e1c1d840e581ca2582081c0c10206078c3d3410381821bd40ef876282031f0c26d875c81f7136c2f140138686004a07bc42901eb0b4c322824281e3168c141409d86060b7406e4079933e0c444d340578cd20274080805712b9005e3b187790ed6196c3c18695002e1cc41248078816315fc2e680b10c990306060849b0b3d02c607d80b08183030427f800b0e9e16d2077c1a1020d036e308878281af002c38140cf88de119a058c24f06a501a605881df00d102c636081e10d5900360a0867701fe003405840c589821c4a05ec00b021502ce25e83ee815f0c9c1c983c4815b02f41d7409f82ee1b3a04cc6ab0182006203cc5730ce5018606d827880af1f4c030869a806f188c164860c802f1dac3d582c90f15005600a871109221c7200ac493092a1fe2009c6750cd20db4336400b81e2002c07781ad093e04da005c0ef03da113c00585f90b91002e0788013035e1c94067800b023208240e6401381e2004c20e85c90916048407880130ac606b400582090e02079c05682f901220abc0898119095600541cf83f9089d00560388015002e055c2e4401783161b2200ac2670b0601c44df810100f219540bd400b81e2070c078800b002e040c00a401783da004a00ac00b002a0e4c2e44015801603c400981ad0916005404f81190252049c04c401580ae00dc00584730aea005c00a85c903f6113a00bc037001611cc2ba8011002e06d204fc03701e2004c09982ae80af002c0788013035a122c50b83f509960464093805701e2004c50b800b099611cc09d4099868e03d41a4403781e2004c0f6800b01e2004c01b8099013e02bc06281ad09161f440b0810e815f122c00981ad0a021c04265847c813f122c00981ad0a020d0450b83f50996046409480f4813303c400984a1001612e40d6848b02f9015e23e8348806f03c400980c1024203c400985630132160c02b826700e218e401b8181021902763ef87e904ea1eea01bc09901e2004c2b1812100ae18e403882670b060fd401b810c80af026400584b901e2004c0d681290e0205142648747020a11c402b4099801603dc0d580af013e002c078801302521c041918259031d002e0788013019203c400981e9032a024407880130ac6048406b80990252049c25586c9013a002c05984390afd02ce048809d089e06042e4819303f6005416b400b889e002c2e481fb0165026609080d701e2004c2b1819501220abc04c809d02670694227409d8d9206442bf81b10dca110a04cc0f100260abc26584c90242158c0b1809913da02740998798813b138c0d1809d02a1058e0788013055e132406b8195089e058c1a240d7832a02bc06b8119036606d610085c88367048406b81290d9203c40098563022606440c5c17b0b22062c0d8c0a50b9a180432682c908821a7c1c441918d92193412583dc81af03c400981210ac6065404f80af089e064405480d6832b03c400981e901e2004c2b183f50252285c090844f01ee06540d2c1330b910656255803704ce01c416a819280e301c41ed41938b9a180432682c912ca09844de40f781e203dc009418f89920ebc082407980f220520bec32304820e4202bc7010992122c02b89ec82f70fb422283d110350576127815c82c700f40964161891612fc26581b481ef081407b41578a020f84189413389920832090c4ff01dd043e28083e10931040e05d85c881ef1d6450b40f587c204ca078c1e501df03c400981ef03e218e426d80ee81e31384077c01303de07c400c85fa81571d4c2bf4013802607640d240a1814224d414e89c481430aa41488936813b01441e640798e9a055c35040138916004c0d2839f04aa01e438f81f280f3069412a858f04aa069404e81a50026095405581290242028403c84ab096e00642f4838d01e901e60d2825500f202763de801280f3)) (q (ReplayFast.packedGroup 6 0x268c00489a5008e00f402280050066013c15b808308220f9402982ed0a3a04f429189a90292114c4cd4053846a1504500404f808e002411a804f05b60b4a027c9a3133e269403d800512f200940328507031209cc4c7403d852a00f44cf4047934a268c03d800512f200944d082df00ca140c0e48095023200240028979004a268c4d289a105be011c4998033069601ec032850703120c0c02f831906da0d744cf8233056e0a14136826902b210bc269858a808f0ab401440099346267409d89a3133a00144bc89a50442140c0e4807b069a07fc0048136808b268c03d800512f200944d28045133a0a7c1a68221026e140c0048214808b269422689a3000a25e4012804513420b7c1818119028101160228233134a11344d1800512f2009401e89a707760c1c0a0860705b624cc5008033056e1502022c9a5089a268c4cf898f00f60f0c02d804381ee15a2020c295134900f6145823505b100ee11a80330576150a017c5190aa607fa011c2db05be09a401c895a80430a8c0aa809c803b0b140514005800a008400e899d0046268c3a48547126602040174023807a267c00e899d000a22fc460803b00820e6c3a980ff08e6120418f823f12660a2c011804e8083022c00e899d134a00842a38933054e010201dc03d133e022c00e8021000a22fc4608043008a0a0c4fb875306d2151c01d4045807a267c00e8021000a08f42108046807700ec0a7404380420014190878912b613e40b783b9131e1bfc4c340418042001446086db12b6287c0218788807b00f400e834b133a08b44d2828f02ad00f601080051182010401e895b143e022c021c1970f7d0106010878912b600f64d2801d133a0a3c010854712661b6c2798a3700810076002801d073a0e4c01e899f0086035a01ec005003a0e741ac84cb098e00f40108233011609bc34680530d05010e00e83590086008400e82f712b6021c4d2401d934a008400e899f008a268c0b4895b00c2268403f8933010f05140b1407f808a05dc4d14061808a19144d14053823e02e2022c3170089011e00584c4803b007449982b7007a025a00ec05312b6022c01e8021117e2304023801d13461e1c4f5849d014e0d5c04382db00fe01840b380bd029d021e0458021056a029c1ab89eb0f0e127401e88c10dce0cac06284e8803b014c4ad801d008e022c4d2800507720ab436d84fd03120204303844d04660ee44d480871336068c08b814e81030c1c4d34053804205a4022c3cd000900d614582b712660204047402f804200141dc80450546055406e4021800a0f24010899d131e001407083b9005e24cc011807d01f21494463804b054e2692017c05312b600d401782b9012d00be017899e812f033402a402f8042267411689a5051e263c4d387a1069600ba020c519134d0086029895b131e0384002809701d6008406c89328043267c1dc807d01f214940b788c70082265c010829b1349010630c817502e6266c4cc8079008103f616d82ef024e0c62029c053130d03de0b780f881d71e1c088853a80a7263c0298933000a0ee437f8525118e043c36d40d78a222682054c3850a21014e029809787920012029c05302ee2672029c9a5048e00141cf8053126600bc0668753057e186c07f4053930e00141dc82a70db613e40b786ff131d010e017893280531b6c03a8288800b263c04b899d005200140218053015200bc16040a981c20ae44d289330e46269a029c0a9126600a40998053000902a60458029015202de00585508153011c0a7404f809e24ca04bc043007a00a404b82e9046a0cb407b826e812f26840028043056a267c15d8933134a0a2c04b816912b605140b04097800a010c4c782b5133e268415d8933134a0a2c07089a706ce02a43a8408f85b60bbc4d083030449010e4d289a30052023c070802f1266010c4c7408f811e2674014808b014d023e4d289a30052269c1dd8307131e00bc49982a30e4613f40708189008a0372017c08b005e033405b404585b60b8c3c4895a800b011400289a5133a0a944d4404589be04444d28029008900160148005134a06e4022c1f506e500161b2808f133e269404b893301ae0b6c07589a3131e0c1414d82730ace295c4638045000a0a32075c2f305d2256c0b189a081af023c4cf829b00521b0c11a89a102c60c2c4ad855706c205bc4c780e104320ca44d14097807a025c02a40a9947a0c2a04bc029134a07d41bf8378811f00f401488bf118204f404b80a7011a27a41eb85b3011e125c0dc89a4814f002c3464097805200f409e8233117e2304053809707e227dc0474097812e1d140a740a7805200f409e823304d210bc345828481470a8c27e818909f2060c1c0809d06ca029a014c9a50052268c08c89a50052268c05180a9133e269c1dd8603019a03ac49980d7010503ae4d089a707221d5c3e240d7934a00a44d182ad06960d944d383bb070215e40e5898f0b0e149419784db01f902a64d28029134603ac0548365134a00a44d1829501460d2c3018381019a060c14b89328153269401489a3052a0404051c0a900521b140548029076e02a405189a90052268c12d8361056e256c14589330db613e40c189a50696269c1dd84a5070502a64d489a50052268c054812f01ae054415b817b01d6018c315417b82b21aca0a8c9a9134a267c0a284b700c6) (ReplayFast.packedGroup 6 0x11ac09840098bda136c30b4005879610ec2c78099000a004400b40058852163c07a80990016004400280090efa02d438589308013163c09a80110016026418b80090c0a18d430686230ba2176c15482b105ca157c2b883550efa1852004c4290b1e03d400c853b0132004408e806f001225a200cc58f0022026400bc0370c69004e2e6864d05921802008c429002600542388a0f0852004c00a813500220f5c14285bd08fe0f1c265800f07360e7c1e580050b1e005c04c8729014a05a436180d303d6006408e81cc8033112c09c85e907fe11a41d640178256004a00ac6a30299004e21480150262163c1e3839b026a09a411986f9025a044c1cf806b09960f2c07a8005001604940fa876102be034c0ed81eb0032035400b85e908d2004c33d86710cc20b244e64017841e007a00ac3c7073e163c1cd8429026a04b400283cf08e20f641eb83f1141e0a140a385bd0046002c09281eb00321c243dd87c70cbe1b4c00b80150219008e14c80b701a5001609a858f0852121c002814d0e5211dc23f847100661df417a400583b210a40a4811b024a057c2c78797029612dc00582d5027e14ec0118025000a13440148063003226dc4e0896108ca074c01340298cf619c433082c901aa262c4d989c303ee1942012c0c10032009432d864303ba048a012c0c1044611a410d81d4804704d401884290292002c011814b096e0f1c1cd853b024a163c3cb811b02be116c21a813f0aa2131404681cd0ec21c4c28d8285079e02fc0568019014a015c00b8029004a085c3548069005619e421186b88057040c124836f044e2652012c025000900a633d866d0c8619c433081cf0c91009601284030ebe026c4c84025931a03944c94023826a163c214845f029a1ca41ec803300a21d2413440218852034423584b70a6a286200fc65f0e721b4c0fc87c68027004c158829b1395004e0ad8938801318343b885d0800f176426d85dc800b263c4d3802d1346002404283bf12b600844ce800505b60d8407080f90a4a00bc01689a30012256c010899d000a0b6c1b0803900da082c00f801313422304119802304d60e8c2024005805a007c4d389a3077e00144d283cb0232173a002c9a7005a268c1df808500262684186805d000a067c2768521000d0016016800912b600844ce8039003e269c4d183bf010a004c4d0830d000a22fc4608025005e00ac4d58187031a266c4cc80290a8a11340708043063900be01689a3133e010400989a10462295c01689a3005e1b32015c23313d20a0c24e840906d21d2c24180c9018e08740db81090375009601689a713460efc042800512f2149401280f8805300b4004895b031a26640b881a28043007c016800912b6269c4d183bf00262684186800512f208bc16e8021126604ec005802b048e021418c85670ad215340b7825101f2024c07080670da1007e4d3802d13460efc042801313420c3400289790516007c4ce802b045e0b7418c85670a9a18844d2401f8052267c145802d0012256c4d389a3077e00144bc82b71266007c01a803a80530a2c016800912b6269c4d183bf010a004c4d08231007a26744d283670d9a155c52b816f0ace00a410c403d8026268411889a7005a268c1df8085061a0b7418c8567005e295c366403b81c20d82016c013134200b44ce89a7000a25e44d289870112038c1c381ff0a3e0e52017c121134d00b601680131342269c186800512f226941de802f020a261a017c36506ce1e1c4cf401f803e0a34536852c805b00144bc80e101d205a44ad402981c203f41b0402581c6261a004c00512f203a4004401d86b614a43cb4013800a00944ad801d005a00a4009899d05de0adc029401380260384014823b130e00144bc8089004a256c4d281ff0a2a013402c838505a20bac4d187c9131d004e012895b003a00b44d38987134a00144bc806b05d60bbc3c789a3133a0a7c1dd834d00760e041c1836509460f2c0178012807700144bc80890af6145c0ff802f81c6263a014c02512b6007401689a7134a00144bc899f06ce00a403582db05d60bbc4d1899d04ae16bc1d44029934e26944cf836700f200740028979130e0224012895b01c200bc4ce82ef0076268c1dd80a9076100764d382c71266007403e898e804b263c4d382c7007a00144bc8025134a01dc07483bd0452002407c82db007614944ce8a570a32267c15c8028807b24cc03a801c8053020c50080bb065100764d289a1000a25e4499801f0052268c15683bb009613cc51b803d133a0d3428c801d133d00f64d2802913460eec49982ad060e00144bc801f009613f40c4831905b614441c28933134a268c156800512f204a44c74029934a00144bc8933003e00f401483290516012c2798a370c8a26940028979133a0d3428c899f140210344c780d3077a184a014c00512f2007c16d82eb05d2256c4ce82a7005203a44c7403d934a00144bc8933007a0c84174878f064a2674153834d09ca0f9201ec9a5000a25e4499801f009213cc51b8645133a14644cf8a01070a261c17f898e801300144bc80090112261a004c009134600144bc8025134a011c11a803d008a24cc01486db05b613d428b80950696013c0a7803f058609a2027c00512f200944d18009134a011c01e804512661b6c279804d00520b6c5008385000a25e42878986808b))) (q (q (ReplayFast.packedGroup 5 0x24408a80ed0089003601a800b003a00dc2b0800d0076004c02085c90666123c00180df005215b40d483d30b9900a62e48013008200f4504802f0c9d003600e800f008e00ac19980390016158401a85c90006037c00d8115001a118c0148352806b17242bf8207048e000c0a18034805f1ef4017403d812600fa007c00f089d004e009803d0b91011e06182068087030c03982068037172400d844e807f0ccc1a9403d8006037a01ac02701bd00ce01780270dc1007e01a80930065005600a80178efa172200ac77d002a136426d81f50be500563be801503ea18b200ac4e703ea17f2009c44f002e172400f85cd088a16640cc8043002a011c01e801305ca0c5c01f87490afd00fe00f8017088a16640cc82e5062e0f4c277819b0b92177c01f80e70dbd011e2c785c8808717242c785c906260b1c1c9801f002e1734222859903320fcc01e401f8b92010c00f8247049a02aa014c3ed0aee11843374017889e173408985c90086007c0238045085a17040148015034205e40bf815300be005c083803c80871724005844f015e005419380490b8e012c2c785c50afe0cd4021404b812212d42bf80930dbd01262278265008a011e08a810a807f0cd40ae400f801e172200bc3d30592109c1258270801f068421682030052005400180df09760cfc00b800f01e6054c2e6845d062e0c9c01f856b086a10942d3819905ca00f2009c0990025011604c83de8087026405840418132036a01fc09900e100f604c864c8077026439a403981321a5201bc0990f6500d604c86e88067026433f40318832007a017c36f003d00b608a81c4805717bc0fa87a30f0500a626181be8037130c00d401789861c7a00ac0150052005c0fa878a805300542f84027849a007a00ac4db0029003e261800e804b136c00e40238c62136c2fa401f87ee07d42f5401d8b5616a400f801d0ec9007e001801f0c821de200fc00b003a1afc27f8400803b03442c24019822a133c34340178946180200ac60103ea1892006c43f013d00160598740800300042eb84db0ba5000621680010736001410580cf141d00161cd83e301de06f42aa800c800310b41f181bd0bd603bc13381ed034209f4039845d0002132c0688287028e144c3758054800301cc1f182670bd60c24242871f0422272400088ff0009000600080a1050e102c078401181820e62007c39d071d001622b8455064e007402a845f001e0592001c00307260fe400184290b1e004418784290b860012008c33b046d00162c782d280071df409a8005002e10a400c80150022163c28884870006281c03980cb083a126c0eb401988d6001200bc0050852) (ReplayFast.packedGroup 3 0x5c00880070012003c01183d1034e004401285fd0daa00342ac8537003e174a012c02307a2124c26d8333034e00441d2816d0bae093c0e8860e8047010c008858c8007000c0088022802f004400b80fb0bc1001e00880068007000c0074021802a0092007c01109ad000600184db09b217d400085f2800b003c002401f8e82003e0ed800e8007008400140018002000a00dc0d10005005e0f680028027010c2d2401183ea000a007c4b70007005c001400d8666123c0b54003889e003401a800b0b8e17242bf84db0052000c008857701be067400985ad001e006c022801f0059004e2e4800301be1c542238a810c9e)) (q (ReplayFast.packedGroup 2 0x3c1fe801d004200643b2869c8003000400a80128003003400180090062001c00b8027000a003c0088000801b0044021861e8013008c012800307a2001c00b81a7001e0044004833306da00a400684db0a6e17cc00f85590ba500a60078011000e17f43168559074a175a004c01500220022012c0150006) (ReplayFast.packedGroup 1 0x5801b0006136c00880010c65000e000801b002217da000c007002e069c001800900620004019801507a2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16855 : (runProg 6 (evenMask 217) (s16855,get4 s16855 0) p16855).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h75 h79 h84 h96 h108 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u80 := (R u79 (R u75 (R u71 Z736 71) 75) 79)
  have u77 := (R u79 (R u75 (R u71 Z742 71) 75) 79)
  have u95 := (R u79 (R u75 (R u71 Z748 71) 75) 79)
  have u111 := (R u79 (R u75 (R u71 Z749 71) 75) 79)
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s16855 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5828 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u126 Z1533 126),Z2620,(R Z4840 u12 12)⟩,⟨⟨(R u7 Z341 7),(R Z6256 u77 77),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1805,(R u121 Z2963 121),(R Z5209 u96 96)⟩,⟨⟨(R u1 Z814 1),(R Z6576 u95 95),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1976,Z3373,(R (R Z5439 u96 96) u117 117)⟩,⟨⟨(R u7 Z1132 7),(R (R Z7296 u77 77) u80 80),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2264 u12 12),Z3733,(R Z5622 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5870 u117 117) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u64 Z1615 64),Z2735,(R Z4876 u12 12)⟩,⟨⟨Z478,(R Z6324 u80 80),Z478,Z478⟩,Z1830,(R u121 Z3060 121),Z5301⟩,⟨⟨(R u84 Z901 84),(R Z6664 u111 111),(R u84 Z901 84),(R u84 Z901 84)⟩,Z2067,Z3469,(R (R Z5505 u117 117) u127 127)⟩,⟨⟨(R u84 Z1221 84),Z7591,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u126 Z2391 126),Z3803,(R (R Z5643 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6028,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u65 Z1703 65),Z2836,Z4937⟩,⟨⟨(R u79 (R u75 Z525 75) 79),Z6412,(R u79 (R u75 Z525 75) 79),(R u79 (R u75 Z525 75) 79)⟩,(R (R Z1868 u108 108) u116 116),(R u126 Z3199 126),(R Z5343 u96 96)⟩,⟨⟨(R u84 Z1001 84),(R Z6865 u108 108),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u121 Z2121 121),Z3570,Z5559⟩,⟨⟨(R (R Z1311 u30 30) u58 58),(R Z7695 u116 116),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R u64 Z2464 64),Z3864,Z5678⟩⟩,⟨⟨⟨Z267,(R Z6108 u77 77),Z267,Z267⟩,Z1754,(R u57 Z2946 57),Z5010⟩,⟨⟨Z652,(R Z6480 u108 108),Z652,Z652⟩,Z1931,(R u64 (R u62 Z3277 62) 64),(R Z5408 u117 117)⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z6999 u116 116),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,Z2187,Z3675,(R Z5595 u96 96)⟩,⟨Z1401,(R Z2556 u117 117),(R (R Z4800 u12 12) u96 96),(R Z5760 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5837 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u126 Z1545 126),Z2651,(R Z4849 u12 12)⟩,⟨⟨(R u1 Z392 1),(R Z6272 u77 77),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1817 u67 67) u103 103),(R u126 (R u121 Z2997 121) 126),Z5223⟩,⟨⟨(R u65 Z845 65),(R (R Z6596 u95 95) u116 116),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1987 7),Z3382,Z5452⟩,⟨⟨(R u7 Z1141 7),(R Z7355 u77 77),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2316 u46 46) u61 61),Z3752,(R (R Z5628 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5968 u77 77),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u64 Z1626 64),(R u126 Z2809 126),(R Z4884 u12 12)⟩,⟨⟨Z482,(R (R Z6344 u80 80) u116 116),Z482,Z482⟩,Z1834,(R u64 Z3090 64),Z5316⟩,⟨⟨(R u84 Z905 84),(R Z6684 u116 116),(R u84 Z905 84),(R u84 Z905 84)⟩,(R (R Z2078 u72 72) u103 103),Z3498,(R Z5510 u96 96)⟩,⟨⟨(R u57 Z1242 57),(R Z7595 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2404,Z3823,(R (R Z5647 u96 96) u117 117)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z6048,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,Z1723,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z4964⟩,⟨⟨(R u79 (R u75 Z538 75) 79),Z6428,(R u79 (R u75 Z538 75) 79),(R u79 (R u75 Z538 75) 79)⟩,Z1879,(R u126 Z3208 126),(R (R Z5348 u96 96) u117 117)⟩,⟨⟨(R u84 Z1008 84),Z6891,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u121 Z2128 121),Z3620,(R Z5571 u127 127)⟩,⟨⟨Z1336,(R (R Z7774 u95 95) u116 116),Z1336,Z1336⟩,(R (R (R Z2504 u80 80) u111 111) u128 128),Z3881,Z5691⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z6128,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,Z1760,(R u121 Z2950 121),Z5019⟩,⟨⟨Z663,(R Z6500 u95 95),Z663,Z663⟩,Z1951,Z3318,(R Z5417 u127 127)⟩,⟨⟨Z1077,(R Z7025 u116 116),Z1077,Z1077⟩,(R u75 Z2230 75),Z3692,(R Z5605 u96 96)⟩,⟨Z1424,(R (R Z2581 u54 54) u58 58),(R (R Z4825 u12 12) u127 127),Z5781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5851 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1557,(R Z2663 u116 116),(R Z4859 u12 12)⟩,⟨⟨Z440,(R (R Z6288 u77 77) u116 116),Z440,Z440⟩,Z1821,(R u57 Z3032 57),(R Z5238 u96 96)⟩,⟨⟨(R u65 Z856 65),Z6628,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1995 7),Z3388,Z5479⟩,⟨⟨(R u7 Z1148 7),(R Z7446 u80 80),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2345 u77 77) u111 111),Z3775,(R (R Z5634 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5988,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u1 Z1672 1),(R u126 Z2816 126),(R (R Z4893 u12 12) u127 127)⟩,⟨⟨Z487,(R Z6368 u95 95),Z487,Z487⟩,Z1838,(R (R Z3119 u116 116) u128 128),Z5324⟩,⟨⟨(R Z938 u20 20),Z6742,(R Z938 u20 20),(R Z938 u20 20)⟩,Z2083,Z3545,(R (R Z5517 u96 96) u117 117)⟩,⟨⟨(R u121 Z1270 121),(R Z7631 u111 111),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2423 u15 15),Z3835,(R (R Z5651 u96 96) u127 127)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z6068 u95 95),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,Z1734,Z2888,Z4977⟩,⟨⟨(R u75 Z580 75),Z6448,(R u75 Z580 75),(R u75 Z580 75)⟩,(R (R Z1919 u69 69) u103 103),(R u64 Z3220 64),Z5356⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R (R Z6923 u77 77) u95 95),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R (R Z2159 u46 46) u58 58),Z3642,(R Z5580 u127 127)⟩,⟨⟨Z1340,(R Z7801 u116 116),Z1340,Z1340⟩,(R u57 Z2509 57),(R Z4749 u12 12),(R Z5707 u127 127)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6152,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1764,(R u121 Z2955 121),Z5034⟩,⟨⟨(R Z703 u77 77),(R Z6524 u111 111),(R Z703 u77 77),(R Z703 u77 77)⟩,Z1962,Z3328,Z5429⟩,⟨⟨Z1105,(R Z7069 u80 80),Z1105,Z1105⟩,Z2245,Z3710,(R Z5610 u96 96)⟩,⟨(R u84 Z1435 84),Z2596,(R (R Z4830 u12 12) u96 96),Z5794⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5862 u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R Z1577 u15 15),Z2669,(R Z4868 u12 12)⟩,⟨⟨Z469,(R Z6304 u80 80),Z469,Z469⟩,Z1826,(R u121 Z3047 121),Z5271⟩,⟨⟨(R u84 Z892 84),(R Z6648 u116 116),(R u84 Z892 84),(R u84 Z892 84)⟩,Z2052,Z3415,(R Z5493 u127 127)⟩,⟨⟨(R Z1203 u20 20),Z7568,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u126 Z2384 126),Z3782,(R (R Z5639 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6008,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z1695 65),Z2827,(R (R Z4903 u12 12) u127 127)⟩,⟨⟨Z491,Z6400,Z491,Z491⟩,Z1851,(R u126 (R u121 Z3156 121) 126),Z5338⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z6854 u95 95) u116 116),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,(R u121 Z2112 121),Z3564,Z5530⟩,⟨⟨(R u121 Z1280 121),(R Z7652 u95 95),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2454,Z3858,Z5665⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6084,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1746,(R (R Z2925 u116 116) u128 128),(R Z4988 u96 96)⟩,⟨⟨(R Z620 u15 15),Z6464,(R Z620 u15 15),(R Z620 u15 15)⟩,(R (R (R Z1923 u69 69) u103 103) u117 117),(R u64 (R u62 Z3267 62) 64),Z5388⟩,⟨⟨Z1044,(R (R Z6937 u80 80) u95 95),Z1044,Z1044⟩,Z2180,Z3656,(R Z5586 u127 127)⟩,⟨⟨(R Z1389 u95 95),(R Z7831 u111 111),(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u121 Z2541 121),(R (R Z4786 u12 12) u96 96),(R Z5748 u117 117)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z6240 u77 77),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1788,(R u121 Z2959 121),(R Z5050 u127 127)⟩,⟨⟨(R (R Z780 u12 12) u15 15),Z6548,(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,Z1971,Z3355,(R Z5433 u96 96)⟩,⟨⟨Z1124,Z7097,Z1124,Z1124⟩,Z2253,Z3725,(R Z5615 u96 96)⟩,⟨(R (R Z1470 u30 30) u61 61),Z2611,(R (R Z4835 u12 12) u96 96),Z5809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5831 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u126 Z1535 126),Z2623,(R Z4842 u12 12)⟩,⟨⟨(R u7 Z342 7),(R (R Z6260 u77 77) u95 95),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1813 u67 67) u103 103),(R u121 Z2964 121),(R Z5218 u117 117)⟩,⟨⟨(R u1 Z817 1),(R Z6580 u95 95),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1981 7),Z3375,(R Z5440 u96 96)⟩,⟨⟨(R u7 Z1135 7),(R (R Z7297 u77 77) u80 80),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2268 u12 12),Z3737,(R Z5623 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5871 u117 117) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u64 Z1616 64),(R (R Z2740 u54 54) u61 61),(R Z4881 u12 12)⟩,⟨⟨Z479,(R Z6328 u80 80),Z479,Z479⟩,Z1831,Z3071,(R Z5307 u117 117)⟩,⟨⟨(R u84 Z902 84),(R Z6668 u116 116),(R u84 Z902 84),(R u84 Z902 84)⟩,Z2068,Z3470,Z5506⟩,⟨⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z7592,(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,(R u126 Z2393 126),Z3805,(R Z5644 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6032,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u65 Z1704 65),Z2839,Z4950⟩,⟨⟨(R u79 (R u75 Z526 75) 79),(R Z6416 u95 95),(R u79 (R u75 Z526 75) 79),(R u79 (R u75 Z526 75) 79)⟩,(R (R Z1869 u108 108) u116 116),(R u126 Z3205 126),(R Z5344 u96 96)⟩,⟨⟨(R u84 Z1002 84),(R Z6867 u116 116),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u121 Z2123 121),Z3589,Z5560⟩,⟨⟨(R (R Z1313 u30 30) u58 58),(R Z7735 u95 95),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2472,Z3866,(R Z5679 u127 127)⟩⟩,⟨⟨⟨Z268,(R Z6112 u80 80),Z268,Z268⟩,Z1755,(R u57 Z2947 57),(R Z5011 u127 127)⟩,⟨⟨Z653,(R Z6484 u111 111),Z653,Z653⟩,Z1937,(R u64 (R u62 Z3278 62) 64),(R Z5413 u117 117)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z7001 u95 95),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R Z2188 u108 108),Z3677,(R Z5596 u96 96)⟩,⟨Z1407,Z2560,(R (R Z4812 u12 12) u127 127),Z5772⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5842 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u126 Z1546 126),Z2656,(R Z4852 u12 12)⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z6276 u77 77),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,Z1818,(R u126 (R u121 Z2998 121) 126),Z5227⟩,⟨⟨(R u65 Z847 65),(R Z6600 u95 95),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1990 7),Z3384,Z5462⟩,⟨⟨(R u7 Z1143 7),(R Z7356 u77 77),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2320 u46 46) u61 61),Z3754,(R Z5630 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5972 u80 80),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1659,(R u126 Z2812 126),(R Z4887 u12 12)⟩,⟨⟨Z483,(R Z6348 u80 80),Z483,Z483⟩,Z1835,Z3091,Z5317⟩,⟨⟨(R u84 Z906 84),Z6688,(R u84 Z906 84),(R u84 Z906 84)⟩,(R (R Z2079 u72 72) u103 103),Z3501,(R Z5513 u96 96)⟩,⟨⟨(R u57 Z1248 57),Z7596,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2407,Z3824,(R (R Z5648 u96 96) u117 117)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z6052,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1724,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R Z4965 u127 127)⟩,⟨⟨(R u75 (R Z543 u67 67) 75),Z6432,(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,Z1885,(R u126 Z3209 126),(R Z5349 u96 96)⟩,⟨⟨(R u84 Z1010 84),(R Z6892 u95 95),(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z2136,Z3632,(R Z5573 u117 117)⟩,⟨⟨Z1337,(R (R Z7780 u95 95) u116 116),Z1337,Z1337⟩,(R (R (R (R Z2505 u80 80) u108 108) u111 111) u128 128),(R (R Z4455 u96 96) u117 117),(R Z5692 u127 127)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z6136 u95 95),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,Z1761,(R u121 Z2951 121),Z5022⟩,⟨⟨Z696,Z6504,Z696,Z696⟩,Z1954,Z3319,Z5420⟩,⟨⟨Z1079,(R Z7055 u77 77),Z1079,Z1079⟩,(R (R Z2236 u108 108) u111 111),Z3696,(R Z5606 u96 96)⟩,⟨(R u84 Z1428 84),(R (R Z2582 u54 54) u58 58),(R (R Z4826 u12 12) u96 96),(R Z5784 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5852 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1560,Z2665,(R Z4861 u12 12)⟩,⟨⟨Z459,(R Z6292 u77 77),Z459,Z459⟩,Z1822,(R u57 Z3033 57),(R (R Z5243 u96 96) u117 117)⟩,⟨⟨Z864,Z6632,Z864,Z864⟩,(R u7 Z1996 7),Z3390,Z5481⟩,⟨⟨(R u7 Z1149 7),(R (R Z7451 u80 80) u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u126 Z2377 126),Z3776,(R Z5635 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5996 u95 95),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z1689 65),(R u126 Z2818 126),(R (R Z4897 u12 12) u127 127)⟩,⟨⟨Z488,Z6376,Z488,Z488⟩,Z1839,(R (R Z3120 u108 108) u128 128),(R Z5326 u127 127)⟩,⟨⟨(R Z940 u20 20),Z6808,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u57 Z2086 57),Z3547,(R Z5518 u96 96)⟩,⟨⟨(R u121 Z1271 121),Z7646,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2425 u15 15),Z3837,(R (R Z5652 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z6072,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1740,Z2897,(R Z4982 u96 96)⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z6452,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,(R (R (R Z1920 u69 69) u103 103) u117 117),Z3231,Z5361⟩,⟨⟨Z1023,(R Z6933 u80 80),Z1023,Z1023⟩,(R (R Z2161 u46 46) u58 58),Z3644,(R Z5581 u117 117)⟩,⟨⟨Z1341,(R (R Z7813 u108 108) u116 116),Z1341,Z1341⟩,(R u57 Z2512 57),(R (R Z4771 u12 12) u96 96),Z5715⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R Z6160 u111 111),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,Z1765,(R u121 Z2956 121),(R Z5035 u127 127)⟩,⟨⟨(R Z704 u80 80),(R Z6528 u116 116),(R Z704 u80 80),(R Z704 u80 80)⟩,Z1963,Z3351,(R Z5430 u127 127)⟩,⟨⟨Z1108,(R Z7071 u80 80),Z1108,Z1108⟩,Z2247,Z3712,(R Z5611 u96 96)⟩,⟨Z1436,(R Z2607 u116 116),(R (R Z4831 u12 12) u96 96),Z5800⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5864 u117 117),Z35,Z35⟩,Z1611,Z2674,(R Z4869 u12 12)⟩,⟨⟨Z470,(R Z6308 u80 80),Z470,Z470⟩,Z1827,(R u121 Z3048 121),Z5275⟩,⟨⟨(R u84 Z894 84),Z6652,(R u84 Z894 84),(R u84 Z894 84)⟩,Z2053,Z3441,(R Z5498 u127 127)⟩,⟨⟨(R Z1205 u20 20),Z7578,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u126 Z2386 126),Z3783,(R Z5640 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6012,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z1698 65),Z2828,Z4925⟩,⟨⟨Z492,Z6404,Z492,Z492⟩,Z1857,(R u126 (R u121 Z3157 121) 126),(R Z5340 u96 96)⟩,⟨⟨(R u84 Z997 84),Z6856,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u121 Z2115 121),Z3566,Z5545⟩,⟨⟨Z1282,(R (R Z7656 u95 95) u108 108),Z1282,Z1282⟩,Z2459,Z3859,Z5670⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6092 u111 111),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1749,(R (R Z2926 u116 116) u128 128),(R Z4989 u96 96)⟩,⟨⟨(R Z621 u15 15),Z6468,(R Z621 u15 15),(R Z621 u15 15)⟩,Z1924,(R u64 (R u62 Z3268 62) 64),Z5395⟩,⟨⟨Z1047,Z6961,Z1047,Z1047⟩,(R Z2183 u108 108),Z3663,(R Z5588 u96 96)⟩,⟨⟨Z1394,(R (R Z7852 u111 111) u116 116),Z1394,Z1394⟩,(R u121 Z2542 121),(R Z4797 u12 12),(R Z5752 u127 127)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z6244 u77 77),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1793,(R u121 Z2960 121),(R Z5052 u117 117)⟩,⟨⟨(R Z782 u15 15),(R Z6560 u111 111),(R Z782 u15 15),(R Z782 u15 15)⟩,Z1972,Z3357,(R Z5434 u96 96)⟩,⟨⟨Z1125,Z7118,Z1125,Z1125⟩,Z2254,Z3726,(R (R Z5616 u96 96) u127 127)⟩,⟨(R (R Z1497 u77 77) u95 95),(R Z2612 u116 116),(R (R Z4836 u12 12) u96 96),(R Z5816 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5834 u117 117) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u126 Z1536 126),Z2632,(R Z4847 u12 12)⟩,⟨⟨(R u7 Z343 7),(R Z6264 u77 77),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1814 u67 67) u103 103),(R u126 (R u121 Z2992 121) 126),(R Z5221 u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z6584 u95 95),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1984 7),Z3378,(R Z5441 u96 96)⟩,⟨⟨(R u7 Z1137 7),(R (R (R Z7298 u77 77) u80 80) u95 95),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2295,Z3738,(R (R Z5624 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5872 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1623,(R (R Z2741 u54 54) u61 61),(R (R Z4882 u12 12) u127 127)⟩,⟨⟨Z480,(R Z6332 u80 80),Z480,Z480⟩,Z1832,(R u64 Z3088 64),(R (R Z5309 u117 117) u127 127)⟩,⟨⟨(R u84 Z903 84),Z6672,(R u84 Z903 84),(R u84 Z903 84)⟩,Z2070,Z3471,(R Z5508 u127 127)⟩,⟨⟨Z1235,(R Z7593 u108 108),Z1235,Z1235⟩,(R u126 Z2394 126),Z3806,(R Z5645 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6040 u77 77),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1706,Z2850,Z4952⟩,⟨⟨(R u75 Z529 75),Z6420,(R u75 Z529 75),(R u75 Z529 75)⟩,(R (R Z1870 u108 108) u116 116),(R u126 Z3206 126),(R Z5345 u96 96)⟩,⟨⟨(R u84 Z1004 84),(R (R Z6879 u108 108) u116 116),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u121 Z2125 121),Z3610,(R Z5562 u117 117)⟩,⟨⟨(R (R Z1314 u30 30) u58 58),(R Z7769 u95 95),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R (R (R Z2501 u108 108) u111 111) u128 128),Z3868,Z5680⟩⟩,⟨⟨⟨Z269,Z6116,Z269,Z269⟩,Z1758,(R (R (R u57 Z2948 57) u58 58) u61 61),Z5012⟩,⟨⟨Z654,(R Z6488 u116 116),Z654,Z654⟩,(R (R Z1945 u46 46) u54 54),(R u64 (R u62 Z3279 62) 64),(R (R Z5414 u117 117) u127 127)⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z7010,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,Z2189,Z3689,(R (R Z5597 u96 96) u127 127)⟩,⟨(R u84 Z1422 84),Z2563,(R (R Z4813 u12 12) u96 96),(R Z5773 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5849 u117 117) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1547 u96 96),Z2658,(R Z4857 u12 12)⟩,⟨⟨(R u65 Z421 65),(R (R Z6280 u77 77) u108 108),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1819,(R u57 Z3022 57),(R Z5231 u117 117)⟩,⟨⟨(R u65 Z849 65),Z6604,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1992 7),Z3385,(R Z5463 u127 127)⟩,⟨⟨(R u7 Z1145 7),(R (R Z7360 u77 77) u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2342 u111 111),Z3756,(R (R Z5631 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5980,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u1 Z1663 1),(R u126 Z2813 126),(R (R Z4888 u12 12) u127 127)⟩,⟨⟨Z485,Z6356,Z485,Z485⟩,Z1836,(R Z3095 u58 58),Z5318⟩,⟨⟨Z910,(R Z6708 u111 111),Z910,Z910⟩,(R (R Z2080 u72 72) u103 103),Z3505,(R Z5514 u96 96)⟩,⟨⟨(R u121 Z1265 121),(R Z7615 u111 111),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2413,Z3830,(R (R (R Z5649 u96 96) u117 117) u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z6056,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1726,Z2878,Z4971⟩,⟨⟨(R u75 Z574 75),(R Z6440 u111 111),(R u75 Z574 75),(R u75 Z574 75)⟩,Z1895,(R (R u126 Z3210 126) u128 128),(R Z5350 u96 96)⟩,⟨⟨(R u84 Z1013 84),(R Z6919 u77 77),(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z2151,Z3635,Z5575⟩,⟨⟨Z1338,(R (R Z7783 u95 95) u108 108),Z1338,Z1338⟩,(R (R (R Z2506 u80 80) u108 108) u128 128),(R (R Z4467 u96 96) u127 127),Z5696⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z6140,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,Z1762,(R u121 Z2953 121),Z5027⟩,⟨⟨(R (R Z701 u77 77) u80 80),Z6508,(R (R Z701 u77 77) u80 80),(R (R Z701 u77 77) u80 80)⟩,Z1956,Z3322,Z5423⟩,⟨⟨Z1082,(R Z7058 u77 77),Z1082,Z1082⟩,Z2243,Z3707,(R (R Z5607 u96 96) u127 127)⟩,⟨(R u84 Z1429 84),(R (R Z2585 u54 54) u58 58),(R (R Z4828 u12 12) u96 96),(R Z5787 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5858 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1566,Z2667,(R Z4866 u12 12)⟩,⟨⟨(R Z462 u12 12),(R Z6296 u80 80),(R Z462 u12 12),(R Z462 u12 12)⟩,Z1823,(R u57 Z3034 57),(R Z5245 u96 96)⟩,⟨⟨Z882,Z6636,Z882,Z882⟩,(R u7 Z1997 7),Z3412,Z5486⟩,⟨⟨Z1182,(R (R Z7464 u80 80) u108 108),Z1182,Z1182⟩,(R u126 Z2380 126),Z3778,(R Z5636 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6000,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z1692 65),Z2825,(R (R Z4899 u12 12) u117 117)⟩,⟨⟨Z489,(R Z6392 u111 111),Z489,Z489⟩,Z1845,(R (R Z3121 u108 108) u116 116),(R Z5327 u96 96)⟩,⟨⟨(R Z942 u20 20),(R Z6848 u95 95),(R Z942 u20 20),(R Z942 u20 20)⟩,(R u57 Z2089 57),Z3550,(R Z5519 u96 96)⟩,⟨⟨(R u121 Z1277 121),(R Z7648 u108 108),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2426 u15 15),Z3840,Z5661⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z6076,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,Z1741,Z2907,(R Z4983 u96 96)⟩,⟨⟨Z606,Z6456,Z606,Z606⟩,(R (R (R Z1921 u69 69) u103 103) u117 117),(R u64 (R u62 Z3265 62) 64),Z5371⟩,⟨⟨Z1025,(R Z6935 u80 80),Z1025,Z1025⟩,(R (R Z2162 u46 46) u58 58),Z3645,(R Z5582 u117 117)⟩,⟨⟨Z1346,(R (R Z7828 u108 108) u116 116),Z1346,Z1346⟩,(R u57 Z2518 57),(R Z4782 u12 12),(R Z5737 u127 127)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6168,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1773,(R u121 Z2957 121),Z5040⟩,⟨⟨Z774,Z6532,Z774,Z774⟩,Z1965,Z3352,(R Z5431 u96 96)⟩,⟨⟨Z1114,(R Z7072 u80 80),Z1114,Z1114⟩,Z2248,Z3713,(R Z5612 u96 96)⟩,⟨(R u84 Z1440 84),(R Z2608 u116 116),(R (R Z4832 u12 12) u96 96),(R Z5801 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5865 u117 117) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1612,Z2677,(R Z4874 u12 12)⟩,⟨⟨Z472,(R (R Z6316 u80 80) u95 95),Z472,Z472⟩,Z1828,(R u121 Z3058 121),(R Z5276 u127 127)⟩,⟨⟨Z897,Z6656,Z897,Z897⟩,Z2054,Z3443,Z5501⟩,⟨⟨Z1206,Z7589,Z1206,Z1206⟩,(R u126 Z2388 126),Z3789,(R Z5641 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6020 u111 111),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z1700 65),Z2830,Z4934⟩,⟨⟨(R u75 Z522 75),Z6408,(R u75 Z522 75),(R u75 Z522 75)⟩,(R (R Z1865 u108 108) u116 116),(R u126 Z3197 126),(R Z5341 u96 96)⟩,⟨⟨(R u84 Z998 84),(R Z6859 u108 108),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u121 Z2117 121),Z3568,Z5549⟩,⟨⟨Z1288,Z7661,Z1288,Z1288⟩,Z2461,Z3861,(R Z5671 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6096 u116 116),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1752,(R (R Z2930 u116 116) u128 128),(R (R Z4990 u96 96) u127 127)⟩,⟨⟨(R Z623 u15 15),Z6472,(R Z623 u15 15),(R Z623 u15 15)⟩,Z1925,(R u64 (R u62 Z3275 62) 64),(R Z5402 u127 127)⟩,⟨⟨Z1049,Z6975,Z1049,Z1049⟩,(R Z2185 u108 108),Z3671,(R Z5589 u96 96)⟩,⟨Z1395,(R u121 Z2547 121),(R (R Z4798 u12 12) u127 127),Z5754⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z6248 u77 77),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1794,(R u121 Z2961 121),(R (R Z5053 u117 117) u127 127)⟩,⟨⟨(R (R Z783 u12 12) u15 15),Z6568,(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,Z1973,Z3359,(R Z5435 u96 96)⟩,⟨⟨Z1126,(R Z7135 u116 116),Z1126,Z1126⟩,Z2256,Z3727,(R Z5618 u96 96)⟩,⟨(R Z1498 u77 77),Z2613,(R (R (R Z4837 u12 12) u96 96) u127 127),Z5821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5836 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u126 Z1544 126),Z2634,(R (R Z4848 u12 12) u127 127)⟩,⟨⟨(R u7 Z344 7),(R Z6268 u77 77),(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1816 u67 67) u103 103),(R u126 (R u121 Z2996 121) 126),(R Z5222 u96 96)⟩,⟨⟨(R u65 Z843 65),(R (R Z6592 u95 95) u111 111),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1986 7),Z3380,(R (R Z5442 u96 96) u127 127)⟩,⟨⟨(R u7 Z1139 7),(R Z7322 u77 77),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2310,Z3750,(R Z5625 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5956,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u64 Z1625 64),(R (R Z2744 u54 54) u61 61),(R Z4883 u12 12)⟩,⟨⟨Z481,(R (R Z6340 u80 80) u111 111),Z481,Z481⟩,Z1833,(R u64 Z3089 64),(R Z5312 u127 127)⟩,⟨⟨(R u84 Z904 84),(R Z6680 u111 111),(R u84 Z904 84),(R u84 Z904 84)⟩,Z2073,Z3472,(R Z5509 u96 96)⟩,⟨⟨(R u57 Z1239 57),(R Z7594 u111 111),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2402,Z3808,(R (R Z5646 u96 96) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z6044 u80 80),Z141,Z141⟩,Z1712,(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z4953 u96 96)⟩,⟨⟨(R u79 (R u75 Z532 75) 79),Z6424,(R u79 (R u75 Z532 75) 79),(R u79 (R u75 Z532 75) 79)⟩,Z1871,(R u126 Z3207 126),(R Z5346 u96 96)⟩,⟨⟨(R u84 Z1007 84),Z6888,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u121 Z2126 121),Z3613,(R Z5565 u127 127)⟩,⟨⟨Z1322,(R (R Z7772 u95 95) u108 108),Z1322,Z1322⟩,(R (R (R (R Z2503 u80 80) u108 108) u111 111) u128 128),Z3875,Z5685⟩⟩,⟨⟨⟨Z270,Z6124,Z270,Z270⟩,Z1759,(R u121 Z2949 121),Z5014⟩,⟨⟨Z657,Z6492,Z657,Z657⟩,(R (R Z1949 u46 46) u54 54),(R u64 (R u62 Z3280 62) 64),Z5415⟩,⟨⟨Z1076,(R Z7012 u108 108),Z1076,Z1076⟩,Z2194,Z3691,(R Z5601 u96 96)⟩,⟨Z1423,Z2576,(R Z4824 u12 12),Z5777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5850,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1554,(R Z2661 u116 116),(R (R Z4858 u12 12) u127 127)⟩,⟨⟨(R u65 Z422 65),(R (R Z6284 u77 77) u111 111),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1820,(R u57 Z3030 57),(R Z5237 u96 96)⟩,⟨⟨(R u65 Z854 65),(R Z6620 u111 111),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1993 7),Z3386,Z5471⟩,⟨⟨(R u7 Z1146 7),(R Z7413 u80 80),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2344 u77 77) u111 111),Z3763,(R Z5632 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5984,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u1 Z1666 1),(R u126 Z2815 126),(R Z4892 u12 12)⟩,⟨⟨Z486,Z6360,Z486,Z486⟩,Z1837,(R (R (R Z3118 u108 108) u116 116) u128 128),Z5319⟩,⟨⟨Z915,(R Z6712 u116 116),Z915,Z915⟩,(R (R Z2081 u72 72) u103 103),Z3519,(R Z5515 u96 96)⟩,⟨⟨(R u121 Z1268 121),(R (R Z7630 u111 111) u116 116),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2415,Z3833,(R Z5650 u96 96)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z6060,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,Z1729,Z2885,(R Z4975 u117 117)⟩,⟨⟨(R u75 Z575 75),(R Z6444 u116 116),(R u75 Z575 75),(R u75 Z575 75)⟩,Z1897,(R u64 Z3219 64),(R (R Z5351 u96 96) u127 127)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z6922 u77 77),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R (R Z2157 u46 46) u58 58),Z3641,(R Z5576 u127 127)⟩,⟨⟨Z1339,(R Z7799 u108 108),Z1339,Z1339⟩,Z2507,Z4485,(R Z5706 u127 127)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z6144,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,Z1763,(R u121 Z2954 121),Z5031⟩,⟨⟨(R (R Z702 u77 77) u80 80),Z6512,(R (R Z702 u77 77) u80 80),(R (R Z702 u77 77) u80 80)⟩,Z1957,Z3326,(R Z5427 u117 117)⟩,⟨⟨Z1103,(R (R Z7059 u77 77) u95 95),Z1103,Z1103⟩,Z2244,Z3708,(R Z5608 u96 96)⟩,⟨(R u84 Z1434 84),(R (R Z2586 u54 54) u58 58),(R (R Z4829 u12 12) u96 96),(R Z5788 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5859 u117 117) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1574 u15 15),Z2668,(R (R Z4867 u12 12) u127 127)⟩,⟨⟨Z467,(R Z6300 u80 80),Z467,Z467⟩,Z1825,(R u121 Z3046 121),(R (R Z5246 u96 96) u127 127)⟩,⟨⟨(R u84 Z891 84),(R Z6644 u111 111),(R u84 Z891 84),(R u84 Z891 84)⟩,Z2030,Z3413,(R Z5487 u127 127)⟩,⟨⟨Z1197,Z7491,Z1197,Z1197⟩,(R u126 Z2382 126),Z3780,(R (R Z5637 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6004,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z1694 65),Z2826,(R (R Z4902 u12 12) u127 127)⟩,⟨⟨Z490,(R Z6396 u116 116),Z490,Z490⟩,Z1848,(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z5336 u117 117)⟩,⟨⟨(R u84 Z952 84),(R Z6849 u95 95),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u57 Z2095 57),Z3563,(R (R Z5520 u96 96) u127 127)⟩,⟨⟨(R u121 Z1279 121),(R Z7650 u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2427 u15 15),Z3854,Z5663⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6080,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1743,Z2914,(R Z4985 u96 96)⟩,⟨⟨Z609,(R Z6460 u95 95),Z609,Z609⟩,(R (R Z1922 u69 69) u117 117),(R u64 (R u62 Z3266 62) 64),Z5380⟩,⟨⟨Z1032,(R Z6936 u80 80),Z1032,Z1032⟩,Z2171,Z3647,(R (R Z5583 u117 117) u127 127)⟩,⟨⟨(R u75 Z1370 75),(R (R Z7830 u111 111) u116 116),(R u75 Z1370 75),(R u75 Z1370 75)⟩,(R u121 Z2535 121),(R (R Z4783 u12 12) u127 127),Z5741⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z6236 u77 77) u80 80),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1787,(R u121 Z2958 121),(R Z5046 u127 127)⟩,⟨⟨(R (R Z779 u12 12) u15 15),(R Z6536 u95 95),(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,Z1968,Z3353,(R Z5432 u96 96)⟩,⟨⟨Z1123,(R (R Z7073 u80 80) u95 95),Z1123,Z1123⟩,Z2250,Z3715,(R Z5614 u96 96)⟩,⟨Z1461,(R Z2610 u116 116),(R (R Z4833 u12 12) u96 96),(R Z5806 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5868 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1614,Z2680,(R (R Z4875 u12 12) u127 127)⟩,⟨⟨Z476,(R Z6320 u80 80),Z476,Z476⟩,Z1829,(R u121 Z3059 121),(R Z5297 u127 127)⟩,⟨⟨Z899,(R Z6660 u108 108),Z899,Z899⟩,Z2055,Z3445,(R Z5502 u127 127)⟩,⟨⟨(R Z1207 u20 20),Z7590,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u126 Z2390 126),Z3801,(R (R Z5642 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6024 u116 116),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u65 Z1701 65),Z2833,(R Z4936 u127 127)⟩,⟨⟨(R u75 Z523 75),Z6410,(R u75 Z523 75),(R u75 Z523 75)⟩,(R Z1867 u116 116),(R u126 Z3198 126),(R Z5342 u96 96)⟩,⟨⟨(R u84 Z999 84),(R Z6861 u116 116),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u121 Z2119 121),Z3569,Z5551⟩,⟨⟨(R (R Z1310 u30 30) u58 58),(R Z7663 u108 108),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2463,Z3862,Z5673⟩⟩,⟨⟨⟨Z247,Z6100,Z247,Z247⟩,Z1753,(R u57 Z2945 57),Z5000⟩,⟨⟨(R Z625 u15 15),Z6476,(R Z625 u15 15),(R Z625 u15 15)⟩,Z1928,(R u64 (R u62 Z3276 62) 64),(R Z5404 u117 117)⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z6994,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,(R Z2186 u108 108),Z3674,(R Z5591 u96 96)⟩,⟨Z1398,(R u121 Z2548 121),(R Z4799 u12 12),Z5759⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z6252 u77 77),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1799,(R u121 Z2962 121),(R Z5056 u127 127)⟩,⟨⟨Z811,(R Z6572 u95 95),Z811,Z811⟩,Z1974,Z3372,(R Z5436 u96 96)⟩,⟨⟨Z1128,(R (R Z7294 u77 77) u80 80),Z1128,Z1128⟩,Z2259,Z3729,(R Z5619 u96 96)⟩,⟨(R (R Z1499 u77 77) u95 95),Z2619,(R Z4839 u12 12),(R Z5822 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16855 ok16855)
