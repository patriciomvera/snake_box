import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s38664 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117656804573224) (lf 7231844337501482516506) (lf 57349)) (node (lf 8486322024707295297670) (lf 100060658843688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687948871) (lf 1035930175722389562) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911023) (lf 909831587460890686) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 102263910547514) (lf 7969759141945038684196) (lf 1155085)) (node (lf 16040583343) (lf 810742496966901804) (lf 16040583343) (lf 16040583343)) (node (lf 7449747535) (lf 1053952271081701448) (lf 7449747535) (lf 7449747535)) (node (lf 3260685) (lf 6493974566855176880140) (lf 3260685) (lf 3260685))) (node (node (lf 5704491029) (lf 1117019160754192486) (lf 7969849217236121141290) (lf 5704491029)) (node (lf 101717107859607) (lf 7084387492795500675124) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571270) (lf 9150639020528540401750) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3391803) (lf 7969669061156398088212) (lf 3391803) (lf 3391803))) (node (node (lf 10805829783) (lf 105561572507676) (lf 8781541999571487998020) (lf 10805829783)) (node (lf 34638576148527) (lf 864791189114060854) (lf 34638576148527) (lf 34638576148527)) (node (lf 195719848542276) (lf 828747002958774298) (lf 195719848542276) (lf 195719848542276)) (node (lf 3539303) (lf 7453367392674450538516) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1335431) (lf 1053936880133685292) (lf 7010591495007622332442) (lf 1335431)) (node (lf 129204361732267) (lf 105559156588584) (lf 129204361732267) (lf 129204361732267)) (node (lf 1646665) (lf 900825484228100160) (lf 1646665) (lf 1646665)) (node (lf 1859795) (lf 999910177078231114) (lf 1859795) (lf 1859795))) (node (node (lf 1302673) (lf 109960223162440) (lf 7969849213937586257956) (lf 1302673)) (node (lf 11879686289) (lf 9150422824656682041388) (lf 11879686289) (lf 11879686289)) (node (lf 16040845519) (lf 1035937873914544200) (lf 16040845519) (lf 16040845519)) (node (lf 3293467) (lf 8781388846397831544844) (lf 3293467) (lf 3293467))) (node (node (lf 963857191810515078) (lf 8456044572) (lf 7674701315354766327856) (lf 963857191810515078)) (node (lf 31339772813353) (lf 900818887158333492) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120901705) (lf 1117019159881777254) (lf 8120901705) (lf 8120901705)) (node (lf 3227975) (lf 6789122476433113088020) (lf 3227975) (lf 3227975))) (node (node (lf 12953329809) (lf 6040485916) (lf 12953329809) (lf 12953329809)) (node (lf 864796144030826654) (lf 100061195894838) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007335) (lf 936836692550746144) (lf 15504007335) (lf 15504007335)) (node (lf 3252619) (lf 7453205264187376533526) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9463472261) (lf 1116991671687872523) (lf 6789149504627947126816) (lf 9463472261)) (node (lf 11068262641749675245580) (lf 125351037075496) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 119310502125705) (lf 1116998268757901376) (lf 119310502125705) (lf 119310502125705)) (node (lf 16712130775) (lf 7231790286609372577804) (lf 16712130775) (lf 16712130775))) (node (node (lf 5435957261) (lf 136347495530507) (lf 7969786164642314584102) (lf 5435957261)) (node (lf 6863008549520194945170) (lf 94566456328236) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5704933395) (lf 1053967664244621388) (lf 5704933395) (lf 5704933395)) (node (lf 3326247) (lf 7231952416195958210572) (lf 3326247) (lf 3326247))) (node (node (lf 1261056277933719572) (lf 98961147199516) (lf 8781505964177399201848) (lf 1261056277933719572)) (node (lf 66524816023593) (lf 1035926877187506228) (lf 66524816023593) (lf 66524816023593)) (node (lf 12913288357382577569822) (lf 675621317093015572) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244369) (lf 7969732111551181389844) (lf 3244369) (lf 3244369))) (node (node (lf 55528088969251) (lf 1117019159478976540) (lf 55528088969251) (lf 55528088969251)) (node (lf 869299194036617376) (lf 1026920777310224438) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16711999689) (lf 828753600028540966) (lf 16711999689) (lf 16711999689)) (node (lf 9328459804) (lf 7010528442413815775254) (lf 9328459804) (lf 9328459804)))) (node (node (node (lf 1368199) (lf 1053942377691824182) (lf 7453340377673756033056) (lf 1368199)) (node (lf 7449485359) (lf 128649974726696) (lf 7449485359) (lf 7449485359)) (node (lf 99740291233317385788735498) (lf 8634112159970596012096) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438225983) (lf 7969669056758351577100) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1543675923) (lf 125353654517850) (lf 7453367402570055188518) (lf 1543675923)) (node (lf 99517749035156) (lf 1026915281496997932) (lf 99517749035156) (lf 99517749035156)) (node (lf 103367511432038939215151174) (lf 1117018059967332436) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178801) (lf 7453376395475658784780) (lf 3178801) (lf 3178801))) (node (node (lf 1279039888305635348) (lf 1053942375476805660) (lf 8191327247407931654200) (lf 1279039888305635348)) (node (lf 1414164371814563866) (lf 9150611980239078457396) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122060287901856) (lf 720658412878430230) (lf 122060287901856) (lf 122060287901856)) (node (lf 3473755) (lf 7674638249566820237332) (lf 3473755) (lf 3473755))) (node (node (lf 1026919682161262724) (lf 94566456066088) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1613893) (lf 9150449853951027707962) (lf 1613893) (lf 1613893)) (node (lf 129207851638955) (lf 828759097586679856) (lf 129207851638955) (lf 129207851638955)) (node (lf 125353654517788) (lf 7231979443291280621590) (lf 125353654517788) (lf 125353654517788))))) (node (node (node (node (lf 155659) (lf 136348502523944) (lf 7969714100451206758426) (lf 155659)) (node (lf 31339370061861) (lf 1053942375476805672) (lf 31339370061861) (lf 31339370061861)) (node (lf 98531217821735768159698950) (lf 8486466146488078221370) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1712305) (lf 909834885995774020) (lf 1712305) (lf 1712305))) (node (node (lf 81000834017446539126980612) (lf 105558753935371) (lf 7453277329477995986980) (lf 81000834017446539126980612)) (node (lf 35737416605737) (lf 9150395803058917769260) (lf 35737416605737) (lf 35737416605737)) (node (lf 6375989319) (lf 8486466154184659615816) (lf 6375989319) (lf 6375989319)) (node (lf 3211535) (lf 7305631306099873546252) (lf 3211535) (lf 3211535))) (node (node (lf 10000416900) (lf 128651317035019) (lf 7674755355251759988778) (lf 10000416900)) (node (lf 100617327796375) (lf 837768495193604148) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061472918) (lf 1117019159478976602) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211583) (lf 6789095454835348815892) (lf 3211583) (lf 3211583))) (node (node (lf 12819095707) (lf 109957203165212) (lf 8191264204709729747014) (lf 12819095707)) (node (lf 96114251522628260181950494) (lf 8412580088802280210486) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 195719848296484) (lf 936833394015862810) (lf 195719848296484) (lf 195719848296484)) (node (lf 3457387) (lf 7453376399873705295892) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597579) (lf 819754097288069172) (lf 8191183115727181119514) (lf 1597579)) (node (lf 129205167055019) (lf 1116998268757737512) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933703852101) (lf 8486403099391829803072) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023543) (lf 1071971069651173456) (lf 2023543) (lf 2023543))) (node (node (lf 1433739) (lf 1026930675532202056) (lf 8781532974780047196196) (lf 1433739)) (node (lf 3691421747) (lf 864785692495446060) (lf 3691421747) (lf 3691421747)) (node (lf 1513254010252525584) (lf 126450682986572) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 3473693) (lf 7453232280287582666764) (lf 3473693) (lf 3473693))) (node (node (lf 2214780949) (lf 900814488306286620) (lf 7453376415266868084784) (lf 2214780949)) (node (lf 4362543159) (lf 8486403092794760036404) (lf 4362543159) (lf 4362543159)) (node (lf 16711885001) (lf 720652915320291340) (lf 16711885001) (lf 16711885001)) (node (lf 3408201) (lf 7453205263087864905748) (lf 3408201) (lf 3408201))) (node (node (lf 2885984291) (lf 8456405020) (lf 2885984291) (lf 2885984291)) (node (lf 35738356228129) (lf 100064014467126) (lf 35738356228129) (lf 35738356228129)) (node (lf 16577781959) (lf 765702105733611556) (lf 16577781959) (lf 16577781959)) (node (lf 3449251) (lf 7010501420816051503126) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000375941) (lf 837769595577647158) (lf 7010555469509138186272) (lf 10000375941)) (node (lf 97318390292645) (lf 117653516222504) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564270277) (lf 8486466149786613104704) (lf 14564270277) (lf 14564270277)) (node (lf 16577650871) (lf 7969660049559096819724) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731940489) (lf 126452897726548) (lf 7453313359374526644262) (lf 9731940489)) (node (lf 1387139475112869924) (lf 1035922479140995116) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 117661905731730) (lf 126452293746764) (lf 117661905731730) (lf 117661905731730)) (node (lf 3522857) (lf 7969822179145682452492) (lf 3522857) (lf 3522857))) (node (node (lf 85231410240267290920763402) (lf 1035926877187244060) (lf 7969876246530466807864) (lf 85231410240267290920763402)) (node (lf 136901614297269) (lf 963869282344288308) (lf 136901614297269) (lf 136901614297269)) (node (lf 14967038111) (lf 747678911131074580) (lf 14967038111) (lf 14967038111)) (node (lf 3375445) (lf 6789149498030877360148) (lf 3375445) (lf 3375445))) (node (node (lf 55528894341157) (lf 136347898544156) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033730115) (lf 9150611981338590085174) (lf 5033730115) (lf 5033730115)) (node (lf 2040009) (lf 909818393321357350) (lf 2040009) (lf 2040009)) (node (lf 100064618266652) (lf 7231916392896497319958) (lf 100064618266652) (lf 100064618266652)))) (node (node (node (lf 900799099506311300) (lf 100064618856502) (lf 7969885240535582031904) (lf 900799099506311300)) (node (lf 4228243495) (lf 125352782102568) (lf 4228243495) (lf 4228243495)) (node (lf 1053955576127045770) (lf 1053947874377547840) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 991297) (lf 6272586616372495335436) (lf 991297) (lf 991297))) (node (node (lf 10403094675) (lf 136348770959450) (lf 7674755353052736733222) (lf 10403094675)) (node (lf 34638441930775) (lf 1116987274044571692) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610110881991) (lf 126452293746772) (lf 122610110881991) (lf 122610110881991)) (node (lf 3375413) (lf 7969903243938975268876) (lf 3375413) (lf 3375413))) (node (node (lf 1302559) (lf 900822184887795740) (lf 7674728344649111994430) (lf 1302559)) (node (lf 105015911276699) (lf 9150639001836842729524) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181492323) (lf 792716006916489238) (lf 7181492323) (lf 7181492323)) (node (lf 3318163) (lf 7305739396888977145876) (lf 3318163) (lf 3318163))) (node (node (lf 56627600613411) (lf 98961147199528) (lf 56627600613411) (lf 56627600613411)) (node (lf 55531042054213) (lf 7896107285733515526202) (lf 55531042054213) (lf 55531042054213)) (node (lf 129207784521898) (lf 936845488643768368) (lf 129207784521898) (lf 129207784521898)) (node (lf 9060728860) (lf 7969849206241004863510) (lf 9060728860) (lf 9060728860))))) (node (node (node (node (lf 548899) (lf 8456044555) (lf 6272640667264605274138) (lf 548899)) (node (lf 1333096279248805924) (lf 900822184887795752) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 118211393151171) (lf 102263037837370) (lf 118211393151171) (lf 118211393151171)) (node (lf 974899) (lf 1071964472581406788) (lf 974899) (lf 974899))) (node (node (lf 79174300680324) (lf 1026926274868150283) (lf 7305739405685070168100) (lf 79174300680324)) (node (lf 11215841098488869093392) (lf 7379517379178834346028) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027448519) (lf 1026930672914874440) (lf 14027448519) (lf 14027448519)) (node (lf 3326223) (lf 6125057699778824273932) (lf 3326223) (lf 3326223))) (node (node (lf 12080816260) (lf 94560953106460) (lf 7010591507102250238000) (lf 12080816260)) (node (lf 7010591510958326464662) (lf 7896071253637961613364) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882133) (lf 136347898544218) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326271) (lf 7453178241490100633620) (lf 3326271) (lf 3326271))) (node (node (lf 14966841503) (lf 1117002666804314140) (lf 8191291228506517274698) (lf 14966841503)) (node (lf 106115691372719) (lf 864791192469504054) (lf 106115691372719) (lf 106115691372719)) (node (lf 125909249589412) (lf 747685508200841248) (lf 125909249589412) (lf 125909249589412)) (node (lf 3285391) (lf 8191264177221939052564) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 900818890580885556) (lf 7453376403172240179226) (lf 7158066364012550996100)) (node (lf 8633913991695816810634) (lf 963880277192015912) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1477229061658452036) (lf 105558754033728) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 8121147447) (lf 5682263784414951669772) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695879) (lf 109960223506504) (lf 7969903257133114802212) (lf 1695879)) (node (lf 12550840499) (lf 900814489111822380) (lf 12550840499) (lf 12550840499)) (node (lf 1712335) (lf 1026938369496236108) (lf 1712335) (lf 1712335)) (node (lf 3277089) (lf 7231889365801174908940) (lf 3277089) (lf 3277089))) (node (node (lf 5972959255) (lf 1026915279751708700) (lf 8191264192615101841456) (lf 5972959255)) (node (lf 8120639543) (lf 98961684267060) (lf 8120639543) (lf 8120639543)) (node (lf 1558297154224275530) (lf 792710509358350348) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195211) (lf 8781370836397368541204) (lf 3195211) (lf 3195211))) (node (node (lf 12013838499) (lf 125351037190172) (lf 12013838499) (lf 12013838499)) (node (lf 11806208975238511067168) (lf 1053942375477051446) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 127008828350631) (lf 882795696045457444) (lf 127008828350631) (lf 127008828350631)) (node (lf 3187075) (lf 7010510428015306260502) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 100064886882358) (lf 7674638256163890004000) (lf 13221666949)) (node (lf 96768634470564) (lf 128649974677544) (lf 96768634470564) (lf 96768634470564)) (node (lf 119311039013001) (lf 1026926274868363328) (lf 119311039013001) (lf 119311039013001)) (node (lf 1693419988264353848) (lf 6051207673089068548108) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 10805715081) (lf 136348770959444) (lf 8781478932684030279718) (lf 10805715081)) (node (lf 1387139475112755220) (lf 8412679162496524402732) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1531270608053633044) (lf 117653784674388) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260715) (lf 7305766414088694906892) (lf 3260715) (lf 3260715))) (node (node (lf 86871821664394) (lf 837769590141796380) (lf 7969885253729721565240) (lf 86871821664394)) (node (lf 1116998273120780468) (lf 963869284760207412) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1826977) (lf 882786899952435220) (lf 1826977) (lf 1826977)) (node (lf 3490133) (lf 7453232284685629177876) (lf 3490133) (lf 3490133))) (node (node (lf 125906229436579) (lf 864785690750451752) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161584323) (lf 9150639002936354357302) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545429098570) (lf 1071947979906990118) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 109960491499548) (lf 7969786155846221561878) (lf 109960491499548) (lf 109960491499548)))) (node (node (node (lf 106507) (lf 102263910203450) (lf 6272640672762163413028) (lf 106507)) (node (lf 11879702695) (lf 128651317035048) (lf 11879702695) (lf 11879702695)) (node (lf 44535388872717) (lf 109957203198024) (lf 44535388872717) (lf 44535388872717)) (node (lf 3318163) (lf 7231817308207136849932) (lf 3318163) (lf 3318163))) (node (node (lf 12013723795) (lf 1117018060974129252) (lf 8191327237512327004198) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 819754093865517108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 1026938369496268886) (lf 135804250415255) (lf 135804250415255)) (node (lf 3506485) (lf 5903633724897170210836) (lf 3506485) (lf 3506485))) (node (node (lf 6375612447) (lf 105558217064476) (lf 7674737351848366751806) (lf 6375612447)) (node (lf 104466155454618) (lf 7379535399074901999670) (lf 104466155454618) (lf 104466155454618)) (node (lf 15369789603) (lf 891795198718820374) (lf 15369789603) (lf 15369789603)) (node (lf 3424613) (lf 8191183112428646236180) (lf 3424613) (lf 3424613))) (node (node (lf 88859811084653856798556166) (lf 1026919677798285352) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 109964384813188) (lf 900822188511789114) (lf 109964384813188) (lf 109964384813188)) (node (lf 13503516619794991923246) (lf 891813890416492600) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 98965375057960) (lf 7674728322658879438870) (lf 98965375057960) (lf 98965375057960))))) (node (node (node (node (lf 1204357) (lf 837764098019508268) (lf 6789167515727921758234) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 900825483422728232) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8486430125394151096454) (lf 1035930177333149754) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1666396739890462770) (lf 999907978054975558) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 647185) (lf 1116998270033264704) (lf 7231979450987862016036) (lf 647185)) (node (lf 11879702701) (lf 819749698637578284) (lf 11879702701) (lf 11879702701)) (node (lf 14966972619) (lf 8634103157169387765832) (lf 14966972619) (lf 14966972619)) (node (lf 3490073) (lf 7231862344203410636812) (lf 3490073) (lf 3490073))) (node (node (lf 118208171532435) (lf 5637472284) (lf 7969822198936891752496) (lf 118208171532435)) (node (lf 9076653869361651826838) (lf 8633941016587685855284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901719) (lf 1053967665586847844) (lf 8120901719) (lf 8120901719)) (node (lf 3195205) (lf 8781343814799604269076) (lf 3195205) (lf 3195205))) (node (node (lf 35736342749213) (lf 128649974611996) (lf 35736342749213) (lf 35736342749213)) (node (lf 7084410014100092207262) (lf 8412616117599299239990) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 13208400242012121219110) (lf 855771899257929760) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359091) (lf 7453178242589612261398) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630618117) (lf 98962086723595) (lf 6789140497428692369440) (lf 4630618117)) (node (lf 26941055131685) (lf 1053952271081603112) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514274869385) (lf 105559156752448) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798679) (lf 6272559594774731063308) (lf 7986798679) (lf 7986798679))) (node (node (lf 7600842271574581133446) (lf 126450682920967) (lf 7231889380094826070054) (lf 7600842271574581133446)) (node (lf 12282388643) (lf 8486403088396713525292) (lf 12282388643) (lf 12282388643)) (node (lf 1712273) (lf 125351037190220) (lf 1712273) (lf 1712273)) (node (lf 3211559) (lf 7231916387398939181068) (lf 3211559) (lf 3211559))) (node (node (lf 5973155861) (lf 94566456066076) (lf 7305766438277950718008) (lf 5973155861)) (node (lf 3825639465) (lf 98964502839348) (lf 3825639465) (lf 3825639465)) (node (lf 1826911) (lf 891789701160681484) (lf 1826911) (lf 1826911)) (node (lf 3457357) (lf 6789140490831622602772) (lf 3457357) (lf 3457357))) (node (node (lf 15235080355) (lf 1053967664244621340) (lf 15235080355) (lf 15235080355)) (node (lf 106115288670369) (lf 8412679167994082541622) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892581) (lf 972867688593031204) (lf 1892581) (lf 1892581)) (node (lf 3383707) (lf 7674593214670058078230) (lf 3383707) (lf 3383707)))) (node (node (node (lf 319495) (lf 963870384875814966) (lf 7453313356075991760928) (lf 319495)) (node (lf 1433647) (lf 1026938369496236072) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 8486529200181396406336) (lf 1663051) (lf 1663051)) (node (lf 136905708208312) (lf 7010438364923710062604) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 14027071633) (lf 1035945571099918422) (lf 7674701309857208188966) (lf 14027071633)) (node (lf 101716973625493) (lf 1116987273641672748) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775720983) (lf 136347495645268) (lf 52232775720983) (lf 52232775720983)) (node (lf 3440941) (lf 8191210129628363997196) (lf 3440941) (lf 3440941))) (node (node (lf 18143888236565) (lf 100061195714588) (lf 8781560007372927746104) (lf 18143888236565)) (node (lf 1531963) (lf 1116991671688183860) (lf 1531963) (lf 1531963)) (node (lf 1777873) (lf 972858892500008980) (lf 1777873) (lf 1777873)) (node (lf 3424599) (lf 7231889370199221420052) (lf 3424599) (lf 3424599))) (node (node (lf 125906229436549) (lf 1026915279751708712) (lf 125906229436549) (lf 125906229436549)) (node (lf 15235342531) (lf 864793388674187322) (lf 15235342531) (lf 15235342531)) (node (lf 13355938164155175485482) (lf 909820592344612906) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 9328820252) (lf 7453313350578433622038) (lf 9328820252) (lf 9328820252)))) (node (node (node (lf 1155211) (lf 1053944576715079738) (lf 8191102056431446442020) (lf 1155211)) (node (lf 12819226795) (lf 7084360466799689891884) (lf 12819226795) (lf 12819226795)) (node (lf 1695823) (lf 109959619117128) (lf 1695823) (lf 1695823)) (node (lf 3383707) (lf 7969687071156861091852) (lf 3383707) (lf 3383707))) (node (node (lf 7748434236364146507923) (lf 125352782102539) (lf 7010591503803715354666) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 8486322028001467220020) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653068487) (lf 9150611998930776129622) (lf 135804653068487) (lf 135804653068487)) (node (lf 3424567) (lf 6789077440436839301140) (lf 3424567) (lf 3424567))) (node (node (lf 4228112407) (lf 1026926274868150300) (lf 7969903271426765963326) (lf 4228112407)) (node (lf 1564735) (lf 8486340043499488362550) (lf 1564735) (lf 1564735)) (node (lf 15772442819) (lf 999881589775908886) (lf 15772442819) (lf 15772442819)) (node (lf 3359079) (lf 7453340371076686266388) (lf 3359079) (lf 3359079))) (node (node (lf 819750800901554310) (lf 98964502642728) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125357748953220) (lf 1116994970222952506) (lf 125357748953220) (lf 125357748953220)) (node (lf 16040943847) (lf 999900281473581112) (lf 16040943847) (lf 16040943847)) (node (lf 109955994943499) (lf 6125039693076896153626) (lf 109955994943499) (lf 109955994943499)))))) (node (node (node (node (node (lf 155653) (lf 9328869416) (lf 7305631313796454940698) (lf 155653)) (node (lf 26940786663461) (lf 100061195714600) (lf 26940786663461) (lf 26940786663461)) (node (lf 98530627489893313900199942) (lf 1116994970223018042) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1076488969238724782) (lf 936853185225162814) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 42334217805837) (lf 900825487650652224) (lf 7010555471708161441828) (lf 42334217805837)) (node (lf 1450033) (lf 8412526040109193527340) (lf 1450033) (lf 1450033)) (node (lf 5302214727) (lf 1117002666804412488) (lf 5302214727) (lf 5302214727)) (node (lf 3293453) (lf 6789122472035066576908) (lf 3293453) (lf 3293453))) (node (node (lf 5704687637) (lf 126452897923174) (lf 8781505956480817807402) (lf 5704687637)) (node (lf 135802102669479) (lf 7896044232040197341236) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191327264458147414166) (lf 1117010363788755030) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3440955) (lf 6051225691885624573972) (lf 3440955) (lf 3440955))) (node (node (lf 12819112095) (lf 109956263641116) (lf 7969903274725300846660) (lf 12819112095)) (node (lf 69823216705591) (lf 864791189650931766) (lf 69823216705591) (lf 69823216705591)) (node (lf 195719848542244) (lf 855768600723046426) (lf 195719848542244) (lf 195719848542244)) (node (lf 3359083) (lf 7674728321559367811092) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597575) (lf 1116987273641295883) (lf 7231952423892539605018) (lf 1597575)) (node (lf 102815948431523) (lf 1026926274868150312) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535120453701) (lf 7896107289032050409536) (lf 44535120453701) (lf 44535120453701)) (node (lf 1859763) (lf 1071967771116290122) (lf 1859763) (lf 1859763))) (node (node (lf 1433745) (lf 963880277192015879) (lf 7305793448880598712356) (lf 1433745)) (node (lf 12953460881) (lf 837764097147093036) (lf 12953460881) (lf 12953460881)) (node (lf 1712209) (lf 9150639012831959007304) (lf 1712209) (lf 1712209)) (node (lf 3326235) (lf 6789149493632830849036) (lf 3326235) (lf 3326235))) (node (node (lf 963870385950048390) (lf 810742494416699420) (lf 7969849220534656024624) (lf 963870385950048390)) (node (lf 3825655861) (lf 7896107282434980642868) (lf 3825655861) (lf 3825655861)) (node (lf 14564384969) (lf 1117021358905032810) (lf 14564384969) (lf 14564384969)) (node (lf 3260743) (lf 7010483405318030360596) (lf 3260743) (lf 3260743))) (node (node (lf 105563922088080) (lf 125351037141020) (lf 105563922088080) (lf 105563922088080)) (node (lf 860289795624386718) (lf 100061598548022) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 16577847527) (lf 972865489569775648) (lf 16577847527) (lf 16577847527)) (node (lf 3375481) (lf 6272631657866327261206) (lf 3375481) (lf 3375481)))) (node (node (node (lf 10000343173) (lf 1116991672963498036) (lf 7453232291282698944544) (lf 10000343173)) (node (lf 1351106279510458404) (lf 128649974612008) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13490512009) (lf 105561572671552) (lf 13490512009) (lf 13490512009)) (node (lf 16712130743) (lf 7305577262904345001996) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288604689) (lf 136348770959436) (lf 7010591501604692099110) (lf 3288604689)) (node (lf 1482805) (lf 963864884029325356) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 1117018059967332428) (lf 6107619411) (lf 6107619411)) (node (lf 3375401) (lf 7305739392490930634764) (lf 3375401) (lf 3375401))) (node (node (lf 1269787) (lf 963869282075574300) (lf 7305793459875714990136) (lf 1269787)) (node (lf 8120705081) (lf 1053941275965423668) (lf 8120705081) (lf 8120705081)) (node (lf 12913288357382309134366) (lf 693635715602530324) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3260753) (lf 8191093040436098662420) (lf 3260753) (lf 3260753))) (node (node (lf 29140078370853) (lf 126452293746716) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115221553312) (lf 1116992771199811638) (lf 106115221553312) (lf 106115221553312)) (node (lf 2040037) (lf 855775197792813094) (lf 2040037) (lf 2040037)) (node (lf 94567328481308) (lf 7453250300183650320406) (lf 94567328481308) (lf 94567328481308)))) (node (node (node (lf 1630343) (lf 1116992772206690358) (lf 7969849211738563002400) (lf 1630343)) (node (lf 3154468903) (lf 136347495645224) (lf 3154468903) (lf 3154468903)) (node (lf 113263322349706) (lf 9150620994035402981440) (lf 113263322349706) (lf 113263322349706)) (node (lf 14093884494345342271550) (lf 8191029985643268849676) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1812111379) (lf 128652189450330) (lf 7969876236634862157862) (lf 1812111379)) (node (lf 101167217803412) (lf 9150620983040286703660) (lf 101167217803412) (lf 101167217803412)) (node (lf 103367511432038939215151126) (lf 125352782102612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211569) (lf 7674737324360576057356) (lf 3211569) (lf 3211569))) (node (node (lf 1279039888305635340) (lf 1116992771199516700) (lf 8781623057767711047736) (lf 1279039888305635340)) (node (lf 1414162721943142426) (lf 1026919679543509044) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1859683) (lf 738672811387944982) (lf 1859683) (lf 1859683)) (node (lf 3490139) (lf 7969786154746709934100) (lf 3490139) (lf 3490139))) (node (node (lf 8412526040113556504708) (lf 819754091852234792) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042021443) (lf 864793391492759610) (lf 55531042021443) (lf 55531042021443)) (node (lf 130857656139978) (lf 882802293115224112) (lf 130857656139978) (lf 130857656139978)) (node (lf 128652189450268) (lf 7305766419586253045782) (lf 128652189450268) (lf 128652189450268))))) (node (node (node (node (lf 286731) (lf 136347495235595) (lf 6272631660065350516762) (lf 286731)) (node (lf 10920724719606218145828) (lf 1116992771199516712) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 118210990497987) (lf 9150548933142830039098) (lf 118210990497987) (lf 118210990497987)) (node (lf 15973613744) (lf 936856483760046148) (lf 15973613744) (lf 15973613744))) (node (node (lf 81000834017453136398098442) (lf 963875882433953856) (lf 7969786163542802956324) (lf 81000834017453136398098442)) (node (lf 26941055115281) (lf 810742499382820908) (lf 26941055115281) (lf 26941055115281)) (node (lf 7449731143) (lf 8634040106774604464200) (lf 7449731143) (lf 7449731143)) (node (lf 3244303) (lf 7453205258689818394636) (lf 3244303) (lf 3244303))) (node (node (lf 12080816274) (lf 128652189614186) (lf 7969903260431649685546) (lf 12080816274)) (node (lf 105015642742935) (lf 7379562419573154644020) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798001593970114710) (lf 126452293746778) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244351) (lf 7010456383720266088468) (lf 3244351) (lf 3244351))) (node (node (lf 14966579355) (lf 1026930672914726940) (lf 8781560015069509140550) (lf 14966579355)) (node (lf 106115691405495) (lf 8486367065097252634678) (lf 106115691405495) (lf 106115691405495)) (node (lf 15369789637) (lf 972862191034892314) (lf 15369789637) (lf 15369789637)) (node (lf 3506539) (lf 7969885233938512265236) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1335443) (lf 819754097556504628) (lf 7453340374375221149722) (lf 1335443)) (node (lf 129205167022243) (lf 105561572507688) (lf 129205167022243) (lf 129205167022243)) (node (lf 12101460473106039095364) (lf 8633977051981774651456) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 8523817079) (lf 999917873659625560) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695883) (lf 1035937874518523976) (lf 7969885242734605287460) (lf 1695883)) (node (lf 3959857203) (lf 8412580083304722071596) (lf 3959857203) (lf 3959857203)) (node (lf 1513254010252492816) (lf 128649974677580) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3490077) (lf 8191102043237306908684) (lf 3490077) (lf 3490077))) (node (node (lf 3825393685) (lf 94563100622876) (lf 8781541988576371720240) (lf 3825393685)) (node (lf 66524816023607) (lf 8633977045384704884788) (lf 66524816023607) (lf 66524816023607)) (node (lf 136354006221000) (lf 738667313829806092) (lf 136354006221000) (lf 136354006221000)) (node (lf 3457353) (lf 7674566191972782178324) (lf 3457353) (lf 3457353))) (node (node (lf 2886000675) (lf 117653784674332) (lf 2886000675) (lf 2886000675)) (node (lf 35738356162593) (lf 963870381587464246) (lf 35738356162593) (lf 35738356162593)) (node (lf 15503777959) (lf 792723703497883684) (lf 15503777959) (lf 15503777959)) (node (lf 3473785) (lf 7453223278585886048278) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11074117765) (lf 864791193341919286) (lf 7231916398394055458848) (lf 11074117765)) (node (lf 95119232770189) (lf 6040485928) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502109321) (lf 8634040102376557953088) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117028512710705334) (lf 8191020978444014092300) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10805715085) (lf 128652189450324) (lf 7674674288259443916838) (lf 10805715085)) (node (lf 1387139475112869908) (lf 1053936877918912556) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 48933972254741) (lf 1117021358502264908) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162411) (lf 8191183108030599725068) (lf 3162411) (lf 3162411))) (node (node (lf 85232590831888008332066826) (lf 1053941275965161500) (lf 8191237175415384080440) (lf 85232590831888008332066826)) (node (lf 136902151184567) (lf 8486466143189543338036) (lf 136902151184567) (lf 136902151184567)) (node (lf 122609909481630) (lf 792714907404861460) (lf 122609909481630) (lf 122609909481630)) (node (lf 3391829) (lf 7010510426915794632724) (lf 3391829) (lf 3391829))) (node (node (lf 88253503491431971867082756) (lf 810742494416699432) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5033746499) (lf 1026920779055136822) (lf 5033746499) (lf 5033746499)) (node (lf 136354878750920) (lf 936839991085629478) (lf 136354878750920) (lf 136354878750920)) (node (lf 100064886702108) (lf 7305703369191469744150) (lf 100064886702108) (lf 100064886702108)))) (node (node (node (lf 109960357789828) (lf 100064887291958) (lf 8781541979780278698016) (lf 109960357789828)) (node (lf 7449468967) (lf 1117019159478976552) (lf 7449468967) (lf 7449468967)) (node (lf 44535388921925) (lf 1116998269160849472) (lf 44535388921925) (lf 44535388921925)) (node (lf 3187075) (lf 6493947545257412608012) (lf 3187075) (lf 3187075))) (node (node (lf 12013707411) (lf 9060728922) (lf 7969903258232626429990) (lf 12013707411)) (node (lf 31339772698647) (lf 7084369478396991160372) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881943) (lf 1117021358502264916) (lf 122610110881943) (lf 122610110881943)) (node (lf 3391797) (lf 8191264172823892541452) (lf 3391797) (lf 3391797))) (node (node (lf 2214846491) (lf 1116994970222805020) (lf 7969876249829001691198) (lf 2214846491)) (node (lf 105015911211163) (lf 1053941277307781172) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504023779) (lf 828744803935518742) (lf 15504023779) (lf 15504023779)) (node (lf 3514795) (lf 7453313349478921994260) (lf 3514795) (lf 3514795))) (node (node (lf 56628003282983) (lf 98961684070440) (lf 56628003282983) (lf 56628003282983)) (node (lf 55531042086981) (lf 8412616119798322495546) (lf 55531042086981) (lf 55531042086981)) (node (lf 1957999) (lf 972874285662797872) (lf 1957999) (lf 1957999)) (node (lf 8455946251) (lf 8191210135125922136086) (lf 8455946251) (lf 8455946251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9329164328) (lf 6789149501329412243482) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 102260219002920) (lf 1400875) (lf 1400875)) (node (lf 127008023044291) (lf 9150611983537613340730) (lf 127008023044291) (lf 127008023044291)) (node (lf 811091) (lf 909835985507401798) (lf 811091) (lf 811091))) (node (node (lf 94567664820362) (lf 1026926277485690944) (lf 7453313358275015016484) (lf 94567664820362)) (node (lf 11215908654132681342992) (lf 819749695819005996) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966989007) (lf 1117002666804461640) (lf 14966989007) (lf 14966989007)) (node (lf 3227927) (lf 6272631652368769122316) (lf 3227927) (lf 3227927))) (node (node (lf 1237015) (lf 98959536488476) (lf 7305739412282139934768) (lf 1237015)) (node (lf 9076653869361651925158) (lf 864790090541957172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401685) (lf 9150621013826612281444) (lf 5973401685) (lf 5973401685)) (node (lf 3350935) (lf 7674539170375017906196) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627843104918) (lf 109959619084316) (lf 8781587038866296668234) (lf 8191210140627843104918)) (node (lf 106115691372703) (lf 900819986133090358) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892455) (lf 765699906710356000) (lf 1892455) (lf 1892455)) (node (lf 3309935) (lf 8781559987581718446100) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1089541) (lf 98961684070411) (lf 7674755346455666966554) (lf 1089541)) (node (lf 8633913990596238000266) (lf 109957203165224) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912455614661) (lf 1116998268757835840) (lf 114912455614661) (lf 114912455614661)) (node (lf 8523800679) (lf 5903624713299868942348) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433759) (lf 109960491941960) (lf 8191327236412815376420) (lf 1433759)) (node (lf 12148170915) (lf 7896107278036934131756) (lf 12148170915) (lf 12148170915)) (node (lf 1712329) (lf 1035945568885194828) (lf 1712329) (lf 1712329)) (node (lf 3195173) (lf 7453250294686092181516) (lf 3195173) (lf 3195173))) (node (node (lf 5973155863) (lf 1035922479140667420) (lf 8191327243009885143088) (lf 5973155863)) (node (lf 35737953542185) (lf 1035926877187440692) (lf 35737953542185) (lf 35737953542185)) (node (lf 1558297154224275482) (lf 828739306377379852) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260747) (lf 6125057704176870785044) (lf 3260747) (lf 3260747))) (node (node (lf 15235063971) (lf 136347495645212) (lf 15235063971) (lf 15235063971)) (node (lf 106115691389105) (lf 1116992771199762486) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805726941383) (lf 891802895300214820) (lf 135805726941383) (lf 135805726941383)) (node (lf 3219847) (lf 7231871356900223533078) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 100064618512438) (lf 7969786161343779700768) (lf 13221798021)) (node (lf 96768634470540) (lf 136347495596072) (lf 96768634470540) (lf 96768634470540)) (node (lf 14027399305) (lf 1053947873035239488) (lf 14027399305) (lf 14027399305)) (node (lf 16712130777) (lf 6124994649384040972300) (lf 16712130777) (lf 16712130777))) (node (node (lf 11879456905) (lf 9060728916) (lf 7231979452087373643814) (lf 11879456905)) (node (lf 101716973740197) (lf 9150548925446248644652) (lf 101716973740197) (lf 101716973740197)) (node (lf 1531272257522401300) (lf 1035945568885194836) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3309867) (lf 7453340366678639755276) (lf 3309867) (lf 3309867))) (node (node (lf 102265185853578) (lf 864791188308672540) (lf 8781541992974418231352) (lf 102265185853578)) (node (lf 136351858475188) (lf 1026919677798596660) (lf 136351858475188) (lf 136351858475188)) (node (lf 14967054545) (lf 891794099207192596) (lf 14967054545) (lf 14967054545)) (node (lf 3539285) (lf 7674593213570546450452) (lf 3539285) (lf 3539285))) (node (node (lf 99517413499013) (lf 900814488306286632) (lf 99517413499013) (lf 99517413499013)) (node (lf 15235326147) (lf 1053942376819408950) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545429098538) (lf 792727002032767018) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 5100503051) (lf 8781442895090918227990) (lf 5100503051) (lf 5100503051)))) (node (node (node (lf 221195) (lf 963872584167505978) (lf 6789149506826970382372) (lf 221195)) (node (lf 12819243183) (lf 136347898544168) (lf 12819243183) (lf 12819243183)) (node (lf 1495239061920104516) (lf 1026930672914759752) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3449251) (lf 7305604284502109274124) (lf 3449251) (lf 3449251))) (node (node (lf 14161207443) (lf 1117018059967332363) (lf 7010555475006696325162) (lf 14161207443)) (node (lf 93696104703966975552176150) (lf 7896026217641687826484) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122609976631495) (lf 1117010363385856086) (lf 122609976631495) (lf 122609976631495)) (node (lf 3522869) (lf 6051207677487115059220) (lf 3522869) (lf 3522869))) (node (node (lf 2080595991) (lf 105558753935388) (lf 7969885257028256448574) (lf 2080595991)) (node (lf 104466155389082) (lf 837769591886659638) (lf 104466155389082) (lf 104466155389082)) (node (lf 15772475619) (lf 909809597228335126) (lf 15772475619) (lf 15772475619)) (node (lf 3457381) (lf 8781478922788425629716) (lf 3457381) (lf 3457381))) (node (node (lf 88859811120685952419553286) (lf 1035926877187244072) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1026930679425286276) (lf 102260219150394) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13503584176538449985582) (lf 909828288926007352) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 100064618266664) (lf 7969885235038023893014) (lf 100064618266664) (lf 100064618266664))))) (node (node (node (node (lf 1335429) (lf 94567328809004) (lf 7010528444612839030810) (lf 1335429)) (node (lf 90068884532267570048622602) (lf 105558217064488) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8486466154191170060422) (lf 9150639005135377612858) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2023651) (lf 1071965572093034566) (lf 2023651) (lf 2023651))) (node (node (lf 81605370723245044590002182) (lf 105562176995392) (lf 7305766427282834440228) (lf 81605370723245044590002182)) (node (lf 12953460911) (lf 7084387488397454164012) (lf 12953460911) (lf 12953460911)) (node (lf 16040714443) (lf 9150611991234194735176) (lf 16040714443) (lf 16040714443)) (node (lf 3522841) (lf 7453223273088327909388) (lf 3522841) (lf 3522841))) (node (node (lf 118209782145171) (lf 6040125468) (lf 7231979457584931782704) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 9150449850652492824628) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865737) (lf 1117018060370149476) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227973) (lf 6051252713483388846100) (lf 3227973) (lf 3227973))) (node (node (lf 4362346525) (lf 136347495530524) (lf 4362346525) (lf 4362346525)) (node (lf 864796144299327662) (lf 8486403093894271664182) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 13208400238163494748198) (lf 882793497022201888) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391859) (lf 8191048005539336503318) (lf 3391859) (lf 3391859)))) (node (node (node (lf 2483200005) (lf 1026919680415924276) (lf 7010501426313609642016) (lf 2483200005)) (node (lf 26941055131661) (lf 1117002666804314152) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027399367) (lf 1026926274868314176) (lf 14027399367) (lf 14027399367)) (node (lf 7986798647) (lf 6493920523659648335884) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187857) (lf 128652189450316) (lf 7453250308979743342630) (lf 1187857)) (node (lf 12282388627) (lf 9150485875051465343020) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 136347495645260) (lf 1728595) (lf 1728595)) (node (lf 3227943) (lf 7453277316283856453644) (lf 3227943) (lf 3227943))) (node (node (lf 5973155873) (lf 819754091852234780) (lf 7453340390867895566392) (lf 5973155873)) (node (lf 66524279119913) (lf 963869282075836468) (lf 66524279119913) (lf 66524279119913)) (node (lf 69825364451415) (lf 909804099670196236) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490125) (lf 7010501419716539875348) (lf 3490125) (lf 3490125))) (node (node (lf 12013887651) (lf 1117018059967332380) (lf 12013887651) (lf 12013887651)) (node (lf 106115624272048) (lf 8486466144289054965814) (lf 106115624272048) (lf 106115624272048)) (node (lf 16711999717) (lf 999889286357303332) (lf 16711999717) (lf 16711999717)) (node (lf 3473791) (lf 7969741119849947774998) (lf 3473791) (lf 3473791)))) (node (node (node (lf 581639) (lf 100064886997046) (lf 7674674284960909033504) (lf 581639)) (node (lf 3288719403) (lf 1035945568885194792) (lf 3288719403) (lf 3288719403)) (node (lf 58829979623499) (lf 8634103152771341254720) (lf 58829979623499) (lf 58829979623499)) (node (lf 8523735135) (lf 7231799293808627335180) (lf 8523735135) (lf 8523735135))) (node (node (lf 14027202705) (lf 1053959969877868630) (lf 7969849215037097885734) (lf 14027202705)) (node (lf 101167217918116) (lf 94566456442924) (lf 101167217918116) (lf 101167217918116)) (node (lf 48934106488855) (lf 8456454228) (lf 48934106488855) (lf 48934106488855)) (node (lf 3457325) (lf 7305793435686459179020) (lf 3457325) (lf 3457325))) (node (node (lf 18143888236557) (lf 963870381587218460) (lf 7969930289725995352120) (lf 18143888236557)) (node (lf 34638576050203) (lf 98964502954036) (lf 34638576050203) (lf 34638576050203)) (node (lf 1777825) (lf 999880490264281108) (lf 1777825) (lf 1777825)) (node (lf 3490135) (lf 7453250299084138692628) (lf 3490135) (lf 3490135))) (node (node (lf 810742502000967812) (lf 1035922479140667432) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14161633475) (lf 7896071256936496496698) (lf 14161633475) (lf 14161633475)) (node (lf 131407411962059) (lf 936842190108885034) (lf 131407411962059) (lf 131407411962059)) (node (lf 117657073008668) (lf 7674674279463350894614) (lf 117657073008668) (lf 117657073008668)))) (node (node (node (lf 1269899) (lf 1116994970222805003) (lf 7010528450110397169700) (lf 1269899)) (node (lf 16040452267) (lf 7379508371979579588652) (lf 16040452267) (lf 16040452267)) (node (lf 5436465227) (lf 963880277192114248) (lf 5436465227) (lf 5436465227)) (node (lf 3178765) (lf 8781343810401557757964) (lf 3178765) (lf 3178765))) (node (node (lf 1220629) (lf 125353654730852) (lf 7453313361573549899818) (lf 1220629)) (node (lf 105015777091751) (lf 8633895980591412068404) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976533143) (lf 1026938371241181270) (lf 122609976533143) (lf 122609976533143)) (node (lf 3473719) (lf 7010438369321756573716) (lf 3473719) (lf 3473719))) (node (node (lf 6375596055) (lf 1035933474257109020) (lf 7969930293024530235454) (lf 6375596055)) (node (lf 35738356244535) (lf 8633913996089433210934) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772442787) (lf 720660611901685786) (lf 15772442787) (lf 15772442787)) (node (lf 3408231) (lf 7674701299961603538964) (lf 3408231) (lf 3408231))) (node (node (lf 1035923583015338118) (lf 837769590141796392) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630279) (lf 102263037722682) (lf 1630279) (lf 1630279)) (node (lf 16040943823) (lf 1071957875511640120) (lf 16040943823) (lf 16040943823)) (node (lf 109960491499560) (lf 6272613645666841002010) (lf 109960491499560) (lf 109960491499560)))))) (node (node (node (node (node (lf 548869) (lf 125353386082344) (lf 7453205266386399789082) (lf 548869)) (node (lf 31338833174565) (lf 100061598367784) (lf 31338833174565) (lf 31338833174565)) (node (lf 98531217785703672605851654) (lf 102263037788218) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958097) (lf 972881982244192318) (lf 1958097) (lf 1958097))) (node (node (lf 80999653353768227677749252) (lf 105558217064459) (lf 7231916400593078714404) (lf 80999653353768227677749252)) (node (lf 26941189365801) (lf 8486313016404165951532) (lf 26941189365801) (lf 26941189365801)) (node (lf 6375989323) (lf 109959619182664) (lf 6375989323) (lf 6375989323)) (node (lf 3326221) (lf 7010483400919983849484) (lf 3326221) (lf 3326221))) (node (node (lf 46732801187861) (lf 1117021358502264843) (lf 7453367404769078444074) (lf 46732801187861)) (node (lf 135802102669463) (lf 8633913994989921583156) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571222) (lf 1117018059967332442) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3506491) (lf 6125012668180596998164) (lf 3506491) (lf 3506491))) (node (node (lf 14966595743) (lf 109956800512028) (lf 7969930296323065118788) (lf 14966595743)) (node (lf 96111964126363120197550110) (lf 7896071254737473241142) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1603336999258325028) (lf 891797397742075930) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391851) (lf 7969876226739257507860) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1204363) (lf 1116987274916986924) (lf 7453313352777456877594) (lf 1204363)) (node (lf 129204227498147) (lf 1035933474257109032) (lf 129204227498147) (lf 129204227498147)) (node (lf 48933166964805) (lf 900825484630753344) (lf 48933166964805) (lf 48933166964805)) (node (lf 1728691) (lf 972891877848842320) (lf 1728691) (lf 1728691))) (node (node (lf 1695889) (lf 963880280480464968) (lf 7969876235535350530084) (lf 1695889)) (node (lf 864788446912544912) (lf 864785691555921964) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12396576851988690042896) (lf 1053952272424058952) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3375389) (lf 7010510422517748121612) (lf 3375389) (lf 3375389))) (node (node (lf 963870386419851398) (lf 819749693805658140) (lf 7453367408067613327408) (lf 963870386419851398)) (node (lf 66524279136309) (lf 900818887560986676) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711885015) (lf 666609719791747084) (lf 16711885015) (lf 16711885015)) (node (lf 3293511) (lf 7231844334202947633172) (lf 3293511) (lf 3293511))) (node (node (lf 1335331) (lf 126450682986524) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 1026920777310109750) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 999887087334047776) (lf 16040911047) (lf 16040911047)) (node (lf 3408249) (lf 6493992586751244533782) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074084997) (lf 98964502642699) (lf 7969741125347505913888) (lf 11074084997)) (node (lf 1351104630041640972) (lf 136347495530536) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 119311039013061) (lf 963875879414054976) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577781975) (lf 7453151215494289850380) (lf 16577781975) (lf 16577781975))) (node (node (lf 5436088337) (lf 9329164364) (lf 7231952430489609371686) (lf 5436088337)) (node (lf 31339638579237) (lf 94564040474668) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134467) (lf 125352782102604) (lf 14430134467) (lf 14430134467)) (node (lf 3408169) (lf 7453313345080875483148) (lf 3408169) (lf 3408169))) (node (node (lf 50031738724379) (lf 98962086723612) (lf 7453367412465659838520) (lf 50031738724379)) (node (lf 8120639529) (lf 1116991671688134708) (lf 8120639529) (lf 8120639529)) (node (lf 105785658223678075989245982) (lf 720657313366802452) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293521) (lf 8781388850795878055956) (lf 3293521) (lf 3293521))) (node (node (lf 55528357437477) (lf 1117021358502264860) (lf 55528357437477) (lf 55528357437477)) (node (lf 1597507) (lf 100064014581814) (lf 1597507) (lf 1597507)) (node (lf 1876169) (lf 882796795557085222) (lf 1876169) (lf 1876169)) (node (lf 98959536390155) (lf 7969759134248457289750) (lf 98959536390155) (lf 98959536390155)))) (node (node (node (lf 79174032212100) (lf 1116992771199516683) (lf 8191210140623480274976) (lf 79174032212100)) (node (lf 4228243499) (lf 8456454184) (lf 4228243499) (lf 4228243499)) (node (lf 128656686538890) (lf 1035933475868033088) (lf 128656686538890) (lf 128656686538890)) (node (lf 1040505) (lf 6051225687487578062860) (lf 1040505) (lf 1040505))) (node (node (lf 1812127763) (lf 136347495645191) (lf 7453376409769309945894) (lf 1812127763)) (node (lf 1499191) (lf 9150638997438796218412) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 1053968763756265556) (lf 119311441748167) (lf 119311441748167)) (node (lf 3244337) (lf 7969885229540465754124) (lf 3244337) (lf 3244337))) (node (node (lf 1279038238836817932) (lf 100064014286876) (lf 7305793463174249873470) (lf 1279038238836817932)) (node (lf 11584834533905444192282) (lf 9150620987438333214772) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6913040483) (lf 747680010642702358) (lf 6913040483) (lf 6913040483)) (node (lf 3539291) (lf 7010591491709087449108) (lf 3539291) (lf 3539291))) (node (node (lf 1026919682631049348) (lf 864790088797028392) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 46734412161093) (lf 900822185156345914) (lf 46734412161093) (lf 46734412161093)) (node (lf 130857656139946) (lf 891809492369981488) (lf 130857656139946) (lf 130857656139946)) (node (lf 136347495137291) (lf 7453340372176197894166) (lf 136347495137291) (lf 136347495137291))))) (node (node (node (node (lf 548875) (lf 136348770959400) (lf 6493992588950267789338) (lf 548875)) (node (lf 1333096278779019300) (lf 100064014286888) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 118211393167559) (lf 963872583295090746) (lf 118211393167559) (lf 118211393167559)) (node (lf 974947) (lf 972885280779075652) (lf 974947) (lf 974947))) (node (node (lf 95117487743109) (lf 105559156588555) (lf 7010591500505180471332) (lf 95117487743109)) (node (lf 35737416572945) (lf 6863008545114027376684) (lf 35737416572945) (lf 35737416572945)) (node (lf 7449862223) (lf 9150548940839411433544) (lf 7449862223) (lf 7449862223)) (node (lf 3260687) (lf 7674566187574735667212) (lf 3260687) (lf 3260687))) (node (node (lf 98966046916740) (lf 136348502573176) (lf 8191264189316566958122) (lf 98966046916740)) (node (lf 135802505322647) (lf 864790089602433076) (lf 135802505322647) (lf 135802505322647)) (node (lf 1777753) (lf 1117021358502264922) (lf 1777753) (lf 1777753)) (node (lf 3277119) (lf 7231817312605183361044) (lf 3277119) (lf 3277119))) (node (node (lf 12819095703) (lf 1035937872303685660) (lf 8781587036667273412678) (lf 12819095703)) (node (lf 106115691405487) (lf 8633941017687197483062) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789605) (lf 1071941382837223450) (lf 15369789605) (lf 15369789605)) (node (lf 3539307) (lf 7674755343157132083220) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1597587) (lf 864790088797028359) (lf 7969849208440028119066) (lf 1597587)) (node (lf 6862972516324592599178) (lf 109956263641128) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1477229061188665412) (lf 9150485886046581620800) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 8121147495) (lf 1071975467697684568) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302663) (lf 1117002667811340360) (lf 8191246171619522560036) (lf 1302663)) (node (lf 3959873587) (lf 9150449846254446313516) (lf 3959873587) (lf 3959873587)) (node (lf 14027448521) (lf 136347495596108) (lf 14027448521) (lf 14027448521)) (node (lf 3522845) (lf 6789167508031340363788) (lf 3522845) (lf 3522845))) (node (node (lf 5972877333) (lf 94563637493788) (lf 7674755358550294872112) (lf 5972877333)) (node (lf 3825655849) (lf 9150485879449511854132) (lf 3825655849) (lf 3825655849)) (node (lf 52232909905947) (lf 747674513084563468) (lf 52232909905947) (lf 52232909905947)) (node (lf 3490121) (lf 7969714097152671875092) (lf 3490121) (lf 3490121))) (node (node (lf 11208532131) (lf 1035945568885194780) (lf 11208532131) (lf 11208532131)) (node (lf 35737953509409) (lf 100061598613558) (lf 35737953509409) (lf 35737953509409)) (node (lf 131407143526599) (lf 828752500516913188) (lf 131407143526599) (lf 131407143526599)) (node (lf 3506553) (lf 8191093041535610290198) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221601413) (lf 900819990092513334) (lf 7305703374689027883040) (lf 13221601413)) (node (lf 97318390243469) (lf 125351037141032) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490495625) (lf 9150548936441364922432) (lf 13490495625) (lf 13490495625)) (node (lf 2039929) (lf 8781316788803793485836) (lf 2039929) (lf 2039929))) (node (node (lf 11879456909) (lf 136348502523988) (lf 7969822193439333613606) (lf 11879456909)) (node (lf 11363446580124630417428) (lf 1116987273641623596) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1531272257522516036) (lf 128651317035084) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195179) (lf 8781478918390379118604) (lf 3195179) (lf 3195179))) (node (node (lf 85232590957989897410068490) (lf 1116991671687872540) (lf 7453376419664914595896) (lf 85232590957989897410068490)) (node (lf 136902151184565) (lf 8634040095779488186420) (lf 136902151184565) (lf 136902151184565)) (node (lf 1827033) (lf 828743704423890964) (lf 1827033) (lf 1827033)) (node (lf 3424597) (lf 7231871355800711905300) (lf 3424597) (lf 3424597))) (node (node (lf 99517413499043) (lf 819749693805658152) (lf 99517413499043) (lf 99517413499043)) (node (lf 13356277955) (lf 9150620988537844842550) (lf 13356277955) (lf 13356277955)) (node (lf 1925227) (lf 972868788104658982) (lf 1925227) (lf 1925227)) (node (lf 102263909990428) (lf 7453277321781414592534) (lf 102263909990428) (lf 102263909990428)))) (node (node (node (lf 109960827576454) (lf 102263910137914) (lf 7674755349754201849888) (lf 109960827576454)) (node (lf 7449600047) (lf 126452293746728) (lf 7449600047) (lf 7449600047)) (node (lf 44535388921869) (lf 109956800544840) (lf 44535388921869) (lf 44535388921869)) (node (lf 3195139) (lf 6789095450437302304780) (lf 3195139) (lf 3195139))) (node (node (lf 14161191059) (lf 8456454155) (lf 8191264187117543702566) (lf 14161191059)) (node (lf 34638307581975) (lf 7379517383576880857140) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415303) (lf 128651317035092) (lf 135804250415303) (lf 135804250415303)) (node (lf 3424565) (lf 7969930265536739541004) (lf 3424565) (lf 3424565))) (node (node (lf 2214846487) (lf 102263037575196) (lf 8781532989073698357310) (lf 2214846487)) (node (lf 102816351084699) (lf 1116991672091082804) (lf 102816351084699) (lf 102816351084699)) (node (lf 15772459235) (lf 855766401699790870) (lf 15772459235) (lf 15772459235)) (node (lf 3375461) (lf 7674674278363839266836) (lf 3375461) (lf 3375461))) (node (node (lf 56628540153895) (lf 963869282075574312) (lf 56628540153895) (lf 56628540153895)) (node (lf 97926090784102505085681668) (lf 8486403096093294919738) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 69826438324327) (lf 855785093397463096) (lf 69826438324327) (lf 69826438324327)) (node (lf 9329164316) (lf 8781505945485701529622) (lf 9329164316) (lf 9329164316))))) (node (node (node (node (lf 1106053) (lf 819749699241558060) (lf 7453232287984164061210) (lf 1106053)) (node (lf 58827831877675) (lf 1116994970222805032) (lf 58827831877675) (lf 58827831877675)) (node (lf 127008023109831) (lf 1026922978078392378) (lf 127008023109831) (lf 127008023109831)) (node (lf 811059) (lf 936857583271673926) (lf 811059) (lf 811059))) (node (node (lf 94567463469188) (lf 1035933476472012864) (lf 7674674287159932289060) (lf 94567463469188)) (node (lf 11215908654132681310224) (lf 8412535047308448284716) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16040730831) (lf 109959619231816) (lf 16040730831) (lf 16040730831)) (node (lf 3277079) (lf 6789140486433576091660) (lf 3277079) (lf 3277079))) (node (node (lf 5838921751) (lf 100059182333980) (lf 7453313364872084783152) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 8412580087702768582708) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882121) (lf 1035953267077333092) (lf 66526426882121) (lf 66526426882121)) (node (lf 3408193) (lf 7969687075554907602964) (lf 3408193) (lf 3408193))) (node (node (lf 1318945) (lf 5637767196) (lf 1318945) (lf 1318945)) (node (lf 105015911309487) (lf 900819986669961270) (lf 105015911309487) (lf 105015911309487)) (node (lf 61029808136231) (lf 792721504474628128) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342703) (lf 5903651740395191353366) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1409392645) (lf 98965375320116) (lf 7969903251635556663322) (lf 1409392645)) (node (lf 8633913991695749628042) (lf 1026930672914726952) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119310502125765) (lf 105561572606016) (lf 119310502125765) (lf 119310502125765)) (node (lf 8523800663) (lf 6051198665889813790732) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695903) (lf 117653516156939) (lf 6789167522324991524902) (lf 1695903)) (node (lf 12148170899) (lf 900814489514475564) (lf 12148170899) (lf 12148170899)) (node (lf 14027399313) (lf 1117010363385823308) (lf 14027399313) (lf 14027399313)) (node (lf 3227941) (lf 7969759128750899150860) (lf 3227941) (lf 3227941))) (node (node (lf 3825475605) (lf 1053936877918584860) (lf 8781623053369664536624) (lf 3825475605)) (node (lf 4362543157) (lf 1053941275965358132) (lf 4362543157) (lf 4362543157)) (node (lf 1558297154224209946) (lf 855760904141651980) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3342667) (lf 6272631656766815633428) (lf 3342667) (lf 3342667))) (node (node (lf 11476983971) (lf 8456454172) (lf 11476983971) (lf 11476983971)) (node (lf 106115691389089) (lf 100064014532662) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805726941351) (lf 909817293809729572) (lf 135805726941351) (lf 135805726941351)) (node (lf 3416479) (lf 7305658333195195957270) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7231862348606289805445) (lf 100061195714571) (lf 7010591498306157215776) (lf 7231862348606289805445)) (node (lf 95119165653132) (lf 8456405032) (lf 95119165653132) (lf 95119165653132)) (node (lf 14564270217) (lf 1116998268757950528) (lf 14564270217) (lf 14564270217)) (node (lf 16712130745) (lf 6272568601973985820684) (lf 16712130745) (lf 16712130745))) (node (node (lf 14026940553) (lf 8456405003) (lf 7305766428382346068006) (lf 14026940553)) (node (lf 101716973740181) (lf 963864886713696300) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 1117010363385823316) (lf 1761367) (lf 1761367)) (node (lf 3326251) (lf 7674701295563557027852) (lf 3326251) (lf 3326251))) (node (node (lf 102264984453258) (lf 900819985864507420) (lf 7674755362948341383224) (lf 102264984453258)) (node (lf 136352328261814) (lf 1035926877187555380) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967054497) (lf 909808497716707348) (lf 14967054497) (lf 14967054497)) (node (lf 3359063) (lf 7969741118750436147220) (lf 3359063) (lf 3359063))) (node (node (lf 125906229502117) (lf 94563637493800) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624729795) (lf 1116992771602710582) (lf 13624729795) (lf 13624729795)) (node (lf 1630363545428901930) (lf 855777396816068650) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 9328754716) (lf 7010591492808599076886) (lf 9328754716) (lf 9328754716)))) (node (node (node (lf 352267) (lf 1026922978950807610) (lf 7231871364596804927524) (lf 352267)) (node (lf 16040468655) (lf 6715425585324827770924) (lf 16040468655) (lf 16040468655)) (node (lf 1495237412451287052) (lf 1035937872303718472) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3514795) (lf 7453178237092054122508) (lf 3514795) (lf 3514795))) (node (node (lf 12013756563) (lf 1117018061242564708) (lf 7453277332776530870314) (lf 12013756563)) (node (lf 105015777091763) (lf 819754094268170292) (lf 105015777091763) (lf 105015777091763)) (node (lf 122609976631447) (lf 117656200626262) (lf 122609976631447) (lf 122609976631447)) (node (lf 3359031) (lf 6124994653782087483412) (lf 3359031) (lf 3359031))) (node (node (lf 4228112411) (lf 963875879145439260) (lf 8191246185913173721150) (lf 4228112411)) (node (lf 102816283967642) (lf 7896044233139708969014) (lf 102816283967642) (lf 102816283967642)) (node (lf 15504007363) (lf 936831194992607254) (lf 15504007363) (lf 15504007363)) (node (lf 3506533) (lf 7231979442191768993812) (lf 3506533) (lf 3506533))) (node (node (lf 88859811120685952352403462) (lf 1053941275965161512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026930679425286276) (lf 102260621803578) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13503584176538181550126) (lf 936849886690279480) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 102263909990440) (lf 7674755344256643710998) (lf 102263909990440) (lf 102263909990440))))) (node (node (node (node (lf 1597573) (lf 963864887586111532) (lf 7453250302382673575962) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 105558753935400) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8486466157489772093574) (lf 1116994970625966138) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2023635) (lf 936859782294929482) (lf 2023635) (lf 2023635))) (node (node (lf 1187979) (lf 105561572507659) (lf 7453340379872779288612) (lf 1187979)) (node (lf 106114751766673) (lf 7379535393577343860780) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966972615) (lf 1026930674659786824) (lf 14966972615) (lf 14966972615)) (node (lf 3195163) (lf 7969732107153134878732) (lf 3195163) (lf 3195163))) (node (node (lf 118209782210711) (lf 125351036780572) (lf 7305766433879904206896) (lf 118209782210711)) (node (lf 1515577) (lf 864790092957876276) (lf 1515577) (lf 1515577)) (node (lf 5973385289) (lf 9150639029324633423974) (lf 5973385289) (lf 5973385289)) (node (lf 3162439) (lf 6125039689778361270292) (lf 3162439) (lf 3162439))) (node (node (lf 10625612834976808796176) (lf 8456339484) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 864796144299327646) (lf 9150485880549023481910) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16040911075) (lf 891800696276959264) (lf 16040911075) (lf 16040911075)) (node (lf 3424627) (lf 6125039690877872898070) (lf 3424627) (lf 3424627)))) (node (node (node (lf 4630683653) (lf 1035926879402246196) (lf 7231862355198526914592) (lf 4630683653)) (node (lf 24741897609229) (lf 109959619084328) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614601) (lf 1035933474257272896) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986667575) (lf 6789068428839538032652) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214731789) (lf 136347495530503) (lf 6789194543922755797030) (lf 2214731789)) (node (lf 12550824099) (lf 900814491930394668) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 8456454220) (lf 5839167571) (lf 5839167571)) (node (lf 3260711) (lf 7969786150348663422988) (lf 3260711) (lf 3260711))) (node (node (lf 1261056277933637652) (lf 864790088797028380) (lf 7674701319752812838968) (lf 1261056277933637652)) (node (lf 8120639541) (lf 98962086985780) (lf 8120639541) (lf 8120639541)) (node (lf 69825364451407) (lf 936825697434468364) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178833) (lf 7305649324896429572116) (lf 3178833) (lf 3178833))) (node (node (lf 15235113123) (lf 125352782102556) (lf 15235113123) (lf 15235113123)) (node (lf 106115624272032) (lf 9150548930943806783542) (lf 106115624272032) (lf 106115624272032)) (node (lf 2040039) (lf 765703205245239334) (lf 2040039) (lf 2040039)) (node (lf 100064618266635) (lf 8781397859094644441110) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 1122439) (lf 1026920779659116598) (lf 7969822190140798730272) (lf 1122439)) (node (lf 3288719399) (lf 1117010363385823272) (lf 3288719399) (lf 3288719399)) (node (lf 99739700883462732043010058) (lf 9150611986836148224064) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523735103) (lf 7453160222693544607756) (lf 8523735103) (lf 8523735103))) (node (node (lf 7674638256168252833928) (lf 1117010364392734806) (lf 8191210143922015158310) (lf 7674638256168252833928)) (node (lf 101167217918100) (lf 8634103141776224976940) (lf 101167217918100) (lf 101167217918100)) (node (lf 52232641470535) (lf 1035953265466703956) (lf 52232641470535) (lf 52232641470535)) (node (lf 3506477) (lf 7453367388276404027404) (lf 3506477) (lf 3506477))) (node (node (lf 15944730714125) (lf 1026920777309929500) (lf 8191291218610912624696) (lf 15944730714125)) (node (lf 1414164371814629418) (lf 8486529193584326639668) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1712289) (lf 1071938084302340116) (lf 1712289) (lf 1712289)) (node (lf 3359067) (lf 7010555462912068419604) (lf 3359067) (lf 3359067))) (node (node (lf 1026919682631049378) (lf 1053936877918584872) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15235375299) (lf 8412580091001303466042) (lf 15235375299) (lf 15235375299)) (node (lf 131407411962027) (lf 972870987127914538) (lf 131407411962027) (lf 131407411962027)) (node (lf 6040027147) (lf 7969822184643240591382) (lf 6040027147) (lf 6040027147)))) (node (node (node (lf 1400971) (lf 1116994971498381370) (lf 7231889378995314442276) (lf 1400971)) (node (lf 12819226791) (lf 810742496564248620) (lf 12819226791) (lf 12819226791)) (node (lf 5436465223) (lf 1026930672914825288) (lf 5436465223) (lf 5436465223)) (node (lf 3195149) (lf 6125039685380314759180) (lf 3195149) (lf 3195149))) (node (node (lf 5704425491) (lf 1117019159478976519) (lf 7674674290458467172394) (lf 5704425491)) (node (lf 105015777091735) (lf 9150404814656219037748) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653068439) (lf 9150621006130030886998) (lf 135804653068439) (lf 135804653068439)) (node (lf 3522871) (lf 7231799298206673846292) (lf 3522871) (lf 3522871))) (node (node (lf 6375858207) (lf 1053947873035026460) (lf 8191327250706466537534) (lf 6375858207)) (node (lf 69823350956091) (lf 9150422830154240180278) (lf 69823350956091) (lf 69823350956091)) (node (lf 8634112179769926238370) (lf 738675010411200538) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424615) (lf 7969849205141493235732) (lf 3424615) (lf 3424615))) (node (node (lf 1035927981061849222) (lf 864791188308672552) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 56630687899719) (lf 963872580610719802) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040943791) (lf 882809989696618558) (lf 16040943791) (lf 16040943791)) (node (lf 9060319272) (lf 6789122479731647971354) (lf 9060319272) (lf 9060319272)))))) (node (node (node (node (node (lf 548871) (lf 125353654517800) (lf 7674566195271317061658) (lf 548871)) (node (lf 31339370061863) (lf 1026920777309929512) (lf 31339370061863) (lf 31339370061863)) (node (lf 98531217821735768226848774) (lf 963872580879171642) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958065) (lf 891820487486259268) (lf 1958065) (lf 1958065))) (node (node (lf 81000833945388945089052676) (lf 105562176651328) (lf 7305703376888051138596) (lf 81000833945388945089052676)) (node (lf 35737416622125) (lf 8633886968994110799916) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449731147) (lf 8412679177889687191624) (lf 7449731147) (lf 7449731147)) (node (lf 3162383) (lf 7231844329804901122060) (lf 3162383) (lf 3162383))) (node (node (lf 98966046916740) (lf 1117021359777448042) (lf 7453376411968333201450) (lf 98966046916740)) (node (lf 105015642841239) (lf 9150422829054728552500) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076770979996205891734) (lf 125352782102618) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3522875) (lf 6272586620770541846548) (lf 3522875) (lf 3522875))) (node (node (lf 10671579287) (lf 963880277192015900) (lf 7674755370644922777670) (lf 10671579287)) (node (lf 96114251527134608588390430) (lf 864791190053584950) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1603336999258325028) (lf 909811796251590682) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3441003) (lf 8191237155624174780436) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1335435) (lf 94567329153068) (lf 7969822186842263846938) (lf 1335435)) (node (lf 129205167038635) (lf 1053947873035026472) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933703852103) (lf 8412616123096857378880) (lf 48933703852103) (lf 48933703852103)) (node (lf 135255098540210) (lf 999913475613114448) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1302667) (lf 963880280748900424) (lf 8191237164420267802660) (lf 1302667)) (node (lf 1466419) (lf 864785692092792876) (lf 1466419) (lf 1466419)) (node (lf 12396576851988690042896) (lf 1117002667207360584) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3440925) (lf 7231871351402665394188) (lf 3440925) (lf 3440925))) (node (node (lf 7896026205551422750854) (lf 837764092583575580) (lf 7969876242132420296752) (lf 7896026205551422750854)) (node (lf 35737953558569) (lf 8412616116499787612212) (lf 35737953558569) (lf 35737953558569)) (node (lf 136903762043081) (lf 693631317556019212) (lf 136903762043081) (lf 136903762043081)) (node (lf 3342663) (lf 7305631310497920057364) (lf 3342663) (lf 3342663))) (node (node (lf 2617548835) (lf 136347495596060) (lf 2617548835) (lf 2617548835)) (node (lf 35738356228145) (lf 1116992771199696950) (lf 35738356228145) (lf 35738356228145)) (node (lf 16040911015) (lf 747687707224096804) (lf 16040911015) (lf 16040911015)) (node (lf 3424633) (lf 6789140491931134230550) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221568645) (lf 837769595309211702) (lf 7453250305681208459296) (lf 13221568645)) (node (lf 1351106279510409228) (lf 8456339496) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114912455598217) (lf 8412679173491640680512) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781943) (lf 7674512144379207122956) (lf 16577781943) (lf 16577781943))) (node (node (lf 5436219409) (lf 117656804573268) (lf 7305739406784581795878) (lf 5436219409)) (node (lf 31339638464533) (lf 1026915279752036396) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 1117019159478976588) (lf 14430134419) (lf 14430134419)) (node (lf 3457321) (lf 7674674273965792755724) (lf 3457321) (lf 3457321))) (node (node (lf 50031738740763) (lf 1026919677798285340) (lf 7674728341350577111096) (lf 50031738740763)) (node (lf 106115288719541) (lf 98964502904884) (lf 106115288719541) (lf 106115288719541)) (node (lf 14967038159) (lf 738671711876317204) (lf 14967038159) (lf 14967038159)) (node (lf 3342673) (lf 6494001592850987663380) (lf 3342673) (lf 3342673))) (node (node (lf 55528894308389) (lf 128651317035036) (lf 55528894308389) (lf 55528894308389)) (node (lf 4765294659) (lf 8634103147273783115830) (lf 4765294659) (lf 4765294659)) (node (lf 16711983305) (lf 891803994811842598) (lf 16711983305) (lf 16711983305)) (node (lf 98965375057948) (lf 7010555464011580047382) (lf 98965375057948) (lf 98965375057948)))) (node (node (node (lf 900799099506311300) (lf 1116992772475125814) (lf 7969876233336327274528) (lf 900799099506311300)) (node (lf 7449468971) (lf 1117018059967332392) (lf 7449468971) (lf 7449468971)) (node (lf 128656485138570) (lf 9150639008433912496192) (lf 128656485138570) (lf 128656485138570)) (node (lf 1040449) (lf 6125012663782550487052) (lf 1040449) (lf 1040449))) (node (node (lf 10134659219) (lf 136347495645195) (lf 7969885243834116915238) (lf 10134659219)) (node (lf 34638441930791) (lf 1053936879261270060) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441748119) (lf 1117019159478976596) (lf 119311441748119) (lf 119311441748119)) (node (lf 3309873) (lf 7674755338759085572108) (lf 3309873) (lf 3309873))) (node (node (lf 1279039888305586188) (lf 864793387331960860) (lf 7453367415764194721854) (lf 1279039888305586188)) (node (lf 105015911276715) (lf 1035926878798266420) (lf 105015911276715) (lf 105015911276715)) (node (lf 7181475939) (lf 765694409152217110) (lf 7181475939) (lf 7181475939)) (node (lf 3277151) (lf 7231952420594004721684) (lf 3277151) (lf 3277151))) (node (node (lf 1368103) (lf 900818886352863272) (lf 1368103) (lf 1368103)) (node (lf 55530505183301) (lf 900822185693216826) (lf 55530505183301) (lf 55530505183301)) (node (lf 130857655943338) (lf 909823890879496240) (lf 130857655943338) (lf 130857655943338)) (node (lf 136348770959388) (lf 7674701301061115166742) (lf 136348770959388) (lf 136348770959388))))) (node (node (node (node (lf 286739) (lf 9060728872) (lf 7453223280784909303834) (lf 286739)) (node (lf 1333096279248805926) (lf 864793387331960872) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 127008023060679) (lf 1116994970223067194) (lf 127008023060679) (lf 127008023060679)) (node (lf 974931) (lf 999906878543347780) (lf 974931) (lf 974931))) (node (node (lf 774698310208405636) (lf 1026926277217255488) (lf 7231952429390097743908) (lf 774698310208405636)) (node (lf 91880723694654925561987088) (lf 7084369473998944649260) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14027448523) (lf 963880279876485192) (lf 14027448523) (lf 14027448523)) (node (lf 3293455) (lf 7969714092754625363980) (lf 3293455) (lf 3293455))) (node (node (lf 98966046916740) (lf 136348771008632) (lf 8781559999676346351658) (lf 98966046916740)) (node (lf 135801968320663) (lf 864790090139303988) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603593) (lf 128651317035098) (lf 48934106603593) (lf 48934106603593)) (node (lf 3309887) (lf 7305604288900155785236) (lf 3309887) (lf 3309887))) (node (node (lf 14966579351) (lf 1053952271081603100) (lf 8781623065464292442182) (lf 14966579351)) (node (lf 106115691405471) (lf 9150449851752004452406) (lf 106115691405471) (lf 106115691405471)) (node (lf 15369543845) (lf 738678308946083872) (lf 15369543845) (lf 15369543845)) (node (lf 3260783) (lf 7969903248337021779988) (lf 3260783) (lf 3260783)))) (node (node (node (lf 1597603) (lf 864790093830291508) (lf 8191210137324945391642) (lf 1597603)) (node (lf 8633859947400709554314) (lf 109956800512040) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1477229061658452038) (lf 900825487046672448) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 8121147479) (lf 5534689831825006821388) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433735) (lf 1117002668079775816) (lf 7674755351953225105444) (lf 1433735)) (node (lf 12282405043) (lf 864785694911365164) (lf 12282405043) (lf 12282405043)) (node (lf 14027448521) (lf 8456405068) (lf 14027448521) (lf 14027448521)) (node (lf 3178785) (lf 7010528436916257636364) (lf 3178785) (lf 3178785))) (node (node (lf 3825475607) (lf 963864884028997660) (lf 7969903263730184568880) (lf 3825475607)) (node (lf 66524279136297) (lf 900818889976905780) (lf 66524279136297) (lf 66524279136297)) (node (lf 52232909840411) (lf 765688911594078220) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162443) (lf 8191075026037589147668) (lf 3162443) (lf 3162443))) (node (node (lf 11476967587) (lf 1117010363385823260) (lf 11476967587) (lf 11476967587)) (node (lf 4362543153) (lf 1026920777310175286) (lf 4362543153) (lf 4362543153)) (node (lf 131407143526567) (lf 855774098281185316) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539321) (lf 6789149499130388987926) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11074183301) (lf 100064618446902) (lf 7453277327278972731424) (lf 11074183301)) (node (lf 792728653582860428) (lf 126450682986536) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14564335817) (lf 963875881829974080) (lf 14564335817) (lf 14564335817)) (node (lf 8121147481) (lf 5682272791614206427148) (lf 8121147481) (lf 8121147481))) (node (node (lf 14026940557) (lf 136347495596043) (lf 8191183122324250886182) (lf 14026940557)) (node (lf 1387137825643986964) (lf 94566456393772) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531272257522515988) (lf 136347898544204) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3244331) (lf 7231979437793722482700) (lf 3244331) (lf 3244331))) (node (node (lf 102815008776339) (lf 98964502642716) (lf 7674737348549831868472) (lf 102815008776339)) (node (lf 105565532897460) (lf 9150548929844295155764) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827025) (lf 855765302188163092) (lf 1827025) (lf 1827025)) (node (lf 3473749) (lf 7305658332095684329492) (lf 3473749) (lf 3473749))) (node (node (lf 125905692565667) (lf 837764092583575592) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713411) (lf 1035927978309894198) (lf 13624713411) (lf 13624713411)) (node (lf 61030076604459) (lf 999890385868931110) (lf 61030076604459) (lf 61030076604459)) (node (lf 109960223064092) (lf 7674638250666331865110) (lf 109960223064092) (lf 109960223064092)))) (node (node (node (lf 109960827576452) (lf 102260219002891) (lf 7969930276531855818784) (lf 109960827576452)) (node (lf 11879702699) (lf 1117021358502264872) (lf 11879702699) (lf 11879702699)) (node (lf 42336231399437) (lf 963880277192048712) (lf 42336231399437) (lf 42336231399437)) (node (lf 3227907) (lf 7010456379322219577356) (lf 3227907) (lf 3227907))) (node (node (lf 10403111059) (lf 9329164378) (lf 7969930279830390702118) (lf 10403111059)) (node (lf 93696104730989123407855654) (lf 819754093328646196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441649815) (lf 136347898544212) (lf 119311441649815) (lf 119311441649815)) (node (lf 3473717) (lf 5682272796012252938260) (lf 3473717) (lf 3473717))) (node (node (lf 4228128799) (lf 900825483422728220) (lf 7453376422963449479230) (lf 4228128799)) (node (lf 104466155454634) (lf 7084387493895012302902) (lf 104466155454634) (lf 104466155454634)) (node (lf 15369789635) (lf 882787999464062998) (lf 15369789635) (lf 15369789635)) (node (lf 3391845) (lf 7969822183543728963604) (lf 3391845) (lf 3391845))) (node (node (lf 88858040197222780681601030) (lf 98962086723624) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125357748953282) (lf 9150485882748046737466) (lf 125357748953282) (lf 125357748953282)) (node (lf 61030076833839) (lf 882806691161735224) (lf 61030076833839) (lf 61030076833839)) (node (lf 98965106622504) (lf 7453367393773962166294) (lf 98965106622504) (lf 98965106622504))))) (node (node (node (node (lf 1138821) (lf 819749699509993516) (lf 8191102050933888303130) (lf 1138821)) (node (lf 90067113590792198824411146) (lf 102263037575208) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7896134315035445444742) (lf 9150620990736868098106) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 679987) (lf 972886380290703430) (lf 679987) (lf 679987))) (node (node (lf 253969) (lf 1116998269764829248) (lf 7969822192339821985828) (lf 253969)) (node (lf 106114751783085) (lf 9150404810258172526636) (lf 106114751783085) (lf 106114751783085)) (node (lf 13893198023) (lf 8486529204579442917448) (lf 13893198023) (lf 13893198023)) (node (lf 3408153) (lf 7010501415318493364236) (lf 3408153) (lf 3408153))) (node (node (lf 84023517546408279781031942) (lf 109955994943516) (lf 7674674293757002055728) (lf 84023517546408279781031942)) (node (lf 9076626847213796245654) (lf 8486367063997741006900) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401673) (lf 9150639028225121796196) (lf 5973401673) (lf 5973401673)) (node (lf 3547567) (lf 8191048004439824875540) (lf 3547567) (lf 3547567))) (node (node (lf 2214846493) (lf 125351037075484) (lf 2214846493) (lf 2214846493)) (node (lf 105015911309471) (lf 7896107283534492270646) (lf 105015911309471) (lf 105015911309471)) (node (lf 13208400242012121219142) (lf 828750301493657632) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3482023) (lf 7010456384819777716246) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 963869285364187188) (lf 6272631663363885400096) (lf 2483134469)) (node (lf 1417261) (lf 1035937872303685672) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 963875879145603136) (lf 13490512069) (lf 13490512069)) (node (lf 8523800631) (lf 6124985642184786214924) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695919) (lf 9328869452) (lf 7010528451209908797478) (lf 1695919)) (node (lf 12550856883) (lf 8412616112101741101100) (lf 12550856883) (lf 12550856883)) (node (lf 14027399313) (lf 117656200593484) (lf 14027399313) (lf 14027399313)) (node (lf 3162407) (lf 7010555458514021908492) (lf 3162407) (lf 3162407))) (node (node (lf 5972959253) (lf 1116987273641295900) (lf 7231979461982978293816) (lf 5972959253)) (node (lf 66524816023605) (lf 1116991671688069172) (lf 66524816023605) (lf 66524816023605)) (node (lf 1558295504352788506) (lf 882782501905924108) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3440973) (lf 6493992585651732906004) (lf 3440973) (lf 3440973))) (node (node (lf 12013854883) (lf 1035953265466703900) (lf 12013854883) (lf 12013854883)) (node (lf 106115691323553) (lf 963870381855916086) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870067985174806694) (lf 936838891574001700) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359103) (lf 7453232285785140805654) (lf 3359103) (lf 3359103)))) (node (node (node (lf 188423) (lf 100064886947894) (lf 7305739403486046912544) (lf 188423)) (node (lf 96768634421388) (lf 117653784674344) (lf 96768634421388) (lf 96768634421388)) (node (lf 7969930299079227113608) (lf 105561572720704) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16711884985) (lf 6493929530858903093260) (lf 16711884985) (lf 16711884985))) (node (node (lf 11879587985) (lf 117657073041494) (lf 7453340380972290916390) (lf 11879587985)) (node (lf 99517816152213) (lf 1035922479141044268) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775721031) (lf 117656200593492) (lf 52232775721031) (lf 52232775721031)) (node (lf 3391789) (lf 7969849200743446724620) (lf 3391789) (lf 3391789))) (node (node (lf 837756402512576650) (lf 100060658843676) (lf 7969903268128231079992) (lf 837756402512576650)) (node (lf 136352328261812) (lf 1053941275965472820) (lf 136352328261812) (lf 136352328261812)) (node (lf 14966988961) (lf 936830095480979476) (lf 14966988961) (lf 14966988961)) (node (lf 3408215) (lf 6494019607249497178132) (lf 3408215) (lf 3408215))) (node (node (lf 125905692565637) (lf 963864884028997672) (lf 125905692565637) (lf 125905692565637)) (node (lf 14161600707) (lf 7379562422871689527354) (lf 14161600707) (lf 14161600707)) (node (lf 1630361895557480490) (lf 882798994580340778) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 5637373963) (lf 7305739397988488773654) (lf 5637373963) (lf 5637373963)))) (node (node (node (lf 614411) (lf 1035930178205564986) (lf 7453232293481722200100) (lf 614411)) (node (lf 11745452199) (lf 6862999537914772619308) (lf 11745452199) (lf 11745452199)) (node (lf 1495239061920055308) (lf 1117002666804346952) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3547567) (lf 7674539165976971395084) (lf 3547567) (lf 3547567))) (node (node (lf 14161240211) (lf 125353386295396) (lf 7969786166841337839658) (lf 14161240211)) (node (lf 101717107957927) (lf 8412535051706494795828) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 8486529212276024311894) (lf 118211661586583) (lf 118211661586583)) (node (lf 3408183) (lf 6272568606372032331796) (lf 3408183) (lf 3408183))) (node (node (lf 6375596059) (lf 105559156588572) (lf 7674755366246876266558) (lf 6375596059)) (node (lf 855786745484361882) (lf 8412553067204515938358) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15504007331) (lf 972859992011636758) (lf 15504007331) (lf 15504007331)) (node (lf 3539301) (lf 7305766418486741418004) (lf 3539301) (lf 3539301))) (node (node (lf 127005875298467) (lf 1116991671687872552) (lf 127005875298467) (lf 127005875298467)) (node (lf 125357547602052) (lf 1035930175722324026) (lf 125357547602052) (lf 125357547602052)) (node (lf 110621361574202983892762670) (lf 972878683709308984) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 109960223064104) (lf 7969903249436533407766) (lf 109960223064104) (lf 109960223064104))))) (node (node (node (node (lf 1204359) (lf 1035922481624170540) (lf 7453277323980437848090) (lf 1204359)) (node (lf 102816082665643) (lf 963875879145439272) (lf 102816082665643) (lf 102816082665643)) (node (lf 8486466157489704943750) (lf 900825483691229248) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2023603) (lf 972888579313958986) (lf 2023603) (lf 2023603))) (node (node (lf 1187975) (lf 105562445430848) (lf 7674701308757696561188) (lf 1187975)) (node (lf 12953460909) (lf 837764094328520748) (lf 12953460909) (lf 12953460909)) (node (lf 16040714439) (lf 9150620998433449492552) (lf 16040714439) (lf 16040714439)) (node (lf 3277083) (lf 8191093036038052151308) (lf 3277083) (lf 3277083))) (node (node (lf 819742003734659206) (lf 136347495235612) (lf 7453340386469849055280) (lf 819742003734659206)) (node (lf 35737953558581) (lf 900818886621462580) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120901717) (lf 1053968765098475622) (lf 8120901717) (lf 8120901717)) (node (lf 3211591) (lf 6272613642368306118676) (lf 3211591) (lf 3211591))) (node (node (lf 12953329823) (lf 117653516222492) (lf 12953329823) (lf 12953329823)) (node (lf 864796144299262110) (lf 900819989488533558) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15504007367) (lf 909815094786474016) (lf 15504007367) (lf 15504007367)) (node (lf 3506547) (lf 7010483406417541988374) (lf 3506547) (lf 3506547)))) (node (node (node (lf 4630814725) (lf 1116991672695062580) (lf 7453223284083444187168) (lf 4630814725)) (node (lf 26941055082509) (lf 5637767208) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564270279) (lf 1053947873035190336) (lf 14564270279) (lf 14564270279)) (node (lf 16712130791) (lf 7010429357724455305228) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473613) (lf 136348502523980) (lf 7453277330577507614758) (lf 3288473613)) (node (lf 12550824083) (lf 1116987273641558060) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 1035953265466703948) (lf 6107603027) (lf 6107603027)) (node (lf 3309863) (lf 7010591487311040937996) (lf 3309863) (lf 3309863))) (node (node (lf 1261056277933719574) (lf 900818886352863260) (lf 7969849224932702535736) (lf 1261056277933719574)) (node (lf 4362543145) (lf 1026919677798547508) (lf 4362543145) (lf 4362543145)) (node (lf 12913148743045081579550) (lf 972854494453497868) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3211601) (lf 7453223277486374420500) (lf 3211601) (lf 3211601))) (node (node (lf 1351717) (lf 1053968763756265500) (lf 1351717) (lf 1351717)) (node (lf 106115624206496) (lf 963870384271835190) (lf 106115624206496) (lf 106115624206496)) (node (lf 1892553) (lf 792724803009511462) (lf 1892553) (lf 1892553)) (node (lf 117656804573195) (lf 6494019608349008805910) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 1237127) (lf 1026920779927552054) (lf 7305766425083811184672) (lf 1237127)) (node (lf 4228259887) (lf 117656200593448) (lf 4228259887) (lf 4228259887)) (node (lf 99740291179273090748661770) (lf 1026926276613275712) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8523604031) (lf 7674521151578461880332) (lf 8523604031) (lf 8523604031))) (node (node (lf 1204243) (lf 117656804900950) (lf 8781505954281794551846) (lf 1204243)) (node (lf 828761849185206420) (lf 9150611975841031946284) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 52232641372183) (lf 1053967664244621396) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522861) (lf 7969876222341210996748) (lf 3522861) (lf 3522861))) (node (node (lf 18143888187405) (lf 1035927976698888220) (lf 8781587028970692018232) (lf 18143888187405)) (node (lf 1414164371814629402) (lf 8634103146174271488052) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14564335777) (lf 693636815114158102) (lf 14564335777) (lf 14564335777)) (node (lf 3440987) (lf 7453277320681902964756) (lf 3440987) (lf 3440987))) (node (node (lf 1026915284114751620) (lf 1116987273641295912) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8338874188302428700867) (lf 8486367067296275890234) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407411765419) (lf 1071950178930245674) (lf 131407411765419) (lf 131407411765419)) (node (lf 9328869404) (lf 8781478923887937257494) (lf 9328869404) (lf 9328869404)))) (node (node (node (lf 1663115) (lf 102263037575179) (lf 7453250307880231714852) (lf 1663115)) (node (lf 16040452263) (lf 7896017206044386557996) (lf 16040452263) (lf 16040452263)) (node (lf 6376005711) (lf 1035937872303784008) (lf 6376005711) (lf 6376005711)) (node (lf 3244301) (lf 6272613637970259607564) (lf 3244301) (lf 3244301))) (node (node (lf 3557007381) (lf 1117019160485757030) (lf 7453340383171314171946) (lf 3557007381)) (node (lf 135802505339063) (lf 819754096684089396) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116066455) (lf 1035945570495938646) (lf 135804116066455) (lf 135804116066455)) (node (lf 3359035) (lf 7453160227091591118868) (lf 3359035) (lf 3359035))) (node (node (lf 10805829787) (lf 1116998268757737500) (lf 8781650082664010203198) (lf 10805829787)) (node (lf 69823350956087) (lf 7379562420672666271798) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876069) (lf 765696608175472666) (lf 1876069) (lf 1876069)) (node (lf 3457383) (lf 7305793440084505690132) (lf 3457383) (lf 3457383))) (node (node (lf 1035927981531652230) (lf 900819985864507432) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 56630151012419) (lf 102260621869114) (lf 56630151012419) (lf 56630151012419)) (node (lf 16040911055) (lf 891817188951375934) (lf 16040911055) (lf 16040911055)) (node (lf 9060384808) (lf 7010483408616565243930) (lf 9060384808) (lf 9060384808)))))))
set_option maxRecDepth 524288 in
private def p38664 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x495a992c04523654c8e02291dea64301048ef531f8042006c032531da4f6022298dc44300d1259e4a8837f12cd4c5e98b811ea633017c0909317803248b2037c04700dd4c562aa8506a627169c0fd53118f361dea987c3cb25f907ce0f9809aa61b098c924530b81b64c22398c7b30e614c2603e826f0171119603f8464a60f0a8405c45458cc21512982c3b9034511a603f8468a607018413880b88d1f05d4039868ea603124c2a5468f81ca0bb493345f581361a3c3b487930be91a46348809aa5ff19841c452fd8b9e1182343c68701354bee92681f08f371ed43cd861893f70df44fd52f98b4a142a97bc04f23794bd614f83bea5e70d6c1c246e787560a520f9c6e703e51c363c8870ca4bb004c04d925d0cd94bc63b486d2a4c301f493052ef877e0d5a976c73d09554bae02f818f09d6048238dc7a10e354ba60f092e7835e094a972c0e7249d1c9e3898726a5c719944c95227a44e4ada93dd27b01354b86025824b25bf06bc0ed52dd8d12026a96dc47f234b026c25591a50d0d4b661d9831aa46f039c02f9236842f0d6c10b523980c248e296bc273073d4b5603a82169633199c58c47018f6a1c02969c7910da14b4602e92cf808648b28e6c05d23994b3616c865706ad4b2e3a387130d094b2610c8085258f1b4c3b48682a5030b641ab424d80f203341269280a58b19945b552c386fa4a2a960c27103f11b1e3cb86c6a487490c0ce52bf814202b4937523984e248e23d3c7a90f4d4af6347809a8e971ed43a552bb85560b2a95cc2ab06bd4736069926e8d971b2c8e6828ea56f0aac16452b58cca2da2959c18907454ac63348d22a55f0ab41c1835ea55b032c92052ab95b214ec56952a9892a02e2953c2fd074549e60649278a54b051494552a39272199449b524f80be063492752a185b2076a94fc3b501a2068a945c2ab25154a7604d925d0d994a6e3d886caa53319a45575297808a477294ac05d01aa114c0365293835616540fa52918f421aea947c55f0c15476e02e804323b54a361d28294a4cf015c04d9267022d4a2e164921d06bd1bfe3dc86fea51302d41d1528798ce4a163328c68a4e31b3493882908cfb1ecc33e5245a48a0a42941c58324ab186492a876ca503012c047527780ea01640d5927704321ae493fc7b30d991b9e37386baa4fb05ac0ad809b010e49ee34387b10cf549e603c8041011d1a2e345809a8e431e8439046bf8d7e1da43925277835607c293ac045235549ce042828f0cfa49c63d986e2a4df010c032526d8086019a935c48f017149a63d08692a4cf1a4c373c7a10d1519c633886e6a4cb17b4542524180f24902931c7910d3d1ade3d886b68d3b1ecc34e5261835e08d2335c47d00b605dc04d86870cd61cf4252525f81361a7492ec7b30d11496e1db839ea487026c92186ae82a701ec0a9525981420a9292bc0c900c91af6073811e8d2b1a543c886bca4ab1ee43cc41e580fa07928dfc07f237d494e33886bea4a3010403247858f6a1e12927c2fd023d493635f809b0ce21a3a0f2c279046107760ee801b03c9492e225923482af01ec0ab5249835607ba0abc0ef02ad491e147924581361b84921c7b10d0d4906024808ea47f277c33289e0a47b028405183a2a477018413e9239835a07e291bc18d023d48d602e806aa467018413e81ad03f52af63328abca463007401781daa45f011c223522d81a201921cec07b02ad0e6e1ce80b307351bf605a839e8cef19dc37e521da43a1bfa915c1b70372189a914c14502c1489e3d286eb8f6a1baa270c63907fa1382912c2af05b9488e321834b0cb148868e18030a43f012c0ef46f58f721bd290ec7b90dd1486e25f84cea4330454178479d8f3a18623aec6a70e9b1ea43a646998eba1ee435246758cea1a6290bc5171aed19e633c875d0a61485602781dea4270ecc30552118a660d7c907c7630ed61c12906c74924171ee43ae520981ae0a92339c7590a6219cc3af520789c248163a487558f721d52901c0ff059548061b88373057a08ba8ffd1f50c4d47f616591fb8d4e1bb63d486eca3f30a8c14d80b8a3ef181c1df51f5805600b42be51f3822a138a8f8c279045947be13b822ea3db143c8f5c4bd099947a600c802d07e1449e76f823f224d479e0d881af06e947961b8837523c701f40d78279045d478627d84f301f1477e02e80d300c9477602e91db88aa01aa8ecc2d701d6041a284c3d50a11475e03f849707aa11a28eac0e7020d474e2cf8626a3a3041c01581e0a39f0a4435b91cd8f621b828e5c0630832191420b406780ba034403351c98832471e2cf85a90c4d471615882da816302ac0588030a38706c40d98626a383018c24b8416a37f126423451bd85b2041a8ddc0d10302068a8dcc4a1017146de07684c8a36b186c3108504a36703448d8c05d00c946be068805d0896019a8d6c0e7021146ae02e845300d146a602e80d300d1469e02e844d00d11c7638e91a58f621cf2284c07f092e118a281c5090c3a140a8d0c07f079e4682219c49100c610cc1e68418a3470174248843d0831111e02e80d5088e019a8d0c48f08c5467e0ec81d10061467672c81311dad466e13d8230a33306d411645d588b617528cbc7a50edf1ed43b744b588b614da256c4ad096a02e23dbc7b90f6d45fe07b8150a1bb45fc8ba859521b946560da82770401) (ReplayFast.packedGroup 6 0x17c08f412580be0492093c05f024d01b602e806c811f01e4047409380f2024a091c05f0245048602f812080d30174034513180f645fa0a8c07b02a1055603d81548837018c20d441d80c6107220bc063082d1b4e1ea91c08d9b01148d4469381aa49d2344c047235d111e030919481370a04954406b8d2601ac86b911f205643fc02c825d00e606ac898906102d6030c92b8ed30476056c10c86cd0da61ecc3b486890d06026c04280330072111c7005257a4ae3802365c6cb043144c687f81ab205601cc88f825d26b23de48988ed3017e08ec01a815d259144c6700805f226101ae349806b24ee379c9ad8d871b924d7c6ec51d585b2013c8ea535f8356492612f8d9f249234ea9adcdd91b0e4d640c0825f00be05d41ad935b023e097c0d580df25e64d766aa815d1a754d6e03a8ea91ea208ec071815d04361a7c0a4535983021af602f86bca4ef01ac6f3806b24ee37629abc57900614d5637786db8f2e1b6a93bc06b0d2649dc6e48d8726aa3554073804902114d5612f81ab01c64bcc9a4c1591b3d49de34986bb8302017c08f80190d43032c048c079012101ae349805f0d76407c85f90f500e605d41ad82690356087436987690d42495c75d9277267a413c0ad92f301c601ac7af533d80be060408f527780e6037c073814902ba3d7a35dc69304be49dc35d901d00e645bc82380c30756495c759815b267a4cfe019804520fe080c11f9272a67b017c03280e700d74afc08f40659d66411c061901d00e601647ad803500ca01ac06a8443089a4424883910508fa11c493e443d88fe1224884843d220d1aee02c825f00be01d40d5916f24ae1aec73a9005017e08ec0b782190d9a1ecc34486e301364cf4101900f008a0194035903181aa110c819847d20611aee0d5807504be0d6c10e93490d76081c7629059249302fc11d815b00051aee36787a10d76016412f933f249208ec1738ec4a693097c0d5935500be4d24101811f01424afc032934f008a4bcc0718f3ea6ab037c07392f3269f4d3c0ad81591c894d3e745815d1e514d2612f807503560d6c10e86cd0f661b8c9a4823b1d16030c373534984be01d41ad821d0d9a1ecc37186cf0f421ad499e8e8b017e000c0ae934900863ca2001c07506b6087436987690d064bcc0018084a67b097c99e53499d16057479480e7020e0b0c16c903f006e072a99fc6cd0f661b8c36787a10d76016412f924905ce416499ec0c307560a3a98bc23b04723a6a979c07502ea0d6c99f8148a4ef097c85d901500ea05d41ad916f2086030c92b8ea90476056c10d86d30ed21a0c350934ea4af010402f9256a2df017c0c093168d274cf434990d7223e40ac87f8fe500b20974039817303560ffc83080c3264e3b4c11d815b04321b3436987b30ed21a24341809b010a00cc01c8447a2ce01740358447087245dc23e916e87ff06ac072817300e6097402c93291da602fc11d82190d9a1ecc344809b07fe48b6992909c87ff097403981ab0476086436987690d061b3c3d0866f017e0164101803724ee0214009815d07fe3de48b7844324d944c6020922c8d274d2480f90bf21ea3f34039817506b6039402c826903560bb410e93410d9e1b3436987a10f661da434987090d42045c979838902920e940cd853b209e44c4068818503454d2612f9327259e01649a4901d1f863acc17680bf269641fc0229325208e4d4e0989351a2164d36039805d00ca01ac06a844b08824424882910708e200e423e927ca69702fc02c81a7040608fc8e781eea693097c03a81ab26963e6472e817506b602fc11d821d0d9e1b3436987a10f661da435a86bb0dc61a0c3509349269a3e840ad934f810a000c0a4534d847602fc0d593251f56080c01b828f03960e94161834ea69706ac03a825f083e4d2c73a9005017e08ec1d582190d9a1ecc3718292a6970bb40bc81ab00ea016412f835b01ca087436786cd0da61e843d987690d761c24350924925e605241038203074a0eac81f8e8b20b205741a782d91e51107e17681ab00ea016412f84011cea08ec10c86cf0f421aec924820323660114807440181a20bb40bc81ab00ea016412f805d06b6039410e93410d9e1b343d087b30d261aec3448709022e49240fa92f3071213541018593074a0a3429d80650346026c00e8045016a0614200841f21594b3e12f805d217640547db8ea900ea05d41ad80e50476086c36987690d4205240ad815d20864b3c7a8534980b2097c99d8fd9040e492299ed33d1c014d1639e84a8a68301cc9a0533d9b924cf46c3826900b201cc0ba8dd906b606ac10e86cf0d9a1b4c3d087b30ed21a4c35d86890e121a8492492f307124b4c6f3817500e609a402c9344a5a705d4039814d25a603947e6534780c6107a9a2c28d075635cc04d8d9f01ca045c29e84792687135471081850a9514f6134853d0a761a3a9a0c14d267f1a7c10e52d384d205d403982891bb235cc1ad80e5029a086c34fd2d30d3d4cf61768d728e1f1da4387470b8d761e84385533ba6763edc17490c8a6770bb41738fd88e6b1c4c39a533992ee199c4da533780e202fc11f803701094cd601683f6a66706b413f931380c24c4a998c18101714cbe0d681dea4a3034c928529da53a08728cdc07d23354cb613d8602a657017402280688d1b1a3404d5329808246ca993c04100ba)) (q (ReplayFast.packedGroup 6 0x6ac00183ff0d6a3a2c11d80bf0f711ad68ea80c7017e34ec773922f1dba1ad43498ec51d36086c9688e448d6b06ac12d83b5264a4c5c74d8219007e1b3c35a9291039607bc16182e5069d47560d591d5249234ea1ffc3ff2329447e0d5825b0472447c10c83290803100436743ff80064a6c06393271c3a1a846aa83ff1be6086c93a43ff876a157c70f812d07fd4a6e335932724e249d2949c281017211e425092bd02ee38821ffcd7305fa0ffa93ec687268949c60d582390f7149be1e38404a49308ec3dc51d19d164d3c8e88f28a45b34ec9ae91d11aa94756068853d03564c5c3dc51d1806a02128cad3271b3d1ee612d87b8a2cf076c0d985e8a1db0f34875c43707e9439614083a0a1c3122495e5061850202e2335c00320c2410c8b3866b1b911d6e3ad86188f2b0b643ca9195020e1634076862705fe19541a9466b8cd64324104907702764742335c0c302d6096c9938ea90476056c8de9077008a48d48d880a101aa43a43358f5125ca3edc02b813121d6112c22090e121ca00e4238847d0f6919ae2108129026e3edc87582fd024a112c275844121c243b487284710cd5459e6e4906120864c9c754815b22cd474694b90eaa37b00dc0d491bb810a4b1c10c51679d5208ec1298910a23f01d411c81a90d95418612d91d11d5208ec05f8dc901a24b447a8815d006a021433d929b043206a429e9076a057013c8d647b9a4e208621e9c3d307a2189a370c1770d0d0ffe92780f106ea0e6a163c6f50dd1086e12d8239007601ae0d482c70432072c35a86ce800701ac172821b0006447c80f90f504ca0d6c0ba81ab043a1b4438683850cce0e22146c043236101960ae8318800749bc10d828d000643fc03290fb1bb23acc82383ab203a056c35b907f02764a5c88540659bb23acc82383ab203a056c35b907f017e01cc12e805d267e0ffc7e191bd00c91ade12e8203017e00dc11f87b887ff056c12e8073017e0eac99f805926a5000e146821b04ba49bc0d583ff24fe1b8c001902b200a39d41d580bd04760a4a001c21b00d60b940d5825d24de0ffc367929103de081c10192f10d061b44386828d0dc2000c82c86b722751b869248e0080071b8405f823b0006418484e815b008a021491a8039089a459a001c0bf047647c400183a507564d3c81f804305b21e541ab85c724691b867458ed30d6f0eac8f843ff843249f411d8e74851b01ac10d828d24de0ffc759441f81a2107c83f853d808a46c220fc0bf04ba069c11f81ef0d6e1b8414783a523750ffe1728dd904ba4c949a5907e851b086c12e926f00d60b940d583ff051a39d411d82190d9e4a440f78203201e4c946c3428d8356097493e86cf0da24a4438681ef04060a349168e00851b081c10181ab23e20e94144828d237634ec6da8df3000647549ae43ff843649bc03582e507fe40ac7cc841f1b0d100694891ee87ff06ac12e927d0d9e1b4493f92692522498c38681ef080238041ff8fe48803080c03a825d00b20d6c0ba91f107120a3496e8479080235cc96980e5022e14f49a14401a64a10047d5527d843a08641ad823b1da549be9938de7264e49bc6ec5277846e023a350c0490d4149be10d932700d649bc93b8e00a37b039c8de5277835609741728d9f1b0e0eac1ad91f10e13087493f8708a4df3804172926f040649d66da927380961a82937c0cb035609748f786b924fe087410c835b046e08e480792578096023a18cc0e30f410c46188861f06311afe35f8404843701ac172901521ae42ec85f835b04ca4744754823b04361b4438691f1074a0eac8218dc923764b3a8e8d3271b914726368870d070919ae039866a8d97096c365400384ca000a3dcc07124e51ed6038931c8f67016497d41f380b207ca3d8c0bd24f91ea603191c88f430994979421780ea085a3cfc47f09551b9e12f86e68f3b01dc97e479980ee4c3a2a2c48d0a891a3e134868e8f2f016c9494795809e47423c9c06326351e4602792a0829301cc0a441ef80b207ba044c0710111086603a8218829701cc0a5414d80e60532202c05b08090216038808488bf01dc22f440380b6100a204c05b0811101e02d840683eb01640fa41f180b207c208bc057022d117603b845c810f01c4043408b80e2022a10ec0750439118603b8460843701d410d477d80be49ba3b8c7a90f391dae3d4877c8eb31ea43ac46f98f521be2397c7a90ee11b5e3da86d680271e8400946b58f421ad2343c7b10d0d1c5e3d8872e8e0f1c5c38346f38e2e1bca36fc7170dbd1b2638b86c88d5b1c5c356469b8e2e1a6a3b1c76b0ec51d6e3b5875a8ea31dac3a8473b8ed61cea396c76b0e591aae3b586aa8f131e5c3c4477f8f2e1dfa39cc7970e711cae3cb872a8ee71e5c3b9466f8f7219ba3c1c7b90f051de63dc87788e271c4c3ca47478e261d1a3b4c7690f251d9e3c887668d631e44358466d8f6619b238cc7b30e311ace3d986b28c331e7c30c466f8f321862009c66f002519b63368012a3e30d6c0ba8265070947be02c930ca3b3018496051c183064a7a8d7c07d23dd466603e91f0a32b013c8ec446380fe118a04ac079012907e603081f888cf01fc233420180c208020fec06103f907ee03081fa83ff01840ff423580fa08d2116c07d045908be03e822e846301f4118517f80fa4662119c07d046510660318418823f) (q (ReplayFast.packedGroup 6 0x60c80f839ea25f4ca472e5129854a49fc11b8218a24b09d4152511f80be4cc288ac0b30345441e8e4821ca1eb0e941dc91f105ca4d6499d50bf876e42260c181a2a09f01248ea501f87423d7e15b83749d7709541524de7871e02e2365c1910d9519ae084811101d60b6a222c3c7080501ae01a806a883f17ec05c4003888a000c80f8de7222a42fc20f82052112011494b91b1225e034409d904e883f445485f841f017619ac8278135018a3d7c8968043235519ae05d90f504c6447c335441fa17e43d41319115220e3aec20f904f0276056c89791bb252e422220fd0bf04c6107a883c0c9008201a488f904f0276441a88fc0c9008201a43508f5f0272441e22a912ea0b3039c09350358d8240c638985f08137063402f809a8cd73aec060912d245e449401c845324da01a47af8045211201ae11e806a883f46cc02180451ebe422410dc15d2375000e22280030cd6086c20f8dd89dd70f4c1fa441fa1f6081c80e807304ba016420f9047018605ac09a813b025e3d6c8858fc301ce0634090811f25d613bc172910d220e122495e925303de069c775441fa64e3acc87d8207203a40c47e1841f05ca0ca49ac8f5b02ba1adc992907ea063097409982eb2696442c775d29720fd3b869938eb28f2b0c3418386268d970a048dc469f893a13ec20e43ff8ada17a210dc66b04ba111403a81ab043608ec05f82190d9e4a441ff9025040e1b2c19491ee87ff19ac0d5825d043608ec10c92f1017e01d402c844520b205ac94692bd006600e41ff8207075a1b2a1ffcdf3228a48bc8aa847d229a10e491a421b8cd6111434f8e75204a081c10d83ff018604ec88f87948437081c3508f11043604e43cacd87201e4a5c81a469f80ea19ac12e8059088a000c82c80c302d61e547628207027604bc09a8ee91cba39140c680e7023e048497582e509de3bac8f7869f1dc11e5682c866b088a000c99387949f9b127420b479582d6030c03a825d00b237cc103813b025e04d470f8d731aaa0634073811f02424bac17284ef1c4247bc34f8e12888b000c3ca844521ea40c46f38ebb217e098c80f904f02b602f48dd908900e6016402291c125ca3f348d8923501aa44b4098912f089611048929129007246f28e0cebb217e098c80f904f02b602f48dd9089008a01cc02c8f5f006a04dc8d89235225e03542258441225a449489491bd88e211f43d851bb847a46f2818d1c11bcd3e662c68626888b1e54001866b00b2097493b80c3088a407473a8075035608ec10c927f23763c449728f9902da4b746c3825d203a39d40d591bb1e22010c8d89031246946ee061815f006a46ea858c2ab06b91116061825d00b211147598dd921623f0c972924f1eb6006409b9350a16304a40988f5b2216010c9a64edd88e2021a222cedd0066111494d90b1006a00e491a929f25ca11347f7529f889a3e02858d29f1cba04dc9728e44888b3b7401981ab02d601cc061819504ba01640948131216234ec6aa8e1f0476056c8de8039043236d4704927f05b24b740868025005a0fc422280dd20c23872858c1310066030c12e929f0476056c8de8039246a42c494b844d230542c622a90b0a53f47747744edd835605ac03980c304ba01649468d3b253e397417e818d25ca493c0928e450032037c09b8ee909d613bc7758ee109121a2c00983c724963b7294fc25d03564a3409481311c8a476c774529b9a7635cc01a92e51aa94a4e06a91b0a51b030c0ad91bb847646ea93bc00324ee40148e08d86a4ef000c82c90472382376293ac65706a919ae80a866b21751e5699387951bcd49c601781e0a1c3124420b4795a64e1e546ec4f93814602841cf4795a64e43843ca8f93040636d492bc04b23ab033c0484795a1c206ac993800323aa028c05080cb1f26080c6da8d871b3e012c92b87951aa9495e0b5825b02b2038c0a4835902524a9c6b9522d805e0fca1ffc3ff2009475687081ab00b2096c03a932700f2000c7c982031b6a361c70e804b20b205ac0639061257a4bc493b8218a32b470c0ef4f93a64e3e4c6c350e18cd640527c9d0590cd6000c8708f930146028405280c9019e3874061816b0356016412d8075232a4af492992f10ce207bc10e82e506b24a341cc5195a5ca35cc23f847d1c42384c0988e1f09d2152a7c9c0030cd641648708f93018649c49248db4a0c311e423f847d090238847098e230322018c8304f93809246c27c8c4791f1a11fc2408f911f26064483050e1818605ac0d5805904b601d487080a3014203246aa815901c605241ac8129026e35cc70f82fd024a0e6427784eb074a384c7108489248543860d5825b232a086411b823921c1465603c80c302d606ac02c825b00ea1b3c93f92f125224b740f782e5264e355409481371ae6387c02f818d024a13ac9498e21091a388a870d32724ae36d282cc66b0356096c00183ff0406081c87091951d16367c81f9059047602fc022821925e21a0c3ca91d0a32b081c10181ab232a4b446da8df3009e1e528cac25b232a3b147b5823b017e057401a91baa32b096c8ea821925e21a0c91680c7017e465469d86931d3548b68e0922ca3ab08ec98b93251a75465670e9325215d43868ca91d5040e4ca46f9469fa4a643820a4c1490d3e0872924c04b0121475606587b983060ed40d146b5893e0f3420c43ff8cd6) (ReplayFast.packedGroup 6 0x61c0ab440181ea0ac41ce438981a6086e02391a68293061c08f409781d205fc1ce4065879a13ec7e6403b818200e423880888007000c03290bb1bb240740698097208e00ec87d812f026a4bcc7e1403ba64641fc069805d00e601648e692511eb646c40368eb3026e04a401d8019008e442c7e1924f25d64414228844121fe1e84884826908e21ec204bd00f2212025c0608ee0812f407488480d300ba01cc02c932923663acc8de80170066011c97e806d21fe4414134817508e2021c33d868708f210f4240910d221e0614357406b89624a9a032c21b000601940358d87200a017405e92511ce901ae032821b1ea2000c0358097239a367c05e904f1a75025e13181ab029202ec836406b80ca086c7a88003012e01ac20083891b3d100605d877c8713031470e406b9ef2098c0d5932702910196032806b25a2361a035c0031ea20194367838880cb1b3c7a88263000601946c38f11204a4c8c03540658d9e086c05d8f51000601942af8eff03021b442af82631dce4c8c993840123721c249984065843602ec001809703020194368c3b70345019610d80031ea2019406086cf04c63b9c99186d121263a6c10284008da33d4436793271dcd1b3e10d86cf0176361c994933a8d9f000c10d80bb2536025c304800281c7114403640978436000c04b8195018a3de49908e1c812f086c04b8d9f264e3de204bc0e32066086c7a88003012e0e268d59060812f025c05d91cd077235cc07290890aaa0e22071c21b00063e4410d8f510006019406080e323563b9c99186cf1fca3f647d582051f411b3e9938e450256424a071c0650182025c05d83b91fee40540718f8f0166060c0c2838926464ca475d438984c606ac7008e2106b60bb410e93410d9e1b44934870d022e14ec1c4503384363d4400190331f2202ec81f90bf20c1424e8aa80c11d8941869688ee6a07f025c05d8263035647341dc8d731c3a387c07280c11a764ab484482371c0208642a882ed0d9e388493484d9022d40ce7c8806501823fdc80a812d1c3e4ca47745015a25e35ca7fbcd55265239127c8cd9f26423de27c7c0bb26093bfe77f8f8f1fee04ac8ab4eff9f2204e40998efe9f233dac0968fd89be715ec9ab47a18f4211fc24491868f43464423e91888b6700b407580ed268e16b62d685b30c4d1abe13a80b88d070124048431981ae068a10dcf5104c606ac001821b0d06361c6cf81491b0e18240b582630356016403a8e1d063238043d08df3027604bc70f8d7301ce0634975811f0242388417284d508fe4b7495e86870d1a49fc92986af0ece08748f7853f067e05140ce47a19c3a0c64700826307664b946b981311c3e1e840668d3b02b646ec9668db48f430ecc13982630f4205ac0d5805900ea3e4469d815b237636d416c82a5046e086493f92dd021a00948304f91876609cc13181ab00b201d403c906122511e86024804f1a763e446da431982d606ac02c8fb708fe11f47108e13063235cc073818f09f6048218cc1ab04c60d6c10e86d10e1a039417687a1033647c20a4cd9f02d6355498b81350252052418c468380061a0c807c0d320d91a0e00180d31ea20a343414fa184c606ac98d4f9182b646ea341c2630d064c8c8028f11201e4c8473a815f23751a0e9918263035601643419327269e3e448dd8f3f207e04d48494f919c8a3b1409a8e8a8d074c8c069805d00ea49448d8934f002e00cc81990d704e60ecc93682a51f4208dc10c927f25e24b743418f9123a202140948e5c8437157410d41499be605246b94709a27604e48bc421b8006035c7a882630356016410d92d11b0e387480a870903453b9e6f982630356380498e835b02ea0b9c19f91068e130edc700835b0e1243d210dc0031ea206ac02c80651dce086c6c38d551be604e470f901501ae15540d18e21076e05dc23f8fb71c01086e0018f511dce098c991821b1e224094035d00f040a01ac9938e748437000c7a88ee72646035c99390bf04c6100499891b91da6086c84e51b9835646e4102928c9dcf4a747738d86a53b0ee403280d70356016477381a3202b05a40c181851c02405471050d79da646ec84e50338f424a3407191bb1c893b9e06b932926460ee40d180b31d7501960d58e1d20663e3406b9329237a3b9c03291769ea33d446e4507785f20c14821c3d907ae189a80ac47f1f6f01d4132835b25393d4600180d3051a000c99190770352034c80a8f5101c64d0c8218135025205648648fb70f4249b486b534380064c8c83b8f51202a06a406993271d52019485f90d6a67f124420c533b9cea0304819906d88a601b27bccf79017a03147734f799d160304836440188023de4769913b00d64272200c1ab06b610048dc43199c020c646aa53319e7e08147b5531d835638046f9931b86b61006173840104394c5e9a48d54a61f09cc152530d8c0e179a97ec15d02b63d6c9689046a5f70abc16d52f38efa3d6a969c49d268d4b3e17292c986b20e8a963c43708314b0623f8686a553009408f52a780be063405c52a18056041a94fc5c306ad46e68dc8ec4a5370604982528d9d36019479f5277831e047a8dcc0651ed5052697291b91aaa0d640718148a25344a496e526da49e472600c91b0a383005c8d851bd876e09cc9928ebaa373063413983b305fa0e627d0c16b02e63e828d5c273076e)))) (q (q (ReplayFast.packedGroup 6 0x20c22d8e9a8f4f1da495e47918f8e219c95488bb10261e443e087a721fe39fa3d3c7c1002e46cc9c1814510051e4603f807d07fe02a401381f9046e0c7403c88e10f22357c3d383b527064d7c78f87df010634ba3efc07f00fa1f2c7e187de8f4f39fc3e59357055a18c41ae87030f4e1f6428f865091c323ec04e801700fa23846d448fb8152009c0fc823700fa23ec6af8dbd015201e403e93811ace34bc1d993411baa364c176815b0f95357e04e91c091f7027400b807d00f635fc470c5c500d1204e11b8027002e077c45d92a90f8e219c05480a700fa204c4708665074623ec0e2907a91c308dc013801703be02a40fc809d00fa01ec1bc8e93038a1f8442f91b111c205146af90109d2702a401381f9002e01f403d900b1dee1f2c74991b32105204e332881291774aa4054802703f208dc03f807d042a22ec1d99341261a3c2a7cace4f1cce0bb47374f0b90c21f8c9af90ff00f201ec9b68f0a9cd7057c7ca48bb8152029c45d88cb87460efa45dc215046e01e40128017004e0ed445d835b206e3c1c97b81db26fa4d7a45dc23700f2009400b802700f639ac80692f703b64df43f188cb117604040418e30a70701f403d8d7ea703080c6e9508380fa36a281bc23d04723ada78fc7d5028a22da735c07900f608f411c8e6a9e0f3a5c11d90829cff01f47838e7f02b6057478f4e7f9e0e01e403e8e3902b239fa749c07900fa3a4c0ad9036a6ff01e403e807b028a020c8068e6b047239a29afd35f0fc54df603f801700fa009c1ff85e903be188c17050718ea21eb43284ef7a0f63e8c1769070906b159c10a85d29057116c29847c7804a005c1a68107013a46c418e92a900f201f403d87c726fe21243e5882b10ae0aac16586f10d561d4441a8ef726fa12fc42d4ef78f9606540b0814510b520d677b8ef1076a3bea3e3c7c7020203fc41a47c78f8e040c3ec537f804a005c1a681070152009c0fc809d23624aa40538d491a820bb41d18d4ea6fb133c0988d449de33bbc717815b1de13bde77b835b1ddd486631e9218a6f712f428984ce90cf21f443387e7028a23a29bcc63d022a144c08084e3240a133a87fc025002e04227e1c21508b643fc7e182ed21754dde22d85d6a6eb133c9b9c2cb26e31bcc3a9500d80f201f403d8e65201608ec806486790ce1f9a9b7c2d906a5360e03c807d04a9219e18e807f002e01f4013807b1b0608dc433936f037e4a2c42182d903be0ffc483821520360ed4783536f9b06203404e801700f646c46be807f00fa01ec0e288f507fe241c10a8d7e90cf4dbc4334d8390ce20946c1936f8706243a6afc2ed1abd4db69b482ed1dde3e540af8e4e9b07027403c801700fa01ec12983b32362360a954c0a725514dae2ce8626a6d301e403d8ff91e0a057c73353678ee616027fdc1c522513c1e03c807d00f639a47fd815f1e0d4d96477838310b54d8e2b38582a6af4d5c3e5536180f201f414f8252a6bf05144714f0b80f201ec742ce851e154d467be815d1dad3a169a88f2302ba3a127ffc7010ded3c2e7858ffea6bb01e403d8ffd1cda057c78447af8cee1eba9adc751099d4d5e1c187ec90d7199443553538c82196273bc15f02b239da785cf0b02be39ba9a8c15902b638fa9a7c15d1d1d3b267b7902702ba3b229a6c277036a07ea9a5c271268528fe5268a3f07ce28ba9a4c49d0f5106ee0dd81bd0c4d4d1631381bd06e94d0e0d681faa58f0f34963534181ae0ee4152533b8b2a101a998c077090a1a1a769c46b08e23b4a994c1830171061606b818501714c8624f841ca63b09bc2f1822ea63709bc1249317835e08b2988c02d02114c1e3348c64a60b32143328c82a5fb131427c83d90c4d4bce2b38586a5e3014c77552cda4a202e403d8374a56711b42358e40a53b1d343c3529b9ad2352c0968deaa51b03640658e46a50714bc22e5269809e0432928c07d04f202e28e8c5e523ad46f62ba870b8c8e189a1c3c26503560bb40fa870b070d46ee12d81a9047208628dcc0b7014a07ec00d8068a35713a48d3c49d0839441e24b9106a32306241b58279073146261b59198a30f190c1a48658a2f30e2c15b836ea2af09cc1d1513b83da0c9c861512fa19a0ba47dd51298aca160a887c7790ed944363b78582a2171594941411181d20e72085c1110032042a884c2790741441e1ea8418a20b147426950fb8b0243d6397878687f30b3c30a858687df0fbc00e83f8a1af013485fc3cf07e1427637982c8a127188c2c8507f8ec21ce423a506185620dd2823c74b0ede160430984cca07f0754170503385620b82817c6490a1540963248314a02b0abc16f5005a43a4aea7fbc22706e93f963a687029fb315b42f14fab80e601dc73a84bf0ebe1d342674fa184f20e7a38cc7190e7d3e5e2b8856f00613e4614c93069f1f04140b24f798dbe09127adc2270bc93d46113836e9e230a7c3054eff85560d8a773c1af045d3b8603b80751d653aee1418195077d3ace2b385d69ceb12fc29b4e2184f20dac9594e0180b21c9439092530d16002c0f84dd980f2032c05c4d9f8032076a21ac3cd086a105a6c3d3110b3135ce02680908e130b6402781e08da31c240b986d08e131c247cb817b205d1c260bc817502fa3e6a368c17702ea3faa367c67d0e3d1abe12f83ab070911462b985e2887b054400c809082af) (q (ReplayFast.packedGroup 6 0x450470684230aba3892042c23f0109038602e806300be35c480d8df1240603849c0468f82be02f404340e180c601749be8e1700be35c4070806100c601746e3805f1ae202b404f801f0aaa068c70c83b9076a157c0bd8de51bfe385412e80c705da11fc34792671b0a1ef43df8f0b07394e0e324831aa6fb0174031805f025a35c2901c05d00c610849be8e152706480c70b538380ba018c80d805f1ae204a42ad8d9ca6fb406c02e806300be35c49be9381825236729bec05d00c6017c6b885570abe386426c8e169d131944744842ca6db018c02e930d9b3636842118d9ca0374504986801f002a1564084901aa6d3017c02e8d6f1aeb108c6ba501b80ba406c6ab5365847e02229afc1a703dd4d763a9935b8de60b429abc6250c3e142a99acdf1084a37ba986c4210046007c00a83f1266a04249865335803e0054084806300ba354c2128d50a61b01746ac52ff83561eca954c2d12497204c2c45203885243ec7034e7f840639fa70ece1d08de34f2434c66510d1470600f801502113c2e3248f0aa283108487dc023002a0fc23d1c6510cde1e8a87cc6ef0d8e0832801c6210c36141a744c72d0f591ec603987b09ce71bac1684d7b9af6400c0ae8e889af7057c0ac8e729a8734a46a28d2502b6350a694d0f91a5205746bd50f982be056469350df8392162285bc76f0ead42762b2875a8fe70cfc3f950838aca160281ac4bd09c140c614f83c2a037018c02e88c99aa6108c6a8469580be017434a47ff91921ffa80bc10309a53aae32183491d554046165900d902616023e5c7cb2251402e6b4812d1a953fc6030805f00ba3594030805d025a35227f6c2a9038e1594894863b24a9232646481ed10a5236632186589003236442c81ed10013f066b081331b2d1a5634a8fc11fbf35340978d409f83017c02e81351f7b04a46b5469580be01746b08d450256365a08bc1f50d2a045a7cdcd750252355a7cac24905493cf608192bb0de21d449bd4f1fa6e24aea785c2b706353c2614f81da9def200408a87f29ddf424c16d4ecb9d960c8c19687ee9d971fcc19c88289d57018402f82af062d1d6e31c875b09c13a6e22a806c9d2746c400d81f88d5f05bc3574e7f84ba1eca737c2351cd70adc1b84e6389de048272fc3c7084a100a72dc1a70dab09ac0f8404180821b52727c047249502c605884189bab127c20c4d93814a028c3014d7f879e118a485d22b03f1238e297814c91c305f413692fe91b70ed41b748d7898a22de1ee86268f4f098c0fa46d5819201a210cc05b0b2a01dc2e781ab043240d40f842198f4e086481886d48f4f0a2c3d385f090fb0cfc19a89f690f3126c2ed83dd08d11d863c4876090ef1e0c374487590ea03fc08189a290eb251c0808b3e8d333cf47a084db1de5058e34c816290e7020c3f148718c92189a436c0432469219e1f484d30e9e1d4c3b986f30b0e1854166485787d221262b385809043183c3089374903f0f9c2c0481d8306494240dc3e9208d206639d8774902f15b411085e48feb159c87d85d08fc7059c3ae84d08fc3006499a47db838a0a2412347d9809a02523e8c5670f9b160c3e5d09d0eed1f0e03c807d03aa0952174d36100071e4400182e910fa206442492a90152005c01381f90fea0cbc3e181ed10ee16e443a81df038a3e9c42480a9014e0bb41d1908c8f87206403f8079002e01f401390b51d46432411d823d217a41cc30481df0b1e432c862846b10d90ba600188490f224aa403c8025002e01ec43587cd10e60ba443881090fb10ba63c8886b10e6205c42492a9015602a405386590c7e364c43b86030746220443c85ed022a3fb47ef82e71f79000e3c892a90f960ba44358817000620743e186591b261f4441047c38f8601e4012801700f6042440d87d9820204542ad8ef08fa3173495480ab0152029c31f881f0c060e8c41385ed07063fb48a082eb21bd000e3c88817255202a4053807d00061f443f1821507461fb41c188668fa321ac3ed809d00fe00a400b807d07fe364c3f086590a521f643e8806907ea04541f48d6e80071e4440b886b255202ac05480a700f6000c0a288b70cb2364c1d1854b10ae235c10a88db0a76242a46bc07d00f6406480882e7203522de01280170212156c47040038f22205c435807f00fa01ec9b28d7f042a000c4718d930cb214a403f807d07fe4aa403c8029002e0fd42ac88d7116e045442d4d9380fe01f430d85e89aff205c95480a9014e01f41d188669acf04049bd4867a16e3f0417590f885d31f2c4338791104a1f9c95480a9014e01e403d88c3010623a40a28e4f1cda0ba41d18e6e91f707142c448e180f601e46b3936926ba0bac7358eee90c307b46c3485f8a4e4d4a42dc85b1cbe11ac72d485b88da11bc7f84857a0523e6c175901690a33b2c73182eb1d55205e054802703f11f2e42d87cb028a205c03f80790052005c03e807b10ae21440418e69042a21841ff885f07ee23ea435c52526a5219e435886711c1359e7368e4f05d6399a47dc3eb1ce1219e33287ed0cca219c0a288ee90cf199495480a9014e01e4013807b03f20e8c46280831f29186630c875109991f1e7908f0902b638f23c8c7c710ce1e4447d4d5fa6b61bc247dd36111c3199441348bb8b06204e3b986ee90070aa490147df85520b2a3c8c7c710ce1e4433288808f83) (ReplayFast.packedGroup 6 0x51ac1f593faa95f193433294230447116423284671672123c24d8f1115163aa44fc808316c60714111501f82a2407c1b954ad8cce30829b9d37309a552ae73f8e36a9530414a2592f2a8b71db43bb87830de63acca2d94a7842645e2a52c103288b51143ba54a387d62122a50c1c713c1527e15b91790716190c1a591af06255276321834b0625526e1f58580a933020c4a654979672199459b5495855218ec33748a181c22282a49c2a90591524632383169abf357c3ef548f81ae4454152548da35e4eba199c33314e5522e286886705a2329c37885230ea24eb46815489a6e64eb2a43c7530d360502a42cb6d0bda2d92a41c645081e1402932d2651515520623a88190b0d4f7e37693dea8ff1dcc424547d88ea2064424547b8bd6182aa3cc04b012951de08182ce92e326743338970a8eb0aa419282c8a8e719944a648b787b622daa38c1c904470fac11153dd986a33148bc8567039222eca2d500d8cca19a40828aaf15c22b048bc856707d62a6480693dc9d5300bc00e8ea8a8ab02dc0529454a8df15a42f685d0a8db2ce43338b0ca8d72c54a34c66716c5519e0418474a8cb19945b154638cca33b2a30c665168d517e33289c6a8b32b9ca2c8bd2a8bb1bcc167545b95822ea4a2cc1c905520b3aa2bc2b707160dc2a2ac2a527e5514e39d84749d530f741e78ea8a8a316442e283f0a89f03843e742c785de0b1c3ef544da8824fde33493f6a8971dd43bb86f30ea2511c1675449838e28aaa23c61709a151163a884d2844740b440c8474843f088c10f82b71cde0e5ca045443864228a2a20c9c90cce25faa1fcc330cce333a798c6650cd230d49fc8c5e9e333c64798815b1c994fce24793f2a87b071c894543b891e11a24a0c941128650e61f591eaa7f30fac9fc5437a2f645cc211916aa03f054480f543586ea50ce1b7943183120542a17c2810c1550b632285b6a7b718f49ed542b864a0cec5045429816a0e82397c7870e5e2122a13d4270cce199462a542798ae19a468853d5a41e0d8a958d2b10cce4f52958cc430cd233ba943d2870cce4ac2a11d423284b19a49e2542396da199c58d5421805a0074086541f803a0782a0ec4c50061506e29286410a01487690e90b0a7d715a431993eaa8331344a0bc7510ee9502e24d827b281550563b08536a81708d401784688bb312fc2b486330bb21e1c3c587710ec60a9ca058e74a8270c54a08c18701de0542a07c7a5281b1bac3a582cb0c2e133aa05c14306e150164e38ced14e2347ca028bd3020a07b479954098c4e0dc432183a0a80f18fc2db8627056e4762a02ca71038e346290bc115242d500e1ed802d0c82142c46b82b7023d500601882bf27ff131c31353ed8ace4fb442b53fd897e39d490684cca7f72d749fcc56727da16029fbc66513014fd6263811b205d2d764f88b5316c62d7457b8861897e15a431985ed10c14fce24d860aa7e3199c3348c1ca7df3bfc90e92b6a7db43d42eb53eba7b617629f4cc370cce335a61fcced0cce30fa2ecc5690bda17629f3c7710f0e175a9f2c37d18254f8e0d78590a7c30fa48f653df863e1f7a9eec3250fbd3dce7b28f730cc23dc29edc7710f0d4f660bf80b8a56b4ad45b553d7a6ba134a9eac66518814f4e5a3866516894f463328c5ea79f06d413b8234a79b26a433289a6a797185c16553c98c5618c457f53c796364f163328b1c8433096c10c4fb782ea3eda042c0c3010940de068806c9e0f40dc78353c3818e0a521c3c179070d150e23f85428b67127c2d953c18c460dc29dfc17f02a14d9601b936491c705dc471487d868621f299dc48b26753b760608edca6f312f49bc421784ca085a3cfc0c50f3d1b9e06186e68f3b121c3ce479989061e622a2c17d0a891e5e1338796a73f06dc9cf538988f64e229dec18b02a11a3e01a868ea777060409050e5832243920a4c0ef029149b6069926c8f27034c3c953b985620dba8a0c5a1228145fe13b917ea76f01cc03a8efea76b09ec05c53b3893a13a421a53b186d60efa9d7c2b706254eb6081937aa7571cbc2c153a984e207fa9d3c1c5274b0834894876f0d894e8e015801903c14e8600c802d07e94e7e17b81fca73b06b40fe539b8c4a0c5a9ccc2b106e14d460678092a69f069c10281ee8f4f06ac3d3502d87d64bca804d35120591efe3df934f20114e5e31c862f0c6a348209cc1391a81036e06d80d70ac14e56324864708354e4e1a1833d16154e461f583e914594e3e67383eb198d24c602191ac925724ac49883eb12594e360d781dea71715dc0185389879211ac22e538786ea0e8a9c2c5a51ba946be0da91aea70309a417381f2a6fb034474d536d81de493a9b4d36926da248c0e38930a6db070c0e28946a6d3244448e81c9122549760c683a0a407089c12851418c361884915827103f51c662148471018211f41e387191cbe1c843a084a48e3310a423880390182144c1f68719094905ce03980e502e6497287dc0d31d35406e0369235014a1ef600e84168dab165436a40e1a0361ef4070805f00ba10846bb842521f635ba042c15f0109406e2ac80e10f7a45049b447bd8f7a156480d4e278846389a80dd01b0f7a4504094855b26d93c2e25f84cc9cff069c73f4ea983b6164273cc07100ee3aa26c2c4c90c4d1efe0af81591cf11ef680d812d00ba038480d81291b46))) (q (ReplayFast.packedGroup 6 0x510c5c74ef184de08ba750c2bd0ae2189a73fc1c3059134668e181da9a2b45e41c5948c99e70f3c23347598eb21d7a672c6470aee189a565c6210c3a2b2a66fc37506e209e41174c3f838e276a565c1f70b6d2b2605a815094a3188c1b749f5855203fc19191fd02c92186332894e8f7730d40418aae8ed71914313452d91760b4226ec0c31cfd087e3c3876b0b31078e233852d1d52087c26e8cab0a5a2b2c5a18467079e0f741ed801d005e119405b8cdf03c607243dd8ceb198216f45d88ce5040217246408a5107ce34523ddc4dd043e518a296c21f09ba119424d848f1e2230fa26ec52d043e475c22c846508ce02dc247849b005e00b400e83db07ba0f3c2de8cc10402170c67985c91e2208bc0f189f50936123c78885c3016a116468c84dd19ba2b2463f8ca903920f9c43044dd8ad217b4319946f0f0e1e243b587bb0b32165ca0d89b702a20a9c1b9877106f2198c26e8bab03da292268ccce3195e2b3c5da8c8519d229541f381c91a2b07b483a4cf388ca14b423383db07ba475c016821f198216f405a80b708b2506c80f8151042650249f482a719e6199c61c8c3d09864faa679ccdb19c62ed4261856727b63aca660c2b70c86189a4facb47167e2cc45a08b2128de0f9c397452d93ea196c2964941928208ba32dc46508ce123c24d8f111d5114b64fa821f08ca119c05b80a5091e126c017802d003a3c440f1822f011e4f4c2968cef19c232b456681c9134e020c74f865b1d4114b6247849b22f24f4c0528f11011e078c05a866519b6338c6578acf176a159c0e482a9064a18c40a889a90592020c3748e651d3e14b43374c53838629324fac21f2561271e2f582830c1526fe1f594a8937312f467949b782a20dd24ccc3e527f925f60e481c713a125c61f593fc90c342a432d90a68bb307e42db421f92e2170c4b88861043e475c4be85d9293e1194233894b126a26e44cc849b27e600bc00e83cf03920fac8ec81e30b7a428c85490750b2a26fa4becae710c2087c23289c709363c44333897c92e3087c43089c70cca27124aec103099d25062b893e290c32b9c4fa821f23ae01fc22c846508ce02dc05a849b005e00b41ed85c3283616f44b885d9045e527c0a8936924020dd490982a70c3e196428688610ace160c3ba87770ea21bcca3b894090c325744de89b1136e218448e49719e22407c4b8821327f226f4333897896bf0c8416449f598a62d7c4fa4c53843e314c03f846508ce02dc05a93f3005e00b400e83cf045e078c6308cc1139251048bc936912c6266c4d989bb205a0aa431b84bf0ace4952660c665289a05449b4899d137a248490083eb06760ecc8474c61a8e6253a629c21f18560a7ca264c4b9a36199c62e4c2ba7e611925afcae708ca119c05b80b509364fcc01683dd079e3c4480f82490b212b9e247846495bb014c1fa4ad587d6411a543d47f0e9e1332111c6691869087e10f822313eb3aa42334223843e088c56a8ae7293e30ac56e89f5020a119423380b7014a02d424d93f3005e00b400e83cf045e024c0a881e3021e0dcc2e483b71e32196c7a18f87038e4e424faca8708ca119c59a80a5005e00741e783eb0106024c0f18e99038a27d256ecb5f15ba041423284671982029424d802d003a020c049810f1c9a196c7254c2b9a1e34645b584bf020a5164378875109a20fac6664ae78446087c95a810515ce19945728d1708ca119c6158cca95cf088c10f92b5020a3464573846508ce3334615c0a5005a00741e783eb0106024c0878e4095ab087c2ecd45508c9087e1118465091e126c788821f0b864a1a10fc467005a119405b80b5091e126c788901f003a043c0a883dd07b6088c8eb928727e65024a01821f0b7a172412482a70c3e242c2ec866718a6316c6158c4b18c212fc287853b21391766a028b6a844717647988223020a475c03f845908ca119c05b80a5016a123c24d93f3005e00b400e83db07ba0f3c7548093045e0544087945522f20dd490091d90c3e0edc2db8f190ac22b5432d8f2f1c96056c78b4ad5820a49942e4941b1a2a049c2b38ef115aa0724a54858307d6516a56aca99022a2b52932cbd514e6346c57483210386522a806c0a5016e0a922eccf310446475c22c846508ce02dc05a848f09364fcc017802d003a0f6c1ee83cf1e220544087901f042609242c892650cce4034a049403280e172415383670bb24fb46118c29097a4faa2eccc510bb23162806d43f1452403462e526588ca02dc233802d016a407c1098151079e0f741ed802f093604148eb845924ca500c10f94070b92345475993ed0f0e2e7c9ef8c2e9a2b331467d8d15193a0ff41f28f7ea4cb50fc5398d1b201b0fac0e394a89e63088c79886690cca041422c846508ce02dc052802f005a0074754809303c608bc087900d27ba020ca388e35038629a2798c45908ca119c05b80b5091e126c9f9802d07ba0f3c788901f042609242c88f3096bb032c04748518202133a111d4af23ae01fc22c846508ce02dc05280b5091e126c9f9802f005a00741ed83dd02a2024408793fb1d5208bc0f194550446515c900837503f20ecc1db82a70c3e16dc5ae946b2836049c42881011e31214632d92650bda2ccc57c808310a151ae59b8a8913ee521404181c51d414fee0a88f11284651b480f94072812170c10f8213054e) (q (ReplayFast.packedGroup 6 0x90a43bcd971f7a35322e9c2152ac221dc2e9508b8bf2179283dc64527fd3c1e03d807d06e93ad62c880511d693abe78390f31d5e08fc83d508180fe565275ec19106e13ad6ac694509d3b3a7487b8ebd047a422a74ece9d047208fc75a4e9d9d3a08ec84055bb86fe0df454655b9813a02a415255b786f62bfaadac26f04ea1792ad9c26f04590d7610a835cab63011c91a55af830e0482ad6d1111d7e08fc84655ab85fe0dc292cc0b324b156a67c9930ea24b364c8924edd80723b72ad3c1af04655696ace8df6ab471994ac84afd865a0ce457e55a185620b72acfd457076a4e641a9559d9ab204ac6bb559b8ada181c2f2559983120e726cfc02b1b3d565e1f28cbcab2b0f3c0185593879e4fcc2315591867a0d144fc558f88ce15bcac6c3cf0b21562e00d802f28a1560eac18d58ab1317cc3898710ab0f0a7c12b558585020e8aac1cd772b0304a46d1557f890a1e82abec353206155ee4fc866513ed55e614f8251077e55de13c823487b70f6c2315403862e0c4c0c6812090e321c4aaa9402a9b70284a6d557584fa07eaab9c2810c0555c624e8418aaaf555c574556f983a0dec5ea556d8ada3f642f481af2aa521c61578870aad70d041958a0ca2c344fc8b0866122c526e6a6a89b919b1550632395490c4d2df65be954096e30df45b85569879a553a634cbe3042a31a2ab3c1c31b5955965068a1706f628aa507c1c327dd27ee50789fb13f9558e11995531fb137866f08daca203448c8508239220155860e192b6aabf0c5caaec0f30c4d556e52a8f0b14c95566583821516d1555e69182151839555632493feaaa717a42fe822caaa30d5416d554f85660ad4018554985725522a94c061015e54a2aa6cd930c15552e05a8418aa3313c443ec4e70c4d0cce199866510f93786a8c8de0aa930aec0184a0f86fe0e0c507554781c21fdaaa2c27f03f5183e30784ccaa8707b4861554197c20e0c5c7553f85c60b841578354971b2e342f68b8aaa7b306c2f68c16aa33080c6e05517aa32545aa9dc649098e0aec31344e1898614ec2705119980a4adc5a3509d8c4a0c4a199d119213a0ccc5b6511998d60cf458e509d866e42725bac37d06fe2dd282ed13f22320eac82e5539874e0ea48295537866a27e2a9ac64b0c4d531e02883f1021a0abc1e9487da98e21f419c8a28aa6754cc194833f141554ce5c7832d14512f665ec838317052df61bf837d16f954c6a7b80e12a5f1994458552d9e5e278c19489e481d703ac0768626a9bb18aca6e552b83060e7a90ed2b706fa48727dbc1ab1f6d54a602f80ad073e0c42a93c549023a142a851c357214554963168cfeaa472bac1c18b00a9935324909c33d2425379e1c68de6aa43147464a551daa421474a8e552199ae145c642551faa421474a8f5521986e145c6105517aa2e3102a8cc51f2a31547e2898c22aa3b144c647551b802a008c02e806307ee115aa8cc519186d543ea87851d0a263232a8bc5131899545628f85211561544e28f852119012b0e28f85191585544628e8ca6aa1f335428b8c82aa1b3b9c9dc550b959a144c5695509a4960b22a83c33115fd541619c8a0aa98b53145ea46738c7a130c22d853b0ce647caa81c50724ee1402a2cd4590969540605180a1074153fe57181c916c953f60e481c713bd53ee1e6841aa9f312c425c92cca9ef038445651f38a7647caa7ad0a70ca1295e25e8a56a9e704547ee54f18c9a4ac2a77c273074153b63d28650a3e7130c8f954d987d65362a75c1c713a9219e0818866a9d3199c61944a9a59612a261ccc390cce336aa73caad29cb199c57454e3994e53863338c2ca24f449c85254df85524dd2a6ec6350c6e2ef23acc4c30eb1536e052854aa9b30fa463b54d787d223eaa6ac4bf09863352a69c0e1110553462b485d2a43f06bc90f54cf8c2e39fa3b0d1f9078514d62e887610a694e2e32286270aeb15d49c554cd80a6532e1f9802f03bd0cce1998c6aa9933c5ca63c87d163553161908a72a9870a0c12154c1898a15d43b554bf898a46f2a5ed2cb09491cbe397948aa977031c13092448eb318f43ac54b986aa4712a5bd37109a15166a2c92f2a7f34fe43744759822a1d62a50c1c9294152d6154832327d152cea0b902ca6eb040c28e93748eb31d642994a87897a0fac2898a868cf319e43b6453f8d1a1d9c29f54b18cde1db49b154a1a9422a2aa57c5650f3552361f48cae9e5f0cd4797548b8ace174a9a2d34519bd522612294858dbe1ddaa3fc1ed274d51de0f685988eb31d6427154739cea51c63b085d0a8db00bc264546b89a2505c424546388b611caa2dc1c929255166905876ca8ab0fac7859443a82e16228c2c27b045d460e1f29185230611b476f5409855212fc9ba540787ca4dca750c02f1d4150160819372a80713148cf53fd893211929fdc4c50c4d4fe6905853296bf0aa40e18b5ea7db46bc9f5c2fb06dd44261ba910906e14fa60819488a7c7116ca3753df87ca47b29eec1af1de14f6e1f290711e154e4e39c874ea4cb006c01783f09333116c4cc470b8ad61c2a909c33113c60d0457551fda7262cb419a8c2ca15303844184ea1805613247504f17867a0cd478b50a78c5618c43168bcea1470484188509d963a0d044fc507586e20dcc03e8f30a08f01ec03e83729e630af415f80309e5f0c8c19c89fc9e2f) (ReplayFast.packedGroup 6 0x166ab65c0a123613e967d2823d0472395a7d2ce5104763e9258dcc4112fe041458d56c989fe189a491d6c9125a040c49156c981fe040453e56c7898614c282ed53920b93e0e9598f829f1b5b1c7c6846f1c8d5b1e238846b1c89562e01781b92b160fdab62c47d084e12aab61c01d08315b0602983f6ad7f129cb5ec73f0e62117ab5dc37503120dbab5cc9a502062522b5bc1030202253ab5ac6230bba4e1ab59c0f50739261eb59899f0a3a261ab59c5170a262612b58d51d0cce547a5b8c37f16e15abe5da8c0506f6310a606cc0d177e0dec62756ad93ca25f451156ab965e199c5855211828a48427efc8771fbe35140958d60ad53034c03756a781a601b2756c0831d5951c6041810502cd3c5625e8511099d214625f88508f7f1efc78a537f802e009c0f048278cca209a298c45b28e214c27afc23d04763cda23bc08308ed3c3e03c807d04a539f6ab093551f7936a603e807b1ebd35ee0ae8e7c918b35ec78748819b52220469582391a61220611d823d1b55209e44088ef118a209c9bf87ecad4b01fc03e85e89ba336f42e78dd0a0c31c8420250018e4e4002174d04705d1374e03e807b20c136a66978da9047e374a87cd0f905995a8e017802d05814ec69d88252ad4315b401682271eb60ffcb4fc49b08c55a7603e807f07fd5a6e11392032d330954b4bc0cd01215a568e295a1009e59cab49d34d22821792b48c665165d521612394850b0d5a3e99183c2ad0f5a1c5a2568d81a24caab45c33914a55a263328c4ead0f0fac59b56858cca2952b41c9bd038e2482938c05324e20fd240cc1c7123d1e0623b88190b1119de33b8780ad03071453e567f8cca26a292ac22722f116062b292550b0107c612e81f0acfb1594a4a567b934e040c4a656798cce340ab3bc10316c958360818b2c807b00f4b065675882a140aa0ac647063514d629a845b0baa184ca0a453588b614d2b39c2270456077aa3bc63b28ed59c60e3832105521f42b37c4e90da548b600d922cacdb012404a566b85660b6aae2d5c500613af60c58ebcabdf07b415682eea40f54fc1ab509d80ae016c6b84679897e159c1f5858108b619e2845d1eb097a481a415c4c310553ff62b9908a9cdb4274736815d1ff9473e11f80bf239d11462fc8450a13b057c7364e6782be05647334cfd99fa144c6734bdf8c3a42725c5cc6517be0e0c5c5522184fa07e2800c16f018a1a42796c27b04693c9e31d81ed2bdd3c96248841c9ce339c40ae81591d0d39c6738815f20013c3e7878e429e0b3c1471b4f1d803a01a278ace491e2a056c7964f0d9e1a056c7924f0f9e4e056c7874f059e0a056c78e4e839c8238dc721848b034e0f1c21292209cdb3a0c0ac8e6cacd3299c4fb81c913bd599e0e181c516c12a56b338af703862a52b33c1c7038a29d268cc0451a31599616c83c29f873f0c098812f1bed3f0e6b5813b1aed263e7e1898eacc735a40988deaacc336e40988d62860707fc0fd83032455597e22d898eacbb06ec116565ba5c62642b2cc4991afd595e0988d40acab06d498956538cca297ab28c1bb2331593e156835eac9b063c0924fdf826a3f7aae1d5c31a95592e03a80731cd13b8e240848b1dc55926094812f1c79491e03a825b0472491a071c0d501c5591e0da827703f1591607392bf023d590e31f86412c8307fc0598124ab5f03bcad7563f80860432b1ec49707aa4d1a997c1dd265e58ee1578347009e0b72006ce01080a003400887b2ac7345049a58590ac6f109c2525635891a17dab19c0e7024558c613f81fe970306340924337ac622e0419b8aeeac630cac1928b0cac5f04143ef562d88f6129ab15c10109a558a655f86651581521ea4384d2ac4f1264231550b8c4a187c2824ac39586542ab12c3910775588e9f985fb0bc558861c983c0ac3f0d1c912561d868e4beaaf5c5670ee61e24af58582a41f483c299561b80be41d40778030ac33199c60f5193890a11fc2469192a4d705fc03d80d924d5585e06384a6a4b7060c92d5615a45607f2b09c5ab258d584623e84db1cbd583e03e8277017108c624183cb080506f6118822d037a178ab06c3c7084a132c1f6560b819e123cb04c091003a118ab03c56d0bc958163a58728ac070bb489f56018ae63d6aaffd1fb02c157f62ef8468abf7018402f95f98c46186c18b55f7855619baafacdc10b2a37c2af9d10f0b3557c6062813eabdf0ab41bd82eeabdb1dbc3c291292bd7522c0df821304a157a6109948aabcf089c9dc55e59eb6089c5284085806a02129e1c261278555fe29c957ea817177ca055365817e4d929ddc0e7277548862ca86bf0da90a760229220852f0a7414b80b8abc701448f48108abc30ff470b55df8ede1622aeec1450a65576e08292baabb301441f855d7856a0b72aead22923f64aeaa17c273285d574e25f8101099e1d7491455d183420efaae7c25704aa0a5c11a55cd8bca45fc2db55cb8236572628395710a09571e08d8316ab8b5524aaa50f7a1ee3102a9cd53922460eb483155c3825235a244cc6671131227e3328669113d16d62da8626ab8312fc26855bf80a20432ab7d56f18d556f62b8958a87bf13141ef552580f60e740568030a7f719249fd5397a72e5492acac25504ae0a6411a558d868a0cc44fe53ffa732060c88450f7985a143c62650f38bfa56d43054fbd842a))))) (q (q (q (ReplayFast.packedGroup 6 0x474424084a31c8a3e343c985cf07925af2923c0a5081a5b9a922c02f19ca106a836c17125b533962218d24959710ec87042b985722b2c67250619c6e169c9a641a99c86108483085930b2a38dc22a934b1c9238d40d4879ea0c3390c1e3847d0842101439087410f3d09967208e43078e11f402d807f08425b9474984990c0e39348368e331a4a0174069931f26064c241398e371c7238fc2ca816f20c20992836c4a3018e155422b4793adca128c7228f8d2c5908e624f8e9304ea4c7c00b879283df5b9402c84551c9e39040f784231c961fe496d41ef818e38cc3598e45093201fc74981ef1c76034c98186071c6e165472641ef8b2608e494b8e35040638dc0369235014607ba11cc0c71c6641b4b7781cb0b26031c71986b31c8a11f4b72805b00ba08e49228e39248e39342ca934d1c6d491e2ef8d928473126403f847d2dca016c74980b9047238dc2ca8e4d0d9609ec71f8e390756491a11cce932c1e09fc71c8e4d00ea08e4a5d524580ea08e492256f181aa01b2b77d2971c695b9606296e29d27349474996ee888b108c2224e93ade2391cb728e2f030e38c403981691d2638dc02c81811c6603140c68e3f04d2063c725842125b55bc669284532ddf028403656ed837608d2b71ce3326fb031c6924e93adc606047198d251d260c0471e80a100da04ec9be56e39a4a5b8c7174e93814202cc74956e59a4a5b8e0638e33014204c4036937d88aa3922933d1b11a491e5e24f93468a87035c88f426788f60f2422f41a9807e0f1c062847d00b61d043a387212c22397c2028e2f09aa135c2c98e4b269a063c71c80750352099c009869101be5b9409341ef803607ea063d2671c86150c72696ed0a8639349be8e49018e11f43028e46818f034410d8e410f2e38dc2a18e4d03965b8c72f80c70e4a38bc929916f05ca07ba933c443206d07be93381a703de080cb76c6071c755bae1409385093e00a405c5267a64a38d208bc1311c91003e2a58e4a801705e402b82ed00121a2c9339291001e07d2004c0090016045ab73c0691a495b960b6816f1c5e0c2c71f555d81e25572b6fc43b1c8d5b660c8854aad8b173411a51a3adb2468ab2ac44300d9592622185ab23721062a55c01700fe0274722806908a6391c22186b31c854c7e02e80d301714c2e17d830b234b592471751919c620d641ce426580ea0994345518984ba098c71d930b1c711ace0b986b2a0db05a40b6816b1c5e38c427580ef02411ace062805b08f601dc8368e3b03961acc3a0868b02e205b40b58e4b1c5e38c407796c525d63922836d06d1c960e249598e4101a6031423d90fb2362392400c96370e821c84118961109aa38bc0c78120a0db0e2495980c508f612943a087210462135c87d8e488d6711ec062805b00ee072c3598e4b02e24692359c72104621354359816d02d638bcad78e308d67072c02d807708f60314343873d0d66031423d8e492c6e4acc741c44d2b611ace23d807708aa4a5c71a8e830d66390a741d1ab0b2616aca5546b388f61cf47278e412566108c25241cb84b2096c12e82611c7238dcb2a8e4c82e7108c72080472311031e3cb8e3704ba034402d937d0436392472083c7026638f499291b300da38d40198453034e080c723847d018e58440b9871f0e4a38c493f86b324a607bc17282ed1c7e072c1da91911c711e5e2a18e4d01a209fc2d3931f03f5150e2f585431c5e1e5c8368e3a8f2f0e24720848b2dc64df47248e5f0e4a494c068932300da46c471a801b0f2e09c42df81fa8f2f0fec71b8e8304d616540d3820503ea38f41768796a633060c18c506d81a2086c72096e309164df40368e490842114c72f96e51c8d150e068854320da391a2a1ce4d01a2086c72083c726320604b71848b2dbe100c39187250ece494cb738e3b264645bc71a82e50c920c641db83b91c7e38f4136934f1c6e0c248a0862709ea392c0be86610a855ba602e9303261238dc74186bf1c715b9e726848b2dc6034410d8e41078e5b7c20196e58e421d0406384aaadc71354b718e2f2633060498c56e389b6137c72485551c955b8602391b2adbf109c2118d251c921a2472056dd8472080c14856db816a118a97fc3cb0792390c720843900dd4a4e03a92fea4db080c71a8d25080e1a4c723440784d6165424580c71a4a4a5c72496c5084e1d043a287210ed2101420385f1078a0f2c26b85cd1c8a46fc7255189884248d20d2c25d00b21ecc95e9245034a06ac3b482371c7217c48c491990b9a0d9c66f4ee38be2173423447b9831a049408f84eb003239242138e47252634923cbce3f01ae1ee235fd6a708420e24720844308a6390c7718595078e1afc1c48e4101a601d413580590b2a1e5c24583c705ca45bc719832d1c7a49b471f806d0842114c20290011c8d5b6600e9292a5ab16541e3848b0811072e0d4823903964b54b6bd00525714c5698a850aa6d7168c9b556d5886e4e12b69ce0d08463892b68c4b30ac15b3e16d92251cdb013c0844b0d961a0cf419a8c32961b2c341a18b368f8f39b43e353e594aa0df45094c19a7ca31725c5cb8b18320dec5e7556f9796317c1bd8c1497bb2ddc5c4838317b92dde1bf837d16ed2de65c5837f06fa2de2551c4ed09ca189a54dcaa3151e2a6c1c18aae954756ec54c837b15453f067e08da296fb2df4ab756cd8aca) (ReplayFast.packedGroup 6 0x3c407980991c7e11840b98e450b2616b41bb8e4282e7176c2ef81730c4d118604d80991c7e03cc078936b2ae50dde0ba8025003e3a4c04d80b90176026471f81f91c6e03bc718825901be120c10b8e4b06ee003603981f3001a0b943dc421780b201cc0bb81f30d1a0b94931924483eb17342b984610f2e0f2c7214175813603cc078802d02ea390c67287a882eb0094749809b03f238dc0ba8e4d24da491c71d4175813603cc078936b02ea38e430186050bbe391c7228d25018e1acc719417581de03c40fc8e37013238fc1098e93270e181c17e8e3b040e38f20b9c30d270d026e04c8e3f03f238dc02c80ef1c62096401280a508f212540ba81f5042e390c2a08e4d0136128424d8e471c9639140bb817326624bb22a0ce3924da38ec35f8d24842f07e471b849502ea38e423c80a500b203bc718807304b2127424b849f1c96391472681770a5e1a4439a879d25fe34920fac1f91c6e12540ba8e3901de38c410b8e43093a125c24f8e4b1c8a39340bb852f0b9e07d4530421783f238dc24a81751c7211e404c8e3f00b203bc718807304b2037c74982171c9a128424d8e4b1c8a05dc34692bd24c6494c47192cf23dd085e0d5847901de38c412c80190daa165436092930e4e05dc10b8e4b0796126472244959a4a5b9472380c71c66030c8078e3a82eb03bc718817506ef05acb71417588f207e471b805901de38c403982590d1a4af434892630ed21cd40ba8e4d06ee125c7218595092a17342f84495805a119a10bc479014a085a1bbc0ef1c6201cc12c847903f238dc02c868d24c61a4439a81751c9a1a2c39080a501be00640158e4503ea08d41ac88e31c96127472185950796085e2028d25084201a20face451c9a11e4039825900b21a4439a92bd0ed217347ec81f50a5e392c24e8e430b2a17c20fac479005a006423083cb0792390c8758e4082eb11e406f802b093e128424d8e431c96391429788e30796462204cc1f91c6e01640778e3100e603c412c80df00560de40ba809903ea0ddc931849508f2127c250849b0d22390c7258e450e6a14bc47183cb06b6085c2304495813203cc078936b005a02642a081f501de38c40fc8e3701e203cc012801f1d2602e4249860300b23a4c2e685450c4e177424a454589fa152a2a0c09903ea03bc718807304b205d40fc8e3700b200b407880f3004a007c74980b909261a4439a837724c60de406f802b1c961504722852f11c60d6c71c85af0bba173431384610796390c27f87968a8338c423480590b9a177c24acfb71c71124e2498e4b091212147218e450f2e4744b644493892a390c23e8492892b13ec3cb4377813207d40778e3102ea07e471b805900e603cc0788259005a1a341bb8e4b092a11f423d8e431c8a13ec2d6963c892b02640778e3102ea01cc12c81f91c6e01640fa868d004a007c74984790172124e72380d51a490dde23f84891c8616b4b6f8dd483eb007c0128e9301765b9405c84951c8d02660778e3102ea0de40fc8e3701e2096400f802500563a4c72681f501765b9405c8e470922124c2478e431c9639142ca86610a5e02643c787332c6a1e6410bc5cd0b5e38e204cd6e51c8e124c725848f1c8a14bc04c87670a8107d672680ef1c6205d40fc8e3700b201cc12c821706ee1a3434587670e4207d426a85451c864b5499d8e41084256c4692454589aa03bc71884fb1c96151429785b58a1239120fac0ef1c6201cc12c817503f238dc02c83770d221cd495e876924a600b40fa8e4b0b6a1654721963d08362b2c72284371c8e14bc9c48e408b6b19841bc81f91c6e03c4077825900563a4cb1a85cd0b5e38e43d382e5024907d60fc8e3700b203bc718807304b205d41bb868b0e424af4929802d25a6390c2ca85b51c7a0b9c9c081f5269e49b40088e351c76349420284210d9916d6b2681f91c6e165402c80ef1c6201cc12c8175257a494c1bc80f301e2006401582e5060a1e9c0fa81f30c4e38e40d3926d1cde38d471d856d2ce64c6a1bbc0f101de123424584871c96390c72291e12c79085e74982170c8a191c09242178b2639340778e3102ea0de40fc8e3700b203cc0788259005a006401586270ae615ac2d78e3906ee06ac1ad85b5042e087411b85cf1c8a1c3c94981df1c6a46fc0e28e4b0cc23052387c02d08f211a22dac07304b249fc96e848b090e390c8eb8e448b5f0dc411a41f981de38c403980f301e2096474981f905ca0c3c18583010c4e38fc71e817525b6390c02d85b50b5e15cc726925b279e122c71c9267257a1c3c8f883a5074e0ea471d83191c65499e00c80bb24cd4b6e0fc80f101e60c3c313802b0b6207ea8c4c46106b25b122dac02b03f507e601581f884b3462412c802b03f246242da8e4d04da38fc98596e282e705cc692525b857603bc18583708b6b462412c802b262516be2d785b4a31338dc12e8e3b1d26009412c9189248f4c7c69251899c6e098c71c825d1c7609a471f826b1c9a09640158e9323120e8c92d839f046a0aec71983b30bba557c18691a4a31309ac726849b1c8a1284725801f2312391c1318e3904ba38ec1348e3f01be0d641b58e310a5e238c3518735271239041c48d24a31309ac7268e93092a4622922d2c911c5474624d85db08d11e4e7498120836b49140dc8e4d036a38e4017801b248e1064b0984211c82)) (q (ReplayFast.packedGroup 6 0x4852275c7750e5a10b20fbc62b0c5a342c2d0862b0c622f143168d0b03ee0abc477862f19ea23ac32695550062074c9979426892b18ac31685b91a15120e31584830c5a342c2fc8d0f0b7218ac5ad8d07092a126619d8a64892b18ac5328611038e1f42249c3e919b5120e318862b178a19342418347284d120e31586290c622f143168d0b0c0217fc1578493090623bc95385a7062d120e31588ef11d61934241942689270abc2d38312890702840d0876088c346bca0a445d8a46140a203c405134203fc59e44058202040c4a2437794ba0ce45a7430da3d2054214ad5a5027235ac148c12d1a9909be6fc8da5025e35e2132c61d0c4a0c5210fd46f0ad2087a12cc0b303f5090614f83ba847338ac71686611c090876b698e1683f3190c911949d062a0eec8a0887d2b5d07d67e18fc083e7041478f84d283df09049aa82c883cb0aa49f441cb8a3219420dac2270bd106ae311861b062504e6ace8133027106a6140932882eb042c43b417381d205420a5c47f018211b4297814b0d46498c39a868108ba0014043416f818a4b020b5c04d210105361ed8626828f169499040098012349208bc26f1f29031e9a592390b724cba006d22b03f5002e03491b92d8500260048e4d0016390c2219385003a48d2005c0091c9a05ac71d81cb252a391cb7280c71c660034717816d00ae11f40988e4908aa56c494b8e411c6a108c005868b0e4205340ba8e37040607ba005c0750ff238e41019060801305ac71d80c71c6600347178009022e390c94a8e4702e638dc936814680134a5472384810bd605ac71d81cb2dca031c719800d1c5e05b4221816f035238dc0d5807500ee01cc71c8e451c621b4c88384d50b2600240058e3f05ca38820d5d2951c8e5b94240800d1c5e015c0b58e3b0396031c719816d088649f42da92951c8e56c495941a988864a5472385ab2c9246e49cf81b507b210749fd81fc82df031c719800d234905ae0638e332956034c0b78e4d02d601b20b7d2951c8e031c7198e93047207d472186b31c8905ae1c48e41252a391c0638e330886390c0d486b31c960994722400d801a4a54723400d83e6031c719800d1d2606ac0b8816f02d6392c71f8e3109f613f472186b31c8a1264231839d06d2235a0d5c1f3018e38cc74981ab1c760e2406994ab03ca07d40fc8e4d1c9613ac24c84fb1c920994b7486cd1c6907960638e331c8a1acc0f28e4283f314e40d58e3b018e38cca5584a303e63a4c0fa8e4d03f2085e277856083f306ac71d83891c82034c0638e33035201b20fac49b04ea4c7a0f9c00d0f2507960d58e3b01a659520d5c0c7001a3a4c0d58e4303ca38f4719800d1d260484277813b1c910796221806d2036047c91a80a509ee0be400e87a8835706ac7418e40835711f402d81cb2dca00347498423078e079422a9297024238d426a840303561c8471e868b04121fe20f2c3c70846031c719847d03965b9472481ab027638f20d5c05b018e38cc0068e930242047c92784d505ca38fc20187230e421c3434586af00e646420d2c045246905d623e842324dd05ce22a80c71c661acc722847d21f601b491a814d1c76028c052801b003a1c9413081fb0ed2164c77141479c8609840638e3308fa5b940a38e37080e165471a8e5b0d824a4438986e50be24f0c14886e72dba17341d283ad046e38fc71c81e51c7a0d9c32b82e106ad051e22a81470dca1c840a6c47d00da393c91a80a31c82006c21183c703f6164c2024147818e38cc9e186e7074a0eb471f8e3d05f649d206fc43b220e4cfc1ec85e2813715b42c84099879a5b52006c00d1c5e006469280c71c6604c48ee8e488023177c796400f893657f2006cd25001a028c8e4400d81de38c407980f1005a026c0068e43001e05dc72584fb238e4d1a007c025003e3a4c04d80b9001e38cc94681471c9a150c71d848102ea02ec04c8e3f03f238dc0778e3100e600440d2400f801a390c0a38e4d005a003c24684811c96391c27d8aca80230034721809b005a164c6728418801f03bc718816b00e60964012801f1d26026c05c80bb03f238dc02c86910e8e0034721800f1c8a03c401680110b2658f420c91e1084210ec725879f1c8d00460fc8e3704b2009400f8e93013602e405d800d1c86003c722817501e603c401692931c7211a42f0862709fe16a49a3400d801e39140a38e4d02ea009400f8e93013602e405d80991c7e07e471b805901de38c4039825901be00b42ca848b26fa38cc0b5868d257a00340f98e010f66498c3b48e4b08d20b9400885cd081217dc29d92c90299003e0a38e4d090e009400f8e93013602e405d80991c7e07e471b805901de38c403980f104b2037c0b98e43001e046c8f083a31c960d640bb925f11c5003e0b98e43028e39342438175004a007c749809b017202ec04c8e3f03f238dc0778e3104b2037c01693470b26085c0074173828e39340fc8e370b2a0dda0a3c175004a007c749809b017202ec04c8e3f03f238dc02c80ef1c6201cc07980f104b200b423085cd02e6391424182950926189c2ee96b51c720b9408d81ab23de1ae4948927f0e621a2c10e814703e90a5604d8e9301de03c407980991c7e11840b98e4502ea009400f80b9017638c412c80df061a0e8c1d08359074a47e471d82950dc61a744718e4b09fa5b62241ce9301de) (q (ReplayFast.packedGroup 6 0xc7495f85c929a54afe3328896a57b189c1b6965ca423130c908500f84f2403a8bac1011e293cae8ba815d02b63caa8bac00902b23a32801c07b27b13ef636f8fbc935f27244d9853b135d029e0538dd3073d3fd632485072006189472e408988f611b425292cb011139769fd95c489b3397426f84d922e539768ba84db22f9216e01693bc868319944ce432b86562f24503834117110cae1958a67064e3172195c32f0656288a3ccc85b0f3239742388ff4a31711f4240847b23154ad607392bf02414ace93495bf0b214a4e395842ca51b06d424d8f5aa50744c4313526f8972182a936c57b044a1792874cded0256353a65fc22704a5002e22196490b5600bc00580a303f532a622286cf00751b8603986e086d306241b496b292db31d465483e9197d259e4b390e912d9489e2b281c70b09473e9138650a36b473c8da52679d2627e4931c1c5038e2a2a92fcca70a1e340a92dd25b0a26147c5de525b975614645d94f5f9ebe0022929c18d03020ef492c52479fb604a482d5245ab4248941cd522b844e581a8f6c3eb288a526a26bc4d709b23f8a215c50f23da581421550eb814a02d40d1481f8aca207a793d0eb1ffe3c9a07bc15502a6504407b802d016a1064285521f8316054a90cc3cd2ae148565b88bf0a28303048a0520f8cce19a448652018a3e14844c251fb826e595a8f9d42f073d47c64d4851b132547beb5b89a901fe2d1a8f0c19b1a894776311862123a3046c07c51cfaae2400a8e4c521184138ee0a295db23f638ea8dcc13b245146960a284bf241e593a8c8c50907b6141a8bbcb0912da041460250ed80a6163c876496792ce43a68749177130146268f495bea2ef0e0c4a9514188da11ec3da4f1f9e3e486a896c0bd0f694456b3d810101fe2d12886d5b7161143ae1bd964ea1d30df41bd8964a15f188c6b55025a04a2c5419c8a22a103188c2db4337863a4d4c19b507d9eca41540948fd4866f0cdc59b8c33063e2e9a830d371059d409619f833513e12f765ee956ea01f187c31296ec81eb03d40aa463da9ba18f45ea4fefa08e480271ac6331c690a46099829081df0aec0774fc38c86590a793c3271e4d3f06240961684cf11ac133444588fa11127dfc24b243d3ede14f82508c5719343154fa580e2592a067c0cf1ae53e8e8f494c6853b017414e4f958576557a771c63523e53a4e16194a08433122c10c4e6f825a5602315c62b272d396e32495269cab31eca874e4d8bc617a424f93b49c97032c6b94309805a00bc184811f024602cc209820086130c2418790428d6f37346dc8d3f0d6e37aa724c18b02e5391e13d85df1dcd17d630e939a82fb05f433085f4843b0874722d6d3084e1094705421d843a381c2148e149c87186c311868c982b09f40ff4b438aca14445a14b6b8c7657ba5b4c43f27092d5e0d78f2c969b0a7c5209586968738fc8f54b3583da083a595c2ad24312c662b29476960b1464a794afb8a3a3e124a5cb6b160a2c644a592c516d22cd47218b2b1686042c5ab810107ca147478587490eaa3054292855b169a18d472291f3293e2bea722c6572061305659a8b2b16860f947224b0596d62c144a592c516d22cd47218b2b1686042c08083e50a3a134c3a4920b182a2d342928e458b860fbc7c24c15929612f460a8b569c87172495a4e4187d650e471fd3670e9d38f608284d29c7704140b04e398b06204c6d24e378406473a71ac5690bda1662719cc43020a2602718c5730aee08d2717c1d52a7d388628f8cd698f7148428c851f18f51f363e68fa51ca938066cf92689bf35a8c8214df38a0e039ca814da585560b3a6b5c315062e09f40064d25869a339616d861f0cb1305629d95dc969f1594a4d4871855e21c2362c6c504192a061fd8506894f11f42534a618bda5342520d2e903b928fe6f985e8938f44b4857820321d1112e22583ee92e704c469f48eb81fe040c4b948e38556542246bc5a72c6121f6031956890ef382c2368e088f33216c7f7478f8f1e1e6452047cd81023e947d1823f1f7d1ee619f832d16fd1ece01b80391b611e9e82184168f3f006c01581088f3b028c88a4799947e1e3c1f28a348f2f01447754793847e08ec83e478fa72228fa3b4c47108de45da3b3c47108fa1ec239ad6b9020203fc5a047338196024a392c10527ad1c8e284870d08ad1c3e1bd8383185d1c3624784628dcf121494146e387d651aa36ac0ed28391afe2a385610922140a359c2272d4250d233bd5ef0cee51da357d32d2ae60dba351c0e9277d1a7615a81228d1b410c20d452d838e14b2345d09305c11a06aa786268c032dd45c245f78bd2126c6bf44eb838e13ac16845db9b1e36541018d908b6b00ac00c81de8b5f089c12a43dd87ba119a0fbc1f70ca116b64e3820a8a8b0764819454396a627bc5408ffb16a903bea2b9179071603bc9a6831a8a8317e4b00441f8bfa107a27ed10d0d891256b1d961c89070abc16d902503a6046c01841f7890618ac308860d092a341c0fb8b5b14ca071c19d87cc89d7204c2c24493838e29920fbc62b0c622f1432681f72c3a509a0fbc6290c5618bc67a8631178a18b468584951a0e0abca5f81bf0c1a07dc27e85b70b7e0fec64a8521092613ac2c244fd9a0e06fc2b98d0f26c61dd439681b309fa16fc64a44fd9a0e193429084930862509c251961f1e22) (ReplayFast.packedGroup 6 0x2e7a7bfc2151efd3fd612991c31fe3012c0f04fe5837608ca7ded41106353e5e82187a89f232e4c63a81ed14593e1e5af8a349eff116c261814527aa14da0b1c1630a6d3cc607f8e389e4f05149fc4f1586620d144ff4efd8eda1e0ca454ef9868a286277bc18102493b160e181c5164d3b06b308d8e9c3b3bdc69dcd3b08da11ac7604d3ba28a11c476241398272387423584711a753bde763915508de451a765ca351cbb39744f34eab946a28b451c87f5146539760e489d29c9b598c8294de7aa961af26ecc1e5063536ae3cf82e09a6b05440b985b5206534be06680929a4f17aca3b4015802a400a660c0151fe92d0e00a8e5c95ab00547264a3f802a28fa241c01509051b5600a86d48aeb00542ba4a51802a4e2a340c0150d01107e00a841e92e30054b75416b802a05aa0d4c0150351257600a9540921b00547cb4903802a500214bc015052d23fe00a926a90e3005443848f7802a379a478c0152a9d237e00a94f891bb0054aa44761802a1d82469c0151e61233600a9074903b005440e4185802a0612463c01524a122fe00a92cc916300547c848ad802a3762365c0150d9522ae00a91f8914b00548cf40b9802a02e2256c015095900c600a803091433dfc7c384df1df921a63bd947690c74eb419a935c90bb56bc18a485987d6260a429c7511e29213e156866e909b4d4404980cd0c15211e17e8b80907f2b54a76483d828a3c9a41bc4bf020620c6830895c9053116422848158ae65732407d41726f520260a288511fca593a402d3631f7a1dda3fac45b0fe90d7e1bc835e900311644b847ff805651b23fec22714a206d23fbc0950fb2012c04d47f39906536464d47ef8b16189a3f4c17f03451f3e1b581528f930edc98c469589be32a22e3ca67067a27c21f6c0e702410796aae8120827321dc69b410d9b8a16547034107878e0fb2057c1d504ad02b615587ca813f372c6db8063840637a2030c51f020247b202fc10905c101766bb82ed1c09008616c9582803f040477a40158042005434a890c802b01842e3802100be007c00a8665065a0ce402e87cf107d017e40786651011017643488628043172401040238a52488a010c06300c20084011833100bd008e18e886b0b860cb43fe8023002a0fcc40283e700b9017e01081e500c10176172832d1dee0432010c69500c6018418e85c7015e02b404f805d003e0054010805f10c63b2c42781070746211c12087c9073a024440a822d010634d4693835b1a5d041e43588590a2e47142e1884f0b8e01740118015004221741f981df07ce40c42ad8e0c80bf1fa4030831d00be017400f8015020e04e42ad8fde8fd3171c00f80150f9f0424b0f469580c219941a2880e83cb0cb4404410d80be01746b740e18106091a031d52f00c222b43fb832d06722134755883080c3018c03087f30cca240c46f862f11a61fa4838917480c701843f9866501c2018c02e810d0a4612cc2e28457116223dc1f0862d21061dcc3d586510cca147c469410daa620186030886b0b92228407088a500c20434755884d022a4704070805f1df204043e7410d91420384452806300be017400f8015021a42a434a8295020615546d5406181c2171c1a5834d1156018445288a1109a079485440619156171c1a6834b0a5217043ff8061106e20f43f7882903da22fa3ffc7ff118e22fc42940618b8e0d2c1a688ab0b8214a400a801f021a017408180611002144c6ac406180c23fc47aa48ab8b92017c32080630a4a141c25d80150b8e007c1a6810d06960384450884d2152551c154810305961bc43a885bd099e22ac0f68ff0917f018402f801f002a04547dd81071fe11fce3f988cd29ee171447883eb117d1fce4668b430a1a1fcc47f94f70a4623748f5874f0ee6171484188f0968753dc259913a9107144c8f547f38b7e53da2e3c7f30b8e195c66045c78fe602b404f805f00ba008444191fb1686171c0d19582968747ec5a1805d1b7244d49648deaa57f35941018d62a3f702b404f81a311061fcc02f805d00424b2c2e391fb257d4b2e9648b4300c2017c02e87098bb6598c0989661040635922e3c2d90e12171c1ab52c99106182489dc5c52a35220e3f9831d01c2220c056809f003e005489d83190f9e066c0a8809102124afc3df513b815a027c0d192c916861fcc18e80e11106018402e87cf2276066c2ed82d9257d4b2602e87f3063a038444180ad013e068c3e7819b1b454b1618d86250a0d478623e84029207146446f48b1916216fc4814b439686478440452bf80be0174907cd61025a35128f0c5c923c144ee3f9831d2152220c056809f00ba007c00a913aa3c31fcc18e9546a277068ca27810701fe478289ac06100ba44ae1018dcc9fa7511c16544d989b23faa7b8c773293536ae77c8f6909be3dc23f9c7f31983483c4414b438cd2220a3f9c06100be1fcc2fa95fb198254a23f9c883015e02b42e483a10fe616f46d5837f168536ae6d5832901c136ae03088ab22761fda5a1c8b1101e0c9c07047f38b922134070888306521fca44dcfd32256136c89a4897840e36aa44ac63f0cb1223e6b7812f1b35222e259860a910f0fac5a148839106199444d4883a57e225c435888b258a220c031805d004600542e185bd110e0fd4447889507d20ff470352bfa57e226a962c5c9112d4b0626c8fe8a57f)))) (q (q (ReplayFast.packedGroup 6 0x44bc17596031fb90bae17582e71fd144be89790daa207098c1358269220554be1a3952eab3b07146d8558b856240cc66f8051200556062d487a6870f37746e68d771c0a08e41c3556f8cca31e28e4d1c9055e40aa9eec24927b955ae2d2821caad316a4821555f9b6636dc2118db0aabb55746e5467393fe28f45188a330ce628b2aaecdc50846371a704cd371a7a108c69c4dd1883a08726e4cdd11b91173e6eb8e110b9e3822aaac05100a60b8aaa7c51714b955261a38dd30f2154a667c8d050a76346a8aacdf12a5237d287ed15f22aa173c87e55479bea109c6f8554190da0694171553ba47259ac8ec5531a8ae2fbaa97d61f19fa191c0755445948a116c531485782020fa4a228856aa53108c6f75289816e4a22815c2db20560b722d8c5b1062d534ea6982e288570ff421555278cca291a8ded4db0ac125768de857512b92e8e5d08ba31726146c34555098c261342288c511107d1a2e90d8f0b01f60f8434554778ad217b4a3b5285933e26941fe8984a3c301041c48256a2eb18248278256954b0dd4b5d8172807f00fc50dc51f29e125d62e290a8807f19a401f92848cdb071ca49403f807e50ba1f1c2c90c22194201fc669007e16e43268355007e19b41f192d30c9a0d541988e6703fa20b4119866518d231940f690b4905b399c15891c52b42337c0ec900287c707541f1466d866219a431886510f4a1d2c3759527127a2c3c4288b12899f07f4260c01b2469113e9d496310c1507060f68b16807f00fc33481c0865748ecb2393b8838318c4326832b0ca21e943a5897918762144628403f8cd200fc31883310ca21e943b781c126c500fe01f86310c9a0d5419886510f4a1dbc9b181bf07c754fc16d91c505665654024866a838307040e28aa7107e2a920e0ca1d107e286a01fc6690c62484c32887a50f0a1d2c375876f0c9a0d54a848ee126c621244ba803f09aa042ca9389e5127a20b458781c10202215c1f184cf1ede2c2c260844f087e19b47b68f690e3e47824bac631242619443d286eb12ea1d2c8ba952791d61f7a8bac93d22ea2c3a4bec97d2d5a071453c551b81fe0b42a87c61f291554363328c34aa132c544018978a9f30404081893e92eb2c444018974a65f15ac997526b8c3649aa31ec62f0c7905de0d68176818f0a7c06354ed818a53b20cec0c50339200e19188028f9f06243e7500f86ce403a71bc25d1c6d17de2fb85e483f30d2c0fc46778c7619daa7bc33b0a59087e2f6821ea9e70a04b5a4cfd855e5b3a0b7c17102dd05de00d958a829705dc0a5430384e20c0a28cc51919f953b623e9636833b05c40ce54d9a08e586a9b8c66526e1534e028866aa39358ccaeb812299af147c8e44cab87ce32aa478c6450c46335c47843f780a20fdaa68c3d32bb1531e1f48ba09c4319947104bf387d20f9c5f947a3897a0ab43d140a78152029a28ac515191e14446424cd7882616da28ac5150a36335a99dd13122113fe61c18b2a9e0b4c94b474b0387062c0a733c1d11b552e2e0c89156960b0cc4582414fa6763eda08cc8b104925aea07cc2bf098e04640a780f896f32de45c54d7b9e0a399c6bd8ff8a83b18b4a0e54bb8a3e338a1b4c51f19d1017e017802d003a077c02f411186d2062408882dca9570cf419889e298d331a455754a1818a49f2a4fd253077a0644285549d805a1314a81548b8c4a0ad4a81546d83220634281544faad628ac1978b9082fb12340be4e6d85b60b742da8e6ca88f02cc11794389b570acc6d55439871e4ee2a1ac6130b0d50be334866517215076317863117754f6604193d8a8274e4c23a54078cca270a9b9c10526e550060829406a7f3032c12953d9820200229ebc10b00111c961f28724a7ab041400453d18cce323a9e5c0b3071e54329e1c6651419214eaed810510a61bc29ddd33b04a14ed68758560a73703ac0845397852e57429c5c6f327954d1e2639346a70304ac90d537d814635ca9b8c6690f764fda9b3c52b052901ae25c806aa6bb15b4a9d535581ba107a9a8d34d2a8a17928f6d5af23d94d3e2fd8d7ea68f1924ae551bfa37e078a99dd24904a54cc6452856f10e14cbe2b791b4a65315a4298531f8cd24f4228cc51f0a32334a989c3450686288a988c02f003a077a132c26500194c2e3328ca0a6134eec18841bd837a179a981c9bd15c2020c6624461856e0e2ca2b9179282211822e3c64d068a171a97fc2791c614bb600d81d305c20124aca4395872a0e5c05c52e9803a4c4296dc2dd23d65b3a96ad5af27314b4e33292cf8cd228aa966c2af05fa048407382dca59703fc0cd8f2090bb0adc42e83709fe309447f88252a59312c405c526b8c4216c42854e218a323882928c0e902a948560d79178a3f70adc1c5941328ad3c9e79392baa3f30e2c1de51ed81ce1efa8f5c0e7062d470e7ca9402a3830e4c05c4831897a0414418476b8daa1daa528c4c514a1400e07481089053400c5ce8bef194e326c4c88c8319260ab431b8145097e4abc38187050ee21d8c2b285671cea327c4148ca2a33f12fca5b92baa0073c543329002a2770de40ca92f4a007400c6428c9d0a3e264c642863129da1d2c08084d307d631e289ac1c5100942a633290758cd230ba830c66517e1400e3328b9e8e1f199464e437b86f62dfc1bd870f17ad2dc65cf866517390dee90a837b16e2) (q (ReplayFast.packedGroup 6 0xf0c16d91c50c0e56cc49343ff818e1a0446d8347069a0b4c1dc8a390bf617f42fc85cb0c9607542c6862707fe4c5cacf817f25050ffe0ec81d507b60ffa51cc55d0c15236e34080c711b6587cad082dd0c4628e41dd8b058306157487983a29473236cad08681018e0a7c303931b0ab655a44eb48db8d02031c0278109004a236c1dd81830aba182c4eec1a1083d236e14f88da93af3ff4b0385ca924f188c2f248db8f3e013c0ef81090b8616e42c6959b01d203ac98d94570c950ffe2f483ff0af6077a3d7ce4b015d052e6ac8da302be34fa072cdb51ac635f46c78d2b1b6e03940ad814a8d6f211c96a4673aa4e29121c3ce0f1c4e386210cd4c7174903b613d822c818f031c07680412b0e36acb0e954110da01b418e834d05c240cc05082a301a214ac72a840104660efc3df8e9d06f224dc492892f124e18c432887af165503b60638dab01da08641c382b1238a40ccac58cdf11b60fd41a680e90aba08bc8d7852b1caa042405b87a3003a105c10e94ca870f086407680c71b56587411986731a4a39541c3831d0772275c3d189dd0b721adc74e92ad01960b846b9909293bb395441488090e663a724ebc1fd0b5616e4414855d2b950e1e06386731a4a39540768dab04660864b0e91c905c64ab41c38e9d07764884ad289df139a2c144eb4387a9a63494b0e8dab04660e941db86072a76154477785cb0b260e1a339c55b043303b40638dab2c3a19cc1a6852b1caa0864158903319be03a40848049047a0fd41df87a306d6168e74e923e87eb0a6c1d9822f06dd08f68ec9221077d086610c8673069a14ac72a80ed018e36acb0e823307ea16e40fe823d077e182c42385a30c9627743d189ff142228e451889d3042a04547e249dd843a162c4e7d583122301449cd423d8ce60d342958e55018e58744e78673069a0fd415180c701da08646d582330b72578c11e46b78d6e27742b489da847b395429585910c46390c170821d0b6636e49208d3f047a37722d9cabd15750fd610c8673069a14ac72a80ed018e58742e588290b660efc423891107ea560a488c3bf108e0d342958e55018e587410e85a9251224443d345b38ce60d342958e5501da031cb0e85b3139e0fd616a805100be0fd22d9c673069a0ecc2958e55018e36acb0e91d90c0e20a4076823304320e942d989cf85c20ad4ae645b38b9614ac10e85a91caa164c16a96330f4e12741c342198ce60d342958e5501da031c6d5961d0c120efc91085b3043240ccac5838d209e250474e923f0f4737ac8958db8843316cc063961d1b5618241df92210ce6211c1a6852b1caa0c7407682330432578cac142198b723c942958e550c121814b0e83a50b2237342b186230ade0b84a1d904f1d3a086435bc9df13ae273c4e689d5283a1e8a2d9c0c71b5618241df80ed0b660ac48198cdf01d250c22d9c6730c120efc423834d0a56395407686b70b66244616a95828d6f19cc1a685cb018e58746d58609077e488430286b70c3e420235bc673069a031cb0e882901da36ac1198609077e48842958e55074a0b8402f904f0d6d215e02883f48d6f182474e943b0c0a373440482198bb608640cb86b6901327644ee891110ae2752339c0c72c3a47241e183bd05b6471417194d30c0e1824a9d861f0c4619ac777801d009219cc69285cb0b6e4a2420b467386f2143429585bd1b9e119c3398139101119ce8aa955d2abe08143c7888e81db031c6d58fb701da19cc1da855d1e223cb481986958d464e62339cfb70482403c16d40ed818e561c9b08dab2af240c497a82b120660d3482780490a563c4408480ed26d6364c3658560818f069406345b3a1c2124420e85b900bd168e2dc9320818f54bc2d982d317ca168c33980c70d02182cae885cb1cce1a548c288da8d2b54bc06395d117ca16cc2d186730b96163c1a386812b4e067c30593211caa049439985511c4a37ac7068d771a7e377470b86951c555746a9780c70c1616cc16985a30b724dac2da805f0991572e1f7821caa5f157434042199c3e37ac6ee8e2d0432385a8eac66518ed16ce3408be50b4619cc06383bb0306157430582810b66587cad083a298e3163c10e45b39caa013c3cf810904d6077c2d9821d0b7248ccad294ca8ce70d34ab445a397ca031c34081d5039a074c33985cb0aba3c442d1859d0b4a54bc9cd8c7105a60ed4775936b043a20a49cc817f226131c61dd95a123a919ce0e981d517ca031c340834d0b7a488c32c83bb2466187c0c182dd021200b4074841b07ea1574788821d050255cc9c3849b0ce63efc09c8c6d0a2631ba339d5a50ce628e25f2c55b0d0120264c18b9317ca31b44048c70818f1a0414f83b9076e031c8e483110ab655a414a804f0f3e077c2dc858d0c964e6aab4c5c30cb2187c7364681ab960d3472a852b2ad21a041df88472b054a0e2e5864b0b1a4a0a8eac8292aee0fbc12991d5043a16947884681ab960d34aa495692c3e0a7c2958e550d020064ae6c1232b051a0672a852b2b06048c079802d0b6a16e42c6864b0d01572eab491c91fbd55a616c82d7239240c473685c30a5607d2565cf252ad22b2aa65ca3d0cca28ea135c58f2995098e131826b1bbd373e944841c9b7b37146968dcf1b96371c6b28dbd0d2b08ec34a55c59b96109c6e355b783da31d2ad2cdf7225f37341038dea85d7) (ReplayFast.packedGroup 6 0x4c3470481710f6609a67d2955d070e4c347048059220622fc05e87b124fa36220ddc05f018e578c1a3814b8b72379c2c8405f80ba55241a68347018e172c322829f0536181c151805f05c2189448588f101260fbc02a405f80ba0d1c02f879f23b1017e02e834d05460a7c04982d50c0e18241d985cb018e19141dc834709aa052c2a683ef082616dc3108573037620a416a805f04d1104e2cf8aa284d3164c2db8387261a55745218e090c4215cc0b888bf00b209a403880bd0376119c0be853f24a236342978e2282970b54322814b0c4216dc0a6c4f30ac1052e32291d31be50176209814d0b1e07540e881d9029615740d09249018e0ed40cf82d905a655241a683471f8a4e742ad860b083e30ac35f9385093e00b4821932d267a232402e89cf0f3204b42ff48c9974243bc46484291bae378c11d8d368d7f087435f8139139f31b428f8c768d7f08744e7414d869a172c209814b0aba0b4caa480c71f06104c0a5855d069a172c35f83470b6a4cf40a64a439e2a37f2493c1390b9e290a35fc5a50c15053606385510ab6140a0a5c0c72a92104c169814d03b207440ea80951f8a0d1c1df923b05b20d342c786bf23c630ac0a580dd0c160a043659573016a127c9c381491012532c09c89270b6756dc5c9414b98560efc25c8605096215642a788f71d1e0524927802d267e052c2d98e1f1bb634a44628d7b00123c642ca808318e9387e3df8e1f1306597c4c4414b9a86052c28e8521134d3a3e2818419005a0554ac191271a86376e4c2851f13211afe2c7858d2c461afc06e90f311ee02e4953956d0312441c4048d432cb51afe25c860511ee46644eb414d8826031c1df82d32a920d340a685cb1bb61afc063834d08260b4c0a683bf2a920d1c2da947923c6156406e8f8111ee3a3c4144f81816a26dc9444e8f88261afc1a683bf0b6a493c2e580c705a60b641f785591d1e139440446bf869a172c063841305a605341df95490d7e376e0e681d31f0212e4258814f11ee55da35fc0c708260efc16c95490b6a51e46ed924f0d7e44ac2b080dd0d96182a895c41328f20efc2da834d05b20d1caa484b9286223dc41491278a4214746a189a6a1af1474529507b83a23f162b58a509f0707340e98f819e2216745284e8fa6d6182a0a5cdeb1a7e052c6ee823b2545385622d821e9bb716d4747405d80ba37324e7c9cf16092e8610e8dcd09fe01764e78d5900ba255c0808ba094a341ec5288030829b172c32284510ae6588c0a64d6fa20e37547ec48c99bd234f411d8dda917f122423f8e14901335bc98681290d2b23246ab45ff9f1a3e0c7c0441388261a542ff476b9a8e080c6a44695818e1a5417086250c3e188c15a85590b22182c2a6855b01320efc927850a8d2b578c2c886210c3615bc2ac860b0a9a156c9c283bf25ca142a2ffc413068e031c2dc8de70b22578c170861f29160264219860a8827104c2ff82e10c4a187c15a855b069a172c06383bf249e1564305854d25f117fe209855b08260d342e58695068e031c6d585ff05aa1434aa483bf047a55e4abb85590c1620a42e583ef0b3a16943b5955d00923f14414888110111a562ac90d68bff0b54aa485ff076a1a522ffc3bf071a0e3c46f90d7224e3c442ff88bea24f337c11780e9136d435e2fc860a88270d1c06390d705c2187ca4582b520660fbc6d59549069a172c2d285ab082623c402a91270aba3c443995127877e493ca8585492c4e0e8c22880a32af2024a877d515224d435e063834d0b96191416a83ef1b5655241a390ef076a4b9491090d70d7e1e8c8c88451117e55dcabc88290a42449cb368880a24f147456650ef869a172c1a383bf0d2a15748778828a1af1e3c063834d0b96191416a83ef1b5655241a383b525ca1afc8c884511c1a22fc41495790a42247c5338a6313be2914537808308b651f245fc38d071e435c45f88df04ae3c4404686d526d5379e31086230c3615bc99782e11bce37ca877d56b0c153a3e92795829cc358748e283a292e739844b98e8ea1cf0cc41a28a00a1c71c3c64d41bba1ae06ec9a2943902e51a5634a83bea1af0ac4840ccdf288e05ca40ac5f91029403e2b885909f8b557c1018d249e2b37fc2118e029ccf56bc1884e27aa8e37da6ded64711ae581a6b8cf151b7a28ea6b7cd711add38669e18a0a9b9f04e45824dcb8272332a001cdd3000536f678a832d173936d6919934b0775363e9558ae89afb04e45004d75a61a223c0978d719aea35c2692cde51bd2108c6f14be5840a35940978d9096571484aa74b05a3aa31e24e7ce0d1a7e11c471249279b7a36fa46dcdc7084a37123d7cdcb08523712063c0c70d030694436806d2c3a40cc05180a10546034446545a3a1ce438c21190ee87ff007420d40c7818e0ffcb0e8dab0d02236c493834d0a56395451c85fd0bf2235c2e5864b0f4615b404d89110f5e40cc116955321ae168a493d61d05b647141dd86231609236e34083ff1b56031c14f83b90c0e156c8e28d252b66275a340c3ff1b5658740638681069a14ac72a88db077e211c49385f90c96172c2b689cf0135249e06383ff1b561a0446d83bf108e0d342958e552c3a08f43d1860b2b063954295904f2b0e48fcaf1809b0f1e449a46dc0c707fe36ac340834d0a560a7c30386090766275cad99033273239242b04681a062))) (q (ReplayFast.packedGroup 6 0x2fd62df805c94af12fc52b486983fa4e74b35479b8ace57b443445118a2219443d28bf5097e20fc3cd856517ed2fd66008dcf17f914465ff8c070a222fd26e7c4c3295d372e2568f109b9318241df4d998b8a01726cac5650202117200fc1ed022a007a3aec75d1acd363666a8ce707fa320a6c4c4ad08ad1fce1ee87f29b0b02d40a94c199832346a43ec87d1a2d2dc63cf8b709afb2b346568083134d35d67388f0d001135c61f594589a6f12fc22e46d580621b54073850499e75a6c02485ae99af570c6ca4c0d9ebe3cd25f2c3d31b092f6e733837097b3107c2f2499787ca0fa44cb4ba3843a42a22c0c3eb0b012e86318883e96eb364c9374b738cd2335a5b8ccdf02e62cd6059822f2d752c166518c7708b6324a22ec3eb2832526a205c40b08b92ae60a49109031a0dc2551cebd1c9244224e7cd99026235b24c7c61f081e522a4b8c36f2d760e82494d1070d6a178a100c0b70401249e250854a9217066c63548f192e636e411f8e4c9193350ca2646c7a20e098c01786c690b3261442c898a826704ec09948bfa5d2215a095d07d025604d40978efa82573c8c0958f9e826704cc7cf48b99bfa38142128dfe875b417c88e83ad227121f6609821515bd20b6a1b882d22d2109c8b2482d884a10a48b847b3897e33aa3d8d0e91ad91ebe05b94288f5b33ac67385ed19dd1caea9e8c1c8daf15942cb910f0b051b1e2bc820e8c03180460646bf8bbe08ca300c60107062dd45ed46819c52109c70d45cf98c6199c69045b3847a16c633294e088235a6412843dd87ba104467045778cce346a2bacb7d0a3615aeb578bd906fa0dfc5b94479993a104e3338c2688230f941f48cc287bb0f9c1f48cac84df38146f681331ad909a66f68d99025e35b2131c4191baa441c05b81bc847b41d4653420faaa6178a105c149246e0dc20b4c4bf0dc5053698483c082235a945a140e5871e4e6202ec68100b9031e02082e304ae010c8d440bda086141a02fc63703da087a02ec05d018e017cb0f8495017a0f0c32482af19fa40ac263931507ba35aa05ec0c700be0174072819f0179039602f805d018e0ef41c980bd8c920abc24a961f2c3a33f49cd902b004a0c5c9a5856b24d6104c2a3829680bf0174063805f07760f0c0d0819f029a15742ad85510c1625c4281405f80ba031c435829f1a5e000c02f819f2a7622ac0a68547096202f408881d10ab64cbcb3a950b0a060b742848411093e35bcaf1931d1b9e03946fb847921fa10a42e740e5841603946be4111829a21ac73686250c3e4c5420a85ca817b031c14f800300be067c455854700ba053416d855b2a15017e05e805f03b248e4063805d053e000c1de829b10d604440b482dd20f60424af1802d047a455c46f882d1ade083c6b894cb16e237040f6930b193d08f602e82dd03b2031c14f8109005a578c0888d2f10d602d42a484630832140c2ac8dcf041f35d48aa416980ba0a7c08882d71fbd04468159253056a047a05ec29f00be01741de8e6d05620b5c8ab92531fbd017e063805d053e000c1de829b238a0b8c16d8e6102224a24312861f0c4605a49298549293e017cb28950b047a09a42f4866b0ab2007410785b90179039609c8331148902f669786070aea02f4072826e817b3e9409c826f23262f946cb8dc11bea34cc05e805904c649f22bac78f124d11e6a898dca885f0fa46f74413855e39b21fac19107450f76157939b205616c2107c29b053e22ac20c820e847b0f6c1ea823d23965942134d55510f908f68eb8ffd220d083e929949f030a142a105c1390f6214848738df683771ebc6e6414da6b2575c08f413f827e1ebc1038df5085237ba09fcdeb1bd210a46f1405f84e2242a02ec05d069a031caa4805f05a604fc0e881d91f8a18242c6858f03aa0d1c12682d9037e0ee4141831d029a143455195191012532cb2d81bb29ea31dc64193d9157506ee3d287ab0dae1b1c10581bb01c216ca0ddcab903da2a420a6c05d018e552430483b90ac2052e2a48547115504fe02e834700be0b4caa4834d018e0a7c2da86070c120a6c1d985cb0c8a48e412683b9299a04fc20985b70c4215dc2b985751dce0fd401988290a9a0f740aa850b023e05a409c8268827f04fc310814d285904fe32286270b3e540a02fc34d018e0c741a3805d07720ecc02f81bb20660b84312861f056a0acc11e814b2126153407a83e10a1a0a0c1d285b9053e181c3ec95b313ae33cc6a18479041e429c32887ab0e5604fc1fd84ef085a10bc4aa413f8a16044c08f81691f4a350c23c820f214e19443d586c7027e263459a8954841f27044e286bf12c504fe85386511d121eac3d6805b0d8e1cac33a820f086204fcaf891032316490a23cc479123d052e1a381bb05c2017c0a580c6885f26244c18969131e24a20a5c61f29160ad42dc814b079a4b1cab880b5023e542a0ddc05d0766031c1a6805f05aa06ecaf1809b068e0ee46d5823d01f60a0c18e85b9053e0a6c304860705460fd44a0854d0126494421746d18c7607b470a453fa88a29ba23cd0a70ca219943d2892114aa29943a58850885f3e9404d859107ba15bc310850d02722c1429f83fb0f5213bc23c86d10ce610bc3d8ccc7174e332c35fc1ed1b9110be85386510f4a1eac3d6874b0d8e1cac33a8ba3166a083c21781411172440ca50453f870e) (q (ReplayFast.packedGroup 6 0x46248f4926507c23ac474888cb2ac6055433295b12b2238f44ab862d0ca21e943a5955b0bee37843e39545251d3a4617f82c11d62031c32d91890c9249941f0831d2b623a4415b80f52ac619944ab8e3d0c5a19443d2874b0ab6257a748c62709762cd43328e3d0c5a19443d286eb0e96556c2668acf168e070c88c4e3d8e6a33a44108b6692bf350c2fb4957818e3a744918d5890c3095c72583c285ff0b04430856d0136561c725804d20624bd4a2882f505fe0f4a465d45723f2067c0a848618b7215b4ade93510b8a0b0404d864d23d215b489586111f8a564c1074611856e0e2ca2b81512822062c0bf831b0ac2192429542c18582031ca55834505831844160866517690b0630896850582232cac39327053e16e4ade81fd018e2182465c8cb0c22255c2dc95bd03fa1994758895e9197255c30885b92b7a07f4160809b11961f64332895f94aa32bc4d48acf1d2233a24abc0c70c225182430c64d20f51846308851b10c219942e28b9e8c23475c43085b92b7a07f416080c70c9a184414f9587264e255483d891492ab04144104611a3ae21842dc86110b8a2084082895707ca2552410c821281e1942308ce3d0f4a1944308862d26e6257a71ec6eb0e9638f42668915299e24928ebc0c710c2199457f4861818e475c43080c723ae16e4ade81fd058219348ec809b11961f6433291e313f1476606391d70c62476432887a50e96171491c89e913ce0f94b155239818e0b048eb95bd0b7207f43269239053e561c993907aa4731934758866523c72ce45458b67010607b41a98ea2a3b3031c28d85c52d21232e14f8dbd2b0e3edc1108d731c96028446551d7818e17147f286650c6219443d286eb2c5e1d2c4c9899d07ca17da8eac4bf23a70414a5b962e9d2307b40e180831d2147260698256a30b0d4c1e1507b86a63782577c32f15dd41d61a294aa8f83070c3e050278cca27e278cce4b033e06841da8591087a4f02764d39328cd3ad678589b49ce30cf4a8345f7929e405c4d44411844e17da160c411007e026c063864d1b7a0e6c1608351299239c42268ded0a3e15aa738d4c906a236f41cd857523c237b25f2c60106f624461fe8b7885831934063803f0822244404d8dbd073615b45f28e71231247a4160815506a25324764913f1ede409c75a896702b201047258d969d9353241a895190ab656c40ba4eb5873644fc764896697cb00fc04d84111b7a193406389110ada49948f482c10b722f926ded69b009a16ba488c09b089211341a894c91bed104601f809b0c9a031c1a894c90b8a36f48c2860725a656c46f040c78b8a031c332805d20e9031e20882af1222188c2e2805d007e16e4312861f2c2a41ec16a8eb5018e3f6430386651e3141ee171831d0cca16e43268411055e429c32887a50e96171402e91c90d16509a208c4111b3241ec32691d30b8a14342dc82db23420b84af18e550b22192499782fd2351474e332864d0b720b6c18e82e11b3247543d2874b0b8a03ec8e992b0a3ab19443169306a3a7134c34595971929472e2e295e2a0eb472428d9074a39319a4621441192220b848e492ed1b56565411ac4110d06028c11a51c98b8a465c04d51a99f7a0dc2634d5cf26fa08d22bac57506f52f963258be49223417c63482af2066244404d8b7092234714819879f055e2444ac551a1a69a4faa634c5c518d13f9633291929eb340343054c69a342026c2c8861b0c423f9482f961d0cca31a2758c0931b262132634c64d0cd2513495890a926e230d463483e502023ac4b368f58a343417c1579197abc60b828c9c5210a3e32128c8d3e5143924460288911200656aa8c2cfd92256182c8068d7e86870d0c1a28a2aa25718148d08fd8a0f747143268354a0bf19343328f8120be41ec02e866520fa43f48958ac1175232bc318851f0ca21e942df876f1ff63322895d07b20fa43f402e8665225625964b28bb500c3018428f860d107d44ae33285bf0c62440c1b491270a3e26a2893c56528fe01845675103907e19448cb8e88a1fb19945e589bd19c643a631894bb0ca21e943a588511a0d41f63328a69148e28343188a550a3e20fa83dc6690cca00fc98f92d3289a50bc9b88c35155e071462183eb11f61db43ba87770ef21cec36f9467048a116410985e708a217ac58c8c64a0bf19946cc944f0cd2199401f92d3285e4dc43fb85b91b7a31940f683551d453f16ad9959a9f4b32b40418acc9f3f1d4c34d813c910f29b452a8a47110e297a65bc6510f4a1d2c65b4f838cca3e061a28331141932de41f899d1ace32da791cffb15813a266748ce31d12295278cd44f1bc24b3a78ad6071fb208b405b8d7e9e1b205477ec50908a13b6e3338a729d1f54cc6f64e899ff62b3a738c2250bed20ae67c8d051a2e20ac6614e678c0a0872730d26f017124462b6891101353936b4e88a5013538a699285609c470d0cac64de5923e291404189de9b8f371c1018de499e733cc8194e1f9986341422d8d169c2b3bf49b14e098562382466f4b3599be2cd48984e09966a34d26f9c3e507fa3b6a6f4c2b106ea5aec69a40fd9866319c22d8c54802703f40094535828a14d26edcddb1631379e894910f1631378e31d81ed2be63fea6edd10f1ff5375e1fb96c105c1373e37b876f2105301e051829904f24eea600c76309692ffead282d30f45) (ReplayFast.packedGroup 6 0x20fe15882271fee183cb5d802d02a12086ad0969505622a923e5cf830f951f469b08f11048240c42fd81a103511f2e33289648e031c045f1870113d21f2c410870100c206fc41f82a90cca1f4466647cb80c21f2c7fe84510bf207747df8f11169a007438647cb8e0227a4410870100c206fc41f82a90f961994664483f8cca2ea2410c7010cca2ce2380c6690e02484c380866500c206fc41081dd007e50bc47182a90a821f2c6324821a78a1c063328e710cca20fc03081bf03ba20845da8a55055259c43e58ced19d21504380483f8cca349c9e48b4716ce20fc2df8aee9a4f01840df856522521db43bc81dd1a4e164c7724d2789660a7c3058aff1a4e27e2577cb2f0a362d1a500ca012d36188c00e860e80c32bbc2fb8061263d08d611a9594a0bf14ecb6343438cca0d0a030c66500c22bbc1a1502787d61342030c06115de2f8e334950c94035a6c7fb8f51003250c23edc0830fb501863268aef27ee018495848e38cca2f8c15588e30f960f9c85485bf18c927a64f4833b064a2802807c0b304f22f62800c3e718fd3ce69938d7308ad2bbe79c81752c3a568a4f4caef13d13ce679c8175063a561c81886a105c641d279cc17520be41d2791c2050f1d218e08188629bc715946f1466d864219b278cc2af2a1d3a4e016934694e30634538463d89aa18f2744c09d272d34d605093ba996f34d40a9417d84da05f2567c0c520d9053e14f814e94e34b345c0421f8c66087a50bc66523dd248628d8954899715a4b63436586a61d820bac4cb02ea19941b28a17148e248452a8a71020a528c371938b0eed285e50b899d195e3334082856729ed285e0e382c3104233b42b391ef29ed208616183eb0b121ddc3798e8882eb0d943328175099617dc3808a47133a2fec65781c72bb6204c49c47018e0220840e3968300c22952410c2ab11c61f2c74a83eb0b7e33a2380c2c3142e45dc60281c707d64aa20bac175053e480a265c6650bee132c1b2460f836a1446946846286cb2b3c33281751d263edc02e84b31e2209ecb0e85bf214e084cac3829f0c1e33cc41083a306f2060c05081910d061584170850d0a460a9c3288cb70a221e944d48cdb028a1c041b24e938bee2b3cb0e90fc959f19944a78b390bee2d8c0308b46904333cc02e82571e1e09441df9327281617740cf81a10ab615747258ad508ad183eac38fb7053e017425985bf1e2236ac5ba8f2d0d0640ca0bac5f702ea587441086650c1d24e6894858919920fa42df8c788c1f183c49c8caf133a147c4aa49399d2624e474486ef0ee6162456783eb14a93a268f782d0959f23ec74a83eb0b7e3a2249ccacf12720fac08292a88c1f27e45a38a8b16720fac47d87750ea2147c1f5860f107d208633285f7104205d2772c64d0b952086b0e8b630997338ca5d882082eb05d42fb907c82eb05d45fa84ca9743147c5d044cb8cca17dc32683530216132c93191ef1e713a561f583e719093a461f585889c6740042014887929e020c59c44cb96c62b844de930301fe070c79c966d1d290ba632887a50ede440c7918cc882eb417c32685f71c660d4c2e584cb1d22148c4438ee50a46115478c82e9016a04942ad81749e330edc5c0817485d30ba41de819f11553b9622a8de103fe09f41dd44cb8c9a0d4c2fb866529760da4933810b211e44a479c877709961bcc4d48bb510062d1a748c5f7021619341a990a70ca2425c7b787a510ea1cd4491876f03923fec81348878cca221c5344e3d85020efa719d05f07c217dc71e8665214e19341a98e3307c20da484187770de63a44749949312ca2ea2748caff129e27e48938b389c7b19945e58d07137a338c8ea8b629c6717dc3f095bf07de0f8432887a50ede11247b7887521061cd2067ce4b1ae6033c8de40dba9b6036a634c11b1ad5030631691ce811303040444bdb87fa3b9211ac0490469257e2b685e9269e581a4abc6652531134e3328c42880b134c7858404919738cc58e45f78bee031c3268333018e17dc2e28b730c9a2186a1192b112aa4fda37ec0b70df9209e6e38db28fdb188485745f78b8a0bfe7f285b905fd0c0e15b838b22f246bc5ed42ff8bee0a7c06382c10bee209c181810b05fe34bc32695bd05460a6c2c881fb00da18242b781ab2bf20edc0ab87ec86070bfc32688270582164430d85f70766188418186230636055c2b78571018e042c1dc8d2f054601b430487ed90c214ac08d87ec90c315843df869f0cca08744c94827904e17dc06b83b9018e01bc332855b2b2237da413d1e9018e462417f85f7054601bc1f080c71a5e055433295a3018e38f44af862d20e10bfe2fb82ff058245e47789265201d17de2dc85f69043040c4104611871655da2fbc5f705fe0b0432685910c46186c2b88611104e0944796957714720efa3f6c055006219946a187ec904f0bfc2fb864d05821644311861b0ae2184411980c70216209c00c8095246a232c30d91dd02a6152407b48278bee193416082ff0b22188c30d8611018e042c2c8856f0ae23ac45ba806d00aa209c0184611871603bc1dd838b234218422fbd26505fe0b042fb825110c2561c6348f190fb30e2c1df45f78fb2031c8c485f723d2499417f82c116ea01bc32688cb235e08cc1c58611877e157430848cb8c9a14ac4ab45f785fe2dd46b995870b160bfc16080c70cb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x125e24b8ad48fff06b49a842c5858a1ffa02ac05512191ffe6a1891c86ef07ec3ff800c868736fc6a342c59a860ce44a340eb86ee15fc0758027002e0c741a182c525f6077c487936111310736958928720f650fa075c1cd01d60dda0e6c1cd06ee0abc2bf831d062e39b2371c649055e58746da92da839b284c53f81cd058a0d0c07d89b914ae217c4ea86e32561073653f8a1306ee0abc16283430afe0c7454292fb03a6073412c861b26a240ac974882106220fdc7c9900f236202441cf80b508c6178c52b89d50c0a04e2542c377055e15fc6f34a7f86ee29f6157831d05b9295e76d8a2894270c741bb82af0afe27ce6648e6c93ab0cfc619485f867e319a40dc6471b9520562df8db486ef0b141a18377101a201619c88428eb7512c2c44755983627146808d0d05564842394c9c5020a33aa354cce7020a27022a1c10514a510b65668105126d0dde2a182c506660d0c2bf831d06ee0a7c8188241090606540d0894d052e12c43aa8f11129643f42f580812bd61aa488a816686ef0d0c162854313ee0ccc2bf831d03ba2a240e2837706060e2c8fc84fd16da042c88a8f450cba3cea1bbc343058a27dc54481c50afe077458383771296556440282070216445479a917f1e650dde1628343160e2d144fb8a890afe07744a6810b222a0ddc32385bf102a138c1fd851d07d2206c394842c86ef27dc0e2857f16ca172c7fd87750d561d446b383770a463d048dc8b588eab0a7c9f9841f08a23c4425785ca8a870b141998343063a150c14f90310482120c0ca81a1072202e42588f110fa217ac87e8081222a0ce448f8a6f2bd61aa40b3454386720c741a182c50666294c08189df039215fc0ee810b14e6150c50a838b23f2154479d865f1e85150e6d28e390de2184c2b2875109a229ac1f485bf1475138e19c8b2c89c3217cb0f433593d6293c50989d5123215940e48f30858b0c7432186590a5221ac2bf85bd080a0b143ad84e3066a0c744ed833f23a90cd6941850d063a0fa426687490eaa276c19a92330672490427091dc89c70c74435857f0c8619642de84050a52143494184e30a860fa419c8b248a8715fc266874f0ee623ec2a1922715ad138e4f9833914f62ca45978b231ff618cc29d876d0eea1d543a8938109c5292e0e381c514f527ce1f484cd0e9e1d243b9875511f627cc2c2856506722a124f9d267038e30fc2708a7e8eb70c742bf864310d619642de8405058a14a4286924324d6276c19c8b2114fa2cec5a08b471ff642dc2704405855e47449128259039a4bea162c31d10d6190c2de875b14ae1964294850d080a0cd48f591e324260fa42b29239099a0b143a489ed0eaa1382202c6430cb207e420289db8ab640c2202c5bd0a5214342028e5d1466279c50882ab106d10161f484050e9e1dcc84189f321be276a3adc31d0c861964294850d10d6498c52589eb145e292452781f90986159450982ab0eb614ec52a5283897e12f419c8b48a4870ce4921526b86722cf24f7c1c72d010cd619a8339067e2c4a19aca21066a27ba931d26313d5217e157864300ba217c2e08258a3c7478c5125263866a2872929d4a52105490e19f8b0ea3bb0cfc8ee5241867e2c4291cc6330c6a296a909d21324670ce419f8b1ca42754dc51551eb94320cd44f351e3866a27ca8eec339162d30fe61f8a84a3b34f84949874ea3af28741f48a18a3a30abc8e882df0b6a500c9199343062a02cc09051d586722c2a8e8c79f04b30964aba91eb2805096618a831304b20fb2132c64304ca0c42842c06d01c655323c9c3ef0f1e42143c98e98a387042c8da8f5780123d7c11f8f569e470c741e14dbf8412352a44bcdbf112e369a6dfc209040a36fa6bdc3ef26d235d47918d7aa36b220449143039a2a192418151778576571a893c1e523ea04820fcc2b7071607e4a2b5103916e119a87ec25304ae06bc30841bd8172107c9f981bca15f188431291c2a14f0fa459846198ede44a2162c4bf0c323c2c162874f0ee6161283ec51d202d41eea599026a0e359e462645798af246d2836cccf07d633ba800ce9529193b962bf896d07d64002753c56529090d0e1a1857f2b460abc6f3c31d1cd9372ea4880e7280525f62bf897c9a4f131c8e84343ab460c74664834281d7191c18e9225055e40ac67e94910b4203aa664c05d25f60734912829f20620904259860b07161f4479686a104a530c6aa2934b0c150a5e05c82972c49120e0cf9620862f192415782db039a4894974902b090648cc18b4ba1893e115a577c41f1b9527a6abb93cf062527761f483e7186101ae25c900f00d5259605980b50c0524e61c593ae804300840fa47cb86a60902380c02f283d18c60ee81748b5b31945158ffb155d0da6113897085d315fc174836917c50ba61b490e70e0201741b48061037e12cc1748f110b7e17ac3328caf0b5a443c49c42e986d21c043328ba90c62291c02e85bf05d2147c65745ad9752332458c8a4689fb067c4ee436986d2193403081bf0cd21994969942f284e4ac4a27945507d6146c2c48c2f0eda1ddc25985bf0ef21b242d68c6486d319947c086650f961c0403081bf06d201742598f110b7e17ac5d08a551bce33a21b4c70100ba12cc03086650f9618c40df85bf22060da42b2912909fa1db43bc851f14aa16b60f685ad1631238e04181ed1d4d) (ReplayFast.packedGroup 6 0x274e7fb86230369273e0e28a0a930f199c50c44a78846129a47ac123024a0064b6548f187a6375a26cc4d911e2080c6e384db1ac923c66d984db1ac522feac188931cde04dc6b04893acae351241dc83b1f963f3c72b87191f9121668599133040643c241dc13110b11fa63f493fe89b320ec26d8d6889af135c26c4859a0a23a04825871920991c2638487a28f3f27ecab247159bfe109c701439980ba0d542de83988c03066c4c343b19546158435193fe873301741aa865707320b4c47a805d06aa0ec402986551dd50ec61d886b707320b6416981a500ba0d5430088930aba206a300c39907621adc16c81a500ba206c02e90eb0f3a0e6416983b111ea4ffc00a80d912e23efc35b82d9034a4e741aa8655003e10ae45b8462876301741aa865711ea0fbc1cc82d9034a017447a860106f60e6c2158149024a02840c0924907623a144c3442b86f60e6c35043b1a2d6402442c43998762017421590330e2a01b406a80d120364c9cad89235003202841ce80a307320d5432b8b0712ce20b238ac05d06aa195c21583b111ea017481983ef0c0318048d3841d1e4a4ed2215c05d06aa195c02e8355076223d445f87152cda1e7c0fe886d2c660b544498a7d0946157461f878f0856199ca8e88f113c11c5643682d50cae45d444943b193a60ec481982e113b2017415a812307360dec1aa86570d4331bc70243b193a658cc16a805d06aa23d418e86550cae36ac974886d00ba46dc313857d14020dec1cd89cf032a1a8412b828306f60ec45eb8c2112de547cae98c2487630ec438a874b0cce5474642899318d258aa4e7c9cf1c0931be6a7812d1ad9274e02e83550cae274a634cc9d1d2a31e25edc97104e64ee24e9c05d06aa19545ed82e1273e0b8415a81230c4a274c0369295014202940688c6893a740cc02e881b0f3a48243998c4f2cba22044e94bdb9b5607f4436805d17b601746278c3f0c1249648068c698a961582627c79d241230feb5887a297b72864592c6671479288eb0c8c78849f591c9d4824e93b7475c51149d9a64e472403648f580ba170c1aa460187361802449c21d0caa1a32300c8b912ce2de42b5860107fa040428e8f8a90fb40fc0ea90929077371c843481bab06547c4c3819b241d007e09c8b93145a260c6368c75003e31ba403c1ed022a3bd2402c41d0836029478e47f1a66a37da371cc2d13224b2c596461d88364542270c2bb23fd096630e90ae81d73db47b384231ed1024e0498025063a33f404980eb04b20d1440242598fe20cf440640eb8b86024c07584e104b2224a270c33f100d09660758093004e0c7412c880709c20d1447a425981d6024c41d8339100d024e12c85b904b203ac40d825917ea024a12cc093063a1b8c12c92fb244a013c0e889d910e11b8e12c809301d60c74371886b10f9171e7d092d704a5096612c85b901d6171c12c881b8b7a21f22e3c0932c3e0174b0e8259055e0c7440a881a84b309642e285c6858b29ac53785690589096618e80930b8e27cc627947900ba09642c787bb8cca19a461f87ba84b3171c0498c4f063a27cc12c89db00ba51e49748e550a56069420d8b2b067e2c9463195e118992cae51d8a6b14ba37945958bda989f024c18e92fa986b32d42878c768f77310c6328c4f130230bc3dd8df3186930fe792841d26423d62592cef9185929f680686091ba127ce0ea92fa84b3171c049831d04b1276e53e809284b3190c157922504b2074497d45c78126171c075831d080a21f69898a67067e3172202c643080918464dd8c131a0a387c43e81452039171e04982af063a27ca14bc10b121a44542ff40938126171c18e89db066640c4120829f0342067c14b84b10fa243f46b992490c21276e2e185c7812603ac18e90250b8e276c911490d921a2912308c57104a2026c3084b079aea23142118f2b200e3cac73b8f128857289450e842b143d2b5e95992690ada08d256ad34d03f658e405193ba950b4d34aba836e80ab01542c84a839ef63dd40048ca91eed2766310856f13b1285e50b911494ff0edc42f49d98c92237463480308ae315c40e7859090bf4fe49dd45c78b8e217a3f6c64922ed024ead18092837b4f7c1f28ec88127024c3f681bc91334964806854a8fdb170c199476182722912162ca5d14e62914531905f14dd05deb1c817703f5024e0de85c5063a27648fc82c50126028405287608127042c88a8899063a01b47ef8157012600243f683391a8625324ecc10b058a445444c873300121fb419c9499166d1fb648f808314891e4e15d8d26858b170c0dec0eb063a06f4435885e837b06f407585bd10bd06f616281bd058a03ac011885e858b03ac81241bd81d6217c9118643063a042c53f81bd058a0c7479190fb224e3f7a0dec31d14fe06f4162c393077906f60fc80eb021629fc91181bd21f634bc0a982c4837b0c740758875021629fc4ec81f90c8607741e08391037a49bc3c9839d02421fb454192350082006c7af9351233235ec79a4a83863a3f7a3c9c1dd00560064aa29199246a025444b91c30f2529fe2ad922293b3276419c8a828a6b2d644a68a89166e2c1c4a595590a69284e04d8ca293ab11c40b348999132277a42fc85f14cd251e51e833b165d138e2718a3a8d7f466c2ee86bf2ac52476902921a921b0ce459b489986722a2242fc33916c1)) (q (ReplayFast.packedGroup 6 0x1104172801301863a0c94a8107006607ac22a8e9b246a028400c803b0252002c74b8ed51d9e396418092eb1cc63a9476c8ed100b20974101828f02e2122421187f92499002e01d9327026a11040098107006607ac22a9235003a006474d80a501424a5474180c305ca057c00581f10602048426a829d213e426484d8471034e3b7214ec23f010a19fc948828f21b2435465490d2851f0974101935e83e304d4009810700664c9c22081eb1d3602840528455246a006400e803b0252002c94a8e830186314c0f48fe31fce021423881a6801711540058e63083232c40f4859303e100ee99381350882004c083803303d6115491a801d00323a6c05280a1252a3a0c061828300123cec7ba8f7b047e11c401d81a71eee002c20c859319fa398c65841eb85ca2e940f5830119720974101935f0d724a4433e86e5051e3b5c09b80088067041c94a8441026a0654022929723622e940508305006618840f284f50ac100ce9939295008a46c42208135020e4a5c5d2830505f202740198e831a8a0694221845309aa046c313829d0b1a4c4411b8a83026e1a7c76b4453820e4a5c99380452362110409a8ba5060a0be405080a300260a0c090802b0c4e16349d181df0d6e114c718825288a704d402291b10142041c94b8ba50242110418282f9264e4a5401586270b1a077c009828309c2094c2ee860a820f4a547418013050604d40839327032a21b422a844308a620b41df9280894f1924962445390da110c22a92951d06004c22082e5264e114c12e820326be1ae436092910cfa1c9c372828f1dae3b4476a8ecf233a11f472f84d525690a3e061823f266e066c14744538886115494a8e830026110409a932708a6129c6378d2708e22cfa693d0d922f60c040988fe698df45ac869813106023f8259fc0c326ca1a140d3874729da45aa253cb3f2339114e86a9173060204c47f141a78d0a1d1c25340139d0631bc69391cd01a64c8c03691b10026114c019d17b026e3dea009cd45026a11045d28301197207ac0d3805900664c9c221801300123ddc38c8f7c8027128c09b8ed700e211c4009867f0d1d35168b581371ee9349e63793271d6e446c89181371eba21b414680d522421c64221911c98df115472780e3264e5a9c436806d246a448475b911b1eba028400c847102521a3c7e3867f0242398c39084d5088a447259fc3011d49110609a8107032a0d541df813b826a041c1a9835500ba06548e680d3264646c4170801902762e9447a92771e32263c8d18560827704d4083835306aa115402e4135820e065459f8093027604d436783c101a646c402184411ef91b3e0498e232a65110663784411c9e038c993812b1eea00247bd8f77029223d474284d51dba1b3c2224c6f90da01b491a8c6f02552cfe99381951d7e2cfc0718e4f227a44dc8ed812b08aa01b491a81a50142034c00c95ad1ac52cfe993913f026e04c47b28fd510da1df406a8b3e820f4c9c0838d271ac203546a2913f026e3d944368b3f9d06110c59f4d45a3b6349c0838e4f226e358406a913d264e351406995ad032a028475f812b1ac600642e492349ac7048473184d5195244e26b0c1071a4e46c40218f65026e3a6c89f4d27820e0654049813b026a349c8d880430256149c7be4d278126041c0ca80a11a4e149c095852910d9351602291b101aa02840d28107264e4a5c2218d271d062cfa693c093025e04ec09a8fe90d7a3df259fd13f1d7e44f489b87192271041e0838b3f0b820692629cfe102523dd259fc1070b264c9c2e0865718a621b40368ba501a60c0465c8cfd026e2cfc76b81f1214133f60048f5d03e23cea65cd0db026e3d2a0f8c1a71c6e080c0f84cb19e9604a47d84aab92fa5ab458a81c3155520b684f909b1d2e426438c90a08d3f32a48b941078cae4c9c0ca92951d0615842e48c5310da01b491a8ba5014a0074a08869f0602118c742882d122e26344c181070bfd07ae85081371e7507a679d81291f51041e09b8ed721b601640f581e9006a057c038813722f645ac2388edd0cfe19ec0b7917d002613ec22191a680271c6c8b5882d22e6041c1e380128a4f23d4293806d246a31be0508019023d314e036923510da028400c811f174b2e9409481311ef92e9677d81371fd12cfe2e0865700da448c06881372091225e44b8de0958f2b1c6298b3e955f455485447239496397235fc6bf1e291b7e25985c90dbe17149c6931100a601145d28723271a01140299479155d2e962e2938d008a014c2e485b5262216fc25986df28f2143429184c9174a182c7238aae974b4e34022805318de4c44a3c931b174a40342318aaf955e04e43328cc2974b208415884950766192c9cc8627028617845578139174a32e46588cc90eb11da63b48ed31da9332665c853b19612abe09c8cc48dbf16fc2598aaf0b9206fc2bf82e918d21ddc36f934d18de4e3402280531992277c55f8ae3159a2a5c1f581ed1b893326a3c81bf00fa084c12282430506182c13d85fb262e332427e83bf01ba0e3c4634cc9a89a020ca1f4aaf8afe4e342df81bf0426172424a944d155e31a4a1f94e70eee020c7bc4aafa6e219943348aaf291216b2637c1af1c12569a634d129271e162261fcd09178607b45314a7d9c0a2ffc3cf49fb88c61e9e80696228b5310642d487a909e61e9a4f0c6651935) (q (ReplayFast.packedGroup 6 0xd642e682e504da0e12245cf071d7a22ac730426d84da123447086612b110e1613683590b9a0b94a088fad02f20e1438887130be2122c28490ac8be309b415b85f10be6164cb1e8a8527052b2692a8a830e16515c0fc8093014a02d40a8801923622b222f9c26d0be617c43308593215a2a142ca9078956745e411582b708a22a14a2b838b1566186c7de4ab38bc60adc783838b15660e2c2fd91790452515c00a91f6959307740858175157b445451f8d4695670a8c559470b856e3c1c1c5856d0e16178c3038ab389fa0efa557c7a316551c2ea2b925515063aa48bc822b07165b6c15b91310e162a140f74a83a2f201741a385c52d2928feb348a312cce53f45444a3194ce599c56f433d867a024c1918b9c8673024c19c832313fd284e0c888c6882315b4208809a92e70754063423d80ba08f44a3c05d0b6102b60568b2300ba4f4461148cb86920e62453c1a704811fe61c18b6a815b323c3fc80ad0b86321a056c0ad038e28c2056c8cb114e2fa44b980ad1911229e4658973191e32242b288a7191617b451881c70b0638543b682130ef251dc5cb9179128d229e64789471462323c3fc857f058625cc64488a70a222acc7fd87770de6516c0fc8b968a23089c14f8fb7197e3fc49d18701009606cc2888a3e9197232c5184973991e19942de8c8c928f199c61148cb81260c845cb4817838639f23fcc66519191cde3338c9c8e4f36e46db84271b651b9628b8db88b6734ac69882031a59091e2e185c5048e17dc59684e30b662fbcac785c30bee171422c8ca7147631dc2dc8c9f13221b9455d809b07c21cdc39380812b0e16c239bc9910e6e1bb4aed8c828e4f31dc22c84748dcb558404186ef0e721e2423a946f07c2284a2d9c5c50b86091c2fb8b2d132231dc51d8ca70d260f3c2d991bf15761fdc04181c31d2e197cb2c8e9e8d27026c2c8856f237d16ce1e78dbd237d091e123858d0b72123c75491bf0ffe07ba247c58f0b72073c56a84e11cd60362123c5c50b86091c8308bee848f170c2e285b3091e06fc2e185c50b721a4c27185c50b862644123819501fe57546494247837e4adc37786db0b8a170c63b899125ea2aec041824705060efa349c665128e32843169193239d123e2e185c52d222cb20c9cc2b27e60444231802d116e49a49f9809300fe094c2ef82210c1602e42ac8193060a395482e916111963dba15dc0d903de170c2e284e10b1e024c2dc910700fe0aec24784650dca181434988170aba4bd42a784b90ab202e4934819305f21fc485486e28dcb07bc24784650ece03642e185c509c2163c2dc86e50066177c78846e59cd606fc04991070dca06941ab91550e1b30b46498ca7165a26445f7814525851b968838093034a17761ab8aae89eb329c616837d17dd123e06c81ef0b8617142c785b9220e029424786e5014a4cac27a90a901260a7227ac0930677538c14ec35722a907be06c807f1d52119c231856d016e029405a8bd903de0a74735931683df0364754846708c602d42e2809b03de0c3473541ef9d52118c05284670ada01fc05a8bd9016e56f411640d98b8617142dc910700fe13d42ee81bf0b1e163406c872724621c34233962708c602dc05280b526562f64109931706e20a9c0d381ef157a4554aae8a4305ce273419d8a7483df441c3fc897325c607bc14193f283df55bc041866503de2cba4b9c665128d1fe68aa8a43070e197c73847278b8a170c0d380d90bba163c27a85c30b8a16e48838241299200fc393932b2492114c6f6837b12ce45543f88d330abe365c0ad8d808ecf181c12496068e4f0364120803f0b86532411b85dd0b1e17142dc9107014602840528463005a12e435c96a3116e192c26a8727226e44f489c8ded19524c9c75f4727814602840528463005a1ae41bd81a522a91ae6113901e81b317742c784f50b72171488385c30e4e029423184651d520a840d38241299203643b386050d26579435c47678b860904a6485c50ff24c9c2298b7d226e4084861913d22723afc88890550072016412e876681b3170ca64858f0b8a0364b4687f88e4f17742c6858f037e13d42e185c50b72441c03f932b24921c9c918870d08ce118c05b80b509362f6410992df262e013c1b882a715060c743058283268225cc6a1955d12c627040f6891e9507221c1dd83bd05062a0c564855b04392b265ce8a3b06422cb2541d15512e72aec5968c771322020c0f74887a9921fe68aa94e28e4f17742e2932b0b1e16e488385c30dca0d44a64872722aa2e746538a3b185a327c1bf95428e4f171499585c3249218245738cbf0d711b9632d814f053e4bd42ef8a388bbb170c2fb958f013635fc052821b1ae617746de95870d830d44a6486b996fa37b22eed58f0136257c2ee95bd0d7d1a7e0d38a0b13ee37941918d328bbb563c04d85c30b8a35fc052821b016a0f3cb2c84f50b72441c466801900a20dc4312861f023e069c285936689eb1714270958f013635fc05a830c89c3163414e8441005a05440aa80a12492114c9de81e288a748ac113860704a5110623384630c1e361214ed2311b3e2b2423141f183ae073c01841eb910e2a2a0d3c35500ba0d4a09aca29142a0df453941078f4637944b9403b8b8a00ec2c8922f0712182a01dc6930d9a182a019c85f25e9004e64f8ca70bda328a005d327026a) (ReplayFast.packedGroup 6 0x1fc27e8a1a80ff01f400b807f1e1e459a3f1c10b0c0e1f8c19b83770ac20cd40309273093630ac2ff851f18d91fd61ab8f6e8fc70cd4030849b0e450cde24d833500c21c8c24d8561066a0184b46864d066e06841998b730fc50cde2b0833509360184b4683851cce051c2849385005e007419b85a5093e181c32681a90ff60eec95843379cce169424f860700c249cc326851b23061fd40d487fb1bee0eec04983368ff7181c0ed885f265a13f41ab47f583422c343f1c3571bed0e1600b802907e24e1473343778936174219ac49b0ac20cd41bb968d0f1a0e142e8c5d1127e040459045d1a9f203fc4c2438589360cd41bb85612d1a1e342e88b1f18da158424d833506ee5a343c685bd037e17ac1c2922306720b44377877f0b8617446398a2d17262c6463a478d8e460fe21c2c56109360cd41bb83850ba3170c30383ef27461c040ee885f24d23efc00785fe870b158424d83352d1a0ddc1c285d10e47163c1f745d187f2170c63943f98e26399a1c2c38507d2288a1c2c57f07de042cb468d5086ef0cd40df849b0ac20ddc2bf87f3070a0fe4461899b197632b425f810509a252a43a98ccb0de613f458682d087f30e1424d83770afe1fcc19a81bf222a0fe42e890270c26512c2c345d1990617443bb86f305a20b3c04982a917651746979881f19d617e467343f98e9e1d4c3b986f307f10e161bb8335037e126c5ac8b37168a2cb488a84bf204e41ec3a7894b0ee617e440f8b6486ef0cd424d8561032a0ddc5b0894d16b22cdc5a28b2d097e0f9488a887315125a34303858f10be399c970850902710dde19a81bf09360ddc88a85d107c20cd40df849b0ac206541c289a7190632b4b4582d10de21aac0b380812d1a399c9c28509284217fa1c2c49b0ba20cd40df8561032a0e1463b899102160cf416886f10d56059c04084711f1a3db412383b506ad0e1624d85d10d260cd41c287530a3a486a349ccd919760f9464945d1866a126c2e88cd91366324c08283850ea644122e8c3350936158488a81bf032a0e143a995c1134e32b4b4595d505a2300c37886ab02ce02047d2968d0c0e163c2298c2b02710e160df86f305a20b3c04982a92a090dde3f989bb1a0a338425f810509a21d4c37982d1059e024c1548bc8866b126c2b081950bd6174419a87f306ee26ec6618b611a0a338425f81050fc6134443980810e9e1d4c56f82550f121ab410992290baa304c5008d1686ef158424d85d1066a1fcc2f5837710862d6459b87f5129613f4199835707090dde2b0849b0ba20cd43f983ef032a17ac1bb83330d26071c1ab908e8d272914529891f14c604148cf84bf0fc6409c50a80811bca1d3c2d782550f1257a453743778ac20684085911500da354219ac5bd0936158430387130d261e341bb80ad28364d4c2818625098e4cf40c09411249e488c1b881a30196095c23c87fb066a4e44391891713ce04143ad47fb8216292c6a391ef29f252b21bbc49b0c0e158438986930f1a16f426a882d05020ddc3fd84d9108e225a3fdc5eb0ff628f445684fd130d20b626a849b0c0e158438986930f1a16f41f7882d1156042c46685fd06ee13643c78917145e04044504377889e190c1bb48cd8bd625946c988ad0346488cb1884d989b21e8a456c78f1d5522ae0c09411024200ac00c802d2a8a23340c0812524461e7487588ad04ae313c3c79191122e28d44f381050e461d6a416c4d50936181c2b087130d261e342de83ef09ae0604090802b2a8a0494911879d21d622b412b882d189e3b2a3c6d0370ac1135e26b92c08d27158424d871307de1a4a389c147270a4d4c320802d098a14140c09077023d17462e195bd0b72551424d85610bd6181c2e887131c96462435a96e104ae1c9c3c6842d13ee253454487a31b8e020c2138d3c885b10b4529891f1bca4f52216c7270f46371c0e195c5084e10b41018f608f1b291459b81c3157d1c4e2f58561093656f42dc95450c0e17442c8856f270a1a4e81b821c8ba3065459684e3147631dc4c88c83192638ec08284bf17de1c4c04d85910d26328c2b1845b0ba2271c3c3878d0dda1d3435689d51fa51c4e4c88c77032a0f84725887304ae2aea087c017004a1f9c461884311a2043c388c1050bfd126e2b087110e26126c08588ab11c2360c303825710be172422180cb04f622b488f819f06ae0a52470c5610e221c4c45585c5021601842e48443157922ae24d85c5021601842e48457222a034499391b10c0e006400e8257277e118c51f8f030bfe3d0c4558f3e8937171408580610bd6029424f849b0bf643ac2e48f392b0e445430385ff001228fc6618abf19963cdc11d8e14915714bc65d47138ac2392c085871100c2181c2e282570b923a0c55e47118c0e06fc2b085c526fe1c040ee85c90b7e5b0442f81af001e3efc0f0804508ae127c1098195265a13f465f833306ae3874385866523de2fec59c899d2baa32f2385cccf17f22cdc90e8c328be70cb419189ec8be31084402841b005a048c6bb448d9eae3032245c01b25410e1608583ef00c21fcc88a8f6684db042c8b091ef1edd07a692a809315061c2c0ee8175159245e4114945707162acc2ef8385056e122c92a8a830e16077411581f9074a28fc0f4826d021644547a241e981264234a0883b92076118ca1081e8870b182c47f83be84db)))) (q (q (ReplayFast.packedGroup 6 0x120405d80d3019242f4751826100e249ec2e744a98702432c24080bb1b82034c06490bd1d4611c4254851882db0e04865848108d2108405d80a501424eccb3784e9218a432420b807708d600b400e8dc100ce034c0648e63208242f47518faf0a32098402b816d24f511a621083812196370486384232b6243121f9c3cf001e11a41f990b50b9a163c8dd90728b9f011c28c846d217e432228cd365252e41ca242c099218d0fe60ad817320250fb61f68fae870303546e042cb88761ea2063c8a5018d058648c80ff13d50536287903481df163c8c492651eba3cecaa282031e9502be2e580af0d0635cc43e40cb8b9e24040a68161182e0a7c16580cb1e2249bc25888f681db0c84b1740cb81de084c06585fb1a3a128430285eb01da2d9407a8ce70d521434684921b0e9e1e242ea8cc681df032c052814f0299032e480814d02c2305c16580ed01de0a7c47b9573044e094c065957c8597053407680ef0f9503b60b08c17029a0b2c1588f5100ba0a7c97a855d0c161abc250855b01d90b2e0a68161182e3664689805d12020e341c7829f095a182c2f582cb037e12141c083f9104112160b08c17029a094c65f82131c2a34721fcc2cb05b20ed40a681bf1b32058460b8d130562092c993837526da22fc2868cc71a1251546734381829a058460b82b10596092c1ba829f12020e3c02e838d095a182c6c9843c8597053414f890102c2305c1c7805d071a12b430590332406095c6c9868282cb084c70a4161859614646848ce7138203bc5e6814d14d60c84b1786f10d561ba437f920b020a0ab411b88fd028a38ec25f919f02c239d429992b902ca05c4242838107f10b2e6848d1301de2f344e0814519ce12fc69092af0e061d346638101204d0536165814d1a2653fc0778bcd16ca0aa467386a9271e0b3ca2586f1093f161c1afc7512a1105364e082cb16ca03fc5718cc70106042c00487f71d6103be0778c17029a2d941558cc71382024c07f92bb0dd21bc437f86ab02c20514684416186be05820a6c2cb068e01740778901048240c453f83930722053425687d085972b8c02e86110b8a344a0a6d3cf055e587c1a3961d035e4f744f495770c920532077c09303d20e2ca2b917901de19241218b651a3a331c0a189c101fe058435386a50dda482c1658617096a34220b0c16102ca065404192f515c5090eb0f83472c3a4d349ee814c81df03bc8bc821328ae0e2c0498a6b269a24e41a38b650dae1c4c97a83bf15c60a0c12186d90dda127c6734713868e2d94a2b8143012606544e0871181fe57fc16846d783862b8c9df92f48c23270453581c519ce0404684938f19ce57043a7877318d114666cc8b64893f59dc16843f9807244b2107cc1f16163084388896e8353140428184c7267903d62b0807f04d603d402e81a90b7a461c107839b06f60fe418e865926a61c4c30f80ad05ba4d6426b43f980ba083c1bd83f9184a2864617896f18522f5c5bf81450ff23ffcb2743f987f2199c4c943f9841e2c943338b9f192a328441e8bf0841f01742b082b107624ffc16e941102fe0e6489886410a0906a610780f504d601fc02e94e281eb181c07a41538c76146207ac0ed0b92083c2e285bf189651340a986671866315462080f518c5054e6678cef1a42344407ac4bf1b2903b6107807f0b9216fc07a80ed0ac217ac0cf81a1068e552420f88d702a60acc15a82d30562047c796950b04a20b143998bff11022b0a0a9c561033e01fc07a95490342107c61585c5041e17241a385bf01da17ac0d4845707f6127c357932d02a6217c30883f90e660b8407d888115ca2b3456c8169157d0fe60df927318d21db43b0877907f21b5c58c85198c662f521fcc139198d06a647887e11bae192c08f840a81eb03b4107807f0ac2181c2e280f505b60b7402783f903420eec08490ff03521f845d043f985ba1a8c2df85c507f20dd4b4a90eb0d5d0fe616d82dd009e46b499983f906220a04a9543f985b60b7402791ad0b922df41cd826e81eb181c03f856105620abc07a8377833e56141dd40f580fe03b410782af0b920ac45be839b1d1d03b62b093250ac201fc81b92d1264e083c2f582e305c240cc18e91b30c460acc15a82af01ea005c02385c90b224cf4a9f950b2b0e0ee427e80ed185618442df88d7058a0ddc561851928fe496a1bbce9d1b1e2162135c561084209ac81b842107de0fe41bb426b8842083c03f856104d640dc2e18421070a02648cb849b8842017415882af07362df438a8e04870b10842c88e670ade4e12135c07f0842017410785612d1a07540ec878d070a09ac30393330b1a399c0a3887109360b4c16b82b1248a29f409f8a56893710847339385005a01741aa810905b9083e107856100c249cc03f86070fc601742e287fb05d2126a3fdc05d0b8a0d1c15783bb1cda1f4487e47e39436083a370c96516ea068a24dc66529750cd61588bda841f181c030864d00fe158419a842100ba5a341c2837712e607442c6858f1cce051c9c2850910e200fc10781a725d256821bbc42107de172c2d28e66866b0ddc19a8e2486ef38a4030433580c24ccc2b092731bd634fc71583351b990cde02e90a8866b02fc12e805900e211fc255873d0dc21a1c6c5817b282235da03fc56109360cd4030968d066e0ddc0858d590c0e0cd403085610fc6) (q (ReplayFast.packedGroup 6 0x44bc0ab8da3067e0c740db935905d62e44425879d21d60614303823882af05bc0db812f1c0a0cfc08b8195225e373410282e716de36e498d8ddd06b6362c0ab8020825f010c8ef816f2c8a4b4411d8207025d045e0db831d27724714ad0939901d2061c08b8217814205420c3c31d2b4206dc0b7818722464304173821713fa41749688dea842f061c0b7831d2b4256949689645025f414c0978fd0830f0c74ad081b702de085c11881872b4a081c0689645047741140978fba84630c74ad083a720ba4b449ac826e842f085c10383af030f0c74ad081b7273205bc51589fd05d6061c82c866526a628a210bc31d2b42471402781b7273205bc86d83a7042e08c40db816f063a0bac4fe91b12b4908c618e818726a6416210bce2314522e3cad2964505d508265ea832718d506de18e9501073605ec8e295a1009e0ac48d887e9246e00820cec117066905ee797952d065a0cfc575416f863a1b3c0bd9501182a488413e83a10b82006c034816e82f70c74367817b19ca05ec18e86cf04120674b2381b72202094411841b7833a1e7c10b9647036e0dba118c9cb139a0c7c4e84217863a1b3c44a81fc82f71b3c18e817a833b1b3c18e819d041322549d4419d863a067444a81fd03fe006c05185c900d1067618e8deb041236e40bdc895273905be0c6818303e905b6afa8dfa82b74d3444b4153834a27620a0c5c900b9032621b94fa81330d0c6a6408b8c5a054a044c18b2c4e107c7ec40879c3a29140f68ba680cb33ac08089c480af1284ab9403d839253aa01bc491059500460858109009e4712002c2d724d10006002904100021574865400180024c9c6e0400180020044862821b1b8100d62ad80f480233704751800100da115422190cd0e32431a003c697028100160008dc1000a3ebc094828d1e9100166e080051e9204dc8668455000201b2002cdc10efa000610b8005219e05b48208381219611fc03280bb00e20044252873f0e7a1d0c33e86b1000e06740438001006e05bc8398dc1264642f4143808a800f001c7a4816d208202841fc40118702432c23880112189001e1c090cb000a433c0b6904108fe019405d803502be001c8628011297a021a008c381219602942368d7f2191001e23894bd1db90016a6d8dc101a2410400290c709d213ec28c90cc800b001486280c91d4600e41c090cb08e21354222871f0cfa015a002c38121960014240847d090a4342002c00501124332002c0071b821434002861f0c4a027402380110a0e0f3446988dd24790046002861f0c4a0c1c07884fb2a05001e11d90c31b82011c0038e4f2199001e6e080d3217a097c0bd8ea300e2135400280650702432c050809d026e04c47a48faf09f61af486388dd00b60f1471940059b82028406480d11d464104002815f095100160648ea30702432c01e90c508e200148638011219a034482080d3217a001c0328edd0d0a1d1c7e090d10262110c0a384fb1f5d00f600290c7000e02941e684390b5100160648ea3002243340038381219600f4862800508da596486440058702432c23e80d1208203247518011219a019405094ed0e821cfc390867d0d1e3d2402b80050806135426d83ec80af032475180d100ae410201ec0d1208203247518381219611c4a7687410e421c6cb08803d1f5e24c47a44011800e0044863817b1d4602248628381219611f423880650176536c26a84a50e3a1112044ce4f1b81015e05d80a10d1e12a40434011800e0294274843f2b02469a007c43f09da13947cb4007a19e001c863817b1d4608ec044807100b60e04865847f00ca02ec0528171001e05bc96e873d24fe12946e0846d08e2034c86490c5217a011c22683f2801f02241c090cb08fe01946e080d3217a097c12d90c3216a015c3a0873f0e421cc433e800f21920f2c23682310dce137c8098faf06d6055a007c381219602ec05185df001e4d9483981af1dce004411b836b0132022a007c471001e0f3c8624089a1a210d4038805b0702432c0328261159e08ea003d0cf000e022486483d51b82034c85e826104b6434400790b48133056c80940898702432c23f80990e7e1cc40448435a17a034c6e040898702432c12f826104b6430c86890b501124e2429787cf202502660328381219602ec252846d08d63a8c86280cd217a098404c4007800e085e751817b8192370202bc0650702432c05d84aa800f0e0486590cf08fe019405d8071000e3ebc02b817b042d001e003823ba08205b60688dc081330264868408981324312003c0710702432c867847f00ca028c0b684d5086a1c5c0b78001000e370406990bd08d24324236808908be08dc11f823b0b9a41cc77390b488d3370422186d2886b01941c090cb01761cf4252847108da431486486d3087237020b6d0cf02e201c41c090cb08fe019405d816d042f1a1c39e8435094905b60ca8065070237042218217114501962348381219605b48668dc1084e431c21490c50842034482080650a3304c47d744a987f23d22234c38102da37040688560886b11b428490c882db11a42108381219602940b68099028e169486284ef09d237048838faf219e034c06480d1219234ec73c8057217a3a8c82085190cf61c5c0b7826704b6173499690b482db11a421080a521a205b486784a9218a10d42778faf00ae05ec6e083812196) (ReplayFast.packedGroup 6 0x16e430486072d260174369803b01b6006c00c801d018e3934065816b00a215147e28441207e59646bf82af016a4a240938b7d21ba26bc742855b0936135c05640db8ada181cb03807f0b8a01742e195b50456089c152852b01b508ae30396070b8a055c2b6931b022342fc2c8407f80fe04440abc6071fb1044603f81110686055c2b6969d0446029405a84b1251a17ec2a38bd90b72113c0f7900d00760edc1b383b306ca1584a8c92b31fbd088e2b684631afe3aa43b3859080ff0d0c0ab856d2c4601fc1118463003a3aa40488452844716e403f856d2c4604440ab85c30972113c06c84632a023aa41a987d080ff3f64302807e841f0e3c1df407f9fb25a74115841f0a920d0c2b681b50fee16e408885e9088e588c2e281570b8601fc1a9806d0216083c11185f704c1088e2e183c30666111c2e2858f2462088c70e841906da45543e38982841f042c1a987f70ada17a4223819f06ee0ccc2c79231083245544438669041d0dde3fb856d0bee1644b708261912e1a7a115c4b901420d0c2b681b50fee3f64b11811102ae170cb4e83c501ba08ac130833306a254041b292b302a20dc43e3861f1a3217dca204365803200b46cf945084c35a742b685c302ae0444b1184b91fb20f140508364845702843128365267504461a181570b8615b4b4e81e9056e192431393fb0c1e16e43fb87a707b617a47ec822b269a1814303811104c20e541e280dd008e01142c8434382ae15b42dc85c5068616443ff83770c920decb038fd92636441cb11926f07b6396c31388c705750dee2e285c30b720ddc9ae8155068615b40ab92b3012616440df969d0c0a181c1bd8d6f0d8e14249fd85e904264b841d783571c3a1c2c1a087c7078b156c2a8807e875f13f41df82f50fa10dee2b683430c0e17f42fd85b906ee4d7432485910ffe055cb4e837b07b6177c2318e5b0c4e3aa405c82bb1f2629fc17a83c286f715b42c8969d2ada0f7c0f843778ada0d0c2c885b90ffe170c2e2815706ee0ccc1a8839b01b23f64ab6860503ae0ebc91a837a875f18142fd85b91ade5a8c00792fd00fd0dee1cd8ded22aa0dea1bbc56d068616442dc87ff02ae0ddc25884b90c0a581c7ec80df01b2231c2ac946c86ef15b487983430b22055c2e18377016a067c1a99031070355b4918846286ef15b41a185910b721ffc0ab969d074603647ec956d0bf63a2420f43438ada163c89590f312be17dc2dc85c51252170c0ab969d2b7a462435f91e1068615242a685510a8e22c412b804d28a20f441bb83a3114e1b021bbc09327f633043ca82f925ea389c371434392be163cade86bf0b8a47840ab85c3231217dc1a1829f06660d6e88a83571a990d0e4af858f2b7a1afc2b685c523c2055c2e19189225643cc2fb85b91252095c6b9804d28a20f4488a834301264fec81782f91a990d0e05083a3114e0d4c1998b7d1ec9055e2e28157068607542dc856d0ffe5a7443881d90b860174363858f06b60e6c367923506aa1fc41bd8dec86b70e6c367923524ea37b41bd8b7922aa18140b6434382ae170c2b685f70b22171402e835b07362df41a186cf1c9e0d546f6434386b615b42c8912b06850d6e2b685c500ba16440ab85c3055e1924a68895f2b7a38bc35f43438ada055c2dc85910b8a24a402e85c30bee032c1ad895f2b7a1afc8f0849b06850d6e2e2805d0b8655421a1cc93185a2fbc4c88b9d107a28ea0abc56d1b32055c81991cb0b21055e15881d12d3a15b40ec8a51150a21c441f87f70b8a055c1a1939906ea09e41ad43438b8a055c2b6969d10e20764a0883430a0614247ec860501e90d6e2e2950124ba1ebc987881d2656088c28185610c0a037a111c58f0b8a170c2ac800f0c161b3c93a8e4722aa000470e8f9082af5a74158856d10e2017441f87f70a9215342a7910902a243cc0ab91e90742088c1ad86650cd230bc621851b2305088e2e2805d0ada5a7443882b10a9244240ab8fd90c0e16e43ff858f107e1fdc2e180cb04460ddc3338ae919de27245398ca707ca020c1448eb886ef2ab45c78c2d188225fc51483e511c5088e158856d0a9e43cc4b885c329d2088a1add3b90cca088a1a1d00324ea5682111c5c3199e15b441f85f70dbe0174111433195422ba41be8aac860f06447f742eb8092012c81942e7872a098216bca9513c627340e48a068597499c5348ae103862d8a13ec8f706dd09861ab8312830b191432085ca825f04bc196809305962f2436781b700ba16fc0658565030a2ecc5e1826102cb040469b412f859606dc13e831d0d9e01740b284b3025d0596818855d1e2217ac8e281bf2b420ac45338821154a0594537427d859606dc18e827d142a0ac4736427d836e09f41658093030a299c3678a0b0c6e017415685bf14c6032c0a28565255e1c0c3b884bf14a509f613e832d14e50b2e0db8d990d9d0a1e0498b83067e280a13ec0931f022f52130c09321ce2e9a11dc09317220cfc5064231a38a56848f280e90021081e88a93d6836f024c83a8afd012641d44fb83231415061e0498f82830b0614198832d123d06160498963068a24520b7c10101fe2bc20abc85b2c4d04ee0f68000825f024c18e829f20620ddc7884117822e04bc3cf81b71c0a045c097879f036e4b440ab813b20c5055e0db816f063a4b44b22953905d627f2097c12f02de))) (q (ReplayFast.packedGroup 6 0x1eb40a6850f06664542135c235048e06042e181ab0b72032c2e28539008e09b40098271234e033c838854d029b032c00983fd04d61eb40a6850f21161d5c349874b0d1509c62a385b90b8a5a9c1aa854d0c923a4c998953f1f464ba420c821c84db060494f417784e205da0d5c609046906062e182350c1208d40a585c5030216e48d34181808e17ac2e2805d046a091c2dc80cb0302004c14f829b0a7206ac117818b060d08be14f829b0b8a011c11781931fde0c344a0422f8b720a8c14f829b0b8a017402383b30a9a0e2c3258ea1045e09b4034803b0032188c4db426d836e389a135c6cd18e106ae0d5872a848f17142fb86cd048e0a7c2a7854d0b72163c1358549234e2e8a135c54d053e17dc36688b1093a2e8a123c5f70d9a09340238247201a00fc92c85b90c1216342c78261246255c40b5c047007e024c32693fd06ae05aa130c8710a95091e2dc823d8bee0174151829b0d9a093403586090b1e1534700823d031e22fa11ec5f7246255c42a6821d1c02367c05c81510a8e4b8c33285150f7d08d62f5822b8a9e182a111c32117a1086e04994c483df1cac0c081b50bda332c6868a6f138a2b940a28083038639920daca731a2227245749557028a283a0d5c2ab0356333c6918d031a2227247bf8ae8835717b432e87548303252c2f68b6c81530adc173406b815201ac2ae855b0aa203d430585c3030206ac1ab4181815201ac2ae855b0aa203d4305818103570754a474181815201ac2ae855b0aa203d430585c52d1a06020c9c36f06e60afc0a8418181ae068c0858181052902a62ae855b0aa203d4305806b0b8a5a342e1805d076e0ee408581b704da3f94054416b9c3a4554ab741578b8a25d4a71406b8b8601aa083d33f08660f642c840db8d02463a067c6330c72340a063cc6718aa31ac61985690bda14c2044ce2709ea37b2035c06b01120ee41ab806b01120ee4a9f87c90d46523c9cc80472b7a08d2044c089018e54fc77795550cd5031e03580d70112068c0c085c500da156c08582948113171402e81b70b8a0174044806b01ae086c0309189015344546a6408980d60edc2ae829f0b72011c2c88eef2c7215bc30381ab0aa2119c42682c10216445414b85ff1ee6333a035c06b0b8a0174026c55d009901fe05480ab0c0501ae51c85b90dc2011e083856d00d6011c02985c3018e16e402281d9003a171403f9623083a5a742318fd90c0a022427e83330bb902262b6806b008e014c00e80c72c46118c7ec8605019e041c2e185b9008a013c02585c500fe1074b4e80dd083e036c04481118a561582044c60501ba5a7404486cb0cca42a4692930d160e290c1d58980820f15b4035804700a6170c06385b9008a012c0ec80cf0b8a01fcb11841d2d3a041c088860501ba107c06d83330675044603580c70ada0074b1184631fb1041e2ae806b008e0764063804d878a182a023c0cf00d6170c00d80c70b8a16e403f856d2c4610742fb859126a2011c0268e550a562aba067c06b018e15b40eb8591009a095a035c5c5246a01ac2e185c5019e08f2057c05d0bee538a035c06b019e170c06385b90b8a15b43fb80af048e17a49a692df0bee28ec63b8abb1322020c2d940af80d6170c06380af0fee182c067856d0b8a01fcb4e83652566041c29580f4820f1b2c06e855509fa17448fe8e550fe902be035856d0c0a581c7ec92df1d525142035c0cf0b86031c2dc856d2c461714b4e81070972181405796071fb2091c40e806b0ab2118ca1088be820f031c2e2807f015a170cb4e860b020e06fc0ea811109fa4bd48188379063a055c0b5866513262fc46428853165d05ae4c88bef165a4a946494157818e182cb4e84fd020e07540df85c500fe02b42e1856d2c461acc10782a70a9603d4286930502ae19944c888311659055e4c98831165d044608381d5037e031c2e285c30ada47f408881b5197e1acc2478091056e5402088d0a90e19041e2e2807f015a170c2b685f70b2210444c88bef194e324c4af81450a76130c10985330eca16c4383805d1dfe2cb2067c5c30b8a01fc29580ce81b715b4b11805d041e0e02067c0c7019e03662ae855104d6182a067c5c3018e17142dc807f0ada588c20e80db019e581c7ec860b24de4d34ac9960b08c60f6c2a7859102ae22e406c8111045205ac04982af0856041c18287f082d7192c2ba879f17fe22da0abc2790ada16442e180c70b8a16e403f9623083a5a740ab93170736075404983570fe1055e1ca83670c9610aa088d5930b22182cb05934d24de170c2e280d9015e4c5c9cc9411257a192c083c31105b2206a06cc02f2b2616442e185c524620aec270819301b1033e2e180c70b8a16e403f856d2c4610743028e6704d6163c4af80cf0a96063c2fb8257269a395408340db8b86031c2b696230b8a01fc1e183bf01b60444302854b04d504462b696232c0e49bc46340db8726069a063c5c5018e055c03f856d01b60a7c75485c30b72181cb4981112c0e006c00c95b303d213240f783672a6904460ab80c7053e3aa42b6816b28a1036e0ab80c70ada036c088816b8c0e581c3b392de81b7055c06d80c70ada181c7ad900d0445036e00d80db0ada16443b38fc481b716e42e180190036031c0ab856d2b6a01fc0b581771f8a088c05a85c721460362063c15700fe15b4b4e85c30b8a) (q (ReplayFast.packedGroup 6 0x14342dc9107007605dc14180470152033c7888fdf034e0ecc50b831b054e0adc07b80550b1e17dc06581ef1ab9015600480550bfe06fc0838665197632b441b8b36820f291c56081eb17f6205c66640a9821e441c1ab944d0f8e01ec0a88155014202d405492c700c5027609f85c50b72170c01d802500d6182c9378f25020e4cfc2c6801d0122156426292e9013a4fec31381a709fe3f7a04ed2e9021e542c04e94110f8e37dc043d201010d04fe2e285b90b8600ec012806b0c0e181435a8147270a158427684ef003a0f642628627273616447ef809d834e0b4c17a92ee800b16e42e1803b0b8a00940358047000a15845738605013a17dc2c792571c26385c7038d390a42147c2378c6c813b384c70b8e1b160a14743d640058b8a170c087803b0a56001432481a71be100162ac85c30b8a14ac00280250a16131c262862126ae011c01d806b027e053404e85f7222a354a04ec6210b8614ac263813f021e16e42c7809d1ed245542e8409d837e188429584c7027e131488181a706ae033c0f88eb1013a485459a409d8a56143408780f7118a027405791151f1105362dc805d05c20b7445280a724ea0744618831a827f5344085810903b21642002c5c30b8a05340738157027e042caf180051ddd055e0a685c30b8a14ac278803b008e5464881858b0b1a17dc2ac80e70216042402e8049029f04e4a1f414d8b861714295810f007616e4012806b008e50440a685f72b1e56f40a781a7240e04fc9fa94572af2033ca8c8eb10b1601520a7cf6905c644520a6c10f0b1a54646f8813f85f2069a087c6cf00ba06da06dd37b202e0f9405640c78216445479440af938a26cc22d899a813b501c31686510f4a1bac33291ef05a2253a044ccd90a3a324a043c9910a3a269a03cc0791a861f9a03fd287287e116ca13406f97522a645e98bbf173e2f145da845b0379018e01f80cb010e000201dc5c5004a01ac02385b9252a5a9c8428560804b153403780470b72259411585c300de01ac03f819125ea16e4023896500c617148d38025007614e412380cb011241c44dc80af07fa41ac300918e80df018c2dc85c5234e170c03f8025007614e402394db124e4c0404e824701963c44838854d137202bc1fe918d231e036c214806f230102be05780ca81630adc8d440af994631dc9948c9280ff170c03f408998ce315462684cb186501fe023808900fe018c01d8539113217142dc82c5234e032c838809d031e25943058553113602bc06384c318a902be14494e4813b249c980860a80ff0224031803b008e4ff404e85c500ba170c2dc8eb1234e01fc0c893010c160ecc2a680af0126138c1178b8a815f4564766915322be458c2368c351b1901fe2e180890b72032c01d804700c60b14758809d0b8a017403580af063a01fc1df829b1fde062c0a8819300563bc203fc539243e14d403f8569016206d42e98abf15a6417c56c40b19816303cb638bf8815f01ac1de409d80c6011c49385b912c9022604485f70b1e16e42e2947900c61eea044c5c50b72018c0128047047a08ac4b2892680c700942dc8063029601ac023854f077e015c305407f9996343460d89c515ca020c0a28e7a80c700942e18063048e04bc2a680af0076011c012807f0b72018c89285490a8e153c2e18eb1048e02742e280b1021e164477786210c4615bc99787a905c24b94044410f80c6011c012807f0a9e00ec2e185490a8e16e47589125048e027405780b12b7a3bc42e292c723d20224139901f23e5022602395bd1de2153489285c30b8a15240c98ddf0112555c13885b081634ff42c7858d27ba0984a77833516fa50fc3b4916c815f00ec012807f008e16e42e18063224a027419983571bf502762e296a680c7011c2dc85c516ea01b42a7860b008e16e42a3860304fe170c2e2809d016217dc52b80af0a9a17143d183850d6a209c39395c5084e018a058c5c3004a01fc2dc854f013a17dc2e2942329c617dc3058547008e180c13f85c31d62171405886b52312153421640b18b860ccc2e2838523560a7204ec547008e009403f85b90a9e182cab985c31d6217142a4806b0b1e02746cf923124d2055c0a88419261a350c5218d2502d60eac4bf409d8b1a163c301827f2ae64cb413093b9007e2df4a718a5714864e1427492fd1c0a0b4c09f407f8a8e152402388b100fe16e45ba407f8a8e152445880b9277609ec1154025808e4ff40138017004a00a403c809d0b861714034807f0f86153c2a683f10b72043c0588665043a22ca03fc04727fa170c2e280cf2b7216e403f822a819f027403e814f00f2005c013805d03b60bfc47488c3120e203442187e70f82209201dc03b0bd6011c9fe822b0b72170c2e28017004e01ac02380cf0bee053401f95b90a9e06043e18356830336a404980790052009400b802700f627cc56b83f10f8e38743ea414d80ba3c22067c901121e17b4483403b846a091c2e18199025e08d406785470a9222c42f582470302170c2e28d2f04d606ac2dc80cb008e4ff4035814d09d213ecab892c7265e00b497e8e1d007616440a880051a86266a0a6c5eb000216548a79057229a462c0a680fc833316e40bb414d80ee03146978ec308da332c45e899b0bde066493e40cf835616e42e291a704d608d412381810b86032c02385390026033c83883fd0a9a) (ReplayFast.packedGroup 6 0x309c02e8b2721c607e45cc8f8701fa2fac39b8c2721c632740838ab700ba2c9c3788c730d561ba437a86ef0db607e45cc82a90c6e31f42de8c97146a07b476282ef06f2262ca388ebb01c1041e63e80fd17d61cdc613870f1936262c02e88a90a223264593810f17323274b1786ef0f1231cc648845b28de041a088c2b12bce301c1b4410f88f203f45f58c9d03f2278207ecc9d01fa2c9c02e841281fb327420990e301fa4adc37486f513160aac08792230a1a0d2c4358c7d106202b2087d0e3193a2e6451a87f9020f16f464b40fd93160b0c07e8ab71d8a28d207ecc9d01fa2e641c181bf1f6e084c85887030dda200a07ec1bf069628d42de81c3156e0a7cac38fb70082056a07bc3b5182a36446e68137026235249728d6481df07a41c58241060503b615581c9256e1bbc37487890dfe20d432e835c819f0ac4542830b061e52fc42e40c7838e162440982cc81830f9c0e3924b0cd902be1a48643055e1e5c97882de81531bd43b6409d838e1862044d11505d221d203dc8eb127901ae2df80ca80c74f84a0b881e80ab07a417440479632443c841403fac8e48ec128403b9dee2e041df4025812629bc111894a800b011c2e18005250e011c2e28055000a017401d8093004900ee02385c500aa001402e894b28560096a2f894b0cca33b44908ca4800b01542dc85c30b8a001401280630076568c2fb81bf0cca218401f8b2f16ce2d6c5a38b390c5a4f6a01fc955195e33a466d862d0ad2116c32887a50dd61e14a3a85d7294e2ed201dc025000a01542fb81bf0b72171403195a30cca00ec59c8b2f16122d6c5a38145133100ee4aa8ce901823012012c0550bee16e401d806b008e07547588063004a01ec87f8d42804b011c2e280550bee163402e803f055e07440ec8b43008e01542e2805d0bee07542dc858f1d621eea002c0550bee163400285c5004a01ac023850d0ac212c425c86090112027402e81d903a2374c158803f168631ea04ec50d07f602a404e83bf007e0adc1b894110a0631ea054c027002e3c3c0ed409d91ee0e5401f4089804a01ac286806300aa17dc2b092570c1212e401d80470112027405481cf2aee4eea054c5f71b3e38040aa8d42813b022402a85f70b1a1714023805d014e00fc4388c7a81130094035850d0ac2182402a83bf1435018e02a967f00aa17dc2c785b90076171402380630e9e1ce43c48341011219944da845b28c64fdc23a84a300ba196c43b408987ca264c4c493e31319018e031834107ca4b8a031c66523e23ad202ac5b90b861714012806b008e032c02a8089138a266c4c889a7136602bc1f2946f0f0e1e2c3a6873b00c502262e180550b72032c023800507f600ec2e2802500d6027404480a91a1a328c6758a6f17a20ff41f28d01018e3ac457280cf2b823c2c2868503282234a2067c7530de62d7c0769286818f011c2e285c300aa16e4065809d011202a46758ca307ca343425f8bd100d6031c26887530de6033a076c05d1295033e943805d2062252c18e87de818f170c02385c50b72032c02a809d01120194054c0a919b2294c3688bb2815302a434983e508b628ec02f8b9c8153031c0548c3f178638d410f86670ef603f4375805d01da2d62063c5ed0ad214fc531946f28e6033c3c5815d28a5022604e80550b8616e406585c5008e02245298a3b14c629bc1f280a98202033a044c09d0b8601542dc80cb000a00ec2e280470152017432d80c70112336422d911502163552044c09d008e17142e185b9000a032c02a80a9018e17b42b4808919262c14a398143028a54c2044c0470b8a170c2dc80050196015404e8025007602a406383e50bda017404985c30b72445408580cf16b202240f98c0f1ab635746a8838b0cbe181c07740cf88b6570494e946e818f01740498d0d194633ac4a583fd07ca04148cf8d011836192415b9457071647ec8d08fbc8153024c0548ca319d6319c1f280650a3a031a054c0cb0cce03f46168c55188251bc3c3874d0a3a214204ec0550b86171404e805d29d102762e18cad197612fc2dc80cb00aa011c66585ed0ad229143198b37020a02745d381ed0552361a04ec5c3166e16e42e28c77019601540238ccb0bda32b465d803b00d6024c085851d1e3e35346ae8bf906ae181c3ec40558b86333c2e180471a460154109809d0b8617146778d11139229cc1f2845b0152017463580f70412033a07bc093019f544408080c78336521a054c5c319de344425f89c9004a01ac0238b6d043604148e9919f17aa30740f191791216031a04ec5c30b8a329a02ac5c30b72032c00285c5008e0152031d4631e16128c286856080ab348c6778d11194e15a41f2845b0bae1e1c3c5874d0e763c2c2138472800b16e42e1803b0b8a0014883809d0c12015408595e325d2017420c900d014a25cc341814e80ab01ac0128005013a18242b085c50b86044427784ed027e16e40bb91070076011c02a8019005a47a4b4b84190152018c78883651fbe188c96c81a680c7043c1ab87ed00c502a602e8e2f20190156002806b004a171404e86090b86044408785b9220e05dc2b0804700aa0174717953f1d624034adc858f001e4cc4169806280ab17142e1810f000a0274304813f007601541268d2f0bee3c441ad40558b8601ac0128005013a18242b085c5022213bc276813f021e))))) (q (q (q (ReplayFast.packedGroup 6 0x13dc911806f00b202fc016821a817f01bc911933d249e4bd202cc0590292441c1a680bf023e4cf492780b3016a10641ec8df9077e3fbc30385e2817f0d34015802d1b3e03c413086270766170ca6c82630af9016600c801d00a3552c08f4039804e0144060805900de0d3491188bf076a0ee435082612536097c6ac8d4105da05e493991071aaa354400480bf007211bc14b9231267e355c2148b92852f08dc3da9141090e355c3028d5c847f4cfc2e1870080a31904037834d24464b1c1e680ab016a1274028823f023e43b413083b9117d08fe263850501e21fbc9d040518916014436a40c1847e01bcad8834d018108fe037834d058e08fc06041a98aa206a211fd6a7008221b40d296f11e8e002414b823f1e650b1e06080f780da48d405296c28183042c6a44027815a0304037834d2446009c07b81ed058e56c4036880511ea5bc405180d103fe168c09b812d1f390b1e0379223058e07f4015802f0caa1324b0a42c79b9a04dc0968d911dee359207bcaf301fe256a013c0ad00de0d340138943058e0304037834d2446009c57981ed01ee0b346a48d4f088e4e7c5a8836f16050b36037834d0215009e05680c100de0d3418e9223004e256c0f682a921f2070c49781530216356428e899e804f02b401382c7ab620104036886d246a2014b7880a1034200640a88b06804f02b4060806f069a0c74911810b1ab214745d5863b03da03dc0138d49088e4e7ca8e836f07062ff2060c0ad00de0d345a59223177632cc2e180c08583071c1f582cd0dde1bc43b9849e8183030467b42bf8f4604dc130426b84d61e8a063c29d0c2e031a151c2a90c761bd43bc949505e6166c25d811315010a5e7a980091e9e32a47a6427da08e1e42111d3270a7a095a10dd385267e3c420b0d3a325ed026612b8045148101be9119353112a088c03785c900ba026457989ed052e04ea04cc5c900ba01bc1118161112a4d4c911809913c6086c08740998b9201742e1806f0446058444a9223009a0afc0ee809902762bb454a86e4813307f42458098843704541fe85170be23fccb198f8a827f14e41bc8662813307f49ce81ff2752006c05191b1013101be037813f038e170c1618161009a0afc08581dd1a8d04fe9a981610b92043c10d813f0646170c1619223009a042c0ee82d71e81086e28e8517149104fe7b7886d1bed01be2e185c9044622549a99223020e01bc5038a5907fa0c8c28b8115027d01be2e185c9020e09f4161822302c2196430d889526a6488c02682bf021607741608099234e441c20d8f2526420a8c00e8d511a9a178c6ad808f04363e341908cc900dd09f62e182c70b92041c9a9889529f6488c13e82c304460134160c2c303ba0b045dc8a5915a217ccab342c185860ff416081dd05ae145c85542c7858601349a988950b9253ec911827d058e15fc16181dd05ae0a5c16988970786043c2ae872685a7488c9a982230aca0b1c2e4827d112a53ec161857f03ba0b5c1f0858502c21ddc37986090e4e0ce416842c786460aa4111856507c2058480842c59026420a160c3230a2e454214dc8db1b99080620d841d005e0802111c29b0586088c026d031053e0132111c2bf05360b0c08585c303ba17240b0935324460b0411186090ac2593414a42c19dee0a52111c3c101322e0411142bf8b920aeeb53806d03420f0a152ccff179e33a46508a6d097a143c1908d5e8537050444a8b41112a4d4c14d814116950a6e0a0829a853b0faca2190268537488c44a8b6712922be49bc853b16a905860b086590c3e03ec16e88950e6909fe4e1810519d109f61c496e10785058613f86590c3e03ec16e816105360cb413e429b84fe09f432c861f01f60b7444a9223052e00040f6816084ff09f432c827f02060a6c289811502760cb47e18fdc8537196430f80fb05ba04044894297982a4ea41dd427f8206196430f80fb05ba4d4c080894284fb196430f80fb05ba22549a992230b92170c13e8af315f22bb457b83fd04fe2bc213ed223020609f44ac427f8a1e0fa48ec427d8cb2187c07d82dd244605ba13dd327008a2d32139c0050b9509c62e585f913ad09b63338c4884d70984805812d257d09863b58d4a81d34c6cb4a93dc812f03a4008809682770cb409d424f83aa0b6a123d29710da405211ec1ed03e508d641d90531fa204a47b1422f85622dc4819422b9d0e3a342358e8a84470fbc3c7821f911e37ba10dc9971256268c94289591bc626920edd3631295009e15482c6802f009c00b81da8413159433681c7117507ce434800083e312fc88540d98ab603620f7c701083507ae33391ee83c704140ecc1c705a213ac1af86f083a3058408081031225073e94a81dd1b6206f643a83e707d2265407f8b30836b172408741ad8b92232a0d5c34908090666783827c83274e74127418b8ae615e20c0c1e91a2905de04987b882d7024c78b40bd898a02f20adc2f72341055e157898e82ab1084877414f81423a220a6c1e908c104fe2f89150819f0abc1898315035a033ca6c410f947a261ca65805d13ce043c5178525015a0ce4a5a8f3d13fe07e4508410fa996488c4ff805d13ce245c40186e9000a16f40838a370aca525451984bf145d041e07e80931732043c0838b26821f03f40498b9900ba28d41938c26820f0c8451a40fd81fa2fac0838ab70e6e) (ReplayFast.packedGroup 6 0x36c3e281011f5620e206dc01f0a52149428681b900e601c40818fab01b61f743a986ad1f1d06e603980710fa622d43ae8f8e836b06dc00f852900ba01cc03888330fae01bc07f81b510de07e44fa8854836f06dc0dd89051dc21e2c0dc88ce837706ec411880b00e201d446781b90dba09140e281b68377233c0dc8705037621ec46087e500e601dc03888e71cea1d943568f8f108220fc67985630ada06fc47983eb290106ee039807100ea0d649db836106c621041bc82ad10ca0d1c97d961f24a20eec12682491cd106e603980770ec639d447341b7800a23ca0dad005276d06c64358404819f07a4b0e8495068e45e41c582430c92033a0d7c0930ca20f8c30688ba82f70e448e0406f863a06dc0bd806f035e115415d41af836e0c740bd806f0126042c0d78fdf0a4a2e041de41af836e0c740bd855b00dd05ee049817a83533e6c6d0418f9fea09420bcc29f10be40c20b7d2e704ad03e6017857b01f104960f081b301f308940684033853e00ca015cf07005600c2068c5e52d3e17a2066d11322720eac82b40c184c2298c5298a15233e27da03ec875124607140e84039a9ba18f4681402b836206bca1991e6804f110c80d401f804e13540379223003e211c77b964d1b92158200fc5bd00de0d342e4802709aa488c015901b0da6107410094fb08363c94052801d0122042c26a801f0072485c028402b80de0d3408585c900fa009c911802b0e6a02cc28b80391e024c9c0d296a7022a1a6457c8257018102ce5948c7f296a2e6a01cc5171ab100ae03785c900565bc41a6810b0aba22fa015c06f069a042c2e4807d004e488c01c9327016608742e888bf077249cc015873281674c9c9328d7303fa033439184d8807301bc1a6810b0b92488c059926503fa01bcad8807d0e4600e2059c5c901f201bc1a6810b00fa009c91181a5273a08740688807172a144c05940f980de0d3408585c900fa009c91180f9043a00e42e896472752064c2468a7b156252d454840f98b92009c26a9037237a01b2068c0510e6a07b408a8fbb1f6a3ecc72987191f7103060e189231ec6080c6ac84cf1ea902ce2e88d5880fb01bc1a681d10216009c26a922300fa02cc4f18913022a3c0409181251dee47b400c80a1012101f601385170369009e013807d0167170c05985c900de0d3418e922303a216f45018a4d0f1e293c16287de816701bc1a681030216170c2e4810f07de1e3c57d409b87ca41f2047d49b0c26409a03ec0270b9201bc1a6810b00fa170c1f7407d80de043c1a689eb03a214747c283e90b8627c2013c5bd004d014e13d81dc807322fc1dc826a805709842238250804f1724037834d2446009c01c808f0056069403e80530e6a174402881ed037608fc14d40538b1e014c5a681dc80fb00ac037834d00fa163c938407d80de0d3401581a5011e488c39a85d100a207b492b81ba80a305bc4ac8103127500ae028829f00fa023c01593270f46488c35d809a80fb00ac993808f00f901460159327011e03ec9118d2f0f4609ac028809b826e176a028cb5d00324cf2015c0fb00de00ac1dc96a7117e561c037802b07661904911814900a20dcc1b886250c4603c415e9503220e181c98e405180de00ac1dc80fb2d4e488c0a48d432b0e19041a6831d00a2170c9b4860901364e841e9811f016a106439385d081371cd449185d110ea47bc3938e451bc61b1c4a8893b01da2582015d587011e03ec059802b04d601b491a90370146006c116806f069a190407d802b0ba202cc04783bf06d60d9c05e807d2b6201b491a96f1014a006c20c8cdf160e026c9b481bd207a04dc852407d81f609aa015c06f244605e4911806f069a190404780b30182052403e80fb0056006401680f101f2337c91a94d912061744a7983b50ada350c9d09369039e182a060c0fb00a203040158019005a131c1168233246a248c2e880b70f46106431388270ada109443a93a12b3902ce037834d244602cc0bc8019246a46d2060d33d023e028403682bf0bb5014631280f12d460144a8140b380de0d344918e9d025a1f32047c06f069a488c22381fd273a07fc9d4801b014648d402c8193236900e6013864100de0d3418e92230072079cb188447273e07f460a939d03fe4ea400d802b005e06e4245836f014602cc05b9235023e10642838503097614e42f280590326123435080d1011e030495d89351266249437485690545034653a8a7707062a2a060c08f05563c9c55a93751589023e5468a9d29be2a7a02cc251011d00e6013864100de0d3491180c10072042c02c818f0352075ca81850701e203420ebc24d098e488c037817900de0d3408585030aa222fa0d4c18f244601bc1a6810b00b2098414f8d2e831f488c037834d0c82042c02c81a907720ecc13e8609031e131c0a58500831f075c45f818f0ac1075e08f88be8353488c037834d0c82042c02c82610352075c28185010c4a086a0ebc06f069a488c085825f03ae367c11a41d78c8216342c79223293a3c3c2b881d704a60efc481827907e9097e037834d24464e8c11ad277117d06a632092230351086e320922300de0d3406884c702f34cf492783be81a3540c7cc93a2817f163c9784059ad4e56c4020806d246a0694b7880a101a2006408f823504063c6c7a081311de500e6037834d021603dc01386410072)) (q (ReplayFast.packedGroup 6 0x1e2053c24d00ba496465b88c8810f00dc1a4827280b700dc1a480a680b300dc1a4805d00b1008601b834900ba008402cc1a510da481a010c037012600a41a4800f043a008470680591aa2157409b8d9a80b30b646d880050c12018482790d701fa095c0e28154804300dc0148349001e08740108059014e157492b8e171b3a34e46a9815f010d008601b83490042016616c800500c21fca010c425006e0d240538071006e016c014800f043a0d240028e670c12172c2a7855d1c5a37ac2c98e2b00b2030c0be88b905fa0082053c05d240d0166014800f1b46419c83496f1084641ba01bc029006e024c00791550ab21fc201bc1a525f500a601b85b90051012e49b891f12d626ec89a89c4806f00a401b82af0c8e0f4c42b82e0806f191c15792f08053001405785ca801f003c016801d055e00a41eb895d2086190c139400f80960abc01b80a5001d00de025803700b20174053834901ae0e540da852a81af012c02e80590dfa0abc007c00f082d012e025805901ae060c0c8856081af00dc02c82fd272a0abc10580d72692141206bc20b09e6012c9c285610346035c305420b8096105c7e680a5034701740d1856080b34e541578059082e106c05a85ab0b3e376202cc037069201640dac41504e5016602c84188097438499f804b00b30abc8e384f70b565052025c609036a12e402e80372112012c99f96f1272a01642cf939a836b0abc0da4205a5a6295a02cc2fd117d012e02e80370972124402580a7072a0164844801b05fa0becb788349040a095c8cc825700c21564384888113bd0816b78834900ba0b64464405980325662025c49100ba029c1ca804b0312024400c839c8097124402e80a7072a4cfc87082af040a012c02482d914a24bfc02c404b869201748708205014e1e4c018804b240d081600d8090806f081401b85ab267d00de99f90e1055e524427b8036840b4e54157820504164e14157805d0b9610641278f5884174e5415785bd230e106c27784e51ad508168e3859f0b563e545ef9491031a13dc09040c787d6071c0638177865a05da0dec3e7214d05de0bb8345025d05de2e4806f037a01740bb41bd80de08d40de8665025d06f6210831d037a08148e28723063a06f410295a10126108402e886b04660cfc28b81170ca60a1c18e91c52b42013c15880930416108402e939b200616349ff8b8907d2087a0dec31d10d6108402e8093008201b481b8e8310da069480d96f1014206f4583833f12a50816210805d01260c74143823f044a0b6c17186232bc6164410c8db1040a3712112c225084208ec11a805d063a21ac11987230b7a0a1c2868093073618d429d8005043237f4488908a84330f9410c423f8b7a024c18e886884770c7432c861f08420174435823301260a1c287811705b908d6210806f00ba08ea119c093067e2e12112c093044a08cc1a28bc28467172402e806e845b199c031422581260cfc1968b86809b0744026421b8cae385a0fbcdf1034a5a9c84882032225076628e940483af01bc43341d18cae007a074c77328790276a1e8a6280c7027468880630b92325204ec09d16b619340318c9511de509c0028d0705d2024c1a3961d2c3e12540df80e9182207443b987ab03ee075c56d85bf062e38820ebc9b5046e4c449c681df03660344b368d0f042a3ab465e41d180c6325489485bf1a1502760e8849309321934a1382e9013a1e940fb851f19b502763b786eb26c64adc68781e91821018e04e80631a2207640eb8b5b136a255466d41d780c63444210805d0cd2315a04ec0631a222994049832f1789018e2de85c31a0e2994685842103ae2f14196809d16b6017462b806319b502760f6809d038e1b120ebc5c31a0e299410d8b5b038e086c5ad85c31a0e342c0eb86ef0ee6207c65e41d781264adc60881f918ae075c66d421b8126170c6838421069202bc8c38247085e336a100c10328190766210952119b5018e532821b03b208040e28adb192a0fa42bf8cbd07de089467a85bd00c6342a112c52502a65484706421b8b920762100c3a5284e172464a89b5040229941f4821b288614341f4962a843716f48c38d0b178a15940f683270b0a1ddc364820c84032d6c0eb81d9874a509a0ebca6503ae172464a83e9020607620ebc093063e2f120e8c0051a0d073e17c80f1267906f620082de8377150c4fb41b794c6024c5e1832116b106d6248800f1595058e6708d0516c250245e440fd99c2147407e4081810251f206dcffb01963ff42fc82132986182a04ad489205901de02e82af068e192440a92da80eb0bac04a4073966e25340418a8880e301c43348071000a06d40388073036e036c332890880e706dc03b800500e201cc03a81bd05d20154049866510fe4fbc422805d2c3a12541a381632c3d06de0028071036e06fc03b80710cca58740de81bb108906f60388665000a23e20ddc1c700e2199440841b985ee4fb2074d17928ae12541a3961f271a03a47df86a3276106de17481b58cca23e20b1c07300ea12cc92887d1271a406206dd36321ea3b8203bc0710cca2272038c0db00e601dc03881b511da1fac44e88d5097e066c0b141b5800a036c0db81bb0cce036c039807700e222440da81b88377036c33388848373036c44441b78cce22320dace7507d641fa06dc1b7003e14a402e850d036a) (q (ReplayFast.packedGroup 6 0x54c706413b80ba00840bb8a210652281209ac05d00c6199c510410f8cce3142083c66500c503f65fa80ce818b11ec23583c92d7d00fe062823705620dd49dc96bb1ba60e9402e829f007e0e3421084ad04a616fc788924910be05e499380bb1b2659949b685cd035220fc66b88bf10f2112421f909d0a9a035c23d84ab0e7e1cc4133804b99ae366c707804b04b6097485c40d78f4212ac3a286710526096c12e90ba818b0ac41ba96bb02e640ca059c0051bd101263a38048815b10a40094071aca62972035c66700b500de0298a3e8057420c0354013802600dc02e802b0b7a035a01bc0fd006e004c062801f00de1494056802b0ba24aec378875100e231fc6b3898c806f004c062801f0a4a02b401b802b03f216f405940378026031400f85d100de149405680fd00562fb44b48be71ace043c3a9803726b5031603880c4806f004c0e38036818b041c01580c4820f00ac0388ca081fb00ac0388b28806f16ec083402b8026170c0838565005631e4031899302ca3212015c107005601742b28667183e0174612805b02ca25ba015c1070aca00dc015810f020e071c0098037003e041c29280ad00de043c009943d04121dd43bb87510de64eb495b8b9503f22f9a01bc1072d5600dc33380fd021e05dca1e87770de60b4407f896e81fb04d4b554037ad56041c01b80fd020e043ca1e87770de60b4407f8992826b00dc08340fd82ee043a06bcca1018b199c61440718b7a004a015c013003e14940568013003e143402e8b1f1c822c82009c005020e004c1748005002600ac0834013818a035ca7194572822031406b94e322f2084c0f48ca3021e515c1c58021165a0adc457800500e2041ca0a81c70026385206bcca701ae251c59640d7800a041c08781c7173a0aa406b8ca70c6e03146498c83097e3fb406585411946159ca5840d7994e16c455d8005020e01745968b9d0552043c19e8e7f0dde1dcc3f988fa818b03140028021165a024c5f78c93190658343f9919e819b191c78640c5800a20a201fc38b007d030e13a8e3c816329cc0e28d1a815f0eb406683a707524132053c66714a9016602c89e481234eec796801b012205ba043ccff04da296c0bb8087003e14a40568cd3015e029c5a5850d135a500465940af814e2d2c04382a905562eec0fc8c08814f0504043c0cb0cca33fa03cc27f054901de2e4802080b7016c50e80a700f2001461d8077187a172461080af0a4a19040a9808700422e0c0f693a5037e02c4061802f079a07f44ee8dc481630084a4e8f1905c2215c14d821d209e064a043c0790b9202bc43581530a4a28746108005187601dc61e80a70aca2c3c0e380b1010e031421288eb09d503160028db302c223ac6a94087800a030c38083cd010d030e20c933f2ae2375405a860b06321582058c0051b7205844758d58815f28742e48c21000a30ec03b8c3d014e01e461b951f0c720ff40578b0f038e02c406194fb083620143808086818707dc0a9821a81630834b6687790d8502be61e81ab07322e0c434813a80f301e4053c177143901e60028c3b154e01e458781c900ee30f450e8ffb0eee1bcc47582d0810f27746d84079800a2a9c61d8077187a28740bb8079004251fc5c14079a9e2172462040778b7a016e2698c4080b3070457540538cca0b2a014c029143619a40498665005219443168c65000a317c32680788053016c332805900ee4d8414f8029048240c42418391034202e42588547006b00d47884029a6c20014049834702ea058401484b9096205ec2ae92f48053001404981750e025b0414f8053037e4d84788808725ea0e4c1c880a71fe23c4414f800523de4eec05280f92ae616fc2d286950052041a053d26104964d52043c29f26c2217c27e8b5680ef01640308005012601dc31840599c42024c02c86650ca218bc3158bf516a206bc0e38a5e80b30014332805919f5016e049805b010e286c32840878cd2016c332864d000a317c316864f18ca01e603c9423289206ba03cc5bf0041016e15b945722f20e2c33280791c42192402d919280f3024c3288629056e3c1ca2b9179071607a40388079063501c6038934c80f35044a2b407184ee46bc2d3829f25ea3c44937817f2591016ea08831b0b7e4d3202cc62f0395012e0388ace809301c4348402b804200ac3328b2f006f071c087402b8042024c3328b2f190a464c10087a5035d00a6010809300521e943328b2f232606ba014c76f03b64d8c7398103190100860148349004100a601085c30b7a06c2010c00f00ba538c19b800f8042156401b802b05b2016401083490052003c00285cb0c8e14ac6d5806125d243fc2a6855b27ea0f7401883870092012c12b829904aa181c02d86210b4238c481782fd0161016e038930d0c8e164c15795190b6e427470882fb1486382c062817c809700ac01b8349000a172c974805d009615cc4fd8450809701c40078029006e0d2402c802b05b2017403080210ab64c342a6838702e200142e586470b26557c1579103045e016cabf955d09ba349402595a90336290c32f8c6a80b70bec9f68a43066230640e281348057003c0148059006e00842ac808706920abc295855b00561674a8c88088057003c010803700b615341a4852b27ea021c15794c10ab6001402c855900ba182c15c80a703a600ac0189525113e) (ReplayFast.packedGroup 6 0x1d2c0078ce3137a52ec02940558cca003c67189bd030e43a45e5405390a2008a007c00f01260ba2007c2e9001e193495880290f4a1dbc03081bf001e3a445f1400f82ea00a43d286eb0ede06fc9b1800f00a6199467680552231014e029829f0199003e0df8053053e003c066d61f006a5992007c0290f4a1dbc00781db020639ca007c0290f4a003c00995df07d61bac3b780550b7e44a45fb92b71665003e01487a50dd610840078175037e033402a95df037a4adc5f940cd80521e94aef83e90ede4d8c65595de80a71994029812505d200a43d2876f0afe04bc066961d092a06fc98881df271a44a40d980d10b7e347a097c57f03ba0182029c12505d200a43d2876f0afe4d8c0df961d00a5049609781250392255a092c125284904be09282e900521e94375876f012619342c186150592508a092c0cd05d200a43d2876f0cd216fc33285ac8227148c6c4410f90322532077c3e5002503562878012808703540218c131a3626ec67081050046051425f8125021e197c79340d581aa008c5b08a6702ee15dc62e805d0086304c68d89bb028a148c0778bc90c6e0e0c156964f0e061be43fc82f10196044c670840f0a0614e48d240efac3e0d1cb0e92511e0a360206acb6114ce05dc0218c130aee3174a9480d51792587c1a384951376008c0a292512052536c8d88d8081ab010c60982ad1a360e0ca948cf9004648444dd405f85ca05dc11e80ca8087017c0218b61137603542bb8c5d15be330c0778bc910061bbc36d812f050628c4070412f80862d844dd80ff15be15dc62e8cc3010603540778bc910061bc43558167032a1ba437a82a91a3618dc09783bf06f20bc4098816281df03bc0f49457056e0e2c32493ed1f7903562bb8c5d19f203540f48bc92a5233849bc89ba81ab010c5b08cf92a5220ac3af874d275a3382021c05f13762b7c66180750106010c004810119c1010e56f89bb1986020c03a82b125d239b45b88dd701aa010c09d8de908c6053405a813481ab0ac45b885cd25d2375c73680751bd2042480180e72732053409d91b3051a48d405d80d5084211543cc822b02623ba476f80c51dd9053623185e12c460ecc3d3413b88a2172c2598138826b32dc9cc412582ee299a02fcce11a36199c62e803525ea0e2c02f8bc8806b15442ae803480bf346c3338c5d053e017c11380f9007e3fc202fc66718ba0a7c68b8c2b1c3e04945b0805d14ce16fc02f80ca824b0b944dd810105860c8c08583531ed5043e08296d68137004c04d81d90e9e18547b8409780ba0ac4ad0809727fd041e8a591450a5e408a07ec21d08ae004a043c107021e03f45888077170a287c2de808703da06b40f940fd824a03f42de810e824b170c08740cd80420332087d689189903f607e8a1e820f05dc50f40fd988e016c043856502ee040c29640ed8452066201ec03d158d033600280cc81d7400400940cd85d24c7c06682e9002601840df8665179626f46718cc5064a146c39240cd80ba0ba4a32409d80164152047c79f04d1018e3808124808f00841cc402787d2004a011c027002617240114027804e008e0119426804f008c99c80470216009c07f80630842008c033851d1871019e6ac8041246a01b481b87bf0032085a031c027008e008c286806300ce066c02d8a21026a170c62840678a1a009c023891b134204d407e40638046011c03785250216009c04e865708423c84875855f1a9a1a2403387bd01d5009e0118047162625140cd806f000a2d4c59e840707d21474a4340238046041c0314023811e008c009801f0a4a0d2c04980470216101c013409d81fe040c4d040279a9a009c741929501d5018e53180051a0a011c5ac808f0126018c60789b301fe0aac66c82c11975018e03189b3008e2d64047945702860e2c049800525ea34145318195038e1c42031c9b3008e2d64047809315b20334065809d03d245e4686821300c6298c53081c30f0e1bb4a8d409d981e02740028d04813b03340658ad9008e2d64047809303924adc37787730139033656c804716b2023c049814d00c6303c0028d05019a03b4686408f800a04ec08781071a0a043c66c810f136604145e18047036e58bc37786f10ee61d440478cba827b0faca1a90268277011c087810716b1043e023801f0a1a1494087894515ea2cf45a484071ace04540378f9e821f007c292804900261434023810f176e26ac66882a900de170c9b983e919e1043e087801f0092004c2868047296a170c5e08a05026b071c0eb410f803e143402389a1175a101c037811510061bc433a813c81fb170c4d840498a52007a023c0470b92043a023c10714c626cc0028d05021e03f40238ad9050a0a2c65d808314c60714472842119b20fac08088fb0f020a743ba86130d5652040b3847b032e0124255404781fa0a0c083810f045a31542df80cb0966182c2f58a63000a34140238cba81fb041c1168c5514c60014682810f026a32ec259829f1e2216fc2f580cb008f011c6868b750f36024407e8bc2808f16fc06584b31e2217ac53187d119b20d1c1f58047178504d608389b3000a34140878ad914c607142df8cbb19b2032c04183eb1d4d043e02e942700ba0014031810f026a04ec02e802100260014116897700b62e1c1f4851d020258ac3a787530ee61a6ca6b813d1552045462283ef0a4a)))) (q (q (ReplayFast.packedGroup 6 0x37b205dc035284502e6a4b820b0fbd020600795e680ff05540ba83830275018e3338aaa80ab0f9c009404b8102009401181c100fe4ac402a806325e61dd42b394810ea25704025815d28990206040805580aa004c1f492b081034ac401180630102508c0818099a8965704046c5870ea61854a2e408180aa15fc01085cb0bf211442b98ffd2c8e1424a16406380aa15fc040806303ae03e404694230042061413982710bf23bf42b982210bb102060df806303ae0204a11808d838e0812040c023256212fc02a801307d20094a3580fb05c240cc15981c100fe0204aca4055a5620154011808d01230404a26408da56212fc958829d038102267fd80ca80c707141024055837e08140e3942300464ac425f80550eea1d440e0902701f654fa02ad2b103822d3c2df80ca809712fc6b8403f838e0332007c035000a010c0118055011a222c2df85eb007e084c1138089004a38540df8257001e40cc5ba8682807f0154031808d0b7e222c2598421000a010c01f82372776094c12880a501764c9c999809106ea2a944db9411005a1f842318b750b9a22fc0d48cd70a9a2da484e804b03b2031433380d6811b01540318005039602249dd926f011a0246312861f0562063a046c37522624dac2e5408980aa018c60380050086084c1138367004a237ca3d872e80c701540028043006a02d469a8213044e0d9c03184b303960094424876d0f0601fc7594063804a010c30585eb0d5e1cbc2df81ca80ab008c002803f006a015405a8397031a06240c8806306660d440448561011a274c04881070fc256fc2258fde8123008c021800f801e074a046c00508ca118c3808a0081130014259855903960fbc8a496a70112042c449406380aa0e5c1508035033a52e202ac2a10046301c0028043006a0e846d482b70172018c01085bf019602342b286b9044e33cc20f8ff70fc2179c0df853d0286116402a81c30a6e4eac3af408d806a00140118043004a513495881c1020205a2031c023000a010c01a808d001e508a01fc035263200fa007c02500c6003c0e38673005606ec0b4408d800a1ae49d18a0080c70094a2692b1137e070201fc55d0aa2156c07a860a806b00cc009829f006a036497a4035800a00cc1f781cb00ba004c14f80350c1600fc7db82530b964c9c9d185a524d2285c34a403f853e182c2f58033000a010c109872f004a17e42e54035a6c212c425c817b053e12e49dd84b1006a090440e9030806b069c019c035004a00cc01f8221011a02440318227000a010c2df80cb0aca0a7c04c810f06f2060c1e1831d111619cc0a681930bd619da04cc0050086024401a8025007e00cc110808d016a16fc065856526c20a7c04584b3111613f411185eb0bbe0efc50992a70ac2148c22481c30132095c34182e1054e442c2c08d8719ae080c0154099849604e2048c035004a00cc01f8221011a02d49b0829f0966222c27e87d1077e05ec1a9408da6c22bba031c393068e090201fc29f277600ce01a8025013200cc0bc8063007e0242031c29f04a60234128800500c5026605180a1006a0094113814f01320e8c3e54099806a00940a785bf269a12dc0498227053e182c002804326c213f450b810b01824c9c04c40c181ba092c13080c10ce60fac015414f806a009411384b7014a053c3e88091868e48f201ac29f111616fc2e6829f0bd6043c1408035078625946c9820d07160242106c00500860d4c1d182b1007e084c70a81bf05c21a0cac3410f806a4bd2012c025250d003e007810e80bf003c02f4043801e010a058c00f016101ce007807281b7003c06d420b801e243203fc00f00fd081e0078d7c8377003c0dd4039801e00e2060c00f018107e600782068197003c06541f7801e3e920f9c00f1bc9077e00789ce83b7003c87b41d9801e41b20ebc00f29cd073600781cc83ab003c83841d3801e5a1a0e5c00f0fe5070e00789b88383003ca1f41bd801e497a0dbc00f16f906d60078b1a8367003ca6a41b1801e210a0d7c00f11a106ae0078cd48347003c5de4199801e2f820cbc00f1959064e0078ba6830f003c65a417f801e30ca0bec00f123d05d60078bb282e7003c5664171801e2ab20b7c00f15d105960078c6a82c7003c6674161801e340a0afc00f17a905560078cee829b003c5fc413b801e300a09ac00f16d904be0078a96824b003c4bf4113801e25aa084c00f139103fe0078ad281a3003c54440cd801e28a2032c00f12c500ae0078a52804b009414f80650056222c2df8d9301210196007802500ba252c0158c1b0046271403780ff028a575489d96d68057003c015894b199629bc0688005008500ae00780250056075402181bf0046332c67584bf00ca0a72015c005001e008c02e903319d612fc66580fb00860fac813874f0ee600aa012c023001e04244a58ae5000a010c0e480cd1836009495b86e92416271469181452516197c3d98532804b003c0128109800a003c5378177019a306c5728d2300862fd40658ffb0eda1bd43fc8bd101db587424a961f0b6a0422066c005019a003c665804319d60fac57289c5010601d453781c505620194118800925d20b641fb8e98819b001400780cd0086252c66580d1801e33ac39480c6819b003c5374061856e189a02ac40d0225014e05b80ec80531b7c059400f800a199402a80290f4a) (q (ReplayFast.packedGroup 6 0x68c4078ffa80cb00d401f80cb000a010c019806500e203fc7fd87750ea2008cae083eb030d019601980230097144c48e8ee2807f001402180cb0aca05842898e4102c500a60078033001e0d1c02e85bf0196022c01a8015000a008c02184bf0aca02ac22e876d029a213c0c94025897a18d4337400f80ca01f4025805b02ca4f1c00781990052075425e8635000a010c03f87490ea61bfcafb86f30aca159c06580251ffa084c858803f036d01fe014888303a900fe0028043001e066402593c7012600fc95b400f80b6003c00a8087097a05c402593c700fa001402181c9036a512c04684d080fb019402d800500860fac0bf4065a562019402594230096001401b802910c60752032d2b1001e012c05d93f1055605ac01493e903a9014e6e780dc8097012c00792b10382014c33393f100ca00940028043038200a454381d480cb0014021802900460194a2685bf08a205140de880080a7012c95881c1000a010c01481d5001e05940cc8053004a008c032944d0b7e11440a281db1001014e0028043004614ec33c404b840a012c002804300d6014c0b88125038a00a40ea84bd00fa04040e6407d840a0014021804b00d6014c0bf8171024a0fac01481d500fe12f40e2808300fa02cc06582132912420a03fc4bd038a020c1f5819900fe009403e80cb0aca545c720407f842a025203ec4510b7e1164a09807c80a7199c025c20502de04240b1808302aa05941448005008602c40ec87db290a1b643098565005207543a684cd019616fc06a403b9bea00e66f781791be1003e01180390286014c012800f000a010c01d93b9042607042b3937700961e2c0d98c00807700e40a180050086014c012803b005206cc95881c1204e483425a403b836a199c01d4039801e0dcc1098371054e39ac002804300a600942b3804b007206cc0e0845b27cd014e007800501021ff4af285fb00a61c0423140538bf6089c12885af0542582200ac029000a010c0298015058600cc01180910326065c05c84bf0dde1ba43b9967d00fe032a048c033000a010c0488173018e48fa048c0330086072404882a902ea0fac04c40918086072401982c301220b3c9e681f70dde1bc436d86ab01c2059c1418195230902461f582cf28961bc43a8813c80af036c2b3802480a7192415b802903d2515c0c0838b03720c6c08d811d02a100ee01d8154802b024400a8bf50051005604882b10052017400a85c500a616d48f293cb02a1014e15890331b564202014c04b02f5005604882b100ae017402985c5002a17ac01480cf1115005604882b100a6017402b80430186034430584ad095e12dc107801501c9034604882b100a6017402b8029019f148c259814b238a4d042b040c38122032c06780d10c0e030a068c02b02ea376c0b940c38122032c02e80570aca033c04580ab0eda1dd43db87510066008c29184b309fa570407a83bf027e0762055d49b0b0658a40e286728123034463093d3284600140198023292e0614ae0874f0ee61b6c39c847728ce128c22d8183004901fe2df85b9008600dc013858880fb016c0ed80ef09990196065802303824ac425f85650122117202bcdd30361013605a80a50156125a001c05d0886000c0a5805d081e13cc27c84fb0a9215441e183bf117e0b54724860b0c4e53cc02b4049804e1d6a01dc135020a0422019c0330ab600ea019c07d009a012403280fb142e587c1df803300fe40cc9dc8249005100ce03e804d0092285c032803b0a4606ac286803301f6587c0ba8155279a008c29d906502b21d6203ec04d0092019407d8a172c3e05d401d852303560454019815514e211540898d78807700cc0268049142e03ec01d807d2da20ed41718f05052901f601d8033009a012407d8a172c3e063408f82b505ba0ed4b68403b80660134024806501f6285cb0f8175005601f40cf80c3007604e403f8157039e4cf48b782e101e6520c065939d03da370a0abd50b0d424c941704139807601f407d804d0092019450b819f034200ccb0f9033273214f40a48503081643b421d840d087a065c2318138807701f407d804d0092019450b819f01860ee40d080332c3e05d40aa802b035600ec08a815700fe40cc195853d0b7e032c0f68d6482af3fac089c53b0045030eb0f8175005605dc16e805f2b420b8c15a815700fe3c14090913f05223f5203ec0332da20132019c04d0092019407d8a172c3e05d401581af0aa2153403e83bf000a00cc0a5804302e634bc10381ab2c9a071408a88bf2646394203ec04d0092154407d8a17032201f4b0f80490066222c06183a3005240ca03ed61f22ae0eccad04065809a012450b807d009a012407d961f020205f40848065254618dc0d48113055a001402181c50b7e032c0f88022835303ec819804d005201f602680490069013602e8a17003e156c02e804d00ba00140ee807d142e007c292806f035206ecb5386571b5906ee1e1834b007506a602e806f142e01f40ee81d1207204a47d341a78cce270a0c4c667010d061600281d30085060e02180d12af600dc06d417b800a010a009c431002505e6211801282d3109c009415d8a3a004a0a7c4250025043e28b8012820f0ff4009404d809a00d207cc1770ff103760bb8b6a81b305dc9d340d782ee0842066c3d110ad014e0518052818b05dc6fb40c182ee) (ReplayFast.packedGroup 6 0x24058860501f103ee0258897002a02fc0b68015000a002405881ee81b7036c0ff40f981920032079c09900e100760048609001a032406996a900d2452400e81790c39023e15b808e819303e407980c91be103e66fb80ad1bdd03ce0b48df6819b37c40a78dee814b00cc8868084805f1304017409f813e45cc8bd817922d5027e04f9171029e45a204fc0ad02d24592017c0a5005e003c20c800509720fbc07e4049813e01243d1407b818e009c066401f803e01ea02cc01f00b1000e10d800281db007c37e40e9803e4222073c01f29dd0396293800281c7007c4ed40e1803e1e7a06dc8d900050356132800281a3007c4be40cf803e1eba066c01f17b9032e00f8b78818f007c2b540c3803e4032060c01f2a0102fe00f9212817b007c5c640bb803e3e8205cc86b000502ce00f90e481634d4c00140ab803e20ba054c5290005029e2928002813b1954001409b8c86000a04cc63f0005025e00f8c5a812b007c4bd405b803e016a048c01f12f1023e00f839e811b007c1cd408b803e2c5a044c01f13c9021e00f8b14810b007c58e4083803e289a040c01f18b101fe00f8a8e80fb007c5c44077803e0d3a03ac01f144901ce32b800280e31964001406b803e29e2032c01f1721018e00f8b0080bf199c025405d800e2562009c15d004e004a019c01f0065015e00a806e80ab007c031400d802a01bc6fa801500de015482d800d22b604c409b8fdb1eda039cb1f400d88aa000c00a806f264e3b1c02a905b10da56c491a81a500da5a9c7b691470032425405180a1222e04dc923808522b6149c73192eb024219fc1728643229e457426a84e70e424a441e3848908120a3c2c9800d0001015600190370a52000c435801500de456c46c80551eda58cc7ed81311bea4b4482d4055826e04b482d8df522de3f6a023c0470029013e00f8011004205741f7879f22d5012e0028a69009e012c4fc404f803e0014534804f148e00940048055002200843cf8a5507de05748b5404f8006291c292852914be295407788830e9e1dcc02785c314d1013e0018b4f0b7a29b2025c01f00060b0c90985c9148e295402a809a8087057470240338cce548a011c01f0311001e0198a550006001c0198bb500462d1c2e185bd0086338a011c003004613540d68014800f007c02d80a7003e016c0cd801f000617242e180250126008c02d803f03d600cc5a381c71ce6043c003403f803e00fc02d404982d2209a01fc66719c5008e011801f0006016c33385c319c5008e00f805b014e00fc00f8003002a0d2402d80230cce007c001805b176a17242de801119d220f4602403f800600fc0198b4714aa47bc0e382d10b7a1bbc0748ce8807f007c001805b063a024c00a886b007d010e1048ce8807f2eac18f8b3a8067007c035402bab62038c03692351ece3db4052801d02f210647b4401f8012000c00f8657000600ac085803f003e00cc03780431ece353480d80e31ed205e47b640438056042c019806f2b62353201fc0030a4a007a01bc1030402001a010c05d00220e6a00ac0030b920054015802500420044005879f02ee15ac0028bdd004e1c8c6f740158056005201acdfd1bfe053c702402b8282000a00ac003004a00541cd85c90021005600a802580ee000a00ac003004221ac00a82dd0d3a009200ac00310d658cc00a85290016156c13440258f624c940954015802a09bc96881330139008600185c9000616f4001800b004201748e2886b004a15ac3cf8be502ee37c4a7d8def004e170c5ee4025800601740058021238a0e6c435802505be0ad409187b0804b000c012805d001600848e2839b10d658cc060855b011d00966728002802b045c89f400baa82000c020802100ba00441cd8047034a21b491a806d206e5a9c3208019014602841ce82e10c4a095cb2e80151d0a3abc496800b02ba195c83140158ad6259c54d81010919004600185bd00060ac400a865705b65684027865300ba0084012802b0c4e465408891f5002100ae310939a804b000c158865705b6568402786530b1a4e6a00ac2b100ba008455c8003006a009432a80470b860ac405e85bd2b9200ac00a80370a06153c07e4037800616f402e802108324e1499f80a5033a182a01ac003004a195402382b1017a16f402e802120662a8c281933f076100ae15880cd017e40ca012c015004a07d2014c0030b7a4d4c20e40258042025a00ac86d034a40ca007c5bd000500262e480038006042c00780330006001401a803703ba00540fc820700e600240f94015a4f2351a004c005008605dc007803305a21bbc3b9943d019616fc02440038012003c01a801500ba148c25980051cda0ad41578f1900061584a85819f023d0056004800f0066017400a8025004616fc02f803f009601c2012c009002a0014021800f00ba12cc0198035005204bc0af8e190346077c736937b054e1d3c3a487730db6015c0124029801e00d400280ec802b003c0028035002a03b40ba40158056003c02e85bf00bd0026007805d006a0c741a3802902aa05cc0158175000a00cc02181c5002a06ac08a806502761adc03a820700124dbc7284065800a010c7fc86f70b7e1dbc0444015800a010c0ba800f006a05cc0aa80150b7e04ec0658ffb015203e2014c029001e01742df80050086003c0198347006a032c032812f1c32))) (q (ReplayFast.packedGroup 6 0x9c003810502ba0072006c013001a003c0d340038026006c01f801300060002009c0090026003c02d8027001a000403a80310129004e006800f01010036009805b001a00040028091020a042c00b8009002a019a00ec0151f09004e0028013001a006e33389bc800705740014013800e000400b8002801b004c02d86670026003200bc00902b9004e0008009004e05749294001800a004ca3480008027003c0048013168e2d9c013856502ba38fc5a3962b129d004e33380018012000400280868003003c04580850aca022402d8027002e03442c487770d921dd4396876d0ef215fc0ee86330002165c2cc83fb03ce057400980d709460a0c00a90a51d06012200bc005010e016c00a8009004e05740a983ef1c19003600389a88007066c0014001801217ac2c9803300020034002805d002a005c07b80230042009c0ae8e0d243208e2006c001002a00cc2f685eb0036002400e801f005200140064029802200840708e0502ba280a006c01d003606fc00080330bda17ac0148a09001a0b5a014c5eb0bda00cc000801b0012007400f808d0b2617ac50482d701c249b46ff81fd0081007e0df801500162824002929505ae182c0068389011a038404f401d8012000400e80050012006c0008015006617b42c9801f017a2f1c0e3894b002200845bd8bb106fa010a00fc009003606fc00080150066164c2f5801f00fa008c16b926d001a07f40468b770095008e03e801100422ddc0218bae803f002400d81bf0002007c00a8033038a071c01182d70022008454980432b7601fa011c5930bd649b400681fd011a008c052804a8047011c78c949d05c2017442b80270219006e00d80090002164c9ce801f002a0694011804700220084a4e800515ba043403d80348047000400b401b8002002400d801d8016005a00dc01f002a00142c98db9008a36cc0fe802d029e006c7758db08003007401d8001001200140ae80390bd6164c017802503ba008c00a8045005200acb498daf1d82182c33085571b7500e6012804d007a00e2026c9ef158d00060048000805f1b1c15b804e800317ac01d8023003a00542c9804d056e013c0008595005e3732027c01f01be410c30580c30831013600e803b0cba164c36385eb004600540008e050b2a00a46e64039804a27aa00ec5eb0076008c00480150b26007426a804f083a390c026402380124a54b53860a803b007401180090b2600ec2f585e3220e3d6c93693510bca00540328153017600e200ec03b00120054011818b02a6007401cc65d0cce00e2027c107021e385a025cdff008316546e1403b8bda010401d40459b4e16546d9404180120014012894b0cce025c02d802702ba5294913403b8cce020a019c6670066002400a800500b6002c1728021002200ec071804e8077016c172859303da00e403d815d1c1a00ec6e640398086016a01bc15d002a3812019c0090cce00e42f6894b0bd6001404380ab05ca18cc2c9808900b20364035926d006e07f4046803300c6037400a86fb21b61dfcb6681691b864a5486c403ba45a07f201cc2c305ca005a01bd5e51eb6089c00680cf0c42188c30d8119031d003690195e51eb6089c07386232d75000e00680368003000c0004031801a078a017c15b000100b69cf800080570c04000402985f6000200fc09d0001007617e800080330094010401780ee000200ac0730001003618e8001801a024c00080a90172003c00a8017003a007a00bc0b9000202a4007841d0836390c00b83090031007e2ac803a803b00040548070802f003405c80010152003c04d841d002e1a3200cc00d0136006403080b9016a03b40f2831080330034000825909ce17d200bc2b7001a02dc07680d4802b003404d806d246a028c050801b003207ec0909403011e0c42006c0090002029c00b800101ca015c0068149001e001400a8b810246590407893a30c12225c1b8801e801b00540378001002e003c00684ef0039003600b800101ca003400283ef0071007e0708dec803b106c20e802d016a049a00bc00f002a01bc00b80b9000202a400e8805083a033c6f6401d8002005400e91ef002e02e4054801f1fae44e406080e90252415a00fc735020e008a00ec0150002042c054802b002a042c00b8f65018203a47ef4017802a000408580a9002e015c6a6802b0001005e8f7805106fe007c080805a80030024000805701e602c47928005252a0fbc025400181e600540378005001a00240348015003a005c01480550001005e99580172462367c022802f006100a6058909702d202b484894fb211d007600a806f001203cc03c80b1252a0034020801d01a65aa40b480ad0051010600a800500824cac022802f03c10106020825680f303cc0588069001a3c940258071800a0fba034c0b101910196a36811d094d012e0668df6800300240588015017e012c000807101320072025c00100961824006404b816203cc0008015017e02b40b480c901a65aa4014c06907fe450a000c0f3001200540008b67016201c404d80788003012c00a80bf0002019405b80a3002a02fc0258005001200a4038809b03fa48b400d8069019a0312032c0db0096005405f8001800207b407c8015017e012c002800901624a54038809b177e2bfc5e58065020e071c305814701ea4244059968d015d03e600a80bf01f6) (q (ReplayFast.packedGroup 2 0xc003800500be00040088025018e199c6718bb5180a03ac0294007800200440058025000a0fbc003807b02ba00547064007800200640058036800700040128011019600640058003000a33741f78ee51bf9000e00080250022032c00c800b000a0fbc6fe80ef12d90006002800307de0004085800d000e) (ReplayFast.packedGroup 0 0x90002001c02d4001801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38664 : (runProg 6 (evenMask 217) (s38664,get4 s38664 0) p38664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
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
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h4 h12 h64 h76 h84 h94 h110 h112 h116 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u46 := (R u110 Z2348 110)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u109 := (R u126 (R u112 (R u110 Z2377 110) 112) 126)
  have u106 := (R u126 (R u112 (R u110 Z2386 110) 112) 126)
  have u102 := (R u126 (R u112 (R u110 Z2388 110) 112) 126)
  have u78 := (R u126 (R u112 (R u110 Z2390 110) 112) 126)
  have good : Claims4 f s38664 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4154 u84 84),Z7299,(R u1 Z3 1)⟩,⟨Z969,(R (R Z5091 u84 84) u102 102),Z969,Z969⟩,⟨Z1782,(R Z5546 u106 106),Z1782,Z1782⟩,⟨(R u120 Z2858 120),(R Z6850 u4 4),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z247,(R Z4420 u127 127),Z7508,Z247⟩,⟨(R u71 Z1175 71),(R Z5200 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1987 7),(R Z5668 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3376,Z6935,Z3376,Z3376⟩⟩,⟨⟨(R u12 Z453 12),Z4704,Z7656,(R u12 Z453 12)⟩,⟨Z1375,Z5327,Z1375,Z1375⟩,⟨Z2236,Z5812,Z2236,Z2236⟩,⟨Z3591,Z7049,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4990 u78 78) u127 127),Z7802,(R u71 Z736 71)⟩,⟨Z1564,(R Z5432 u102 102),Z1564,Z1564⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6769 u4 4),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3792,Z7146,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4240,Z7353,(R u65 Z26 65)⟩,⟨Z1053,(R (R Z5119 u84 84) u109 109),Z1053,Z1053⟩,⟨Z1818,(R Z5588 u106 106),Z1818,Z1818⟩,⟨(R u121 Z2961 121),(R Z6871 u4 4),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4474 u106 106),Z7535,(R u71 Z320 71)⟩,⟨(R u120 Z1224 120),Z5233,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u71 Z2023 71),(R Z5701 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3447,Z6958,Z3447,Z3447⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R Z4920 u78 78) u84 84) u127 127),Z7700,(R Z541 u76 76)⟩,⟨Z1396,(R Z5353 u106 106),Z1396,Z1396⟩,⟨(R u12 Z2262 12),(R Z5868 u127 127),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3645,Z7072,Z3645,Z3645⟩⟩,⟨⟨(R u112 Z804 112),(R (R (R Z5013 u78 78) u106 106) u109 109),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R Z1604 u127 127),(R (R Z5454 u102 102) u106 106),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u116 Z2643 116),(R Z6788 u4 4),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3854,Z7196,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4307,Z7413,(R u65 Z62 65)⟩,⟨(R Z1097 u30 30),(R (R Z5142 u84 84) u102 102),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1853,(R Z5615 u106 106),Z1853,Z1853⟩,⟨(R u121 Z3047 121),Z6893,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4547 u102 102),Z7584,(R u7 Z338 7)⟩,⟨Z1282,(R (R Z5267 u102 102) u127 127),Z1282,Z1282⟩,⟨(R u57 Z2093 57),(R Z5739 u102 102),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3506,Z6993,Z3506,Z3506⟩⟩,⟨⟨(R u12 (R Z572 u4 4) 12),(R (R Z4941 u78 78) u102 102),Z7740,(R u12 (R Z572 u4 4) 12)⟩,⟨Z1412,(R Z5377 u106 106),Z1412,Z1412⟩,⟨(R Z2425 u48 48),(R Z6731 u4 4),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3691,Z7091,Z3691,Z3691⟩⟩,⟨⟨Z868,(R Z5049 u78 78),Z868,Z868⟩,⟨(R Z1657 u128 128),(R Z5482 u109 109),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2700 116),(R Z6808 u4 4),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨(R (R Z4052 u78 78) u84 84),Z7229,(R (R Z4052 u78 78) u84 84),(R (R Z4052 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4356,Z7455,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5168 u84 84) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1897,Z5643,Z1897,Z1897⟩,⟨Z3231,Z6913,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z389 1),(R Z4628 u109 109),Z7606,(R u1 Z389 1)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5302 u127 127),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2210,(R Z5777 u106 106),Z2210,Z2210⟩,⟨Z3545,Z7016,Z3545,Z3545⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4962 u78 78),Z7763,(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5406,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R u112 Z2505 112) u128 128),(R Z6749 u4 4),(R (R u112 Z2505 112) u128 128),(R (R u112 Z2505 112) u128 128)⟩,⟨Z3738,Z7123,Z3738,Z3738⟩⟩,⟨⟨(R Z914 u84 84),(R (R Z5072 u84 84) u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1712,Z5519,Z1712,Z1712⟩,⟨Z2764,(R Z6829 u4 4),Z2764,Z2764⟩,⟨(R Z4100 u78 78),Z7257,(R Z4100 u78 78),(R Z4100 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4182 u84 84),Z7303,(R u1 Z12 1)⟩,⟨Z981,(R Z5098 u84 84),Z981,Z981⟩,⟨Z1791,Z5554,Z1791,Z1791⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6857 u4 4),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z270,(R Z4431 u106 106),Z7516,Z270⟩,⟨Z1193,Z5206,Z1193,Z1193⟩,⟨(R u7 Z1995 7),Z5675,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3384,Z6939,Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z488 u76 76) u78 78) u106 106),(R Z4719 u127 127),Z7673,(R (R (R Z488 u76 76) u78 78) u106 106)⟩,⟨Z1381,(R Z5339 u127 127),Z1381,Z1381⟩,⟨Z2240,(R Z5830 u109 109),Z2240,Z2240⟩,⟨Z3608,Z7058,Z3608,Z3608⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4994 u78 78) u109 109),Z7820,(R u71 Z745 71)⟩,⟨Z1579,Z5437,Z1579,Z1579⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6774 u4 4),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3806,Z7152,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4254,Z7359,(R u65 Z30 65)⟩,⟨Z1064,(R Z5125 u84 84),Z1064,Z1064⟩,⟨Z1829,Z5593,Z1829,Z1829⟩,⟨Z3018,(R Z6877 u4 4),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z325 71),Z4492,Z7545,(R u71 Z325 71)⟩,⟨(R u57 Z1239 57),(R Z5239 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2054 u48 48) u56 56),(R (R Z5712 u102 102) u106 106),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨Z3455,Z6965,Z3455,Z3455⟩⟩,⟨⟨(R u12 Z547 12),(R Z4925 u78 78),Z7712,(R u12 Z547 12)⟩,⟨(R u12 Z1400 12),Z5358,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u112 Z2285 112),(R Z6716 u4 4),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3653,Z7076,Z3653,Z3653⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5020 u78 78) u106 106) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1612,(R (R Z5463 u102 102) u127 127),Z1612,Z1612⟩,⟨(R u116 Z2647 116),(R Z6794 u4 4),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3861,Z7206,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4316,Z7435,(R u65 Z66 65)⟩,⟨Z1103,(R (R Z5148 u84 84) u106 106),Z1103,Z1103⟩,⟨(R u116 Z1858 116),Z5620,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u121 Z3060 121),Z6897,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4570 u106 106),Z7591,(R u71 Z361 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5272 u106 106),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R Z5746 u102 102) u127 127),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨Z3515,Z6997,Z3515,Z3515⟩⟩,⟨⟨Z620,(R Z4947 u78 78),Z7744,Z620⟩,⟨Z1424,(R Z5382 u109 109),Z1424,Z1424⟩,⟨(R u112 Z2434 112),(R Z6735 u4 4),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3707,Z7097,Z3707,Z3707⟩⟩,⟨⟨Z882,(R (R Z5056 u78 78) u127 127),Z882,Z882⟩,⟨(R u1 Z1666 1),Z5497,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6812 u4 4),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨(R Z4062 u78 78),Z7240,(R Z4062 u78 78),(R Z4062 u78 78)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4366 u127 127),Z7470,(R Z190 u84 84)⟩,⟨(R u7 Z1146 7),(R (R Z5182 u84 84) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1923 u109 109),(R Z5649 u127 127),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6920,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4644 u109 109),Z7618,(R u65 Z418 65)⟩,⟨Z1347,(R Z5312 u127 127),Z1347,Z1347⟩,⟨Z2220,(R (R Z5782 u106 106) u127 127),Z2220,Z2220⟩,⟨Z3563,Z7023,Z3563,Z3563⟩⟩,⟨⟨Z705,(R Z4967 u78 78),Z7771,Z705⟩,⟨Z1485,Z5413,Z1485,Z1485⟩,⟨(R u57 Z2518 57),(R Z6753 u4 4),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3756,Z7130,Z3756,Z3756⟩⟩,⟨⟨Z921,(R (R Z5077 u84 84) u102 102),Z921,Z921⟩,⟨Z1726,Z5523,Z1726,Z1726⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6834 u4 4),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨(R (R Z4118 u78 78) u127 127),Z7261,(R (R Z4118 u78 78) u127 127),(R (R Z4118 u78 78) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4187 u84 84) u127 127),Z7320,(R u1 Z17 1)⟩,⟨(R (R Z996 u4 4) u52 52),(R Z5103 u84 84),(R (R Z996 u4 4) u52 52),(R (R Z996 u4 4) u52 52)⟩,⟨Z1802,(R (R Z5565 u109 109) u127 127),Z1802,Z1802⟩,⟨(R u57 Z2941 57),(R Z6862 u4 4),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4447,Z7524,(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1205 u56 56),Z5210,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u71 Z2010 71),(R Z5681 u109 109),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3390,Z6946,Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u106 106),(R (R Z4904 u78 78) u84 84),Z7688,(R (R (R Z492 u76 76) u78 78) u106 106)⟩,⟨Z1388,Z5343,Z1388,Z1388⟩,⟨Z2245,(R (R Z5837 u109 109) u127 127),Z2245,Z2245⟩,⟨Z3612,Z7062,Z3612,Z3612⟩⟩,⟨⟨(R u71 Z751 71),(R Z5000 u78 78),Z7834,(R u71 Z751 71)⟩,⟨Z1584,(R Z5442 u127 127),Z1584,Z1584⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6780 u4 4),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3823,Z7160,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4266,Z7377,(R u65 Z34 65)⟩,⟨Z1073,(R Z5129 u84 84),Z1073,Z1073⟩,⟨(R (R Z1844 u4 4) u52 52),(R (R Z5598 u102 102) u106 106),(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨(R u57 Z3022 57),Z6885,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4510 u127 127),Z7553,(R u71 Z329 71)⟩,⟨(R u121 Z1268 121),(R Z5248 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u120 (R u112 Z2064 112) 120),(R Z5719 u102 102),(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨Z3472,Z6974,Z3472,Z3472⟩⟩,⟨⟨(R u12 Z553 12),(R Z4931 u78 78),Z7720,(R u12 Z553 12)⟩,⟨(R u12 Z1404 12),(R (R Z5363 u102 102) u106 106),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6720 u4 4),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3663,Z7081,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5030 u78 78) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1627 u30 30),(R Z5469 u106 106),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2655,(R Z6798 u4 4),Z2655,Z2655⟩,⟨Z3866,Z7218,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4328 u102 102),Z7439,(R u65 Z70 65)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5153 u84 84) u106 106),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1862,(R Z5626 u109 109),Z1862,Z1862⟩,⟨(R (R Z3095 u52 52) u58 58),Z6903,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4584 u106 106),Z7596,(R u71 Z365 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5279,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5753 u106 106) u109 109),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3522,Z7002,Z3522,Z3522⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4952 u78 78),Z7750,(R (R Z647 u78 78) u109 109)⟩,⟨(R Z1442 u84 84),(R Z5389 u127 127),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u112 (R u110 Z2484 110) 112),(R Z6740 u4 4),(R u112 (R u110 Z2484 110) 112),(R u112 (R u110 Z2484 110) 112)⟩,⟨Z3713,Z7101,Z3713,Z3713⟩⟩,⟨⟨Z899,(R Z5060 u84 84),Z899,Z899⟩,⟨(R u65 Z1694 65),Z5504,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6817 u4 4),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4076 u78 78),Z7244,(R Z4076 u78 78),(R Z4076 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4384 u106 106),Z7489,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5189 u84 84) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1937,(R (R Z5655 u102 102) u109 109),Z1937,Z1937⟩,⟨Z3326,Z6924,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z427 65),Z4686,Z7627,(R u65 Z427 65)⟩,⟨Z1364,(R Z5317 u106 106),Z1364,Z1364⟩,⟨Z2225,(R Z5790 u109 109),Z2225,Z2225⟩,⟨Z3569,Z7038,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4980 u78 78) u102 102),Z7777,(R u7 Z714 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5419,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2542 121),(R Z6757 u4 4),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3778,Z7134,Z3778,Z3778⟩⟩,⟨⟨Z940,(R Z5082 u84 84),Z940,Z940⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5531 u127 127),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2848 u56 56),(R Z6841 u4 4),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R Z4128 u84 84),Z7267,(R Z4128 u84 84),(R Z4128 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4200,Z7333,(R u65 Z21 65)⟩,⟨Z1046,(R Z5115 u84 84),Z1046,Z1046⟩,⟨Z1814,(R Z5580 u127 127),Z1814,Z1814⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6866 u4 4),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),Z4464,Z7531,(R u7 Z306 7)⟩,⟨(R u120 Z1212 120),(R Z5221 u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u71 Z2018 71),Z5694,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3437,Z6951,Z3437,Z3437⟩⟩,⟨⟨Z532,(R (R (R Z4911 u78 78) u84 84) u106 106),Z7693,Z532⟩,⟨Z1392,Z5348,Z1392,Z1392⟩,⟨(R u12 Z2252 12),(R Z5859 u127 127),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3633,Z7067,Z3633,Z3633⟩⟩,⟨⟨Z761,(R (R Z5008 u78 78) u102 102),Z761,Z761⟩,⟨Z1600,Z5448,Z1600,Z1600⟩,⟨(R Z2635 u52 52),(R Z6784 u4 4),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3833,Z7182,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4283 u109 109),Z7401,(R u1 Z42 1)⟩,⟨Z1077,(R Z5134 u84 84),Z1077,Z1077⟩,⟨Z1848,(R (R Z5609 u106 106) u109 109),Z1848,Z1848⟩,⟨(R u57 Z3032 57),Z6889,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4533 u102 102),Z7570,(R u71 Z333 71)⟩,⟨(R u121 Z1276 121),Z5253,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u120 (R u112 Z2076 112) 120),(R (R Z5726 u102 102) u109 109),(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨Z3500,Z6984,Z3500,Z3500⟩⟩,⟨⟨(R u12 Z562 12),(R (R Z4936 u78 78) u127 127),Z7734,(R u12 Z562 12)⟩,⟨(R u12 Z1408 12),(R (R Z5372 u102 102) u127 127),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2401,(R Z6724 u4 4),Z2401,Z2401⟩,⟨Z3675,Z7085,Z3675,Z3675⟩⟩,⟨⟨(R u65 Z853 65),(R Z5043 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1649,Z5475,Z1649,Z1649⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6802 u4 4),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3881,Z7222,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4334,Z7447,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,(R Z5159 u84 84),Z1129,Z1129⟩,⟨Z1871,Z5638,Z1871,Z1871⟩,⟨(R (R Z3120 u122 122) u128 128),Z6908,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z369 71),Z4602,Z7600,(R u71 Z369 71)⟩,⟨Z1328,(R Z5290 u109 109),Z1328,Z1328⟩,⟨Z2196,(R (R Z5766 u106 106) u109 109),Z2196,Z2196⟩,⟨Z3530,Z7006,Z3530,Z3530⟩⟩,⟨⟨Z653,(R (R Z4956 u78 78) u106 106),Z7758,Z653⟩,⟨Z1447,(R Z5395 u109 109),Z1447,Z1447⟩,⟨(R u112 (R u110 Z2491 110) 112),(R Z6744 u4 4),(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩,⟨Z3719,Z7110,Z3719,Z3719⟩⟩,⟨⟨Z910,(R Z5067 u84 84),Z910,Z910⟩,⟨(R u65 Z1701 65),(R Z5511 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2745 u61 61),(R Z6823 u4 4),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨(R (R Z4084 u78 78) u106 106),Z7251,(R (R Z4084 u78 78) u106 106),(R (R Z4084 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4408,Z7498,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),Z5195,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1977,(R (R Z5662 u102 102) u127 127),Z1977,Z1977⟩,⟨Z3341,Z6928,Z3341,Z3341⟩⟩,⟨⟨Z436,(R Z4691 u127 127),Z7643,Z436⟩,⟨Z1370,Z5322,Z1370,Z1370⟩,⟨Z2232,Z5805,Z2232,Z2232⟩,⟨Z3575,Z7043,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z722 7),(R Z4985 u78 78),Z7783,(R u7 Z722 7)⟩,⟨Z1553,Z5426,Z1553,Z1553⟩,⟨(R u121 Z2550 121),(R Z6761 u4 4),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3784,Z7139,Z3784,Z3784⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5087 u84 84) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5540 u102 102),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u120 Z2852 120),(R Z6845 u4 4),(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨(R Z4143 u84 84),Z7294,(R Z4143 u84 84),(R Z4143 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4160 u84 84) u109 109),Z7300,(R u1 Z5 1)⟩,⟨Z971,(R (R Z5092 u84 84) u106 106),Z971,Z971⟩,⟨Z1787,(R Z5549 u106 106),Z1787,Z1787⟩,⟨(R Z2877 u127 127),(R Z6851 u4 4),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z267,Z4422,Z7513,Z267⟩,⟨Z1182,Z5202,Z1182,Z1182⟩,⟨(R u7 Z1990 7),(R Z5670 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3378,Z6936,Z3378,Z3378⟩⟩,⟨⟨(R u12 Z456 12),(R Z4706 u127 127),Z7659,(R u12 Z456 12)⟩,⟨Z1376,Z5331,Z1376,Z1376⟩,⟨Z2237,(R Z5816 u127 127),Z2237,Z2237⟩,⟨Z3593,Z7054,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4991 u78 78) u102 102),Z7804,(R u71 Z739 71)⟩,⟨Z1566,(R Z5433 u106 106),Z1566,Z1566⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6770 u4 4),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3801,Z7147,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4247,Z7354,(R u65 Z27 65)⟩,⟨Z1054,(R Z5121 u84 84),Z1054,Z1054⟩,⟨Z1819,Z5589,Z1819,Z1819⟩,⟨(R u121 Z2962 121),(R Z6873 u4 4),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4477,Z7539,(R u71 Z321 71)⟩,⟨(R u120 Z1228 120),(R Z5234 u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2030,Z5703,Z2030,Z2030⟩,⟨Z3449,Z6961,Z3449,Z3449⟩⟩,⟨⟨(R Z543 u76 76),(R Z4921 u78 78),Z7701,(R Z543 u76 76)⟩,⟨(R u12 Z1397 12),Z5354,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u112 Z2273 112),(R Z5871 u127 127),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3647,Z7073,Z3647,Z3647⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R Z5015 u78 78) u106 106),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R Z1605 u127 127),(R (R Z5456 u102 102) u109 109),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u116 Z2644 116),(R Z6789 u4 4),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3858,Z7203,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4308,Z7417,(R u65 Z63 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5144 u84 84) u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u116 Z1854 116),(R (R Z5616 u106 106) u127 127),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z3048 121),Z6894,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4548 u102 102),Z7588,(R u7 Z342 7)⟩,⟨Z1288,(R Z5268 u106 106),Z1288,Z1288⟩,⟨(R u57 Z2095 57),(R Z5741 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3508,Z6994,Z3508,Z3508⟩⟩,⟨⟨Z599,(R Z4943 u78 78),Z7741,Z599⟩,⟨(R u12 Z1413 12),(R Z5378 u106 106),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R Z2426 u48 48),(R Z6732 u4 4),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3692,Z7092,Z3692,Z3692⟩⟩,⟨⟨Z875,(R (R Z5050 u78 78) u127 127),Z875,Z875⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5486 u109 109),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6809 u4 4),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨(R Z4056 u78 78),Z7232,(R Z4056 u78 78),(R Z4056 u78 78)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4362,Z7457,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5170 u84 84) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1919 u102 102) u109 109),Z5645,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R Z3237 u61 61),Z6914,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4636 u109 109),Z7608,(R u1 Z392 1)⟩,⟨(R (R Z1340 u94 94) u122 122),Z5305,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2212,(R (R Z5778 u106 106) u127 127),Z2212,Z2212⟩,⟨Z3546,Z7017,Z3546,Z3546⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4964 u78 78),Z7765,(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5407 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2507,(R Z6750 u4 4),Z2507,Z2507⟩,⟨Z3739,Z7124,Z3739,Z3739⟩⟩,⟨⟨Z915,(R Z5073 u84 84),Z915,Z915⟩,⟨Z1720,(R Z5520 u127 127),Z1720,Z1720⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6831 u4 4),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨(R Z4108 u78 78),Z7258,(R Z4108 u78 78),(R Z4108 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4183 u84 84),Z7308,(R u1 Z13 1)⟩,⟨(R Z992 u52 52),(R Z5100 u84 84),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1793,Z5557,Z1793,Z1793⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z6858 u4 4),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨Z271,Z4434,Z7518,Z271⟩,⟨Z1194,(R Z5207 u127 127),Z1194,Z1194⟩,⟨(R u7 Z1996 7),Z5676,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3385,Z6940,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u106 106),(R Z4720 u127 127),Z7674,(R (R (R Z489 u76 76) u78 78) u106 106)⟩,⟨Z1384,Z5340,Z1384,Z1384⟩,⟨Z2241,(R (R Z5831 u109 109) u127 127),Z2241,Z2241⟩,⟨Z3609,Z7059,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z746 71),(R Z4996 u78 78),Z7822,(R u71 Z746 71)⟩,⟨Z1580,Z5438,Z1580,Z1580⟩,⟨(R u116 Z2589 116),(R Z6775 u4 4),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3808,Z7154,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4256,Z7364,(R u65 Z31 65)⟩,⟨Z1067,(R (R Z5126 u84 84) u127 127),Z1067,Z1067⟩,⟨(R Z1839 u52 52),Z5594,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z3019 57),(R Z6878 u4 4),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4494,Z7548,(R u71 Z326 71)⟩,⟨(R u57 Z1242 57),Z5241,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R Z5713 u102 102) u106 106),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3456,Z6968,Z3456,Z3456⟩⟩,⟨⟨(R u12 Z549 12),(R (R Z4926 u78 78) u102 102),Z7717,(R u12 Z549 12)⟩,⟨Z1401,Z5359,Z1401,Z1401⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6717 u4 4),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3656,Z7077,Z3656,Z3656⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5021 u78 78) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1614,(R Z5464 u106 106),Z1614,Z1614⟩,⟨(R u116 Z2649 116),(R Z6795 u4 4),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3862,Z7209,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4320,Z7436,(R u65 Z67 65)⟩,⟨Z1108,(R (R (R Z5149 u84 84) u106 106) u109 109),Z1108,Z1108⟩,⟨Z1859,Z5621,Z1859,Z1859⟩,⟨(R Z3069 u127 127),Z6898,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4576 u106 106),Z7592,(R u71 Z362 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5273 u106 106),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2151,(R Z5748 u102 102),Z2151,Z2151⟩,⟨Z3517,Z6998,Z3517,Z3517⟩⟩,⟨⟨Z621,(R Z4948 u78 78),Z7745,Z621⟩,⟨Z1427,Z5385,Z1427,Z1427⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6737 u4 4),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3708,Z7098,Z3708,Z3708⟩⟩,⟨⟨Z885,(R Z5057 u84 84),Z885,Z885⟩,⟨(R u1 Z1672 1),(R Z5498 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6813 u4 4),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨(R Z4064 u78 78),Z7241,(R Z4064 u78 78),(R Z4064 u78 78)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4368 u127 127),Z7473,(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R Z5185 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1925,(R Z5652 u127 127),Z1925,Z1925⟩,⟨Z3318,Z6921,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4646 u109 109) u127 127),Z7619,(R u65 Z421 65)⟩,⟨Z1349,Z5314,Z1349,Z1349⟩,⟨Z2222,(R Z5784 u106 106),Z2222,Z2222⟩,⟨Z3564,Z7024,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z707 7),(R Z4977 u78 78),Z7772,(R u7 Z707 7)⟩,⟨Z1487,(R Z5414 u127 127),Z1487,Z1487⟩,⟨(R u121 Z2535 121),(R Z6754 u4 4),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3763,Z7131,Z3763,Z3763⟩⟩,⟨⟨Z924,(R (R Z5078 u84 84) u106 106),Z924,Z924⟩,⟨Z1729,Z5526,Z1729,Z1729⟩,⟨Z2825,(R Z6835 u4 4),Z2825,Z2825⟩,⟨(R (R Z4119 u78 78) u127 127),Z7262,(R (R Z4119 u78 78) u127 127),(R (R Z4119 u78 78) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4188 u84 84) u127 127),Z7322,(R u1 Z18 1)⟩,⟨Z1023,(R (R Z5105 u84 84) u106 106),Z1023,Z1023⟩,⟨Z1805,Z5575,Z1805,Z1805⟩,⟨(R u57 Z2945 57),(R Z6863 u4 4),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4448,Z7525,(R (R Z297 u78 78) u102 102)⟩,⟨(R Z1206 u56 56),(R Z5212 u106 106),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u71 Z2012 71),(R Z5685 u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3425,Z6947,Z3425,Z3425⟩⟩,⟨⟨Z493,(R (R Z4905 u78 78) u84 84),Z7690,Z493⟩,⟨Z1389,(R Z5344 u109 109),Z1389,Z1389⟩,⟨(R u12 Z2246 12),Z5855,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3613,Z7063,Z3613,Z3613⟩⟩,⟨⟨Z754,(R (R Z5001 u78 78) u127 127),Z7836,Z754⟩,⟨Z1585,(R Z5443 u102 102),Z1585,Z1585⟩,⟨Z2613,(R Z6781 u4 4),Z2613,Z2613⟩,⟨Z3824,Z7162,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z35,(R Z4275 u106 106),Z7383,Z35⟩,⟨Z1074,(R (R Z5130 u84 84) u109 109),Z1074,Z1074⟩,⟨Z1845,(R Z5606 u102 102),Z1845,Z1845⟩,⟨(R u57 Z3029 57),Z6886,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4512 u127 127),Z7561,(R u71 Z330 71)⟩,⟨(R u121 Z1270 121),Z5249,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u120 (R u112 Z2073 112) 120),(R Z5720 u102 102),(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨Z3489,Z6976,Z3489,Z3489⟩⟩,⟨⟨(R u12 Z556 12),(R Z4932 u78 78),Z7727,(R u12 Z556 12)⟩,⟨Z1405,(R Z5368 u102 102),Z1405,Z1405⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6721 u4 4),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3666,Z7082,Z3666,Z3666⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5034 u78 78) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1637,(R Z5471 u106 106),Z1637,Z1637⟩,⟨Z2656,(R Z6799 u4 4),Z2656,Z2656⟩,⟨Z3868,Z7219,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4330 u106 106),Z7440,(R u65 Z71 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5155 u84 84) u106 106),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u116 Z1863 116),(R Z5628 u109 109),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z3105 116),Z6904,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4586 u106 106) u127 127),Z7597,(R u71 Z366 71)⟩,⟨Z1316,Z5283,Z1316,Z1316⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5756 u106 106),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3524,Z7003,Z3524,Z3524⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4953 u78 78),Z7753,(R (R Z649 u78 78) u109 109)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5391 u109 109),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u112 Z2485 112),(R Z6741 u4 4),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3715,Z7102,Z3715,Z3715⟩⟩,⟨⟨Z907,(R Z5061 u84 84),Z907,Z907⟩,⟨(R u65 Z1695 65),(R Z5505 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6818 u4 4),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R (R Z4079 u78 78) u102 102),Z7247,(R (R Z4079 u78 78) u102 102),(R (R Z4079 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4388,Z7491,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5192 u84 84) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5657 u102 102),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3333,Z6925,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z428 65),Z4687,Z7634,(R u65 Z428 65)⟩,⟨Z1365,Z5318,Z1365,Z1365⟩,⟨Z2226,(R Z5794 u109 109),Z2226,Z2226⟩,⟨Z3570,Z7039,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4981 u78 78) u106 106),Z7778,(R u7 Z716 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5421 u106 106),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2544 121),(R Z6758 u4 4),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3780,Z7136,Z3780,Z3780⟩⟩,⟨⟨Z942,(R Z5083 u84 84),Z942,Z942⟩,⟨(R Z1761 u102 102),(R (R Z5532 u102 102) u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2849 u56 56),(R Z6842 u4 4),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨(R Z4130 u84 84),Z7274,(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4216 u106 106),Z7334,(R u65 Z22 65)⟩,⟨Z1047,(R (R Z5116 u84 84) u102 102),Z1047,Z1047⟩,⟨Z1815,Z5582,Z1815,Z1815⟩,⟨(R u121 Z2955 121),(R Z6868 u4 4),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4466 u127 127),Z7532,(R u7 Z317 7)⟩,⟨(R u120 Z1217 120),Z5222,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u71 Z2019 71),Z5696,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3439,Z6953,Z3439,Z3439⟩⟩,⟨⟨Z535,(R (R (R Z4913 u78 78) u84 84) u109 109),Z7697,Z535⟩,⟨Z1393,Z5350,Z1393,Z1393⟩,⟨Z2256,(R Z5862 u127 127),Z2256,Z2256⟩,⟨Z3635,Z7068,Z3635,Z3635⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5010 u78 78) u102 102),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1601 u127 127),Z5449,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2637 u52 52),(R Z6785 u4 4),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3835,Z7185,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4292,Z7402,(R u1 Z43 1)⟩,⟨Z1079,(R Z5136 u84 84),Z1079,Z1079⟩,⟨(R u116 Z1850 116),(R Z5611 u106 106),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u57 Z3033 57),Z6890,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z334,(R Z4540 u102 102),Z7572,Z334⟩,⟨(R u121 Z1277 121),Z5256,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,(R (R Z5730 u102 102) u109 109),Z2083,Z2083⟩,⟨Z3501,Z6986,Z3501,Z3501⟩⟩,⟨⟨(R u12 Z565 12),(R Z4937 u78 78),Z7735,(R u12 Z565 12)⟩,⟨Z1409,(R Z5373 u106 106),Z1409,Z1409⟩,⟨Z2413,(R Z6725 u4 4),Z2413,Z2413⟩,⟨Z3677,Z7086,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z854 65),(R Z5045 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5476,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2694 116),(R Z6803 u4 4),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3884,Z7223,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4340 u109 109),Z7448,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5160 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1879,Z5639,Z1879,Z1879⟩,⟨(R u64 Z3219 64),Z6909,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4608,Z7601,(R u71 Z370 71)⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5291 u109 109) u127 127),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2198,(R (R (R Z5767 u106 106) u109 109) u127 127),Z2198,Z2198⟩,⟨Z3531,Z7009,Z3531,Z3531⟩⟩,⟨⟨Z654,(R Z4957 u78 78),Z7759,Z654⟩,⟨Z1461,(R (R Z5396 u109 109) u127 127),Z1461,Z1461⟩,⟨(R u112 (R u110 Z2493 110) 112),(R Z6745 u4 4),(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,⟨Z3722,Z7112,Z3722,Z3722⟩⟩,⟨⟨(R Z911 u84 84),(R Z5068 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u65 Z1703 65),Z5512,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2757,(R Z6824 u4 4),Z2757,Z2757⟩,⟨(R Z4088 u78 78),Z7252,(R Z4088 u78 78),(R Z4088 u78 78)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4415,Z7503,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),Z5196,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1981 7),(R Z5663 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3372,Z6931,Z3372,Z3372⟩⟩,⟨⟨Z440,(R Z4692 u127 127),Z7646,Z440⟩,⟨Z1372,Z5323,Z1372,Z1372⟩,⟨Z2233,(R Z5806 u127 127),Z2233,Z2233⟩,⟨Z3577,Z7044,Z3577,Z3577⟩⟩,⟨⟨(R u7 Z723 7),(R Z4986 u78 78),Z7787,(R u7 Z723 7)⟩,⟨Z1554,Z5427,Z1554,Z1554⟩,⟨(R u121 Z2551 121),(R Z6764 u4 4),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3786,Z7140,Z3786,Z3786⟩⟩,⟨⟨(R Z966 u84 84),(R Z5088 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1765,(R (R Z5541 u102 102) u127 127),Z1765,Z1765⟩,⟨(R u120 Z2854 120),(R Z6847 u4 4),(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨(R Z4144 u84 84),Z7295,(R Z4144 u84 84),(R Z4144 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4166 u84 84),Z7301,(R u1 Z7 1)⟩,⟨Z972,(R (R Z5094 u84 84) u109 109),Z972,Z972⟩,⟨Z1788,(R (R Z5550 u106 106) u127 127),Z1788,Z1788⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6852 u4 4),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨Z268,(R Z4427 u102 102),Z7514,Z268⟩,⟨Z1183,Z5203,Z1183,Z1183⟩,⟨(R u7 Z1992 7),(R (R Z5671 u106 106) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3380,Z6937,Z3380,Z3380⟩⟩,⟨⟨Z459,Z4715,Z7661,Z459⟩,⟨Z1377,Z5336,Z1377,Z1377⟩,⟨Z2238,(R Z5826 u109 109),Z2238,Z2238⟩,⟨Z3595,Z7055,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4992 u78 78) u106 106),Z7808,(R u71 Z740 71)⟩,⟨Z1574,Z5434,Z1574,Z1574⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6772 u4 4),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3803,Z7148,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4248,Z7356,(R u65 Z28 65)⟩,⟨Z1056,(R Z5122 u84 84),Z1056,Z1056⟩,⟨Z1820,(R Z5590 u109 109),Z1820,Z1820⟩,⟨(R u121 Z2963 121),(R Z6874 u4 4),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4478,Z7542,(R u71 Z322 71)⟩,⟨(R Z1229 u84 84),(R Z5236 u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2052 u48 48),(R Z5704 u127 127),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3451,Z6962,Z3451,Z3451⟩⟩,⟨⟨(R Z544 u76 76),(R Z4922 u78 78),Z7706,(R Z544 u76 76)⟩,⟨Z1398,(R Z5355 u109 109),Z1398,Z1398⟩,⟨(R u112 Z2274 112),(R Z6713 u4 4),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3649,Z7074,Z3649,Z3649⟩⟩,⟨⟨Z811,(R (R Z5016 u78 78) u106 106),Z811,Z811⟩,⟨Z1606,(R Z5458 u102 102),Z1606,Z1606⟩,⟨(R u116 Z2645 116),(R Z6790 u4 4),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3859,Z7204,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4311 u127 127),Z7419,(R u65 Z64 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5146 u84 84) u102 102),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1855,(R Z5617 u109 109),Z1855,Z1855⟩,⟨(R u121 Z3058 121),Z6895,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4552 u102 102) u127 127),Z7589,(R u7 Z343 7)⟩,⟨Z1290,(R (R Z5269 u106 106) u109 109),Z1290,Z1290⟩,⟨(R u121 Z2123 121),(R (R Z5742 u102 102) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3509,Z6995,Z3509,Z3509⟩⟩,⟨⟨Z609,(R (R Z4944 u78 78) u109 109),Z7742,Z609⟩,⟨(R u12 Z1414 12),(R Z5380 u106 106),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2427,(R Z6733 u4 4),Z2427,Z2427⟩,⟨Z3694,Z7094,Z3694,Z3694⟩⟩,⟨⟨Z877,(R Z5052 u78 78),Z877,Z877⟩,⟨Z1659,(R (R Z5487 u109 109) u127 127),Z1659,Z1659⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6810 u4 4),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨(R Z4059 u78 78),Z7234,(R Z4059 u78 78),(R Z4059 u78 78)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4363,Z7458,(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1921 u102 102) u109 109),(R Z5646 u127 127),(R (R Z1921 u102 102) u109 109),(R (R Z1921 u102 102) u109 109)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6918,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4641 u109 109),Z7612,(R u1 Z398 1)⟩,⟨Z1341,Z5308,Z1341,Z1341⟩,⟨Z2217,(R Z5779 u106 106),Z2217,Z2217⟩,⟨Z3547,Z7018,Z3547,Z3547⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4965 u78 78) u127 127),Z7769,(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1473 u61 61),Z5410,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u57 Z2509 57),(R Z6751 u4 4),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3741,Z7128,Z3741,Z3741⟩⟩,⟨⟨(R Z916 u84 84),(R Z5075 u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1723,(R Z5521 u102 102),Z1723,Z1723⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6832 u4 4),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨(R Z4115 u78 78),Z7259,(R Z4115 u78 78),(R Z4115 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4184 u84 84),Z7309,(R u1 Z14 1)⟩,⟨(R (R Z994 u4 4) u52 52),(R (R Z5101 u84 84) u127 127),(R (R Z994 u4 4) u52 52),(R (R Z994 u4 4) u52 52)⟩,⟨Z1796,(R Z5558 u127 127),Z1796,Z1796⟩,⟨(R u57 Z2939 57),(R Z6859 u4 4),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z285,(R Z4439 u109 109),Z7522,Z285⟩,⟨Z1199,Z5208,Z1199,Z1199⟩,⟨(R u7 Z1997 7),Z5678,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3386,Z6941,Z3386,Z3386⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z4730 u127 127),Z7675,(R (R Z490 u76 76) u106 106)⟩,⟨Z1386,(R Z5341 u102 102),Z1386,Z1386⟩,⟨Z2242,(R Z5833 u109 109),Z2242,Z2242⟩,⟨Z3610,Z7060,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z748 71),(R Z4997 u78 78),Z7826,(R u71 Z748 71)⟩,⟨Z1581,Z5439,Z1581,Z1581⟩,⟨(R u116 Z2590 116),(R Z6778 u4 4),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3809,Z7158,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4261,Z7366,(R u65 Z32 65)⟩,⟨Z1070,(R (R Z5127 u84 84) u102 102),Z1070,Z1070⟩,⟨(R (R Z1842 u4 4) u52 52),Z5596,(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,⟨(R u57 Z3020 57),(R Z6880 u4 4),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4506,Z7549,(R u71 Z327 71)⟩,⟨(R u57 Z1248 57),Z5245,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 Z2061 112),(R (R Z5715 u102 102) u106 106),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3458,Z6972,Z3458,Z3458⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4927 u78 78) u106 106),Z7718,(R u12 Z550 12)⟩,⟨(R u12 Z1402 12),Z5361,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2308,(R Z6718 u4 4),Z2308,Z2308⟩,⟨Z3658,Z7078,Z3658,Z3658⟩⟩,⟨⟨(R u65 Z840 65),(R Z5024 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1623,(R (R Z5465 u106 106) u109 109),Z1623,Z1623⟩,⟨Z2651,(R Z6796 u4 4),Z2651,Z2651⟩,⟨Z3863,Z7212,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4322,Z7437,(R u65 Z68 65)⟩,⟨Z1114,(R (R Z5151 u84 84) u106 106),Z1114,Z1114⟩,⟨(R u116 Z1860 116),Z5623,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z3071,Z6900,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z363 71),(R Z4582 u106 106),Z7593,(R u71 Z363 71)⟩,⟨(R Z1312 u58 58),(R Z5275 u106 106),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5749 u102 102) u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3519,Z7000,Z3519,Z3519⟩⟩,⟨⟨Z625,(R Z4950 u78 78),Z7748,Z625⟩,⟨Z1433,Z5386,Z1433,Z1433⟩,⟨(R u112 (R u110 Z2481 110) 112),(R Z6738 u4 4),(R u112 (R u110 Z2481 110) 112),(R u112 (R u110 Z2481 110) 112)⟩,⟨Z3710,Z7099,Z3710,Z3710⟩⟩,⟨⟨Z895,(R Z5058 u84 84),Z895,Z895⟩,⟨(R u65 Z1689 65),Z5501,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2719,(R Z6814 u4 4),Z2719,Z2719⟩,⟨(R Z4068 u78 78),Z7242,(R Z4068 u78 78),(R Z4068 u78 78)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4380 u102 102),Z7474,(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R (R Z5186 u84 84) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1928,(R (R Z5653 u102 102) u106 106),Z1928,Z1928⟩,⟨Z3319,Z6922,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4647 u109 109) u127 127),Z7620,(R u65 Z422 65)⟩,⟨Z1358,Z5315,Z1358,Z1358⟩,⟨Z2223,(R (R Z5785 u106 106) u127 127),Z2223,Z2223⟩,⟨Z3566,Z7027,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4978 u78 78) u127 127),Z7775,(R u7 Z710 7)⟩,⟨Z1490,(R Z5417 u127 127),Z1490,Z1490⟩,⟨(R u121 Z2538 121),(R Z6755 u4 4),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3775,Z7132,Z3775,Z3775⟩⟩,⟨⟨Z926,(R Z5079 u84 84),Z926,Z926⟩,⟨Z1734,Z5527,Z1734,Z1734⟩,⟨Z2836,(R Z6839 u4 4),Z2836,Z2836⟩,⟨(R (R Z4120 u78 78) u127 127),Z7264,(R (R Z4120 u78 78) u127 127),(R (R Z4120 u78 78) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4194,Z7326,(R u65 Z19 65)⟩,⟨Z1032,(R Z5113 u84 84),Z1032,Z1032⟩,⟨Z1808,(R Z5576 u127 127),Z1808,Z1808⟩,⟨(R u57 Z2946 57),(R Z6864 u4 4),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4450,Z7526,(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1207 u56 56),Z5216,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u71 Z2013 71),(R (R Z5686 u109 109) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3427,Z6949,Z3427,Z3427⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4906 u78 78) u84 84),Z7691,(R u12 Z503 12)⟩,⟨Z1390,Z5346,Z1390,Z1390⟩,⟨Z2250,(R Z5856 u127 127),Z2250,Z2250⟩,⟨Z3615,Z7064,Z3615,Z3615⟩⟩,⟨⟨Z758,(R (R (R Z5002 u78 78) u102 102) u106 106),Z758,Z758⟩,⟨Z1590,(R Z5444 u106 106),Z1590,Z1590⟩,⟨Z2632,(R Z6782 u4 4),Z2632,Z2632⟩,⟨Z3825,Z7173,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4276 u106 106),Z7384,(R u1 Z40 1)⟩,⟨Z1075,(R Z5132 u84 84),Z1075,Z1075⟩,⟨Z1846,(R (R Z5607 u102 102) u127 127),Z1846,Z1846⟩,⟨(R u57 Z3030 57),Z6887,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4519 u102 102),Z7568,(R u71 Z331 71)⟩,⟨(R u121 Z1271 121),(R Z5250 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 Z2074 112),(R Z5723 u102 102),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3491,Z6978,Z3491,Z3491⟩⟩,⟨⟨(R u12 Z558 12),(R Z4933 u78 78),Z7729,(R u12 Z558 12)⟩,⟨(R u12 Z1406 12),(R Z5369 u102 102),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6722 u4 4),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3670,Z7083,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5035 u78 78) u109 109) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1638,(R (R Z5472 u106 106) u127 127),Z1638,Z1638⟩,⟨Z2657,(R Z6800 u4 4),Z2657,Z2657⟩,⟨Z3875,Z7220,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z87,(R Z4331 u106 106),Z7444,Z87⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z5156 u84 84) u106 106) u127 127),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u116 Z1864 116),(R Z5630 u109 109),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z3106 116),Z6905,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4587 u106 106) u127 127),Z7598,(R u71 Z367 71)⟩,⟨Z1317,(R Z5284 u127 127),Z1317,Z1317⟩,⟨Z2189,(R Z5759 u106 106),Z2189,Z2189⟩,⟨Z3525,Z7004,Z3525,Z3525⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4954 u78 78),Z7754,(R (R Z650 u78 78) u109 109)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5392 u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u112 Z2487 112),(R Z6742 u4 4),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3716,Z7103,Z3716,Z3716⟩⟩,⟨⟨Z908,(R (R Z5063 u84 84) u106 106),Z908,Z908⟩,⟨(R u65 Z1698 65),(R Z5508 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6820 u4 4),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R (R Z4080 u78 78) u102 102),Z7248,(R (R Z4080 u78 78) u102 102),(R (R Z4080 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4400,Z7493,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),Z5193,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5658 u102 102),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3337,Z6926,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z430 65),Z4688,Z7637,(R u65 Z430 65)⟩,⟨Z1368,(R Z5319 u109 109),Z1368,Z1368⟩,⟨Z2228,(R (R Z5795 u109 109) u127 127),Z2228,Z2228⟩,⟨Z3572,Z7040,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z719 7),(R Z4982 u78 78),Z7779,(R u7 Z719 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5422,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2547 121),(R Z6759 u4 4),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3782,Z7137,Z3782,Z3782⟩⟩,⟨⟨Z943,(R Z5084 u84 84),Z943,Z943⟩,⟨(R Z1762 u106 106),(R (R Z5534 u102 102) u109 109),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2850 u56 56),(R Z6843 u4 4),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨(R Z4136 u84 84),Z7278,(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4220,Z7337,(R u65 Z23 65)⟩,⟨Z1049,(R (R Z5117 u84 84) u106 106),Z1049,Z1049⟩,⟨Z1816,(R Z5586 u127 127),Z1816,Z1816⟩,⟨(R u121 Z2956 121),(R Z6869 u4 4),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4467 u127 127),Z7533,(R u71 Z318 71)⟩,⟨Z1222,Z5223,Z1222,Z1222⟩,⟨(R u71 Z2021 71),(R Z5697 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3443,Z6955,Z3443,Z3443⟩⟩,⟨⟨Z538,(R (R Z4915 u78 78) u84 84),Z7698,Z538⟩,⟨Z1394,(R Z5351 u127 127),Z1394,Z1394⟩,⟨(R u12 Z2257 12),Z5864,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3642,Z7069,Z3642,Z3642⟩⟩,⟨⟨(R Z782 u48 48),(R (R (R Z5011 u78 78) u102 102) u127 127),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R Z1602 u127 127),Z5452,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u116 Z2640 116),(R Z6786 u4 4),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3837,Z7189,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4294,Z7403,(R u1 Z44 1)⟩,⟨Z1082,(R (R Z5137 u84 84) u127 127),Z1082,Z1082⟩,⟨Z1851,(R Z5612 u106 106),Z1851,Z1851⟩,⟨(R u57 Z3034 57),Z6891,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4545 u102 102),Z7578,(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),(R Z5257 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),(R (R (R Z5731 u102 102) u109 109) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3503,Z6988,Z3503,Z3503⟩⟩,⟨⟨(R u12 (R Z570 u4 4) 12),(R Z4939 u78 78),Z7736,(R u12 (R Z570 u4 4) 12)⟩,⟨(R u12 Z1410 12),(R (R Z5374 u106 106) u109 109),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2415,(R Z6726 u4 4),Z2415,Z2415⟩,⟨Z3689,Z7088,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5046 u78 78) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5479,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6806 u4 4),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3915,Z7226,Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4346,Z7449,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5163 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1893,Z5641,Z1893,Z1893⟩,⟨(R u64 Z3220 64),Z6911,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z386,Z4614,Z7602,Z386⟩,⟨(R (R Z1337 u94 94) u122 122),Z5299,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2200,(R Z5774 u106 106),Z2200,Z2200⟩,⟨Z3533,Z7010,Z3533,Z3533⟩⟩,⟨⟨Z657,(R Z4960 u78 78),Z7760,Z657⟩,⟨(R (R Z1469 u30 30) u61 61),Z5403,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u112 (R u110 Z2495 110) 112),(R Z6747 u4 4),(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩,⟨Z3733,Z7119,Z3733,Z3733⟩⟩,⟨⟨(R Z912 u84 84),(R Z5069 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u65 Z1704 65),Z5515,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2758,(R Z6825 u4 4),Z2758,Z2758⟩,⟨(R (R Z4091 u78 78) u109 109),Z7253,(R (R Z4091 u78 78) u109 109),(R (R Z4091 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4416,Z7504,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5198 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1984 7),(R Z5666 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3373,Z6933,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z444 12),Z4701,Z7647,(R u12 Z444 12)⟩,⟨Z1373,Z5325,Z1373,Z1373⟩,⟨Z2234,Z5809,Z2234,Z2234⟩,⟨Z3579,Z7045,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z725 7),(R Z4987 u78 78),Z7791,(R u7 Z725 7)⟩,⟨Z1557,Z5429,Z1557,Z1557⟩,⟨Z2556,(R Z6765 u4 4),Z2556,Z2556⟩,⟨Z3787,Z7141,Z3787,Z3787⟩⟩,⟨⟨(R Z967 u84 84),(R Z5089 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1773,(R Z5542 u106 106),Z1773,Z1773⟩,⟨(R u120 Z2855 120),(R Z6848 u4 4),(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨(R (R Z4146 u84 84) u102 102),Z7297,(R (R Z4146 u84 84) u102 102),(R (R Z4146 u84 84) u102 102)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4168 u84 84),Z7302,(R u1 Z11 1)⟩,⟨Z975,(R Z5096 u84 84),Z975,Z975⟩,⟨Z1790,(R Z5551 u109 109),Z1790,Z1790⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6856 u4 4),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z269,(R Z4430 u106 106),Z7515,Z269⟩,⟨Z1184,Z5204,Z1184,Z1184⟩,⟨(R u7 Z1993 7),Z5674,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3382,Z6938,Z3382,Z3382⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),Z4716,Z7667,(R (R Z487 u76 76) u78 78)⟩,⟨Z1379,Z5338,Z1379,Z1379⟩,⟨Z2239,(R (R Z5827 u109 109) u127 127),Z2239,Z2239⟩,⟨Z3596,Z7056,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z742 71),(R Z4993 u78 78),Z7818,(R u71 Z742 71)⟩,⟨Z1578,(R Z5435 u109 109),Z1578,Z1578⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6773 u4 4),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3805,Z7149,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4252 u127 127),Z7358,(R u65 Z29 65)⟩,⟨Z1058,(R Z5123 u84 84),Z1058,Z1058⟩,⟨Z1823,Z5592,Z1823,Z1823⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6875 u4 4),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z4480,Z7543,(R u71 Z324 71)⟩,⟨Z1235,(R Z5237 u106 106),Z1235,Z1235⟩,⟨(R Z2053 u56 56),(R Z5707 u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3454,Z6963,Z3454,Z3454⟩⟩,⟨⟨Z545,(R Z4923 u78 78),Z7708,Z545⟩,⟨Z1399,Z5357,Z1399,Z1399⟩,⟨Z2276,(R Z6715 u4 4),Z2276,Z2276⟩,⟨Z3651,Z7075,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5019 u78 78) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1611,(R Z5462 u102 102),Z1611,Z1611⟩,⟨(R u116 Z2646 116),(R Z6793 u4 4),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3860,Z7205,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4314,Z7428,(R u65 Z65 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5147 u84 84) u102 102) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1857,Z5619,Z1857,Z1857⟩,⟨(R u121 Z3059 121),Z6896,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4554 u106 106),Z7590,(R u7 Z344 7)⟩,⟨Z1302,(R Z5271 u106 106),Z1302,Z1302⟩,⟨(R u121 Z2125 121),(R Z5745 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3512,Z6996,Z3512,Z3512⟩⟩,⟨⟨Z615,(R Z4946 u78 78),Z7743,Z615⟩,⟨Z1421,(R (R Z5381 u106 106) u127 127),Z1421,Z1421⟩,⟨(R u112 Z2432 112),(R Z6734 u4 4),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3696,Z7096,Z3696,Z3696⟩⟩,⟨⟨Z879,(R (R Z5053 u78 78) u127 127),Z879,Z879⟩,⟨(R u1 Z1663 1),Z5495,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2706 116),(R Z6811 u4 4),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨(R Z4060 u78 78),Z7239,(R Z4060 u78 78),(R Z4060 u78 78)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4364,Z7464,(R Z189 u76 76)⟩,⟨(R u7 Z1145 7),(R Z5181 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1922 u102 102) u109 109),Z5648,(R (R Z1922 u102 102) u109 109),(R (R Z1922 u102 102) u109 109)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6919,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4643 u109 109),Z7614,(R u65 Z415 65)⟩,⟨Z1346,(R Z5309 u127 127),Z1346,Z1346⟩,⟨Z2219,(R Z5781 u106 106),Z2219,Z2219⟩,⟨Z3550,Z7022,Z3550,Z3550⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4966 u78 78),Z7770,(R (R Z678 u30 30) u46 46)⟩,⟨Z1484,(R Z5411 u127 127),Z1484,Z1484⟩,⟨(R u57 Z2512 57),(R Z6752 u4 4),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3754,Z7129,Z3754,Z3754⟩⟩,⟨⟨Z917,(R Z5076 u84 84),Z917,Z917⟩,⟨Z1724,(R Z5522 u106 106),Z1724,Z1724⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6833 u4 4),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨(R Z4116 u78 78),Z7260,(R Z4116 u78 78),(R Z4116 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4186 u84 84) u127 127),Z7314,(R u1 Z15 1)⟩,⟨(R (R Z995 u4 4) u52 52),(R Z5102 u84 84),(R (R Z995 u4 4) u52 52),(R (R Z995 u4 4) u52 52)⟩,⟨Z1799,(R Z5564 u109 109),Z1799,Z1799⟩,⟨(R u57 Z2940 57),(R Z6860 u4 4),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z294 u78 78),Z4446,Z7523,(R Z294 u78 78)⟩,⟨Z1203,Z5209,Z1203,Z1203⟩,⟨(R u71 Z2007 71),(R Z5679 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3388,Z6942,Z3388,Z3388⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4732 u127 127),Z7677,(R (R Z491 u78 78) u106 106)⟩,⟨Z1387,(R Z5342 u106 106),Z1387,Z1387⟩,⟨Z2244,(R (R Z5834 u109 109) u127 127),Z2244,Z2244⟩,⟨Z3611,Z7061,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z749 71),(R Z4998 u78 78),Z7829,(R u71 Z749 71)⟩,⟨Z1582,Z5441,Z1582,Z1582⟩,⟨(R u116 Z2602 116),(R Z6779 u4 4),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3822,Z7159,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4264,Z7367,(R u65 Z33 65)⟩,⟨Z1072,(R (R Z5128 u84 84) u106 106),Z1072,Z1072⟩,⟨(R (R Z1843 u4 4) u52 52),(R Z5597 u127 127),(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨(R u57 Z3021 57),Z6884,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4508,Z7552,(R u71 Z328 71)⟩,⟨(R u121 Z1265 121),(R Z5246 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u120 Z2062 120),(R (R (R Z5716 u102 102) u106 106) u127 127),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3469,Z6973,Z3469,Z3469⟩⟩,⟨⟨(R u12 Z552 12),(R Z4928 u78 78),Z7719,(R u12 Z552 12)⟩,⟨Z1403,(R Z5362 u127 127),Z1403,Z1403⟩,⟨Z2310,(R Z6719 u4 4),Z2310,Z2310⟩,⟨Z3661,Z7079,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z843 65),(R Z5027 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u64 Z1624 64),(R Z5467 u106 106),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2652,(R Z6797 u4 4),Z2652,Z2652⟩,⟨Z3864,Z7217,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4326 u102 102),Z7438,(R u65 Z69 65)⟩,⟨(R Z1123 u94 94),(R (R Z5152 u84 84) u106 106),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u116 Z1861 116),(R Z5624 u127 127),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u64 Z3077 64),Z6901,(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4583 u106 106),Z7594,(R u71 Z364 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5276 u106 106) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5752 u102 102) u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3521,Z7001,Z3521,Z3521⟩⟩,⟨⟨Z637,(R (R Z4951 u78 78) u127 127),Z7749,Z637⟩,⟨(R (R Z1441 u76 76) u84 84),Z5388,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u112 (R u110 Z2482 110) 112),(R Z6739 u4 4),(R u112 (R u110 Z2482 110) 112),(R u112 (R u110 Z2482 110) 112)⟩,⟨Z3712,Z7100,Z3712,Z3712⟩⟩,⟨⟨Z897,(R Z5059 u84 84),Z897,Z897⟩,⟨(R u65 Z1692 65),(R Z5502 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2735,(R Z6815 u4 4),Z2735,Z2735⟩,⟨(R Z4074 u78 78),Z7243,(R Z4074 u78 78),(R Z4074 u78 78)⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4383 u106 106),Z7479,(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1158 71),(R Z5188 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1931,(R Z5654 u102 102),Z1931,Z1931⟩,⟨Z3321,Z6923,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4648 u109 109) u127 127),Z7623,(R u65 Z424 65)⟩,⟨Z1363,(R Z5316 u102 102),Z1363,Z1363⟩,⟨Z2224,(R (R Z5788 u106 106) u127 127),Z2224,Z2224⟩,⟨Z3568,Z7037,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z713 7),(R Z4979 u78 78),Z7776,(R u7 Z713 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5418,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2541 121),(R Z6756 u4 4),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3776,Z7133,Z3776,Z3776⟩⟩,⟨⟨Z938,(R (R Z5080 u84 84) u109 109),Z938,Z938⟩,⟨(R (R Z1759 u102 102) u106 106),Z5530,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2838,(R Z6840 u4 4),Z2838,Z2838⟩,⟨(R Z4126 u84 84),Z7266,(R Z4126 u84 84),(R Z4126 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4196,Z7329,(R u65 Z20 65)⟩,⟨Z1044,(R (R Z5114 u84 84) u127 127),Z1044,Z1044⟩,⟨Z1813,Z5579,Z1813,Z1813⟩,⟨(R u57 Z2947 57),(R Z6865 u4 4),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4462,Z7527,(R u7 Z304 7)⟩,⟨Z1210,Z5220,Z1210,Z1210⟩,⟨(R u71 Z2016 71),Z5693,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3433,Z6950,Z3433,Z3433⟩⟩,⟨⟨Z519,(R (R Z4909 u78 78) u84 84),Z7692,Z519⟩,⟨Z1391,Z5347,Z1391,Z1391⟩,⟨(R u12 Z2251 12),Z5858,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3620,Z7065,Z3620,Z3620⟩⟩,⟨⟨(R u12 Z759 12),(R (R Z5006 u78 78) u102 102),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1591,Z5445,Z1591,Z1591⟩,⟨(R Z2634 u52 52),(R Z6783 u4 4),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3830,Z7179,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4278,Z7399,(R u1 Z41 1)⟩,⟨Z1076,(R Z5133 u84 84),Z1076,Z1076⟩,⟨(R u116 Z1847 116),(R Z5608 u106 106),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z3031 57),Z6888,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4524 u102 102) u109 109),Z7569,(R u71 Z332 71)⟩,⟨(R u121 Z1274 121),Z5252,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u120 Z2075 120),(R (R Z5724 u102 102) u127 127),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3498,Z6983,Z3498,Z3498⟩⟩,⟨⟨(R u12 Z559 12),(R Z4935 u78 78),Z7733,(R u12 Z559 12)⟩,⟨Z1407,(R Z5371 u102 102),Z1407,Z1407⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6723 u4 4),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3674,Z7084,Z3674,Z3674⟩⟩,⟨⟨(R u65 Z851 65),(R Z5042 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1640,(R Z5473 u109 109),Z1640,Z1640⟩,⟨Z2665,(R Z6801 u4 4),Z2665,Z2665⟩,⟨Z3880,Z7221,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4332 u106 106),Z7446,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5157 u84 84) u109 109),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1866,(R (R Z5631 u109 109) u127 127),Z1866,Z1866⟩,⟨(R u116 Z3117 116),Z6906,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4592 u109 109),Z7599,(R u71 Z368 71)⟩,⟨Z1322,(R Z5287 u109 109),Z1322,Z1322⟩,⟨Z2194,(R (R Z5760 u106 106) u127 127),Z2194,Z2194⟩,⟨Z3528,Z7005,Z3528,Z3528⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4955 u78 78) u102 102),Z7755,(R Z651 u109 109)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5393 u109 109),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u112 Z2489 112),(R Z6743 u4 4),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3718,Z7107,Z3718,Z3718⟩⟩,⟨⟨Z909,(R Z5064 u84 84),Z909,Z909⟩,⟨(R u65 Z1700 65),Z5509,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6821 u4 4),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R (R Z4083 u78 78) u106 106),Z7250,(R (R Z4083 u78 78) u106 106),(R (R Z4083 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4404,Z7495,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),Z5194,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5661 u102 102),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3339,Z6927,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z431 65),(R Z4690 u127 127),Z7639,(R u65 Z431 65)⟩,⟨Z1369,Z5321,Z1369,Z1369⟩,⟨Z2230,Z5802,Z2230,Z2230⟩,⟨Z3574,Z7041,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4983 u78 78) u109 109),Z7782,(R u7 Z720 7)⟩,⟨(R Z1499 u125 125),Z5425,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2548 121),(R Z6760 u4 4),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3783,Z7138,Z3783,Z3783⟩⟩,⟨⟨Z958,(R Z5086 u84 84),Z958,Z958⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5537 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2851,(R Z6844 u4 4),Z2851,Z2851⟩,⟨(R Z4142 u84 84),Z7279,(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4236,Z7347,(R u65 Z25 65)⟩,⟨Z1051,(R Z5118 u84 84),Z1051,Z1051⟩,⟨Z1817,(R Z5587 u102 102),Z1817,Z1817⟩,⟨(R u121 Z2957 121),(R Z6870 u4 4),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4468 u127 127),Z7534,(R u71 Z319 71)⟩,⟨(R u120 Z1223 120),(R Z5225 u106 106),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u71 Z2022 71),Z5700,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3446,Z6956,Z3446,Z3446⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4919 u78 78) u84 84),Z7699,(R Z540 u76 76)⟩,⟨Z1395,(R Z5352 u102 102),Z1395,Z1395⟩,⟨(R u12 Z2258 12),(R Z5865 u127 127),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3644,Z7070,Z3644,Z3644⟩⟩,⟨⟨(R u112 Z794 112),(R (R Z5012 u78 78) u106 106),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R Z1603 u127 127),(R Z5453 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u116 Z2642 116),(R Z6787 u4 4),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3840,Z7193,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4306,Z7405,(R u1 Z45 1)⟩,⟨Z1088,(R (R (R Z5138 u84 84) u102 102) u106 106),Z1088,Z1088⟩,⟨(R u116 Z1852 116),(R Z5613 u106 106),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u121 Z3046 121),Z6892,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4546 u102 102),Z7582,(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),(R Z5266 u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),(R Z5738 u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3505,Z6992,Z3505,Z3505⟩⟩,⟨⟨(R u12 (R Z571 u4 4) 12),(R Z4940 u78 78),Z7737,(R u12 (R Z571 u4 4) 12)⟩,⟨(R u12 Z1411 12),(R Z5376 u106 106),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R Z2423 u48 48),(R Z6727 u4 4),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3690,Z7089,Z3690,Z3690⟩⟩,⟨⟨Z864,(R Z5047 u78 78),Z864,Z864⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5480 u127 127),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6807 u4 4),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3939,Z7227,Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4348,Z7454,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5164 u84 84) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1894,(R Z5642 u127 127),Z1894,Z1894⟩,⟨(R u64 Z3221 64),Z6912,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z387,(R Z4618 u127 127),Z7604,Z387⟩,⟨(R Z1338 u122 122),Z5301,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2207,(R Z5775 u106 106),Z2207,Z2207⟩,⟨Z3534,Z7012,Z3534,Z3534⟩⟩,⟨⟨Z663,(R Z4961 u78 78),Z7762,Z663⟩,⟨(R (R Z1470 u30 30) u61 61),Z5404,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u112 Z2498 112),(R Z6748 u4 4),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3737,Z7122,Z3737,Z3737⟩⟩,⟨⟨(R Z913 u84 84),(R Z5071 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1706,Z5516,Z1706,Z1706⟩,⟨Z2761,(R Z6828 u4 4),Z2761,Z2761⟩,⟨(R (R Z4092 u78 78) u109 109),Z7256,(R (R Z4092 u78 78) u109 109),(R (R Z4092 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4419 u127 127),Z7506,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),Z5199,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1986 7),(R Z5667 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3375,Z6934,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z452 12),Z4702,Z7654,(R u12 Z452 12)⟩,⟨Z1374,(R Z5326 u127 127),Z1374,Z1374⟩,⟨Z2235,(R Z5810 u127 127),Z2235,Z2235⟩,⟨Z3589,Z7047,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z733 71),(R Z4989 u78 78),Z7795,(R u71 Z733 71)⟩,⟨Z1560,Z5431,Z1560,Z1560⟩,⟨Z2560,(R Z6767 u4 4),Z2560,Z2560⟩,⟨Z3789,Z7145,Z3789,Z3789⟩⟩,⟨⟨(R Z968 u84 84),(R Z5090 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1777,(R (R Z5543 u106 106) u109 109),Z1777,Z1777⟩,⟨(R u120 Z2857 120),(R Z6849 u4 4),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R (R Z4150 u84 84) u106 106),Z7298,(R (R Z4150 u84 84) u106 106),(R (R Z4150 u84 84) u106 106)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38664 ok38664)
