import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s17856 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117002666804314156) (lf 90117) (lf 90117)) (node (lf 1351106279510409228) (lf 7674755336560062316552) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 118761551593620) (lf 3490139)) (node (node (lf 1663115) (lf 1117024657037197370) (lf 1663115) (lf 1663115)) (node (lf 105015642742935) (lf 7969885229540465754124) (lf 105015642742935) (lf 105015642742935)) (lf 135805189808295) (lf 9328656428)) (node (node (lf 84023517438318590189256710) (lf 8855473093253559795784) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 125907840344261) (lf 7674755344256643710998) (lf 125907840344261) (lf 125907840344261)) (lf 62129454063665) (lf 1117019160754192486)) (node (node (lf 11476983971) (lf 6124994647185017716744) (lf 11476983971) (lf 11476983971)) (node (lf 50033081294923) (lf 828759095439196208) (lf 50033081294923) (lf 50033081294923)) (lf 3195157) (lf 5771722780))) (node (node (node (lf 1204359) (lf 1116992771199549494) (lf 1204359) (lf 1204359)) (node (lf 11745452199) (lf 7674512144379207122956) (lf 11745452199) (lf 11745452199)) (lf 16711885013) (lf 3309935)) (node (node (lf 1433745) (lf 1080980466318344256) (lf 1433745) (lf 1433745)) (node (lf 4362543129) (lf 6051252713483388846100) (lf 4362543129) (lf 4362543129)) (lf 7047274569) (lf 109960491499578)) (node (node (lf 18143619751945) (lf 1117009263874228308) (lf 18143619751945) (lf 18143619751945)) (node (lf 56630687899719) (lf 882790196339834906) (lf 56630687899719) (lf 56630687899719)) (lf 135255098540210) (lf 116553870049304)) (node (node (lf 56628540203047) (lf 6125039683181291503624) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495237412451287052) (lf 882809987549134910) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3227943) (lf 128649974513692))) (node (node (node (lf 11074084997) (lf 9150485880549023481910) (lf 11074084997) (lf 11074084997)) (node (lf 131953275027600) (lf 6493947545257412608012) (lf 131953275027600) (lf 131953275027600)) (lf 15504023779) (lf 3383707)) (node (node (lf 11879456909) (lf 1117019159478976576) (lf 11879456909) (lf 11879456909)) (node (lf 11732417495893667069982) (lf 7674728321559367811092) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 131407411962059) (lf 128652189450304)) (node (node (lf 85231410240267290920763402) (lf 8855473108646722584676) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 57729796874311) (lf 747687705076613156) (lf 57729796874311) (lf 57729796874311)) (lf 8121032793) (lf 126450682822680)) (node (node (lf 7046897703) (lf 7010510420318724866056) (lf 7046897703) (lf 7046897703)) (node (lf 12396576851988690042896) (lf 972891875701358672) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3522875) (lf 136347495612444))) (node (node (node (lf 1122313) (lf 136347495432250) (lf 1122313) (lf 1122313)) (node (lf 1515669) (lf 7674566187574735667212) (lf 1515669) (lf 1515669)) (lf 15369781412) (lf 9328869400)) (node (node (lf 14161191059) (lf 8855392028460266979400) (lf 14161191059) (lf 14161191059)) (node (lf 13624729795) (lf 6125057705276382412822) (lf 13624729795) (lf 13624729795)) (lf 16175194347) (lf 1053954472319729740)) (node (node (lf 2080595991) (lf 7010393326728413020168) (lf 2080595991) (lf 2080595991)) (node (lf 119310502125765) (lf 7453277330577507614758) (lf 119310502125765) (lf 119310502125765)) (lf 3449251) (lf 1117009263874179096)) (node (node (lf 58827831877675) (lf 7674674271766769500168) (lf 58827831877675) (lf 58827831877675)) (lf 6107603027) (lf 3178833) (lf 109955995140140)))) (node (node (node (node (lf 286731) (lf 1117004865827602476) (lf 286731) (lf 286731)) (node (lf 4228259887) (lf 5534689831825006821388) (lf 4228259887) (lf 4228259887)) (lf 1777753) (lf 3391845)) (node (node (lf 80999653353768227677749252) (lf 109957203165248) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9076653869361651925158) (lf 6789077440436839301140) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1108012517094375590) (lf 126450682658827)) (node (node (lf 10134634630) (lf 9150666034429723279432) (lf 10134634630) (lf 10134634630)) (node (lf 125907571875973) (lf 6125039693076896153626) (lf 125907571875973) (lf 125907571875973)) (lf 16175186096) (lf 100059182235672)) (node (node (lf 15235113123) (lf 7010438362724686807048) (lf 15235113123) (lf 15235113123)) (node (lf 129206375243971) (lf 7969930285327948841008) (lf 129206375243971) (lf 129206375243971)) (lf 3293463) (lf 136347495268380))) (node (node (node (lf 1597579) (lf 100061330014262) (lf 1597579) (lf 1597579)) (node (lf 16040452263) (lf 5682272791614206427148) (lf 16040452263) (lf 16040452263)) (lf 190221619183642) (lf 3424627)) (node (node (lf 1187857) (lf 128649974693952) (lf 1187857) (lf 1187857)) (node (lf 16711622839) (lf 7010483405318030360596) (lf 16711622839) (lf 16711622839)) (lf 66527500738633) (lf 128652189450298)) (node (node (lf 48932092846101) (lf 9150639019429028773972) (lf 48932092846101) (lf 48932092846101)) (node (lf 127007083520195) (lf 7674638256163890004000) (lf 127007083520195) (lf 127007083520195)) (lf 8121147447) (lf 900819985864507416)) (node (node (lf 1035923583015338118) (lf 7969714090555602108424) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 936861435992506508) (lf 7969885260326791331908) (lf 936861435992506508) (lf 936861435992506508)) (lf 3522857) (lf 109956934729756))) (node (node (node (lf 13221601413) (lf 1035927976699150390) (lf 13221601413) (lf 13221601413)) (node (lf 1499315) (lf 7305604284502109274124) (lf 1499315) (lf 1499315)) (lf 15772475619) (lf 9328361496)) (node (node (lf 14026940553) (lf 7822338331533634011208) (lf 14026940553) (lf 14026940553)) (node (lf 35738356228145) (lf 7674755343157132083220) (lf 35738356228145) (lf 35738356228145)) (lf 130857656139946) (lf 136348770959424)) (node (node (lf 10403070090) (lf 9150666049822886068324) (lf 10403070090) (lf 10403070090)) (node (lf 57729259986953) (lf 6789194542823244169252) (lf 57729259986953) (lf 57729259986953)) (lf 16712122584) (lf 954873077803057176)) (node (node (lf 7046832165) (lf 7969741112153366380552) (lf 7046832165) (lf 7046832165)) (lf 12396716465226405969936) (lf 3522881) (lf 1080989262411497500))) (node (node (node (lf 900799099506311300) (lf 109957203165242) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1499191) (lf 7453232280287582666764) (lf 1499191) (lf 1499191)) (lf 1892455) (lf 128652189450264)) (node (node (lf 12013756563) (lf 1080973869248593992) (lf 12013756563) (lf 12013756563)) (node (lf 15235375299) (lf 7010510428015306260502) (lf 15235375299) (lf 15235375299)) (lf 16040943847) (lf 126453166162006)) (node (node (lf 35736342732825) (lf 7674476113383164837896) (lf 35736342732825) (lf 35736342732825)) (node (lf 119310502125705) (lf 828753597881057318) (lf 119310502125705) (lf 119310502125705)) (lf 3211529) (lf 128649974726680)) (node (node (lf 129204361715875) (lf 7453340364479616499720) (lf 129204361715875) (lf 129204361715875)) (lf 116562394103954) (lf 3375445) (lf 125351036977196)))) (node (node (node (node (lf 548899) (lf 136347495645228) (lf 548899) (lf 548899)) (node (lf 7449468971) (lf 6124985642184786214924) (lf 7449468971) (lf 7449468971)) (lf 66526426882121) (lf 3539301)) (node (node (lf 918813498284261508) (lf 1080973869248479296) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9076653868811560468630) (lf 6125012668180596998164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 66527500755045) (lf 100064618348598)) (node (node (lf 31337759301653) (lf 1117004865827684428) (lf 31337759301653) (lf 31337759301653)) (node (lf 125908377182341) (lf 7231844337501482516506) (lf 125908377182341) (lf 125908377182341)) (lf 811091) (lf 125351036682264)) (node (node (lf 3020201989) (lf 7969669054559328321544) (lf 3020201989) (lf 3020201989)) (node (lf 128656485138570) (lf 7969876246530466807864) (lf 128656485138570) (lf 128656485138570)) (lf 3195163) (lf 1116992771199516700))) (node (node (node (lf 7158066364012550996100) (lf 1080963973643763766) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288702993) (lf 6493929530858903093260) (lf 3288702993) (lf 3288702993)) (lf 1777825) (lf 3375481)) (node (node (lf 2214731785) (lf 131948912263232) (lf 2214731785) (lf 2214731785)) (node (lf 32439015923739) (lf 7969714097152671875092) (lf 32439015923739) (lf 32439015923739)) (lf 8121098345) (lf 109960491499584)) (node (node (lf 48932092846089) (lf 1080990361923141718) (lf 48932092846089) (lf 48932092846089)) (node (lf 126457260597382) (lf 7969822190140798730272) (lf 126457260597382) (lf 126457260597382)) (lf 2040055) (lf 112155286781976)) (node (node (lf 3288653861) (lf 6493992579054663139336) (lf 3288653861) (lf 3288653861)) (node (lf 5436465227) (lf 8781560013969997512772) (lf 5436465227) (lf 5436465227)) (lf 3522861) (lf 1080973869248479260))) (node (node (node (lf 73735) (lf 9150639002936354357302) (lf 73735) (lf 73735)) (node (lf 12282388627) (lf 6051252709085342334988) (lf 12282388627) (lf 12282388627)) (lf 15772442787) (lf 9060220952)) (node (node (lf 7674638256168252833928) (lf 8633995070778330677320) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11806208975238511067168) (lf 6272586621870053474326) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 1957999) (lf 109960491647048)) (node (node (lf 18143888187405) (lf 5460866824533992112136) (lf 18143888187405) (lf 18143888187405)) (node (lf 57730333745221) (lf 828752498369429540) (lf 57730333745221) (lf 57730333745221)) (lf 1958079) (lf 1080973869248479256)) (node (node (lf 3825606665) (lf 7010528434717234380808) (lf 3825606665) (lf 3825606665)) (lf 14027432081) (lf 3260743) (lf 1117021358502264860))) (node (node (node (lf 1138699) (lf 1080973869248479290) (lf 1138699) (lf 1138699)) (node (lf 93696104703966975552176150) (lf 7969759128750899150860) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 65428391780423) (lf 100064886702108)) (node (node (lf 46731190542357) (lf 1053952271081750600) (lf 46731190542357) (lf 46731190542357)) (node (lf 55531042054213) (lf 7231952421693516349462) (lf 55531042054213) (lf 55531042054213)) (lf 1974385) (lf 128652189450330)) (node (node (lf 1319056) (lf 5682263782215928414216) (lf 1319056) (lf 1319056)) (node (lf 119311039013001) (lf 6789194546121779052586) (lf 119311039013001) (lf 119311039013001)) (lf 3195149) (lf 1080989262411497496)) (node (node (lf 128654337392778) (lf 7674728314962298044424) (lf 128654337392778) (lf 128654337392778)) (lf 1531272257522401300) (lf 3490133) (lf 136347495432236)))) (node (node (node (node (lf 1204357) (lf 1117024657037197356) (lf 1204357) (lf 1204357)) (node (lf 11879702699) (lf 7010429357724455305228) (lf 11879702699) (lf 11879702699)) (lf 48933972287513) (lf 3441003)) (node (node (lf 647199) (lf 1117004865827602496) (lf 647199) (lf 647199)) (node (lf 66524816023607) (lf 7231817312605183361044) (lf 66524816023607) (lf 66524816023607)) (lf 62129454243913) (lf 1080963975456096310)) (node (node (lf 48930482233367) (lf 9150639015030982262860) (lf 48930482233367) (lf 48930482233367)) (node (lf 8412670170696942895236) (lf 7969714100451206758426) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2023603) (lf 136347495137304)) (node (node (lf 15369281669) (lf 6125012661583527231496) (lf 15369281669) (lf 15369281669)) (node (lf 42336231399437) (lf 891813888269008952) (lf 42336231399437) (lf 42336231399437)) (lf 3178785) (lf 5771886620))) (node (node (node (lf 1409392645) (lf 8412616117599299239990) (lf 1409392645) (lf 1409392645)) (node (lf 11879694480) (lf 5903651734897633214476) (lf 11879694480) (lf 11879694480)) (lf 1859683) (lf 3506553)) (node (node (lf 5436088337) (lf 1080989262411497536) (lf 5436088337) (lf 5436088337)) (node (lf 1564735) (lf 7453277320681902964756) (lf 1564735) (lf 1564735)) (lf 61030076604459) (lf 9328869440)) (node (node (lf 1269787) (lf 1117018059967332442) (lf 1269787) (lf 1269787)) (node (lf 48933166964805) (lf 6494001601647080685604) (lf 48933166964805) (lf 48933166964805)) (lf 2023607) (lf 116553870213144)) (node (node (lf 3825606695) (lf 738665112659066888) (lf 3825606695) (lf 3825606695)) (node (lf 7449731147) (lf 1071964470836527172) (lf 7449731147) (lf 7449731147)) (lf 3391803) (lf 116554004594716))) (node (node (node (lf 1122439) (lf 125351036977210) (lf 1122439) (lf 1122439)) (node (lf 1466533) (lf 7010483400919983849484) (lf 1466533) (lf 1466533)) (lf 1603338648727339044) (lf 112159514787864)) (node (node (lf 1812127763) (lf 954873078205808712) (lf 1812127763) (lf 1812127763)) (node (lf 13356277955) (lf 7010483406417541988374) (lf 13356277955) (lf 13356277955)) (lf 110620845065368920025317422) (lf 1117002667811340360)) (node (node (lf 1279039888305586188) (lf 6051162634893771505672) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 48933703852041) (lf 972867686445547556) (lf 48933703852041) (lf 48933703852041)) (lf 925761) (lf 1117004865827602456)) (node (node (lf 10920940896786848202788) (lf 7305703361494888349704) (lf 10920940896786848202788) (lf 10920940896786848202788)) (lf 16174948497) (lf 3195211) (lf 1116992771199516716))) (node (node (node (lf 614411) (lf 136347495645242) (lf 614411) (lf 614411)) (node (lf 101717107859607) (lf 792710507210866700) (lf 101717107859607) (lf 101717107859607)) (lf 131407143526567) (lf 109960491499548)) (node (node (lf 116558232961156) (lf 8634103157169387765832) (lf 116558232961156) (lf 116558232961156)) (node (lf 117111747289283) (lf 7969822184643240591382) (lf 117111747289283) (lf 117111747289283)) (lf 7584211025) (lf 1117018061242564708)) (node (node (lf 11208532131) (lf 7674512142180183867400) (lf 11208532131) (lf 11208532131)) (node (lf 972888033719779464) (lf 828755796904312874) (lf 972888033719779464) (lf 972888033719779464)) (lf 3244303) (lf 4295327772)) (node (node (lf 24741897609229) (lf 7674737322161552801800) (lf 24741897609229) (lf 24741897609229)) (lf 119311307415701) (lf 3359067) (lf 109957203165228))))) (node (node (node (node (node (lf 155653) (lf 1026932871938015276) (lf 155653) (lf 155653)) (node (lf 1433647) (lf 7969930263337716285448) (lf 1433647) (lf 1433647)) (lf 48934106488855) (lf 3318163)) (node (node (lf 1155085) (lf 918844280247222336) (lf 1155085) (lf 1155085)) (node (lf 135802505322663) (lf 7969930265536739541004) (lf 135802505322663) (lf 135802505322663)) (lf 1108016365720846534) (lf 109960491499564)) (node (node (lf 84023517546404981246148614) (lf 9150620998433449492552) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 112713432342661) (lf 936831192845123606) (lf 112713432342661) (lf 112713432342661)) (lf 7583965233) (lf 1117021359777448042)) (node (node (lf 12013854883) (lf 6272568599774962565128) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 7453367408067613327408) (lf 58829979623499) (lf 58829979623499)) (lf 3162391) (lf 125351036813340))) (node (node (node (lf 1597575) (lf 900819985864589366) (lf 1597575) (lf 1597575)) (node (lf 12819226795) (lf 7969660049559096819724) (lf 12819226795) (lf 12819226795)) (lf 16711885001) (lf 3482023)) (node (node (lf 1433739) (lf 1117009263874179136) (lf 1433739) (lf 1433739)) (node (lf 8120705081) (lf 6125039689778361270292) (lf 8120705081) (lf 8120705081)) (lf 66528037642341) (lf 112159514787898)) (node (node (lf 31338296188949) (lf 9150611997831264501844) (lf 31338296188949) (lf 31338296188949)) (node (lf 98530627489893313900199942) (lf 909811794104107034) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2023543) (lf 5771722776)) (node (node (lf 88859811120685952352403462) (lf 6789122469836043321352) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082885) (lf 891817186803892286) (lf 114912724082885) (lf 114912724082885)) (lf 3260711) (lf 131948912050204))) (node (node (node (lf 13221568645) (lf 9150503894947532996662) (lf 13221568645) (lf 13221568645)) (node (lf 16107577488) (lf 6789095450437302304780) (lf 16107577488) (lf 16107577488)) (lf 15772459235) (lf 9059893259)) (node (node (lf 14026940557) (lf 1080992560946430016) (lf 14026940557) (lf 14026940557)) (node (lf 11732412989545260630046) (lf 7674737328758622568468) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 131407411765419) (lf 131950455947328)) (node (node (lf 85232590831888008332066826) (lf 9150621013826612281444) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 44535120453641) (lf 6494019616045590200356) (lf 44535120453641) (lf 44535120453641)) (lf 8120901689) (lf 128649974513688)) (node (node (lf 7046750217) (lf 7305658325498614562824) (lf 7046750217) (lf 7046750217)) (lf 101553901283135817486237712) (lf 3277119) (lf 126450683035676))) (node (node (node (lf 4899151881) (lf 918844280247222330) (lf 4899151881) (lf 4899151881)) (node (lf 12416491669) (lf 7969714092754625363980) (lf 12416491669) (lf 12416491669)) (lf 125909249589412) (lf 125353386082328)) (node (node (lf 10403111059) (lf 9150539933640156676168) (lf 10403111059) (lf 10403111059)) (node (lf 14161600707) (lf 6272631657866327261206) (lf 14161600707) (lf 14161600707)) (lf 132507192090799) (lf 1117004867103031372)) (node (node (lf 4228112411) (lf 7231754255613330292744) (lf 4228112411) (lf 4228112411)) (node (lf 110514274869385) (lf 7969786164642314584102) (lf 110514274869385) (lf 110514274869385)) (lf 3514795) (lf 125351037157400)) (node (node (lf 58827831894059) (lf 7969822176946659196936) (lf 58827831894059) (lf 58827831894059)) (lf 6107619411) (lf 3211601) (lf 112155286831148)))) (node (node (node (node (lf 548875) (lf 116554004594732) (lf 548875) (lf 548875)) (node (lf 7449485359) (lf 5682263784414951669772) (lf 7449485359) (lf 7449485359)) (lf 48934106603593) (lf 3424613)) (node (node (lf 81000833945388945089052676) (lf 1026930672914726976) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9076653869361651925142) (lf 7969669061156398088212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1108016365720617126) (lf 128652189450284)) (node (node (lf 12215050374) (lf 8412670172889455689804) (lf 12215050374) (lf 12215050374)) (node (lf 125908377247941) (lf 6272613645666841002010) (lf 125908377247941) (lf 125908377247941)) (lf 132507124760752) (lf 3892543512)) (node (node (lf 8338730055520019054755) (lf 7305586267904576503816) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112163810721930) (lf 972874283515314224) (lf 112163810721930) (lf 112163810721930)) (lf 3326231) (lf 100059853537308))) (node (node (node (lf 1335443) (lf 1026920777310011446) (lf 1335443) (lf 1335443)) (node (lf 16040583343) (lf 6051207673089068548108) (lf 16040583343) (lf 16040583343)) (lf 190221619118106) (lf 3506547)) (node (node (lf 2214731789) (lf 131948912230464) (lf 2214731789) (lf 2214731789)) (node (lf 16644513974) (lf 7231844334202947633172) (lf 16644513974) (lf 16644513974)) (lf 8121032805) (lf 131950724382778)) (node (node (lf 31338296188937) (lf 9150666041026793046100) (lf 31338296188937) (lf 31338296188937)) (node (lf 109964519030918) (lf 792721502327144480) (lf 109964519030918) (lf 109964519030918)) (lf 7986798679) (lf 1053942375476805656)) (node (node (lf 1035927981061849222) (lf 720650714149552136) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114362968260748) (lf 891820485338775620) (lf 114362968260748) (lf 114362968260748)) (lf 3195179) (lf 109957203165212))) (node (node (node (lf 13221666949) (lf 1053942375477100598) (lf 13221666949) (lf 13221666949)) (node (lf 1466531) (lf 7674539165976971395084) (lf 1466531) (lf 1466531)) (lf 15504007363) (lf 9328492568)) (node (node (lf 11879587985) (lf 918844281186779208) (lf 11879587985) (lf 11879587985)) (node (lf 35738356228129) (lf 936830093333495828) (lf 35738356228129) (lf 35738356228129)) (lf 130857655943338) (lf 918844284475113544)) (node (node (lf 18143888236565) (lf 9150639029324633423974) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933703852101) (lf 7305703376888051138596) (lf 48933703852101) (lf 48933703852101)) (lf 16712122552) (lf 109956934729752)) (node (node (lf 3825508361) (lf 747672311913824264) (lf 3825508361) (lf 3825508361)) (lf 14027432137) (lf 3547567) (lf 1117018059967332380))) (node (node (node (lf 900799099506311300) (lf 1026930672914726970) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 34638307581975) (lf 6494019602851450667020) (lf 34638307581975) (lf 34638307581975)) (lf 61029942616135) (lf 131950455947288)) (node (node (lf 14161240211) (lf 1117002666804428872) (lf 14161240211) (lf 14161240211)) (node (lf 1613893) (lf 6494019608349008805910) (lf 1613893) (lf 1613893)) (lf 16040943791) (lf 131950724382806)) (node (node (lf 87045020344130017658339344) (lf 7969624018563054534664) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 119311039013061) (lf 882796793409601574) (lf 119311039013061) (lf 119311039013061)) (lf 3227913) (lf 136347495645208)) (node (node (lf 95668988559498) (lf 855758702970912776) (lf 95668988559498) (lf 95668988559498)) (lf 1531272257522516036) (lf 3391829) (lf 126450682822700)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117018059967332396) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228243495) (lf 6272559594774731063308) (lf 4228243495) (lf 4228243495)) (lf 48934106505241) (lf 3408231)) (node (node (lf 112159850864778) (lf 1117002666804314176) (lf 112159850864778) (lf 112159850864778)) (node (lf 1515577) (lf 6272586620770541846548) (lf 1515577) (lf 1515577)) (lf 57731273498697) (lf 100064886784054)) (node (node (lf 48929945346069) (lf 1117004865827717196) (lf 48929945346069) (lf 48929945346069)) (node (lf 8412670172896167502018) (lf 7305631313796454940698) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1666396739890462770) (lf 126450682527768)) (node (node (lf 6778363941) (lf 675614717875765256) (lf 6778363941) (lf 6778363941)) (node (lf 1679437) (lf 882806689014251576) (lf 1679437) (lf 1679437)) (lf 3277083) (lf 136347495383068))) (node (node (node (lf 872488965) (lf 1116992771199598646) (lf 872488965) (lf 872488965)) (node (lf 7583703085) (lf 7231799293808627335180) (lf 7583703085) (lf 7583703085)) (lf 1712289) (lf 3408249)) (node (node (lf 3288473609) (lf 136347495645248) (lf 3288473609) (lf 3288473609)) (node (lf 1414164371814629418) (lf 720657311219318804) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 7584161865) (lf 112159514787904)) (node (node (lf 84628054252200188107210772) (lf 1117019159478976598) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 126457193447558) (lf 828750299346173984) (lf 126457193447558) (lf 126457193447558)) (lf 16712130791) (lf 136347495383064)) (node (node (lf 3825524773) (lf 6789140484234552836104) (lf 3825524773) (lf 3825524773)) (node (lf 5436465223) (lf 7969930296323065118788) (lf 5436465223) (lf 5436465223)) (lf 3359031) (lf 1117002666804314140))) (node (node (node (lf 188423) (lf 9150666024534118629430) (lf 188423) (lf 188423)) (node (lf 1515699) (lf 6125039685380314759180) (lf 1515699) (lf 1515699)) (lf 8634112179769926238370) (lf 109960223064088)) (node (node (lf 1204243) (lf 8855355999663247949896) (lf 1204243) (lf 1204243)) (node (lf 1597507) (lf 7010456384819777716246) (lf 1597507) (lf 1597507)) (lf 62129856929895) (lf 1026930675532202056)) (node (node (lf 1279039888305635348) (lf 5534653800828964536328) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 48933166948361) (lf 7674737337554715590692) (lf 48933166948361) (lf 48933166948361)) (lf 16510730430) (lf 1117002666804314136)) (node (node (lf 7046897713) (lf 7305676339897124077576) (lf 7046897713) (lf 7046897713)) (lf 16174948553) (lf 3293511) (lf 1117024657037197340))) (node (node (node (lf 106507) (lf 1117002666804314170) (lf 106507) (lf 106507)) (node (lf 101717107957927) (lf 765688909446594572) (lf 101717107957927) (lf 101717107957927)) (lf 61029808136231) (lf 9328607260)) (node (node (lf 10182728842672787832836) (lf 1080973869248626760) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 55531042086981) (lf 7305739397988488773654) (lf 55531042086981) (lf 55531042086981)) (lf 7584211049) (lf 136348770959450)) (node (node (lf 1335331) (lf 5903624711100845686792) (lf 1335331) (lf 1335331)) (node (lf 972891882211819716) (lf 7969786166841337839658) (lf 972891882211819716) (lf 972891882211819716)) (lf 3293453) (lf 1117018059967332376)) (node (node (lf 1053937981793255562) (lf 7969876220142187741192) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 119311307530437) (lf 3359063) (lf 918844280247222316)))) (node (node (node (node (lf 1335429) (lf 100059853570102) (lf 1335429) (lf 1335429)) (node (lf 11879702695) (lf 7231790286609372577804) (lf 11879702695) (lf 11879702695)) (lf 66526426865689) (lf 3457387)) (node (node (lf 81605370723245044590002182) (lf 116554004594752) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3825655833) (lf 7305604288900155785236) (lf 3825655833) (lf 3825655833)) (lf 7584161895) (lf 1116992772206690358)) (node (node (lf 31337759301641) (lf 9150666036628746534988) (lf 31337759301641) (lf 31337759301641)) (node (lf 8412670172895966150788) (lf 6494019610548032061466) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1859795) (lf 4295327768)) (node (node (lf 125355399856260) (lf 7010456377123196321800) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388872717) (lf 909828286778523704) (lf 44535388872717) (lf 44535388872717)) (lf 3211553) (lf 6040322076))) (node (node (node (lf 2483134469) (lf 8486403093894271664182) (lf 2483134469) (lf 2483134469)) (node (lf 16107577518) (lf 6051225687487578062860) (lf 16107577518) (lf 16107577518)) (lf 6913040483) (lf 3187075)) (node (node (lf 5436219409) (lf 1117018059967332416) (lf 5436219409) (lf 5436219409)) (node (lf 35738356244535) (lf 8781442893991406600212) (lf 35738356244535) (lf 35738356244535)) (lf 1630363545429098570) (lf 125353654517824)) (node (node (lf 32437673631771) (lf 1117019159478976602) (lf 32437673631771) (lf 32437673631771)) (node (lf 57729259987013) (lf 6789149506826970382372) (lf 57729259987013) (lf 57729259987013)) (lf 16577781943) (lf 5771886616)) (node (node (lf 3288653833) (lf 6272640657369000624136) (lf 3288653833) (lf 3288653833)) (node (lf 7449731143) (lf 7969930297422576746566) (lf 7449731143) (lf 7449731143)) (lf 3440955) (lf 116554273030172))) (node (node (node (lf 1237127) (lf 126450682822714) (lf 1237127) (lf 1237127)) (node (lf 1466517) (lf 7231844329804901122060) (lf 1466517) (lf 1466517)) (lf 1603338648727093284) (lf 116557292929048)) (node (node (lf 10134659219) (lf 8412670170690432434248) (lf 10134659219) (lf 10134659219)) (node (lf 13624713411) (lf 7231844335302459260950) (lf 13624713411) (lf 13624713411)) (lf 13503521126143398363182) (lf 1117002668079775816)) (node (node (lf 2214846491) (lf 6124949611188743929864) (lf 2214846491) (lf 2214846491)) (node (lf 57729796874249) (lf 6789167522324991524902) (lf 57729796874249) (lf 57729796874249)) (lf 3195139) (lf 116554004594712)) (node (node (lf 10920940896786177097736) (lf 7969786148149640167432) (lf 10920940896786177097736) (lf 10920940896786177097736)) (lf 1080978823225868432) (lf 3342667) (lf 4295442476))) (node (node (node (lf 1155211) (lf 1117018059967332410) (lf 1155211) (lf 1155211)) (node (lf 135802102669479) (lf 7453313345080875483148) (lf 135802102669479) (lf 135802102669479)) (lf 127008828350631) (lf 9328869404)) (node (node (lf 1237015) (lf 8855464086054305038408) (lf 1237015) (lf 1237015)) (node (lf 125907840311491) (lf 828744801788035094) (lf 125907840311491) (lf 125907840311491)) (lf 62129856716849) (lf 1053968765970890854)) (node (node (lf 11476967587) (lf 7969660047360073564168) (lf 11476967587) (lf 11476967587)) (node (lf 972891882211819656) (lf 882798992432857130) (lf 972891882211819656) (lf 972891882211819656)) (lf 3260687) (lf 109955994976284)) (node (node (lf 26941055082509) (lf 7969885227341442498568) (lf 26941055082509) (lf 26941055082509)) (lf 118761551708356) (lf 3391835) (lf 1026930672914726956))))) (node (node (node (node (node (lf 548869) (lf 1035940071326973996) (lf 548869) (lf 548869)) (node (lf 3288719403) (lf 936823496263729160) (lf 3288719403) (lf 3288719403)) (lf 12618104419557713788998) (lf 3514795)) (node (node (lf 42333143932933) (lf 954873077803057216) (lf 42333143932933) (lf 42333143932933)) (node (lf 135801968320663) (lf 5682272796012252938260) (lf 135801968320663) (lf 135801968320663)) (lf 1108016365720846502) (lf 9328869420)) (node (node (lf 84023517546408279781031942) (lf 8855491107652069310536) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 125908377215173) (lf 972859989864153110) (lf 125908377215173) (lf 125908377215173)) (lf 132507191877809) (lf 1117024658312331376)) (node (node (lf 15235080355) (lf 6493929528659879837704) (lf 15235080355) (lf 15235080355)) (node (lf 99739700883462732043010058) (lf 882802290967740464) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3227927) (lf 126450682658844))) (node (node (node (lf 1204363) (lf 918834384642506806) (lf 1204363) (lf 1204363)) (node (lf 16040452267) (lf 666609717644263436) (lf 16040452267) (lf 16040452267)) (lf 136354006204616) (lf 3359091)) (node (node (lf 1433735) (lf 6040502336) (lf 1433735) (lf 1433735)) (node (lf 66524816023577) (lf 6272613642368306118676) (lf 66524816023577) (lf 66524816023577)) (lf 62129454227529) (lf 9328869434)) (node (node (lf 31337759285257) (lf 8855473099850629562452) (lf 31337759285257) (lf 31337759285257)) (node (lf 98531217785703672605851654) (lf 936833391868379162) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8121147495) (lf 136347495268376)) (node (node (lf 127005875298467) (lf 7305631303900850290696) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724033677) (lf 936853183077679166) (lf 114912724033677) (lf 114912724033677)) (lf 3309863) (lf 136347495432220))) (node (node (node (lf 10000375941) (lf 8634031089679745056822) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 7010456379322219577356) (lf 1466419) (lf 1466419)) (lf 15369789635) (lf 136348770959367)) (node (node (lf 10805715081) (lf 1117021358502264896) (lf 10805715081) (lf 10805715081)) (node (lf 12819292335) (lf 7969885233938512265236) (lf 12819292335) (lf 12819292335)) (lf 129207851638955) (lf 131950724382784)) (node (node (lf 10403070090) (lf 8855491123045232099428) (lf 10403070090) (lf 10403070090)) (node (lf 57730333745223) (lf 7969759141945038684196) (lf 57730333745223) (lf 57730333745223)) (lf 13872496543862660726840) (lf 131948912050200)) (node (node (lf 3825606693) (lf 7453232278088559411208) (lf 3825606693) (lf 3825606693)) (lf 12396716465226540220432) (lf 3309887) (lf 136347495645212))) (node (node (node (lf 79791760533807327459983364) (lf 954873077803057210) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1351829) (lf 7969732107153134878732) (lf 1351829) (lf 1351829)) (lf 125909249589412) (lf 126452897726488)) (node (node (lf 12013723795) (lf 109957203279944) (lf 12013723795) (lf 12013723795)) (node (lf 15235342531) (lf 6493992586751244533782) (lf 15235342531) (lf 15235342531)) (lf 16175194343) (lf 1117009264881107028)) (node (node (lf 4228112407) (lf 7305541231908302716936) (lf 4228112407) (lf 4228112407)) (node (lf 119311039013063) (lf 792724800862027814) (lf 119311039013063) (lf 119311039013063)) (lf 3383707) (lf 131948912230424)) (node (node (lf 58827831861283) (lf 828737105206640648) (lf 58827831861283) (lf 58827831861283)) (lf 14295916739) (lf 3244369) (lf 116553870213164)))) (node (node (node (node (lf 286739) (lf 1117009263874179116) (lf 286739) (lf 286739)) (node (lf 3154468903) (lf 5903624713299868942348) (lf 3154468903) (lf 3154468903)) (lf 66526426882133) (lf 3457381)) (node (node (lf 81000834017453136398098442) (lf 1035937872303685696) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 9076626847213796245654) (lf 675621314945531924) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 9076870067985174806694) (lf 131950724382764)) (node (node (lf 18143619768341) (lf 8855392030659290234956) (lf 18143619768341) (lf 18143619768341)) (node (lf 117111747289221) (lf 6789122479731647971354) (lf 117111747289221) (lf 117111747289221)) (lf 132507124760752) (lf 4295196696)) (node (node (lf 1351717) (lf 7453160220494521352200) (lf 1351717) (lf 1351717)) (node (lf 128656552321162) (lf 7305793459875714990136) (lf 128656552321162) (lf 128656552321162)) (lf 3408153) (lf 900819985864507420))) (node (node (node (lf 1597587) (lf 1035927976698970166) (lf 1597587) (lf 1597587)) (node (lf 1450033) (lf 6124994649384040972300) (lf 1450033) (lf 1450033)) (lf 1558295504352788506) (lf 3539315)) (node (node (lf 3288473613) (lf 136347495612480) (lf 3288473613) (lf 3288473613)) (node (lf 34638576115739) (lf 7305631310497920057364) (lf 34638576115739) (lf 34638576115739)) (lf 7047258185) (lf 136348770959418)) (node (node (lf 48930482233353) (lf 136347495645270) (lf 48930482233353) (lf 48930482233353)) (node (lf 1035937878814244998) (lf 8781442900588476366880) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7986798647) (lf 1116992771199516696)) (node (node (lf 1035927981531652230) (lf 6125057697579801018376) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 112713499443340) (lf 7674755369545411149892) (lf 112713499443340) (lf 112713499443340)) (lf 3391789) (lf 1026930672914726940))) (node (node (node (lf 13221798021) (lf 9150611981338590085174) (lf 13221798021) (lf 13221798021)) (node (lf 1466515) (lf 7969687071156861091852) (lf 1466515) (lf 1466515)) (lf 15504007331) (lf 100064886702104)) (node (node (lf 14027071633) (lf 8412634141893413404744) (lf 14027071633) (lf 14027071633)) (node (lf 35738356162593) (lf 972858890352525332) (lf 35738356162593) (lf 35738356162593)) (lf 129207784521898) (lf 954873081494143048)) (node (node (lf 18143888236557) (lf 9150666050922397696102) (lf 18143888236557) (lf 18143888236557)) (node (lf 57729796874309) (lf 7969786163542802956324) (lf 57729796874309) (lf 57729796874309)) (lf 136905708208312) (lf 109957203165208)) (node (node (lf 7046897701) (lf 8781397851398063046664) (lf 7046897701) (lf 7046897701)) (lf 132505178579145) (lf 3162439) (lf 1053968763756265500))) (node (node (node (lf 109960357789828) (lf 1035937872303685690) (lf 109960357789828) (lf 109960357789828)) (node (lf 93696104730989123407855654) (lf 6789167508031340363788) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 61029942616103) (lf 131950724382744)) (node (node (lf 7748434236364146507923) (lf 1026930672914874440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 46734412161093) (lf 6789194535126662774806) (lf 46734412161093) (lf 46734412161093)) (lf 16040911023) (lf 136348502523990)) (node (node (lf 10625473221738958618640) (lf 630578721601978376) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 114912455598217) (lf 7674737338654227218470) (lf 114912455598217) (lf 114912455598217)) (lf 3260681) (lf 1035953265466703896)) (node (node (lf 1053937981793255562) (lf 7305793433487435923464) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 1531272257522515988) (lf 3424597) (lf 128649974513708)))) (node (node (node (node (lf 1106053) (lf 1117019159478976556) (lf 1106053) (lf 1106053)) (node (lf 7449468967) (lf 6493920523659648335884) (lf 7449468967) (lf 7449468967)) (lf 66526426882073) (lf 3457383)) (node (node (lf 112159649513604) (lf 112155958018112) (lf 112159649513604) (lf 112159649513604)) (node (lf 4362543159) (lf 6789095454835348815892) (lf 4362543159) (lf 4362543159)) (lf 7047274597) (lf 1026920779927552054)) (node (node (lf 18143619768329) (lf 9150611993433217990732) (lf 18143619768329) (lf 18143619768329)) (node (lf 7822338331541218279556) (lf 7453205266386399789082) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2023651) (lf 128649974218776)) (node (node (lf 10773348923200854310916) (lf 8781325793804024987656) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388921925) (lf 7674737348549831868472) (lf 44535388921925) (lf 44535388921925)) (lf 3375389) (lf 109955995140124))) (node (node (node (lf 1409359877) (lf 7527172402059630149686) (lf 1409359877) (lf 1409359877)) (node (lf 62126769446957) (lf 7453160222693544607756) (lf 62126769446957) (lf 62126769446957)) (lf 14564335777) (lf 3449251)) (node (node (lf 5435957257) (lf 1035953265466703936) (lf 5435957257) (lf 5435957257)) (node (lf 1414164371814629402) (lf 7010510426915794632724) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 8121032777) (lf 116557292929088)) (node (node (lf 84628054252196339615170568) (lf 1117021358502264918) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1646665) (lf 8781587015776552484896) (lf 1646665) (lf 1646665)) (lf 16712130743) (lf 109955995140120)) (node (node (lf 2617548809) (lf 7305649318299359805448) (lf 2617548809) (lf 2617548809)) (node (lf 7449747535) (lf 936856481612562500) (lf 7449747535) (lf 7449747535)) (lf 3408183) (lf 1035940071326973980))) (node (node (node (lf 319495) (lf 109955995140154) (lf 319495) (lf 319495)) (node (lf 12416606373) (lf 6272613637970259607564) (lf 12416606373) (lf 12416606373)) (lf 1876069) (lf 109960491499544)) (node (node (lf 1543675923) (lf 9150503904843137646664) (lf 1543675923) (lf 1543675923)) (node (lf 4765294659) (lf 693636812966674454) (lf 4765294659) (lf 4765294659)) (lf 61030076833871) (lf 1035937874786959432)) (node (node (lf 1279039888305635340) (lf 5682227753418909384712) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 57729259970569) (lf 7969885242734605287460) (lf 57729259970569) (lf 57729259970569)) (lf 991345) (lf 1026932871938015256)) (node (node (lf 7046832137) (lf 6789194527430081380360) (lf 7046832137) (lf 7046832137)) (lf 14027399313) (lf 3342663) (lf 100059853537324))) (node (node (node (lf 221195) (lf 1117004865827602490) (lf 221195) (lf 221195)) (node (lf 105015777091751) (lf 6789194529629104635916) (lf 105015777091751) (lf 105015777091751)) (lf 108203214782563847118798886) (lf 9060220956)) (node (node (lf 14295408787) (lf 1117002666804461640) (lf 14295408787) (lf 14295408787)) (node (lf 117111478853827) (lf 7453313350578433622038) (lf 117111478853827) (lf 117111478853827)) (lf 62129856913489) (lf 1035953267949748324)) (node (node (lf 2617548835) (lf 6789068426640514777096) (lf 2617548835) (lf 2617548835)) (node (lf 7969930299079227113608) (lf 792726999885283370) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 3162383) (lf 1117021358502264856)) (node (node (lf 26941055131685) (lf 882780300735184904) (lf 26941055131685) (lf 26941055131685)) (lf 119311307530389) (lf 3408215) (lf 954873077803057196)))) (node (node (node (node (lf 1597573) (lf 900819985864540214) (lf 1597573) (lf 1597573)) (node (lf 12819243183) (lf 7305577262904345001996) (lf 12819243183) (lf 12819243183)) (lf 66526426767385) (lf 3244399)) (node (node (lf 1187979) (lf 116554273030208) (lf 1187979) (lf 1187979)) (node (lf 8120639543) (lf 7674539170375017906196) (lf 8120639543) (lf 8120639543)) (lf 66527500755017) (lf 1116992772475125814)) (node (node (lf 48929945346057) (lf 1080980466318360660) (lf 48929945346057) (lf 48929945346057)) (node (lf 8412670172896167501956) (lf 792718203792261146) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1859763) (lf 109955994976280)) (node (node (lf 1368103) (lf 7305604282303086018568) (lf 1368103) (lf 1368103)) (node (lf 1495239061920104516) (lf 972878681561825336) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3244321) (lf 125351036977180))) (node (node (node (lf 9463472261) (lf 8633977046484216512566) (lf 9463472261) (lf 9463472261)) (node (lf 131953275027600) (lf 6125012663782550487052) (lf 131953275027600) (lf 131953275027600)) (lf 7181475939) (lf 3219847)) (node (node (lf 9731940489) (lf 1053968763756265536) (lf 9731940489) (lf 9731940489)) (node (lf 96111964126363120197550110) (lf 7969822183543728963604) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1630363545429098538) (lf 126452897726528)) (node (node (lf 32437539397651) (lf 1117021358502264922) (lf 32437539397651) (lf 32437539397651)) (node (lf 40136939708425) (lf 7305658340891777351716) (lf 40136939708425) (lf 40136939708425)) (lf 2039929) (lf 6040322072)) (node (node (lf 7046832167) (lf 6494001586253917896712) (lf 7046832167) (lf 7046832167)) (node (lf 1712209) (lf 936857581124190278) (lf 1712209) (lf 1712209)) (lf 3473723) (lf 1117009263874179100))) (node (node (node (lf 1368199) (lf 128649974513722) (lf 1368199) (lf 1368199)) (node (lf 12013838485) (lf 7305631306099873546252) (lf 12013838485) (lf 12013838485)) (lf 125909316706469) (lf 9060401176)) (node (node (lf 10403094675) (lf 8486457146985404858440) (lf 10403094675) (lf 10403094675)) (node (lf 14161584323) (lf 7969714098252183502870) (lf 14161584323) (lf 14161584323)) (lf 13503516619794991923246) (lf 112159514902604)) (node (node (lf 2214846487) (lf 6272523563778688778248) (lf 2214846487) (lf 2214846487)) (node (lf 57730333745161) (lf 6789194543922755797030) (lf 57730333745161) (lf 57730333745161)) (lf 3318163) (lf 1053958868151468056)) (node (node (lf 10920940896786848202760) (lf 792708308187611144) (lf 10920940896786848202760) (lf 10920940896786848202760)) (lf 1728595) (lf 3457357) (lf 109955995090988))) (node (node (node (lf 1269899) (lf 1117019159478976570) (lf 1269899) (lf 1269899)) (node (lf 135802102669463) (lf 7969822179145682452492) (lf 135802102669463) (lf 135802102669463)) (lf 135805726941351) (lf 136348770959388)) (node (node (lf 47832447000599) (lf 9150611991234194735176) (lf 47832447000599) (lf 47832447000599)) (node (lf 125908377182403) (lf 7453367393773962166294) (lf 125908377182403) (lf 125908377182403)) (lf 7584161873) (lf 1080990361923141643)) (node (node (lf 12013838499) (lf 666607518621007880) (lf 12013838499) (lf 12013838499)) (node (lf 972891882211803272) (lf 7010591507102250238000) (lf 972891882211803272) (lf 972891882211803272)) (lf 3293455) (lf 112155286667292)) (node (node (lf 1351106279510458404) (lf 891787499989942280) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 118761551708308) (lf 3440987) (lf 1035937872303685676))))) (node (node (node (node (node (lf 155659) (lf 1080976068271767596) (lf 155659) (lf 155659)) (node (lf 3288719399) (lf 972852293282758664) (lf 3288719399) (lf 3288719399)) (lf 12618104419557713788950) (lf 3375461)) (node (node (lf 42334217805837) (lf 109956934729792) (lf 42334217805837) (lf 42334217805837)) (node (lf 7010591510958326464662) (lf 5903633724897170210836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1071983720075411622) (lf 125353654517804)) (node (node (lf 100065692762246) (lf 9150639012831959007304) (lf 100065692762246) (lf 100065692762246)) (node (lf 117111478853765) (lf 6051252716781923729434) (lf 117111478853765) (lf 117111478853765)) (lf 16175186128) (lf 2953019416)) (node (node (lf 12013887651) (lf 6789077433839769534472) (lf 12013887651) (lf 12013887651)) (node (lf 99740291179273090748661770) (lf 7969885249331675054128) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3277079) (lf 131948911886364))) (node (node (node (lf 1335435) (lf 954863182198341686) (lf 1335435) (lf 1335435)) (node (lf 12819226791) (lf 8781316788803793485836) (lf 12819226791) (lf 12819226791)) (lf 190221619183690) (lf 3391859)) (node (node (lf 95667176423558) (lf 126450683002944) (lf 95667176423558) (lf 95667176423558)) (node (lf 8120639513) (lf 6789122476433113088020) (lf 8120639513) (lf 8120639513)) (lf 7584161893) (lf 125353654517818)) (node (node (lf 48929945329673) (lf 9150621005030519259220) (lf 48929945329673) (lf 48929945329673)) (node (lf 98531217821735768226848774) (lf 972862188887408666) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 8121147479) (lf 100059853537304)) (node (node (lf 819750800901554310) (lf 7674566185375712411656) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114362968260804) (lf 7674737355146901635140) (lf 114362968260804) (lf 114362968260804)) (lf 3457321) (lf 954873077803057180))) (node (node (node (lf 11074117765) (lf 9150539923744552026166) (lf 11074117765) (lf 11074117765)) (node (lf 3959873587) (lf 7231817308207136849932) (lf 3959873587) (lf 3959873587)) (lf 15369789603) (lf 9059926040)) (node (node (lf 11879456905) (lf 1117024657037197376) (lf 11879456905) (lf 11879456905)) (node (lf 12819284142) (lf 891794097059708948) (lf 12819284142) (lf 12819284142)) (lf 130857656139978) (lf 136348502523968)) (node (node (lf 1269898) (lf 9150639028225121796196) (lf 1269898) (lf 1269898)) (node (lf 48933166964745) (lf 765702103586127908) (lf 48933166964745) (lf 48933166964745)) (lf 136905775325369) (lf 136347495432216)) (node (node (lf 3288637449) (lf 7674593206973476683784) (lf 3288637449) (lf 3288637449)) (lf 12396716465226540187664) (lf 3350935) (lf 1035953265466703900))) (node (node (node (lf 79174032212100) (lf 109956934729786) (lf 79174032212100) (lf 79174032212100)) (node (lf 101167016476820) (lf 738667311682322444) (lf 101167016476820) (lf 101167016476820)) (lf 15369535652) (lf 126453166161944)) (node (node (lf 14161207443) (lf 1026930672914841672) (lf 14161207443) (lf 14161207443)) (node (lf 14161633475) (lf 6272640665065582018582) (lf 14161633475) (lf 14161633475)) (lf 16175194287) (lf 125353654517846)) (node (node (lf 1318945) (lf 7453115184498247565320) (lf 1318945) (lf 1318945)) (node (lf 114912455614601) (lf 7305739406784581795878) (lf 114912455614601) (lf 114912455614601)) (lf 3178761) (lf 136347495612440)) (node (node (lf 90067113590792198824411146) (lf 7305766411889671651336) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14295916691) (lf 3342673) (lf 5771886636)))) (node (node (node (node (lf 548883) (lf 136347495612460) (lf 548883) (lf 548883)) (node (lf 4228243499) (lf 6051198665889813790732) (lf 4228243499) (lf 4228243499)) (lf 48934106603545) (lf 3506533)) (node (node (lf 79174300680324) (lf 1053952271081603136) (lf 79174300680324) (lf 79174300680324)) (node (lf 9076653869361651826838) (lf 6051225691885624573972) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 62129454243941) (lf 136348770959404)) (node (node (lf 13745439023113) (lf 9150539935839179931724) (lf 13745439023113) (lf 13745439023113)) (node (lf 125907840311429) (lf 7010483408616565243930) (lf 125907840311429) (lf 125907840311429)) (lf 16174940336) (lf 109955994845208)) (node (node (lf 3020202019) (lf 7674521149379438624776) (lf 3020202019) (lf 3020202019)) (node (lf 1053954476615417994) (lf 7674728341350577111096) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 3490073) (lf 1053942375476805660))) (node (node (node (lf 1597603) (lf 1053942375476887606) (lf 1597603) (lf 1597603)) (node (lf 4362477613) (lf 6272568601973985820684) (lf 4362477613) (lf 4362477613)) (lf 1777873) (lf 3252619)) (node (node (lf 5435957261) (lf 125351037190208) (lf 5435957261) (lf 5435957261)) (node (lf 34638576050203) (lf 7674566191972782178324) (lf 34638576050203) (lf 34638576050203)) (lf 66528037642313) (lf 109960223064128)) (node (node (lf 48932092911641) (lf 1117018059967332438) (lf 48932092911641) (lf 48932092911641)) (node (lf 1035937878814244998) (lf 7231952427191074488352) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7986667575) (lf 4295442456)) (node (node (lf 8486322024707295297670) (lf 6272631650169745866760) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114362968211596) (lf 909834883848290372) (lf 114362968211596) (lf 114362968211596)) (lf 3457325) (lf 1035937872303685660))) (node (node (node (lf 1105927) (lf 9150620988537844842550) (lf 1105927) (lf 1105927)) (node (lf 12282388643) (lf 693631315408535564) (lf 12282388643) (lf 12282388643)) (lf 15772442819) (lf 9328607256)) (node (node (lf 14027202705) (lf 8486421118188385828936) (lf 14027202705) (lf 14027202705)) (node (lf 4362477601) (lf 5903651740395191353366) (lf 4362477601) (lf 4362477601)) (lf 1071985919098699946) (lf 109960491614280)) (node (node (lf 15944730714125) (lf 9150666053121420951658) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120437257) (lf 792723701350400036) (lf 44535120437257) (lf 44535120437257)) (lf 2023663) (lf 1026930672914726936)) (node (node (lf 7046733833) (lf 6494019600652427411464) (lf 7046733833) (lf 7046733833)) (lf 16174948557) (lf 3227975) (lf 1117019159478976540))) (node (node (node (lf 109960827576454) (lf 1053952271081603130) (lf 109960827576454) (lf 109960827576454)) (node (lf 93696104730989123407855638) (lf 7453250294686092181516) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 57731273252903) (lf 136348502523928)) (node (node (lf 1220629) (lf 1035937872303833160) (lf 1220629) (lf 1220629)) (node (lf 55530505183301) (lf 7010591492808599076886) (lf 55530505183301) (lf 55530505183301)) (lf 1080995317913796782) (lf 126450683035659)) (node (node (lf 10625612834976808763408) (lf 5534689829625983565832) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 119310502109321) (lf 972868785957175334) (lf 119310502109321) (lf 119310502109321)) (lf 3326217) (lf 1053967664244621336)) (node (node (lf 128654538793098) (lf 7453367386077380771848) (lf 128654538793098) (lf 128654538793098)) (lf 1531270608053633044) (lf 3473749) (lf 131948912050220)))) (node (node (node (node (lf 1138821) (lf 1117021358502264876) (lf 1138821) (lf 1138821)) (node (lf 7449600047) (lf 6789068428839538032652) (lf 7449600047) (lf 7449600047)) (lf 66526426865737) (lf 3391851)) (node (node (lf 253969) (lf 1080976068271767616) (lf 253969) (lf 253969)) (node (lf 35737953558553) (lf 7010456383720266088468) (lf 35737953558553) (lf 35737953558553)) (lf 66528037642343) (lf 1035927979182309430)) (node (node (lf 31338296188951) (lf 9150621000632472748108) (lf 31338296188951) (lf 31338296188951)) (node (lf 8412634141899923931268) (lf 7674566195271317061658) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2023635) (lf 131948911755288)) (node (node (lf 15369281699) (lf 5903651732698609958920) (lf 15369281699) (lf 15369281699)) (node (lf 44535388921869) (lf 7969885253729721565240) (lf 44535388921869) (lf 44535388921869)) (lf 3440925) (lf 112155286831132))) (node (node (node (lf 2483101701) (lf 900819987072614454) (lf 2483101701) (lf 2483101701)) (node (lf 7583834161) (lf 7674521151578461880332) (lf 7583834161) (lf 7583834161)) (lf 14497218720) (lf 3473785)) (node (node (lf 3288604689) (lf 1053967664244621376) (lf 3288604689) (lf 3288604689)) (node (lf 1414162721943142426) (lf 6494019607249497178132) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1925227) (lf 9060401216)) (node (node (lf 84628054252200188107210760) (lf 1117024657037197398) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 44535120453701) (lf 972865487422292000) (lf 44535120453701) (lf 44535120453701)) (lf 2023655) (lf 112155286831128)) (node (node (lf 7046750245) (lf 7969732104954111623176) (lf 7046750245) (lf 7046750245)) (node (lf 5302214727) (lf 972885278631592004) (lf 5302214727) (lf 5302214727)) (lf 3359035) (lf 1117004865827602460))) (node (node (node (lf 581639) (lf 5771886650) (lf 581639) (lf 581639)) (node (lf 12416606357) (lf 6789122472035066576908) (lf 12416606357) (lf 12416606357)) (lf 1603338648727339076) (lf 112159246352408)) (node (node (lf 1812111379) (lf 954873077937373256) (lf 1812111379) (lf 1812111379)) (node (lf 5033746499) (lf 6789122477532624715798) (lf 5033746499) (lf 5033746499)) (lf 61030076833839) (lf 1053952273296474184)) (node (node (lf 1279038238836817932) (lf 5903588682303826657288) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57730333810761) (lf 7969930278730879074340) (lf 57730333810761) (lf 57730333810761)) (lf 991297) (lf 1053954470104891416)) (node (node (lf 7046897673) (lf 7010555456314998652936) (lf 7046897673) (lf 7046897673)) (lf 132505178546321) (lf 3490121) (lf 900819985864507436))) (node (node (node (lf 352267) (lf 1117009263874179130) (lf 352267) (lf 352267)) (node (lf 105015777091735) (lf 7969786150348663422988) (lf 105015777091735) (lf 105015777091735)) (lf 108203214755541699262988326) (lf 9328656412)) (node (node (lf 14295408773) (lf 8486529204579442917448) (lf 14295408773) (lf 14295408773)) (node (lf 125907571876035) (lf 7674674279463350894614) (lf 125907571876035) (lf 125907571876035)) (lf 62129856913457) (lf 1080989264223535204)) (node (node (lf 2886000675) (lf 7305577260705321746440) (lf 2886000675) (lf 2886000675)) (node (lf 936859236700815496) (lf 7453313361573549899818) (lf 936859236700815496) (lf 936859236700815496)) (lf 3211535) (lf 1117024657037197336)) (node (node (lf 26941055131661) (lf 7453376393276635529224) (lf 26941055131661) (lf 26941055131661)) (lf 117112149942421) (lf 3424599) (lf 109956934729772)))) (node (node (node (node (lf 1138823) (lf 1053942375476838454) (lf 1138823) (lf 1138823)) (node (lf 16040468655) (lf 7453151215494289850380) (lf 16040468655) (lf 16040468655)) (lf 14564368585) (lf 3285391)) (node (node (lf 1187975) (lf 1035944469373550656) (lf 1187975) (lf 1187975)) (node (lf 66524279136281) (lf 7969687075554907602964) (lf 66524279136281) (lf 66524279136281)) (lf 8121032807) (lf 9328656442)) (node (node (lf 48932092846103) (lf 1117009263874195540) (lf 48932092846103) (lf 48932092846103)) (node (lf 56629748359235) (lf 7969822186842263846938) (lf 56629748359235) (lf 56629748359235)) (lf 1728691) (lf 112155286667288)) (node (node (lf 6912663591) (lf 7969687068957837836296) (lf 6912663591) (lf 6912663591)) (node (lf 1495239061920104460) (lf 1071957873766760504) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3309861) (lf 126450682822684))) (node (node (node (lf 10000343173) (lf 8855337975369133785142) (lf 10000343173) (lf 10000343173)) (node (lf 131953275027600) (lf 6272586616372495335436) (lf 131953275027600) (lf 131953275027600)) (lf 7181492323) (lf 3416479)) (node (node (lf 10805715085) (lf 1080990361923141696) (lf 10805715085) (lf 10805715085)) (node (lf 11732417495893935505438) (lf 7453367392674450538516) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 1630361895557480490) (lf 126450682822667)) (node (node (lf 50031738724379) (lf 1117024657037197402) (lf 50031738724379) (lf 50031738724379)) (node (lf 48933703852103) (lf 7969741127546529169444) (lf 48933703852103) (lf 48933703852103)) (lf 8121147497) (lf 125351036977176)) (node (node (lf 3825524745) (lf 6789149491433807593480) (lf 3825524745) (lf 3825524745)) (node (lf 62127843418185) (lf 972886378143219782) (lf 62127843418185) (lf 62127843418185)) (lf 3506491) (lf 6040502300))) (node (node (node (lf 1630343) (lf 131948912050234) (lf 1630343) (lf 1630343)) (node (lf 1515685) (lf 7453205258689818394636) (lf 1515685) (lf 1515685)) (lf 15369781444) (lf 9328836632)) (node (node (lf 12013707411) (lf 8634031099575349706824) (lf 12013707411) (lf 12013707411)) (node (lf 15235326147) (lf 720658410730946582) (lf 15235326147) (lf 15235326147)) (lf 132507192090855) (lf 1035940071326973963)) (node (node (lf 4228128799) (lf 6493884492663606050824) (lf 4228128799) (lf 4228128799)) (node (lf 99135754527527676485861384) (lf 7305703377987562766374) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 3350935) (lf 1080980466318344216)) (node (node (lf 1400875) (lf 7305739390291907379208) (lf 1400875) (lf 1400875)) (lf 5839167571) (lf 3490125) (lf 136347495383084))) (node (node (node (lf 1400971) (lf 1117021358502264890) (lf 1400971) (lf 1400971)) (node (lf 105015642841255) (lf 828739304229896204) (lf 105015642841255) (lf 105015642841255)) (lf 131407143297191) (lf 9328607276)) (node (node (lf 84022336846697872777953286) (lf 8634112164368642523208) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 117111747322053) (lf 7674728322658879438870) (lf 117111747322053) (lf 117111747322053)) (lf 7584161841) (lf 1080990363735162982)) (node (node (lf 15235063971) (lf 5903633718300100444168) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 7453313364872084783152) (lf 1663051) (lf 1663051)) (lf 3326223) (lf 116553870049308)) (node (node (lf 1351106279510458380) (lf 8781541966586139164680) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 117112082825364) (lf 3473755) (lf 1080973869248479276))))))
set_option maxRecDepth 524288 in
private def p17856 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7fc11a86be873f10ac1cf85fe88571bbc03a8079085516562db85948bbb17742ff4c6b87b2029a1cfc39f0d111b7e21e84be873f01dc03985af03fe08b42ee80790a1e0ef41cf83cf0dbd31a61f0842c98cf01ec05f80a698cb0b641b0832a8c27184c23a4c6380920242161c2af058531861c6839105b60eba62fc0cd014d317622484c6857b0824166857d0b8a0af2612cc2500c9141610f850509dd316e010814889b313d423584d898b3059413580fe86e30dc40374c578a0a0902172c2e505c614820a0c077041e050262ac2df0629314e30285fd084d31460658170989f00b41994c4d804a041a625c01917a5312600b8bd2987f110c22f44cb89c2132a2cdc21d0b09022e0b6808b0ae2166a5eec2df0631190622184cc8c7f0b64195463d805e0c5a31dc17d033517065e185138b82144a31ac2d9066518b623483328c530b541924627879a143a13bc27702150b7e16f82dd0a41189601f8bd2851f045460e40db81b60422143c2870a320a3a2bcc05d0af1188e1db863c81af084c313403581ae00d2310c15d187d187e02f85848c170ecc30f438786b22f72032c05100c9050e03a8142864b015c192432780f20e1a191c0570645068e02b832680ab01540d1410580a60412081c053020503fe02980fe870b01e41c2408b80e6022a046c0730119181631a86288bef18d42fb45cb8c6a182a2d6c63f0b59168e31d85a28b93172c2e445c18b9617022d8c5cb0b6116a62e585a88c03181430045f18c0a17c22efc6050bbd175e30285d68c37188c30d46158c4618522eec6230bb91836311860c8bcf190431245c78b8e179a301c6030c41167e301859e8a2718b4289462b8c56144a312c6250a25311e1578163041e0af260ec0d900a63072609c05d182507b603f81ec97db01fc5f64be580fe2f9204ac07b0129069e02e81a6871f02041c741af80ba06ba0d5c05d035506a602e81a8835b01740d641f380fe07ca0f5c07f03d507be03f81ee979b01fc5e641f180fe07c2037c05900dd024603d8090811f01ec047409380f6024a035c05900d5051603e8144865f017c197433180be0cc2622c5330a91310e170832a8bc301042f04c4181b6041a2d7c6230b5d042e02d810a820f016c083433380be0cca2e2c6030b89176e2e385da811301cc05681fb0076022261fc0d5021a03fa5f1c02d06352f3e0bc819a8af701fc5e7409b8af6026a317c04117a9170e0208be28b0b033c053457980a2026c02885790c5e16142e180fe987b0f4c2874c2d80ee30ca612c5cd0acd18f60288079185a1752309c5910c25176631e85d88b9f01fc10c80a6871b02041c64101813630940804575813615d42bc863b0c5e159c2e78065000a0c8a61dc05d0436029a61cc3cf0a1d189e0b1807501b209ac61945d58762014416b85d48c3f01442eac343064915fe2bf809a8b8709a40d345a38aea026a2c8c63f0c4e144a2adc61f0b85004e009809b0b46156a084c05b021115de2e385d48ad315dc04d4141855e026c2c881408747026c1e383a30ae903ce10f8506806b00d402880b1029601942b480f2984305e46104c0f80ba303a0f3c07703cd16e631f85b880cf016401f8066986f030411c4c3180f60304618455f8abe179a609c21b034d169e31185a6981f086c60745fb8c7e17ea2bec57d013517ae31f85ea8b0302fc60945698b0218f42b44c2f817a30ba2d0c62f0b4130d62ce856b8c5e15aa619c0530136309408245b78c8216da2b8c63d0ae1305e2898c170c0d30c6023808e8b5718f42d54c2f80f600f40474c2d8baa157e04d855f0afd30ae2bc809a985318bc2e74c239846026a613c62f0b0930962c2862f0af1308e2bd817f01fd304e03d8c128b0718ec2c14c21844e307e02e8275034d164e30f8592983b058407f45cd8c7617322c8c5910b4718f42bb414780fa051a2c3c5870c3e168a60dc5830c76159a60bc6410c49169603f8c16872302041c8455d8aba169230bc63f0c2d30662d2809b0aba15f260bc22303dd30561b7806c982701140474c1180ba089c607c179034d01b602c806c981b01741138179035101a6021806880cf0314033414980fa0522605c4e50aa530260c181850a41054e09f8152880b14ac19084048b6719042d946298c52144a2cbc5970bdb18d42f645f98bf219042ca4c078a62154a2c7c5310a95158e2b1858e980b14c42a445658aca17e42134c03879e141a600c6010c0a16fa5ffc3eb084e2ff62f48bfb8c8217e25fcc0cb0471158620283830bee109c2b085fc97ef10a45fac5130bfa18d43144bf3880a2fc62f485f38c8217ca5f7c02b005a114a5f6c22303d507b611081ec97d70c2c1d34be987be0faa5f3c019005a0c525f2c17b03d52f8e02c80c700cd2f86170838a9217243c255890a97bf2f7c501834113f52f7e5ee8a05068a27e25eec357067e27f20bfc61f0b0d05f60be817f0a410cae02f832a97b7141c2878bd9843e029a5ebc0e107d12f560628bd380b2019a2f0c059018e01aa1d1c63b0bc10e2e040838a86db020416d83a2865b01641b3832c80d30164064836d00d10e8e1d1838a97a306640cb8030979f08940f74bcd830207aa304c63f0c112f2e1c1842c97930f54053414581d605125e3c51b0a2e12242418229034d2f161f283e700612f0e12382bb056507660cf829503b1) (ReplayFast.packedGroup 6 0x1640a88965013e0054047408b82a2022a176c05900be016c4c5897701de10cc4d2810d19e6016402f89fd13be1994337854708420bb41e7866b0932129433142ed8cb60cd402f80590046005432b831505da27b2332c05f00b227f424e84af0cca255c3354cf380b2017c4fd8411081619bc32d854919e3145c1fe4cef8a360ffa676cb2f13ea0cdc5024b2f86822cba565cacb174d33a62aa866a8abf029404f8238878b157c1e24bc383c22f0a5b6ccb30a892d4e1a2835113d92b0e02f805914022db21aecac317520d745d54ac386a62b0a578c33d06920d1c5db4a01868e0d241a18bc092ef28045a9805f12ee2bc266ac22d03762cf25a9ca0100be01645a98bdf13fa017c02c8b6d97be281c02f805917be0cfc5024b539402017c02d8059086625dc4ef898713c62e3c4d14ac793fa0ce44fa4ac5958a27ea4bbc26112ed29262748552940310bc4bb8a4916a62db4500833700b22b1c4fa4a0192ee29245a98b6d00b228124b4ca01073225a25b6c05906820cec56389f096a729244bb805f00b227e45a9834d158e27b25a9ca4900b2017c4fe4a4992ee335419e834f05d610bc02f805d14922db413181b516a533564bb842f154e0fe402f8cd5174e0d245da4cd580be0d0c565c35b17552b1e1fc8aa6958b27cc19d8a0695870d545df497992f20d641ad8bbe92f32eec1ae8bbc92ef25e402f8ac51586017c02c897706b62b1a562c97900b2017c4bb8ac706ba10bc562497992f20d0c1a48347159a10bc565497980b225e41a2897c92f301644bd842f19d225e2669c5e70c612e3e08c8b6788061972597c33b13e12c4e2208460891733544e54487891614542434af195e20d741a38b9895e32e5c1a48b9c94bb2bc408a8b2e94932e5419e8b8e932f017c02e8b6703862e624b8c9711626053c52e497182a2052c52449578a6e334a4aac95512e625440a6897092ab25544ab814f132d25560a8814b12a92e365c689de99d7017c02c89df06822792674c05f00b225f41a0897699cf15441484ce580be016c02c89930682262a671c05f00b226ac1a089a499b310ec22b4b8d86860d3c5c64b5f80b6016466c4b3d80be017402c89c3167a071c5af4ce1836206d44ed4cdd92fe047c4d14cd9950e336466e897519bf045c4b74cdd80b601640918cdb821a261a66cc05b150e01644bf89730222268a553c021002a03e2543ca87025604540908a88950f3364553811b150d3366087812515ad335e02a8587020933560d889dc99a7017c02e84e509152c0e1a48b029997332c18c46638cca332c3314cd1837a26c262bc0a5013e315a329c6650ca60c8432e4ccf8a5a2fda666c05d00b609241464ccb80be0174664c441091102f616a8339064500f601e80bc982b010c60a4cc785b60e2a662c5390aa5330e60481a69983058406c8104997f0ba42904cbd841a015265dc165020902f605e806a89831304174838e9973186c2ff4cb798c20eaa65ac109052132ce29385550aae22aa658c05b021200940534caf80ba06a401380a697ef091c09f8bf68bf310a40aac5f902a905660438158995b0ccc1bc403f807e01b2655c43d08ad32a617784a908ad31be221864118de131a653c44108bd32961ce85df0c1d0c7621e831d09750bde17b8309006105660ac859707dd2f8e00c8be28c27012404a44d389a610fc3094ca3853a067c5b44b7d89361c02576caed16ba09ac5be4c0b87a613942834bf187be2fc2568c1e101fa2b4257fc44909d2133a51bc537181528ce57f8a37072a28ca57fc39707322bfa650c027034d2a5628d84608c5718ac549c5f107d529165538a95029a285a514ca93148a0abc5144c9f883e0fea64ec4db0c0615f264dcaa1029a283a624c09d189128a603d807d1452291255bc4e50a1129ae03d807f14d6053c55b4c99810201ec1e783aa992f064c552c43d08b12a4e03f8a93192e05340a78aa4992f2a4c03d807f1426052c52a4c958706109a649c3df081e0fb25f8c52f01fa103c078840717e20fb2542c43d03c20e0c25f4a29992209ac5428acf02a228a2648c07b00fa2c245488151147916f630d85bc963f183422b4aa9832631c2549c07b00fe01f451f8b0b02a22a4a52cc08100fe132a522c07b00fa291458f8aa9029e2962647c5b90b6929165228b0e952f155c33b4a4b82a2052c5254a45952e05445224b1f8296053450c4a63829e298a53ecabd163e053c53e4c8d844206040d44c1b983603fa645c21b190d061e0c381890a41322603b82050af9321e0bc81a8990b032c0534c83805a31d45e280f8990332044ee81bf16c932060e981b903a2272a63fc4a90946240224bc497093a124447d4c7d809a2f7255dc397072a286a55ccab9157612e455b4c25984a0c8a63dca23023a2822066c0cd017e288263cc0e902910406029810098ef01340184c75889631ce29d85208a9b0eec2358324848714d4154854c8477090c050823a98e310ec22c40dd81ba05220abc59702ad31be1128be48c330b84197431d88ae172c30c43138626007418e409181860242288c5eb0c12115c28883ea98db0c142004bdb81962f6a37ec3d3086d1bbe28d846108be013416e83148d7f09241334689861611922f6c5ed0b7516de2238030885717f42f683ec873f111c222803080e70e7c37e842b0bfe16bc03980770d12)) (q (ReplayFast.packedGroup 6 0x1cb6640829505421cb2640c83305361d1a4eacc8103ae074c0e089bc81bf037c07085208ec31d845ae81c313a9196e32d8901093e2422405c6c7093e1af23b0c1bd03aa26fa3adc75b1145106620c840d0832106c39d475f882a1d7a20cc89b082a1ce2205c7610816106420788ea8fef24ac3bb840f126d1d6e456840f0e8d1c8e20b841d0eb51c7638e87f7083a1c8a38ec411082a1c72390c721081a106c3914721901610543904d41910a104444d4761923e1d8420988e288171d4c20587669a7f2034407840f0e4934f6443882301fa1cd269dc82f0e8603f44544ca9887a32a25c7c555171d34e603383749a6f10f425d4d3589262532488c3d306f51b661c18910802b005436c4d338c661512698c0fd15f134be2ab85550fdd344e1f083df1149080668982009a5b14cc65e4d2b8bde18344d34a63982e298a694c3eb1a07340c2f44d2585e63492693c8a30ab224aa692c2f11195348e1f083e3123d1abe00a86ae99730f440534bcb99722f2a1e2c44b0789348617c83fe9a3f013418b802f033534761bf84269a371394284859b0a0d17ee2fd84289a330bcc17888d28bbb0f8c2ee4d0f980a183c20485f1004517766878428873b17741ce45658aca181a68bc5eb192514d629a8d158552152a689c5b10c2134460cf84749a1f17dc2034d0d98fe0e425b3ccb90975175e01783e887df0fbc5b38caa86bf183c2eb835e9a17143c2e183769a130b94199445b85e6008c5b3845a9a0f0bcc6754d058452330a634c37f18d1340e5fd842888c70c242314d0182f2122267fc44108c533f600d802f062931ce2208c7299f714a4293882899f30e441d64cf7834a33d6195848899e714dc28145f78bee17f24a2c945094612bc47c4945928a12a44824ced843614221abc44d0a410d4602280c1011d0d161ab8351068a2e9a675ccab15272a4c3074ce987c233961ef892c97eb14b45fa4b0585e62c12671c6030ba51446179851099ab0f3c1c64ccb87a614321f8c3f10c1d16de2048c04861f119c230830f0b6d03ce079850e997f14ec1464cbd88461522651c047012931fe1738cbe98e30f4c28343f18be20fc262dc2e908a530961798be897fb0b9c1c84bdf8a6612325e6c4a3094a241a5cdcc01056d1b7e30d86de971f155c4614b7985d20e425b3c5f10c1d2d2e1808ca6967b038c0a44b1988822c62597c0cf04812c6629984828ca72f5c29043878ca60e1a582c3e118d22ff41f54b03887e144a578c3cd06020dda0a0c16302812b2e24f8ca28587083c16144d987761362311c0b50c45198e1de866295870d24597435d95e20d72554c49118fd25e610e8c84806b048401a4183830625e2531c48f18e129361108bcc940305e40d349dd884630124d3c4951551269610d81ac8aeb15d4000800b1849265e05f808e92f309cc0d5497782f206aa4b7c44308c125b628f828c92cb030c049477d844a130c277466b82ee32f2332cb9b173e12e45bc455f8abe298c58c4129825225ba24cc4a5093212bc4a14663868605b232ec53b0882120a32dc4b10936240a329c65317bd195e0638240870f194c5028387140d194e50089788c8f12cc25888fc8c87123c25284a31205125e47e849711ed18863be878305e61dfa281c52105be0f16226803083db06040f643a3889e0e24263423f890e120c142810681ab086c0d44091841202ec28083a281170124047404f92f6046c545403980da0074195401580b6035400a8039009e0d1c1a48b04809f016c02c8991068a264a01cc42f00b6016400a803919ca263a01cc0d5002a016c1a18b02802b035401c833d06860d2400a8bb5085e024201cc0150122035402c842f19d9008e1f083ea802b00e4048897700b2022c00a810f086210bc4d340158122013c210823f0122013c2a3833501aa008c00a83c4811725dc0868091047e035419a8023002a022c2a38421078b332c329408b92ee0434027c66f01aa0cd4329895719d100e619a823f01aa25dc0118015078a043401c83170ca6110412f8460807325dc1e2810d0c8603541a0834300ba01641c989cb0072081c027403981aa01641a1834112ee04340ae80b9007225b40528c3713b900e601c808a878b035404883430862338a027c0b902ba0ecc02785030789167619e8bb485db0fa4290409181aa2b0c17680d506920cf41a38bb701aa25dc1768433068e0d240488b37021e316c323855f82a2052c52642ed92ee0bb406a811316cd0bb62af805912ee0bb44d480d5086e281c19d89f3012225ac0a8864685db0bb406a455f81aa25dc02c810d13520bb62198ac2847f016411f82ed19d62782176c43300b2016c11f898701aa268c5c7842f13c5024600a83a5012108fe06a834900ba2da40dd855f170105b6565834f06aa2ef206ac0d500be265c2af825f19aa2cf40da8b4a81ab017c02c8977014a027c00a82ed0b3a26940b689f901aa02ac05b896513b202441e7823e81ab016402f805b1316043406a416d80b2017c02d898b021a05b22cec05900be167421889fa8b3b016402f805b1316044c32e42ed80b2017c17689f90b3a0e1c4fd459d80b2017c4bb805b13161674086843113491676218805900be0bb44fc8977134a05b605c80d580b2017c02d898b02ba035402e89c3014a013c32b816d0b3a309c3108c5904d20b1c4f3465780be) (ReplayFast.packedGroup 6 0x1bfc2528324815f0204012807f08de1bd434b80af020e12b433380fd130626344ca820d076e0b5c25c84dd19c61532057c46f0dd102ae055846f0dea1ba42378697010201ec0128107095a199c07e8953131a0edc16b83251852179425381bd0dfe261452c8505131e02bc1cb83c28157028c01381af004a02ac34b86e9020e260407e86668157028c01381af015631344c040ab8146009c0d78081138a0edc03d895b00fa266403f89bb00ae03642a889c10156100c4e4842f0862271c4d080af029a0502055c07f137601f44cc89c1041e058404089c5076e01ec4ad8057013a01c4249833503de30a461580ab02e22682249c6cf09261b9a34cc9bb0972273234acc29064919b64c58a37014602744d7858f0552090433686f70d761a5435382370576275a336c025020e129c36286990cda1aac15d898901fa1baa4d7c9af0df1262e4e1858f0df226bc256898b0db5279e36485590e09270e0518027183e154424349af894e1c124aec95d135e07ec4e749b58a6e11246504911922226d403e899d00fe274c29b89c30aa2279c15786ac93ff0abc4f349f7834e12224e1c07f13a602044fb89ff090612e42248702936b14cc2a582a90146009c0d389c3002e06dc0cd89b49223244468a84950b1e028c01381a91386067c15486949a2b125437c49df87061bca4c5c029002e0f4c64c837b16920dda488c70113161bd425684a70daa244437f498b8146009401381a91386070408486e90cce277c4c580fd0a8e345434b4d6f879a0c041d784671862189a677c30b19de1a221abc53706ad190603f80810c8135b62aa88aa9ad715543a24d618876305e60b845698c723842aa88e2874b0e946314ccf8876333a6afc3d70a1d352e0f082b69a2314b46884d3f8e4226942844cc389d2132213fc48d198609fc2904cc3844e330a66fc28d1a96042264acc091929328627484828c7b006c31e4c95844e09fc0d34bf3808a02525b2c30b07f5121629b84e909092d763f588bd03c2216a245cb5d091626e25aecb5d037606d45a74b5d9682071c5b24b498636107c18b456587c210f4179845707061592586cbe907be2fca558c3e3192929c62248a7094872ac4521814f16192c461e783a689bf137c62e4ab182a2290a51ec151029628f2136c22503e50716296819f04d906e60e28ab103722e040d88b6895632ac40e481b716b92ac65a481bd167507160e281d3039a070459c41c5837206cc0e28b6483732d3c5a081b916a1296e17784568a9310842a44a47948e053c0a58a5a948f291c0a88b1095232a4450e4a5794ae2842551c01d00d52a7e5118a9f029a2ac254dca99029a2aaa548caad029a2a6a52bca91029a2a8a521ca570296290a57ccca115f12fde21d8bf69943127c25584b112812be657c89490936250a57cc495094e25322cfc4ad129115ce2cf857293233284053412d825a264408c811713c526460968987025e2642096c12d0256045457c427b835a06a413d8c0899ab061c0f54a8d822a2a32641c18717d92b4e0af8ad2988b0b5c1db8324856b091c15a41238246059c5438cdf13451c5e38c85550e2d04360868117142d3006034843686e303241b84ab7830208840d34807818e086c120480585c20cca401c33f07811c8611481ac8bb7139424145ab87620f0a2b8c571100e15643f145718b5614dc2d58571101212d460587f28ae316ac2b885db100612b469687f28bb711045898ca70bb62adc607863f0911176e6538b13088231141b583610a1e303c24445ab900a127c250880913ba1fca2b8c5710a6a20222b8c49f100a14ec68a88090aae1f8a2b4c7211a7d0b6e02682da870b300421441e788e611b45cc408d85ae0edc02b807902c215fc2b485db0b5615c41c281e7027e0232630cc090355060e0c183331a1200bc13d81aa817b0ecc20180bc8647031421b41ef876e0b5c191418983de07ac0c484c6986b110c264447589c214220d0c4e1099105ae0d08474816302c40b58c3500c9308e182845e9097043c08689aa84db091c15d826c908b3354630482f88fe350a161c1630585207e0178c828f1f014c61142bd82be0af2395cd5f105e1cac3c781691ac21084422884b08121cac2cb881e9ad3012c5f380f89acf121c242844b065535960b4859689db14dc27685529ac7346c51b4d61905e155c60288509abf3574428459787c203c41f6859702a5321610f8c849abb155c4174abd809e2af44f1810f15f1356e03d808107592b161ae8ac49aab145c28c80ec9a83111417e845e802b155c00a4cdb882a10743674b7388fa148213ec27d0a41138e2718d550a1507f60f081fc968b127c44644179a82103420b888693472a1c4d18cdb12e929de17e83e507fd29c626f84c885b7020416d4a6594ca2dcc53b81f91699299653281f503f629c2532ca6503ee2d126acc09d014608e26abc21903dd355610c821f099124b610c81ea824b010c036404f809e049408889908db324b436c893485b70b6c0184d538a3a1182545cd53156225ec08a8a8a9aa7354c4c8812115b9354e086810f13513546173838a9a9f04241464d4d844e06a2672cd2319ca2482127c53b049e14826a5c28d1a93039c2904d47899a138c0f54d4584960934018424f849e09440184d43845206a23adc4190eb532064f28b8103762da22bac0570ae9))) (q (q (ReplayFast.packedGroup 6 0x87c35d8376817b15dc50d8335016a0f0450e805707660f1c16a80bd100613c427d832514120e4c513846909821df42a88a13143201dc0af82cd0d5616640b7812f0212042c50b825101ce09f21e0c335016a289428083c907262f821d8c0b5077a287c1cc83b107811bfe10f85d30d751bee064806e8417080c10586bb14291be62a88a188def1574335435b86b6289208cc119144502e62e383c0816b02d405c86f4816f070c51240b3816e02cc37aca0d036e25420e7c1cf141d1bc60ea89508dd709a40d346e997a625420ebc27503ae285a373c209142a033c61d46e1818e086c512801f00ba029a0dbc6e1143a19ec512801f00b218bc50781c9036e2854510821b18bd1b8633d8a25018a18bc5ea806f141e006c1b381c9105e285428388068dbb30ec50a432d86ce2a8c196467b942228942c3c4d90cf6285205dc4690442284c10d8a150452289c02982031912180c26d84f7144900361108a1300ee086c50a8229144e014c10180bb076a13ec64e400982ca014c1358009185630cc2d0800d00a90026003800919ad05de101821b043a284450c817704d601542c38cc08dab05740af8a0905022862367ca25014202740e789510d761a2a0e7c1cf14491b260728d488d8b09a41408cc114111b060638a15144a06f40e981c91422285c6108a0e8d77016406380a68d7309a413a82811412043460e46b3885e288a355c15f0412168a354c077041e30aa2a6c3b307620ed450e8a1f144e02044028c850a9a2852353c1d714491a9616f8c768d4709d450b469f81760cdc2f285ab0a02289234cc3b5144d1a5e507868b83922852343c0c7142a072451241b7839e07244a88a15036e016400f8c84836f03141de8a27001628542e18a0f036e284410d85070481174e00f8a248a9b11fc50884d9837a2892048cc8d1425002e1d98057068207540e981bd0392254450b8a11141e18bc6108a0d1432057c26c854d0016024226cc1c9141e07544a881d3142e18bc50681bd1422308450c815f0176082c1d980570ba630a43018c2b09b201dc25b81ed14251a162a88a268cff289433dc1b70b86283a33bc67713e60d0c5d94677866e0cf4501467394862912338c70d0aae1c62336c66d13522cc408d8adc8cdb337408e813115ad19a633481f903ea28c2334ca2b03ee2b92333ca5d0256046c56d466195762b021ccc66115920e64510466187360e5450f465d905e11fc0178332878f0ecc19f83c68bc7007419745d9809a0c6a193c3950b5612e42f185d9064d16ae1ca85aa8cb3222c2ab88fc8c8b122c5a88b69036a2792245c48b038606dc4d9448b9676073c4df41cd839a2d040eb89ac839b072c0e689ca885727543b08c8082470dc405540af87c210ac21340ab8916048c05580ae8247122c0e481cf036e26f2088ca871346048c4b9811112fd18761a1833713e9176e1a68bba8b27031c0374571980a138421785068287110427285370286120a282c5050d01157e28d85170bb507961ef840d07d9007e0f2816d003d124e1f080f107d9079600f8c9903ca29642ab84930a0b19dc36086b90d6607bc34f4493803e12ac34341ef83c2124a0f2c641193207940f78505152e007a282c1e5010201f428285710d16192c33f8383027e2c540b486808a0b0794040807b0a0a157c04385930c9e1aa41c18a5f02d21a7a2c9c1e500f601f409f81e1147219a40b486c08abf1a8c0f086e08a0b01fc03e84930d46196409f8b0b02d21aca249c08100f601fc03e808714de28fc1c1813f0d5107be03d807f0cc219ec36e8685010e07bc52a81690d7111be2af8a9e8787107c37e43498616356a11ec41f18d9083620f83fc83cb02740b8416d8aae1554362413d87062d9c213401f803e00a409e832b1a5a0cca09ec01f027a279c0a1c02909ca141c1e9832a827b007c0148332811b146428e848280e30d240b6401f80e2007c046413b99362a3a06cca51160e053c550401f8a6a007c04e80a31322070c6028421004a005c07c809d02e201ec03e81e501460b1c62686770ce619c432482bb15d2043c55a40ab838607540e78b38811b1ab433e808d0e0601c40eb81cf03aa028c04e807f00fa08e434781e116862dc458d826314d5023603f86410df21254253870114e21c12009c13b027a004a038c09d002e2f4c05580710286356406c85350e02128436d86410e06009c05181a90102023457881bd0dc6277c4e240d9828601c429a80d883df1a940f086f083cb324452b814b03c7053c529414380e202ac051809d0cba050c11e80ab00e2139432e414389ca3124320807f0a6a1c0c38286ad0d1e08cc0f089ce80e3356403840d996fa1c12056c971152101c60a08070811b276423789bc810b2574042895903ea257a042c1f703f226c2038c0ab0c82020403d807100fe01f462481ef0c8a1a7438186c9189a1ab410682bb133627444b089e913ae26240f181e103ca02b41db82d702c20364046809b00260e0c2c98085028507be05580a3004e14c40f7844113ed07be6028c070c82028c0f7420d80fe01f44e989ff133907be277842f0a1d050605182c681573124055866d028214d468a41418a721bd438084ad197a1b52057ccd1135902ae33689110146009c0d7808100fe02ac05789bb138a1a644e683b705ae11ac10884dd0dea1bec30e84cb1852) (ReplayFast.packedGroup 6 0x244069802b016e15e405cc15d040502de0028a1d068600b403c8001143e01941c5856f072602e202ac283000a28740718a09004200945108c5f141a029c0ae80c912a2045402a84030d6501560028a1d01c6282404880d3020215d403c833d143e0db450d4011805a01dc03c8a13143e130c1c8400d80aa0044513800d1422038c504816100ea001450e809101a60084012821f0506029c35d80cb019e25445068a21022a0ecc05b878e80ab038c504800d1422015413580d680ab285402a80d794320044342405580aa02cc0068a1101c628240b08075000a2874029809101fe15f406b85c50806288c21882c1059a283207fc005143a008401283b3014e2884064828480ab02cc0088a27001a28440718a09000a2874016822b044a2864509826b057a0edc50f84eb072100460068a1101ce01540028a1d001a284423980e31412086410e8a13143205dc13584030022288c06ac0b5085e288202ac283001a284407380e3141200345088005143a0eec0b0809100ea014c2bf85770afa180c239802d09b6137427884b70cae25445978a210722175450f4011800a28741dd80e314120584048807500a615fc2bb857d0aba0034508847301a61e3c02a84d9002205d450a8325141e0cd403185e112a10036015800d01fe02cc06a8a1481ff003407f802b021a0884113821b1426286450a82bf05790436006827c81ff001450e8021004a0eec1d98a27144208a42c280a70192026e01b8950801b001450e802b01fe089c141800d142a069c134827501360eec342409b942e038c504816100ea0244069878f03a2043437a400d8056304c03a80e31412058404880ff044e0a0c0298005143a003451083b3013605fc36286b908062834161c4311445003609c800501c6008401280cf17b2003207fc0ff14490af60028a1d01c6282403a816101a6024461984031446014c15782bd040710c450640ff943204e40028a1d01c60084012800d045203fc1d98203014d03fe071800502720034114828308d228240b08075143a014c0488021004a15f42bf85c50aee11e4053820306820c9416b8a1f0586284c26181ec801b355404684830a3603b2002c005142200340724005801a254400282690056304c01b400d989e11a4002826901c6282401581b7141a05741b28a1904d6284407f81a706ce00345104365804200943608a25014e08741138a15023306f450840ff803201b205ecc3b142102de13586f88133038c5048021004a166c0678a19187609ac5084081816e2842002c02d065602644a880bd142200dc01580050436020205ec0e5013302642c585c7066a06dc1b3836306d228345108a1b14460ec405e8a15000a1bfc34c409981c628241b28a1901fe02640ae8005141a28540db89510782089c23d40ff86ca28640718a0901a6008401280ff0232254408a8a0d144a25e40ea436581c62824069802102ca03fc08c895118f604541b28a0d144228942a6800503ab075450a4119836e0da408c8a0c800b038c50480530122034c0168005043e086c10e8219144e284450c8a1302ca01dc1e48c2b016a28841958365144a11b4335855d06ce16244a88c7b18b100160718a090122034c0108025014e187c35d80a9019628844a88a0d022a057407f878f02fe00042b6800488f7038c504802b02c2282c0a280e9040a06a2040c081144e11fc0d4447980561baa1e4c5a10c5a19aa164cc33057f09a40d5400f801e254210bc1bb0dd1038e10b80e3144e08a4508821f01cf136450a40e3842e038c50a821b142219fc072c0b712a1038e07380e5005a136450880e3143a081419940e381c6282c10b84d91422089c50c822114260abc1e480b300ea024423c895100a20eec04d855b08f6285c16482be88f709e40854479842e028462543c9842e038c5058021004a056c0b18a0d143206dc4bc822712a228541e0c1bb14210d6e1ad8a10842f085c1deca11004a0d6e51282cb837a070c50a86bb12a10a160dd895084a3153c290421781c6282c03a80e701ca02441288269050a0a0413c85211432285c0b18217143a015c13e815f0892289c0f683bb14260a0c2be85c5188e0b241658a1518a22832141c021004a02a4053421784a2039407382850a4200ac23d81a8840b11ec24085208407288406780c90de22852048c217144e08142748091040609f601581a8842f081404882030056134410b8c5d0351085e04882030056069c10282111426131410b8a1909a209f4048820300560a0c24181a884fb0244015835b143209f4513821117da284a13ec02d04f90d6e048802d042e289c13ec47f0665094601581a6840b02441018021004a00ac05381f3142608141078a1514321aec4a886cf144a283c0eb8c0e842b06a40afc47916e502465088213143208543424081876a0eec1dc8a21143a287c040861e806f2854007c1d51449000e0b28053016a045400180370ace15ac2e6858301fe001c007815f144e197450e83b30c161aa42348090806f02d4002c35b00c9000e0b28053016a00040028003006e03fc507858b184e322c2bb84690c16287423f8a2702bf0ed410b8c2a825f286c50e82d50766015c0408335016a04bc5138251141a09f402c80c70d7630ec2e7821d1422284c50c847302be1a54354427d877a0dda128c3bd036e10c41ba412f877a)) (q (ReplayFast.packedGroup 6 0xac00c819a80e7080422c406b89c2154a032c2f308ad015628d819906221192029c30d07fd01462208462800b001453c8a6703ea29ca027c3cb075d001e55e8007009e2a240938986809f04740898974806f145c28f828a804319dc1a789fa80230e0c1ce8ab0801f04b4336400b85fe1002004c0c3011d001e027811f026204a2002c00516ea07e45a7400583f607dc5a34003892e2aa43218908800301ac050809d06b6000c506800100d602740058951000e286410486e7142a288400280970041001e005800712a1000e000806b001625440658a15040e08245088a190006071c0078a0e800301ac04f80010012153406640098002002c01b806b01a2002450f8011143a0f54621400980160ee40044037800201ac050809d019e28841ad8011143a002c4a883b5144e11fc04d401180160ecc1dd8a2100130024513400f82f2002c4a88275142e07440298a148003002c4a8800100e62844003c0110007002c4a88c11039d000600589510102000c50a8001000b002c4a88c0f039d000e000800b12a2071c0dd8003141e05e4508400380d6028400589510376069c5084001943201ac04f800b12a200140398a11000601dc03c8a13143e06040008a1b05b6283c0038a21019e003a003c00500ee284c0c08079143e01ac04f82db141e002c4a88007001f071c50a400780d6002c4a880cb01322832000c003000e000413480551412059403580a9001625440078a15019e032c5108a0d069e045460d8064800709a402a8a0902ca01ac054800b12a201446158c270166000c01b40b380aa2824035800b12a200140668a0d051e0524505400380d6002c4a88055141209a40658003141901ce00580e480d701ac007c00b001d01ae50a8a25003e002c4a881c3017901a660481a88017002c0698a14801701ac0058069144d01ae035846901aa28740058a27144a007c02c80050142031c0648a1514420ecc1a08073142211f40e481d3141e285c0208a0102f209cc018815f0d4a0b4c1738a1b064a287c614869e80e72894050801f059501ae512806b0b0e2842035c00b144e08a46a18c870036283c3438bd280d3289400f8059014e08a408c400b944a007c02c8005001611a4236846b142228746468a1300d2288405a83b509ea01cc507804102f2321c01880a105a60b64170806b1436287c19a832680e71a1c512800b08da284400f8c3b0d1501ae2f1806a80d30324196400b8cf602dc03980d5143a0eec512800b144201a450d833b05aa0c942bb80c900ae007c0db8a0d191a284c10880bb0daa15fc05986dc817728944d289770d2d02de06a8a1d077628940058a2100d2286c19d82d5064a30a402b84d1003e06dc5068059000a121c05b804102f200c42258483047e14ec5048c0f156e30440ae8a151426286405986a8816f134406a8487144a002c51080c9003e30ec34b400b81aa2874512800b142a164c05d8a2301aa2874512800b142a0d0427a80b506de286c05b8c290bca04bc06b40bb81c601cc06a8a1d144a0d0427a80b50776015c00f81b7078e17942e38c290346100c50480bb041615fa071c0d5143a28940058a15018e134400f8c3b090d035e2d58a1e81ab289400f8059000a034c50a81bd0392074c5088a0f142e01040bc803105c60954102818281a7289400f80c7187619fc50840bb941a056c59e8a0a8173010403640b787660cdc314409b866600a451281d5187626946458a0f019628340678a210133025c0e58a16812f09a413c82751412000c50c40918886119202ac0050211014e10d8011034d00863538a168023075c512400992a200440048c57142900462e9809b001b087c2c2400980ba0f02002c025004200b40028a1d00120eec1db83b3144e287c510838b19720f2c114821f1422285437d82848013014c008800d1422001450e80e31412024404b8055144e11cc00480b71431025e008800d1422001450e80e31412034c04b80b50166288450a8099043e08640828a271426162423986f680ab00440068a1101c6282404880d30456089450c8a1302ca09ac6164011800a28740718a090806288c06a8005143a038c5048403144602e40068a1100aa286400880b7843a039a008c01104d201541638a1880ab038c504800d142209ac008c01100a700341de401180222854050800d1422006410b4011801a28440028a1d01c628240298091043e08645138a1308e601dc60c866a801b0034008821b142a02cc0718a09044e28640b280ba802300341108a1300ee024410d8a150166038c5048053044e28640b285a30b3215f42e280d30056004450682cd059205940b780fd058100460718a09000a2874008840305850046006821b142a02cc0718a09044e28640b28221142601dc04880d300560b22006c00d141603ac07480e314120244069802b050602dc02a8a2702be00440d782691866059437c4055816e01540028a1d01c62824069802b01ae25441a1827d08d2068c2e8817f034e09a465d81031432046c35140b780aa001450e80e31412100c51180b701fe289c06b8951022a080a07fc00d141603ac074802b042902de02a8283001a282c07580e901c6282404880d3005602dc4a881b7141a057406b8a2702be00440d782690f1d035e0028a1d144a1b840058a14816f001450e80e31412100c51180550506) (ReplayFast.packedGroup 6 0x3a4292843b16422dec1588c16830f000c189824105e62c840c381e6855f155448142118986318c1088909120223ec074813111d10846001831304820bcc5908bab177229345b5847310da061e09f82e080b3061c1088059055b234c2ac888280b32bfc15688ed11b223cc4778d250596183c2f8874d00b22392156caff05920b5408dc2f302361ffc4808c05081234ac011411b823615644468d0f19b108460c3829715fe0c4c14a80030482318c25b83e105e62dec5908baf0702079c15782b1174215442678bb90872113c1088c17065e2eac23882e51889079e179887310da04c4433418783ce0ab42988c07030e13ac0f542ad852e079c14a82ef00060c4c1738241055a21943fa813f010e2c845918a4f072a259459242ad87c20bcc5d08b21027e0b6c15642ef8a6e2922173c3130006090463183e105e62e8459082e105590b9667184dc855b21c44848901055a14946b042e18aaa1eca16dc55510e50b5e479855911110b56470855911090b4e295843b0a250b2647d855911150a66438855910a90a5e46a855511a50a5647982878aaa23d2120c8fd0aaa23ea0f3c2230aa206220e9c5570f2904ce27585528257113c1c5411b8936129c47b40e581ca1d4c14b884081cb0a641528728814b1b24084409f81ca258a02fc99302562b7a02ec11b022e26aa02cc40f17d1003e00780a5013e017402c823904be02aa02dc549084233c200ac51f07fd003e02f8557001e163c02f81d30481003e2c7805f001e155c337400f801e00545538b5e802b163c0f386ed0b1e003c0f386e5002a03bc02d80fd03a61a6a02dc40f02ce04cc68b858c802b016c02c8431000d003e04f8171002a016c02c841f001d005602f858f002a074c02f85570b1e017c120c2950d35079e2ab805e83a714e4666405f80be074c052809f00ba0164120842a80bf017c4ab86bc80bf11a4164853d1016074c14382c900be0a9c328405f80be01740f3428783a6017402d82d30d22154414342d38592074c02e8aca85931b1c29881d30a961b1a0e9c2930d5e0b4c361805905920f4c0e942c985261abc16986c312ae1af420486b705aa14ac164841f0d8e194435a85450c6617ac09d867485ab0b4c361895705260b2440542d385261abc2aa89dd0d8d0b360e389c8859710ec247845685931abc1e980590846074a112c225128612b448142258942125447e41bd837a28142ce8bbc811b147428c851f0912341404641e5898e13341128cd4837b198c0de89fc827703c40f240d981b204ea161c2c3029e053455742c38002052c5304151928a251c5e6894e81b303640a8814b14750b062d881fc857f0afc2558647096a23ea15fc2bf0b3e242215fc4a70c8d0af619d85da851f2edc5df833717810a2e14588910aaa224a145c5570ab2242210ec21d01710a1645d855912910a0e5958a79029a2c7213ec383160909e6249813f1a0509ce1178237103102be3a288a1118622c444b87a301e20e0c057426b883e1002134cbc507fd08fe6a68d43198908ae0a380ec844f0f8c44e422184422134151882a84430a7414a88ba843f214c46382bb1101038e51980e3146a0e6c580421d80822f4c0508c87043a329c5e7421d8c5e0dbc600421b917212ac463421987ee2f5a10bc6fd07a634e20b2c3d90a15058e13a8cc482c30c84056415b82b605840ae8165161d056e10b815b02c62b6210bcad3159d0856206875e84271244675420f97722dec25c8bae83cf2e7c0f38b6884170f3c28783ab0182022a039c22f032601ca032c2f307e20192045c3ab01160e9a104c3e3020304fc08042078a561f3a101c2c509d9080606a848c83ef146c1f28cc3072107c60e88c8f036d077615d81d483af12ac25a888a83ab04fc1f083850569074e02f837b0d5d060e25887a2806f00dc113818283a30aec15a41cf9566212c56f41cd839a2ca427b8b34839b140427a8b2c807b00f409281cb86e20eba0e4c20505190716109820f16b507061f18560837b0d0430e41b7852a07120c5c18b146d06ce2248484835b030c1d241a38052207a0c5c9571a35044e089840a8307145c4b64021804219dc1a3833f067227c2010c02103060d4c1a589f883072e9c1ac89ec804300845d44181971a2e520bfc227035904c621d8491081a04c20bcc0cf146d05de52d82ef06bd04c60988be882eb127c0cf81dc82df0df431a837a82b306940c54153882a34c2098cb1f0bdd04be17983df01e20562010c021177504b62748c5c825314e46a74127889211340f9411f87a6109208cc30108bd044e08984110e45044e08984150836235a089c749081a1d2a086cbdb0a1d035e06b8669145d01a6145828d044e01a2082c227035d040e09f81690576054c2ca82b482030e0c5e584ba81ff04fc15a4097848e1642040c081012d03a668c88e105de2432073c30108cd03964f8839713dd038e5198afc81af020c3348ae303f62baa06ac2e50655034e00d802b01f1033e11382c6819b02840b840cb805600bc67e830f063102f60258bdc817702fc04940b787220ea205ac2f307dd02ce25e85bd056502a6172832e81370f8c55885f7080902662a582550a41020632281c10399000e0018499010212a424e8940810312640408948812f19140e681bf036626e2040c455093234d203cc02f03d607c411283a280ef)))) (q (q (q (ReplayFast.packedGroup 6 0x105442a86b1111204fc1f185fb0c661514248818b11190b3e5e58a84823713840ea811a81cb039441140d781ae047404242cb88423012164c13f11e90b0614e82a70e510ad627785528567095414b42b1846a0a0a0e2caef15ee2bcc4c38af5038a188a04fc09f12d20e541cd8966855f0a2c298854900050ab605282908403146c28f82008127030404942698876021c039400f801e09a2086c00f0219032e00780ca8533003c1e24297801e1a92127c00f049d0a1e007839e84ff003c6a24279801e32e2136c00f19e50916007830e8487003c2814241801e0bda0d1c00f0345088e0078c668427003c63541f3801e16120eec00f17a1029e00780a683b3003c5e44031801e00c20e8c00f178906de0078bc6817f17a412385e6817b1f842ab880080d710ec2958a62804714446994003817e008c001886511b6221400787a70d9a358c46e85310e921fd40b482a1045e269c0bc861111be172403582b905a1025e21d82470a5a144c0e84003801e076400180bf004632646b18531079e07cc04b88890ff21eac477843b02f2064c24a807311e2020c27083a303be01ac1d7850b063202f44bc8147009a036204bc535001e0f8464c8d63079e025c4468823199e1e5204bc213012e20ec0ee87ae812f0f8421d82230a5a025c2da81b6844710ec3c6813f134e1254039860701062fec63483aa84271dec3fe87d703e304fc0f841f391da222c3d688f7027e07c441c8243081235943a741d98006008c05f886b10aa003c64c8d6310da10ec1e787dd032608bc4d3849500e6184404185a9075e076417582871039077e28c851d049601ac5f681a0817f02fc13f413183e609b41118552817f04c401180bf0005055e0ef808e817f0754045840902ae084a045c3cf086e32dc05f89970116077e00e839082af0f3c0e9813f03be32dc0418735092603c40ab41df827e0f841e785571002241c0f08cb70852020c2ff85f90b5e0b3c0ff41d5879e138428341d383a61eca09cc409086d04c609c8872825b04fc24985ed0569008e01182d4816704b462189b480470a2c14c802305ad01660598aa480470b24011889100b220fc15d81d50f61016612184090ea235943d8402387c2008c2ac87e10f2a04fc02c888f03aa0ae460384e9110e22342978bf680b3091c21e81e1056e16ec302852f110d008e1f085591046090c39a840904f21e52001c1310006008c46588c9119a0f840ef88d1087a14d402c4179934e064c11780b38582184202cc88310c614c441a8059119e13940bc8d6680b30aec12380b30a5a016425c85c08167091c05981e10fe5077e298812b89c2046e035812b044606246a88c82804704c4001802311b2236c2b888df0236003c36681df1ac623720efc383084e17f42e589a70fe9016612382da8047003c098800303be15c414b80230da201646b188ee80b315c414b802311e2090417982ad106e12541228d068047003c17980590dae008c6b188fe80470f84156883d092a008a156c43b048e14b42db862a852f21a402c886e850f21a4436802399b2183c2f88023048b102412141df801e1b4c6b1886b11da0f8447b81df11f20e0c21f84270bfe186c25f81e10ff5077e47b88ed0256077c64682450a56239a122c4e10a6201ac15c886b07c20a5c1228287056610e42df84c70c023472122c24504860aa4204828d01f6239c2ee813f0f5904ae265812b03410a5e15c886b10720b1c1238223050e10e40d041318262220c2ab88d4830f28dc27285370892061c26f429588ea054428342878c0a314c2dd837f0566077c265424187be2392098c131042723d42ab88888263000c32c813104fe084c12086b1031509062ab86db0315084e1f082f30482224c447888d082e084a120c241050d09f621e838307c20bcc13e8c250c5617bc15886de850f15942ab8906826304c413fc8e30aae2212098c00309c204c429b844909be28dc0c3cbe11aa209fa098c65905e6061c449888d0262221a0c3c1870483155c1124211801e1384283847514b2131c2cd851500d5061e17985571206336430785f10226008a0a8c00f0b36331209cc55710a9000e00182ac801b0f8413c400385ae0b24006800300b20b5208dc3e311ad01661c181868007000c4828559111d003614b8c630006090400688f3120a0afc2b2400d850e003c001831304820bcc02c801f02a20e0c1c684fd09fe13cc5d68b83001a2ec202cc2f300b20e0c655831d09f2329202cc555120d000e1568003110a0844001c0590006046c16482f3027223cc47782cb0c1e17c46028409184a239209cc2c905e60164001813907c230142048d28823714c4224811a8007016400184490a6e046e0a28c790a41000e14b8c6300b2000c09c8241052a0bcc47989010236336214ac2af05e604e416582870237181c5fd83e10851016602c8d51025a0ab416a828b00b20f7416482f3052a046c60288ef08122a4c165429585920a2c08d88f283cf00ac2eb40e9936a2f84096405980b22f84074838b05d20a540f382ac85b72fd421342958a6214842748bdf192a301a0f3c1e705a908462ac88e083cf0dfc0f388ed11e623bc69282cb0c1e177c1d087f9010e1eaa0f3c37f0592061e17983e1180a10245ff40e9852e01645f089b500b22f8414a8c630422000c18983e1030e21c4484890111f6) (ReplayFast.packedGroup 6 0x8cc57640138026015c2ab872680af155c009829500a2004c3c582a70faa1a4c02b882b103607840c5882d0a4a10fc2a286330b5a17ac30b84bd09a220a409d8827016207840fe81ff031a021c112882480af064c552860d0c6e33ec2a2401380ae004c01940578aaa155c00980510a520a742a286390ac618cc2f585b90f461fbc03180571141018e14e853d055602dc4488063115603f409a81370296038442f40b7883e0b5c0684057827622aa019c5571ad5008e4508023112d004e2ab80510a7a0aac294829d0a8a055c01980b70c6616e4009871b0e5e091c0f082b7027e1cf2009c29d02ae014429485450c6216cc060814300a2055c29e82ab006614a414e85450c6e185405b86390ac618c42d985a70c6616e400982cb16ba216c4538063048e03f415b8135029604da009c529087e05ac0cf8d1108ee135402b815d00c60c7c190817503b6215c118818f032207d41238013056d057642a8d3d048e09c2060c6810fb6091c3f380fd04e2067c0c587ea816f1e543868063030102c611685088067155c29e82ab053a01440ab833507a630f40798d590472093c5fc86bb016e030459989e514fe057408a803301621c6c043873683030b3c4f241578a5214f402881570442151431985b90aae1e7442c81d7048e0adc09f88ae82af155c2948051053a151431986090c2e2a9465582eb03020a6410c83cf16220dfc69b84d10a1603040ab41818a520a742a286330c122a9429e82ab19560bac16e8003055e08641e78b11185e310c0c08337067a278216ec41f17390abe0018ca903261f8a14cc1930fca008c3f142958aae1554418427f8aae22a2127c10b15f509161e58c9f17fa0e9a0b5c43f09ae05aa112c68906920b946774117822e0892065c0270195089e03a824484330f3c1d7415185ba08620a1c143031501d62228150802701d400940cb8036032a0eac41d03a9080628b8200842b012c18d41c58a6e0712106c55505290756208873a838b0a6415740538a3e348412581d300a609fa01acb27159a2cdc01a8a068307089c44d4153860e0bd40e981d1041901462aa805081c3091c6a540d18e8a054c4554095805e0b8c0db4051849e007c0ea8051060a060c23340518aae03443d1855701a2003c418855705de014406882fd17e20712028c1d50aae0bbc068824f001e11045a58051042a02542ab88a1112e34bc29b80f1010e148400080e101f10bbe068874483ab034429e81d4853f22e424888be82a70a7c0a942d7820e31041f383fc842b007c10a40518332014214ac2a3053a20c210ac08d065209fa0e2c49f1261061e10a891d08361d920adc5570eb5034624f800f049e061c61e83d301a20bdc08580f317f20b1c0a3815b18e215ec29e82ab016e0e3469f80810332065c16b802d06660bbc0e28557001e0a5445380fd1059078e52b8a3d03c62c2205bc3cd01ce0c0408c86271862111405b418781a2061a17bc01f0a1e03cc35d42d18a4a0b42177c2a3053a20b216acd01036d093e24f84b5049e0b2a168c5270a5221220b3c08702cd093e25a853d01a20a2a038c071158627b41a689f883af1fa445b81e110b1059e078800081a3007c0c5400f83ae03440078167060a007c0c1c1970332074464f4167860a119a007c16701a214e40eb801f1a8209240cb819903a60744290845d001d059e0eb80d1049e0bda0a8c2fb08bd03460a882ef0a82075c29c8b1305aa0c3c168801f040607640a8823b014e2d2c0cc809501a2059c0c1430f994e075a0c1c5570306155442f88a10e8a165c45842d582a20b5206fc0df01f10bf624f892485c314e465a40af8aaa155c05742d98882332416c8cf485ab155c1704295893e1d020a8c29502a215440eb801f0a72062c0cb82d50513092412f8288852b05442a8801f03ae119c14a84610316111c16a82eb04920ba429c829101f632c41528d5f0d7605bc20482fd0aae127c44f42fd8aae344c1f5853f0bd217cc203849f114d054600f850702a2142214ac1d7003e119c23082e9052a029c1ec850f018221141d58be702120ba400f8539014e0f640eb85070316111c16a851d19cd0bde2ab84b516890ad629c82b50aa608a414842ef8aae12c424f88be85d30b142738cc485c312d417042e780ce10dc1ea862485cb111422381d2849f110429d801f19fe0c4417e8cf7049d0b86258889085b732346a184c885af007c120828708bd0b560d48d4319d90b461b1821d19910b3e05c812508cd0b2e2ab888c852b007c270829483af075c0c3c4ab093e061a164c02f003a066a08bc4ab096a045a157c1d10a41093e0e8824e854b0f5c053421b80ee0fa20d1c01d0345075e10d84e5043631c42ab81d683a703dc0e9421b8a7a039425181d58aae086a0e9c0f50061061e2ab88b481cb15542ab88b8812f091c0f080e48007000c165809682ab04fc1f182ce822f127c47b40e587060f8c09f8b9b0859025e04b8753012e155c39a40bd82aa10b204bc659017a074c43982c9112605a44758801055e23d41f18097120e0b3c46a83cf196e020c2fc409791d623d41f1887311260abc0ea811b030e14e44818097108102f632c81d3055e02f4168829f01ca0a9429c888710aa046c20a8527111e222409f83e3059e17ec44185f5079e32dc0418407022e17e2168c2af03a619642ab88870a4e)) (q (ReplayFast.packedGroup 6 0x4b62b4812c820721fc39587750fa2040c49e42d38ab21e943a38833115a22cc462813f15a109c61388758819f033c0d941618e221db40b0876284df09e41d542318722082a03ac24b00ea014a097c12f1145087e45d887b1286248c42682d3128e33a42968247160501d603a826e835f21842ac888081ff253449b88811256252442980ff07be06ba07fc7d31102087c42980ff127d05a646387d30fee1ddc0b48230820b183c2f885590e8e0bec08242ff883e002c17f841f016e013a17ec8c50fa221fc49e89291aca1dd214dc29b0532156405fc7471066230443088a31a260bec082852d087602fa17dc7a50e8e03c4451412d8fb21f7c3c4880d0fe21c9440882bb02590be662d8520812f21f43e789331276213c48b8097102901ae123806a85a70b4c42642f7922a251c43d87cb109a24e44098097125d0b4e4a3887b1786204a0f7c7030cfa1ab434786e303de1bca0f2c2f50ab20bba00ac1e5198e005214cc92f0ee60a642078922858319343248a290c9d059e0b3874684df31340a0867d0d5a28a434e4001948e2a6c000412f908e248448f8927124621dc0978d23035f091c169412f908e24a44068bc310ed04164568c93114501d60d7810500e902f60b3816904de04bc490880d121e21dc6918383027e021c05e4211842204ac1608515034109f613787910f9e1edc3e587c10f261f14296840f04f909be078800105ba021c13741d783ae100217ac7f10f4a20cc44c88ad10c222cc04b88c482cf1fc43d2889902ce228a177c94f1236214c49b88190fa624fc04b888085db1fc43d288991166218409f8087149d0b963e2813d0f6d0b8e2bd85a50aa5008601081ce826707ac5f68132859b1f4c4408777059a231a14dc21f0fee0a6a16ec7f10fbe1c943ec878902062042166c853020624fa032c5590f4a1d1c460889900ca228a00ec01d0a2a0b3216bc38b09990b5640c80458ab21fc2004ccf9008a00245bc83a685a30b7c17642cd8a9e0e2c26341fd86f207f2122c12b07160912165c2f918fe0eb400483a6804715542ab8cb30046039215ec20d00260af407240cf89d214dc0678552858311d4496802f07150a7e0728557053e155442f429f85a2155441888b1117e0a7c455824707c610ec6698b6c857b15546598557004603a414f42b98aae15543a2841b11410ade224865283f71e1438384910241043e1e9841f051d038e617836f009d027e0fd809f021e038a0c3c1870fed0ac61fc8176833b067414e42af884a0cac09a429d8e321ddc3a382b10e490a6e44087d310a61ddc495812d127d0a663b98923127221ec3e58d65117509fe13f877683b70f6c14741218242076c4be41bb837625aa14bc29704cd05de07c8176852b0f5421b428f82e210da00ac01504cd089e189813480f3113c03c822685070a3c1a28283176a0cfc5d5428f851e0af45d9834117510a0e1a58339177909de4f58ba506862e8a122c5150489067613b819c84ff214c07e893684ef12bc254877084e31edc137c8751086244c0818898849f15643a342459a8e131a0aac7750e321d9c3b587330ee61d640aa872484131ef44908877121e082448f412f902e1f444a38935125204bc48c423192561ddc3e9893f0b2e2202113c3890999045602e89e51666045457d41ff850618845c241bf837e19ca0c1c18300ba27920f1c07103fe0e1a0d8c65b03622e720dfc955037e078a110cd4103b906ee0dd8a8283f312d40fc41ff87f235a20e7c1cf0f6507f609a8002839f2354471875302ce200206cc0d912a904860e78121151904d6562835d16a604d20fcc4a10f9d05360568955067a291c00081f9029a2a620fdc3990cc22afa0fccaab067a2ab20cac3a70c3201c2044c9db17120d0c5c3403b807607ec0448573032907d613b80ec83b7212c4c941b5888e119206cc0d9036a078a0ebc43500e1075600181c3885e01c20dec3db00e106ee1ac8343150106c6160875305820a6c420419d8eee12943b94191885e0cc4038418f95c22b9c0fc8a2c8307199c19e835500ba2e6206fc0df19c226dc0dd8b4c81bf2d8c1668b3e8097012c06f4181936e2d5c1a18b5482ef012c18c4175838606fc5cc833d172505ae36b86cb0d421a0c33c81ef0da1017e5c58b5903622dba02ec05d00bd05763ae876f0ed2116c3ab415786622b1207cc02d003a03e209dc32b004104de398875500b21c7a038c071037904d61ae8ac6823b1c94209880e81c3146c28b82d4819b03345c840d1877e05da066c9e3067a2e5a032c0f1091e10ec03240c399b6197c2088654811f33bc1858a7719f2011c04780c307222faa060c5250a4e229a05bc581011e0f4421b40758452154a031cd130305015e03a81dd044d004e02b801300c502c617f82448027004c20a827f00af155c02b84190025015e2ab80570a86004a02bc0570026075439a871b081214f438685550e8a0f0c066808b04460e3439e87370706021c05840578aae015c009841d082a1024443830507f6146c22f40578aae004c20e84151ada000c1e180cd02e2088c062805681630aac53d405788121e643f382d7011622941c688950706021c51a811d12cd004e00980571ab9018e2ab874280af155c009885d048e1fb4028829d0a52151431885b30a7a0aac69d827104de06740cf82b9117a28dc085823b1186) (ReplayFast.packedGroup 6 0x184c1748147014e0f642878c51016a03643e887c10f6e1f143e7809b0f6502d606c855701631e643d0879b0f2a1e7c3cb80c10642070204bc467182a01e2043c0af0039020e2a9814703e901fe03f80070a720b8a03fca4d000e14e412480830a3601fc0bd8bed055901fe03f80070a72046c52680070492020c28d8539026600bc01583e903d2006c043800b1aa2062429c80a519cd021e036807880ff001c1248083149a14e4043807f02f601dc5f68cb480ff001c0418087149a01fc29c8133003600ac01781e907d20fcc00381b30a72107c198806d000601c413c812b00f1021e0038539152a05ec09940838a72320c66a84eb19890206001832f026901f603e849b1236021c40c407d922e021c40a4079847602aa03ac0790fa501ce152816e80a709cc029406b913202d44514059847610aa029c2330fe100564a3887b0f9624e448a813f07062c8a009c0150f720f8c3dd400d81e20fb42f7860d154a064c408800d0fbd001e003805900a6004c003404580e601ac0224073903222043e9894f118e24fc0f0813f045e2c6a035c2330ab21e9443088c500d622ca009c0cf00260b4a029c053000e016651b81410315014e003853700b2014c03982e3028e08ec155872d0216079405882bf017a2e0403a82330fbd01d605e8b81046e01d2039c05300b2001c29b82e304760aac3968073035e156403ac7f1118a08cc0f08b7080e70bbc16680ef011d01ae0f0813f16350166067800680a7001c0678012805b10fc080401587c20f7c3df4007805a004c00a80bf000e147c28c8c6100b20f3c64c808b04a6096c12c8cb70812014c0418c2f043e0204075872d05fa122c21e807280b300b405f801300d603fc003802d002608ec00a851f0a323184155805904ba06e202cc5190a3e0ff42188074805b001c28c81df0a3e318412982590205005605f801500260bdc17a80eb00fa08bc04b819300b2063a00ac007017e092c28e85190a3e077c099823b15f20aac016806b01d6039c00a80fe81cf09745f98004805b00b405f800703be0442016c2ab017e001c0ef8af90476092c28c81330a3e147400a825d17e60014697401587fa0ffc00a802d009a2d2205fc00704b2354a049c80506ed020605f88ba80fb004c42888c502321f42003c00704ca039c097800700fa034c07c81ab02060204049823109c231c2049c12f00fa001c06981ab020603e40778bf3048a024a040c0f902ee0202081c23b0371020601f828e80fb001c03e80811872300c105835109c22112040c0e7000e03dc03e82ff022e04bc077823b0102004c396806b05ba0b3411a8b808103001c07b807d05fe00fc097818301022adc39084c880fb04bc00380ef17e601f4108809280fb001c07b812f01ce08ec0c18123083e05d403e880506f20db41bd407d825e08ec03e81830205048e03e823b000600fc09688051aa2078c1c5836d005e0fec0d581228307146c28a8c61037104b611d8103899a2adc0dc40e7800e040c132822512de04b404580e70849040e097800701de2fcc0cf809380261cb413882f505ba0e34081822f036226946ab818303c2024c3c9418394da060c5bb41b196fe29d40c1c3830305067e003826512dd063e43e879310ea09a443041838f8a021c489417580ce0a545e940fd81fa067c0c7412f84c2001a088c20d0221025e24a8096823321fc49e81f11295024e43e882110f221d443f819f0706021c5b0809314d101ae45988bb0fe220cc46088ad10c2231c1f1819300d503fe2ac80fe82230ae414f40eb8fb220543ef878903e2204203ec01303c9001e003807d004e005c03d809d189a06ac0b88bd3055604440df8648817b220449f87d304fe04fc56a407989361f3a016ca770591001e1558267000e00bc01682c9088a052453b8079002604b439680bd0232109404540bd9946117c12084250226073c5ce8a7d03f101e600382ab04ce0b2403c8c6f198e30fa00ec1670ab205a2003c2ab04ce0074003812d01d608c4009812f02aa328c05e827d0fa103ae009872d0556099c0cc81dd02ea35bc1e98ca3187a042c07981830b862fe407581110ce61c620bac425022602e4197808b19460c5406681ce825b004c693816919d215640968833118221844628523048e067c24d84d2800f007400982ab04ce07440d88077020e05d405883c3083e0554317800682eb004c39689770556000c08b80b9065e27945b482311a3e05d20d8c2ab0362099a0e8c0130556099c4bb823b03ca02c405c842a8363065c0cc81dd03a2060e085822a803b0aac1338183003a110c228819b0082013402381b1043209120d8c29b051e32b40278409057900760c182ab04ce09440d8819b00ee0104026804707d2148400e804f051f0abc00141b18556099c0c18251051e06640d8428f848a0f3c0d084e317c906c663782ab036230fa135c37506460a3a0d8c80506da06c4180838a83631094089806d070e06c2128c02b02f60fa412884c883070aac13381830a361454221845107fe01dc14b41838556099c1828307033601dc020804d008e041c0a483ff04d6100428b80a90006045c2188183029a19c2183c2ab04ce06640ee81d10a42042c0a38d54860b0aac1338977003605ec16b81a105fe08ec036842a85f709e41d442d38a6e04b608582e3028e05a409682d3035d))) (q (q (ReplayFast.packedGroup 6 0xf9c20f8221065602e404e81bd02d5024e2748c3480c3024c00a806100ee0b2404b800e8127024c003801500c201dc0a482c90a72003c28d80a50492328c1f483f3083e045c05480b90006075c0a681210e261c2c0b087070e1a05e438a4093801e018400a82c900ee024c04bc03d07d1024e00a8ca300c2003c28d807f03422be4003807702920b2429c80a507d20fcc20f83330172000c040c1d7029a048438b4061800e14e4007851b014a005401bc19704be00da016c7370e861c343a0873d005a1cba027c16d03dd00de28d824919be00dc0d4402b84be353a00ac07f001e146c003802b152a1afc1498539014a005421284090a36330c605802301c60f2c1018cb7044602f40908033049e05a2011c0bd0045005628d8cc3152a10241f283f3083e05140fb80030656157c11d82bf085e01c41d38061185e00146978015102e2064404843d01a1008e0068023053210f417e4047985e072a015c00f000e2a5428d807f0a720924023803d084a024c07182df00560684118402b800e14e4007851b014a1afc124802b056a09d403c402b800e14e412482d100560b6c03c403d87e6107c001803d085e0652023c0070a72003c28d80a5152a01fc124804705d234240a2804f084a047c61e8239018e0ddc032cbe305a1013e54a851b03420fcc20f8003022e013c1b885930a1d013e0eb807102420f644b2816102aa08e4002814d03f5011e003800f152a1afc149840900ca0106003800f152a08ec57c85390a36029435f807f04920f9416b82b504ea01e46178005006b34bc16a400f800e14e41248521006a027c020844906ae31d400782030722066c00b8047009a0bea007c007049201041ab804f18ea14e42908449001e027c045823b015630bc0218cf8809f001c124809700e90106007809f006a001c29c80c102fa0b240cd8041008e013402780808183027c007803507fa030402fc00700fe017c174808b010611d202fcaf90476017c089856907960014617816e8183001c29c8c09017f350c03a40b58276000a04fc007006a003c04f80b5049231d41fe85d900ee04241ab819b0082092429c825f039207f205ac00f000e0ff435f8293049214e4290809f089200d421c8203010602d451b84e504ea332c0b2811300de037a05ac0630019027e0078035000e14e41fe809f02fa02d205dc379010102d6164819b0bb201046568080813f003c1fe8007006a092429c852100fe1afc149807d00a60ba4095808317de0424284827b19cd014e57c823b00ca00142b4400f800e092429c8053084a02d404f800f1812025c03a8553043a10bc14082751a9a07241bb409f816a001c0298425049214e42908093089231d41e58391074d024e1e583a701c6024a007c0b500a600d400382490a72148421c807f017605f405f844918ea0e3c101818d084a102429c8ca300ee066c6a78109002e010414981d9001a1394218850d045a0304007815502ce027c48587b71226359443a40c1824205540ae8557041e04dc39f82f30e7102fe0038539017605f402982490a42102401a80070a720924164807708a6353c122829300c902ee0298007049214e42908409006a10e435f82930176112400684e5023e141a006c00d017b003c0b484a70531003601181690532339417e8155020a115c64b8621001a203205dc0070d7e0a4c02982490a721484204803500ca047c0958bef05c21544283406595f2008c0b48065053102d601a80070a72092405a8c09012e01d40268bce816b014c2128361182a00d40038249016a0d5c24384e501760c0c11d819b015502ee003853904920b7c2ec8078816b014c2128035000e14e405a83030c76014c21280b506d6305400382490a7201e4283820b09c2343205ac053182a001c29c824905be00d429085d91692006c229824500f101d600381630d7d014e01a80070a72092420f83ff00ea1afc02982751812331404bc15f1a8501d60be804d0335014e092805318ca121c272807880a7001c29c824905be049401a852100a6114c31e823100f1014e00385390156046c11d403580a6001c12485390a42111c63983fd006a350c6a68552806b110c0038539028e0924222807508ba066404b8cad0152044c09a828b05d2022c651816b039e029c02883d9021a00d204bc0b917a60f54684837280eb001c03a82e908ce010c05580839ab231440f9843680fb02ec4b2843680eb08ec23380ab0087010c5ea8c0080c71d6c2ac818680a7001c12485390a42111c639823f00a50166047842480a7001c12485390a421114639806308ba0ffc2128053023e0ccc6854053800e018c12485390a42025c162845d07fe10940cc8147081211142218c7300fe08ec02c8c2f0c5e038c5e98371071e02740ee84ef010602d4007816905fa01d40e68053157201f40a58a40816b08ec05782ed05fa0a74150866480b3018c12f8058812f14e41444063800e051c20482490a721484222844318e610e435f846705260bac60a80970462184c05a842518e230f418484d11ab2314414380ed01f6018c00782fd19ca08241f585ef0bd2186c2f984bb0db2101c06c820680c7018c17e8ce501b20b92031c5570182018c2a286330c6217ac2f983eb080e226a05ac467012e3054204841f016a356405540b5800e14e41248c7308ce148422284430462) (ReplayFast.packedGroup 6 0x2c32005c017013a028c6578bd30155002660a8046800f002c132800700120ba4005800d01a600440d484e503163564284400d800e0024005824901ea03dc006822504c204a45268007049214e41658c99006206940c28c09007a0072006c00b01ee001c00482e90a720924095800d146e13940d18b13001e069413a81d3013a08e40878bd30a0a07bc285831700060354061842f05460332006c00b000e14e400482e9001e06a4013802f18120fd41fb81b505d214e4124800d1a12084c10b80b4801f002c07a8007049214e41308d4e801b019c1e1803e8013002c1328011001a0054005800f01f2001c1248bd7001208142048113079604e4033837a8013002c00380dd01b600341248539001e00540148023002207b407c8bd70a4210e4010800905d605dc1e58cb7185e1604015828502d2041425384568057014402e8032805303e415b4021847601140288092801b001c1248539002a0084526802900162fcc00780f901de2f5c2908c73040a10e410a800d0812044c1738378801b08ec006802b02aa3394142816905fa129c150806a8057014400282a3054e1c6a014c44900b21482011c44100961192010c007002a002c0078249036603e406d8bd7197e31cc0114015800e002c00780d3047e0046003800b0a72092406d82610519003e00880070476002c07b80f50a7209240848029001e005401080b705fe035415f8003016604d41c382e302a2090c219863b0055008600a80070492002c00781a3040603dc008802901ea042411d853917e600b428d80e905c60984132815903a6027400f8171004100b65f980f7005208ec07a83fb0c7609b466a809d003e05c4015c2610043001408a864a802b001c124800b001e068c00880f701ea31cc0a88021002a02dc67c4015801603d40038249001e068c6398151004233fc0ee85050aae07ba007c00b01ee0044014800701ea042429c82491a120054007815107ca02ea007c00f000d00a60ba803e802b004400a806116c9005600580070a72092407a810901ee005428d815107ca008415a846704c6303466f40218c8207740484015800e14e412485210886013c1434011800e092429c800b07ea148411d80f701ea107c008844906ae31cc0e282e303360afc03d80050d1a15543474011801603d4003810907ea003e29c824904c201a2005c011002a003c28d807f001600760d0808a8017004400a800f0a3601fc003801d1986080c5fe8021001e0054008800700fe146c00e8cc304062ff40148539014a051c11d824907ca1004005830d024a000c06a838719ea06b42198279179e00b40154029811e0086010802500520fa2010c27904de088c21b401d801e00740308081001e00540f38011017e017a00ec0070a72005400882491a12003c28d80a5028e08ec03f8401001601841868117000601b41c381ad06da10cc2668121056a0674162826f018600aa008c011003a008401b800f010200d201bc0070022008427282e9003a005420080351a3e020c6654035800e13941748015001e01d40418ccb04010086010801d001e020403f800f002201640038021003a1afc011c29300c6008a010c00f003a005428d80070a720924200802104be01345e78cde80430054200807d000e14e4007851b014a08ec00e807f002209240ac8043004200b40a9809d003e05c400281210c9500b600182bf000a1c7408e402b88de2a2c324401d8022050c0158b1300c6328c00e807f001e004402c80ae805700440a18015001e0f941f3823d0056077404e81da8057005403e800f00aa08f41f380070022050c03f80590a3609240108159038a030c0f740218476299401a4011802a003c28d80070a7209240158d0900220084032802d07a609aa016c113000600b437d8156805b0c4c141800280430084008815b0059008600382490a72003c28d801500560044230819919463424174807f008207bc05383d90042357c2e180728043001c29c824918aa01b4010402d800e003c28d802b05d200542308ca300fe01040a3802d1ab2170c628855700e611bc058402d805630f400786ef0023004400a8401000e14e4124802b05d2003c28d80a5010614242a88291035230f431e4011800e14e4007851b014a00dc00780550a3600ac611806d08aa005420082eb000e01f429c82491a120ba403f80a50082051c1ee8083007600b4008811d1001004604280d70ea61d643b3876b0eea0d64008402d80fa030c109850b09a21c7406b8557005900ee532803b1002205c40a88091022026c407403b80a6037c0d48caf02e60f6401d40538aae1f8201dc089030206ec0e3803b12f6053c4cf402b801e01dc015805301030b2410d4053805601dc00a800700fe1afc149807d00a5010628d8d51099900ae0038539001e146c052807f04920f9c6a884cd056a0104606802a80ef003c030c0070a72146c052803708c101666a88afe802b018400a800f00b20b2403b8081010e0fa2049cb6d0c6618246978b8f192e0392043c2c9000e080c28d853904920fcc20f80b901aa000c67a8071179e005c13c4081802a016403b82c9001e0fa400a8ca3000e016403b81490a72003c28d80a500c209241f9841f01720354001855f057e020202cc06100fe024c0438b4b00b1021e03f80610126050c00780150812328c04383e507e6)) (q (ReplayFast.packedGroup 4 0x3c010801500de03240628039185e0494036801902920004050801b03d6031c1418409001a001425084ad0f8d005600e82ab002a003c011854704a60cc401483cf041601c4065857117fa0be2014c3130321008e00e8015001e0cc401183cf070d008e198822680430074007817701f20cbc01f81c3003a003c0bb80f9065e00fc09a401584be003c00a81250042008c06581ab00f1008e02d82aa80430aac1588c04803b003c0014015801e0aac0088547003a02e412a8014803b00440098409001e0074010859306e230bc037803900da0284062801b00320524001800103d600340118004801b1e0c3c08785001a1dfa011c4b3094212b44a04021801e004419881d4803b0aac2a38257007e005605481d480270aac2108011980a0aaa007c2ab0022003c602401182fe1c84603400f859e10bc007825f08cd003e155853102160cc421082610862005467e8be702920acc4b781310022141c287846101e6134461b8439058e003c06c878d0e1e1ebc3d480fd0ef5003e0078013003a128409082770e121c2c15d870c803b1f0c3e6813d0f69003e4aa800f068602b2008c2ab021610841308015055614c4008401580ae051c126825f152a03b2008ccfd17ce0acc03c4001800202b419b800f85862c5c1618a4b1539003617883210a56) (q (ReplayFast.packedGroup 3 0x14cc04c80d501c1000e00082550556002c2998c7d00020954155800b0a660354008800f0003004c13082ab0022002c2998015002e30bc037803900da04942c9837101420314046801b0032069c0a4800d0012143c09380030002001425684b30f91001600281ff0f0e08dc3bc401784a60aac0058011002a14cc00b80cb06262f74024863f036e1484224842f196d005e155800b00220054001853301aa070a00ac53308ce0b6406581a70452319458c400d8a42025467a400b801a028c1638025020e005c03680270356007c04e8171002a00341318d590015005609082c0801b097c006400f81720752006c013003a) (ReplayFast.packedGroup 0 0x38c050b1e108c15482ab04c2002c00080050882016c001400584aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17856 : (runProg 6 (evenMask 217) (s17856,get4 s17856 0) p17856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h64 h76 h84 h90 h94 h111 h112 h116 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u127 (R u112 (R u111 Z2430 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2433 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2435 111) 112) 127)
  have u79 := (R u127 (R u112 (R u111 Z2437 111) 112) 127)
  have u48 := (R u112 Z2454 112)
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
  have u63 := (R u127 Z3211 127)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s17856 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5256 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6869,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R (R Z2188 u110 110) u122 122),Z3739⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5584 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1384,Z7018,Z1384,Z1384⟩,Z2659,(R (R Z4204 u86 86) u96 96)⟩,⟨⟨Z515,Z5699,Z515,Z515⟩,⟨Z1750,Z7278,Z1750,Z1750⟩,Z2897,Z4704⟩,⟨⟨(R u65 Z849 65),Z6751,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1873,(R Z7695 u116 116),Z1873,Z1873⟩,Z3413,(R (R (R Z4928 u78 78) u86 86) u107 107)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5429 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1167 71),Z6896,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u112 Z2280 112),Z3824⟩,⟨⟨(R u71 Z321 71),(R Z5614 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u20 Z1411 20),Z7068,(R u20 Z1411 20),(R u20 Z1411 20)⟩,(R u20 Z2676 20),(R Z4376 u93 93)⟩,⟨⟨Z557,(R Z5766 u109 109),Z557,Z557⟩,⟨Z1773,(R Z7375 u116 116),Z1773,Z1773⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4774 u76 76) u86 86)⟩,⟨⟨Z935,Z6780,Z935,Z935⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7774 u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3501,(R (R Z4987 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5452,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1233 u84 84) u96 96),Z6921,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,(R u121 Z2535 121),Z3881⟩,⟨⟨(R u71 Z363 71),(R Z5645 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1578 u63 63),Z7147,(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2757,(R Z4456 u96 96)⟩,⟨⟨Z620,Z5854,Z620,Z620⟩,⟨Z1824,(R Z7499 u116 116),Z1824,Z1824⟩,(R u64 Z3088 64),(R (R Z4833 u76 76) u96 96)⟩,⟨⟨(R u20 Z979 20),Z6809,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R Z2052 u48 48),(R Z7844 u116 116),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3596,(R (R Z5027 u78 78) u107 107)⟩⟩,⟨⟨⟨Z141,(R (R Z5519 u93 93) u96 96),Z141,Z141⟩,⟨(R u94 (R u90 Z1326 90) 94),Z6941,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z4020 u76 76) u109 109)⟩,⟨⟨(R u65 Z422 65),Z5669,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1698 65),Z7202,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u127 Z2853 127),Z4540⟩,⟨⟨(R u7 Z716 7),Z6722,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1846,Z7582,Z1846,Z1846⟩,Z3333,(R Z4866 u76 76)⟩,⟨⟨Z1032,Z6843,Z1032,Z1032⟩,(R u57 Z2089 57),Z3689,(R (R Z5235 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5266 u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1137 7),Z6884,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2242,Z3776⟩,⟨⟨Z268,(R (R Z5590 u96 96) u109 109),Z268,Z268⟩,⟨Z1389,Z7043,Z1389,Z1389⟩,(R Z2663 u116 116),(R Z4235 u86 86)⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z5705,(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1754,Z7294,Z1754,Z1754⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R Z4736 u76 76) u78 78)⟩,⟨⟨(R u65 Z856 65),Z6755,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1903,Z7723,Z1903,Z1903⟩,Z3428,(R (R Z4935 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5434 u96 96) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1174 71),Z6901,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R (R Z2318 u46 46) u47 47) u61 61),Z3837⟩,⟨⟨Z334,(R (R Z5621 u96 96) u107 107),Z334,Z334⟩,⟨(R u90 Z1424 90),Z7073,(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2680,(R Z4408 u93 93)⟩,⟨⟨Z562,Z5784,Z562,Z562⟩,⟨Z1794,Z7439,Z1794,Z1794⟩,(R u57 Z3022 57),(R Z4801 u76 76)⟩,⟨⟨(R Z966 u84 84),Z6789,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1973 u118 118),Z7799,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3515,(R (R Z4993 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5476 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z6925,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R u121 Z2544 121),(R (R Z3976 u76 76) u78 78)⟩,⟨⟨(R u71 Z367 71),Z5653,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1611,Z7158,Z1611,Z1611⟩,(R (R Z2767 u118 118) u125 125),(R Z4464 u96 96)⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z5860,(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1828,Z7512,Z1828,Z1828⟩,(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z4839 u76 76)⟩,⟨⟨(R u20 Z983 20),Z6814,(R u20 Z983 20),(R u20 Z983 20)⟩,(R Z2056 u48 48),Z3619,(R Z5044 u78 78)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5524 u93 93) u109 109),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1341,Z6965,Z1341,Z1341⟩,Z2613,(R Z4036 u76 76)⟩,⟨⟨(R u65 Z430 65),(R Z5677 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1704 65),Z7218,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u127 Z2862 127),(R Z4604 u107 107)⟩,⟨⟨Z770,Z6726,Z770,Z770⟩,⟨Z1853,(R Z7595 u116 116),Z1853,Z1853⟩,Z3352,(R (R Z4879 u76 76) u109 109)⟩,⟨⟨Z1062,Z6850,Z1062,Z1062⟩,(R (R Z2131 u107 107) u109 109),Z3707,(R (R Z5241 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5290 u86 86) u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1145 7),Z6888,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2250,Z3783⟩,⟨⟨(R Z295 u78 78),(R Z5595 u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1393,Z7055,Z1393,Z1393⟩,Z2668,(R Z4318 u96 96)⟩,⟨⟨Z549,(R Z5723 u107 107),Z549,Z549⟩,⟨Z1758,Z7299,Z1758,Z1758⟩,(R u57 Z2945 57),(R (R Z4745 u76 76) u78 78)⟩,⟨⟨(R u20 Z876 20),Z6760,(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R (R Z1923 u103 103) u109 109),Z7744,(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,Z3443,(R Z4964 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5440 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1194 20),Z6906,(R u20 Z1194 20),(R u20 Z1194 20)⟩,(R u112 (R u111 Z2487 111) 112),Z3858⟩,⟨⟨(R u7 Z339 7),(R (R Z5629 u96 96) u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1464,Z7078,Z1464,Z1464⟩,(R u20 Z2684 20),(R Z4424 u96 96)⟩,⟨⟨Z566,(R Z5808 u107 107),Z566,Z566⟩,⟨(R (R Z1816 u103 103) u107 107),Z7449,(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,(R u127 (R u121 Z3045 121) 127),(R (R Z4815 u76 76) u93 93)⟩,⟨⟨(R u20 Z971 20),Z6795,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1981 7),Z7807,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3534,(R Z4999 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5504,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1277 121),Z6932,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u121 Z2551 121),(R (R Z3998 u76 76) u96 96)⟩,⟨⟨Z386,Z5659,Z386,Z386⟩,⟨(R Z1627 u30 30),Z7176,(R Z1627 u30 30),(R Z1627 u30 30)⟩,Z2825,(R Z4484 u109 109)⟩,⟨⟨Z663,Z6713,Z663,Z663⟩,⟨Z1832,(R Z7529 u116 116),Z1832,Z1832⟩,(R u127 (R u111 Z3257 111) 127),(R Z4846 u76 76)⟩,⟨⟨(R u20 Z987 20),Z6820,(R u20 Z987 20),(R u20 Z987 20)⟩,(R u112 Z2071 112),Z3647,(R Z5052 u78 78)⟩⟩,⟨⟨⟨Z194,(R Z5529 u93 93),Z194,Z194⟩,⟨Z1365,Z6978,Z1365,Z1365⟩,Z2630,(R Z4064 u78 78)⟩,⟨⟨Z453,(R Z5683 u109 109),Z453,Z453⟩,⟨Z1726,Z7249,Z1726,Z1726⟩,Z2878,(R Z4636 u109 109)⟩,⟨⟨(R (R (R (R Z805 u76 76) u78 78) u79 79) u96 96),Z6732,(R (R (R (R Z805 u76 76) u78 78) u79 79) u96 96),(R (R (R (R Z805 u76 76) u78 78) u79 79) u96 96)⟩,⟨Z1862,Z7633,Z1862,Z1862⟩,Z3373,(R Z4891 u76 76)⟩,⟨⟨(R (R Z1074 u86 86) u93 93),Z6858,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,(R (R Z2162 u46 46) u58 58),Z3713,(R (R Z5245 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5310 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1158 71),Z6892,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2257,Z3805⟩,⟨⟨(R u7 Z315 7),(R Z5606 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1401,Z7060,Z1401,Z1401⟩,Z2672,Z4360⟩,⟨⟨Z553,Z5748,Z553,Z553⟩,⟨Z1762,Z7303,Z1762,Z1762⟩,(R u121 Z2957 121),(R (R Z4749 u76 76) u78 78)⟩,⟨⟨(R u90 Z910 90),Z6766,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1931,(R Z7752 u116 116),Z1931,Z1931⟩,Z3469,(R (R (R Z4982 u78 78) u96 96) u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5448,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z6917,(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,Z2507,Z3863⟩,⟨⟨(R u7 Z343 7),(R Z5640 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1553,Z7122,Z1553,Z1553⟩,Z2735,(R (R Z4440 u96 96) u109 109)⟩,⟨⟨Z599,(R Z5826 u109 109),Z599,Z599⟩,⟨Z1820,Z7490,Z1820,Z1820⟩,(R u127 (R u121 Z3057 121) 127),(R (R Z4828 u76 76) u96 96)⟩,⟨⟨(R u20 Z975 20),(R Z6804 u116 116),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R u7 Z1993 7),(R Z7817 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3591,(R (R Z5012 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5515 u93 93) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z6937,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,(R (R Z2582 u54 54) u58 58),(R Z4008 u76 76)⟩,⟨⟨(R u1 Z398 1),(R Z5664 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1689 65),Z7193,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2848,Z4506⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6717,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1836,(R Z7562 u116 116),Z1836,Z1836⟩,(R u64 (R u62 Z3279 62) 64),(R Z4857 u76 76)⟩,⟨⟨(R u20 Z992 20),Z6832,(R u20 Z992 20),(R u20 Z992 20)⟩,(R u112 Z2076 112),Z3663,(R Z5220 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5564 u93 93) u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1375,(R Z6990 u116 116),Z1375,Z1375⟩,Z2652,(R Z4076 u78 78)⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z5694,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1743,Z7253,Z1743,Z1743⟩,(R u64 Z2886 64),Z4688⟩,⟨⟨(R u65 Z840 65),Z6743,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1868 u116 116),(R Z7650 u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z3385,(R (R (R Z4924 u78 78) u86 86) u96 96)⟩,⟨⟨Z1082,Z6864,Z1082,Z1082⟩,Z2177,Z3733,(R (R Z5250 u86 86) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5262 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1129,Z6874,Z1129,Z1129⟩,Z2198,Z3756⟩,⟨⟨Z247,(R Z5587 u96 96),Z247,Z247⟩,⟨Z1385,Z7027,Z1385,Z1385⟩,(R Z2660 u116 116),(R Z4208 u86 86)⟩,⟨⟨Z517,Z5700,Z517,Z517⟩,⟨Z1751,(R Z7285 u116 116),Z1751,Z1751⟩,(R u64 Z2898 64),Z4716⟩,⟨⟨(R u65 Z851 65),Z6752,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,Z7706,Z1879,Z1879⟩,Z3422,(R (R Z4931 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5431 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1169 71),Z6897,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u112 Z2285 112),Z3830⟩,⟨⟨(R u71 Z325 71),(R Z5615 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u20 Z1412 20),Z7069,(R u20 Z1412 20),(R u20 Z1412 20)⟩,Z2677,(R Z4380 u93 93)⟩,⟨⟨Z558,Z5777,Z558,Z558⟩,⟨Z1787,(R Z7386 u116 116),Z1787,Z1787⟩,Z3018,(R (R (R Z4775 u76 76) u86 86) u107 107)⟩,⟨⟨Z943,Z6783,Z943,Z943⟩,⟨Z1951,(R Z7780 u116 116),Z1951,Z1951⟩,Z3503,(R (R Z4988 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5462,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),Z6922,(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,(R u121 Z2538 121),(R Z3895 u76 76)⟩,⟨⟨(R u71 Z364 71),(R Z5647 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1579 u63 63),Z7153,(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2761,(R Z4458 u96 96)⟩,⟨⟨Z621,Z5855,Z621,Z621⟩,⟨Z1825,Z7501,Z1825,Z1825⟩,(R u64 Z3090 64),(R (R Z4834 u76 76) u96 96)⟩,⟨⟨(R u20 Z980 20),Z6811,(R u20 Z980 20),(R u20 Z980 20)⟩,Z2053,Z3610,(R (R Z5031 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z5521 u93 93),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u90 Z1328 90),Z6942,(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R (R Z2610 u116 116) u122 122),(R Z4026 u76 76)⟩,⟨⟨(R u65 Z424 65),Z5670,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1700 65),Z7203,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2855,Z4548⟩,⟨⟨(R u7 Z719 7),Z6723,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1848,Z7584,Z1848,Z1848⟩,Z3337,(R (R Z4870 u76 76) u107 107)⟩,⟨⟨Z1038,Z6844,Z1038,Z1038⟩,(R u57 Z2095 57),Z3690,(R (R Z5236 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5268 u86 86) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1139 7),Z6885,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2244,Z3778⟩,⟨⟨Z269,(R Z5592 u96 96),Z269,Z269⟩,⟨Z1390,Z7049,Z1390,Z1390⟩,(R Z2664 u116 116),(R Z4240 u86 86)⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),Z5711,(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1755,Z7295,Z1755,Z1755⟩,(R (R Z2928 u118 118) u128 128),(R (R (R Z4737 u76 76) u78 78) u93 93)⟩,⟨⟨Z859,Z6757,Z859,Z859⟩,⟨(R (R Z1919 u103 103) u109 109),(R Z7728 u116 116),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,Z3430,(R (R Z4953 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5437 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1175 71),Z6903,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R Z2319 u46 46) u47 47) u61 61),Z3840⟩,⟨⟨(R u7 Z336 7),(R (R Z5622 u96 96) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z7074,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,(R u20 Z2681 20),(R Z4412 u93 93)⟩,⟨⟨Z563,Z5786,Z563,Z563⟩,⟨(R (R Z1813 u103 103) u107 107),(R Z7442 u116 116),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,(R u57 Z3032 57),(R Z4809 u76 76)⟩,⟨⟨(R Z967 u84 84),(R Z6791 u116 116),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7801 u116 116),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3519,(R (R Z4994 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5484 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6927,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R u121 Z2547 121),(R (R Z3984 u76 76) u86 86)⟩,⟨⟨(R u71 Z368 71),(R Z5655 u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1612,(R Z7165 u116 116),Z1612,Z1612⟩,(R (R Z2769 u118 118) u125 125),Z4472⟩,⟨⟨Z653,Z5864,Z653,Z653⟩,⟨Z1829,Z7515,Z1829,Z1829⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z4840 u76 76) u107 107)⟩,⟨⟨(R u20 Z984 20),(R Z6816 u116 116),(R u20 Z984 20),(R u20 Z984 20)⟩,(R u112 Z2067 112),Z3620,(R Z5045 u78 78)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5526 u93 93),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1358,Z6971,Z1358,Z1358⟩,Z2619,(R Z4038 u76 76)⟩,⟨⟨(R u65 Z431 65),(R Z5678 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1712,Z7227,Z1712,Z1712⟩,(R u127 Z2866 127),(R Z4612 u107 107)⟩,⟨⟨Z779,Z6727,Z779,Z779⟩,⟨Z1855,(R Z7610 u116 116),Z1855,Z1855⟩,Z3353,(R (R Z4881 u76 76) u109 109)⟩,⟨⟨(R (R Z1070 u86 86) u93 93),(R Z6854 u116 116),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,(R (R Z2157 u46 46) u58 58),Z3708,(R (R Z5242 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5301 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1146 7),Z6889,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2251,Z3786⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z5596 u96 96),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1394,Z7056,Z1394,Z1394⟩,Z2669,(R Z4320 u96 96)⟩,⟨⟨Z550,(R Z5730 u109 109),Z550,Z550⟩,⟨Z1759,Z7300,Z1759,Z1759⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4746 u76 76) u78 78)⟩,⟨⟨(R u20 Z877 20),(R Z6762 u116 116),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1924,(R Z7746 u116 116),Z1924,Z1924⟩,Z3446,(R (R Z4977 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5441 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1195 20),Z6909,(R u20 Z1195 20),(R u20 Z1195 20)⟩,(R u112 (R u111 Z2489 111) 112),Z3859⟩,⟨⟨(R u7 Z340 7),(R (R Z5630 u96 96) u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7080 u116 116),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u20 Z2685 20),(R Z4428 u96 96)⟩,⟨⟨Z569,(R Z5809 u107 107),Z569,Z569⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z7451 u116 116),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,(R u121 Z3046 121),(R (R Z4824 u76 76) u93 93)⟩,⟨⟨(R u20 Z972 20),Z6796,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u7 Z1984 7),Z7808,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3572,(R Z5000 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5506,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z6933,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,Z2556,(R Z4002 u76 76)⟩,⟨⟨Z387,Z5660,Z387,Z387⟩,⟨Z1659,Z7179,Z1659,Z1659⟩,Z2826,Z4492⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6714,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1833,Z7547,Z1833,Z1833⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z4847 u76 76)⟩,⟨⟨(R u20 Z988 20),Z6822,(R u20 Z988 20),(R u20 Z988 20)⟩,(R u112 Z2073 112),Z3649,(R Z5054 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5530 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1369,(R Z6980 u116 116),Z1369,Z1369⟩,Z2632,(R (R Z4068 u78 78) u93 93)⟩,⟨⟨(R Z461 u26 26),(R Z5684 u109 109),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1729,Z7250,Z1729,Z1729⟩,(R u64 Z2883 64),(R Z4644 u109 109)⟩,⟨⟨Z811,Z6733,Z811,Z811⟩,⟨(R Z1865 u116 116),Z7639,(R Z1865 u116 116),(R Z1865 u116 116)⟩,Z3378,(R Z4892 u76 76)⟩,⟨⟨(R Z1075 u93 93),Z6859,(R Z1075 u93 93),(R Z1075 u93 93)⟩,Z2164,Z3716,(R Z5247 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5418 u93 93) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1161 71),Z6893,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2258,Z3806⟩,⟨⟨(R u7 Z317 7),(R (R Z5608 u96 96) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u20 Z1402 20),Z7061,(R u20 Z1402 20),(R u20 Z1402 20)⟩,(R u20 Z2673 20),Z4362⟩,⟨⟨Z554,Z5750,Z554,Z554⟩,⟨Z1763,Z7332,Z1763,Z1763⟩,(R u121 Z2961 121),(R (R (R Z4771 u76 76) u86 86) u96 96)⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z6770,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1937,(R Z7757 u116 116),Z1937,Z1937⟩,Z3470,(R (R (R Z4983 u78 78) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5449,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),Z6918,(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,(R u57 Z2509 57),Z3866⟩,⟨⟨(R u7 Z344 7),(R Z5641 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1554,Z7127,Z1554,Z1554⟩,(R (R Z2740 u54 54) u61 61),(R Z4448 u96 96)⟩,⟨⟨Z602,(R Z5830 u109 109),Z602,Z602⟩,⟨Z1821,Z7491,Z1821,Z1821⟩,(R u121 Z3059 121),(R (R (R Z4829 u76 76) u96 96) u107 107)⟩,⟨⟨(R u20 Z976 20),Z6806,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1996 7),Z7823,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3593,(R (R Z5013 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5516 u93 93) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z6938,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,(R (R Z2586 u54 54) u58 58),(R Z4010 u76 76)⟩,⟨⟨(R u65 Z415 65),Z5666,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1692 65),Z7194,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2850 u63 63),Z4508⟩,⟨⟨(R u7 Z707 7),Z6718,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1837,Z7568,Z1837,Z1837⟩,Z3319,(R (R Z4859 u76 76) u107 107)⟩,⟨⟨(R u20 Z994 20),Z6835,(R u20 Z994 20),(R u20 Z994 20)⟩,(R Z2079 u103 103),Z3670,(R (R (R Z5222 u86 86) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5575 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1376,Z6995,Z1376,Z1376⟩,Z2655,(R (R Z4092 u78 78) u109 109)⟩,⟨⟨Z493,Z5695,Z493,Z493⟩,⟨Z1744,(R Z7255 u116 116),Z1744,Z1744⟩,Z2888,Z4696⟩,⟨⟨(R u65 Z843 65),Z6744,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1869 u116 116),(R Z7665 u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z3386,(R (R Z4925 u78 78) u86 86)⟩,⟨⟨Z1088,Z6865,Z1088,Z1088⟩,(R (R Z2183 u110 110) u122 122),Z3735,(R Z5252 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5263 u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1132 7),(R Z6876 u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2210 u47 47),Z3763⟩,⟨⟨Z265,(R Z5588 u96 96),Z265,Z265⟩,⟨Z1387,Z7037,Z1387,Z1387⟩,(R Z2661 u116 116),(R (R Z4224 u86 86) u109 109)⟩,⟨⟨Z519,Z5702,Z519,Z519⟩,⟨Z1752,(R Z7288 u116 116),Z1752,Z1752⟩,Z2914,Z4724⟩,⟨⟨(R u65 Z853 65),Z6753,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1893,(R Z7710 u116 116),Z1893,Z1893⟩,Z3425,(R (R Z4932 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5432 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1171 71),(R Z6899 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2292 u76 76) u107 107),Z3833⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5617 u96 96) u107 107) u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1413,Z7070,Z1413,Z1413⟩,Z2678,(R (R Z4392 u93 93) u109 109)⟩,⟨⟨Z560,Z5780,Z560,Z560⟩,⟨Z1788,(R Z7390 u116 116),Z1788,Z1788⟩,(R u57 Z3020 57),(R (R Z4782 u76 76) u86 86)⟩,⟨⟨Z958,Z6786,Z958,Z958⟩,⟨Z1963,(R Z7789 u116 116),Z1963,Z1963⟩,Z3505,(R (R Z4989 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5469,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1235,Z6923,Z1235,Z1235⟩,(R u121 Z2541 121),Z3966⟩,⟨⟨(R u71 Z365 71),(R Z5648 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u127 Z1597 127),Z7154,(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2764,(R Z4460 u96 96)⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z5857,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1826,Z7508,Z1826,Z1826⟩,(R Z3095 u58 58),(R (R Z4835 u76 76) u96 96)⟩,⟨⟨(R u20 Z981 20),Z6812,(R u20 Z981 20),(R u20 Z981 20)⟩,(R Z2054 u48 48),Z3611,(R (R Z5034 u78 78) u109 109)⟩⟩,⟨⟨⟨Z163,(R Z5522 u93 93),Z163,Z163⟩,⟨(R u94 (R u90 Z1331 90) 94),Z6955,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,(R (R Z2611 u118 118) u122 122),(R Z4030 u76 76)⟩,⟨⟨(R u65 Z427 65),(R (R Z5672 u107 107) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1701 65),Z7204,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u127 Z2856 127),Z4582⟩,⟨⟨(R u7 Z722 7),Z6724,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1849,(R Z7586 u116 116),Z1849,Z1849⟩,Z3341,(R (R Z4873 u76 76) u107 107)⟩,⟨⟨Z1041,(R Z6846 u116 116),Z1041,Z1041⟩,(R u121 Z2117 121),Z3691,(R (R Z5237 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5275 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1141 7),Z6886,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2245,Z3780⟩,⟨⟨Z271,(R Z5593 u96 96),Z271,Z271⟩,⟨Z1391,(R Z7051 u116 116),Z1391,Z1391⟩,Z2665,(R Z4244 u86 86)⟩,⟨⟨Z547,Z5714,Z547,Z547⟩,⟨Z1756,Z7297,Z1756,Z1756⟩,(R (R Z2929 u116 116) u128 128),(R (R (R Z4738 u76 76) u78 78) u96 96)⟩,⟨⟨Z864,Z6758,Z864,Z864⟩,⟨(R (R Z1921 u103 103) u109 109),Z7741,(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,Z3433,(R Z4954 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5438 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1182,Z6904,Z1182,Z1182⟩,(R (R Z2320 u46 46) u61 61),Z3841⟩,⟨⟨(R u7 Z337 7),(R (R Z5623 u96 96) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1459,Z7075,Z1459,Z1459⟩,(R u20 Z2682 20),(R Z4416 u93 93)⟩,⟨⟨Z564,(R (R Z5794 u107 107) u109 109),Z564,Z564⟩,⟨(R Z1814 u103 103),Z7443,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u57 Z3033 57),(R Z4811 u76 76)⟩,⟨⟨(R Z968 u84 84),Z6793,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7803,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3528,(R Z4996 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5497,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6928,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R u121 Z2548 121),(R Z3992 u76 76)⟩,⟨⟨(R u71 Z369 71),Z5657,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1614,(R Z7168 u116 116),Z1614,Z1614⟩,(R (R Z2770 u118 118) u125 125),Z4476⟩,⟨⟨Z654,Z5866,Z654,Z654⟩,⟨Z1830,Z7518,Z1830,Z1830⟩,(R (R Z3120 u122 122) u128 128),(R (R Z4841 u76 76) u109 109)⟩,⟨⟨(R u20 Z985 20),Z6817,(R u20 Z985 20),(R u20 Z985 20)⟩,Z2068,Z3642,(R Z5047 u78 78)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5527 u93 93),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1363,Z6972,Z1363,Z1363⟩,Z2620,(R Z4040 u76 76)⟩,⟨⟨Z436,(R Z5681 u109 109),Z436,Z436⟩,⟨Z1723,Z7238,Z1723,Z1723⟩,(R u127 Z2869 127),(R Z4614 u107 107)⟩,⟨⟨(R Z780 u48 48),(R Z6729 u116 116),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1857,Z7613,Z1857,Z1857⟩,Z3355,(R Z4889 u76 76)⟩,⟨⟨(R Z1072 u86 86),Z6856,(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R (R Z2159 u46 46) u58 58),Z3710,(R (R Z5243 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5305 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1148 7),Z6890,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2252,Z3789⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z5599 u96 96) u107 107),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u20 Z1399 20),Z7058,(R u20 Z1399 20),(R u20 Z1399 20)⟩,(R u20 Z2670 20),Z4348⟩,⟨⟨Z551,Z5741,Z551,Z551⟩,⟨Z1760,Z7301,Z1760,Z1760⟩,(R u121 Z2955 121),(R (R Z4747 u76 76) u78 78)⟩,⟨⟨(R Z889 u26 26),Z6763,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1925,Z7749,Z1925,Z1925⟩,Z3451,(R (R Z4979 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5443,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1197,Z6911,Z1197,Z1197⟩,(R u112 Z2498 112),Z3861⟩,⟨⟨(R u7 Z341 7),(R Z5638 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7098,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u20 Z2686 20),(R Z4430 u96 96)⟩,⟨⟨Z570,(R Z5812 u107 107),Z570,Z570⟩,⟨Z1818,Z7482,Z1818,Z1818⟩,(R u121 Z3048 121),(R (R Z4826 u76 76) u96 96)⟩,⟨⟨(R u20 Z973 20),Z6799,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1987 7),(R Z7810 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3574,(R Z5007 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5509 u93 93) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u90 Z1316 90),Z6934,(R u90 Z1316 90),(R u90 Z1316 90)⟩,Z2560,(R Z4004 u76 76)⟩,⟨⟨(R u1 Z389 1),Z5661,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1663 1),(R Z7186 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2837,Z4496⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z6715,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1834,Z7548,Z1834,Z1834⟩,(R u64 (R u62 Z3275 62) 64),(R Z4853 u76 76)⟩,⟨⟨(R u20 Z989 20),Z6829,(R u20 Z989 20),(R u20 Z989 20)⟩,(R u112 Z2074 112),Z3651,(R (R Z5209 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5540 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1372,Z6982,Z1372,Z1372⟩,Z2635,(R (R Z4070 u78 78) u96 96)⟩,⟨⟨(R u90 Z476 90),(R Z5685 u109 109),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1740,Z7251,Z1740,Z1740⟩,Z2884,Z4676⟩,⟨⟨(R u1 Z814 1),Z6738,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1866,(R Z7641 u116 116),Z1866,Z1866⟩,Z3382,(R Z4899 u76 76)⟩,⟨⟨Z1077,(R Z6861 u116 116),Z1077,Z1077⟩,Z2166,Z3718,(R Z5248 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5419 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1163 71),Z6894,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2262,Z3821⟩,⟨⟨(R u71 Z318 71),(R (R Z5609 u96 96) u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u20 Z1403 20),Z7063,(R u20 Z1403 20),(R u20 Z1403 20)⟩,Z2674,Z4364⟩,⟨⟨Z555,(R Z5758 u107 107),Z555,Z555⟩,⟨Z1764,(R Z7351 u116 116),Z1764,Z1764⟩,(R u121 Z2962 121),(R (R Z4772 u76 76) u86 86)⟩,⟨⟨Z917,Z6772,Z917,Z917⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7764 u116 116),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3471,(R (R Z4985 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5450,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1231 u84 84) u86 86),Z6919,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,(R u57 Z2512 57),Z3868⟩,⟨⟨(R u71 Z361 71),(R Z5643 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1574,Z7133,Z1574,Z1574⟩,(R (R Z2741 u54 54) u61 61),(R Z4450 u96 96)⟩,⟨⟨Z605,(R Z5833 u109 109),Z605,Z605⟩,⟨Z1822,Z7494,Z1822,Z1822⟩,Z3071,(R (R (R Z4830 u76 76) u96 96) u109 109)⟩,⟨⟨(R u20 Z977 20),Z6807,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2030,(R Z7825 u116 116),Z2030,Z2030⟩,Z3594,(R Z5019 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5517 u93 93) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u90 Z1322 90),Z6939,(R u90 Z1322 90),(R u90 Z1322 90)⟩,Z2596,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u65 Z418 65),Z5667,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1694 65),Z7198,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2851 u63 63),(R Z4524 u109 109)⟩,⟨⟨(R u7 Z710 7),Z6719,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1838,Z7578,Z1838,Z1838⟩,Z3326,(R Z4864 u76 76)⟩,⟨⟨(R u20 Z995 20),(R Z6837 u116 116),(R u20 Z995 20),(R u20 Z995 20)⟩,Z2083,Z3675,(R (R Z5223 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5579 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1377,Z6997,Z1377,Z1377⟩,Z2657,(R Z4116 u78 78)⟩,⟨⟨Z503,Z5696,Z503,Z503⟩,⟨Z1746,Z7266,Z1746,Z1746⟩,(R u64 Z2895 64),Z4699⟩,⟨⟨(R u65 Z845 65),(R Z6746 u116 116),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1870 u116 116),Z7688,(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z3388,(R (R Z4926 u78 78) u86 86)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z6867 u116 116),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R (R Z2185 u110 110) u122 122),Z3737,(R Z5253 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5265 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1135 7),(R Z6879 u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2212 u47 47),Z3775⟩,⟨⟨Z267,(R (R Z5589 u96 96) u107 107),Z267,Z267⟩,⟨Z1388,Z7038,Z1388,Z1388⟩,(R Z2662 u116 116),(R Z4232 u86 86)⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z5703,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1753,Z7293,Z1753,Z1753⟩,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z4734 u76 76) u78 78) u86 86)⟩,⟨⟨(R u65 Z854 65),Z6754,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1894,Z7714,Z1894,Z1894⟩,Z3427,(R (R Z4934 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5433 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1172 71),Z6900,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R (R Z2316 u46 46) u47 47) u61 61),Z3835⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R (R Z5620 u96 96) u107 107),(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨(R u20 Z1414 20),Z7072,(R u20 Z1414 20),(R u20 Z1414 20)⟩,(R u20 Z2679 20),(R Z4400 u93 93)⟩,⟨⟨Z561,Z5781,Z561,Z561⟩,⟨Z1790,(R Z7393 u116 116),Z1790,Z1790⟩,(R u57 Z3021 57),(R (R Z4800 u76 76) u96 96)⟩,⟨⟨(R Z964 u84 84),Z6788,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7798,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3512,(R Z4992 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5471,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 Z1248 57),Z6924,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 Z2542 121),(R (R Z3974 u76 76) u78 78)⟩,⟨⟨(R u71 Z366 71),(R Z5650 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1600 u79 79) u93 93) u96 96),(R Z7156 u116 116),(R (R (R Z1600 u79 79) u93 93) u96 96),(R (R (R Z1600 u79 79) u93 93) u96 96)⟩,(R (R Z2766 u118 118) u125 125),(R Z4462 u96 96)⟩,⟨⟨(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),Z5858,(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109)⟩,⟨Z1827,(R Z7510 u116 116),Z1827,Z1827⟩,Z3107,(R (R Z4836 u76 76) u96 96)⟩,⟨⟨(R u20 Z982 20),Z6813,(R u20 Z982 20),(R u20 Z982 20)⟩,(R Z2055 u48 48),Z3613,(R Z5042 u78 78)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5523 u93 93) u107 107),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z6957 u116 116),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z4032 u76 76)⟩,⟨⟨(R u65 Z428 65),(R Z5674 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1703 65),Z7215,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u127 Z2860 127),(R Z4600 u107 107)⟩,⟨⟨Z758,Z6725,Z758,Z758⟩,⟨Z1851,Z7590,Z1851,Z1851⟩,Z3351,(R (R Z4874 u76 76) u107 107)⟩,⟨⟨Z1044,Z6849,Z1044,Z1044⟩,(R u121 Z2119 121),Z3696,(R (R (R Z5238 u86 86) u96 96) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5283 u86 86) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1143 7),Z6887,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2246,Z3782⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z5594 u96 96),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1392,Z7054,Z1392,Z1392⟩,Z2667,(R Z4248 u86 86)⟩,⟨⟨Z548,Z5715,Z548,Z548⟩,⟨Z1757,Z7298,Z1757,Z1757⟩,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R Z4739 u76 76) u78 78)⟩,⟨⟨(R u20 Z865 20),Z6759,(R u20 Z865 20),(R u20 Z865 20)⟩,⟨(R Z1922 u109 109),Z7743,(R Z1922 u109 109),(R Z1922 u109 109)⟩,Z3437,(R Z4962 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5439 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z1193 20),Z6905,(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u112 (R u111 Z2485 111) 112),Z3854⟩,⟨⟨(R u7 Z338 7),(R (R Z5626 u96 96) u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1461,Z7077,Z1461,Z1461⟩,Z2683,(R Z4422 u96 96)⟩,⟨⟨Z565,(R Z5805 u107 107),Z565,Z565⟩,⟨(R Z1815 u107 107),Z7445,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u57 Z3034 57),(R (R (R Z4813 u76 76) u93 93) u96 96)⟩,⟨⟨Z969,Z6794,Z969,Z969⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7806 u116 116),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3531,(R Z4997 u78 78)⟩⟩,⟨⟨⟨Z88,Z5501,Z88,Z88⟩,⟨(R u121 Z1276 121),(R Z6930 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 Z2550 121),(R (R Z3996 u76 76) u93 93)⟩,⟨⟨(R u71 Z370 71),Z5658,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u64 Z1626 64),Z7173,(R u64 Z1626 64),(R u64 Z1626 64)⟩,(R Z2771 u125 125),(R Z4480 u107 107)⟩,⟨⟨Z657,Z5869,Z657,Z657⟩,⟨Z1831,(R Z7520 u116 116),Z1831,Z1831⟩,(R u127 (R u111 Z3254 111) 127),(R Z4843 u76 76)⟩,⟨⟨(R u20 Z986 20),Z6818,(R u20 Z986 20),(R u20 Z986 20)⟩,(R u112 Z2070 112),Z3645,(R Z5049 u78 78)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5528 u93 93),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1364,Z6976,Z1364,Z1364⟩,Z2623,(R Z4042 u76 76)⟩,⟨⟨Z440,(R Z5682 u109 109),Z440,Z440⟩,⟨Z1724,Z7248,Z1724,Z1724⟩,(R Z2874 u103 103),(R Z4631 u109 109)⟩,⟨⟨(R Z783 u48 48),Z6731,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1859,(R Z7628 u116 116),Z1859,Z1859⟩,Z3359,(R Z4890 u76 76)⟩,⟨⟨(R (R Z1073 u86 86) u93 93),Z6857,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,(R (R Z2161 u46 46) u58 58),Z3712,(R (R Z5244 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5308 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1149 7),Z6891,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2256,Z3803⟩,⟨⟨(R u7 Z304 7),(R Z5605 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1400,Z7059,Z1400,Z1400⟩,Z2671,Z4352⟩,⟨⟨Z552,Z5745,Z552,Z552⟩,⟨Z1761,Z7302,Z1761,Z1761⟩,(R u121 Z2956 121),(R (R Z4748 u76 76) u78 78)⟩,⟨⟨(R u90 Z899 90),Z6764,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1928,Z7750,Z1928,Z1928⟩,Z3454,(R (R Z4980 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5446 u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z1200 20),Z6912,(R u20 Z1200 20),(R u20 Z1200 20)⟩,(R (R u112 (R Z2506 u110 110) 112) u128 128),Z3862⟩,⟨⟨(R u7 Z342 7),(R Z5639 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z7107,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2719,(R (R Z4434 u96 96) u107 107)⟩,⟨⟨Z571,(R Z5814 u107 107),Z571,Z571⟩,⟨Z1819,(R Z7484 u116 116),Z1819,Z1819⟩,(R u127 (R u121 Z3055 121) 127),(R (R Z4827 u76 76) u96 96)⟩,⟨⟨(R u20 Z974 20),Z6802,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u7 Z1990 7),(R Z7813 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3589,(R Z5010 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5512 u93 93) u96 96) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u90 Z1317 90),Z6936,(R u90 Z1317 90),(R u90 Z1317 90)⟩,(R (R Z2581 u54 54) u58 58),(R Z4006 u76 76)⟩,⟨⟨(R u1 Z392 1),(R Z5663 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1672 1),Z7192,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2838,Z4500⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6716,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1835,Z7557,Z1835,Z1835⟩,(R u64 (R u62 Z3277 62) 64),(R Z4855 u76 76)⟩,⟨⟨(R u20 Z990 20),Z6830,(R u20 Z990 20),(R u20 Z990 20)⟩,Z2075,Z3658,(R Z5210 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5549 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1373,Z6988,Z1373,Z1373⟩,Z2637,(R (R Z4072 u78 78) u96 96)⟩,⟨⟨(R u90 Z486 90),Z5693,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1741,Z7252,Z1741,Z1741⟩,Z2885,Z4684⟩,⟨⟨(R u1 Z823 1),Z6741,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1867 u116 116),Z7646,(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z3384,(R Z4901 u76 76)⟩,⟨⟨Z1079,Z6863,Z1079,Z1079⟩,Z2171,Z3719,(R (R Z5249 u86 86) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5427 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z1165 71),Z6895,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u112 Z2279 112),Z3823⟩,⟨⟨(R u71 Z319 71),(R Z5612 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1404,Z7064,Z1404,Z1404⟩,(R u20 Z2675 20),(R (R Z4372 u93 93) u96 96)⟩,⟨⟨Z556,(R Z5759 u107 107),Z556,Z556⟩,⟨Z1768,Z7358,Z1768,Z1768⟩,(R u121 Z2963 121),(R (R Z4773 u76 76) u86 86)⟩,⟨⟨(R u20 Z926 20),Z6775,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7768 u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3495,(R (R Z4986 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5451,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1232 u86 86) u96 96),Z6920,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,(R u57 Z2518 57),Z3875⟩,⟨⟨(R u71 Z362 71),(R Z5644 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1577 u63 63),Z7146,(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R (R Z2744 u54 54) u61 61),(R Z4451 u96 96)⟩,⟨⟨Z609,(R Z5835 u109 109),Z609,Z609⟩,⟨Z1823,Z7497,Z1823,Z1823⟩,(R u64 Z3076 64),(R (R Z4832 u76 76) u96 96)⟩,⟨⟨(R u20 Z978 20),Z6808,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2042,(R Z7828 u116 116),Z2042,Z2042⟩,Z3595,(R (R (R Z5021 u78 78) u107 107) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5518 u93 93) u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z6940,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z4016 u76 76) u107 107)⟩,⟨⟨(R u65 Z421 65),Z5668,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1695 65),(R Z7200 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2852,Z4535⟩,⟨⟨(R u7 Z713 7),Z6720,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1844,Z7581,Z1844,Z1844⟩,Z3328,(R Z4865 u76 76)⟩,⟨⟨Z1023,Z6841,Z1023,Z1023⟩,(R u57 Z2086 57),Z3677,(R (R Z5233 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5582 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1378,(R Z6999 u116 116),Z1378,Z1378⟩,Z2658,(R (R Z4200 u86 86) u93 93)⟩,⟨⟨Z514,Z5698,Z514,Z514⟩,⟨Z1749,Z7267,Z1749,Z1749⟩,(R u64 Z2896 64),Z4700⟩,⟨⟨(R u65 Z847 65),Z6749,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,Z7691,Z1871,Z1871⟩,Z3390,(R (R Z4927 u78 78) u86 86)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z6868,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R (R Z2187 u110 110) u122 122),Z3738,(R Z5255 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17856 ok17856)
