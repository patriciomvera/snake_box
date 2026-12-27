import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s20964 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1053967667331629080) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 12483035222) (lf 125906229436579) (lf 125906229436579)) (node (lf 1712209) (lf 828759098526138390) (lf 1712209) (lf 1712209)) (lf 83569326358535)) (node (node (lf 95117487743109) (lf 119857237196828) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119165653132) (lf 918844283200045128) (lf 95119165653132) (lf 95119165653132)) (lf 1585320401457250336) (lf 98965107179572)) (node (node (lf 117108525670547) (lf 94565516886060) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015911276699) (lf 128657088315476) (lf 105015911276699) (lf 105015911276699)) (lf 16040943823) (lf 1026937272333533268)) (node (node (lf 18143888236565) (lf 119858848006196) (lf 18143888236565) (lf 18143888236565)) (node (lf 8486430125394151096454) (lf 9127657480) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 3309873) (lf 702645112269930520))) (node (node (node (lf 7158066364012550996100) (lf 774704905331245084) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503515811) (lf 1035953271103864932) (lf 15503515811) (lf 15503515811)) (node (lf 114912656949392) (lf 108864000032838) (lf 114912656949392) (lf 114912656949392)) (lf 85766202163211)) (node (node (lf 1302673) (lf 128653330415644) (lf 1302673) (lf 1302673)) (node (lf 62125695688749) (lf 128656283009096) (lf 62125695688749) (lf 62125695688749)) (lf 15369781444) (lf 12483387488)) (node (node (lf 7822230220957683957892) (lf 128654404157484) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35738356162593) (lf 14630715478) (lf 35738356162593) (lf 35738356162593)) (lf 2023607) (lf 9329049686)) (node (node (lf 4228128799) (lf 102266796179510) (lf 4228128799) (lf 4228128799)) (node (lf 114912455614661) (lf 12349341728) (lf 114912455614661) (lf 114912455614661)) (lf 3522881) (lf 819738699360550936))) (node (node (node (lf 73735) (lf 981884784794320924) (lf 73735) (lf 73735)) (node (lf 101166882259080) (lf 128656551280704) (lf 101166882259080) (lf 101166882259080)) (lf 6510272597) (lf 918828887084204043)) (node (node (lf 5436088337) (lf 954865387127341100) (lf 5436088337) (lf 5436088337)) (node (lf 12550824099) (lf 112156629188684) (lf 12550824099) (lf 12550824099)) (lf 131407143297191) (lf 15703998475)) (node (node (lf 2214797335) (lf 954862082686713908) (lf 2214797335) (lf 2214797335)) (node (lf 1613893) (lf 15705260128) (lf 1613893) (lf 1613893)) (lf 3227907) (lf 15704612960)) (node (node (lf 35736342700049) (lf 119858982223926) (lf 35736342700049) (lf 35736342700049)) (node (lf 129207314800843) (lf 6493929528659879837704) (lf 129207314800843) (lf 129207314800843)) (lf 3424613) (lf 83570937298968))) (node (node (node (lf 13490069641) (lf 85769960554524) (lf 13490069641) (lf 13490069641)) (node (lf 1417261) (lf 14630518848) (lf 1417261) (lf 1417261)) (lf 6510157849) (lf 900818886352863243)) (node (node (lf 10403111059) (lf 7822338316140471222316) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 1035940072535146572) (lf 1499191) (lf 1499191)) (lf 66527500738633) (lf 128656283361352)) (node (node (lf 1270031589404983306) (lf 954862083492184116) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 112713432342661) (lf 125352379449440) (lf 112713432342661) (lf 112713432342661)) (lf 3522835) (lf 126451891093515)) (node (node (lf 15235080355) (lf 109963645812808) (lf 15235080355) (lf 15235080355)) (node (lf 114362968260804) (lf 828750301761896460) (lf 114362968260804) (lf 114362968260804)) (lf 3424633) (lf 119856968679448)))) (node (node (node (node (lf 1335429) (lf 1035911485232824344) (lf 1335429) (lf 1335429)) (node (lf 12148056197) (lf 12483166294) (lf 12148056197) (lf 12148056197)) (node (lf 62127843418185) (lf 828750302701420570) (lf 62127843418185) (lf 62127843418185)) (lf 1026904286984699928)) (node (node (lf 95118293049477) (lf 119857237393436) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468967) (lf 954873080219074632) (lf 7449468967) (lf 7449468967)) (lf 15369789603) (lf 100064618807350)) (node (node (lf 117108525703317) (lf 1035947772606201900) (lf 117108525703317) (lf 117108525703317)) (node (lf 104466155454618) (lf 1053967671358160980) (lf 104466155454618) (lf 104466155454618)) (lf 1657386792662138960) (lf 128657088217099)) (node (node (lf 1279039888305635348) (lf 98963563479092) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1646665) (lf 12349177868) (lf 1646665) (lf 1646665)) (lf 3473717) (lf 7822194189957278826520))) (node (node (node (lf 4630814725) (lf 7527082315773431414812) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 126456320360550) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698569923) (lf 7674737355146901635140) (lf 14698569923) (lf 14698569923)) (lf 119857236639755)) (node (node (lf 1433739) (lf 7527082324569524437036) (lf 1433739) (lf 1433739)) (node (lf 62126769446929) (lf 1026930673720262728) (lf 62126769446929) (lf 62126769446929)) (lf 15369535652) (lf 12483166219)) (node (node (lf 87421443301523) (lf 819754093999734836) (lf 87421443301523) (lf 87421443301523)) (node (lf 1597507) (lf 7516979286) (lf 1597507) (lf 1597507)) (lf 2023647) (lf 125358956118027)) (node (node (lf 12819112095) (lf 1026920777310011446) (lf 12819112095) (lf 12819112095)) (node (lf 936859236700815496) (lf 12349390886) (lf 936859236700815496) (lf 936859236700815496)) (lf 3342663) (lf 119859250921496))) (node (node (node (lf 1122439) (lf 954865386053599260) (lf 1122439) (lf 1122439)) (node (lf 129204361732267) (lf 116554675683392) (lf 129204361732267) (lf 129204361732267)) (lf 6510272585) (lf 119858310512651)) (node (node (lf 14026940557) (lf 1026922981165400108) (lf 14026940557) (lf 14026940557)) (node (lf 20669964324) (lf 119860458422348) (lf 20669964324) (lf 20669964324)) (lf 1071983720075411622) (lf 9329115200)) (node (node (lf 2214797321) (lf 1026919677798383668) (lf 2214797321) (lf 2214797321)) (node (lf 55531042054213) (lf 128658163056740) (lf 55531042054213) (lf 55531042054213)) (lf 3326211) (lf 1035953267681312868)) (node (node (lf 88521223381137) (lf 128655075246134) (lf 88521223381137) (lf 88521223381137)) (node (lf 8634058124478226456714) (lf 720650714149552136) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3359079) (lf 900803495874592792))) (node (node (node (lf 106507) (lf 918820093944234012) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 14630649920) (lf 26941055082509) (lf 26941055082509)) (lf 122610245066907) (lf 119858847449095)) (node (node (lf 14161240211) (lf 954857684774584364) (lf 14161240211) (lf 14161240211)) (node (lf 170427993604118) (lf 1035944469373567060) (lf 170427993604118) (lf 170427993604118)) (lf 130857656139978) (lf 954875276826345483)) (node (node (lf 102814874558611) (lf 954862085102796852) (lf 102814874558611) (lf 102814874558611)) (node (lf 125908377247941) (lf 15704457312) (lf 125908377247941) (lf 125908377247941)) (lf 3440925) (lf 15704457227)) (node (node (lf 1351717) (lf 119860459159628) (lf 1351717) (lf 1351717)) (node (lf 7449747535) (lf 765688909446594572) (lf 7449747535) (lf 7449747535)) (lf 3539321) (lf 83570400608280)))) (node (node (node (node (lf 1335431) (lf 6715389547731715719196) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 15705260218) (lf 125906229502117) (lf 125906229502117)) (node (lf 62127843385361) (lf 891813892429758502) (lf 62127843385361) (lf 62127843385361)) (lf 128653062135832)) (node (node (lf 6346382602072256233604) (lf 85769423945756) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819243183) (lf 109959216545864) (lf 12819243183) (lf 12819243183)) (lf 15772442819) (lf 116560715481095)) (node (node (lf 99516339626117) (lf 128654403960876) (lf 99516339626117) (lf 99516339626117)) (node (lf 35738356211759) (lf 1035944470581657684) (lf 35738356211759) (lf 35738356211759)) (lf 2023651) (lf 116557293224020)) (node (node (lf 88521223397525) (lf 1026919679140855860) (lf 88521223397525) (lf 88521223397525)) (node (lf 57729796874311) (lf 96766955749396) (lf 57729796874311) (lf 57729796874311)) (lf 3408183) (lf 1053936881005592600))) (node (node (node (lf 13221568645) (lf 810733701276532764) (lf 13221568645) (lf 13221568645)) (node (lf 12416589989) (lf 12483231856) (lf 12416589989) (lf 12416589989)) (lf 186922681532436) (lf 128653330571292)) (node (node (lf 1695879) (lf 810742497369554988) (lf 1695879) (lf 1695879)) (node (lf 97318457409680) (lf 128656283205704) (lf 97318457409680) (lf 97318457409680)) (lf 57731273252903) (lf 12483387512)) (node (node (lf 819738705199775878) (lf 102266661503028) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 14161584323) (lf 125351842578518) (lf 14161584323) (lf 14161584323)) (lf 1827007) (lf 14630871152)) (node (node (lf 14966579355) (lf 954863182332723254) (lf 14966579355) (lf 14966579355)) (node (lf 1663051) (lf 114361021104176) (lf 1663051) (lf 1663051)) (lf 3490125) (lf 918817891968090136))) (node (node (node (lf 9739988966106397196292) (lf 128655343976476) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102816082649251) (lf 116555749425216) (lf 102816082649251) (lf 102816082649251)) (lf 5839069209) (lf 94565516541963)) (node (node (lf 14027071633) (lf 94563771875372) (lf 14027071633) (lf 14027071633)) (node (lf 101716973740197) (lf 119860458618956) (lf 101716973740197) (lf 101716973740197)) (lf 62129454243941) (lf 109960491614280)) (node (node (lf 101715094462601) (lf 900818887963639860) (lf 101715094462601) (lf 101715094462601)) (node (lf 112713432342723) (lf 126458467844198) (lf 112713432342723) (lf 112713432342723)) (lf 3211529) (lf 125351842578443)) (node (node (lf 88521156264080) (lf 14631256128) (lf 88521156264080) (lf 88521156264080)) (node (lf 1495239061920104516) (lf 7674728314962298044424) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3408241) (lf 918817894384107544))) (node (node (node (lf 1155211) (lf 1053958871506911260) (lf 1155211) (lf 1155211)) (node (lf 1351106279510409228) (lf 7516979264) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 122060489244826) (lf 98962489376779)) (node (node (lf 29139004497941) (lf 8486457131592242069548) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925142) (lf 119860995293268) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1071985919098699946) (lf 112158239719435)) (node (node (lf 120409073901723) (lf 1035926877187522612) (lf 120409073901723) (lf 120409073901723)) (node (lf 7822338331541218279556) (lf 1035953266674679908) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 3162407) (lf 9329115248)) (node (node (lf 55528894341157) (lf 112162669264972) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027448523) (lf 909804097522712588) (lf 14027448523) (lf 14027448523)) (lf 3383707) (lf 128657491427352)))) (node (node (node (node (lf 1597579) (lf 981879287236100124) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 126456320278624) (lf 1368103) (lf 1368103)) (node (lf 114912724066449) (lf 8781587019075087368230) (lf 114912724066449) (lf 114912724066449)) (lf 83572212826136)) (node (node (lf 7527046286980775231620) (lf 1026906484464451612) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452267) (lf 128657491820616) (lf 16040452267) (lf 16040452267)) (lf 195720049893412) (lf 12483387478)) (node (node (lf 6641530511650192507012) (lf 1026915280557473836) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819325103) (lf 125358956118102) (lf 12819325103) (lf 12819325103)) (lf 1859763) (lf 125351037157387)) (node (node (lf 87971467575444) (lf 98964100481076) (lf 87971467575444) (lf 87971467575444)) (node (lf 4899512329) (lf 93468823470106) (lf 4899512329) (lf 4899512329)) (lf 3375425) (lf 810731501582188568))) (node (node (node (lf 11074183301) (lf 810733702350274588) (lf 11074183301) (lf 11074183301)) (node (lf 101166882275492) (lf 954875276826345536) (lf 101166882275492) (lf 101166882275492)) (lf 117112082825364) (lf 102266124468235)) (node (node (lf 7600842271574581133446) (lf 7822239236948668891180) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12148170899) (lf 1053958874728136780) (lf 12148170899) (lf 12148170899)) (lf 1612345848116068390) (lf 9328836672)) (node (node (lf 18143619768341) (lf 102266661765172) (lf 18143619768341) (lf 18143619768341)) (node (lf 15235342531) (lf 15704391766) (lf 15235342531) (lf 15235342531)) (lf 16040845503) (lf 125351037239303)) (node (node (lf 53330676293663) (lf 128655074967606) (lf 53330676293663) (lf 53330676293663)) (node (lf 129206375243971) (lf 12751536190) (lf 129206375243971) (lf 129206375243971)) (lf 3318163) (lf 83569326686232))) (node (node (node (lf 9740205143287027277830) (lf 85768349941788) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8633859947400709554314) (lf 125351037157440) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 6510256153) (lf 94567329103916)) (node (node (lf 10134659219) (lf 94566053576748) (lf 10134659219) (lf 10134659219)) (node (lf 101167217918100) (lf 8486529206778466173004) (lf 101167217918100) (lf 101167217918100)) (lf 62129454243913) (lf 109960223260744)) (node (node (lf 828746454143238280) (lf 8412634130898297126964) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 125907840311491) (lf 14630715504) (lf 125907840311491) (lf 125907840311491)) (lf 3211535) (lf 128658296627302)) (node (node (lf 12013838499) (lf 12483231808) (lf 12013838499) (lf 12013838499)) (node (lf 1495239061920055308) (lf 936823496263729160) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3539313) (lf 8412670144302153367576))) (node (node (node (lf 1155085) (lf 1026906483659030556) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 126451891093568) (lf 97318390243469) (lf 97318390243469)) (lf 1826911) (lf 1026919680415924276)) (node (node (lf 86321931657363) (lf 119858310856748) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107974297) (lf 119860995424340) (lf 101717107974297) (lf 101717107974297)) (lf 1648378493358686254) (lf 119860995194891)) (node (node (lf 8043618172539944263818) (lf 119858847809588) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 98530627489893313900199942) (lf 128658296471654) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3440941) (lf 702645110525100056)) (node (node (lf 12148056227) (lf 1026937275756085332) (lf 12148056227) (lf 12148056227)) (node (lf 14966972619) (lf 828750302298767380) (lf 14966972619) (lf 14966972619)) (lf 900803497686532120) (lf 1035911484024815640))))) (node (node (node (node (node (lf 1106053) (lf 1026904285441196056) (lf 1106053) (lf 1106053)) (node (lf 12148121765) (lf 125356808634454) (lf 12148121765) (lf 12148121765)) (node (lf 62127843434573) (lf 936849887629803542) (lf 62127843434573) (lf 62127843434573)) (lf 83571944194072)) (node (node (lf 95118293082253) (lf 1026940572277702684) (lf 95118293082253) (lf 95118293082253)) (node (lf 96768634421388) (lf 954873077937373256) (lf 96768634421388) (lf 96768634421388)) (lf 15504023779) (lf 98965375615028)) (node (node (lf 117110136283283) (lf 94566053756972) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015911211163) (lf 116555749523540) (lf 105015911211163) (lf 105015911211163)) (lf 16040943791) (lf 1026937269984591883)) (node (node (lf 18143888236557) (lf 1026919677798645812) (lf 18143888236557) (lf 18143888236557)) (node (lf 1035937878814244998) (lf 87970325725196) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 3375413) (lf 702645112806801432))) (node (node (node (lf 872488965) (lf 774704905868115996) (lf 872488965) (lf 872488965)) (node (lf 12282355879) (lf 128658162794596) (lf 12282355879) (lf 12282355879)) (node (lf 14698586323) (lf 1071965575314260038) (lf 14698586323) (lf 14698586323)) (lf 900805696441352220)) (node (node (lf 1433745) (lf 85769960947740) (lf 1433745) (lf 1433745)) (node (lf 62126769446959) (lf 109958679756872) (lf 62126769446959) (lf 62126769446959)) (lf 15369781412) (lf 125356808634379)) (node (node (lf 7822230220957885309060) (lf 94566053969964) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 175926223028272) (lf 125351037239382) (lf 175926223028272) (lf 175926223028272)) (lf 16577781943) (lf 9060679766)) (node (node (lf 2080595991) (lf 954863182198341686) (lf 2080595991) (lf 2080595991)) (node (lf 110514274869385) (lf 104464342564896) (lf 110514274869385) (lf 110514274869385)) (lf 3547567) (lf 819738701508034584))) (node (node (node (lf 188423) (lf 819740900531290140) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 112158239719488) (lf 1400875) (lf 1400875)) (lf 5839167561) (lf 954857684640038919)) (node (node (lf 9731940489) (lf 102266124812332) (lf 9731940489) (lf 9731940489)) (node (lf 12550824083) (lf 1026932871938097228) (lf 12550824083) (lf 12550824083)) (lf 135805189808295) (lf 15704612928)) (node (node (lf 1677910025) (lf 98961818386484) (lf 1677910025) (lf 1677910025)) (node (lf 55530505150531) (lf 14630649952) (lf 55530505150531) (lf 55530505150531)) (lf 3260675) (lf 7516979211)) (node (node (lf 53330676293657) (lf 1035927976699232310) (lf 53330676293657) (lf 53330676293657)) (node (lf 129207314768067) (lf 828744803935240200) (lf 129207314768067) (lf 129207314768067)) (lf 3457381) (lf 900803494129762328))) (node (node (node (lf 13490135177) (lf 918820092333621276) (lf 13490135177) (lf 13490135177)) (node (lf 26941055131685) (lf 125358956118080) (lf 26941055131685) (lf 26941055131685)) (lf 8120967193) (lf 918833285130780683)) (node (node (lf 12013723795) (lf 981896880496148524) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 112158240014412) (lf 34638307581975) (lf 34638307581975)) (lf 66528037642313) (lf 109960223391816)) (node (node (lf 87421711769747) (lf 8412670159695316156468) (lf 87421711769747) (lf 87421711769747)) (node (lf 125908377215173) (lf 126451354222688) (lf 125908377215173) (lf 125908377215173)) (lf 3244315) (lf 15704580208)) (node (node (lf 12013887651) (lf 109963646009416) (lf 12013887651) (lf 12013887651)) (node (lf 114362968260748) (lf 7674566187574735667212) (lf 114362968260748) (lf 114362968260748)) (lf 3449251) (lf 83569326866456)))) (node (node (node (node (lf 1597573) (lf 128653061980184) (lf 1597573) (lf 1597573)) (node (lf 15369412773) (lf 12483231830) (lf 15369412773) (lf 15369412773)) (node (lf 62128917192781) (lf 765702103586127908) (lf 62128917192781) (lf 62128917192781)) (lf 1026904287253135384)) (node (node (lf 112710479093893) (lf 1026906483659112476) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449600047) (lf 109957605933128) (lf 7449600047) (lf 7449600047)) (lf 15772475619) (lf 100063611633675)) (node (node (lf 99516071190661) (lf 128657491591212) (lf 99516071190661) (lf 99516071190661)) (node (lf 104466155389082) (lf 1026937270790029396) (lf 104466155389082) (lf 104466155389082)) (lf 1657386792662138928) (lf 128657088667732)) (node (node (lf 1279039888305635340) (lf 98964100350004) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 44535120453701) (lf 114358605185036) (lf 44535120453701) (lf 44535120453701)) (lf 3506485) (lf 981879286967664664))) (node (node (node (lf 9463472261) (lf 7822230220953321111580) (lf 9463472261) (lf 9463472261)) (node (lf 12416508069) (lf 126456320426086) (lf 12416508069) (lf 12416508069)) (node (lf 14698569875) (lf 936857581124190278) (lf 14698569875) (lf 14698569875)) (lf 85768349646855)) (node (node (lf 1695883) (lf 7822230229749414133804) (lf 1695883) (lf 1695883)) (node (lf 11216124826914795126800) (lf 1026930674257133640) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1892455) (lf 12483387504)) (node (node (lf 100615582834835) (lf 981884786404933684) (lf 100615582834835) (lf 100615582834835)) (node (lf 4765294659) (lf 8053850198) (lf 4765294659) (lf 4765294659)) (lf 2023615) (lf 125358956437604)) (node (node (lf 14966595743) (lf 100063074844726) (lf 14966595743) (lf 14966595743)) (node (lf 110514207752328) (lf 11140923430) (lf 110514207752328) (lf 110514207752328)) (lf 3391821) (lf 102264782716952))) (node (node (node (lf 1237127) (lf 102265051070492) (lf 1237127) (lf 1237127)) (node (lf 102815948431523) (lf 1026937269984591936) (lf 102815948431523) (lf 102815948431523)) (lf 8120967255) (lf 119858311290924)) (node (node (lf 10805715081) (lf 128655344107564) (lf 10805715081) (lf 10805715081)) (node (lf 20669964308) (lf 1026940575498928204) (lf 20669964308) (lf 20669964308)) (lf 1108012517094375590) (lf 918844284206678088)) (node (node (lf 88520954929301) (lf 98964100087860) (lf 88520954929301) (lf 88520954929301)) (node (lf 55531042086981) (lf 125358956216420) (lf 55531042086981) (lf 55531042086981)) (lf 3449251) (lf 1035953267949748324)) (node (node (lf 88521290514584) (lf 100063612108854) (lf 88521290514584) (lf 88521290514584)) (node (lf 8634058124478159274122) (lf 855785093397463048) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3457383) (lf 900803496411463704))) (node (node (node (lf 221195) (lf 954848888681562140) (lf 221195) (lf 221195)) (node (lf 1351106279510458404) (lf 14630715456) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 122610245001371) (lf 119858848129076)) (node (node (lf 7748434236364146507923) (lf 981901278542725164) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 128657088233556) (lf 105015777091735) (lf 105015777091735)) (lf 130857656139946) (lf 119860458258443)) (node (node (lf 120407060603027) (lf 119858847727668) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111747289221) (lf 8053981280) (lf 117111747289221) (lf 117111747289221)) (lf 3473693) (lf 15704612984)) (node (node (lf 29140078338083) (lf 1026932877709574220) (lf 29140078338083) (lf 29140078338083)) (node (lf 7449731147) (lf 792710507210866700) (lf 7449731147) (lf 7449731147)) (lf 3187075) (lf 83570937479192)))) (node (node (node (node (lf 1597575) (lf 774704902110019612) (lf 1597575) (lf 1597575)) (node (lf 125905692565637) (lf 14631256176) (lf 125905692565637) (lf 125905692565637)) (node (lf 62128917192721) (lf 1071957877524906022) (lf 62128917192721) (lf 62128917192721)) (lf 83571944325144)) (node (node (lf 7526974222789667537028) (lf 85769960816668) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040468655) (lf 119860189986888) (lf 16040468655) (lf 16040468655)) (lf 15772442787) (lf 116560715898964)) (node (node (lf 117108525670533) (lf 94565516967980) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356211743) (lf 128657088512084) (lf 35738356211743) (lf 35738356211743)) (lf 2023635) (lf 9060483158)) (node (node (lf 88521223397517) (lf 1035926877858742324) (lf 88521223397517) (lf 88521223397517)) (node (lf 7047028807) (lf 87970996813846) (lf 7047028807) (lf 7047028807)) (lf 3424567) (lf 774702706307989528))) (node (node (node (lf 10000375941) (lf 8412526031313100505116) (lf 10000375941) (lf 10000375941)) (node (lf 11879620745) (lf 954873077803057216) (lf 11879620745) (lf 11879620745)) (lf 117112149942421) (lf 85769423388683)) (node (node (lf 1433759) (lf 8412526040109193527340) (lf 1433759) (lf 1433759)) (node (lf 12282405043) (lf 109959216758856) (lf 12282405043) (lf 12282405043)) (lf 61029808136231) (lf 116553870213131)) (node (node (lf 819742003801809030) (lf 918836590645182516) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 15235326147) (lf 125352379449430) (lf 15235326147) (lf 15235326147)) (lf 16577847519) (lf 14630838392)) (node (node (lf 12819095703) (lf 954863183003811894) (lf 12819095703) (lf 12819095703)) (node (lf 120410416455883) (lf 11812012080) (lf 120410416455883) (lf 120410416455883)) (lf 3342673) (lf 954846689523925016))) (node (node (node (lf 79791760533807327459983364) (lf 102265051349020) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129205167055019) (lf 116556286296128) (lf 129205167055019) (lf 129205167055019)) (lf 8120885273) (lf 94567329038380)) (node (node (lf 14027202705) (lf 119858310676524) (lf 14027202705) (lf 14027202705)) (node (lf 101716973740181) (lf 1026932871938179148) (lf 101716973740181) (lf 101716973740181)) (lf 66527500755045) (lf 119860189790215)) (node (node (lf 101715094446217) (lf 7822338320538517733428) (lf 101715094446217) (lf 101715094446217)) (node (lf 117111478853827) (lf 126458467909734) (lf 117111478853827) (lf 117111478853827)) (lf 3227913) (lf 125353654616164)) (node (node (lf 2617548835) (lf 12483035200) (lf 2617548835) (lf 2617548835)) (node (lf 12248998395249496195084) (lf 882780300735184904) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 3441009) (lf 918817894920978456))) (node (node (node (lf 1269899) (lf 954848890426392604) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 8053850176) (lf 97318390292645) (lf 97318390292645)) (lf 122060489179290) (lf 98965375418420)) (node (node (lf 46731190542357) (lf 1053958872580653100) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076626847213796245654) (lf 1026940576035799124) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1957999) (lf 116557292945492)) (node (node (lf 120409073868947) (lf 128654940749876) (lf 120409073868947) (lf 120409073868947)) (node (lf 8412634141899923931268) (lf 128658162188388) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 3309863) (lf 6346382606463792283672)) (node (node (lf 55528357404677) (lf 116560715497556) (lf 55528357404677) (lf 55528357404677)) (node (lf 14027448519) (lf 828744804740546580) (lf 14027448519) (lf 14027448519)) (lf 774702707851493400) (lf 119856968892440)))) (node (node (node (node (lf 1335443) (lf 774704904257503260) (lf 1335443) (lf 1335443)) (node (lf 10846928735012479320070) (lf 15704997984) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912791199944) (lf 792726999885283370) (lf 114912791199944) (lf 114912791199944)) (lf 774704900767711243)) (node (node (lf 81605370723245044590002182) (lf 1026906485001322524) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 119860190117960) (lf 12819226791) (lf 12819226791)) (lf 195719848296484) (lf 14631256071)) (node (node (lf 7822122132367603810436) (lf 1026915281094344748) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819325087) (lf 126458467762262) (lf 12819325087) (lf 12819325087)) (lf 1728691) (lf 125353654517846)) (node (node (lf 87971467575436) (lf 954865387798429750) (lf 87971467575436) (lf 87971467575436)) (node (lf 7047094345) (lf 12349292570) (lf 7047094345) (lf 7047094345)) (lf 3408193) (lf 810731502253277208))) (node (node (node (lf 13221666949) (lf 810733702887145500) (lf 13221666949) (lf 13221666949)) (node (lf 96768164659336) (lf 112155958018112) (lf 96768164659336) (lf 96768164659336)) (lf 117112082825364) (lf 94562295316491)) (node (node (lf 1140957193) (lf 981884785868062764) (lf 1140957193) (lf 1140957193)) (node (lf 12550856883) (lf 954875278705459276) (lf 12550856883) (lf 12550856883)) (lf 131407143526599) (lf 14630256651)) (node (node (lf 13745439023113) (lf 128655344173108) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161633475) (lf 15704457302) (lf 14161633475) (lf 14161633475)) (lf 135255903944894) (lf 125351037239307)) (node (node (lf 35736342732825) (lf 119858982027318) (lf 35736342732825) (lf 35736342732825)) (node (lf 129207314784459) (lf 13288407110) (lf 129207314784459) (lf 129207314784459)) (lf 3490145) (lf 1026904284635594776))) (node (node (node (lf 10268778629) (lf 1026906483658850332) (lf 10268778629) (lf 10268778629)) (node (lf 8633913991695816810634) (lf 15704178752) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 8120868937) (lf 102266661404683)) (node (node (lf 10403094675) (lf 7527172396562072010796) (lf 10403094675) (lf 10403094675)) (node (lf 828761849185206420) (lf 1026932872743518284) (lf 828761849185206420) (lf 828761849185206420)) (lf 66527500755017) (lf 1026930675263766600)) (node (node (lf 828750302635278472) (lf 918833287546896436) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 125908377182403) (lf 1035953265466703968) (lf 125908377182403) (lf 125908377182403)) (lf 3244303) (lf 126452897808486)) (node (node (lf 15235063971) (lf 954873084648259656) (lf 15235063971) (lf 15235063971)) (node (lf 114912724082885) (lf 828743704692031500) (lf 114912724082885) (lf 114912724082885)) (lf 3252619) (lf 8486457120597125791768))) (node (node (node (lf 42333143965709) (lf 128653330137116) (lf 42333143965709) (lf 42333143965709)) (node (lf 96768634470564) (lf 15704457280) (lf 96768634470564) (lf 96768634470564)) (lf 14967070927) (lf 128654941184052)) (node (node (lf 99516071190675) (lf 94564443144236) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416639129) (lf 119860995489876) (lf 12416639129) (lf 12416639129)) (lf 16040943847) (lf 116557293027412)) (node (node (lf 8043618171440365453450) (lf 1026940573888315444) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217785703672605851654) (lf 126451891175526) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3457325) (lf 702645111196188696)) (node (node (lf 15369281699) (lf 128657089052756) (lf 15369281699) (lf 15369281699)) (node (lf 16040714443) (lf 720657311219318804) (lf 16040714443) (lf 16040714443)) (lf 954846693215076376) (lf 128653061783576))))) (node (node (node (node (node (lf 1138821) (lf 1026904285978066968) (lf 1138821) (lf 1138821)) (node (lf 11611185285) (lf 126456320278614) (lf 11611185285) (lf 11611185285)) (node (lf 62128917192783) (lf 101165136936982) (lf 62128917192783) (lf 62128917192783)) (lf 83569326358539)) (node (node (lf 112710479126669) (lf 128657491460124) (lf 112710479126669) (lf 112710479126669)) (node (lf 3154468903) (lf 954873078608461896) (lf 3154468903) (lf 3154468903)) (lf 15772459235) (lf 1026920779927552054)) (node (node (lf 86321931657349) (lf 119858310938668) (lf 86321931657349) (lf 86321931657349)) (node (lf 102816351084699) (lf 116556286394452) (lf 102816351084699) (lf 102816351084699)) (lf 16040911055) (lf 1035944471588290644)) (node (node (lf 15944730714125) (lf 1035926877187604532) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035941177416278150) (lf 90169349013516) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 3391797) (lf 6641602569237720039448))) (node (node (node (lf 2483101701) (lf 6715425576528734748700) (lf 2483101701) (lf 2483101701)) (node (lf 15503581351) (lf 125356808732772) (lf 15503581351) (lf 15503581351)) (node (lf 14295916739) (lf 114361558171728) (lf 14295916739) (lf 14295916739)) (lf 918820090991050763)) (node (node (lf 1695889) (lf 6715425585324827770924) (lf 1695889) (lf 1695889)) (node (lf 62126769446957) (lf 109959216627784) (lf 62126769446957) (lf 62126769446957)) (lf 125909249589412) (lf 125356808953956)) (node (node (lf 1237015) (lf 837769598329077812) (lf 1237015) (lf 1237015)) (node (lf 175926223028256) (lf 126450683084886) (lf 175926223028256) (lf 175926223028256)) (lf 25233924200) (lf 14630518791)) (node (node (lf 10805829787) (lf 119858981765174) (lf 10805829787) (lf 10805829787)) (node (lf 114362699792580) (lf 10738270240) (lf 114362699792580) (lf 114362699792580)) (lf 3178821) (lf 954865385785163800))) (node (node (node (lf 319495) (lf 8412535038512355262492) (lf 319495) (lf 319495)) (node (lf 1342097980609806346) (lf 116554004594752) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 8120885333) (lf 954857684640038923)) (node (node (lf 10805715085) (lf 119859251085356) (lf 10805715085) (lf 10805715085)) (node (lf 6863008549520194945170) (lf 128656551362636) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1108016365720846534) (lf 9060679744)) (node (node (lf 18143619751945) (lf 119858847547444) (lf 18143619751945) (lf 18143619751945)) (node (lf 46734412161093) (lf 14630715488) (lf 46734412161093) (lf 46734412161093)) (lf 3293443) (lf 9060679776)) (node (node (lf 87046200935750735069642768) (lf 128655075049526) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8043708269824413548682) (lf 675614717875765256) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3506533) (lf 900803494800850968))) (node (node (node (lf 7379382255801213173892) (lf 1053954473460334620) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055131661) (lf 126458467762240) (lf 26941055131661) (lf 26941055131661)) (lf 8120770585) (lf 954862086109429812)) (node (node (lf 14161207443) (lf 918828888426643500) (lf 14161207443) (lf 14161207443)) (node (lf 170428463505446) (lf 116554675699796) (lf 170428463505446) (lf 170428463505446)) (lf 131407411962027) (lf 109960223457352)) (node (node (lf 102815008792731) (lf 1053958873117524020) (lf 102815008792731) (lf 102815008792731)) (node (lf 117111478853765) (lf 126451891093600) (lf 117111478853765) (lf 117111478853765)) (lf 3277083) (lf 15704612976)) (node (node (lf 15235113123) (lf 954875283671515212) (lf 15235113123) (lf 15235113123)) (node (lf 112713499443340) (lf 738667311682322444) (lf 112713499443340) (lf 112713499443340)) (lf 3473785) (lf 1026904284635775000)))) (node (node (node (node (lf 1138823) (lf 83570937692184) (lf 1138823) (lf 1138823)) (node (lf 15369281669) (lf 14631256160) (lf 15369281669) (lf 15369281669)) (node (lf 62127843418129) (lf 792723701350400036) (lf 62127843418129) (lf 62127843418129)) (lf 1035911486239457304)) (node (node (lf 112711552835717) (lf 1035913683048071196) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702699) (lf 1035937872303800392) (lf 11879702699) (lf 11879702699)) (lf 15504007363) (lf 12482773003)) (node (node (lf 117108257235077) (lf 119858311069740) (lf 117108257235077) (lf 117108257235077)) (node (lf 102816283967642) (lf 1026937271326900308) (lf 102816283967642) (lf 102816283967642)) (lf 1657386792661942320) (lf 116557293158484)) (node (node (lf 1279038238836817932) (lf 8486529193584326639668) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57729259987013) (lf 9396092940) (lf 57729259987013) (lf 57729259987013)) (lf 3522869) (lf 774702705234247704))) (node (node (node (lf 10000343173) (lf 810733700605444124) (lf 10000343173) (lf 10000343173)) (node (lf 11208532105) (lf 15704998000) (lf 11208532105) (lf 11208532105)) (node (lf 981901281160872082) (lf 8781587036667273412678) (lf 981901281160872082) (lf 981901281160872082)) (lf 85768349646859)) (node (node (lf 1302663) (lf 810742496698466348) (lf 1302663) (lf 1302663)) (node (lf 11879702701) (lf 1035937872975020104) (lf 11879702701) (lf 11879702701)) (lf 61029942616135) (lf 12483354744)) (node (node (lf 6715326495144419672198) (lf 819754094670823476) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 13356277955) (lf 1035953265466703958) (lf 13356277955) (lf 13356277955)) (lf 1958111) (lf 15705260171)) (node (node (lf 10671579287) (lf 100063611715638) (lf 10671579287) (lf 10671579287)) (node (lf 114362699792520) (lf 12349423658) (lf 114362699792520) (lf 114362699792520)) (lf 3440973) (lf 102264782848024))) (node (node (node (lf 1368199) (lf 119859250954268) (lf 1368199) (lf 1368199)) (node (lf 129204227498147) (lf 1035944469373550656) (lf 129204227498147) (lf 129204227498147)) (lf 6510272537) (lf 1026915279751708683)) (node (node (lf 14026940553) (lf 102266125090860) (lf 14026940553) (lf 14026940553)) (node (lf 169328347742228) (lf 128657491853388) (lf 169328347742228) (lf 169328347742228)) (lf 1108016365720617126) (lf 954873081225707592)) (node (node (lf 84122774184073) (lf 900818887292551220) (lf 84122774184073) (lf 84122774184073)) (node (lf 55530505150469) (lf 125358956281956) (lf 55530505150469) (lf 55530505150469)) (lf 3482023) (lf 128658162409572)) (node (node (lf 88521290514576) (lf 116560715481152) (lf 88521290514576) (lf 88521290514576)) (node (lf 1679437) (lf 101164197412872) (lf 1679437) (lf 1679437)) (lf 3285391) (lf 918817893310365720))) (node (node (node (lf 352267) (lf 954848889352650780) (lf 352267) (lf 352267)) (node (lf 1351106279510458380) (lf 125351037239360) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 120410684874907) (lf 119858847449099)) (node (node (lf 1220629) (lf 954857685445673004) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 116555749441620) (lf 100617327796375) (lf 100617327796375)) (lf 130857655943338) (lf 1026932874287022156)) (node (node (lf 120409073885339) (lf 98962489655348) (lf 120409073885339) (lf 120409073885339)) (node (lf 125907840311429) (lf 1053968771943546980) (lf 125907840311429) (lf 125907840311429)) (lf 3490077) (lf 9060679792)) (node (node (lf 55528357404707) (lf 128656552181836) (lf 55528357404707) (lf 55528357404707)) (node (lf 7449731143) (lf 101164465848332) (lf 7449731143) (lf 7449731143)) (lf 3219847) (lf 119856968761368)))) (node (node (node (node (lf 1204363) (lf 7527046286976412385308) (lf 1204363) (lf 1204363)) (node (lf 125906229436549) (lf 14631256184) (lf 125906229436549) (lf 125906229436549)) (node (lf 101553310987325458780586000) (lf 7674737338654227218470) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 83572212760600)) (node (node (lf 7527046280383705464964) (lf 8486529180390187106332) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 1026940575230492744) (lf 11745452199) (lf 11745452199)) (lf 1876069) (lf 116560715481099)) (node (node (lf 117110136348821) (lf 94566053838892) (lf 117110136348821) (lf 117110136348821)) (node (lf 1432179319744348190) (lf 116556286525524) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 2023603) (lf 9328918614)) (node (node (lf 86322065875085) (lf 1035926878395613236) (lf 86322065875085) (lf 86322065875085)) (node (lf 4899528713) (lf 12349259798) (lf 4899528713) (lf 4899528713)) (lf 3309887) (lf 774702706844860440))) (node (node (node (lf 11074117765) (lf 8486313007608072929308) (lf 11074117765) (lf 11074117765)) (node (lf 12416491657) (lf 119860189790272) (lf 12416491657) (lf 12416491657)) (lf 14295908548) (lf 85769960259595)) (node (node (lf 1695903) (lf 8486313016404165951532) (lf 1695903) (lf 1695903)) (node (lf 12550840499) (lf 954875276960628812) (lf 12550840499) (lf 12550840499)) (lf 1612349146718330950) (lf 116557561364544)) (node (node (lf 819742003734659206) (lf 954865387664212020) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13624729795) (lf 128658296324182) (lf 13624729795) (lf 13624729795)) (lf 16577847487) (lf 14630715403)) (node (node (lf 8191210140627843104918) (lf 100062001283126) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 129206509478091) (lf 13960151120) (lf 129206509478091) (lf 129206509478091)) (lf 3391829) (lf 83568655597592))) (node (node (node (lf 9740205138888510980100) (lf 85767678853148) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129205167022243) (lf 14630436928) (lf 129205167022243) (lf 129205167022243)) (lf 6510256201) (lf 94567060668460)) (node (node (lf 1812127763) (lf 94564442964012) (lf 1812127763) (lf 1812127763)) (node (lf 101716973625493) (lf 112157703012428) (lf 101716973625493) (lf 101716973625493)) (lf 57731273498697) (lf 119860190306376)) (node (node (lf 720660063086346376) (lf 981896881033019444) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 125907571876035) (lf 15705260144) (lf 125907571876035) (lf 125907571876035)) (lf 3244301) (lf 125353386246244)) (node (node (lf 2886000675) (lf 125356808634432) (lf 2886000675) (lf 2886000675)) (node (lf 1495239061920104460) (lf 7674737322161552801800) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3457393) (lf 954846689658306584))) (node (node (node (lf 1400971) (lf 954848890963263516) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 128658162090048) (lf 97318390292621) (lf 97318390292621)) (lf 120410617757850) (lf 1026919680147488820)) (node (node (lf 46732801155093) (lf 954857686519414828) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 1035947775290556500) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 62129856897103) (lf 116557561380948)) (node (node (lf 6862900449933387776138) (lf 98963563397172) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8412670170696942895236) (lf 128658162253924) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 3309867) (lf 837755302798655512)) (node (node (lf 55528894275589) (lf 119860996030548) (lf 55528894275589) (lf 55528894275589)) (node (lf 16040730831) (lf 675621314945531924) (lf 16040730831) (lf 16040730831)) (lf 102264783069208) (lf 119856968957976)))) (node (node (node (node (lf 1597587) (lf 8412490002516081475612) (lf 1597587) (lf 1597587)) (node (lf 10847144907794593103878) (lf 12483166304) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912791199888) (lf 101166479114282) (lf 114912791199888) (lf 114912791199888)) (lf 810733698323546123)) (node (node (lf 1187979) (lf 1035913683719208988) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 119860190183496) (lf 16040452263) (lf 16040452263)) (lf 1603338648727093284) (lf 14631256075)) (node (node (lf 7822230220957885309074) (lf 1035922479812231212) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12819292335) (lf 15705260118) (lf 12819292335) (lf 12819292335)) (lf 135255098540210) (lf 126450683002891)) (node (node (lf 86321998758028) (lf 119859251167286) (lf 86321998758028) (lf 86321998758028)) (node (lf 5436416009) (lf 111061009776666) (lf 5436416009) (lf 5436416009)) (lf 3440961) (lf 1053941279052169240))) (node (node (node (lf 13221798021) (lf 837769596718465052) (lf 13221798021) (lf 13221798021)) (node (lf 101166211170440) (lf 119860458258496) (lf 101166211170440) (lf 101166211170440)) (lf 14295793812) (lf 900814492534374444)) (node (node (lf 3288473613) (lf 819749696624312364) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 954875279242330188) (lf 12282388643) (lf 12282388643)) (lf 127008828350631) (lf 9328918592)) (node (node (lf 1677910037) (lf 102266661961780) (lf 1677910037) (lf 1677910037)) (node (lf 15235375299) (lf 8053981270) (lf 15235375299) (lf 15235375299)) (lf 3162371) (lf 126450683084811)) (node (node (lf 53328528777241) (lf 1026940574022533174) (lf 53328528777241) (lf 53328528777241)) (node (lf 120410416439491) (lf 828743704423596040) (lf 120410416439491) (lf 120410416439491)) (lf 3514795) (lf 128653061521432))) (node (node (node (lf 13490004101) (lf 128653329956892) (lf 13490004101) (lf 13490004101)) (node (lf 8633913990596238000266) (lf 7516897344) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 8120868889) (lf 98960341893131)) (node (node (lf 12013707411) (lf 981894681472860204) (lf 12013707411) (lf 12013707411)) (node (lf 99517749035156) (lf 1026932873280389196) (lf 99517749035156) (lf 99517749035156)) (lf 66528037642341) (lf 1035937874518523976)) (node (node (lf 828750302635262088) (lf 918833288083767348) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 117111747322053) (lf 128658162090080) (lf 117111747322053) (lf 117111747322053)) (lf 3293455) (lf 126453166243942)) (node (node (lf 11476983971) (lf 109963645730888) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082829) (lf 5903633720499123699724) (lf 114912724082829) (lf 114912724082829)) (lf 3375481) (lf 1053958871238475800))) (node (node (node (lf 42334217805837) (lf 85769423863836) (lf 42334217805837) (lf 42334217805837)) (node (lf 792728653582860428) (lf 8053981248) (lf 792728653582860428) (lf 792728653582860428)) (lf 14967070879) (lf 98963563118603)) (node (node (lf 117108257235091) (lf 1026915279752052780) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416622745) (lf 1026937269984690260) (lf 12416622745) (lf 12416622745)) (lf 131407411994831) (lf 116554675683339)) (node (node (lf 8043618172539877081226) (lf 1035947773143072820) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 127007083520195) (lf 15704457328) (lf 127007083520195) (lf 127007083520195)) (lf 3506477) (lf 8412417942723020161048)) (node (node (lf 99517413499043) (lf 116560715710548) (lf 99517413499043) (lf 99517413499043)) (node (lf 14966972615) (lf 828750302432985110) (lf 14966972615) (lf 14966972615)) (lf 83571944112152) (lf 83570400690200))))) (node (node (node (node (node (lf 1204357) (lf 1035911484695953432) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 15704997974) (lf 15369347237) (lf 15369347237)) (node (lf 53331750395977) (lf 1071957876451164182) (lf 53331750395977) (lf 53331750395977)) (lf 83572212629528)) (node (node (lf 112711552868493) (lf 119857237327900) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243495) (lf 1053958874459701320) (lf 4228243495) (lf 4228243495)) (lf 15369789635) (lf 100063074762763)) (node (node (lf 99516339658901) (lf 1026940573351444524) (lf 99516339658901) (lf 99516339658901)) (node (lf 104466155454634) (lf 8486529211176512684116) (lf 104466155454634) (lf 104466155454634)) (lf 62129856716849) (lf 128657088217095)) (node (node (lf 18143888187405) (lf 128654940831796) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035941177349128326) (lf 96766418878476) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3424565) (lf 774702703086764056))) (node (node (node (lf 2483200005) (lf 810733699129049116) (lf 2483200005) (lf 2483200005)) (node (lf 15503646887) (lf 125356808798308) (lf 15503646887) (lf 15503646887)) (node (lf 14295916691) (lf 130854232637544) (lf 14295916691) (lf 14295916691)) (lf 954848891969896476)) (node (node (lf 1302667) (lf 837768498280562732) (lf 1302667) (lf 1302667)) (node (lf 62125695672337) (lf 8486529204579442917448) (lf 62125695672337) (lf 62125695672337)) (lf 125909249589412) (lf 15704998027)) (node (node (lf 47832447000599) (lf 819754092523339828) (lf 47832447000599) (lf 47832447000599)) (node (lf 175926222913568) (lf 15704260694) (lf 175926222913568) (lf 175926222913568)) (lf 2023663) (lf 125358956118023)) (node (node (lf 10805829783) (lf 100062001102902) (lf 10805829783) (lf 10805829783)) (node (lf 936859236700815496) (lf 107763145932836) (lf 936859236700815496) (lf 936859236700815496)) (lf 3293511) (lf 102264782635032))) (node (node (node (lf 581639) (lf 918836589034569756) (lf 581639) (lf 581639)) (node (lf 102816082665643) (lf 119860995194944) (lf 102816082665643) (lf 102816082665643)) (lf 5839167513) (lf 119858310512647)) (node (node (lf 11879456909) (lf 102266124894252) (lf 11879456909) (lf 11879456909)) (node (lf 1482805) (lf 112158239801420) (lf 1482805) (lf 1482805)) (lf 1108016365720846502) (lf 8053587979)) (node (node (lf 1677893641) (lf 98962489475124) (lf 1677893641) (lf 1677893641)) (node (lf 55530505183301) (lf 1035953273251348580) (lf 55530505183301) (lf 55530505183301)) (lf 3318163) (lf 8053850123)) (node (node (lf 88521357631641) (lf 1026920778115612726) (lf 88521357631641) (lf 88521357631641)) (node (lf 8634004080183119200394) (lf 828750301493461000) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3539301) (lf 1053952274168610840))) (node (node (node (lf 1138699) (lf 918820093407363100) (lf 1138699) (lf 1138699)) (node (lf 24741897609229) (lf 15705260096) (lf 24741897609229) (lf 24741897609229)) (lf 122610245066955) (lf 954862082686615563)) (node (node (lf 12013756563) (lf 918828890037256236) (lf 12013756563) (lf 12013756563)) (node (lf 170428463505430) (lf 1026937269984608340) (lf 170428463505430) (lf 170428463505430)) (lf 131407411765419) (lf 954875280248963148)) (node (node (lf 120407194837147) (lf 954862084565925940) (lf 120407194837147) (lf 120407194837147)) (node (lf 125907571875973) (lf 15704391776) (lf 125907571875973) (lf 125907571875973)) (lf 3391773) (lf 15704580216)) (node (node (lf 8338730055520019054755) (lf 112162668986444) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114362968211596) (lf 7674593209172499939340) (lf 114362968211596) (lf 114362968211596)) (lf 3506553) (lf 128653061701656)))) (node (node (node (node (lf 1204359) (lf 6641602571436743295004) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 125358956822628) (lf 99517413499013) (lf 99517413499013)) (node (lf 62128917192777) (lf 882806693040783396) (lf 62128917192777) (lf 62128917192777)) (lf 128653062103064)) (node (node (lf 112711552966797) (lf 128653330219036) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702695) (lf 128656282927176) (lf 11879702695) (lf 11879702695)) (lf 15504007331) (lf 112162668904459)) (node (node (lf 117110136316053) (lf 119858311135276) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564735) (lf 1035944470044786772) (lf 1564735) (lf 1564735)) (lf 1657386792259289136) (lf 116555749425163)) (node (node (lf 1279039888305586188) (lf 1026919678603984948) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5436416071) (lf 87970862596116) (lf 5436416071) (lf 5436416071)) (lf 3359031) (lf 8412490000317058220056))) (node (node (node (lf 11074084997) (lf 981883685282676764) (lf 11074084997) (lf 11074084997)) (node (lf 12416589991) (lf 15704998008) (lf 12416589991) (lf 12416589991)) (node (lf 1744981) (lf 1071971067906293840) (lf 1744981) (lf 1744981)) (lf 1026906483658555399)) (node (node (lf 1433735) (lf 981883686356418604) (lf 1433735) (lf 1433735)) (node (lf 11879686289) (lf 1035937873511891016) (lf 11879686289) (lf 11879686289)) (lf 61029942616103) (lf 12483231755)) (node (node (lf 711652314142883974) (lf 819754095744565300) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 13624713411) (lf 128658162090070) (lf 13624713411) (lf 13624713411)) (lf 1958079) (lf 14630649867)) (node (node (lf 12819095707) (lf 8412634131997808754742) (lf 12819095707) (lf 12819095707)) (node (lf 114362699776136) (lf 12349472816) (lf 114362699776136) (lf 114362699776136)) (lf 3457357) (lf 102264782913560))) (node (node (node (lf 1630343) (lf 102265051152412) (lf 1630343) (lf 1630343)) (node (lf 129205167038635) (lf 128657088217152) (lf 129205167038635) (lf 129205167038635)) (lf 8120885321) (lf 128654404313132)) (node (node (lf 11879587985) (lf 954857684640202796) (lf 11879587985) (lf 11879587985)) (node (lf 169328347742228) (lf 119860458553420) (lf 169328347742228) (lf 169328347742228)) (lf 9076870067985174806694) (lf 109960223178824)) (node (node (lf 101715094462613) (lf 981894682009731124) (lf 101715094462613) (lf 101715094462613)) (node (lf 97926090784102505085681668) (lf 128658297274470) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 3178761) (lf 125353386180708)) (node (node (lf 88521290481808) (lf 12482953280) (lf 88521290481808) (lf 88521290481808)) (node (lf 44535388872717) (lf 7305793433487435923464) (lf 44535388872717) (lf 44535388872717)) (lf 3342703) (lf 8412634115505134338072))) (node (node (node (lf 614411) (lf 8412670146501176623132) (lf 614411) (lf 614411)) (node (lf 1351104630041640972) (lf 15704260672) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 122060489244874) (lf 98962489376775)) (node (node (lf 29139004465171) (lf 8412670155297269645356) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925158) (lf 116556286312532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 129207784521898) (lf 1026932871938015243)) (node (node (lf 102815008776339) (lf 1026919677798563892) (lf 102815008776339) (lf 102815008776339)) (node (lf 125908377182341) (lf 1035953266137808996) (lf 125908377182341) (lf 125908377182341)) (lf 3178785) (lf 8053981195)) (node (node (lf 55528894275619) (lf 112162669199436) (lf 55528894275619) (lf 55528894275619)) (node (lf 7449862223) (lf 7674737324360576057356) (lf 7449862223) (lf 7449862223)) (lf 3416479) (lf 1026940572009267224)))) (node (node (node (node (lf 1335435) (lf 7822194192156302082076) (lf 1335435) (lf 1335435)) (node (lf 8412526040113556504708) (lf 125356808634464) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912858317001) (lf 936839988938145830) (lf 114912858317001) (lf 114912858317001)) (lf 83571944390680)) (node (node (lf 7527046286980976582794) (lf 1053967667600064540) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819226795) (lf 1035947774485250120) (lf 12819226795) (lf 12819226795)) (lf 195720049893444) (lf 116560715931732)) (node (node (lf 117110136283269) (lf 1053967668673806380) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819325111) (lf 14630518870) (lf 12819325111) (lf 12819325111)) (lf 1859795) (lf 125353386082390)) (node (node (lf 720662262378037388) (lf 128654941028404) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 57729796874309) (lf 104463671476246) (lf 57729796874309) (lf 57729796874309)) (lf 3350935) (lf 837768496938385432))) (node (node (node (lf 13221601413) (lf 1053941279320604700) (lf 13221601413) (lf 13221601413)) (node (lf 12416589961) (lf 128656282812480) (lf 12416589961) (lf 12416589961)) (lf 14295908500) (lf 810742494416699403)) (node (node (lf 1695919) (lf 810742498980167724) (lf 1695919) (lf 1695919)) (node (lf 12148170915) (lf 954875277631717452) (lf 12148170915) (lf 12148170915)) (lf 1612349146718330918) (lf 9060401216)) (node (node (lf 1253401) (lf 119859251150900) (lf 1253401) (lf 1253401)) (node (lf 14161600707) (lf 126451354222678) (lf 14161600707) (lf 14161600707)) (lf 16577716415) (lf 14630871160)) (node (node (lf 1318945) (lf 1035927976699150390) (lf 1318945) (lf 1318945)) (node (lf 120410282221763) (lf 1507432) (lf 120410282221763) (lf 120410282221763)) (lf 3490133) (lf 119856968499224))) (node (node (node (lf 9740205143286557491204) (lf 119857236934684) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 6862972516324592599178) (lf 6443155520) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 8120967253) (lf 94566053412875)) (node (node (lf 1234000593027235859) (lf 128654403698732) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 101167217918116) (lf 112158239883340) (lf 101167217918116) (lf 101167217918116)) (lf 66528037642343) (lf 119860189790219)) (node (node (lf 828750302635278484) (lf 918833286473154612) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 117111747289283) (lf 15705260152) (lf 117111747289283) (lf 117111747289283)) (lf 3162383) (lf 125353654681700)) (node (node (lf 11476967587) (lf 15704997952) (lf 11476967587) (lf 11476967587)) (node (lf 1495237412451287052) (lf 891787499989942280) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3482023) (lf 954846690329395224))) (node (node (node (lf 1663115) (lf 85768350122012) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 125352379449408) (lf 95119232770189) (lf 95119232770189)) (lf 999919527894007962) (lf 1026919677798285323)) (node (node (lf 46732801187861) (lf 954857687056285740) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639157) (lf 128657491918932) (lf 12416639157) (lf 12416639157)) (lf 62129856897071) (lf 119860995612756)) (node (node (lf 8043492070650799079562) (lf 98964100268084) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 56630687899719) (lf 125352379547748) (lf 56630687899719) (lf 56630687899719)) (lf 3391789) (lf 702645109048705048)) (node (node (lf 11611185315) (lf 116560715579476) (lf 11611185315) (lf 11611185315)) (node (lf 13893198023) (lf 828747003763834900) (lf 13893198023) (lf 13893198023)) (lf 900803497418096664) (lf 1026904284635856920)))) (node (node (node (node (lf 1597603) (lf 8486276978811053899804) (lf 1597603) (lf 1597603)) (node (lf 12282290339) (lf 12483231840) (lf 12282290339) (lf 12282290339)) (node (lf 114912791167120) (lf 891817192172601406) (lf 114912791167120) (lf 114912791167120)) (lf 102265050595339)) (node (node (lf 1187975) (lf 1035913684256079900) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 1035937872303882312) (lf 1450033) (lf 1450033)) (lf 125909316706469) (lf 14631256203)) (node (node (lf 7822230218758660702340) (lf 1035922480349102124) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 860289795624386718) (lf 14630649942) (lf 860289795624386718) (lf 860289795624386718)) (lf 2023655) (lf 15704580182)) (node (node (lf 87971467526284) (lf 1026922981836488758) (lf 87971467526284) (lf 87971467526284)) (node (lf 7047028745) (lf 96767761055776) (lf 7047028745) (lf 7047028745)) (lf 3473729) (lf 810731503863889944))) (node (node (node (lf 7231862348606289805445) (lf 7822239228152575868956) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101166882275464) (lf 112156629106752) (lf 101166882275464) (lf 101166882275464)) (lf 5839052823) (lf 900814488306286603)) (node (node (lf 3288473609) (lf 8412535047308448284716) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 119860458340428) (lf 12282388627) (lf 12282388627)) (lf 135805726941383) (lf 125351036977163)) (node (node (lf 18143619768329) (lf 918833285130879028) (lf 18143619768329) (lf 18143619768329)) (node (lf 8338874188302428700867) (lf 125358956118112) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 3195139) (lf 15704580192)) (node (node (lf 53330676293661) (lf 119858982158390) (lf 53330676293661) (lf 53330676293661)) (node (lf 129206509461699) (lf 666607518621007880) (lf 129206509461699) (lf 129206509461699)) (lf 3391845) (lf 83570400428056))) (node (node (node (lf 10268844169) (lf 85769423683612) (lf 10268844169) (lf 10268844169)) (node (lf 8633913991695749628042) (lf 8053768256) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 8120967241) (lf 900818890580885556)) (node (node (lf 14161191059) (lf 900814489917128748) (lf 14161191059) (lf 14161191059)) (node (lf 101167217803412) (lf 1035940071998275660) (lf 101167217803412) (lf 101167217803412)) (lf 62129454227529) (lf 128656283328584)) (node (node (lf 1269787) (lf 954862082821095476) (lf 1269787) (lf 1269787)) (node (lf 125907840344261) (lf 125351842578528) (lf 125907840344261) (lf 125907840344261)) (lf 3326223) (lf 126452897874022)) (node (node (lf 12013854883) (lf 119860190724168) (lf 12013854883) (lf 12013854883)) (node (lf 112713566560397) (lf 828747003226963980) (lf 112713566560397) (lf 112713566560397)) (lf 3408249) (lf 954846691940007960))) (node (node (node (lf 81000834017446539126980612) (lf 85769960734748) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96768634470540) (lf 981896882375196744) (lf 96768634470540) (lf 96768634470540)) (lf 122610177917086) (lf 98965375549492)) (node (node (lf 99516339626131) (lf 1035922479141011500) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717040857240) (lf 1035944469373648980) (lf 101717040857240) (lf 101717040857240)) (lf 131407411994799) (lf 116557561462868)) (node (node (lf 1286173) (lf 119858847940660) (lf 1286173) (lf 1286173)) (node (lf 927851487757353094) (lf 12349145096) (lf 927851487757353094) (lf 927851487757353094)) (lf 3522861) (lf 1053928084912439320)) (node (node (lf 125905692565667) (lf 116560715776084) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040714439) (lf 720658410730946582) (lf 16040714439) (lf 16040714439)) (lf 83572212547608) (lf 83570937561112))))))
set_option maxRecDepth 524288 in
private def p20964 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x342603880730335341e21184749a0b080c1404d03883e0f8a0f1c1e303ca1472680c2c119ff14740f2830c99fb034c20e4cfb82160b7a67cc3ff070933de0eb825699eb00bc0324aad89c213745564aa989ae136c2698aa8987b137424e86ed987a1492365cc3504750d2667780b900e60c321a2c3450d960d24376434586960d1436d4cf38a1615342f24cf18072047a677c075052e02e2676c03d004133ae24685230a390e061fb8380863f06bc1818297063d33a61818c5a99cf0c3c121830699cb031c04a459d98be1672671c08f033d33862df849899bf041c16c4cdd84060b5a091c0db02e9047609180070239336e1af84a099b30d7421e4cd78a2e128266ac42303c1334e211843487030cd41c04cd181920252667c03707be33361978370999716341644cc9884610da663c34107ad331615a830c998716fc24b4cc186960f5a65fc423087532f60478cbb82da067265cc20b048132de1b1843c996b145c25184a1007a0cc41b84cb386d2129a658c24f061932be24284e8995b0eec2374cab82da11c2654c3630941329e2448020994b018c1d74ca38682125a3b0c11308751cf6244848700411c763b0871d08961cf2650c42308dd327e41b8324993b045416e4c9b821210da136c2a504d9326607b818c992f093c2754c95890a128a649c24f060d32460eb8258991f102c1ea4c8d8a6e0c22645c06b00d2062e0df818a9913122c2744c878056024a234c469187505e617d813481d305d40bc80e908dd31fe2498c7e990b007406e80df070e12ee25d84bf0a390ce614882b0866f0ce419b851c99070acc16b4c81890a1282028c0bb0046014263ac2bb0619259608d812301ba0b5a2f8c48b09dd17be06c813487fb0ff41c345ed890a13ba2f5c2c90b0a166c19145e3865a0dfa2d1c01f06e507162d181c48bb70cb41c3456f83b6085a0eac56f03a9175e1ff832d0701173e1f983868b9706cc06c812c8aa7006c07182d9042d01662a980588b930cb41ba458186660cc428e437b8b020dea03fc06900fd0e3e1ce838e80ab010402a40518082014202bc04100ad014e02080528437011410d416180d605821bdc04706f50de602383788b83102c1e8424580da09122c9c5e30b2516f62f185c08b5717bc2d545778bde15da2b3c5ef0acd15062ed85408b4717ac4b240d78b46035a2d0c5a30b4116362d1858c8aff168c2bf45bb8b7a16ea2dbc5bd0b6d16c62de85b08adb16f42b645c38bae172a2d7c5d70b5d16ce2eb85c28b2f17c42e445618b2e173a2a4c5970b6514fe2f6853e81af158406b40018a9200022a2c5450001150e2a180008a831504000453f8a7e00020eac04503a9317603a8c5c8b4b01d42d24c5b80ea316a1e2c077078902660388098812b01c404a43c780ee0f1a114c04d0451097e03a825e84af01d412b425980ea096212dc07504b5310e03a8c4284bb01d412e4381809e0e02096c04b025904d6025813480cb0124032409380e2024a048c0710121025e0388096825f012c0974c3b80e630ea0bbc07302ed05d6039817482f701cc0bd4383809e0e0a1c2c04f0709314619a8c50986b013461a414f829e31da0a5c1a70096052c63a4c7f8922008263bc0d90263012c09845b98b1215ee2eb857a8267012c0994387809e0e1a2cac5b90b2915ce0008c770ae531f606d802098f7054c0cc421d808a08722afc5d90b461684193428585f60bba0eac28503a90f2603b83c8879701dc1e54557809a0a3c05c407f804601fa04dc55f0135153e04d85570bd6153c02a49658aae026a02cc04100b11566000809b0ab214fa2bac5b90ae916a62cb85a88aab154c2aa48378bc216723cecc790f3a2594079883698f331e407880f510e131e63ee80f70efd31de2dc85448bc3178c2f0455d8aba026a2dac5ef0b6931c62698c408b9b030c2e645538bb6154a2eac2c9055731c429240bd817a09a415545cd80e200ac04845a7805600b40ce455b8ab6026a175c1b300960bac09945818ae616e42d3457187e202e22a3c5470b0115962e685648adf17542b845598bda15620e2c56f038905e6039817898eb036409645d58bd6153a0eac1d5043515362a685d482fb01cc0be41e186ba10d20efc1df03c21472639c08507cd31c62ef85858bde16122a5c5e10a9616741914c6f853e0c8a636c2b305b131ae0ed80208b3316642c7c5f10b1d31a60df83248b0f161c192854b0b39319e17e8c65856a043c16c4c6386120c2c160825898c315a462fc5e30b0d31760f2829904b1316e14b825683830aa40e083268b4b0a5412c453d86d20f821a7c34f000216942f5853c88430eec1f0441b883602942104c59800e00741b84c5783b2075c1864c4786120c3403a81d7052e096256fc335188d2b6656c8adb95b6134426e8ae095b72b8c2698ade95b32b7456d84d715b10e6e1c78bd907262f521c7c39b071e2f5a1bfc04f06fd315615a82d698a702ac058802083b707640ed851c98a3013c1fb837e989f037c2164c4d835611fa0e8c09f015a07320e5c1d10142072a625c0b30399312606782b0988f01dc1fb83c4988b082c2544c4383ba095a620c525187f126461ec5df0b7f17bc2df4c3b81d205da576caed160611145944aed8896115c5764c39884a109c0104c37854a143a61ac1dd052a08a2619c2a504d530c6204840f15ad) (ReplayFast.packedGroup 6 0xb04244851c9ca7102c2038a9a9ca3042421e4e4f8a46089c24184c6850b148c14243ff8996131c1ff837e9c67090c7194e4d85760c5c1844e4b85760c5c1834e4981ee0b2a723c2a50b39391626b82aa87ab102c03e83d49aa7354c68c8c36970b01f45c24e4380660242720c5770bbd38fe0de81889c7b0da42504a8f8896117c5474e3b824e2f7271cc5231c6f123c28e4e3583ba0c1a14bc30d06120a5c12c4e33861e0c2a6dac1bf1b6938c628c83068b7b113c59142cd98be16f41668e25093538be211843519920cbc716c03b06e538ae1a085851bb210ea714c48903f6128a713c48903fe128a712c3411c4703b421d4e2181da332270fc4231c3b00f401c843a9c37112c5754db39b6609622a5c54b0a49384614f8e109b6712246d94e09844e382270cc5150a3213122cbc5970bb937fe0f88c70994f12a4251836d194d31be1878c6e9baf375c57e495f8896257a6e9c1bf064d06a66ff83b302da35fc23885170a36311c18484a7052e0f7c1b682590336374c00881a89c2f148c1794e1583d2128a709c44508b62a2a702c5231c0911b6236851c9ba702140cd8dd3033938460db83269c1f11144b64285844e0a12706c0350131382e0f882c89a6f0cec69b4dbb83e20d2c6dd82ce9c13148c6b34e07806a024a435c44b10d534c669885c69c0b089c2654e0383d20b22700c241190e0a0a6ffc42b02e611c26fec34b1bf137ee26985249bf303dc6fbc2cb1b7736ec2c54df5866a0fdc1e34d9d865e36726f9c44510ed37c618381af02ed37be0c585670b3537b605283ca9bd706fc0dd87f6963b2d042258b1c9bd305a40ce4de787960fc41f34d959b2a216a3bfc1bf0efd31f603b8435086e0cbc63e4de586d61d826f1c0db0231378622f844f164d377e1c786e49bbb03b46c94ddb888a115c5914dd981da0b2a20cc419017137160098dc49baf112c5734dd589ba14920e3c1c70171374e0e4811e9b8b02c41e54dad862e148429d45b7886216dc2e2433d867a37120f2c1e51b59374622b845b1541373e22b8dcd888a2c9a6e5c35f1a4d372617881ad01c205da6e3c0d1083d161e2c382ca9b8b0cbc2504dc389ba142a6e0c35f1b3536fe07b8dbd837e063a6ddc5b708612a0e225845f150536e607b81bf0b3b0b2c2ce83269b6f35e40c74db5864e20de41b85248bdf17bc0ad4db383ae129a6d8c0af004136be1af84a69b5b075c2514dab807a0f9a6d4c36107cd369e1b68da58426129a6d1c8a301ee2c526d0c1a50171367e1b683e69b3b081c253465f871e197a6cdc207095136662888d97840e128a6cac1bd0f75318663082ce8dbf0e3c36f4d93837e06226c8c1bf14f9115622a845708822a423eac44b0fa9363e15782829b1b115c22089769b171344301455381b2154a642c3ff19092ab62698aac9b13134424c407f817601fa62ec2b5060d11a60d8846889cb139462e4c43852a310a6c1cd7b1b0602526c3c035042d0f261e483c708460cbc21d4d8587920f1c00f833b195609726c1c0090016096405b83c69b0305b42394d7f82da35f6238851b061935ee05180a504b2007c1e34d7998c20b2a6bbc1f104dd35d607682ce9ae717842924d7182da358a6b7c06d00d207c46b6c26f1ad715e46b4cc5f0591359e15d82ee9acb0ad418445ef826617bc0ae4b6d8192025a557c4dd09ae28822ffc4dd09ae2db22fdc6190bf611142ff4aab89be13642718b70873f120c262439b87360e541cf4aa996220d2c5704aa789a2137c26e8aae850f2aac5548aa68437074c143821a990f030c643414d805a03640a6811a9ac7108c2384d618362048a2d2c48f004107760ee85a49abf12441dc84e88347093c13d40d580d603540d18558888f111c226845316091bce38986fb08961bca389c457088a1c4a5ecc4d317af330c292421d896608725eac19301252f4e057809f05611b9e1528326899b08c425143978a2e10ea1c6c36919ae10ea1c5c38d17a60e2c5ec439197aa0e5c5eb438d87220e321c9c3890dcd0e3e266804f00920e3c1c98d5f17a90e4e1c9839517b1357e027839e9ab701346ad4d4b809a01246a642ab85560b2a6a2c16d1a891b9e1a286e7068e1c025e8c5211a950e7e1ce839f185513361c484cc871b0e345e84d5d8906128a6adc04904751336058809f083d13262668511099135661dd84e89aaf023c1f34d558b0a0b226a9c1f10939188e36680f70c45180e66584988bef180c2fb84490bf935460a08bc29a9f05b40cc4d4d853e08ea6a5c04d00960c5c15d82f49a93120c2654d478a2e146c0f34d4585760c22144c8790896222a10ec2890439350e01580c300c9350624584f09a7f13f424584c49a7b0f7c69dc32f078934e606781cc9a6f0cf428e413581ca04d269ac36f1a6700e42534cc39986177a2e7c3ab0b9e0eba698c58d059934be1a384e1092d34ae6958d2d8b661262695c589059906a60d48cee9a530eec1f24d2789061282692c3d10b621712666c4a3094200f46664d238572040c16e4d21811e09fa68fc35506ce008268ec0370131346e03b80750be134662de85d29997332c2e34d178b0a0b3268ac07100ea08441404d1384060b7a5fcc363075511e623c848097ef01dc039847297b70d2c24b418397f22fdc0c18bda9a2313746204d0f9a161a7a686c1f11881342e03b80731a0d)) (q (ReplayFast.packedGroup 6 0x327c2924edb80e201dc1f24ed985e208ac17a43ff82560bca061c523044e0ffa04ac0c301293b5e243835b09413b5628c851105e13b4e10f81e68da3114c23286d09d5f0dbc7574ed19cca04246844ecf834a05f2678c19f0336036c6784ecd804205a47394ec7833e066c07f8ec69d970acc6754ec986b6109421d4ec780e60082762c07300ea0c3275fc0771d7d36760b58d9c835b06b40974ec3807a1282760c2b505b104b60d680e102593afe1978020834f0cec1e2416382c606640d380ea98a710ac0b58c531d7b094423a4c5388de11c41e3816b18a5059e0b384709d77101c1ec4a8b8a463ac428e47c38f862a2a75cc2f31d6f039428e4eb581fe0082759c2b705720082757c35b1d5d3ac615e82bf00413abe08a8ead9a460b7415b80209d57045416f4ea99872008408084369d4f023c1f14ea5820e0b7a751c0dd01be14720e4c0a5016a073a0e3c1c9038d3a862428d969b3b10ac2384d7d890a093c2758d9d02da35f429c830a9b3b3a846ce4a7f881e394c53f4ea1849e023c10382809d3f14d428e4d9d849e121427784eb07f636741e24d2b82ca0c2a3d9c7b3088a1ecc22e87b495d707c469547dd9d3e1f723d9ca4508a61eca3f3c4650fcd1f7657584530fb93a7e222845d0fcd37460f88d10950f3744543844f15d535a6519844f148909ae6b4857904d53a7626984dd13253a6e1c7863c9d3305b423a4e97923e07c44ca4383865a0e0a74ac4d516f53a4e6e682d69d1f0d045ec4cff89be143a2bfc57f04e1184618d8165061107763fb8453164506a60ee81a90c222d723a0c44b165d1cfe22584630fc9077667f851b05820b0c15a8611130e2da448881f1059216342f481dd0e821cfc29284e1086e10d47478aa08c2333fc16182c10a36077421b84350212044c7498a8f08c60d4c30786111ccd3a4e3b5876710160084230835315613a462df8d2e9d1f044c1a980208b4b12342d24e8d9c720082745c16d0611397661c8e3586ae10ea474c44b08ae23a267fc1dd1c6a33fc58e4e3583ba33fc5ab4d71862e14846b34cff82da0c242118d710a6e33fa3f0c44b08c61f826e6c1f904120082265c523044e12341be84ca83bb07740d48b5d1b9a06a40ee8457161137360ee81a916e935ee26e8d00876705b457b41dd83ba2c046e68b6883bb35ec22b8b571c6a07740b68997124239740f885eb07660b2271acd7b08ae29ea6bdce1b16250ece1878589061615ec121826a83bb07741d98b408fc7117422287e299df0d2c56643b38766077422b8b5687672bdc0eec2b502da311c16e8107061a35940ee85311af507760b682b5188e0a5c008830d03ba359418d83b319de02140cd80cb019e08ea6b3c2bb1c6a359a744c08b033d3a1e0f88d8a9d0b0a947364e838b361b9a740c2a50bd539a66a1823a99ff33fc14b457f8afe171a731c105011606726c2cce10ba1157e2af850e9b070a9461b8e81064510661ae8e50876711ec1d98472882f105c20c4d0782da341a681c199033600cc08f41a99a0606a26bdc4731b0a360c6bd80b51cc5340e681816d056a39a2740c54d0b3d39fe67e80d3016e0ac266fc2fd19bd39f672a8e7b806e067273ccd1f09413856152850a9c27007c7094c63851a0c1a37dce15186506a663181a90df639d6589844116751bee0d48b6884a30fe41e341a998c606a422b8e1a83533734681816d18c606a422a82510df62b9422387d71cf639e429881051ce60d5473a4e7b82da11c428d8e689cf339540ce8035006e129a681cb571682115c6814e7783ae3962560c44515812ad62258ab49cdb070c1934e5583320674062809486e3002400f83709b3f00c411d4d33841a12a2681cc6315ed3406152854a95130d6425347c588ae116c22e87c4950b022c6cf4a838016022c1b68de684a3146424482968353318c128816d035214c4184830b0a361464161807508ea3404045836d1a6606720d4c1a91b010946631825106b20d7c1b68a83015701c403b809d0156340a541c6df1cda07947338e6d060e14ac7094455950a11545418a889c27006c2168e549b8b399c1834db3950a11543e187df088e2bba542ca851c2639da542cae5160a113c5424c7381a231ca128cc631b6639d412880491cea372c2e74db398c636cc6e24e77954a110c5954db3813e36ca6e2ce7504a3379c6e28071011614542958251060d37166f38e7700e2022c72a8e6c95132bbc2248a889b6702c46e2841f07c109466d980af04a239b273bc5170a3610b42538169188d39d624384a09cd30a5c0f2830c929b112c4a647998f321e6c229896c8f33118c2258798875310741d44e5792a2138c4c44c6398c639a42118d7102da11ec72b84749ce70c2418580751ccd39c60398075061539be3fa844d16411f0e231844b08be1f0a684c09d014e073c6844e6d9cce00840b48296951739ac2298465151539ae3e2844f0fc539a6631836316822a3c5ab4e6785820b0c0104e6580e601c40ce4db18392067c061815498c736c42118d0b1ae205b423e843b08ea040408481131a0214c4631830b0146360c731c1cf033539862078c369b632d5c7288db10896118c3f34e5f8332067406281ce9cbb2df415289209bcf379c1f24e5b854a0c8a72cc28d04b136c66698b409a0305b41db85290a6234046d88c629caf0da419783c69cab) (q (ReplayFast.packedGroup 6 0x24405180c908420962395ce5d00411c561f083e50e17032404842678a321444177426584ca306c1338c0c84cb09a41328c0a8dff0a4c1584287850e2ab45538ab28deb01c40458ecc8dc30ed464446d1856a0b72364c44b08ae2912361c485094d1aae299851c8cff0c2412f44bd897a130c28e467b87d20a2c2ad41e383c6097a33cc48b09ce131a216c04d05da14742c080e5187210b2327c0e31d6d165e2c08cec897329b422b8a4a830737ec2cb84b8817702ec0c14631978e050c5fe461594a6218407b894a8c17182c30a881701ea203a30ac0f101e622aa305c7890ee603dc3c24129825203aa2fdc1711ac917d618681af060d05d60738174847f07ec64a4179845208ea0aec1151cc9029e0ae817902a9014e113823e8033041c7324015802a331400c8053015202743058d1505621aac2718f1f0dc2018c17e8cb8802b029c00a80050bf6048468585f48bf700640538109023f17ec02940a7823e029c04e8e65039917ee2fd844508ae1c522fdc6f508961bfa08fc11f0beb1cb4395411f80a617d408f876509ba1d322facf1f0eca3c7c02984d70eb23c7c685807100e6065c054809d090617d433d870b01ee365c32786c305620a945c845f59e3e18c200cc019198a17d434f40198bf63c7c00c867a8bf717ec305ccc50d9117ee00c80530cfe137433c411f9a36014c08f875309ae1d2a08fc11f00a517d60298cc51a161a5c22e85f48bf301c403a8d048033014c2fc80190bf517e6029861509c613741638015000a342408c85f90c16114c38d45f9996e1b442fc472186d23b6a30ac0530e421852395c0530e561cc2396cf1f0e591c8622987208e57137439546c980a61a9426e86aa823f134c26e875c8033114c22e86f4801b342c006807100320054002801702363b1c08f468380e201d4140405380a63314358427d80ee01d46a040538d621b243b8868300e201d4799827d00a60a9413f865884fb003400c800500e60c3c73940538d0601c403a85eb03d209f479680529e671b24054809d00e201d414f82b11ce20c3c2f581e905013cc603e83d89e5f02ac1af8eda9e5b3c7c3b54c7580ea01cc63a4f2b80ee01d42774cc580ea01cc6624d738a3e122c6b94f2984063a921cbc369072e32ca71bc51f1c6d3c9e00e8429183f11d460f846e9e4b00840b98e729e470d5c1db83e49e43121400e824f0586325c2f6830d07f605cc1e24f1f80ea01dc2f64da586de369278ec24f03463bde14080c701253a7624481ff1965332e101827a931f137c77b455581de0b2a03fc55500fd26361da84e8900f134c40347f99d3a263426b898e893b332c24e46018c021fe23edcaff08c61f6a78dc79f03e2201278cc45708ba1fe278bc87501ea20ea78acb0d162a13445884f1189a22012583c4d709ba2c1a587cb0b09a62c3a3fbc45710e51e8e22e87e48f37031c0cf4607891613aa302c48b09f613aa300c7fb09f612ac30387f70ffa3c443ff86010f1a3ba43d5460189ba18043028d0d0f360bdc3d187b9054a14942f285e90a9a16843738c370a160c8c0d080c107d20c4427c42f5857639340d682f49e233c443ff4f139d460082788cf110f361fec27d848b09d6181c3fb87fd09ba1ee412185250bbe15dc3d5824f18aa1e340f48c329e231fec27d848b09d6181c3fb87fd09ba34343c6824f0f553c3e1138e6b89f6122c28f84c69ac311d46b0846e9b03092c1864d7389f613122d1c0090b45320e01980988f8b07a462046078c0e120c25083690fae372c3e287fe8c0f120c641851f0ff613ec2628c890c0e2b7a641ce6b0ffd181e24186070db2128476f836706aa10ac28e8e670f5530261b4843497c30eec6c0446d847208ec03182fe8023007c00b80110012371204ac4dd112900ae0158094830b00ec21a418188da0c3205dc0bb030a060206fc0db01be11c21f9c2f7190502ee0c3818080ab02ec02a409b8342030404d438587e60e125efc347092d06065f0818117bd06160c28c089aa335cc28740538eae19640f88682804b00940294149829235425e0c14902822f02786c1e304ad2fd60d7830301d104fe09f8bf49e1701f43ca4c11800e304260fc1b102e9304600e837285c730441718c1e835b03840d640cb8196073a784cb5b160e115c5b8438787ee0cd41c34f07865e0942782c043008a0ba225cc4d309713c0e1dd84749e03043c16f4eff8a32128a77dc2fd1df53bf6759802101f60b6277dc20b1c52311425182db066600ec07d80209df30fe41e24ef788120d1c77ac5091a33346424b4ef3844e148c24584c69de330e421a4eef878611ba6f9cdf310d93bb601e8ebe9dd7012c73980e10041308625984af184115c612982470351153e0d2807301a215c2020c0410a9d0a5603a829501713b9e27d8ee697a3121427546ad97a21ab2774c48b192d323628d8308843b1454289816d191a32aa0e9c3ed03a608726e1c34108020e9a5e4c41d07591d1626e8d731b8504ee255804900261bcc1b185ce827304ec09c8bc88db31d14058809f009e01241c786d90de60eb41d5835d08393b9e027804d09913b9664b824f1c613b8e1b18cd29dc30d8c69345738de61c4422087448437074c2b9821a86f7023c1f2421d89660dec10e4561840e357227cc09b0ac213e276fc4a11c52347a6b9cd730ba53b76123830a993f) (ReplayFast.packedGroup 6 0x3c056838f0dc6013c02682fd0cbe07440f485d509ae048609086dc83a302b41c7800f05fa197c0e882ab01da332436a41d1871e1b8c026804909ae08ec36786dc801f003c0f486cd015a0bf40e8846d0e021c44332870d09ba1752236c04f00920eac1ae809f01622f220e8c0ad05fa07a40e8804f00922fe20e8c04f009a1c3438886650baa135c38281218a3e3522007c0ad009a012c024800f00061a4c0e8846d05fa08ec5e98d9b06c604840aa446d83a21a4c36680ad0d6e0bf4264870d0c4e1c0438884dd0bfa11b2264c0ad05fa012c024815501da132433586810eaa0b2c2c485b3092e1ccc33ac34119a519ae29285df0b7e16141658675092e0d04669866a899303b4027804d009208ec1d6829f080213243a7876d09a61d6c77387628993013c02686f3059616242a6850d09e6132437b875509ae1d2237bc4dd09a21d7a379c68109ba19d20e8c69303a11b3e2b08bd288db1c4435b804d0a4a17a42d08327053e11b2349c6930d9a1c446a087328d27352c36680b1013e013c02486f305c61b3c332870d0d26149426e84d70e02158438246938d6e177c2f485850b420b2c19380ed036e1a4c6a786f68de72f4c6ad46cf88322f22362c08f05051a2626b804f00922f646e18d508bfb06fc36c45879dce1d9a171c2fd015b1b1405686170db2112c2fe40ad85c61bcc056809f00960124794815b02120732171c6cd009601243888f2902b6043c0db86810e461ab43448587061e0b8a2c3c0ed0b0e1ada366c7130d9915ce2b987228d9b1c8c22086d88d8b04dc056809f039e012c0248148887f045421d851b05b10e4e36785f685c72e54027804d087e0b8a1a2c34507261b3235bc6b71e7a1b127a0c36319013cfe6ac851719593cf622586d89e77134424b4f398a363b2c79bc255061939ee01d8e7a9e6b093c658830b0a3214bc64b4f33884630ea796c47b1ac53ca6024804b02b13c9e27484ef05323c3278cccc914193c5e6288cae9e2723a447d844511d9368651884df13c510b60398da085db0bb477a842c88cf119c1fc81a682fb0c1c0be4147987210ea0a1c147028538661be8e188677265c21c42f980ee0cec17c4ef58a3a3b2e215842900410cee19d8eca9dbf1d941fd8c969da72bb45b58b3d08822c52763c493049a13aa75cc24f04fd3ade0b98301885603aa0bac1af060205d274ac4910926265a746c049005a3c4a0cbc0f9032d1f2e3e18aa5089a1f2a630cc61031d39e61278bd09cdf0bdc6364e5d8a3610942138dcd19392a463e187eb152211845954bdf87f634ea26ac4d517bd394e12684931da538e612681e69b23302428b8cb28b3316641924d318816143a635c35f1901314e1d88c1a98530d7c361499b87f60f1241ec4ff19111e5e492883d01ee266a0efc1f7040a008207ac1df097a089c16240f381e603d43cb40f381e203cc49a4bff97fe3c5c07980f112d12ffe3ef878301ee1e7a5fdcbd9142d1e965fd813917fd1dd64c18833037e252207ac7a5109203d43ba47a581ee03c43d2488f92e6214407b89fa8ff706fc64f477f8efe29bc44781bb0ff51e063fe87bf037e1e025eacb6b1b22228a14ecc3504520a745e84bcf94fe2ed24cbc0fd021a00821dbc3b71e4d06ae0d581ce8fc3006c3f046ff81a634c214ac0d30dfd015617e8f288047008c02a41a5809a0a520c8c1910349035615f8eb88087010c06a47e1800e314a3dec7e11cdd154e003855287330af471c40c5818a2f521cac03918d5047608c811d0076334a1c8c037065e0f7c1b9438b87220e541c543918f7a0e641c847bd98520e745e7477f8efe06f40e1885c8eff1dfc3de4987854613dc285497392e6265c22589869b930a7c200850e9b5b0ebc2ed83ac9a83108c64d4d3d86a610d2699c5211c9a0aec18b8dc899e733cc292429b853630d41834d3187ea107a17cc2f91dfa042c6364d05877633b627784ed0a2e14b42374cb988fa11cc23781af0a2614ea074c47308de03a428985171b5a14ec18f84f0983713ec6444c0d82da3952605c0e305892ff61dd8d610856046c01d80331a51033e06781ce97e709540f34beb9a62362214dc29b045116662cc82e488f313cc28384790a752f960f88ce084cf099c26346cf88a61b3a5e3c519057e0af473c4bc388460eec6b0843a8e5b12143a686c31a52075c01a82770e592ef61af84a886e3006c00f8371194e0dd207fc11101fe16925c8c19b006606625b7c039006a0672577c2b31d963a32572c73d0422129a0bbc0db02ed069606d81a502ed024e019809294ff29fc7298ace955713bc14083fb1a790a1e1438aab15ca138426d8b6e95cb2aac5bb849515563a5212ec01f04ae097414c8d5e955b0bf4752457f8afe1262553c24f0501291620585088f0b04443c247e39dbe38a439e8d1f1a651f6e75982dc8faf0dac21d42db85660be408582da8fab0abc11d478984060fca3c2c20f0da1111e00e800b0231051e223814708ba118c57244599e321f6a132c26517d62f941318be8828f111c595844708b22bba0a1c7850ffe1f7c22087ea827b04f45f98147178504f60a1813d17791e163c287e30fad1e1622b87d48c63134477a4149829218c23b8c2551a3e32023b2c24f09dd1d7669483570eb3008424982550e991d4e08b8e1f0da11d361dd84ee8e63083c08b82dc8e5b)))) (q (q (ReplayFast.packedGroup 6 0x3b4a3a4c10300410b6e22984450fb10a4e291822705f60ffc16d874885230d4c3ae42678a460a44149826687ff0afc1ff4bf9862e3512180c16b06010e66211839908760d941ae835300421ccc24587e09793387c2b74bc78202051a3eac0610fa92ece5d98bc916be135c5ad8bc705f607725fac1cb17412f265e48be188962cc254ac521062e2a546994bc989ae2f245e9c44b16592f265e482fb1e1e118c4004bc997662f1e18b8e0897832d7c26b8b5a97672ecc51142db84120b6a5d9ca251e1e2aba5d5c0db02352e06367812095df0ee438a4ae5859625ca558c3c309d11d7e0ae875e932f04540ae8996955b023c0cd49978ebe10da3c2c785011e265a551c0f7055513fe27e84ff01712a8627e8d3f07ee3222267c4cf19112a7e0d68d64953706fc54cc07d17052a5e14f81a281bf037c08e4a9585c6359a549c2ad055e02e2548c0a318952a3628f84fb0a75265e6648437084e04be097819c8f0b332421b843d084e10941b98997006e04ba395ce2f1a0d07f6047819d02d239943c286d103fa1caa1e4c16d1a0e3cb479a83c895170eec6834a35822a3b024f1cdc91aad277616482cb03d203b43ed47c98f92118c55149979cf60dca3f1c3bb18351f6e6718e110d891f2e54f844b15191dc608a8e6e8933031c04b42ed83d21262001c00305d91db60018f38828f000c0a3442d800610b23b3c0031de91d8e0018eca85f3000c17c433b80060cea1cac00307291d7e0018e5c83bf000c0ef475d8006265a3adc0030ee11d660018bc68eab000c3ed474f80062b921b8c00306e1169600185a481ff000c07f474980062bba37ac0030de9165e00185968e7b000c776472b80061caa399c00315151c8e0018f248e3f000c39e471780063bc2389c0031b89153e001854e8e23000c77d470d80063bf2382c0030fc51c060018ecc838f000c0e346f780063afa379c0031d511bb60018eb28dcb000c75746e380063ab236fc0031d61105e00184168dbb000c6e646db8006399a36cc0031ce51b5e0018ca68dab000c63e46d38006347a1a4c003069102e600180b88043000c01046cf800630e2366c1e90c1d1ade0df86e68d5b0ad417e8cdc8d270d1464b4689849e3412267cc51099d1a06001808f19c6355c1bd854f033919ae0f48aac8ccb023c140465f9ae6195656f8c1a8c9f093c71887648c7b000c0b68d07078639ca313c36f1a6a10ea311c0030eba0dac694461781323474019843a8c27026468e80350d85183e17e8c548c1b1bb45ed45398a720c0c7814539877614e427645fd995a2f8428b85fc8c13361470a45fd87761d345fa847280b3016422a41d180063b2c777802080b301640e88cc88bef000c1b98f0302e61d622f9c3450a3907460e8838e868b000c63f41d180b2108c1a285f308ea000c02c8d0b068a3a540e884230be617dc28e830519d917de02c85f30a5232822f9c00300b2342c74a810d084607441dd83c3132e399c12a851d060e14d45e88e2e868b0d14558458781f60e4a2b9c4fb1dd111b63c2813a8727000c74942e3800607e46e684911de9027e0e685ee80b32a6c54e8573176e161c54b839305c62a4c51a8a990dae1b4c0e8805911ba093c64b8ec71cf213b47258519152a0e0414d8bd9013e310202ccbb70a4a17a42d085e50a9a0a9461b86e708da2ecc20981a1038608dc33d80591701161e2b982e3146a2a640e88e6b1dd22374152822f176515ce1718a99153a135c26e8a97152a3c5c6b944c983e23612171ca99153613ec27982e307262a7204fcbbb013e2eaa236c4d71a010eae27d8d7318a232221c9c5250bca153451a8a9903a233cc70a829f11ba093c0d18ccb03d217544a7438f8f962a421a2ca8f15410b8e54e8a9709ae2a6a0e9c127172507464f189dd0896278209dc0031afe32ac1258eca825f3b3c0cf412186ae10d2058c00302223ad2057c64f025d02b62798cf2813f0cac0e9404f83d23552009c1150025012e02582dc809b01f4138404b8a3610da024c1e91929004e64e851b0875003e1018c9c8007004c0078ee70e3e000c229860e8027161c007c00f0ebe000c30684630db1003e009800f00061adc30b87550092012c0e186d88093012402780ad071e1b941d6840107560d042558003009a027c11d82030d5a0bfa04fc29f0eda1bdc68c850e80970124057809f009a012c158823a80971d5432a8049009e0e3c37283ab06821adc0f4849b0b8e1684373876c8027003c027804900260eac1b185728027377c007c003015a0e3c007801309ae14942f485a1016217dc36d846d0462081c74d86b7009601241528bc10dcd02c635b800f0026135c29285e50a9a013c02483ad080230dc058813b08a61c5a058c0030c1217cc750860e8027000c1c7804f0092184c371874f07560d8c22e870c801f0e3c0278049001e3a3c1d586e2801f37ec2ef85bf009a01246c481e91a9a000c1c786890725000e05682fb071e003c372838f001e02c404f801300061b8c0e882e30cbe048436d837509ba343429282ab0c7a177c31185bf068a107c6ab43458db60d1424b412185c6003c32f838f0dc6013c026812109ae17540f4846d992a1b7a0e8c00f015a074417e865e83a30e3c00786e303a21b6c26e804d009231040f48d4d0d6e137415580ed0a4a17a42d0804b00920c9c0db815483a3) (q (ReplayFast.packedGroup 6 0x3a7463e8c088e231c441058efe964f0da465f49e3821e0bf46894801861a17d40bb47e783d2278a3eec4231d7a358a3e3c12b164e14942ef85bf0fba1f9c3e38c5b10020d8c5f04c5b98b6125a593c46308a62c9a3bcc77b08961de2676c1bd11a91d0e3a18c8b0c651df60dd877c99cb044c080871e8def355c37b8ea693c7278c3624ca99c16288a236c2b508da14c47454ca584162ef2147c28f0451321e17f8bb698b70d045f0ccd30fe1056e105815a891332cc3908489072d1df642f81c311211c363be8deb1b2a29b2372c51b0e1906b615a81ac857f39c415f4129858604a20fec11503f904ee5fb813a88db2fdc2364371802e0dc20adc6e502ba056a133c15d04cd0a466858290835703440d547e1803a1f823d1c4870f452aae2128e3484372aac2754045808a086a3adc0750eb50dc600483708c47342c31147239ce21c8a5d9ce711dd51d3e68a874e8e2739c4389477d90b61df40e1888a96cf256c37388a890d737cc22b886a90f721c4222887a8dcb05743724975810e363a1fcc08d04bf0a0c14082ad04bd0f1e28d82d312e9048e68083c7016a048c1fc4225844a0ab411c4b4f8a3e16946764b39841200ec16f47e7889e1f9a4d8c51b12eb38d4386473f8e921b7416f470d856e1d243eb86ec86930c6c18c8348842b0bf4376821483cf28a42698a24802708840f3400f801e004c69182b706ca2eca0eec73f03b90e4e28f8766842b1c3400d839282b70454009843b042a056a216c19d039210b213cc27919c9257e2d28ca6900f2cc42698b368b0f201c40141ad85fa161c7604095835a135c04a41e78496079a365c1e91ab90e36365838d13651b2e22b89b08bff321c365443396be134c5b141ad913a134c44c412b835a2ca4095843309ae17fc1b18cd3169d10ce594812b12be10cc0d6c12b165225d426e8ee10359257e1b18cd316a91eae4af87ab12c1257e22b895e9653373c4dace1b160126c622589b090fb112c43e47ab88ae383a219c43309a61eaa4bacb6708962ce23fec44b12e91eae5f08b5e8e83111459845cf9312115c4b341e183c210942e744cb86c6366a252caed09ba0cb221cc6cf07fe04640108353028d0ffe21b8d3d0eb90e3622289b4841f083c08586d0866311f4650432d9bb6375a179c5171aca1c7a0d7c2c31d6d05d60ba81af02460b62133c115087e0b641b283530dd908b6133820903f208b215fc6db1d15099e16b82df02221bb2116c0b10dda0b62100ca0108a61eaa0d6c74116b900ae5b6802a82df0da41c6415b84021b3a095c05909c604aa0acc46508be1ff2095c44f08be2ca2094c16f0251036622d8058800700541338521000603642428c811dae0dbc36f851d1c521b3a06cc267000604ac1b1801502b207ec10686cf0872099c0ac820d002a06b438f84870a32000c09581fb02b60d8c29080d90b9e08b411a82f2835b099c0958ca90005056e24184cb1949056613380030256055e1b184a882571f0c1338003002a04ac76b820d03f61b3c29086df02ad04ae13384a305f6000c6a2812b1daa0c5c508826700060bec2518d4502563b5418b84a906b60054714836f0dbe367c68f41578a3a127c21a40038a42099c00a8003090a32546408d971c5208340ab801d057e14743b3815901ca3b6418b8c5b17a217b428083c506be36ca0acc4850a42055c75182fb02560ffc116815882af121419840c5835a3b6202fc0a50561000e0a182fb0a42099c00a8003041a07ec02f82bf02560bc418b80c5093e1d9c50840c580be0074196845500c6173a02fc267094a1152001c26708aa2ef429080030a2e018c17d823d0446087c2528d8502563b5418b81e302b6017c6ad800702ae03ac06282809ab703e4049828082b7018c0ad44a5802a1c12001c06305f608f410f8d850446356c00a8d97094a14741b380030b021d8c6278c4902ad056e1208c4902b5017e157805f04810cb60a18dc904ce14841138d490906005417d80d5065937266ae82669b8b2f442f685010789370e01a8039033d0e560e3819e871b0e3425481010729367e07c83009b0b005428c82bf0da61292196cd67065a1282198cd670e7a165c19882bb1e4d35fe6ae8d679c5208340104489890e12243a443959dae005425085170a220e526b2c1010875356e03182fb0481353610583f29583115c5604a5786c639424f9c9f3089627da364c6c914ae11145244d4b9d4605626a2c0150952128c1b7871e99af0da466b8c088f470d6425046d789520d6436b41cd814a02d40e640c39a4e120c1ac80c285b70b6c3d18ae68f9f1df43e7807d0f1d00ae68e802b075d34fe26d80589a6b115c574429199920a446694d1f99923404669832f0eb934666b28ec102be3772682c3530de50fe66b183f91a03108c6b04ced8d9e1472653c4230a3905563ae8154994b1b3c3994c9d811a379a36ac1850da91d2608b874898ff31f421b843506ae1d7263ec4250d9e1d741b5843c98971d7421b4185830a10da1cac395087530e601e8d9e9793108c5e44bb386a600820bdc0db02f5099e5d984dd09a6099c219cb6308962cda133cbb309c201645d984dd0fd2148c00a822709960bec03183ff00a608f413381df18920ac405080d31872029c652843307291d861b287608fd31fa459484530ff91fa6231844b0fd130e65d987d989ba) (ReplayFast.packedGroup 6 0x1ddc3dd87a10f621edc26e840b00fa31042ef85e50bba330c6a881e903e607b42b385ab0a9a163c1a182a705421b441ea8a4505ce03b41f5804303191ede3df8dd50f750c9617e81cb056a0c94184812d0f6e2e8c0a08b968f6f1efc3dd84dd17710c9617e8a6f0f6e29bc1924a81845639aa537c5310bf9225e0e181bb11250a5e44b82590386224a0bbc297016605da520c345194d09663e0889710c102ce05982590be916de1a585b717b5123e1528b9e8027123c0094a378916131e2758c43098d175e1a9874887030e042eb84e890f7122c1108e388673034c19c8c630561154e2a9880c827f21ec3c14139827e04e45df483d80fa246a388c48b107a1c424f1c16d08520f0c23a4019803234223d2c5151e4d1bfe03b833504590d466a1839a8667007c00e833306a21a9c10186f70dfe1b1212ec22d092209743ee43ad875a1e9412049cb84a61f724e2cef704f526e65878b1491af146c15c88d6936b082467d48f3839a03446d6428f84820a3c11e46a789de1a9c27448d7983e01dc1e182148e9f30c43a7473f9a161fac39f4897837a06ec539458789ba161a43dc7ff037e1f022a9c9cb024e2cf20a4c1490f5d017e05b805e87170e2c02c41318aa604c2432c35715dd1fae00e87ea814302cc05082b08b9704b42e5830888ef11ec23b485d87863402428c5190fba1bb23f5c3c3183d1f761dc84ee883b135c5a343a5870e0cbc1df841d07491e961fa8cfc828b33d4032802d05bd04fe3d28145027d1f1e00e83748e9f2acc540840b154904e609c8bc48e2333dc2774461967201dc1978562871f11841c745638dda158a230c7c308c11b6603b83b904291b361df80b885d70bac54f46a78532095a335c4eb09da01dc1a245b580760dd223bc3bd08ed0cfe67c833e82370074005811a8b4b331415a876684e709cc73b438b86fe0e2a230c5a508c211243f545a58ffe114459545638e920b62203c40715c514f6068841c8a0f308c60984b1184d12a60938c071806141c60042f38e420da417940a5872e1c841b48ec91bce00d40a38e9d0122029406483cb0a7910c6232844f0fc90ece3db832588a62952146c4230fba0cbc23a426399d6169439941e38d8a199414681e284b70d046614027804e26e4013844b1389083e0f4826e820f1c841cb8cb301fa043438f4027804e041c3e3820f0d4e1c42107c027020e183c3e34027820e009c09589730a4a0aac2ef80ed0b0a16ac16481e904c6083c12d88511196286c6da82a51459083e1318a1b041e098c3538a11025614942ef858512e6041c15580ed059207a41cb8cbf0fc20dbc1924263804e041c4b9812b0a4a0aac07685df0b0a0b240f481a904c60ecc2188bbd150d10c609585250bbe16144b98865086221ea1d9c12b0a4a177c2c28973004e041c15580ed059207a40d48263072e0ecc4428acd086301f42548d1d17190ece4b9812b055603b408385250bbe161416481e9072e342c65f8ec906de1f740b983258e3e25cc09585250bbe161416481e90946041a131c91108ae23cc65b8a8e84b7235c537885d08ae293c1cb8a4100fa299c65f8cb706823aec51b41078766041c09585250bd216842ef8567004e1f1c218825b112e2d740df8325061e288c17e8d1884b7158c09585250bd216842ef8ce11196214450d81bf064e0bf41318ba1175a2a4412d4563825614942ef812b0d9a3382218c0270352288c3e383b3025614942ef866b19c10ece0138973076606a458e43b3825614942ef85851952232a083ca6f076629d408387c713ae043c09582118f8a1b42083c02711ae04ac6868972804f009c3e3810713c60842107c45713f5041e6a28027825610c429285e90b42177c2b389730baa07a415587c7041e009c5f0810701ee2c046348db5061e0a7c4fd828300f202340c5815f0612355c36c4107820e1f1c107802717c221ea218c7c7041e25cc083802717c204ac2da885c804f041c107874f12e604ac21885250bba163c78285e90b42177c2b385d50556009c0f4887b01de03dc3848b09160207bc6348db5061e0c4c14f89fb050601e4046818b02be1b6419485410ac605823a7c12b12e60aac0768cd91ab510c64b9812b10ba10c42dacaa3149d10c609582ab01da336451b844f14b5083e3e38d1513c62b14107821195ca27ea107c211025614942ef85b5041e1b4407680fb0e9e0d0421889b4958b34543e389e31aca2ae655c84451589359609585250bbe34543e389e30b7e1ab44fd8bdb144521964328e491571356e6f080589a2b041c58ec12b0a4a177c2c28973079221ac72489b494af32fc56643c9825614942ef858512e60b2c0768cc916390ece22b8a4e83fb03b405441078f8e04ac6ad85250bbe17a42c285a1020e0f244ee89731a2a07f4047819d0766295c65e8ae588ae286a52bc45716810ece1d989fa820f03b40838ae48793373c3e38d65136a042452b8a8f14360f245a04d65936a1f1c084812b0a4a177c2df8d851aca125a6c2ca2307922d226b2c3411ca1356e52d844b14dd345610882dd1a2a355e28c8a889a2b084468a82dd0eaa14646d347e786821f9a307c20b0c1d0e4e24183929a8b1ab43e34d3d8a6e11da0fec10f19b207f43c24ab5956a2ada68fc45f089e2c9233fc0a30cfd316e38f84a281530d0465f409d813a02a41584be18e42))) (q (ReplayFast.packedGroup 6 0xbf464a81cb078e342c056842d091e225c1d78ad9045e0c7e2a9831f124508be16a8c95050e040c08b8345001e0bf40e582d305420e941178bf30bad123e3ca87d30f062a6c3ff442d839628c421683af0f5d02b60e580ac875f225c5d243a583960e9414382a1046e0ce41d7447f801e2d5a219ccc9078d06be36881af0db910b651384d114550f1e17e8145801e05121d2cf1110110a861d284d114f20a8448f43a594ee0a8448d4099801e285204bce0d0932173404b80990476028c00482288667225c49082a115c6154c18fc8a300fa2f72150c897091d0696288852709d102b605688d882eb2b445a685b715f505163de8b44821711fc29d40ad90c2290c12c8a9880530d9465f400f80521e2410180270bf2003c27d80ad05ae344c0a28d5f0dca1bb40858142828b00a410180ad05ae146c3c48027001e306c28f85730bf239ac6b98aa10cbe1bfc70082af0aae11f4546817508e102b60148789004e003c27d8ec70916147c2fc8203015a357c735822f050602343aa80d79d460082056c0290f12009c0078c1b0a3e17e41018e6b1ae62a8432f83350097012c040c22f0505012e27d8ec70916147c02582d300661d9a025c4fb0c0e0b743aa851b0102069423e8a8d063e11c2007c0290f12080c05682d71a260adc007810f051e018c22a400f8052080c05682d7056e146428a8d13001e1e2401385f901ae012c147802d1d1a21444b283b906ae09d41f2404b815a012a06bc0290f12009c10189750bf2023c3628665154e02c6156824d01ae04440588d5f07720ccc1bd40d7885a067a056c2fd028600a43c48027001e17e41018d23078e0b743988345015a08bc71c8432815b00a40078789004e17e41e3873105fa080c1418ccb049a30d4734835d0e2d012e0148789040608e461a8cca801f00a40258203001e3aac7528142809700a43c480270406003c68982d70a3631542fc804b0216043c10a82a107863582025c0290f12009c101800f1a26131c157829f05ae0adc28c8515098a17e414781451d1a1fa40ee83a501ae02b4274400f80521e2401382030096003c15a86d119620654553400f80960bf4007814282cf11f40b343bf877e05ee28084e8801f00a426285f90406003c08a8784809700a43c480270406012c0bd81b59e3a00cc553417b85fa05ec0a140e9997203a20bdc0290f12009c17e81cb009617e41018117138a09343a4885d02f6348c1a282d30d9e1474124814f098e0abc29385290a5613a40da86cc8097063401482030095131e014878904060a0c2ff8cca898b00a43c4802704063252014c0291a9a00a41058459992a009a219c11717021d221f5c66b00ea0d145588020863b21743a442238a420c7411182ee876733144f1822c854f070c153433788460eec6b08cc88653342c52040c58a42393418b80c4864b315466282b3152909761a081bd88021082014c029000606f45db41e780320972014c1e70a3e009c27d848b0052131a0f3c027005206f40f342e793e60b6e222845714010a864fa84571419079e0f38bb6846b106c5e78a0c83cf2abc0f3421186822f5a0f9c4230a3e122c65382b705721cfa06bc4dd01ae161a0dec2f705fa06340138029037a0bf466983410fd2077426e8bd683db13740f341c1845230e20dec1dd0fd2137429285e90b420ecc50987a9118a3a14506418d85fa050a09cc51f09f628da014c2b50052337c09c818c8377124428f84fb066e13120c6ca35028504e6014899702721b4454081e9056a00a466f82db18e211620a0c21d02da1db428e413980520ad466f8115028500a60148c5503d204e463283248273072c09c8ba10f021df4173413998aa07a468881dc825b331408b88650e9100a617e80290fd1035e23184328087200c2318b5e80530ad4021830f06120c1c12a812d05fa04e426e821109ba0ad41878309060e09540af8cc501da036c0a181170e922d3c1a283290a4a31042ef85e50bd2330c2b3854d0b4200a40c681c10282118c40d88430c5618b443b888d03da38541888313024e13d406b8558831b06346c98778831b1e343bd87ed1c2a0634279807d1ab21f320a0c1bb031104e617e81dc825b0bf409681cb027226ac3df885f14e206f45c9812714b904e617e812d0282072c26e81f30da207a411a81390a6d07ce0af81410f66137466280ed0e9214942ef8cc30ace0d040f988d510b229840c683c300f201f41f28a3e83e707cc22587b483e738fc226885482830a843dd4043808605040f98c6518aa07a4192c32d1a222bb20f9c77703e62fd419283eb0ef91dde3868bf48283010c0a08c650d91050662a8ec1056a172c0f4853703962e540a08ba08a6f1efc3dd87b709ba30fa021c2fd008607cc19281dd07d61fa2192c537064a1fa229bc1cb10061c343c787cf054a2e0c24c8b9e83e7072c0f9853707d61df45d18a6f08c62d0a29bc1cb0e1a2e8c5378463167d0fae26e8463193e35ec153c1bb103507ce0e582a7064a1e040f987f2864b13746bd878d0ff61dca153c1cb0e1a1fbc0f9ca6f1745010e17e81cb064a010c0f982a105ce13741f582a717710fae23189a685cf118c53842a789ba149462085dd03d2163c17282190f660ad466287531a460d146538bf30a6e0742150c46314d907ce5348a6110ae298c26e81bd1749010e3df87b90f0e) (q (ReplayFast.packedGroup 6 0x34ea081c24d043503fe27d8bd0818b122c26740b1876a02e2057c253017102965b78e54813f140c28080b8813314b41f54093806a09e202fc05f0401020647b890308822452025c04b15ad01861dd8f0308e6145c2968d5880bf118c22587a680ab2c9c052404b88822b1a00cc89310ea110443f4013990204aa007c00f00be147c00682b5198a0bf435681ad19be26d4760801f091a06ec2d28176801f017c28f800d056a331400c800f01fe04440a281410ece07e400981a8801f017c28f8019001e050c00682b5198a017c3a9810312bd003e00c805f0a3e003415a800f0096046c627851d09162d5a025c00f00be003466282b50032045c0818b4f100209545ab401980be147c0068ec105d6006400686d1041207e4662805f0b4a12340d74019801a1b440078ec100be2a045ab400d80320acc0258cdf001e026402a800d00be1e241118c6d00c207e467b82f90be228ba030c2b300be089c0878e1680ab017c2118d0b0525012e00680190566017c1138e170a3e0bbc0d9800f0095006602f851f0132003402a8093003208b400f801d00161234214876702ce0204101809f03c6115470c837d044a14141d680610171024e02a805f0132003400780810406337468982b70572024c4da8a2f013f13ec1f540938396259463b802d029101564cb800f145e026400681f300bd012e057848b145d0036007800d0096020402a8a2e8097003c04082030095003617e805f001e003415b82d305a202c404985f9136228541db809f07f21bb2058c00d05a2003c040804b945e017c17b851f09f6346c303865f191219e41e083c300950206007809300bd003602f800f0162026400782fd0396017c04982dd001a28bc16e805f0a3e122c27d887b0c0e322428e87630cf200cc04040b1950228ba049c139145d017e049805f07e60ad40588cdf018902c6049805f07e6082417b8789056a148418b8e4d064a0384178405f8126003c058805f024611b45ab41238126017c05881a880bf02c4007805f022b2c4c59d844116d1017e00780b10126319c15a805f026204542e581cb10162cec4e4877f03a503ee04283e48163024c05882b519be08ba058c093056a017c07d80b104061ab45538cb10da202345d540b180be024c15a8cc502460bf40d689b50db20b5c00e80b1034a0b8a058c05f0126331409181ad1abe13cc15a82fd05ae07a400780b116a62d64535890f169a13443044123828603ee02f8093056a319c098811501f6093c3448800822b33143688aab0876109c36e40fb856a045c096871504aa0eec40040b18126183c0914093801e28bc049805f01f6015600c820300aa25d404786c50162199207dc05f012603ec0c681e681f7003c02f80930ee2057408a875f0fae2aac37189b10dba058c10a81330602285204bcd3707c9024e049805f01320edc04b800f029e03ec35886dc829f003c18f8cc90131024e04b80931e020cc2098c35d071d025e0a1805f001e025c1c7412380be082c2448ca51b6502ce1b684a6813f0eec5fe82dd0a360ae460f40938126082c04f40938126027e17e800f085a276204bc35d142a2f0c517409380be329417e84891b65017e02f8097056a337404981a90126025c02f8c551d82003c10580ed146a0ecc0ba4097801e28bc198809300be3aac08a843f04ce1d7c0ad81f90406082416c846105aa1e92049c09700be3b040918c5503f20ad466e8093016635c41048c4717561154031809e8127025c098805f18aa08240fc8cc502461d8c15a8cdd1d8211540a181ad01f612441e1832505c6024c0a78ce91a79053e02f80970286018c09885fb013f17bc479809e81270c3404983068247096402f80971d82319415a8cdd18aa0824081832503f233142b18131024614ac2988d371941048e62a82b519ba003c7068ec10b96053c09181cb03f2317472c833284b3017c04b82b518aa3b04104810303f233142b18131065207441a283c3029b14cc27441318262017c04b800f1d823154076820b02e904c6007805f012e0ad466e8c5504163194706814f039634cc0988123112e2e82087c14d0479025e04b8259021e0cc6007831f9416287c22089fe85bf2ccc586844116c1096612c805f012e026416f82d90412235a16ac51709220dcc21d42a189de13a42818cf6829f072c0a74097812e09660078a2e812f025c0a140ad9b8a0cbc2f64097812e0ae415b851b00be1cfc04c409780be337400782591906072c05688cd091e214c04b89f084b3017c16c423791ee2af403e887482eb2d640ba8b5309a22d3202fc05f05fa08be4cb814281270c0c29a84f080bf0bf402f822f04b20a8416a838f02860b4c39882fd0396003410182f7138a30d412587d50e92175c0498283046e0c7c6fa83bd07510c7e6508331063b11ec54942d5801e28bc150c22f04b20bf40e5800d05a6017c1018143036a1cc418e824d1389096623f822f00be080c00781b5142908be11782fd1992050a117c05f04061b4404c41238396236443089ad0246290a0a7c48f0f81048e52f825900fa38ea04bc8971531017e0c682f7012e003c17e843305a6053c09181cb015a10b42478897075e2b6418f828703960a8411b833900be36b2091c433022e040c16a8123198a316a091c00f045e10cc622835b02462d5a117c2f70866053c16a8097001e) (ReplayFast.packedGroup 6 0x58602380f38f8a00060ab800100f62b4c2258ac280f7003c0ab800101e6056c0ab800100f6000c0b080be81e7055c0008b2f02ae000403d80ef017e000c1558879106e2c8c22b8ae7037e03b459886e711fa33240d28a0e80f700040ab80f300f6056e2258b3e80f703cc0ab8001065a342c211815b02ea112c227807b1992061402c80fd08720b0471b8bc082eb0bfc3bb415b82ae00040ad8161865a3884155415b82ae000405f40f382ae00040798027164621e44b78457037e2b9c58c8157000221e450181a511fa01f47108db681e7055c00080ef94b2112c53640bf92de112c4c1407b8436285a012c2bb00550006007807b004a000407780bf00062f5c155834101da295a05fc0010006009407780bf00f606945eb82ab068203b465f822281df02fc012807b0002000c49f882912ae06fc41b8973034a2d9a05fc02500f60004001893313d22f5c0fe82aa80f7003c0128ab9004a0004001807b05760c5c64980bf01de03ca03dc0250002000c423807b01e7254c22b895681df343415580f711c102fe100882880f70aac07b89e48057324c63781a2804b003c01580250002000c5eb834100f60aac0768cbf017e22140788d3305f61fc205fc02b0002000c5eb834100f60aac0768cbf1a1a00940d28905089623e203dc9730002000c5eb802b004a069405f8675128a25e44bf88af054a01ea05fc8271062203c41c82a500af102c6a8402b817e00040018c4103de07d46868025062e0aec1558bd706960d1c1a1815b0056324c43880f101de1c1c384805718f100ae00182ab102e190c322860b01e200aa05fc0250002000c5eb834b128225cc415800312ce02fc03d8960817f0a7c15281a3115500ae0778056804b00ac0b0800100062f5c1a5834706860164079800317ae0d0415580ed197e31040f781f502ea03c407787a9141a1a6c34e8db505f6018c29f8b7f0aa202fc0124175855603b465f884c81e701640008003188207bc0fa800305561a4434a884901e203bc07980578a7e0bec031855100ae2dfa0b1c48b0e650586000800302c2000c5eb8341041105860b18bd6817b20d44c988b50d6e261203dc1bf0816157a015c001000624c430689cd00062f5c155834101da32fc4e84001804e000401584dd09c22b6c56a805908ae118c55d87d11cd608841488ace80570004007802b1a1a009c03d82ab01da2f5c1a080bd02c2115c6da829f02ea32fc11181a313d105d647081a313c905864338847102a068c14f874502ea152a05ec0ed10c62b2407b8cbf156d01ee51f845717ae0aac51c834101da32fc51e402b804e24fc4ab895b105206fc29289330bd2168419386e7053e068c4544001801e009c0ab800109ba134c2708059008e01ec05e802b08c605840d28a1303da1eb414884fb1d8d058648e87931cd60884148890c80571374015887c817b009c0ab84e100b21374023807b017a1fdc6fe89b911ea15cc4fe40bd80561fda03dc4dd112237f4581802b1226069450e402b84c200ac101404789ba01163fe89888003003c0138bd718820d041a6834b0686000429285e50bba15342c78f05008a343415581ef01da011c0c1807b02ee32fc40c81a5109901ee29285e90b42179c2dd85e50a9a177c2c285670aaa36d40df8c8b18d215142a1854106260c442a3856502c2062c03d80bd079e156c52283ef090105de40b884902ee21ca0c1cd0d0a4a177c2c2820b030632fc0d2890483072c0c43686fd11da15540d18541053e1d146a8854b081a0c4c33d4047808e060c65f89d1034a234a0c1ca51139a05dc46740479492274c0d288d4808b14942f485a1004e01140d78047030606fc193829f03460894669897f0dce22ba112c5cf0dce06b20c1c82f19a620aa023c96119a625e2022c94519a62502000cbd7068e31041a1834b069a0d040078027045a089415580ed000201140238d73071a32fc32a4047889626da022c9b3138632fc32f400181da07bc68680271bf6177c2f285e90ace170c2d0822f046a03bc6458c69008a060c25b804707da00042d4844b06f108d641f8cbf108108be45e89b3034a082a112c00f044a24b2116c92713460aac0768cbf13490896225892884473434471421f868e2f5a10dc44b1405085602c845f0b79082e5068cbf13ed03a623d83c101d106be0d7820999a624da101c1f1170908066868814835f06bc49a41f988461faa0f9c491077d079e214847683c712444e5412189221f7207ac4250241003600680f483a739941ca41d1801e15ba0ddcd0b073106d65fb81d0836714e42fe40f382fe03ca06fc0df199106be22b89570696330a0d6c8b108ae22aa0d2c24f1e3a00dc0da8007001632fc0c685191be232c20c6c7651dbe0f120bbca971a6105d618784f31dc9058e1a5893482b70d1c02c415782c6056c0ab8d5a82c71164290815b1e3e1b0c242836f06c60d6c36f851d194e1b3c05682550f860bec11a415d843e2fca0adc14308b2043c0acc2fb176d053e27484670a75052628b8ce5087505160038113025d05067838cd2826709543794131801e25ca096cdd91a9d048e47a8e491041046e0ac87c88223044422f894c822f093c10d407f877635643a6824d00421d8c23a8cad01ce1aaa028c07f00a100de78e8037154d04464b6844f12a1043e64a812a816f2f446578257016e))))) (q (q (q (ReplayFast.packedGroup 6 0x4b653c8a2b025a227c1d4828d16222d94007899505ba2de47248db90b160a7c2b68eb900f236f2146cb53001e26541d48a79025a227c51583ad1992334c0768b651af2364c0af8f3505190eb61d48a2b0d122de21d4c00f132a247c09683a905ba29e4096889f059616142cd83ad037e2d921d6ca790dce2dea1d4c91f14f20ea41528b7a8753003c4ca83a9025a227c48f8ae100fa2d4c5bc84230c2e2e1c5c4823104060eba1d4ca79025a227c5158b5316f20eec211847516ca057c0b981bf0c460c9c03c8dee825b0ea451583bd03522d4c4f1816d075a247c0968b7116f607c41db830f02460afc5548b6f1cf62e9a1d6ca2b077a0eb40d443bd94562de45a983b982da3cd2096cb7916f62d945158a791afa121448f82a5025a17b45e883b109e60ee4570840b0a1a17442ec85850b5616842e0832306820c3c2538c5d03d20b244ca43b9875a28aa096c243001e26545bd8a2b1afa247c53c8485077216242cf86e7036e04b45a943b98af61bea1dbc2c714f2247c74b8e80845b105c11686f68767012416443af992a2dc21d6c06116a50ea60078994874b1b9c4594399928e262415288b085af0b5c4c8438586da0e121cac1130d9d0e3e6578adf073d0e3618b8e4d1c962fe40b4836d070a095412581a886db0db43618a82870b1c7c5448700806f12146be824f0d86045c3a6803685eb35ac6194285850a0bd200cc86b00310e0e173831e8097012c55e437983b2302a1b2c51d03b6039c39e435383d20d321a1c03d06c60d0a1a6c00318810d265b7834383ae003c10b42f180c20eec1bd82f0867f32c428c876486731a242428e79049e369c09087130db632c42fa8c3b1d3d01fe1ac807e818b13ec0624333800e1f1a198c1c91b8d0ca65de8156864b36440ab4307872e055a180cf1b0f2903ae07585f285fb389c01082130dad0be628b8da50d9d01fe2428da700fd0bde1c3838507060f82178c4850d860eec15042ef890a38f2083c10702ad053e279814f05d712146ac42e38846121465381f90c4e1b7a16ecb1101ee227a15ec44715550ace15e82b285b3044c73d843a8053044c01442d7933213444ca42d58576324a169c0350e150b464c58d8d12d10ae6212825a856f1d3c5b5840715650ad615d831719250ace0fb8e52852711ec05c427995822ad201cc039042d057615d815c84cf0ac4624879a84bb0934104412f9a3e1f2a081c1091ca2350464d836506a6145c21386cf025e040a0a2c0890289096e1ab8d5f07720cfa12ccd050e2d095e36783fe84a7001c0b580f91ca908d61ba85b51d1108ce0458daa845b022c6d44051801e014426e822d0fd108be1dc8020845b125404d800f00a2138402c84190949044673d837480a3321c09b83cd004e026c24a8111011e0144116810908321e12116c09b045a1492028c2611d722a9c118823300a108b62f485a10bbe161436489dd0f55044604d822d08320164088844f08be343447d422d8a4a177c2c287ab1c163c4a112c42315160eec6f28f03195a05ac1a28d590a663c9a111c52f09d501465e6805117d901860b68060841336740da4201876a0fd41f041a782263a220c1c6cf0be505de6af84eb04aa00820b0c4ff016104160828e88816313ac2748571016104be0c6812f04ee13bc27583fb034d055604f8ee4824b060c380412382da18f40898e7b197d02f668688c08153027c4c6409b801e026c270805909ba02a4269802702c202f4091857316a1048e100812302c2009c04d80a909c2016405e84dd002a05dc27d86050a3e39ac6af8255154208640928901088a114c47a879318fa0ffa092ce0b0b06163c17282e9061e04945468c4d0fd22bb403181548403058404d84e100b202f426e897e8247058404d84e100b202f426e89be817b33543ec40a9813613740b080270152306c1dd8a128153134c26e8a2881370584013809b015202f429285d503d2021c0918201055603dc0768d0d17ae0d0421e88ea840317942a682008247058401380a9013617540f480870a4a177c2c282ab01da343424a86530246336448681fd9556108c65f87d70bed02f62928d0d0baa177c2f281e90b7e1534043882110320eec0578c1b06823cec40f40a98152026c0138161017a0aac07b80ed17ae0d0421e89f4817b2f5c1a08bc305cd02a6427844b1095026e054852502c2009c0fe80bd041225fc29285e90b4217942a683cd188207a404389450cda19a44578d7b1c2a30dc373831107d203040df809b0a921054227896a84370b0c0ef42098bca1534022820184b602be1dd84211a523b6c20080c90a1213cc79f8cb909da11ec05740bd83fa14942f485a10bca15340b08027104e20bc41c83bb0d12306c40780bd186e09745ec41fd804e058449b8bd7068224e45e18457126902a60fe8d0d004e05840548201188207a410488bb010f093c553808d010e048403886db0e2617d41a4809f076a13b2104c02702c234341558bd701da03dc1a08cbf0d1222e2100c161004e20443448840815326740fe82ab17ae03b4054879683fb009c0b08927125e24940fe88a50d1224aa0fec2a5104a36d449641ed853e068c0d7c1e90ba9062e553802b011a1b6a0c1c2550e2505de26984dd16a105d60f888c482c3003c0b0800103d2310426e82c90b1216cc24d83411da6334c58f844b1685) (q (ReplayFast.packedGroup 6 0x24121dec3bd0136009c0998293085e01442258abe877b112c1de442f9da200a21dec133008e0ef448084dd0a4a003c45682ab198603b41a08cbf11f10ef604d813305263b440288027049e0ee400f8b1f09ba102c6a8829f077a0962149c133004e014404d80470526230c34c842e8527112c105413382661374269829308ee11144fe447794120a4e013809b008e0a4c2228901077215cc58d4293804e026c02388f5077215cc57a4133804e026c023847717ae310441b834b03d20754149813311d10a4e62081e917ae0d2c013809b118227d434b848904bb09ec141825d0492020c23e829289130a7c02b89fc88ef014413c4133849e068c553802b0d060a7c06380890586152c20a830f1a5500a601489e302da04cc36d830c88db0d040ca425184a232fa023c0471a1a13747698477008e112c6868003013613743f48d41163d011e007804708d912061f083e7011608ba23fc6db0be511b623b800f08da112c416800f08ee118c1fc87ab0422394223bc00f01ae34346ff812b09ba13845b180591cd608843f48ed305222d0a236c17f0136000c6868bd7106e0d0400780d708ee334c2364477801e1eaa236c3510d6e251221ecc8b0c390a5e01d8e2d0bee0eec6b0424d90d2290c0df8ad6803f007c249824d052d0e9e01086db1b0107660ec8020845f01dc117429789d6266c277413f852e04fa1cac43d086a351c1ca41d983b2075c6f88c5687170e9c1c5446988d206146f1843688cf13cc27543c987922ca2048c0f500aa0da40868cd301210f2600783c888c311345b0445985fe2e52216c9b9160e3c52206c4dd02590a9e15387730f0e06fc3c642a7854e33b440944039e82009a111c16902420d14111871285ff003c17f43d3800614920e7cc5f0bc20b240e7852480bf017c3d7425f9dae1bca128c4231a0e32ac0b6825f065e094479a8e7c84bf32f412f43999e3e10b20aec49302b90d460228998868713f4370413380ea04ca188c38906a10036261800c860f090c619428d83d203b418341c581da3032091c4851e3e1d946be873d06723c8206bc9730416048c4c2857301ad048e09b8123131504de4c4820b026e254406b81c513060a344ab897301ae1a244bc428d88120d1c26a898f0b8a16fc27985b10ba225cc287824f053e13b475c83b100f20f4a0e2c0d71d4225ca0dec0d1067104de06b898b026e260c0de8dc112ad06f606b83cd051904de06b820b13162f646fd8c710682177c0f485bf026e255c0008bdb03aa39443cc4137810e25ca06bc98b12e6035c09b898306222614269898917b231c41cc834103d235444bc81bd000104de4b98311130a04dc4c4839909ae14942f2854d0a1613cc1758978826f035c41888b112ae055c706807d171a0c444c2812389ae262206bc98902fe0c444c288b10cde19c426b85250bca17a42a685a112e6035c4c189470416261c70a8d7b186e1b9c27a830f036e068406089791a9e07140b68e8b0246037409b8d0281af25cc2428979041601840ab867312f2082c4f1816d043a029462b8b6f01ad0c461a1898308b2251c0288957125a22c4255866f0ce226241cc84dd1af6354467983110626100c20684f888b33c3c4b9434392e6181422c810f0026395c1a182d088b325cc3028243116211640f481570fc625e222cc989128e30cc7208524887f13ec727443989f6357a0cac423197e34a45e181951e0510ce21080c91a5110b61e280368417286c216820b08663d0450b4433943e2874105800f127206ec21686a109ba026c0288d0d118e10be081805e84170b9c50f41bb943e000c21982e7085a03b421c842f141a082c0dd834106c62fec50c443981da003c49c884f01ee3c640ea4433801e0aac49c442d93c2287c2278a00883337643ed4417868e13845eb412794161ebc09389a0882b027c34944079966055a03dc3cd00f50fee1b1801281b734a42118cbf01b63c0a1fcc7990f3d0fd62118cb487e7009c5ab439d9d86128a011c2e1184a2f345f68c1d17520e7401143ef8fa63c2c3c143ed806600d436843cf81a20a321e5c207006d0f1e6148156878b12143b281ff04263c841e1802085e30bc4396411981a2097a048cde7012237b438a40db8066036c0ca8118877f145c24f843a85af1fe416b43bd811209fa08acb29022909ae0f48d8a83ab003c4b08b0504d623b458089f70ae62bfc0ea8afd006e07a458183b789ae1752135ca49029f053c5828027001e258458182a5076e09ac6e88afc876f13cc27d8cf309ae2bfa135c14f160a009c5e8824315e20bac0ab81e904d5053e582800313ee0aec5808521062e003c4b08b031a1a0a9457e84850a3a2bc40a78cf283ab2c0c58089f715e23a1c47682b5160a0ee404d402383aa008a1d4c3a917510ebe60b8c2f096630aa1d6cc19096230b21d4cc210a0d0dee00382c31962024205bcbdf016d0b463d582d085fb1b2c2ea42dd82561752146c20702ad097e03081a884bb0a0c13d808904b9073e0f4810e8187372c06141c9803a304465f83c481f3368c4cc40d181a22ab40398ce301b6081c36b40d19d4203443d1808f040e1a0c71382fd04be03e46f440d1811e3cbc0e480d10f460f2c1468a851c4e0bf43b1816b1b3a059c0ce8531019e073c06e867f1a410a360e480d107b6366a068cea701a23a9c1bd835f083d) (ReplayFast.packedGroup 6 0x40403f816309fe044a0b1c585059219b2089c07f098e04040b1818b090a084c0ff8113041214b42948bd1195e0fac13b846b1d4606720c5c0250b0a094c1e9803282c701fc0808585098e019c15a83c50065044e2638485094901fe03f81010b56131c129800109f212dc1c8407f80fe0404263808704c21a7203fc101098e094c03380370d86055c03f869c820315dc0078101001e044c26381e902c6191433381f1192a1c0a0b1c1e909e2003c08985ab0aee126c25b818b0c99044e0078113004a15dc1298163031619446ea864c83170464034806d04da19f40f8875082c715dc08041138aee131c1298485080e07a4007810184de161427e406f8592196a027c73b08961c62019c253052612c2012c00f006600942bb811900d201b431b826d0cf900ce01980250ace131c08c800f01ae013c21e406b898e013e1dc866c8067133c012c0250aee131c129806900da00cc02786391aee1a8c242820f080d013e0278033004a131c6aa81e900d61a8c1b486c280d70094019804f098e094c2df806700a20acc035834106d60d5c36781630e3a3cec354406b898e065434e404f8b0a0b2401980250d1e013c31c82530b56131c033806f00d207a40008425198e10d2027c577098e094c034806d1aee09bc35181e9090a101a019c5851c06013c019806b04a600942bb806900da055c000818b098e019c65f816d13c6044c08086db1e6e0082027c03300d6094c2d5857700de01a40368341009e055c0de8d7707ae19020dec5ab00de01a41eb86ee80671614701803282430ed410084e880670094263806b02420dac3618033077615dc034806d031500ce1b5857700d201b41f28033197e062e3948d770c91048603580250b0a15dc2638067059603b41cb81210d9e057408c825300d201b40288504824300942c28117859603b421b406b823217a42d08585098e019c127806b0242380c0c5406b898e1614129806b0772023e701800080d7046401285e90b4216142638d5503d200ac28d85190596045c7114025898e0f340e280250dd21a5434486f9004b0f340e285e90b42159c263825300d601a403681bd004a128c27f8729001e19b434e8c99049e01443148003011e2fa227fc1e9098e1a246aa84cf801e196a251c06b0ace131c03486eb001e198c64c868f07721892012c4c704a6009400083918dd60ee4347402584c21ca4263825302321a74012805084c3131c129806f00d20eec344800f0d46196c1c88051011e000c5f841bd838a06f424a84c704c21baa0dec0d1001e131c2428067037a12920e2c49b09e2133c251806b00d204642bb806d04da07a400785850ace083427f86630dd6326410782cf038a189227fc1fb041a01ac26384850ace019c034872f0cfa0eec3b18c990d4e3a6431944cf8aee0464034806d0c8a09b4387449b8aee01a403684cf0936133c129804709471904251806b0c92159c2638069193218e4030861a89e3325426344cf8aee0464034806d0a090f362bb8253023201a403683cd099e13c427f81570a0b1934136875089ff16142bb81e904de003c27ec2c90c6d13c61e684f903d213c227cc4c704a6055c000872907721a8a278c3cd0b0a003c16484c700ce19dc33683c50cb5134e1648666899f094c26783bc893719146bb849a899f16ac25b84c704a6000c24d8d0d0d2a0ad432244c78792094a262c06900da35b2261c3d304a512de037806919810e462b3806b00d20e42258c2c90ced083e31c857700d201b410744a58cb616142b3825300d601a430f82c9193207a420386948723326430f426f80d201b413741198722129434684b70c76094c001806b00d201b468686bf0962177c2b3857704de07a40ab86c1090a046225bc6c10d1a0ad425244b184a60f4c252c39104a6009c035806900da129431d8d6f0d7e12140e785690af209bc34681e902ae046620386b31932188408c86ba894b094c0138067094a1afc258868d06720e6435d44b19afa1a32252c253004e026c34683b90d75128e00786368937003c33342618d1e0e6437742538d8e1dbc129863500d201b424d865704da15f42b6826089371da439a876f00de01a424d856b0b5e1abc34486f1191e1d1a24dc6c704a618d4130cc8b0e8d094e39a86af04a62fe4345425384a6195c3b486af07721cd2129c6af04c206a412980610e69094e39a826103520b84033806b00de01b40b68b9d17322e6c1e084e70ae2095417f81c704a62e441f5448d870e0ea21eec3dd19a1105e658824f05860c2c18d84148723003c32e42938266016422f84950266009c14983bd013601447688425086a168c608839104150a4e246804702660a4c20b88de891b011c028848d0266236c22f88e4891b026c1de813300a2009c24a8ed1084a10d460885a30722123402c4391891e0e4439e8aa6891f093c327852f09d91236028844f13cd109628b84270846109400f818d028a00821dec29303aa04cc06c429388be0164099c133077a0a4c023848d088a233a246c027013611144e683b9148d12260078940877b0a4c099802700a2026c023844b08a6235435e81030f710a4e09980270136011c4688a550772273a099c09b004e04cc149842f008e0ef448284890526026c1de8027026610bc76880510206114c3f644898526026c1de8027026610bc58b4477808e))) (q (ReplayFast.packedGroup 6 0x35241be8d668047120c7028e4f0906148c1be84c101aa008c78f8d7e8047393c2608dcb014a349c1d1823d00a6024c1398022814b120c1d084a080af0a9c023870c8093240c59e8a0b1656012443f81bf0dce166c2c282c903d207c464a8b328093240c59e80491666003c4bb81f1164205b402b4049967a06a4481800f12ee2c840b6804900af0a942f58e3305e9007e00f805716b101ee03e8dbe80db23ac0238af280cf11dc59f40579426019c02b806d1b820162036c06700ae003c02c897f1696014400182b500d9019e02b800f00f62d2c033806a80f7015c02c8c6b16a9015e02b805900f6055c0f4800f12fe17541fd8af908ae2d0a03dc90d008e2d2a035c97f121a34345a5405780ae01ac15a8b5480d70a4c5a540578082055c0ff81e9001e009c09180130baa25fa020c2b50791007e020801f005601bc02c402b8082007c035802b167e283c03d8acb169215cc5a384d703da015a03dca0f1692021c2b981e9076e2d1a015c05900d61374099802b07920ad41558bd7068201ec22b89f480f703b434f8cd900f6109421d407b89ba03ca036ce4b048e092c72682bb062e39c4007806d1a660aac5eb834101da01ec0a38aab193901ee17d879c8057082c15a8b40803f01040358b5714d601ec0f48a151d422d3412785730346392c043812d053e0ab400f84d1045202942e385bf0b421744015850b0a32119a052c573025a13440438ad1049e1cdc79d8bdb06822bec1ca81a480f70b247508b4d0b1216cc6c4812d0ae62852036c61102d208b2020c06b00822a74535806d014a2d5c487807b17a103762428c8119b634ea052ca6b014a2d5c24285ed1902336c5ef40a5921e01ee1218b5700920bd2036c90f14d601b40358b4d03e2382c74385890b0a04b42bd859b18661b9c1218b450c0a06fc0d48888808301b403580411ba2016405284f300f6298c15280dd000633ca06ecdd114c6009c4de84fb083a02da03dc32903d203740138485190213ec66d80ad048601ea06ec52105760c5c76c8e4b09ca0a6428e8c9101ca1d6a052c0a50a4231d415d83171c96393406e83290e0a038476c40dd800637445318b3f054a20dc15586e71cda03b40df87ef11060bec2b88267175d02966e880a502b62c6205bc025054a374439385d50a960aac2928cf31aa207ac145831301da177c2f483e90aee168437381b7018215742ba824504da01e40c3819f110502960138329090a32bc5e881e919b62b7c1218d7300f7073c2ea857909ae30cc532404180d62374020890700f604ac26b801312120d7c28f84fb071d01ee0d783288083234c03680a50526009418b82bb0a42137446e85250bce16ec2f2854d05460aa40358c4103de07d40f48905016e24245ec83411216057403d830902d2037427a8479064206e40e180410f16018c17d8bca81bb291428488e30802120203dc025120a14942f385bb0bca170c2ef85850c8e01ac40c807b037e155422b8479069e0cac25a40b79e1e242a052c4dd106e0c9c1918025034213743238cf31aa20a2c1f480c10aba165418a82e1052501b650a806b13be01b44628dd1141d01fe64a8b5680db28541948a1103f6121464082a106be02da035c00f1302253c036894500d60a94457806f12f60a4c007807f12e501be103832880db003c09584dd09ae01b44bd897d1b96147c1c7406b801e25cc00789810a4a177c2bb894f1aa233cc279894500de25ec02388af00d62554028807f856a24da035c40b00d501be1948ea117a207a418388ae80db003c09584d709f625f2035c00f01ad01a60ab836d05e6101a033c00300a100d601a83dc809f36bc0ab40378f821fd40a1804f006e20142118c08809f202c0a1805f006e20141cc8795090a003c30c84230c4e203415280670db6329c710804e80cf3b244f18446809f017c00783f9043a04fc2ce4037801e0fe424a80370fa6013c3ef834b1bee03b45ff805f001e202c5fc816d07720bfc18080a51cfa303a027c037092a202c027805f085e1caa027c783006e1ffc00783f91016332406f846901da04746bc8dbd01ba0fbc658805e806f050c02f8423092a186466a8cd301ea06142fb880a8067257441d807d116d009612980250bbe0f4c01285df098e094c01980370a4a135c271871d009e019c2b9863f1e823c4a033c04f006e094c01285df0a4a135c38e84dd0066131c2b9864c809f00dc12980250bbe149426e804f04a6046401280370bbe003c034806d04da15e429284e3098e073c3308f4105a100de3438253004a177c01b871d1bf61494263800f1a7e1d440228ea1078e19440f484c4806f094c08c8025006616442638067001e15cc27d8e6b008a194410c82211ade0b943a8830f1aba0834657833d039e1c042b4874280671aa412980250bbe149426384dd09ae1a8c38e85610271009600784c7006607a4080806b154e00dc03f802504a6019c03780010772022400f85250ae60a1c12c842c80df021c263406b8cb6058c01981e900fe04040128585098e094c033869505961494076810f0d46014404d8425086d00ce03785850226058c2698033098e040412982c900d6026c33b848507323b5c0c6406b80d60402019c03300de058c0808585098e094c0338339013612c2019c06f02c6131c08085851afa00ca0b1c025098501be2c2806e8227) (q (ReplayFast.packedGroup 6 0xc400e82c3024a1844186829b063200f415880b1047608e428b806502a2054c0754073810a31cc0cd403d813e139c07d403181560d140bb8503006100ee1608f36806302ac1a28121014a107c240402d8712002c027802705ce002400280ab192a01b473d83750b920dc4197833303e6078c6af80a50452107c15883e3062208ec11c81c718f5002e002804f004e0024173806d0096003c62b8b6f042e002c016801d03e60d646e38480805b0014173800918ae013c036800f16de085c01384850156012c3808d670db60c6c2978ea30a3a04d40588db11cbd002e24280ab033606640428ea30152107c010835909010016004804f05ce01b4013804b001e002c0028c57005a121410680310073035400f403193c61b6c3b3402d80120b9c0058c57009e01b40078d87007232ec065400b809e0ef40ab832c80130224004800b041a055a005c2e702da032a004c08900160024173816502d205b4027806d004e012c01e836d005a00c41b08235012e00ec2b8831900e500ee0058361046a00ec018808b189202b41a181d3019b0bfc12040ad8012070204bc0270a0613ec6248178805b05b4013803d011600240b2803f1d12041401682ff015a025c27d828e815b33a4302828e812f009c1f283b502ca05b40854073812e13aa01ec08b02ca05a40b68073007a08cc6e183e518e6153c04f8571063202c404bc51902f90226173816502d201cc027802700960d1404b8089009e009c03982e702d205b402580cb1ace32042c0830501590226173816d009e009c04480cb809e0ef400f845b15e5025e0bb809f010a025a052c085045e08a41f18295019a08ea04bc16900e6088c12a8305012e0082044c07302d20d140ab84a704460d6412a83030e0101b60138067849e01b41408eb9055e0814033833f00ee105a033c24f00da0a041028eb9055e01cc033406d80e2020c044841700cf05a40b2841480b73c2421684d70e81013e0a3804f056a2fe4052806708ae01b201fc193032200fc02d80ca814b051c72582550ae239340b48c750576012c05281570b2e3202052c4851c96095472681690576184463a83170096003c1c68597024202e40428c73012e33c40828124809f051c0a780a501a212140898175009e03620bac14f028e0294068800f090a000c0f482a1077604ba089c9fd021e07541e985e50a9a000c4608e6118d6276a052c14f07a617942a68003001e05d405289fd022627e2052c003014905d6001845d02b2017a0a7c2db029d058e4f58a251a62232451282a513a9053e0a383d30bca15342ef85850006003c0ea89f50d2e27f449a89e5059234c40f4829f02ae09740524147829e0f3c0a3414f828e053c5fc816316922bdc0018cef17ad058e0a3814f1c96092c2b88e4d02d20aec3088c75045a056e02c80d588b603520a7ca23029e0f4c2f2854d0006044c516414f8006288c5eb89fb069627b20a3c1a9028e232c0238a22828f0f4c0d481470bca15340018a2d13ae232c2ea81bb1cc207a41948058828f003c49d4123800604bc0918936802f138c00f4005802e001478f8216827f07a416e412f8baa24da091c175141d047e640802680df144428a806e81032c8457d8443003d01be6498535192d012e03781230102147c0968ed300960b7c00782d1023e362c0f48115063e144428a81a3049e17d476f8a9282473b4c037804b05be003c168851f1d0e04b2025cd99022a32540f4806f08aa14446408cdb068204bc0258123021d012e00782d100de3b4c025840b08aa0e2416480490b120c7c00f84410b5e087411b83d8825f01bc22a851119b632041a0811f0e0a00740078ed305a2075453989151bf20bd4449820b048608746e2406f9da6003c16884550a42147c1e486c9077a0cb41e381e90baa135c03781191e261114225814e8247110452f404b84f2012a08ec48d195d02d608e83ae815302d405440978b02025a062c51f018904761d684af095a305208cc11d165a0464103811d165a325459a411d823a046450282b516690476149812c8233046447f409381260c9208ccb37025a003c4b88dd1165a2c6c08e81e90232055a08ecb250baa004c097845706c62ba208ccb35164a0bc41b48d34822731043f38bd6821f294c0878a4b022607a41948d6882270394001800f0baa2502087c00f128229440728a531ba2233c52782b51399039652980e5021e292a072c0e51466044c528410f821e009c1e589cc821f1224013811900a2292c0728a3314a2043c52684d9090a047467984f31ab2291a08ec0270232014452580e5146629440878a4d09b217540f486c3119e14942f2854d04d2047420781d4823b12141c0850909e632bc5e88ccf07b630d45f384b317dd04660728a3314a2043c52684d90a4a177c2df8a3909aa292c0078157035e2502087ca51021e292c0728a3314a6044e2718051043e28e2087c48914a629440728a3309c60bf2072ca5301ca294435a8027078e07a4007806f0e0a08340fd89410baa135c5238a4d020304e4161839281cb294c1498a4a816702cc0ab40e18a460c5c11382848187030c0708003035e055a070c00f087e25ca06fc2b5139d035622f81d4818306841f480c1017b0c54012c595004902964fc80bd1269024e0f4805380061752012c0250ab9008e2418523004600546ae822701aa) (ReplayFast.packedGroup 6 0x1b6c16283791a9500160088013002e0f3c012800514ce004400f8013002e001401383d30bd216842ef858502562d2462081e908323a445664017800a005c0128039121600446e88b488073005c00280390022009c1e985e90b42177c2bb8a671216284472d8c330576339a01cc0110082004a012c0050261005e5aa80058022003c01c80051696005c03584e1003d005e0028017056a284a00bc00500722d2c1498010800b004401c800f000a01cc007801300ce24da002c011004a005c686801f0026001402280610c96231414983d3057605742908e4d0bbe18440b48e910306238c1b5803f034d0186002868300ce051414983d30566177c36785bf0093328c21a4025802e00e4507800f12f6298c008801300ce241c05b80251379005e00b8010808b004400b81e9008a07a40088039001e018c02483d300c21792031c00f007225ec0088955003e0d1c61e40619a5a25ea024c01100a217544bd40458baa0042020c1e900d2002201cc011090a00f478f8013000a01a40fd825f00250046008801316ae019c50a4011801e260401c8b4d121e07c40088ad116b2007c1a384df093900e601c820700fd00e65ab890f16b229ac152801115a2007c2048389090a2d1420d8bcf099a2ec2008c013142a0044487806716ad004600f8013142a2d645a2840f14d6003c04089810e6e0a9401c8b4d02de0da40a48e611b06157c25385d1061e06dc0f485770b0a35d4008403989be132467f40138072004c00f845f142900e61058013802601041f94013801e01240208039137e2d645a180450056115c1e581cf00c62be448685ad00260fec1778341159e29fc7984039801e02244a28a6b134a298422b802b01ca018401c4089803e02244dd845f1381022600f8095011200ac5a68b4509be06fc207855f053e0a944878573034609ac0964095801e260422f80d68113007c04580890b3616141d9408b8012138c01c4089968a06fc1e586e7121d0126020800f105e215c4208881110e2224013802b039e174c1e58819003e138c730404180822d140208a6b003e0c5c007898116ae0b542248048810b13cc28640418082007c042845f1685021600f808508be2412042c01f004a117c5304025803e0f4c2f485a10bca153400182e1186e38543738e5b1cc20fa4208828b03420c54392802480e722bc023897a80c3138c030406380722a8c57c406187f60162015c2e1013600ac07740438926006c12a82c100761d346f8402b85c2010c007806100c600241c4800f008a33540154063813601b44b7406185c2026c01380610086018c00485d5055607a40768cd900e62cc438d8a03010e07f405b88fc80e70024021806100c60aac0768cd900db113c02c4063801212ac170809b09ae136c02c835d100e114c031880280870024036800103d20b8400780610136010c2ea896f089604da021c01509ae34fc10281f704ae010a036c00103d20b84004800f00c212ac04d806d00e6135c26d82d715b22464164807d0b1615b400f8cc916be03b46de4073800207a400782e1013614942ea85df116625640228577054a0132032cb8904622e1a030c06105c2009c0328015183639ac1708221043235cc04d828918a20cd40048073164606fc23185990fca0c3c63f82911df22a32039c0090896114c300829118fe2b7a032c2e101362f4c5ad406380c60782030c2e10136009c03085d5055607a4076800100ca1d2c0048cd9144207f45a3406585c2009c2ea81e900020aac076800919b20eaa030c2e1001e026c05f405b89a21032029c32d05bd013e07686808073175414682aa8023067c0cc8d4f00f205a41368271048607a40088384805b32cc1b4820d03f62f1c6b340098792003c173804f056a00b402381ad00b600b4023804f07a617942a682e7056a000c002800900a6115c47a88f117b20d3401c834103d202bc000405b805a011c02782e7056a001440b8457103500b602783d30bd216842f2854d05ce0ad400182e1000a00b4004800f00ca016c44a888b10b618bc44c881d00c2385472d86e70826101427b81a101790196032835080b7014c22b810f16161adc477405395460752027c005005a00240078053005a001404d800905ce003c027805b08ae12e4585886f12c636d42ea82a503d2021c477406d813602542ea883280cb1dd41d2894880c3216c61b881c809f003c01680050012026c027845712c5013e00081e9009e1752029c09b01ae07545af888b16b603dc722404f88ae10b2018c00f000604ba016c2e7005a0954002804b090a384c3a681fb000100b6242804b1e3e00b45e885ed0a020e7419e86db0ece037422a402d88aa3c7c242804b07120e743ad82c30ece007a004c04b001200b427d8caf006231441cf403d841a02ca018c0ff09f609f46ae8dcb1a4e075c1c783670da6081c080402d8012030c013400982b60014004809b065900267878005001200040f4800f004e002e0298972801300140078009004e0f4c2ef858500160aec070400b9276223c165400987121f8c00f4005809e009c173800500c2007c02780270712002c64a8389000a0024173804f004e00b421c811108720d0c24580ab007601cc0b0841f06361bd41f3402d8712002c027802705ce002401d800500da012c0168031000e398c5c88331090100c603980ab0076)))) (q (q (ReplayFast.packedGroup 6 0xc4687800b0a420b8a022c029002e0114000820703ba00a40228001040e005c028804f03ee00241488a0e80a3005c01480450002081c015805118ea1a12028c04f001201140148001040e08140fb801704ae0772027c009008a00a400081e9001e0074028804f00150146004804500520004103820500a201ec00b8045005200041038a0e80a300a40228001040e014203dc1f906e6334a022c00900720114103807b00120154022820703ee005c63f8c750d49011600480450072016400b8431001201543418c7f05660f2203dc059002e10c2022c325001100f66ce800480530024014801d00f6148403f83cf064a3c7c242803d03f61b3c022851d05421b7c040c3c3000901fe01480170429000e1e985e50a9a000c00b816280f701ec00280090052007400b8bf9144501ee0048325001e07a4014800b0039011615d851c8053005c0048029099601ec002802907722fe401340298052011400b807b941e01140048d41002e0772014c07b00123b44014800480f706a4022805080e7003c091406d85c2000c1e985e50bd215342d08e15186e1b9c72d828b018101ae0b8830a80d31d94127818080ab00e400e4051802e288a027c009056a007200bc009002e01262118004802f0a4c02780510002005c00483c90566015402480590ec200141048167063a0972024c3d30bbe16fc697804880ab0024685800480a30d4c149404980a2137402780f305260f4c2ef85bf0012005c02a805109ba013c76889ed084a012202bc3410869015602a802700ae018e5fc800480af014426e804f01e5015600b82b50525014602789ef052601440278c41000a07a45fc800080a3000c149404f801201440018211002e01a4031805100d601a402b805107a6177c00b80550d8a34840f48247009e345a02ac01700d2014463a805500ae0f4c2ef806d03d2345c0768aab197e10ec6f38427011a0762036c01700d2014463a828304f60234125871680d701ac13a8e4a80d70f941f383f101a6107a034c06900aa281a034c06300d9018601083450d9e098c12d405f8776001202bc00f12e60156028805507a6177c2df80030012125c236800480ab005c3448004808f11bc0024017808e003c00b829300060f4c2ef85bf0b0a002445380050846125c71282ca80a7342c1128336802f014c14983d3000612540238017198631041a081e9000a2fe4002805703960004694842108661c2c72183ed197e182c5c74053808e005c3c88463122100fe15e80390846036c14b81fc802f00fc0048109002d00fe04d800302b100b66648004804b026c01589a880372ccc00d8461006d006e0128a2716ea2d84016803f15ba2d8444d82df001e264453b8757000a108c1488cc9030a006c16080ed0be635e4037883d1b7901066bc807a807f2d8416f8039005b01642248b32804b289c5ba800f1322019c48d8a77000a278c5bb80250b36161416580ed04a2014a012c2a502da1b9c19181b7061e2e4415f401f94be003c4a1803f004a01a400e83d30bbe16140478a5f007e01a400e800307a6177c0078943008201a452f803f003a0f4c2ef8585001e250c012801f0f6a041c0f482cf01da0bbc02a402580be00942ef803f001e250c52f801f0f6a1ae4004801d000600b4020ca5917ca0102016c00902122aac08383bf0059017e01285df007e297c00f87b50d7228ec0348109003a017c52c81571d92273c18b8a5b041a049202fc5bf007e016426a811914b6089c0624025807e297c1e98025001100fe52f805f14b200fc2ef83d3052500fe52f801f0f6a0184034803900be296401f800f12861ae45f288d10206296a034c00914bd018652f806100c700e4004406194be017c52c809b07a6177c2df803f05da000202fca5f008b00247718004803f007c0228a58803f002400f800f0126250a00fc04514b2007c0138f4108ba043a022ca5f008e0a4c020c8d101be296a01fc003026500e666a8004805f25dc078887e804725cc5be89211c8e29ea00fc009003b00fc00f8039005e007401180271e3e1b3c76b8c4a807300e401fc00f003a0164232811b01160fe201cc01d00720bbc01c8025003a2f840484039803a009c20d801f00720d6c24f805907360e0401f8aa10bc500fe1bf84bf07ee32ba01cc11f0039008e00e823f0045009600e8023190238a41b7835b1e3e1bca011c00f12e604fc00fc027192a00761498214802f094400240139c3a0742008c0050022004c1e08501195d004e0098f1f0e0a32040098363001204b40258485073a3c7c00d842b0ece1d64073829d08e2176c29683a88027004c1fa8017090a0e7400e80990369007664a81e503b6149c5e8401780260fd4640801b18b2005c23786d508e1005e7508c810026316400e8f1f090a0e7400d856307ea016464a852d0a6214a427584e90e463a8c1b28f0d188639f40518a911c0e047405d812d113a022c41a4013890a0e7464a8f1f05d61d340eb87630a5a32b2008c00500221584242801700263b5c1ce8c951c52007c3888c511ae5007e78f86db0725005e242839d192a3c7c3d183bb0e2238a439187630365004e2428ccd183500460028485073a320464a8f1f06aa008c7148d970e0a35cc3b1800f0746004c25f84bb190a004436d8379027a017a009c7630c0e39ac25e86db1885004628e81db0dda) (q (ReplayFast.packedGroup 6 0x3c03f804f000e0144029840b0076070c01b81b7054a000c00480170002121400d8bb1099a2ed200dc4850836325438282a1006a006c0cb4017814a013c105840b00a2003c03f80451aa604e402d400d800a001c007800d004e0d44041803301ae00841528024801b00b40028009000e007400680a3011a01b4152801701aa0b22006c007003a00b40028009081600340448031008200040f88e8705ea02f4121860480830a9400480d303d20b2417a8589048615340428bd080770024373859b0b0a0b2400bc1e9002307c4008400d800e0074004803b0052110403d8041017a00340008f41002d0106024802900c2002428f848b0a3a0b04226803707fe005a01dc007003a00b4002803b000207c40258040803b0074004404b80fa0024152804d0afe15f402d85b118a60f52020c00103e2026c020840b00920b3430b85ad04063cc40098341009500ee016807d000a001c00486130076026c00f840b1716106c7a08441021d00ee0048485000a001c309802d00fa06fc00e8b891706102c15284cd039a14f45d8402d800a001c0078097012a024c076802d007501161a5803f0092015a003c0091d420004034800f0416013c00380451e1e02f2022c07f00ba003602480571e76171c2c68116800f00040348053001a003c105804f081601fc00380bd008a00fc024805509e629143188e2b0ba1015600680bd008a00fc024800f00fe082c30181e9009e102c0018ec700aa13a42768047018e12441248c350362032c1fe80b915260a0c06480b480ab012400183b1010201541a0843b067631dc060845880ab349479d4045808a082a003c00100d2014c006820b09f6147c2458c1b1d8e0154003805d807e011622080ac800f000c00780490a3a0b1407180071d46072412b80c105fe3012006c20b009e02dc02d84fb0a3e122c60d8ef31ae639ac11083b1043201141a0834b007e012421d8ea30019011602280ad0816000c1e884410b5a00fc2c9804905d20ffc0604055818605ea020c2c700ca02c46dd810e807b017c1f0403b813203dc047401d80760004027800500e60244045807d03e202cc63080ed00aa026c016801c807700f401d808a807b026c02a809100e605fc03e8613003a3d0405d841b171500760bf82c7003a02fc020403b800a013a010c0d700d60d42008cc950001001603381a90022028401d803d000a017c061838700ee008473d8b910b4e14f41c54005814200140638531191900f604f8081018d004603381a90022181412a85711836346c06c806301420204061834908aa008402e8b911892071c0664021824a0084298803c8023019c0d48e6b1aba08ac00840d980ce06a476880a10092031c01d82d901021bca033c06700110016050800481ab16e402640d3992a0022012c02517622db45c340d180be001202cc45100b1033e1bb8058800b11cc00240c788ea0012061c3c1000902860b68004813f10a4002406f89220ae2034c00900d20012035c40b01290096050800f004a00cc04181bf093234e473f8be280d3093c03481a3154e1a0c06383b900d6055404f831901d202e2035c31b00d501a603780c31e561d9403483c30435030e127851909223b14186817303bd024e04a809301860b2c2c28e830121032e23d8004818b11f4002404b8a2610d4025401b82d60012000c001003500be000802e806700040194037800200da061c001049903060008126817f000407c40bd800204b205dc001056d02de0008da0816700045ea40b180021852057c001167902b60008a0a815300044bb40a580022762051c00114e5026e0008a7c8133000455e40978002239a04ac00112b9024e0008a4281230004571408f800221a2046c0011125022e00088a28113000441140838002252a03fc001127901ee00088f680e70004491406d80022452032c00111b10186000865880ab00045b54053800227c2028c0011199013e0008a30808b00044d0403f800227fa018c00110c100ae0008852805300044814027800222da012c0011075008e0008874803b000458a4009800229ec0008b69000239d4000800916d1005e22480588013000400b800f12e6002c59d80091142113401b81bf0ed62d5c2118cc901da03f40868d79031236f40af80791ac611d41d38f230281005e0008009114206fc0078b571c42008a005c001145d00260008a2f000a00043b5816d035200245568b9103361f841d3813b0106079c23e85311dba02e2004c00117f22df459d816d0012094408a4009800227245b4814b08822c4c6b1810908fa14b401b81ab05fe033c25440038d620006005800119ae0022000c0030016005c15d8029001200040fd820d18ea0c5c29086cf1db214742438bb2802f0024201801c801700940058003002e0014015803114ea000c00580250056005c0138b728063000c0058025002e00140158045122d00ae0048d0b00aa0aec01c8029001e07f401f815d01fa043403040278012002c02a803900b2005c22f873900d90096004800b004a0152005c0290002002c012c0450012003c00285211791002e0148001008a383400b802b004a21144e388bf135e0a9403e8064800700a40048017000600740138f410056267a001c0090006335c00580170006011400480531445002e0228072800700a400081e9008a0024007820b0006) (ReplayFast.packedGroup 3 0xc006843701ea061407e8009001a004c23f807500e2005404e826500c1004602f8049008d0036769800d021e007c22080a2801b003400c8009002e050c008800d01ee37e46bc834101ee000c02f803d07ca032403c8c991b7a063c0af820b036e0cfc068837b0b9a390c06280a68023005c004803f003607a40018087002201ea00dc01b002e003401182c90b0a166c6e981d4803700fc00b8009053e0a9403d81a30ae60f2c0f480bd1b16000200bc00f05a100360028382800f017c657848509de0a64253803d07ca33dc00282d28007001c007800d009e01fc028820b014a00ec00181bf0055000e00680a50416))) (q (ReplayFast.packedGroup 2 0xc002800d0072000405e8287002602a401780af17d62bac0f480870051004e01b800d000600e402c40118012000c008800d007202ac002857300de021c1278043091e00543ae83b50876077c1ef8129152609fa008c003001a004c004851100be05340084013801a012400940158a3617d4799830c8027) (q (ReplayFast.packedGroup 1 0xda40038008800300340018039000a0a1c17b80bd000202b40678bba800b0004006800300720eac0054001801a000c01c8009075600240088037001e) (ReplayFast.packedGroup 0 0x4002800d00061c8474e82f9181100160018001001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20964 : (runProg 6 (evenMask 217) (s20964,get4 s20964 0) p20964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h61 h64 h84 h107 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s20964 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4890 u53 53),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z899,(R (R (R Z5552 u29 29) u107 107) u112 112),Z899,Z899⟩,⟨Z2030,(R Z7238 u28 28),Z2030,Z2030⟩,(R Z4021 u112 112)⟩,⟨⟨Z285,(R (R Z5029 u45 45) u112 112),Z285,Z285⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5661 u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R (R Z2478 u46 46) u64 64),(R Z4306 u124 124)⟩,⟨⟨Z473,(R (R Z5282 u107 107) u120 120),Z473,Z473⟩,⟨Z1485,(R (R Z5770 u53 53) u112 112),Z1485,Z1485⟩,(R u127 Z2865 127),Z4566⟩,⟨⟨Z653,(R (R Z5395 u45 45) u124 124),Z653,Z653⟩,⟨Z1814,(R (R u61 Z6023 61) u116 116),Z1814,Z1814⟩,Z3550,(R Z4748 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4934 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z947 84),(R Z5572 u29 29),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z7752 u28 28) u116 116),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,(R Z4071 u96 96)⟩,⟨⟨(R u71 Z320 71),(R (R Z5052 u53 53) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1186,(R (R Z5689 u53 53) u112 112),Z1186,Z1186⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z4396 u29 29) u112 112)⟩,⟨⟨Z491,(R (R Z5308 u53 53) u124 124),Z491,Z491⟩,⟨Z1614,(R (R (R Z5794 u45 45) u107 107) u124 124),Z1614,Z1614⟩,(R u127 (R u121 Z3057 121) 127),(R (R Z4612 u107 107) u120 120)⟩,⟨⟨(R u7 Z713 7),(R (R Z5429 u29 29) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1845,(R u61 (R Z6311 u28 28) 61),Z1845,Z1845⟩,Z3619,(R Z4800 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4958 u45 45),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5604 u53 53) u96 96),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u44 Z2243 44),Z4211⟩,⟨⟨(R u7 Z343 7),(R Z5225 u29 29),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1279 121),(R (R Z5718 u107 107) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2658,(R (R Z4455 u53 53) u96 96)⟩,⟨⟨(R u44 Z553 44),(R Z5342 u96 96),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1712,(R (R (R Z5819 u45 45) u53 53) u112 112),Z1712,Z1712⟩,Z3321,(R (R Z4660 u53 53) u112 112)⟩,⟨⟨Z775,(R (R Z5486 u45 45) u124 124),Z775,Z775⟩,⟨Z1911,Z6753,Z1911,Z1911⟩,Z3778,(R (R Z4836 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4989 u96 96) u124 124),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1076,(R (R (R Z5625 u45 45) u96 96) u112 112),Z1076,Z1076⟩,(R u44 Z2260 44),Z4267⟩,⟨⟨(R u65 Z424 65),Z5258,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,(R Z5745 u124 124),Z1341,Z1341⟩,Z2680,(R Z4500 u53 53)⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z5375 u112 112),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1751,(R (R Z5841 u112 112) u124 124),Z1751,Z1751⟩,Z3410,(R Z4703 u124 124)⟩,⟨⟨(R u65 Z853 65),(R (R Z5525 u29 29) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z6936 u28 28),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3860,(R (R Z4868 u45 45) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4896 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z904 84),(R (R (R Z5556 u29 29) u107 107) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2042,(R Z7297 u28 28),Z2042,Z2042⟩,Z4026⟩,⟨⟨Z290,(R (R Z5034 u45 45) u124 124),Z290,Z290⟩,⟨(R u7 Z1148 7),(R Z5670 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2542 121),(R Z4362 u124 124)⟩,⟨⟨Z479,(R Z5287 u45 45),Z479,Z479⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5775 u53 53),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R Z2899 u54 54) u64 64),(R Z4575 u53 53)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5400 u112 112) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1818,(R u61 (R Z6063 u28 28) 61),Z1818,Z1818⟩,Z3568,Z4774⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4941,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,(R (R Z5578 u29 29) u120 120),Z969,Z969⟩,⟨(R u121 Z2126 121),Z7798,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z4091 u45 45)⟩,⟨⟨(R u71 Z325 71),Z5197,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1202,(R Z5695 u120 120),Z1202,Z1202⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z4411 u29 29) u120 120)⟩,⟨⟨Z520,(R Z5318 u107 107),Z520,Z520⟩,⟨Z1659,(R (R (R Z5799 u107 107) u112 112) u120 120),Z1659,Z1659⟩,(R u128 (R u127 Z3243 127) 128),(R Z4627 u45 45)⟩,⟨⟨(R u71 Z739 71),(R Z5437 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1867 u116 116),(R u61 (R Z6411 u28 28) 61),(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z3651,(R (R Z4818 u29 29) u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4969 u29 29),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1053,(R (R Z5610 u96 96) u112 112),Z1053,Z1053⟩,(R u44 Z2247 44),(R Z4223 u45 45)⟩,⟨⟨(R u71 Z364 71),(R Z5229 u29 29),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R Z5725 u45 45) u112 112),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,(R Z2662 u116 116),(R (R Z4464 u96 96) u124 124)⟩,⟨⟨(R u44 Z564 44),(R Z5346 u96 96),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1726,(R (R Z5824 u45 45) u53 53),Z1726,Z1726⟩,Z3327,Z4674⟩,⟨⟨Z795,(R (R Z5504 u53 53) u124 124),Z795,Z795⟩,⟨Z1921,(R Z6791 u116 116),Z1921,Z1921⟩,Z3784,(R Z4846 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5010 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R (R (R Z5629 u45 45) u96 96) u120 120),Z1088,Z1088⟩,Z2334,(R Z4281 u45 45)⟩,⟨⟨(R u65 Z431 65),(R Z5268 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z5756 u107 107),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,(R (R Z2766 u118 118) u125 125),Z4515⟩,⟨⟨Z631,(R Z5380 u124 124),Z631,Z631⟩,⟨Z1755,(R (R (R Z5848 u53 53) u112 112) u124 124),Z1755,Z1755⟩,Z3454,(R (R Z4715 u53 53) u124 124)⟩,⟨⟨Z864,(R (R Z5534 u29 29) u45 45),Z864,Z864⟩,⟨(R u7 Z1987 7),(R Z6980 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3864,(R (R Z4873 u107 107) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4922,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,(R (R (R Z5562 u29 29) u45 45) u53 53),Z908,Z908⟩,⟨Z2049,(R Z7590 u28 28),Z2049,Z2049⟩,(R Z4036 u53 53)⟩,⟨⟨Z294,(R (R Z5039 u112 112) u120 120),Z294,Z294⟩,⟨(R u71 Z1163 71),(R (R Z5678 u107 107) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 Z2550 121),(R Z4381 u29 29)⟩,⟨⟨Z483,(R (R Z5294 u53 53) u112 112),Z483,Z483⟩,⟨Z1558,(R Z5781 u124 124),Z1558,Z1558⟩,(R u121 Z2955 121),(R Z4582 u124 124)⟩,⟨⟨Z679,(R Z5406 u124 124),Z679,Z679⟩,⟨Z1824,(R u61 Z6127 61),Z1824,Z1824⟩,Z3574,(R Z4780 u53 53)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4945 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1007 84),(R (R (R Z5584 u29 29) u120 120) u124 124),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R (R (R Z2161 u41 41) u46 46) u58 58),(R Z4108 u53 53)⟩,⟨⟨(R u71 Z329 71),(R Z5201 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5703 u53 53) u124 124),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,Z2623,(R (R Z4416 u29 29) u124 124)⟩,⟨⟨(R Z543 u107 107),(R (R Z5327 u29 29) u96 96),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u65 Z1694 65),(R (R Z5804 u107 107) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u128 (R u127 Z3247 127) 128),(R (R Z4640 u45 45) u120 120)⟩,⟨⟨(R u71 Z746 71),(R Z5464 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1871,(R u61 Z6515 61),Z1871,Z1871⟩,Z3677,(R Z4827 u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4975 u29 29) u53 53),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1060,(R (R Z5614 u96 96) u120 120),Z1060,Z1060⟩,(R u44 Z2251 44),(R Z4243 u120 120)⟩,⟨⟨(R u71 Z369 71),(R (R Z5238 u96 96) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1316,(R (R Z5730 u45 45) u124 124),Z1316,Z1316⟩,Z2667,(R Z4480 u107 107)⟩,⟨⟨Z580,(R Z5356 u112 112),Z580,Z580⟩,⟨Z1739,(R (R Z5829 u45 45) u120 120),Z1739,Z1739⟩,Z3352,(R Z4683 u120 120)⟩,⟨⟨(R (R Z810 u96 96) u112 112),(R (R (R Z5513 u29 29) u45 45) u96 96),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6858,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3827,(R Z4856 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5017 u53 53),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5635 u96 96) u112 112) u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R (R Z2344 u110 110) u125 125),(R Z4287 u112 112)⟩,⟨⟨Z452,Z5272,Z452,Z452⟩,⟨Z1390,(R (R Z5761 u45 45) u112 112),Z1390,Z1390⟩,(R Z2771 u125 125),(R Z4547 u124 124)⟩,⟨⟨Z641,(R Z5385 u107 107),Z641,Z641⟩,⟨Z1760,(R Z5855 u124 124),Z1760,Z1760⟩,Z3498,(R (R Z4724 u120 120) u124 124)⟩,⟨⟨Z882,(R (R Z5540 u29 29) u124 124),Z882,Z882⟩,⟨(R u71 Z2007 71),(R Z7025 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3881,(R (R Z4879 u45 45) u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4929 u45 45),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R (R Z5567 u29 29) u112 112),Z917,Z917⟩,⟨Z2069,Z7626,Z2069,Z2069⟩,(R Z4044 u124 124)⟩,⟨⟨Z298,(R Z5044 u120 120),Z298,Z298⟩,⟨(R u71 Z1171 71),(R (R Z5683 u45 45) u53 53),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R Z4388 u29 29) u107 107)⟩,⟨⟨Z487,(R Z5300 u120 120),Z487,Z487⟩,⟨(R u127 Z1594 127),(R (R Z5790 u45 45) u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u121 Z2962 121),(R Z4599 u107 107)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5415 u120 120) u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u44 Z1833 44),(R u61 Z6247 61),(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z3614,(R Z4790 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4949 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5598 u96 96),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R (R Z2186 u108 108) u122 122),(R Z4199 u29 29)⟩,⟨⟨(R u71 Z333 71),Z5212,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1271 121),(R Z5713 u53 53),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2637 u49 49) u59 59),(R (R Z4436 u96 96) u107 107)⟩,⟨⟨Z547,(R (R Z5333 u29 29) u112 112),Z547,Z547⟩,⟨(R u65 Z1701 65),(R (R (R Z5811 u53 53) u107 107) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u127 Z3257 127),(R Z4649 u112 112)⟩,⟨⟨Z768,(R (R Z5477 u53 53) u107 107),Z768,Z768⟩,⟨Z1903,(R (R u61 Z6595 61) u116 116),Z1903,Z1903⟩,Z3756,(R (R Z4831 u96 96) u112 112)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4984 u96 96) u112 112),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1072,(R (R Z5619 u96 96) u107 107),Z1072,Z1072⟩,(R u44 Z2255 44),(R Z4248 u124 124)⟩,⟨⟨(R u65 Z415 65),(R (R Z5245 u96 96) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5738,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,Z2672,(R Z4486 u112 112)⟩,⟨⟨(R Z596 u108 108),Z5367,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1744,(R (R (R Z5835 u45 45) u120 120) u124 124),Z1744,Z1744⟩,Z3384,(R Z4696 u53 53)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5519 u29 29) u96 96) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6876 u116 116),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3832,Z4862⟩⟩,⟨⟨⟨Z247,(R Z5023 u107 107),Z247,Z247⟩,⟨Z1114,(R (R Z5645 u96 96) u124 124),Z1114,Z1114⟩,Z2401,Z4292⟩,⟨⟨Z467,(R (R Z5277 u45 45) u107 107),Z467,Z467⟩,⟨Z1423,(R (R Z5765 u45 45) u120 120),Z1423,Z1423⟩,(R (R Z2851 u53 53) u63 63),(R Z4559 u45 45)⟩,⟨⟨Z649,(R (R Z5390 u45 45) u112 112),Z649,Z649⟩,⟨Z1787,(R (R Z5864 u53 53) u124 124),Z1787,Z1787⟩,Z3530,(R Z4742 u107 107)⟩,⟨⟨(R u84 Z892 84),(R Z5545 u29 29),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u71 Z2018 71),(R Z7072 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z4004,(R Z4884 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4891 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z901 84),(R (R Z5553 u29 29) u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z2033,(R Z7252 u28 28),Z2033,Z2033⟩,(R Z4022 u112 112)⟩,⟨⟨Z287,(R Z5030 u45 45),Z287,Z287⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5663 u107 107),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R u121 Z2535 121),(R Z4308 u124 124)⟩,⟨⟨Z476,(R (R Z5283 u107 107) u124 124),Z476,Z476⟩,⟨Z1487,(R (R Z5771 u112 112) u120 120),Z1487,Z1487⟩,(R u127 Z2866 127),Z4567⟩,⟨⟨Z654,(R Z5397 u112 112),Z654,Z654⟩,⟨(R Z1815 u107 107),(R u61 Z6043 61),(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z3563,(R Z4749 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4935 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z948 84),(R (R Z5573 u29 29) u53 53),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u121 Z2115 121),(R Z7753 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z4074⟩,⟨⟨(R u71 Z321 71),(R (R Z5054 u120 120) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1191,(R (R Z5690 u112 112) u120 120),Z1191,Z1191⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z4399 u29 29)⟩,⟨⟨Z492,(R (R Z5310 u120 120) u124 124),Z492,Z492⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5796 u107 107) u112 112),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 Z3059 121),(R (R Z4614 u107 107) u124 124)⟩,⟨⟨(R u7 Z716 7),(R Z5433 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1848,(R u61 Z6315 61),Z1848,Z1848⟩,Z3620,(R Z4806 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4959 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R (R Z5606 u96 96) u124 124),Z1023,Z1023⟩,(R u44 Z2244 44),Z4213⟩,⟨⟨(R u71 Z361 71),(R (R Z5226 u29 29) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1280 121),(R Z5719 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2659,(R (R Z4456 u53 53) u96 96)⟩,⟨⟨(R u44 Z555 44),(R (R Z5343 u96 96) u107 107),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1718,(R (R (R Z5820 u45 45) u112 112) u120 120),Z1718,Z1718⟩,Z3323,(R (R Z4663 u112 112) u120 120)⟩,⟨⟨Z777,(R Z5489 u112 112),Z777,Z777⟩,⟨Z1914,(R Z6754 u28 28),Z1914,Z1914⟩,Z3780,(R Z4840 u107 107)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5005 u112 112),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1077,(R (R Z5626 u45 45) u96 96),Z1077,Z1077⟩,(R u44 Z2261 44),Z4271⟩,⟨⟨(R u65 Z427 65),(R Z5260 u45 45),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,(R (R Z5750 u120 120) u124 124),Z1358,Z1358⟩,Z2683,(R Z4502 u120 120)⟩,⟨⟨Z626,Z5376,Z626,Z626⟩,⟨Z1752,(R (R Z5844 u112 112) u120 120),Z1752,Z1752⟩,Z3445,(R (R Z4710 u53 53) u120 120)⟩,⟨⟨(R u65 Z854 65),(R (R Z5530 u29 29) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6941,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3861,(R (R Z4869 u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4899 u53 53) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z905 84),(R (R (R Z5557 u29 29) u107 107) u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2044,(R Z7510 u116 116),Z2044,Z2044⟩,Z4028⟩,⟨⟨Z291,(R Z5036 u112 112),Z291,Z291⟩,⟨(R u7 Z1149 7),(R (R Z5673 u107 107) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2544 121),(R Z4363 u124 124)⟩,⟨⟨Z480,(R (R Z5288 u45 45) u53 53),Z480,Z480⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5776 u120 120),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R Z2900 u54 54) u64 64),(R Z4576 u53 53)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5401 u112 112) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1819,(R u61 Z6083 61),Z1819,Z1819⟩,Z3569,(R Z4776 u45 45)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4942,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z998 84),(R (R Z5579 u29 29) u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u121 Z2128 121),(R Z7825 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z4093 u112 112)⟩,⟨⟨(R u71 Z326 71),Z5198,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1205 u20 20),(R Z5696 u124 124),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2613,(R (R Z4412 u29 29) u120 120)⟩,⟨⟨Z522,(R Z5319 u45 45),Z522,Z522⟩,⟨(R u1 Z1663 1),(R (R (R Z5800 u107 107) u112 112) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u128 (R u127 Z3244 127) 128),(R Z4628 u45 45)⟩,⟨⟨(R u71 Z740 71),(R (R Z5440 u96 96) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R u61 Z6443 61) u116 116),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,Z3672,(R (R Z4819 u29 29) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4970 u29 29) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1054,(R Z5611 u96 96),Z1054,Z1054⟩,(R u44 Z2248 44),(R Z4224 u45 45)⟩,⟨⟨(R u71 Z365 71),(R (R Z5231 u29 29) u53 53),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R Z5726 u45 45),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,(R Z2663 u116 116),Z4470⟩,⟨⟨Z573,(R (R Z5350 u96 96) u124 124),Z573,Z573⟩,⟨Z1729,(R (R Z5825 u45 45) u120 120),Z1729,Z1729⟩,Z3333,Z4676⟩,⟨⟨(R (R Z807 u96 96) u112 112),(R (R Z5506 u120 120) u124 124),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1923,(R Z6839 u28 28),Z1923,Z1923⟩,Z3789,(R Z4847 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5012 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5630 u45 45) u96 96) u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2336,(R Z4282 u45 45)⟩,⟨⟨Z436,(R Z5269 u45 45),Z436,Z436⟩,⟨Z1373,(R (R Z5757 u53 53) u107 107),Z1373,Z1373⟩,(R (R Z2767 u118 118) u125 125),(R Z4523 u45 45)⟩,⟨⟨Z632,(R (R Z5382 u45 45) u107 107),Z632,Z632⟩,⟨Z1756,(R (R (R Z5850 u112 112) u120 120) u124 124),Z1756,Z1756⟩,Z3455,(R (R Z4716 u53 53) u124 124)⟩,⟨⟨Z869,(R Z5536 u29 29),Z869,Z869⟩,⟨(R u7 Z1993 7),(R Z6990 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3866,(R (R Z4874 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4924 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z909,(R (R (R Z5563 u29 29) u45 45) u120 120),Z909,Z909⟩,⟨Z2050,(R Z7596 u28 28),Z2050,Z2050⟩,(R Z4038 u120 120)⟩,⟨⟨Z295,(R (R Z5040 u112 112) u124 124),Z295,Z295⟩,⟨(R u71 Z1165 71),(R (R Z5680 u45 45) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 Z2551 121),(R Z4382 u29 29)⟩,⟨⟨Z484,(R (R Z5295 u112 112) u120 120),Z484,Z484⟩,⟨Z1559,(R (R Z5784 u53 53) u124 124),Z1559,Z1559⟩,(R u121 Z2956 121),(R (R Z4594 u107 107) u112 112)⟩,⟨⟨Z680,(R Z5409 u120 120),Z680,Z680⟩,⟨(R u44 Z1826 44),(R u61 Z6175 61),(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z3575,(R Z4781 u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4946,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1008 84),(R Z5588 u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z2171,(R Z4111 u120 120)⟩,⟨⟨(R u71 Z330 71),Z5202,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1265 121),(R (R Z5705 u120 120) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2632,(R Z4431 u96 96)⟩,⟨⟨(R Z544 u107 107),(R Z5329 u29 29),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u65 Z1695 65),(R (R Z5805 u107 107) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u127 Z3254 127),(R (R Z4642 u45 45) u124 124)⟩,⟨⟨(R u71 Z748 71),(R Z5466 u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1899,(R (R u61 Z6527 61) u116 116),Z1899,Z1899⟩,Z3696,(R Z4828 u96 96)⟩⟩,⟨⟨⟨Z163,(R (R Z4977 u29 29) u124 124),Z163,Z163⟩,⟨Z1064,(R (R Z5615 u96 96) u124 124),Z1064,Z1064⟩,(R u44 Z2252 44),(R Z4244 u120 120)⟩,⟨⟨(R u71 Z370 71),(R (R Z5239 u45 45) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1317,(R Z5732 u112 112),Z1317,Z1317⟩,Z2668,(R Z4481 u45 45)⟩,⟨⟨Z586,Z5363,Z586,Z586⟩,⟨Z1740,(R (R Z5830 u45 45) u124 124),Z1740,Z1740⟩,Z3353,(R Z4684 u120 120)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5514 u29 29) u96 96) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1947 u54 54),(R Z6861 u116 116),(R Z1947 u54 54),(R Z1947 u54 54)⟩,Z3828,(R Z4857 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5018 u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R (R (R Z5636 u96 96) u112 112) u124 124),Z1103,Z1103⟩,(R (R Z2345 u110 110) u125 125),(R Z4288 u112 112)⟩,⟨⟨Z453,(R Z5273 u53 53),Z453,Z453⟩,⟨Z1391,(R Z5762 u45 45),Z1391,Z1391⟩,Z2825,(R Z4554 u107 107)⟩,⟨⟨Z644,(R (R Z5386 u53 53) u107 107),Z644,Z644⟩,⟨Z1761,(R (R Z5857 u53 53) u120 120),Z1761,Z1761⟩,Z3505,Z4734⟩,⟨⟨Z883,(R (R Z5542 u29 29) u107 107),Z883,Z883⟩,⟨(R u71 Z2010 71),(R Z7043 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3982,(R (R Z4880 u45 45) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4930 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z938 u20 20),(R (R (R Z5568 u29 29) u53 53) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z7641 u116 116),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z4055⟩,⟨⟨(R u7 Z317 7),(R Z5045 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R (R Z5684 u45 45) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R Z4389 u29 29) u45 45)⟩,⟨⟨Z488,(R Z5301 u124 124),Z488,Z488⟩,⟨(R u127 Z1595 127),(R (R Z5791 u45 45) u107 107),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u121 Z2963 121),(R Z4600 u107 107)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5421 u29 29),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u44 Z1835 44),(R u61 (R Z6255 u28 28) 61),(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z3615,(R Z4792 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4950 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5599 u96 96) u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R (R Z2187 u110 110) u122 122),(R Z4203 u96 96)⟩,⟨⟨(R u7 Z335 7),(R Z5214 u45 45),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1274 121),(R Z5714 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2651,(R (R Z4439 u45 45) u96 96)⟩,⟨⟨Z548,(R (R Z5336 u29 29) u53 53),Z548,Z548⟩,⟨(R u65 Z1703 65),(R (R (R Z5812 u53 53) u107 107) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u127 (R Z3263 u125 125) 127),(R Z4651 u112 112)⟩,⟨⟨Z770,(R (R Z5481 u45 45) u112 112),Z770,Z770⟩,⟨Z1905,(R (R u61 Z6647 61) u116 116),Z1905,Z1905⟩,Z3762,(R Z4832 u96 96)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4985 u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1073,(R (R (R Z5621 u53 53) u96 96) u107 107),Z1073,Z1073⟩,(R u44 Z2256 44),(R Z4259 u29 29)⟩,⟨⟨(R u65 Z418 65),Z5247,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1338 u122 122),(R Z5740 u120 120),(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2674,Z4490⟩,⟨⟨(R Z597 u108 108),(R Z5370 u120 120),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1746,(R Z5838 u112 112),Z1746,Z1746⟩,Z3385,(R Z4698 u120 120)⟩,⟨⟨(R u65 Z847 65),(R Z5522 u29 29),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1951,(R Z6891 u28 28),Z1951,Z1951⟩,Z3854,Z4863⟩⟩,⟨⟨⟨Z262,(R (R Z5025 u53 53) u107 107),Z262,Z262⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R (R Z5648 u53 53) u96 96) u124 124),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R u127 Z2441 127),(R Z4300 u53 53)⟩,⟨⟨Z469,(R (R Z5278 u107 107) u112 112),Z469,Z469⟩,⟨(R u84 Z1428 84),(R (R Z5766 u45 45) u124 124),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u127 Z2862 127),(R Z4562 u112 112)⟩,⟨⟨Z650,(R Z5391 u45 45),Z650,Z650⟩,⟨Z1788,(R (R Z5866 u120 120) u124 124),Z1788,Z1788⟩,Z3531,(R Z4744 u112 112)⟩,⟨⟨(R u84 Z894 84),(R (R Z5547 u29 29) u53 53),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u71 Z2019 71),(R Z7080 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z4012,(R (R Z4885 u53 53) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4892 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z902 84),(R (R Z5554 u29 29) u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z2038,(R (R Z7255 u28 28) u116 116),Z2038,Z2038⟩,(R Z4023 u112 112)⟩,⟨⟨Z288,(R (R Z5032 u45 45) u53 53),Z288,Z288⟩,⟨(R u7 Z1141 7),(R Z5665 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2538 121),Z4348⟩,⟨⟨Z477,(R (R Z5285 u45 45) u112 112),Z477,Z477⟩,⟨Z1490,(R (R Z5772 u112 112) u124 124),Z1490,Z1490⟩,(R u127 Z2868 127),Z4570⟩,⟨⟨Z657,(R Z5398 u112 112),Z657,Z657⟩,⟨(R Z1816 u107 107),(R u61 Z6047 61),(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z3564,Z4768⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4937,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z950 84),(R (R Z5574 u29 29) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u121 Z2117 121),(R (R Z7761 u28 28) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z4079⟩,⟨⟨(R u71 Z322 71),Z5193,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1197,(R (R Z5691 u112 112) u124 124),Z1197,Z1197⟩,(R (R Z2610 u116 116) u122 122),(R Z4400 u29 29)⟩,⟨⟨Z493,(R Z5313 u29 29),Z493,Z493⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5797 u107 107) u112 112),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R Z4621 u45 45) u112 112)⟩,⟨⟨(R u71 Z733 71),(R (R Z5435 u45 45) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R u61 Z6343 61) u116 116),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,Z3632,(R Z4816 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4960,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1049 u29 29) u53 53),(R (R Z5608 u96 96) u107 107),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,(R u44 Z2245 44),Z4215⟩,⟨⟨(R u71 Z362 71),(R (R Z5227 u29 29) u45 45),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1282,(R (R Z5721 u53 53) u107 107),Z1282,Z1282⟩,(R Z2660 u116 116),(R (R Z4462 u96 96) u124 124)⟩,⟨⟨Z557,(R (R Z5344 u45 45) u96 96),Z557,Z557⟩,⟨Z1723,(R (R (R Z5821 u45 45) u112 112) u124 124),Z1723,Z1723⟩,Z3325,(R (R Z4666 u112 112) u124 124)⟩,⟨⟨Z780,(R (R Z5490 u53 53) u112 112),Z780,Z780⟩,⟨Z1919,(R Z6762 u116 116),Z1919,Z1919⟩,Z3782,(R Z4842 u112 112)⟩⟩,⟨⟨⟨Z189,(R Z5008 u53 53),Z189,Z189⟩,⟨Z1079,(R (R Z5627 u45 45) u96 96),Z1079,Z1079⟩,(R u44 Z2262 44),Z4274⟩,⟨⟨(R u65 Z428 65),(R Z5261 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z5754 u107 107) u112 112),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,Z2758,(R Z4506 u124 124)⟩,⟨⟨Z628,(R Z5378 u53 53),Z628,Z628⟩,⟨Z1753,(R (R Z5845 u112 112) u124 124),Z1753,Z1753⟩,Z3446,(R (R Z4712 u53 53) u120 120)⟩,⟨⟨(R u65 Z856 65),(R Z5532 u29 29),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6957 u116 116),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3862,(R Z4870 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4901 u120 120) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z906 84),(R (R (R Z5559 u29 29) u45 45) u112 112),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2046,(R Z7520 u116 116),Z2046,Z2046⟩,Z4030⟩,⟨⟨Z292,(R Z5037 u112 112),Z292,Z292⟩,⟨(R u71 Z1158 71),(R Z5675 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u121 Z2547 121),(R (R Z4371 u29 29) u96 96)⟩,⟨⟨Z481,(R (R Z5289 u45 45) u120 120),Z481,Z481⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5777 u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R Z2902 u54 54) u64 64),(R Z4578 u120 120)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5403,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1821,(R (R u61 Z6095 61) u116 116),Z1821,Z1821⟩,Z3570,(R Z4777 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4943 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z999 84),(R (R (R Z5581 u29 29) u53 53) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z2131 u107 107),Z7826,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R Z4095 u112 112)⟩,⟨⟨(R u71 Z327 71),(R Z5199 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1209 84),(R Z5699 u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2619,(R (R Z4414 u29 29) u124 124)⟩,⟨⟨Z540,(R Z5320 u112 112),Z540,Z540⟩,⟨(R u65 Z1689 65),(R Z5802 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u128 (R u127 Z3245 127) 128),(R (R Z4636 u45 45) u53 53)⟩,⟨⟨(R u71 Z742 71),(R (R Z5441 u96 96) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1869 u108 108) u116 116),(R u61 (R Z6455 u28 28) 61),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,Z3674,(R (R Z4823 u29 29) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4971 u29 29) u45 45),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1056,(R Z5612 u96 96),Z1056,Z1056⟩,(R u44 Z2249 44),Z4231⟩,⟨⟨(R u71 Z367 71),(R (R Z5233 u29 29) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z5728 u45 45) u53 53),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,(R Z2664 u116 116),Z4474⟩,⟨⟨Z574,(R Z5354 u107 107),Z574,Z574⟩,⟨Z1731,(R (R Z5826 u45 45) u124 124),Z1731,Z1731⟩,Z3335,(R Z4680 u53 53)⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R (R Z5511 u29 29) u96 96),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1924,(R (R Z6846 u28 28) u116 116),Z1924,Z1924⟩,Z3823,(R Z4852 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5014 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5632 u96 96) u112 112),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2339,(R Z4283 u45 45)⟩,⟨⟨Z440,(R Z5270 u112 112),Z440,Z440⟩,⟨Z1381,(R (R Z5758 u107 107) u120 120),Z1381,Z1381⟩,(R (R Z2769 u118 118) u125 125),Z4530⟩,⟨⟨Z635,(R (R Z5383 u107 107) u112 112),Z635,Z635⟩,⟨Z1757,(R Z5853 u53 53),Z1757,Z1757⟩,Z3456,(R (R Z4722 u120 120) u124 124)⟩,⟨⟨Z871,(R (R Z5538 u29 29) u53 53),Z871,Z871⟩,⟨(R u7 Z1996 7),(R (R Z6999 u28 28) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3868,(R (R Z4876 u45 45) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4926,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z910,(R (R (R Z5564 u29 29) u45 45) u124 124),Z910,Z910⟩,⟨Z2052,Z7613,Z2052,Z2052⟩,(R Z4040 u120 120)⟩,⟨⟨Z296,Z5042,Z296,Z296⟩,⟨(R u71 Z1167 71),(R Z5681 u45 45),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2560,(R Z4383 u29 29)⟩,⟨⟨Z485,(R (R Z5296 u112 112) u124 124),Z485,Z485⟩,⟨(R (R Z1579 u29 29) u63 63),(R (R Z5786 u120 120) u124 124),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,(R u121 Z2957 121),(R (R Z4596 u107 107) u112 112)⟩,⟨⟨Z683,(R Z5410 u124 124),Z683,Z683⟩,⟨(R u44 Z1827 44),(R u61 (R Z6195 u28 28) 61),(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z3611,(R Z4782 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4947,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1010 84),(R (R Z5590 u45 45) u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z4115 u124 124)⟩,⟨⟨(R u71 Z331 71),Z5203,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1268 121),(R Z5708 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2634 u49 49) u59 59),(R Z4432 u96 96)⟩,⟨⟨(R Z545 u107 107),(R Z5330 u29 29),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u65 Z1698 65),(R (R Z5807 u53 53) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u127 Z3255 127),(R (R Z4643 u45 45) u124 124)⟩,⟨⟨Z754,(R (R Z5474 u107 107) u112 112),Z754,Z754⟩,⟨Z1900,(R u61 (R Z6551 u28 28) 61),Z1900,Z1900⟩,Z3708,(R (R Z4829 u96 96) u107 107)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4982 u96 96) u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1067,(R (R (R Z5617 u45 45) u96 96) u107 107),Z1067,Z1067⟩,(R u44 Z2253 44),(R Z4246 u124 124)⟩,⟨⟨(R u1 Z398 1),(R (R Z5240 u96 96) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1328,(R (R Z5735 u112 112) u120 120),Z1328,Z1328⟩,Z2669,(R Z4482 u45 45)⟩,⟨⟨(R Z594 u108 108),(R Z5365 u45 45),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1741,(R (R (R Z5832 u45 45) u53 53) u120 120),Z1741,Z1741⟩,Z3375,(R Z4686 u124 124)⟩,⟨⟨(R u1 Z823 1),(R (R Z5515 u29 29) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6864,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3829,(R Z4859 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5019 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R (R Z5639 u53 53) u96 96),Z1105,Z1105⟩,(R (R Z2346 u110 110) u125 125),Z4290⟩,⟨⟨Z456,(R Z5274 u120 120),Z456,Z456⟩,⟨Z1393,(R Z5763 u45 45),Z1393,Z1393⟩,Z2831,(R Z4556 u107 107)⟩,⟨⟨Z646,(R (R Z5387 u107 107) u120 120),Z646,Z646⟩,⟨Z1762,(R (R Z5858 u53 53) u124 124),Z1762,Z1762⟩,Z3524,(R Z4737 u29 29)⟩,⟨⟨Z884,(R (R Z5543 u29 29) u45 45),Z884,Z884⟩,⟨(R u71 Z2013 71),(R Z7051 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R Z3996 u29 29),(R (R Z4881 u45 45) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4931,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5569 u29 29) u112 112) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R Z7650 u28 28) u116 116),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z4059⟩,⟨⟨(R u71 Z318 71),(R Z5048 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R (R Z5685 u45 45) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2586 u54 54) u58 58),(R (R Z4391 u29 29) u45 45)⟩,⟨⟨Z489,(R Z5304 u120 120),Z489,Z489⟩,⟨(R u127 Z1597 127),(R (R (R Z5792 u45 45) u53 53) u107 107),(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4603 u107 107)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5423 u29 29) u45 45),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u44 Z1836 44),(R u61 Z6271 61),(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z3616,(R Z4795 u53 53)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4952 u29 29),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5600 u45 45) u96 96),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R (R (R Z2188 u108 108) u110 110) u122 122),Z4206⟩,⟨⟨(R u7 Z337 7),(R Z5215 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),(R Z5715 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2655,(R (R Z4444 u96 96) u112 112)⟩,⟨⟨(R u44 Z550 44),(R (R Z5338 u29 29) u124 124),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u65 Z1704 65),(R (R (R Z5814 u107 107) u120 120) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3317,(R Z4655 u112 112)⟩,⟨⟨Z771,(R Z5482 u45 45),Z771,Z771⟩,⟨Z1908,(R Z6738 u28 28),Z1908,Z1908⟩,Z3763,(R (R Z4834 u53 53) u96 96)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4987 u53 53) u96 96),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1074,(R (R (R Z5622 u96 96) u107 107) u120 120),Z1074,Z1074⟩,(R u44 Z2258 44),(R Z4263 u96 96)⟩,⟨⟨(R u65 Z421 65),(R Z5250 u45 45),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5741 u124 124),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2677,Z4494⟩,⟨⟨(R Z598 u108 108),(R Z5371 u124 124),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1749,(R (R Z5839 u53 53) u112 112),Z1749,Z1749⟩,Z3388,(R Z4700 u120 120)⟩,⟨⟨(R u65 Z849 65),(R (R Z5523 u29 29) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1954,Z6902,Z1954,Z1954⟩,Z3858,(R Z4864 u53 53)⟩⟩,⟨⟨⟨Z267,(R (R Z5026 u107 107) u120 120),Z267,Z267⟩,⟨(R Z1125 u118 118),(R (R (R Z5650 u96 96) u120 120) u124 124),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u127 Z2443 127),(R Z4303 u120 120)⟩,⟨⟨Z470,(R Z5279 u107 107),Z470,Z470⟩,⟨(R u84 Z1434 84),(R Z5768 u112 112),(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2863,(R Z4563 u112 112)⟩,⟨⟨Z651,(R Z5392 u45 45),Z651,Z651⟩,⟨Z1794,(R (R (R Z5869 u53 53) u120 120) u124 124),Z1794,Z1794⟩,Z3533,Z4745⟩,⟨⟨Z895,(R (R Z5548 u29 29) u120 120),Z895,Z895⟩,⟨(R u71 Z2021 71),(R Z7192 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z4014 u107 107),(R (R Z4886 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4895 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z903 84),(R (R (R Z5555 u29 29) u53 53) u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2041,(R Z7256 u28 28),Z2041,Z2041⟩,(R Z4024 u112 112)⟩,⟨⟨Z289,(R (R Z5033 u45 45) u120 120),Z289,Z289⟩,⟨(R u7 Z1146 7),(R Z5668 u53 53),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2541 121),(R Z4359 u120 120)⟩,⟨⟨Z478,(R Z5286 u45 45),Z478,Z478⟩,⟨(R (R Z1495 u94 94) u125 125),Z5774,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2888,(R Z4573 u53 53)⟩,⟨⟨Z663,(R (R Z5399 u53 53) u112 112),Z663,Z663⟩,⟨(R Z1817 u107 107),(R u61 Z6059 61),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3566,(R Z4771 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4939 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z952 84),(R (R Z5575 u29 29) u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u121 Z2119 121),(R (R Z7768 u28 28) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z4082⟩,⟨⟨(R u71 Z324 71),(R Z5194 u29 29),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1198,Z5693,Z1198,Z1198⟩,(R (R Z2611 u118 118) u122 122),(R (R Z4408 u29 29) u53 53)⟩,⟨⟨Z503,(R Z5314 u96 96),Z503,Z503⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5798 u53 53) u107 107) u112 112),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u128 (R u127 Z3242 127) 128),(R Z4625 u45 45)⟩,⟨⟨(R u71 Z736 71),(R (R Z5436 u96 96) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1866 u108 108),(R u61 Z6371 61),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z3649,(R (R Z4817 u29 29) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4968 u29 29),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1051,(R (R Z5609 u45 45) u96 96),Z1051,Z1051⟩,(R u44 Z2246 44),(R Z4221 u45 45)⟩,⟨⟨(R u71 Z363 71),(R (R Z5228 u29 29) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1288,(R (R Z5723 u107 107) u124 124),Z1288,Z1288⟩,(R Z2661 u116 116),(R (R Z4463 u96 96) u124 124)⟩,⟨⟨(R u44 Z561 44),(R (R Z5345 u96 96) u112 112),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1724,(R Z5823 u45 45),Z1724,Z1724⟩,Z3326,(R (R Z4667 u112 112) u124 124)⟩,⟨⟨Z785,(R Z5496 u120 120),Z785,Z785⟩,⟨Z1920,(R Z6783 u28 28),Z1920,Z1920⟩,Z3783,(R Z4845 u53 53)⟩⟩,⟨⟨⟨Z194,(R Z5009 u120 120),Z194,Z194⟩,⟨Z1082,(R (R (R Z5628 u45 45) u53 53) u96 96),Z1082,Z1082⟩,Z2332,Z4275⟩,⟨⟨(R u65 Z430 65),(R Z5266 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z5755 u107 107),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,Z2761,Z4514⟩,⟨⟨Z629,(R Z5379 u120 120),Z629,Z629⟩,⟨Z1754,(R (R (R Z5847 u53 53) u112 112) u120 120),Z1754,Z1754⟩,Z3452,(R (R Z4714 u53 53) u124 124)⟩,⟨⟨Z859,(R (R Z5533 u29 29) u107 107),Z859,Z859⟩,⟨(R (R Z1976 u110 110) u118 118),Z6966,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3863,(R (R Z4872 u53 53) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4921,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,(R (R Z5560 u29 29) u45 45),Z907,Z907⟩,⟨Z2047,(R Z7523 u28 28),Z2047,Z2047⟩,(R Z4034 u53 53)⟩,⟨⟨Z293,(R (R Z5038 u53 53) u112 112),Z293,Z293⟩,⟨(R u71 Z1161 71),(R (R Z5676 u53 53) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 Z2548 121),(R Z4379 u29 29)⟩,⟨⟨Z482,(R (R Z5290 u45 45) u124 124),Z482,Z482⟩,⟨Z1553,(R Z5780 u120 120),Z1553,Z1553⟩,(R (R Z2904 u54 54) u64 64),(R Z4579 u120 120)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5405 u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u44 Z1823 44),(R u61 Z6111 61),(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z3572,Z4778⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4944 u45 45),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1001 84),(R (R (R Z5582 u29 29) u53 53) u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2136,(R Z7848 u116 116),Z2136,Z2136⟩,Z4097⟩,⟨⟨(R u71 Z328 71),(R Z5200 u45 45),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1220 84),(R Z5700 u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2620,(R (R Z4415 u29 29) u124 124)⟩,⟨⟨(R Z541 u107 107),(R Z5324 u120 120),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u65 Z1692 65),(R (R Z5803 u53 53) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u128 (R u127 Z3246 127) 128),(R (R Z4639 u45 45) u120 120)⟩,⟨⟨(R u71 Z745 71),Z5458,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1870 u108 108) u116 116),(R u61 (R Z6495 u28 28) 61),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,Z3675,(R (R Z4824 u29 29) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4972 u29 29) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1058,(R (R Z5613 u53 53) u96 96),Z1058,Z1058⟩,(R u44 Z2250 44),(R Z4240 u53 53)⟩,⟨⟨(R u71 Z368 71),(R Z5237 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5729 u45 45) u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2665,(R Z4478 u107 107)⟩,⟨⟨Z575,(R Z5355 u45 45),Z575,Z575⟩,⟨Z1734,(R (R Z5828 u45 45) u53 53),Z1734,Z1734⟩,Z3351,(R Z4682 u120 120)⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R (R Z5512 u29 29) u96 96) u107 107),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1937,Z6856,Z1937,Z1937⟩,Z3825,Z4853⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5015,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5634 u53 53) u96 96) u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R (R Z2342 u110 110) u125 125),(R Z4285 u112 112)⟩,⟨⟨Z446,Z5271,Z446,Z446⟩,⟨Z1389,(R (R Z5759 u107 107) u124 124),Z1389,Z1389⟩,(R (R Z2770 u118 118) u125 125),Z4531⟩,⟨⟨Z637,(R Z5384 u107 107),Z637,Z637⟩,⟨Z1758,(R Z5854 u120 120),Z1758,Z1758⟩,Z3469,(R (R Z4723 u120 120) u124 124)⟩,⟨⟨Z873,(R (R Z5539 u29 29) u120 120),Z873,Z873⟩,⟨(R u7 Z1997 7),Z7017,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3875,(R Z4877 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4927,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z915,(R (R Z5566 u29 29) u112 112),Z915,Z915⟩,⟨Z2057,(R Z7625 u116 116),Z2057,Z2057⟩,(R Z4042 u124 124)⟩,⟨⟨Z297,(R Z5043 u53 53),Z297,Z297⟩,⟨(R u71 Z1169 71),(R Z5682 u45 45),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R (R Z2581 u49 49) u54 54) u58 58),(R Z4384 u29 29)⟩,⟨⟨Z486,(R Z5299 u53 53),Z486,Z486⟩,⟨(R u127 Z1592 127),(R (R (R Z5789 u45 45) u107 107) u112 112),(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u121 Z2961 121),(R Z4598 u107 107)⟩,⟨⟨(R Z700 u110 110),(R (R Z5413 u53 53) u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1830,(R u61 Z6199 61),Z1830,Z1830⟩,Z3613,(R Z4785 u29 29)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4948 u53 53),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1013 84),(R (R Z5594 u53 53) u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R (R (R Z2185 u108 108) u110 110) u122 122),Z4191⟩,⟨⟨(R u71 Z332 71),(R Z5206 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1270 121),(R Z5710 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2635 u49 49) u59 59),(R (R Z4434 u96 96) u107 107)⟩,⟨⟨Z546,(R (R Z5332 u29 29) u45 45),Z546,Z546⟩,⟨(R u65 Z1700 65),(R (R Z5808 u107 107) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u127 Z3256 127),(R (R Z4644 u45 45) u124 124)⟩,⟨⟨Z758,(R Z5476 u107 107),Z758,Z758⟩,⟨Z1902,(R (R u61 (R Z6563 u28 28) 61) u116 116),Z1902,Z1902⟩,Z3713,(R (R Z4830 u45 45) u96 96)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4983 u45 45) u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1070,(R (R (R Z5618 u96 96) u107 107) u112 112),Z1070,Z1070⟩,(R u44 Z2254 44),(R Z4247 u124 124)⟩,⟨⟨(R (R Z410 u25 25) u41 41),(R (R Z5243 u53 53) u96 96),(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5736 u112 112) u124 124),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,Z2671,(R Z4483 u45 45)⟩,⟨⟨(R Z595 u108 108),(R Z5366 u112 112),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1743,(R (R (R Z5833 u45 45) u53 53) u124 124),Z1743,Z1743⟩,Z3382,(R Z4688 u124 124)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5517 u29 29) u53 53) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6867 u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3830,(R Z4861 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5022 u107 107) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,(R (R Z5641 u96 96) u124 124),Z1108,Z1108⟩,(R Z2347 u125 125),Z4291⟩,⟨⟨Z459,(R Z5275 u124 124),Z459,Z459⟩,⟨(R u84 Z1422 84),(R (R Z5764 u45 45) u53 53),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2832,(R Z4558 u45 45)⟩,⟨⟨Z647,(R (R Z5388 u107 107) u124 124),Z647,Z647⟩,⟨Z1773,(R (R Z5860 u120 120) u124 124),Z1773,Z1773⟩,Z3528,(R Z4738 u96 96)⟩,⟨⟨(R u84 Z891 84),(R (R Z5544 u29 29) u112 112),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u71 Z2016 71),(R Z7058 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z4002,(R Z4883 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4932,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z945 84),(R (R (R Z5570 u29 29) u112 112) u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z7734 u28 28),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,(R Z4067 u29 29)⟩,⟨⟨(R u71 Z319 71),(R Z5049 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,(R Z5688 u112 112),Z1182,Z1182⟩,Z2596,(R (R Z4392 u29 29) u45 45)⟩,⟨⟨Z490,(R Z5305 u124 124),Z490,Z490⟩,⟨(R Z1600 u96 96),(R (R (R Z5793 u45 45) u107 107) u120 120),(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u127 (R u121 Z3055 121) 127),(R (R Z4606 u53 53) u107 107)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5425 u29 29),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u44 Z1838 44),(R u61 Z6307 61),(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z3617,(R Z4797 u124 124)⟩⟩,⟨⟨⟨Z87,Z4956,Z87,Z87⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5601 u96 96) u112 112),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u44 Z2198 44),Z4207⟩,⟨⟨(R u7 Z340 7),Z5216,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),(R (R Z5717 u45 45) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2656,(R Z4447 u96 96)⟩,⟨⟨Z551,(R Z5341 u96 96),Z551,Z551⟩,⟨Z1706,(R (R Z5817 u45 45) u112 112),Z1706,Z1706⟩,Z3319,(R (R Z4658 u53 53) u112 112)⟩,⟨⟨Z774,(R (R Z5485 u45 45) u120 120),Z774,Z774⟩,⟨Z1909,(R Z6746 u116 116),Z1909,Z1909⟩,Z3776,(R (R Z4835 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4988 u96 96) u120 120),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1075,(R (R (R Z5623 u96 96) u107 107) u124 124),Z1075,Z1075⟩,(R u44 Z2259 44),Z4266⟩,⟨⟨(R u65 Z422 65),(R Z5251 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5744 u120 120),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,Z2678,(R Z4498 u53 53)⟩,⟨⟨Z599,(R Z5373 u107 107),Z599,Z599⟩,⟨Z1750,(R (R Z5840 u112 112) u120 120),Z1750,Z1750⟩,Z3390,(R Z4702 u124 124)⟩,⟨⟨(R u65 Z851 65),(R (R Z5524 u29 29) u45 45),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1957,(R Z6922 u28 28),Z1957,Z1957⟩,Z3859,(R Z4866 u124 124)⟩⟩,⟨⟨⟨Z270,(R (R Z5027 u107 107) u124 124),Z270,Z270⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5655 u45 45),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R (R Z2449 u107 107) u112 112),(R Z4304 u120 120)⟩,⟨⟨Z472,(R Z5280 u107 107),Z472,Z472⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5769 u112 112),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,Z2864,(R Z4564 u112 112)⟩,⟨⟨Z652,(R (R Z5394 u45 45) u120 120),Z652,Z652⟩,⟨(R Z1813 u107 107),(R u61 (R Z5991 u28 28) 61),(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z3534,(R Z4747 u53 53)⟩,⟨⟨Z897,(R (R Z5549 u29 29) u124 124),Z897,Z897⟩,⟨(R u71 Z2022 71),(R Z7200 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z4016 u107 107),(R (R Z4887 u112 112) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20964 ok20964)
