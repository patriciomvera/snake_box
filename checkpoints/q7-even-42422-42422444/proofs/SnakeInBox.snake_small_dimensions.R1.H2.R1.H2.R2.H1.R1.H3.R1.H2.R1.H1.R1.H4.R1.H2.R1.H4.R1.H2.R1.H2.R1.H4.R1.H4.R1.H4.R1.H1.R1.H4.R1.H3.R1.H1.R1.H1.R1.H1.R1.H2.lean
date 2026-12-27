import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s35910 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 675621310113693716) (lf 57349)) (node (lf 15369281699) (lf 117656804900950) (lf 15369281699) (lf 15369281699)) (node (lf 57729796874309) (lf 1116987273641852972) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407277777123) (lf 1035944470984310868) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 13490069641) (lf 3260783) (lf 8560036930209727168534) (lf 13490069641)) (node (lf 97318390243469) (lf 918828887084204056) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 1053941276368257076) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574823) (lf 1053967664647323748) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10403094675) (lf 918820090991050763) (lf 936853181466918944) (lf 10403094675)) (node (lf 31339772698647) (lf 1008923970718318616) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832804037) (lf 1053942376819408950) (lf 14832804037) (lf 14832804037)) (node (lf 16577650871) (lf 6272568599774962565128) (lf 16577650871) (lf 16577650871))) (node (node (lf 1286173) (lf 963875882433953856) (lf 8191291210914331230250) (lf 1286173)) (node (lf 35738356162593) (lf 8486457122796149047324) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364418591) (lf 8412724213885960978504) (lf 69825364418591) (lf 69825364418591)) (node (lf 3277079) (lf 1044909887320539144) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597573) (lf 3457357) (lf 882786895388737556) (lf 1597573)) (node (lf 11745419427) (lf 123154363039840) (lf 11745419427) (lf 11745419427)) (node (lf 1044949476249731208) (lf 8043645206227906461748) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 66528037642343) (lf 8634085150467459645526) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112710479126669) (lf 3219847) (lf 8560145016600784257046) (lf 112710479126669)) (node (lf 16040452267) (lf 864791188308672536) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192783) (lf 7527172402059630149686) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913489) (lf 134699301666824) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516339626131) (lf 1053936877918584843) (lf 765702100364902436) (lf 99516339626131)) (node (lf 35737953558581) (lf 1053967664244621336) (lf 35737953558581) (lf 35737953558581)) (node (lf 16577650839) (lf 954868682575216704) (lf 16577650839) (lf 16577650839)) (node (lf 8523735103) (lf 74770549047304) (lf 8523735103) (lf 8523735103))) (node (node (lf 990878240020267148) (lf 1008916274136809483) (lf 1071964470836232248) (lf 990878240020267148)) (node (lf 14161633475) (lf 1026906484464451612) (lf 14161633475) (lf 14161633475)) (node (lf 6510223393) (lf 7896161338824648720460) (lf 6510223393) (lf 6510223393)) (node (lf 3211553) (lf 666609715362562060) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1409392645) (lf 3473751) (lf 7674728321559367811092) (lf 1409392645)) (node (lf 15637815433) (lf 126452293746699) (lf 15637815433) (lf 15637815433)) (node (lf 8634058124478226456714) (lf 8486421107193269551156) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16712016101) (lf 8486511200076538052698) (lf 16712016101) (lf 16712016101))) (node (node (lf 1433739) (lf 105557411430411) (lf 747682203089240090) (lf 1433739)) (node (lf 1466419) (lf 1008911876090232856) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 8265096208204882935862) (lf 123709085556881) (lf 123709085556881)) (node (lf 1666396739890462770) (lf 134704133701688) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 47830836387863) (lf 981883680853491723) (lf 8781559996377811468324) (lf 47830836387863)) (node (lf 12819259547) (lf 774704905331245084) (lf 12819259547) (lf 12819259547)) (node (lf 136353804878024) (lf 8634103152771341254720) (lf 136353804878024) (lf 136353804878024)) (node (lf 3252619) (lf 7231871349203642138632) (lf 3252619) (lf 3252619))) (node (node (lf 35736342732825) (lf 954875276826345483) (lf 8560172060188781084734) (lf 35736342732825)) (node (lf 125907571876035) (lf 7379562415175108132908) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007331) (lf 8486529206778466173004) (lf 15504007331) (lf 15504007331)) (node (lf 3440941) (lf 8781343810401557757964) (lf 3440941) (lf 3440941)))) (node (node (node (lf 73735) (lf 3457381) (lf 82467130441750) (lf 73735)) (node (lf 8633859947400709554314) (lf 774704900767711256) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713566560397) (lf 8265123228703135580212) (lf 112713566560397) (lf 112713566560397)) (node (lf 129207851638955) (lf 1117012562812010586) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5436219409) (lf 125353386082328) (lf 1044919782925189146) (lf 5436219409)) (node (lf 1387139475112869924) (lf 981896874993221656) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14295916691) (lf 9150566945342316298294) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 7231754255613330292744) (lf 2023543) (lf 2023543))) (node (node (lf 31337759301641) (lf 963870381587218443) (lf 882796791127900198) (lf 31337759301641)) (node (lf 12685058205) (lf 8412535038512355262492) (lf 12685058205) (lf 12685058205)) (node (lf 15101305051) (lf 9150503904843137646664) (lf 15101305051) (lf 15101305051)) (node (lf 3244301) (lf 909801896486043656) (lf 3244301) (lf 3244301))) (node (node (lf 11476967587) (lf 1053958868151468043) (lf 8191291228506517274698) (lf 11476967587)) (node (lf 47834058006599) (lf 963864885774172204) (lf 47834058006599) (lf 47834058006599)) (node (lf 130307497435301) (lf 8265123246295321624660) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359031) (lf 882782497342423052) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548869) (lf 3293511) (lf 675621312663830548) (lf 548869)) (node (lf 15369347237) (lf 119856096477274) (lf 15369347237) (lf 15369347237)) (node (lf 12101532530700077023300) (lf 7379517383576880857140) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 131407143526567) (lf 1117009263874408532) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 352267) (lf 3482023) (lf 7010555464011580047382) (lf 352267)) (node (lf 130303739076749) (lf 94566456066072) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 98964503134260) (lf 6375989323) (lf 6375989323)) (node (lf 13503584177088541573222) (lf 1117018060370149476) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 12013723795) (lf 981870486713761803) (lf 936856480001851424) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 1008926169741606936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 7822320312737077985344) (lf 1761367) (lf 1761367)) (node (lf 8121032761) (lf 675614715594063880) (lf 8121032761) (lf 8121032761))) (node (node (lf 18143888187405) (lf 1116998269764829248) (lf 1071953475719856176) (lf 18143888187405)) (node (lf 106115624304816) (lf 8043744272225569259548) (lf 106115624304816) (lf 106115624304816)) (node (lf 123710025195727) (lf 1026930673720262728) (lf 123710025195727) (lf 123710025195727)) (node (lf 3490073) (lf 8560226073697495678984) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1204363) (lf 3211601) (lf 8191093040436098662420) (lf 1204363)) (node (lf 15503646887) (lf 125351842578443) (lf 15503646887) (lf 15503646887)) (node (lf 99740291179273090748661770) (lf 864790092018352180) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454227529) (lf 8486529212276024311894) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7527046280383705464964) (lf 109960223064075) (lf 7674728322658879438870) (lf 7527046280383705464964)) (node (lf 8781505959783715651750) (lf 963870381587218456) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192777) (lf 900819988549009462) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856716849) (lf 1103478675661520916) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108525670533) (lf 94566456066059) (lf 8781442902787499622436) (lf 117108525670533)) (node (lf 66524816023607) (lf 126451354222616) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101255893) (lf 963875881829974080) (lf 15101255893) (lf 15101255893)) (node (lf 1040497) (lf 936823494652723208) (lf 1040497) (lf 1040497))) (node (node (lf 990895282651824268) (lf 1035937874518523976) (lf 127550328717368) (lf 990895282651824268)) (node (lf 55531042021443) (lf 1053928082228723740) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101305041) (lf 9150539935839179931724) (lf 15101305041) (lf 15101305041)) (node (lf 3195173) (lf 8559955859918876213260) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3440987) (lf 1044916484390305812) (lf 4630814725)) (node (lf 127554490237064) (lf 1117021358502264843) (lf 127554490237064) (lf 127554490237064)) (node (lf 44535388921925) (lf 7896161325630509187124) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925227) (lf 8486529214475047567450) (lf 1925227) (lf 1925227))) (node (node (lf 1695919) (lf 112155286503435) (lf 738675005982015514) (lf 1695919)) (node (lf 12282405043) (lf 105561572507672) (lf 12282405043) (lf 12282405043)) (node (lf 941365585509941392) (lf 954863184077553718) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007219) (lf 134704133701702) (lf 2007219) (lf 2007219))) (node (node (lf 84023517546408279848181766) (lf 1035926879402246196) (lf 7010555472807673069606) (lf 84023517546408279848181766)) (node (lf 104466222563482) (lf 7896017197248293535772) (lf 104466222563482) (lf 104466222563482)) (node (lf 52232909840411) (lf 1035933474928508992) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 8191102041038283653128) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293657) (lf 1026932874555457612) (lf 936856480001867844) (lf 53330676293657)) (node (lf 125908377215173) (lf 7527172396562072010796) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 1035940072937799756) (lf 1876069) (lf 1876069)) (node (lf 3178801) (lf 738667308461096972) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122439) (lf 3408231) (lf 909809593067241494) (lf 1122439)) (node (lf 24741897609229) (lf 900805692213133336) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323589) (lf 981883683269722164) (lf 130306155323589) (lf 130306155323589)) (node (lf 1062978719843958954) (lf 1026943868799320160) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 11879456905) (lf 9060614168) (lf 855775192826560544) (lf 11879456905)) (node (lf 1387139475112755220) (lf 112157702848536) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14698569923) (lf 8634085132875273601078) (lf 14698569923) (lf 14698569923)) (node (lf 8121147447) (lf 5534689829625983565832) (lf 8121147447) (lf 8121147447))) (node (node (lf 31338296188937) (lf 1026920779659116598) (lf 936839987327451174) (lf 31338296188937)) (node (lf 69823350956063) (lf 7379562406379015110684) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305045) (lf 9150539933640156676168) (lf 15101305045) (lf 15101305045)) (node (lf 3162383) (lf 1071931485487300616) (lf 3162383) (lf 3162383))) (node (node (lf 12013854883) (lf 116557293273172) (lf 8781695136252470034526) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 9150566939844758159404) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074083391570215076) (lf 9150566961834990714964) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227961) (lf 1071933684510556172) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 286739) (lf 3490121) (lf 8559964871516177481748) (lf 286739)) (node (lf 125906229436549) (lf 1035951068658057312) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912455598217) (lf 8264961099116549947444) (lf 114912455598217) (lf 114912455598217)) (node (lf 1071984270166999206) (lf 8412697199984778100822) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1400971) (lf 3506547) (lf 82468070162454) (lf 1400971)) (node (lf 8707709974640019669132) (lf 954862082686615576) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449862223) (lf 7822284278442500816950) (lf 7449862223) (lf 7449862223)) (node (lf 131407411994831) (lf 126452293828710) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7748434236364146507923) (lf 85770362912779) (lf 114354578571296) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 1117012562409111576) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641372183) (lf 8486403099391829803072) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007277) (lf 8559964864919107715080) (lf 2007277) (lf 2007277))) (node (node (lf 1279038238836817932) (lf 918844284206678088) (lf 104458302767160) (lf 1279038238836817932)) (node (lf 12953551024) (lf 8265123215508996046876) (lf 12953551024) (lf 12953551024)) (node (lf 123160269373654) (lf 1035937872975020104) (lf 123160269373654) (lf 123160269373654)) (node (lf 3244315) (lf 666609712812425228) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3391829) (lf 882786895388934164) (lf 1597587)) (node (lf 11208532105) (lf 125352782102539) (lf 11208532105) (lf 11208532105)) (node (lf 120410282221763) (lf 900818889037381684) (lf 120410282221763) (lf 120410282221763)) (node (lf 13282196222757368004680) (lf 1035945570495938646) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 253969) (lf 94560952975371) (lf 936831191234428950) (lf 253969)) (node (lf 1369155862660481040) (lf 1035927976698888216) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 101553901350691461298487312) (lf 8043699250522946633782) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7583965233) (lf 134700240994326) (lf 7583965233) (lf 7583965233))) (node (node (lf 954848892909928580) (lf 900818890580885556) (lf 999889283538419748) (lf 954848892909928580)) (node (lf 66524279119897) (lf 128651317035032) (lf 66524279119897) (lf 66524279119897)) (node (lf 16711950551) (lf 981890279399964736) (lf 16711950551) (lf 16711950551)) (node (lf 991329) (lf 738665109437841416) (lf 991329) (lf 991329))) (node (node (lf 6375612447) (lf 109960223391816) (lf 999913472794427448) (lf 6375612447)) (node (lf 55531042086981) (lf 7822230229749414133804) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 8486466156383682871372) (lf 7181475939) (lf 7181475939)) (node (lf 3227943) (lf 7231799293808627335180) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221568645) (lf 3162463) (lf 8560289130689348747284) (lf 13221568645)) (node (lf 1342096881098178570) (lf 136347495825419) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 1495239061920104516) (lf 954862084565925940) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1630363545428901930) (lf 8634112174264247173210) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 2214731789) (lf 117656804573208) (lf 882790193923817498) (lf 2214731789)) (node (lf 1499315) (lf 1008916274136809496) (lf 1499315) (lf 1499315)) (node (lf 1728595) (lf 8412679167994082541622) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 1103509466014089296) (lf 1859795) (lf 1859795))) (node (node (lf 117657878806662) (lf 1116991672963498036) (lf 91264163184678) (lf 117657878806662)) (node (lf 1581245) (lf 9150395794262824747036) (lf 1581245) (lf 1581245)) (node (lf 1558295504352788506) (lf 1116998268758130752) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178761) (lf 7453250292487068925960) (lf 3178761) (lf 3178761))) (node (node (lf 87046201075363972919787536) (lf 112159515082828) (lf 8560226106682844512324) (lf 87046201075363972919787536)) (node (lf 117111747289221) (lf 8412634126500250615852) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603338648727339044) (lf 1117004865827897420) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3309873) (lf 765688907164893196) (lf 3309873) (lf 3309873)))) (node (node (node (lf 40133852209157) (lf 3342697) (lf 1071939182068498454) (lf 40133852209157)) (node (lf 1351104630041640972) (lf 1008892084880637976) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8707854109071898132676) (lf 1008905281033994292) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726061) (lf 1053965466563592288) (lf 15906726061) (lf 15906726061))) (node (node (lf 1204243) (lf 9060728856) (lf 104457765847072) (lf 1204243)) (node (lf 1098981675319574676) (lf 1008922871206674456) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 46734814781461) (lf 8634103147273783115830) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798679) (lf 666607515399782408) (lf 7986798679) (lf 7986798679))) (node (node (lf 10404098780955983101962) (lf 100063074762763) (lf 8560289140584953397286) (lf 10404098780955983101962)) (node (lf 12953575607) (lf 8486367050803601473564) (lf 12953575607) (lf 12953575607)) (node (lf 14832803997) (lf 963880278936961096) (lf 14832803997) (lf 14832803997)) (node (lf 3293455) (lf 882780298453483528) (lf 3293455) (lf 3293455))) (node (node (lf 8338730055520019054755) (lf 1008923973335646294) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768159698950) (lf 9150593961442522431532) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029942616103) (lf 1008922873220038740) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244351) (lf 8560172032700990390284) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1106053) (lf 3260747) (lf 693635711173345300) (lf 1106053)) (node (lf 1324087979878400006) (lf 123154631360608) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 15638077641) (lf 819754096684089396) (lf 15638077641) (lf 15638077641)) (node (lf 1908841) (lf 9150566962934502342742) (lf 1908841) (lf 1908841))) (node (node (lf 42334217805837) (lf 3408249) (lf 1044917583901818902) (lf 42334217805837)) (node (lf 12819243183) (lf 1035926877187244056) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 8412580088802280210486) (lf 14966972619) (lf 14966972619)) (node (lf 131407344681134) (lf 1117021358905032810) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 46732801155093) (lf 954857684640038923) (lf 999913472794427424) (lf 46732801155093)) (node (lf 1107989974220161174) (lf 1053965465221333016) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14967038163) (lf 9150503900445091135552) (lf 14967038163) (lf 14967038163)) (node (lf 1941693) (lf 693629113164054536) (lf 1941693) (lf 1941693))) (node (node (lf 121506572230805) (lf 963880280480464968) (lf 909834881834975288) (lf 121506572230805)) (node (lf 5033746499) (lf 8486511165991677591580) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 1053952272424058952) (lf 1843297) (lf 1843297)) (node (lf 3473693) (lf 6493920523659648335884) (lf 3473693) (lf 3473693)))) (node (node (node (lf 872488965) (lf 3539285) (lf 999880487445397524) (lf 872488965)) (node (lf 15637733513) (lf 126451354222603) (lf 15637733513) (lf 15637733513)) (node (lf 129207314800843) (lf 7896125296833490157620) (lf 129207314800843) (lf 129207314800843)) (node (lf 136904835915977) (lf 1117010363386036310) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1187979) (lf 100064618266648) (lf 7674755344256643710998) (lf 1187979)) (node (lf 12953460911) (lf 918839882200645656) (lf 12953460911) (lf 12953460911)) (node (lf 123709085573325) (lf 918834387058524214) (lf 123709085573325) (lf 123709085573325)) (node (lf 974899) (lf 134701180715044) (lf 974899) (lf 974899))) (node (node (lf 954862087519248516) (lf 954862082686615563) (lf 882795691616272420) (lf 954862087519248516)) (node (lf 12819341483) (lf 6641602571436743295004) (lf 12819341483) (lf 12819341483)) (node (lf 16711852233) (lf 8634085138372831739968) (lf 16711852233) (lf 16711852233)) (node (lf 794689) (lf 8191093033839028895752) (lf 794689) (lf 794689))) (node (node (lf 4228112407) (lf 1117002666804314123) (lf 1071978764487606328) (lf 4228112407)) (node (lf 97926681079912863791333380) (lf 8264961094718503436332) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789635) (lf 9150566957436944203852) (lf 15369789635) (lf 15369789635)) (node (lf 3162411) (lf 6272586616372495335436) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 693636809745448982) (lf 11074183301)) (node (lf 15772000427) (lf 9329164400) (lf 15772000427) (lf 15772000427)) (node (lf 114912724082885) (lf 8412679166894570913844) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307900137643) (lf 9150639022727563657306) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 3288473609) (lf 119852807421963) (lf 882790194058133530) (lf 3288473609)) (node (lf 1466515) (lf 1117002666804314136) (lf 1466515) (lf 1466515)) (node (lf 5839151123) (lf 963870384271835190) (lf 5839151123) (lf 5839151123)) (node (lf 2040053) (lf 5682227753418909384712) (lf 2040053) (lf 2040053))) (node (node (lf 13745439023113) (lf 900819985864507403) (lf 1044926379994841126) (lf 13745439023113)) (node (lf 12953559221) (lf 7822239228152575868956) (lf 12953559221) (lf 12953559221)) (node (lf 999920078253867162) (lf 7896125307828606435400) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293449) (lf 8781442887394336833544) (lf 3293449) (lf 3293449))) (node (node (lf 2886000675) (lf 981901273039798283) (lf 999913472794427462) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 8043735273822407524396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 125909316706469) (lf 8634040113371674230868) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424565) (lf 792710503989641228) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740205143286557491204) (lf 3506539) (lf 747680005273993238) (lf 9740205143286557491204)) (node (lf 97318390292621) (lf 1116978477548142616) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 1026919679543509044) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1067481769849749676) (lf 8634112179761805312100) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5570207763) (lf 819740897712504843) (lf 114354578456608) (lf 5570207763)) (node (lf 1499191) (lf 116555749425176) (lf 1499191) (lf 1499191)) (node (lf 1531270608053633044) (lf 1035927977370370102) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130775) (lf 8191020976244990836744) (lf 16712130775) (lf 16712130775))) (node (node (lf 120407060603027) (lf 900825487650652224) (lf 8781442906086034505770) (lf 120407060603027)) (node (lf 105565935550638) (lf 8412634117704157593628) (lf 105565935550638) (lf 105565935550638)) (node (lf 69825498701915) (lf 8634058121173113978952) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227925) (lf 8560172030501967134728) (lf 3227925) (lf 3227925))) (node (node (lf 55528894341157) (lf 1035945571368353878) (lf 55528894341157) (lf 55528894341157)) (node (lf 40136939708425) (lf 1026915281496997932) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029808136231) (lf 1026937271729553492) (lf 61029808136231) (lf 61029808136231)) (node (lf 3547567) (lf 8781559983183671934988) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 6124994653782087483412) (lf 90117)) (node (lf 125905692565667) (lf 117656200593419) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120437257) (lf 94566456623148) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608643239) (lf 1053958868554301524) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 900799099506311300) (lf 3285391) (lf 8781397859094644441110) (lf 900799099506311300)) (node (lf 130304007577765) (lf 954857684640038936) (lf 130304007577765) (lf 130304007577765)) (node (lf 6376005711) (lf 9150639001836842729524) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324327) (lf 1053967665586847844) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12013707411) (lf 954848888546885643) (lf 1044939574134423584) (lf 12013707411)) (node (lf 34638307581975) (lf 1026938369496236056) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832803989) (lf 1116992771199991862) (lf 14832803989) (lf 14832803989)) (node (lf 1117028512710705334) (lf 675614714654539784) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 18143888236565) (lf 1008911878707740736) (lf 882802288551723056) (lf 18143888236565)) (node (lf 35737953509409) (lf 954848890426392604) (lf 35737953509409) (lf 35737953509409)) (node (lf 105784551419033653416149022) (lf 1008916275210747976) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293463) (lf 1071931485487415304) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204359) (lf 3490125) (lf 81368558338068) (lf 1204359)) (node (lf 12282290339) (lf 123153758814219) (lf 12282290339) (lf 12282290339)) (node (lf 1663051) (lf 8265006135112823734324) (lf 1663051) (lf 1663051)) (node (lf 62129454243913) (lf 1008923971792142422) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 112711552966797) (lf 3416479) (lf 8781505945485701529622) (lf 112711552966797)) (node (lf 12819226791) (lf 900819985864507416) (lf 12819226791) (lf 12819226791)) (node (lf 53331750395977) (lf 8043681236124437119030) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913457) (lf 1103509461182251016) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108525670547) (lf 94565516541963) (lf 7453250307880231714852) (lf 117108525670547)) (node (lf 31339772813337) (lf 125351842578456) (lf 31339772813337) (lf 31339772813337)) (node (lf 122609976631447) (lf 8043744292016778559552) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523604031) (lf 855758700152094728) (lf 8523604031) (lf 8523604031))) (node (node (lf 990895282651873428) (lf 1026930675263766600) (lf 111055641034808) (lf 990895282651873428)) (node (lf 15235375299) (lf 1026906485403975708) (lf 15235375299) (lf 15235375299)) (node (lf 15101321437) (lf 8043735291414593568844) (lf 15101321437) (lf 15101321437)) (node (lf 3244321) (lf 7453151215494289850380) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483134469) (lf 3490135) (lf 8191237155624174780436) (lf 2483134469)) (node (lf 96768164659336) (lf 126453166358630) (lf 96768164659336) (lf 96768164659336)) (node (lf 8634058123378647646346) (lf 918833287546896436) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15638241481) (lf 8634085152666482901082) (lf 15638241481) (lf 15638241481))) (node (node (lf 1695883) (lf 105562444922904) (lf 84666153697306) (lf 1695883)) (node (lf 3691421747) (lf 1026926274868150296) (lf 3691421747) (lf 3691421747)) (node (lf 123709085524113) (lf 8412670160794827784246) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023669) (lf 134705744511032) (lf 2023669) (lf 2023669))) (node (node (lf 47832447000599) (lf 1008905281637974068) (lf 8191291207615796346916) (lf 47832447000599)) (node (lf 12819194011) (lf 6715425576528734748700) (lf 12819194011) (lf 12819194011)) (node (lf 136354475983048) (lf 1026926275673751616) (lf 136354475983048) (lf 136354475983048)) (node (lf 3293443) (lf 747672309632122888) (lf 3293443) (lf 3293443))) (node (node (lf 53328528777241) (lf 963882476215304203) (lf 936853181466984510) (lf 53328528777241)) (node (lf 117111747289283) (lf 8043645201829859950636) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772442819) (lf 1026932872743518284) (lf 15772442819) (lf 15772442819)) (node (lf 3457325) (lf 76969572302860) (lf 3457325) (lf 3457325)))) (node (node (node (lf 188423) (lf 3506533) (lf 855766396733489174) (lf 188423)) (node (lf 1417261) (lf 810733698323546136) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 8412697181293080428596) (lf 121509793849485) (lf 121509793849485)) (node (lf 1071986469458690250) (lf 8486529217773582450784) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 9731940489) (lf 125351036649483) (lf 8560289133987883630618) (lf 9731940489)) (node (lf 1387139475112869908) (lf 1008918473160097816) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14698602707) (lf 981884782781349942) (lf 14698602707) (lf 14698602707)) (node (lf 8523817079) (lf 7453115184498247565320) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143619751945) (lf 981884780365135883) (lf 7674728331454972461094) (lf 18143619751945)) (node (lf 12684992669) (lf 8486322014807327686684) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 918844283602698312) (lf 14832853205) (lf 14832853205)) (node (lf 3260685) (lf 936823494652919816) (lf 3260685) (lf 3260685))) (node (node (lf 12013838499) (lf 116557293158484) (lf 8781650089261079969866) (lf 12013838499)) (node (lf 56630151028807) (lf 9150548925446248644652) (lf 56630151028807) (lf 56630151028807)) (node (lf 9003074085041039229124) (lf 8412697198885266473044) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408183) (lf 76970512023564) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 7453160227091591118868) (lf 155659)) (node (lf 12148056197) (lf 1117012563684425818) (lf 12148056197) (lf 12148056197)) (node (lf 12101532530700077006856) (lf 7822239241346715402292) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 135805726941351) (lf 116556689178708) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 614411) (lf 3359091) (lf 8781442895090918227990) (lf 614411)) (node (lf 6936768500368374268044) (lf 819754091852234776) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731147) (lf 1116991672091082804) (lf 7449731147) (lf 7449731147)) (node (lf 13503521126143666995278) (lf 9150639029324633423974) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 14161207443) (lf 1008892084880637963) (lf 999906875724562464) (lf 14161207443)) (node (lf 105015642841239) (lf 1026940568519524376) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232641470535) (lf 7896107289032050409536) (lf 52232641470535) (lf 52232641470535)) (node (lf 1693419988264484920) (lf 7453160220494521352200) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 10477894764999764770828) (lf 1116998270033264704) (lf 8560145030894435418160) (lf 10477894764999764770828)) (node (lf 12953567420) (lf 8412679153700431380508) (lf 12953567420) (lf 12953567420)) (node (lf 123710025162959) (lf 9150611991234194735176) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522841) (lf 8560289124092278980616) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335435) (lf 3244369) (lf 747678905762365460) (lf 1335435)) (node (lf 127005875298467) (lf 1117018059967332363) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385788735498) (lf 864790092957876276) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500738633) (lf 1026938370301657174) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7527046286980976582794) (lf 85770966892568) (lf 8191237156723686408214) (lf 7527046286980976582794)) (node (lf 1450033) (lf 981884780365135896) (lf 1450033) (lf 1450033)) (node (lf 62128917192721) (lf 9150485880549023481910) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584161873) (lf 134700106973204) (lf 7584161873) (lf 7584161873))) (node (node (lf 117110136348821) (lf 819754097288069172) (lf 882795691481956388) (lf 117110136348821)) (node (lf 66524279136281) (lf 126452293746712) (lf 66524279136281) (lf 66524279136281)) (node (lf 14430150857) (lf 8265123235300205346880) (lf 14430150857) (lf 14430150857)) (node (lf 1040481) (lf 999873890375434248) (lf 1040481) (lf 1040481))) (node (node (lf 2214846491) (lf 1035937874786959432) (lf 130849266253880) (lf 2214846491)) (node (lf 46734412161093) (lf 1116978477548830748) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709958095056) (lf 8043744298613848326220) (lf 123709958095056) (lf 123709958095056)) (node (lf 3309861) (lf 8781316788803793485836) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9463472261) (lf 3473755) (lf 8191264177221939052564) (lf 9463472261)) (node (lf 127555161342088) (lf 1117021359777448042) (lf 127555161342088) (lf 127555161342088)) (node (lf 44535388921869) (lf 8265096207105371308084) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076604459) (lf 8634103167064992415834) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 927837190414745734) (lf 116557292929048) (lf 7453223280784909303834) (lf 927837190414745734)) (node (lf 1482931) (lf 918844280247222296) (lf 1482931) (lf 1482931)) (node (lf 1008921229322190992) (lf 9150539923744552026166) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023651) (lf 134705073340486) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546408279781031942) (lf 98965107114036) (lf 8781442903887011250214) (lf 84023517546408279781031942)) (node (lf 104466222497946) (lf 8412526031313100505116) (lf 104466222497946) (lf 104466222497946)) (node (lf 1558297154224275530) (lf 1035933475868033088) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3416479) (lf 8781397851398063046664) (lf 3416479) (lf 3416479))) (node (node (lf 87045020344130017658339344) (lf 1035940073810214988) (lf 999906875724578884) (lf 87045020344130017658339344)) (node (lf 117111478853765) (lf 900814491930394668) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731139264581) (lf 1053954470507790412) (lf 57731139264581) (lf 57731139264581)) (node (lf 3211569) (lf 747674507715854348) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1237127) (lf 3457383) (lf 936831191234117654) (lf 1237127)) (node (lf 26941055082509) (lf 954848888546885656) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 8634085131775761973300) (lf 114912724033677) (lf 114912724033677)) (node (lf 1071985919098699946) (lf 1035951067114553440) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14026940553) (lf 7516389387) (lf 936839987327189024) (lf 14026940553)) (node (lf 99517816152213) (lf 1117004865827602456) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698569875) (lf 1008906379606097974) (lf 14698569875) (lf 14698569875)) (node (lf 8523800679) (lf 5682263782215928414216) (lf 8523800679) (lf 8523800679))) (node (node (lf 10330428900450345598996) (lf 1035927978913873974) (lf 999890383050162214) (lf 10330428900450345598996)) (node (lf 1432179870104207390) (lf 7822284264148849655836) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 15101305037) (lf 954873080621727816) (lf 15101305037) (lf 15101305037)) (node (lf 3211535) (lf 7231979435594699227144) (lf 3211535) (lf 3211535))) (node (node (lf 15235080355) (lf 116556688949259) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 8412724198492798189612) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041038983332) (lf 981901275455766612) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3277113) (lf 7453340366678639755276) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 548883) (lf 3162443) (lf 693635708623208468) (lf 548883)) (node (lf 8412526040113556504708) (lf 1053965465221333003) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638012101) (lf 8412535051706494795828) (lf 15638012101) (lf 15638012101)) (node (lf 1108013067185963174) (lf 8486484176279750525014) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1663115) (lf 3539315) (lf 909809593067438102) (lf 1663115)) (node (lf 8707709976289488437388) (lf 963869282075574296) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448523) (lf 7896071254737473241142) (lf 14027448523) (lf 14027448523)) (node (lf 131407344877774) (lf 1117019159881777254) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1220629) (lf 900814492534374444) (lf 122052099489824) (lf 1220629)) (node (lf 135802505322647) (lf 119855223881752) (lf 135802505322647) (lf 135802505322647)) (node (lf 12618104422856248672326) (lf 900825486107148352) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2007261) (lf 8781325793804024987656) (lf 2007261) (lf 2007261))) (node (node (lf 1279039888305586188) (lf 918844280247222283) (lf 936853181466918968) (lf 1279039888305586188)) (node (lf 1597507) (lf 8412697168098940895260) (lf 1597507) (lf 1597507)) (node (lf 123160269373646) (lf 9150620998433449492552) (lf 123160269373646) (lf 123160269373646)) (node (lf 3277083) (lf 6051198665889813790732) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3424597) (lf 81368558534676) (lf 1597603)) (node (lf 15637733541) (lf 125353654730852) (lf 15637733541) (lf 15637733541)) (node (lf 129206375243971) (lf 9150485879449511854132) (lf 129206375243971) (lf 129206375243971)) (node (lf 13282196226605860044872) (lf 1053959968065929302) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 647185) (lf 98965106622488) (lf 999881586957139990) (lf 647185)) (node (lf 11216124835161333661712) (lf 100063074762776) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 101553901350691461298454544) (lf 8265060179407863906358) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488242360368) (lf 134700241190934) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 954862087519248530) (lf 900818886352863243) (lf 1044925280483213348) (lf 954862087519248530)) (node (lf 66524816023577) (lf 136347495825432) (lf 66524816023577) (lf 66524816023577)) (node (lf 16711868617) (lf 9150566950839874437184) (lf 16711868617) (lf 16711868617)) (node (lf 991297) (lf 7231862342004387381256) (lf 991297) (lf 991297))) (node (node (lf 2080595991) (lf 109958679560203) (lf 1044949469739221048) (lf 2080595991)) (node (lf 46734412128261) (lf 810742498443296812) (lf 46734412128261) (lf 46734412128261)) (node (lf 7181492323) (lf 9150548943038434689100) (lf 7181492323) (lf 7181492323)) (node (lf 3260711) (lf 7453160222693544607756) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000375941) (lf 3244383) (lf 8781695095570539806740) (lf 10000375941)) (node (lf 10994736873683535806474) (lf 136348770959472) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 12248998395249496195084) (lf 9150539922645040398388) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1630361895557480490) (lf 1035947768579670106) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 3288473613) (lf 117653515730955) (lf 84667093418010) (lf 3288473613)) (node (lf 12282388643) (lf 1026930672914726936) (lf 12282388643) (lf 12282388643)) (node (lf 5839167571) (lf 8486466144289054965814) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 1103512766159634536) (lf 1859763) (lf 1859763))) (node (node (lf 963870385950048390) (lf 98964502642699) (lf 909818389160460326) (lf 963870385950048390)) (node (lf 1548469) (lf 810733703289798684) (lf 1548469) (lf 1548469)) (node (lf 122610245066955) (lf 105561572900928) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211529) (lf 7674611221371986198536) (lf 3211529) (lf 3211529))) (node (node (lf 1335331) (lf 1117004865827602443) (lf 8560289157077627813956) (lf 1335331)) (node (lf 125907840311429) (lf 8486421102795223040044) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603336999258325028) (lf 112158642667596) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3326257) (lf 7453250294686092181516) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9739988966106397196292) (lf 3359083) (lf 738672806019235862) (lf 9739988966106397196292)) (node (lf 1351106279510409228) (lf 1026906483658555416) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8117504253868195217548) (lf 8486529193584326639668) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676941) (lf 1117015860944175200) (lf 15906676941) (lf 15906676941))) (node (node (lf 1543675923) (lf 774704900767711243) (lf 107756703383584) (lf 1543675923)) (node (lf 1098977826827436180) (lf 1026937269984591896) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 186922681647172) (lf 1026920778115612726) (lf 186922681647172) (lf 186922681647172)) (node (lf 7986798647) (lf 7231790284410349322248) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590831888008332066826) (lf 1116992772206690358) (lf 8781650069469870669862) (lf 85232590831888008332066826)) (node (lf 12953575599) (lf 864776897878818844) (lf 12953575599) (lf 12953575599)) (node (lf 14832738461) (lf 963880279876485192) (lf 14832738461) (lf 14832738461)) (node (lf 3326223) (lf 7453367386077380771848) (lf 3326223) (lf 3326223))) (node (node (lf 1351717) (lf 1008923970718318603) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1008900882987483180) (lf 1646665) (lf 1646665)) (node (lf 57731273252903) (lf 8486529211176512684116) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277119) (lf 936825693676290060) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 8191048004439824875540) (lf 1138821)) (node (lf 1324114368157466630) (lf 1117015861950873696) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 14027399305) (lf 7379562419573154644020) (lf 14027399305) (lf 14027399305)) (node (lf 62129454243941) (lf 981902374967394390) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 80999653353768227677749252) (lf 3449251) (lf 1071939182068695062) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 98963563118616) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 8486367065097252634678) (lf 16040714443) (lf 16040714443)) (node (lf 131407076245678) (lf 136347898544240) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 46732801187861) (lf 963864884028997643) (lf 1044957166320730144) (lf 46732801187861)) (node (lf 1107986125593821334) (lf 123152819290136) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14430134423) (lf 918839885556187200) (lf 14430134423) (lf 14430134423)) (node (lf 1810621) (lf 8559982879317617229832) (lf 1810621) (lf 1810621))) (node (node (lf 103914386186381) (lf 981894675969933323) (lf 936856480001851448) (lf 103914386186381)) (node (lf 13624713411) (lf 1008892085954936860) (lf 13624713411) (lf 13624713411)) (node (lf 6510338129) (lf 1117002666804641864) (lf 6510338129) (lf 6510338129)) (node (lf 3490077) (lf 666609714423037964) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3359063) (lf 1044916484390191124) (lf 1409359877)) (node (lf 11879620745) (lf 126453166243942) (lf 11879620745) (lf 11879620745)) (node (lf 129207314768067) (lf 8043699249423435006004) (lf 129207314768067) (lf 129207314768067)) (node (lf 16712016103) (lf 117656200806486) (lf 16712016103) (lf 16712016103))) (node (node (lf 1187975) (lf 100059182202891) (lf 8191264178321450680342) (lf 1187975)) (node (lf 12953460909) (lf 954868679756480536) (lf 12953460909) (lf 12953460909)) (node (lf 123709085573321) (lf 9150503894947532996662) (lf 123709085573321) (lf 123709085573321)) (node (lf 811091) (lf 134701314932774) (lf 811091) (lf 811091))) (node (node (lf 1237015) (lf 954862086377865268) (lf 7674728330355460833316) (lf 1237015)) (node (lf 12819341467) (lf 7822194192156302082076) (lf 12819341467) (lf 12819341467)) (node (lf 16711950537) (lf 1008911877164236864) (lf 16711950537) (lf 16711950537)) (node (lf 3162371) (lf 6272640657369000624136) (lf 3162371) (lf 3162371))) (node (node (lf 6375596055) (lf 1117002668079775816) (lf 1071984262045827128) (lf 6375596055)) (node (lf 97926681115941660810297348) (lf 8486322023603420708908) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369789603) (lf 8634085144969901506636) (lf 15369789603) (lf 15369789603)) (node (lf 3195179) (lf 693631312187310092) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221666949) (lf 3375461) (lf 693636810684973078) (lf 13221666949)) (node (lf 11745452195) (lf 136348502573176) (lf 11745452195) (lf 11745452195)) (node (lf 130306155323595) (lf 963869283820683316) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407411962059) (lf 1053962168028708954) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5435957257) (lf 123154362794008) (lf 8560172040397571784730) (lf 5435957257)) (node (lf 1482805) (lf 109959619084312) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 8265123229802647207990) (lf 14430150867) (lf 14430150867)) (node (lf 2007269) (lf 630578716770140168) (lf 2007269) (lf 2007269))) (node (node (lf 31337759301653) (lf 954863185621057590) (lf 1071947978161717286) (lf 31337759301653)) (node (lf 12953559213) (lf 7896026204447548293148) (lf 12953559213) (lf 12953559213)) (node (lf 999920078253801626) (lf 8043699260418551283784) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326217) (lf 855758700152291336) (lf 3326217) (lf 3326217))) (node (node (lf 3422871587) (lf 1008922873824018516) (lf 1044949469739221062) (lf 3422871587)) (node (lf 8412670170696942895236) (lf 8265096202707324796972) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307766132933) (lf 963886876006727764) (lf 130307766132933) (lf 130307766132933)) (node (lf 3473717) (lf 7674638245168773726220) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9740205143287027277830) (lf 3539307) (lf 7231871356900223533078) (lf 9740205143287027277830)) (node (lf 130304007577771) (lf 85770362912792) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898083468) (lf 1035926877858742324) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 1035953266137808996) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 864776899690758172) (lf 122052099375136) (lf 1812127763)) (node (lf 31339772796967) (lf 1117009263874179096) (lf 31339772796967) (lf 31339772796967)) (node (lf 186922681532436) (lf 1035927978309894198) (lf 186922681532436) (lf 186922681532436)) (node (lf 16712130743) (lf 5682272789415183171592) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698127515) (lf 900825483422728203) (lf 882798990016839722) (lf 14698127515)) (node (lf 1581121) (lf 918820093407363100) (lf 1581121) (lf 1581121)) (node (lf 69825498701911) (lf 981894677446475848) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162391) (lf 909801896486158344) (lf 3162391) (lf 3162391))) (node (node (lf 10773132750418740527108) (lf 117656804786262) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729796874311) (lf 9150620983040286703660) (lf 57729796874311) (lf 57729796874311)) (node (lf 65427854647335) (lf 8634112170965712289876) (lf 65427854647335) (lf 65427854647335)) (node (lf 3195205) (lf 8191291194421656813580) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 675621311724306452) (lf 155653)) (node (lf 125906229436579) (lf 1008926169741606923) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729259970569) (lf 1116987274044571692) (lf 57729259970569) (lf 57729259970569)) (node (lf 135805726957799) (lf 9150639019429028773972) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 106507) (lf 3309935) (lf 765694403783507990) (lf 106507)) (node (lf 130304007577741) (lf 1008900880973791256) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 1053941277307781172) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291535) (lf 1117018059967430756) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14161191059) (lf 954848892238331932) (lf 107756837699616) (lf 14161191059)) (node (lf 65424633159703) (lf 117655261069336) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295802005) (lf 100064014762038) (lf 14295802005) (lf 14295802005)) (node (lf 2039929) (lf 7010438362724686807048) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236557) (lf 105562176880704) (lf 96761721323568) (lf 18143888236557)) (node (lf 4362477601) (lf 9150539909450900865052) (lf 4362477601) (lf 4362477601)) (node (lf 105785658228184424664121374) (lf 1008916276150272072) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326231) (lf 7674755336560062316552) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335431) (lf 3539277) (lf 999880487445200916) (lf 1335431)) (node (lf 12282355879) (lf 1035953267949748324) (lf 12282355879) (lf 12282355879)) (node (lf 58829979623499) (lf 8412580087702768582708) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500755017) (lf 9150593984532266614870) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 6346382602072256233604) (lf 3383707) (lf 882787995034877974) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 918834384642424856) (lf 16040452263) (lf 16040452263)) (node (lf 62127843418185) (lf 8412616117599299239990) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211025) (lf 1103463281961631756) (lf 7584211025) (lf 7584211025))) (node (node (lf 117110136283283) (lf 1116987273641295883) (lf 8191120070829955956772) (lf 117110136283283)) (node (lf 66524279136309) (lf 1117018059967332376) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804653068439) (lf 8265105220901695832128) (lf 135804653068439) (lf 135804653068439)) (node (lf 69826438225983) (lf 882780298318970888) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 990895282651873420) (lf 1026930672914726923) (lf 114354578571320) (lf 990895282651873420)) (node (lf 1017928978064244931) (lf 1035913683719208988) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 123710025212113) (lf 8265096220299510841420) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277089) (lf 7674512144379207122956) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 936830091722801172) (lf 4630618117)) (node (lf 127555161342116) (lf 128650377510923) (lf 127555161342116) (lf 127555161342116)) (node (lf 8634058124478159274122) (lf 9150503893848021368884) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712016073) (lf 1008926170815397978) (lf 16712016073) (lf 16712016073))) (node (node (lf 1433735) (lf 109960223064088) (lf 84667093221402) (lf 1433735)) (node (lf 3557187619) (lf 1035933474257109016) (lf 3557187619) (lf 3557187619)) (node (lf 1008921229322191048) (lf 8486457137089800208438) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007267) (lf 134703328313412) (lf 2007267) (lf 2007267))) (node (node (lf 84022336846697872777953286) (lf 1026919680147488820) (lf 765703199876530214) (lf 84022336846697872777953286)) (node (lf 12013887643) (lf 7084360458003596869660) (lf 12013887643) (lf 12013887643)) (node (lf 136354475966664) (lf 1026926276613275712) (lf 136354475966664) (lf 136354475966664)) (node (lf 3318163) (lf 7453232278088559411208) (lf 3318163) (lf 3318163))) (node (node (lf 53328528777233) (lf 981896874993221643) (lf 1044939574134489150) (lf 53328528777233)) (node (lf 125908377182403) (lf 864785693971841068) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442787) (lf 1026932873683042380) (lf 15772442787) (lf 15772442787)) (node (lf 3506477) (lf 76970511826956) (lf 3506477) (lf 3506477)))) (node (node (node (lf 319495) (lf 3539301) (lf 882787994900365334) (lf 319495)) (node (lf 26941055131685) (lf 819740897712504856) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871693) (lf 981883682330198068) (lf 130305886871693) (lf 130305886871693)) (node (lf 1071986469458690218) (lf 1026943867859796064) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 11879456909) (lf 126452897726488) (lf 90163711868960) (lf 11879456909)) (node (lf 11363446580124630417428) (lf 1026932871938015256) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14430134467) (lf 8412724203990356328502) (lf 14430134467) (lf 14430134467)) (node (lf 8121147495) (lf 7674476113383164837896) (lf 8121147495) (lf 8121147495))) (node (node (lf 31338296188949) (lf 1008906381149601846) (lf 8191237165519779430438) (lf 31338296188949)) (node (lf 1564735) (lf 819740901605031964) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 8265096218100487585864) (lf 14832853197) (lf 14832853197)) (node (lf 3293453) (lf 999873890375630856) (lf 3293453) (lf 3293453))) (node (node (lf 15235063971) (lf 116555749425163) (lf 8781695125257353756746) (lf 15235063971)) (node (lf 56630687899719) (lf 963864886713696300) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074085041039229092) (lf 8634058127770183745620) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3506487) (lf 909804095509299212) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 286731) (lf 3408201) (lf 7674521155976508391444) (lf 286731)) (node (lf 15369412773) (lf 1026943869403299936) (lf 15369412773) (lf 15369412773)) (node (lf 14027399365) (lf 7896026217641687826484) (lf 14027399365) (lf 14027399365)) (node (lf 1108016365787996386) (lf 1117009264277127252) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 1155211) (lf 3424627) (lf 855766396733685782) (lf 1155211)) (node (lf 8707655931444491223180) (lf 900818886352863256) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989319) (lf 7379562420672666271798) (lf 6375989319) (lf 6375989319)) (node (lf 13503584177088541540430) (lf 1053968765098475622) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 12013756563) (lf 85769423388683) (lf 1044942872669356064) (lf 12013756563)) (node (lf 100617327796375) (lf 1035947767908483096) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232641470487) (lf 8043681241621995257920) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712130793) (lf 7674521149379438624776) (lf 16712130793) (lf 16712130793))) (node (node (lf 1279039888305635348) (lf 105562176995392) (lf 1071953475719970864) (lf 1279039888305635348)) (node (lf 106115624304816) (lf 963856089681149980) (lf 106115624304816) (lf 106115624304816)) (node (lf 122610245099727) (lf 1026930674659786824) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162395) (lf 5534689831825006821388) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597579) (lf 3342673) (lf 792714902036152340) (lf 1597579)) (node (lf 8486322024707295297670) (lf 1117018061242564708) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416455883) (lf 7822320306140008218676) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642313) (lf 1026938371241181270) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7527046286980775231620) (lf 85763786211339) (lf 8560172038198548529174) (lf 7527046286980775231620)) (node (lf 62126769446957) (lf 1008906378532012056) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553310987325458780586000) (lf 900819989488533558) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584161841) (lf 1103489670777962516) (lf 7584161841) (lf 7584161841))) (node (node (lf 117110136283269) (lf 819754091852234763) (lf 90164651556900) (lf 117110136283269)) (node (lf 35737953542169) (lf 128650377510936) (lf 35737953542169) (lf 35737953542169)) (node (lf 16711868629) (lf 8412697187890150195264) (lf 16711868629) (lf 16711868629)) (node (lf 1040449) (lf 1044909887320227848) (lf 1040449) (lf 1040449))) (node (node (lf 2214846487) (lf 1053952273028038728) (lf 936859778536783928) (lf 2214846487)) (node (lf 55530505183301) (lf 85770363600924) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 8265105227498765598796) (lf 1859683) (lf 1859683)) (node (lf 3162407) (lf 675616912067182604) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3490139) (lf 8191291198819703324692) (lf 10000343173)) (node (lf 127555161325704) (lf 128651317035019) (lf 127555161325704) (lf 127555161325704)) (node (lf 42336231399437) (lf 8412670159695316156468) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630363545429098570) (lf 1026940569324912730) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1187857) (lf 116553869885451) (lf 747682204297248794) (lf 1187857)) (node (lf 12148170915) (lf 954873077803057176) (lf 12148170915) (lf 12148170915)) (node (lf 1008921229322158224) (lf 954863185017077814) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023635) (lf 134705744511046) (lf 2023635) (lf 2023635))) (node (node (lf 118209782145171) (lf 98963563118603) (lf 855775192826708006) (lf 118209782145171)) (node (lf 103366039781530) (lf 8486313007608072929308) (lf 103366039781530) (lf 103366039781530)) (node (lf 1558297154224275482) (lf 1053947873438023744) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3449251) (lf 765686707202113544) (lf 3449251) (lf 3449251))) (node (node (lf 87046200935750735069642768) (lf 1053954470104891403) (lf 1044942872669372484) (lf 87046200935750735069642768)) (node (lf 125907571875973) (lf 7896125292435443646508) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731139018789) (lf 9150639015030982262860) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244337) (lf 765688906225369100) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1368199) (lf 3228009) (lf 999881586956828694) (lf 1368199)) (node (lf 1351106279510458404) (lf 963856087935844376) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130306155323533) (lf 1008905280094470196) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726117) (lf 1035951068054077536) (lf 15906726117) (lf 15906726117))) (node (node (lf 14027202705) (lf 136348502523928) (lf 882802288551657504) (lf 14027202705)) (node (lf 103915996881045) (lf 112158642372632) (lf 103915996881045) (lf 103915996881045)) (node (lf 8043744303020015894674) (lf 1008906380545622070) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523800663) (lf 666607513789169672) (lf 8523800663) (lf 8523800663))) (node (node (lf 10330428896601853558792) (lf 1035927979182309430) (lf 8560199068592405823526) (lf 10330428896601853558792)) (node (lf 11732696719620923899934) (lf 7896071240443822080028) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 15101304989) (lf 8486466154184659615816) (lf 15101304989) (lf 15101304989)) (node (lf 3244303) (lf 855758700689211400) (lf 3244303) (lf 3244303))) (node (node (lf 12013887651) (lf 981902375571374166) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821732469624815622) (lf 8634085127377715462188) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 8634085149367948017748) (lf 1892455) (lf 1892455)) (node (lf 3309881) (lf 8560145011103226118156) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 548899) (lf 3195211) (lf 6125012668180596998164) (lf 548899)) (node (lf 1368103) (lf 123154362925152) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 8486322028001467220020) (lf 13490495625) (lf 13490495625)) (node (lf 1108016365787996326) (lf 8634058128869695373398) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1155085) (lf 3252619) (lf 936831191234314262) (lf 1155085)) (node (lf 11879702699) (lf 1008905279020367896) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 8043645207327418089526) (lf 14966989007) (lf 14966989007)) (node (lf 131407344877742) (lf 1117021358502314090) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 29139004497941) (lf 900814488306286603) (lf 127550328717344) (lf 29139004497941)) (node (lf 855784546461073558) (lf 1026943867054456856) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12618104422856248672278) (lf 900825487046672448) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007229) (lf 693629111553441800) (lf 2007229) (lf 2007229))) (node (node (lf 86322065875085) (lf 954873081225707592) (lf 1044939574134423608) (lf 86322065875085)) (node (lf 4765294659) (lf 8486484144393913319452) (lf 4765294659) (lf 4765294659)) (node (lf 123160269340878) (lf 1035937873914544200) (lf 123160269340878) (lf 123160269340878)) (node (lf 3326235) (lf 6124985642184786214924) (lf 3326235) (lf 3326235)))) (node (node (node (lf 7158066364012550996100) (lf 3473749) (lf 909808493555810324) (lf 7158066364012550996100)) (node (lf 11879637129) (lf 1053968765970890854) (lf 11879637129) (lf 11879637129)) (node (lf 129207314784459) (lf 900818889976905780) (lf 129207314784459) (lf 129207314784459)) (node (lf 136904835916005) (lf 9150639020528540401750) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 647199) (lf 98959536357387) (lf 1044917583901933590) (lf 647199)) (node (lf 1369155863667154960) (lf 100064014286872) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 101553901350691461164236816) (lf 8412634131997808754742) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974947) (lf 134700509741082) (lf 974947) (lf 974947))) (node (node (lf 954862087049461892) (lf 918833285130780683) (lf 1071946878650089508) (lf 954862087049461892)) (node (lf 11511308769138242404376) (lf 8456634392) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 15101239497) (lf 981890280339488832) (lf 15101239497) (lf 15101239497)) (node (lf 925793) (lf 738665110377365512) (lf 925793) (lf 925793))) (node (node (lf 4228112411) (lf 109960491827272) (lf 1071971067906097208) (lf 4228112411)) (node (lf 55531042021381) (lf 810742499382820908) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504023779) (lf 8265123241897275113548) (lf 15504023779) (lf 15504023779)) (node (lf 3309863) (lf 7674521151578461880332) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3277151) (lf 693636808134836246) (lf 11074117765)) (node (lf 1342130965958639626) (lf 9060728944) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1495239061920104460) (lf 954862085505450036) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 13355938164155175485482) (lf 1035947769519194202) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 5435957261) (lf 117657073008664) (lf 936833390257569818) (lf 5435957261)) (node (lf 12282388627) (lf 1053952271081603096) (lf 12282388627) (lf 12282388627)) (node (lf 6107603027) (lf 963870383332311094) (lf 6107603027) (lf 6107603027)) (node (lf 1728691) (lf 5460866824533992112136) (lf 1728691) (lf 1728691))) (node (node (lf 117659959222406) (lf 864791193073483830) (lf 936839987327336486) (lf 117659959222406)) (node (lf 1548461) (lf 7084369465202851627036) (lf 1548461) (lf 1548461)) (node (lf 122610245001371) (lf 1116998269160849472) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 792708304966385672) (lf 3227913) (lf 3227913))) (node (node (lf 2617548835) (lf 112158642372619) (lf 1044946171204288582) (lf 2617548835)) (node (lf 8412670172896167502018) (lf 9150503889449974857772) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1603338648727093284) (lf 1117004866230616140) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3375413) (lf 7674611223571009454092) (lf 3375413) (lf 3375413)))) (node (node (node (lf 79791760533807327459983364) (lf 3441003) (lf 7231862349700968775702) (lf 79791760533807327459983364)) (node (lf 97318390292645) (lf 1035913683047514136) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 1026919678603984948) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676909) (lf 123153758945376) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812111379) (lf 810733698323546123) (lf 4698079264) (lf 1812111379)) (node (lf 9002857884217955877012) (lf 1035944469373550616) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 186922681647124) (lf 9150611981338590085174) (lf 186922681647124) (lf 186922681647124)) (node (lf 7986667575) (lf 666607516339306504) (lf 7986667575) (lf 7986667575))) (node (node (lf 10404368998033136959498) (lf 1116992772475125814) (lf 792726996664057898) (lf 10404368998033136959498)) (node (lf 106115691372719) (lf 864776898818342940) (lf 106115691372719) (lf 106115691372719)) (node (lf 1826911) (lf 8265123239698251857992) (lf 1826911) (lf 1826911)) (node (lf 3522835) (lf 7674728314962298044424) (lf 3522835) (lf 3522835))) (node (node (lf 55528894275619) (lf 1026938369496236043) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535120453701) (lf 1026915280557473836) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808365639) (lf 1026937270790029396) (lf 61029808365639) (lf 61029808365639)) (node (lf 3309887) (lf 1044912086343794700) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1204357) (lf 3375437) (lf 747678904554356756) (lf 1204357)) (node (lf 1324114369164140550) (lf 1117015860944044043) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 128107132035209) (lf 7822284277342989189172) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500755045) (lf 8412724221582542372950) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81000833945388945089052676) (lf 3539321) (lf 855766397270605846) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 1116991671687872536) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 864791191529979958) (lf 16040845519) (lf 16040845519)) (node (lf 1076488969238724782) (lf 1103464381204840456) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 83417800140907063963435012) (lf 1008900880973791243) (lf 747687701855387684) (lf 83417800140907063963435012)) (node (lf 1107989974220062870) (lf 123153758814232) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16577716439) (lf 954868681635692608) (lf 16577716439) (lf 16577716439)) (node (lf 134156258083004) (lf 747672307484590088) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 103914386137229) (lf 981894679258415176) (lf 999906875724562488) (lf 103914386137229)) (node (lf 14161584323) (lf 1008892086894460956) (lf 14161584323) (lf 14161584323)) (node (lf 53332689952801) (lf 109959619412040) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522845) (lf 7010429357724455305228) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3408215) (lf 1071938082557067284) (lf 2483101701)) (node (lf 15637815461) (lf 1117019160754192486) (lf 15637815461) (lf 15637815461)) (node (lf 8043708269824413548682) (lf 8265060178308352278580) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15638257865) (lf 1117010363788755030) (lf 15638257865) (lf 15638257865))) (node (node (lf 1433745) (lf 100064886702104) (lf 8191291199919214952470) (lf 1433745)) (node (lf 12953460881) (lf 963875879145439256) (lf 12953460881) (lf 12953460881)) (node (lf 123709085556937) (lf 918834387998048310) (lf 123709085556937) (lf 123709085556937)) (node (lf 811059) (lf 134703328297016) (lf 811059) (lf 811059))) (node (node (lf 30238247673875) (lf 963869285364187188) (lf 8191237164420267802660) (lf 30238247673875)) (node (lf 12684976283) (lf 7895981168451274506268) (lf 12684976283) (lf 12684976283)) (node (lf 123159665344712) (lf 9150593972437638709312) (lf 123159665344712) (lf 123159665344712)) (node (lf 3187075) (lf 747672308692598792) (lf 3187075) (lf 3187075))) (node (node (lf 6375858207) (lf 109960223506504) (lf 882809985267433534) (lf 6375858207)) (node (lf 112713432342723) (lf 819749697698054188) (lf 112713432342723) (lf 112713432342723)) (node (lf 15772475619) (lf 1008918474234003532) (lf 15772475619) (lf 15772475619)) (node (lf 3309867) (lf 693631313126834188) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221798021) (lf 3391845) (lf 747680004065984534) (lf 13221798021)) (node (lf 15772016811) (lf 136347898544139) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082829) (lf 9150548929844295155764) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411962027) (lf 1117012562409291866) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288604689) (lf 123151744958475) (lf 909811792090808346) (lf 3288604689)) (node (lf 31339638579237) (lf 954875276826345496) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698586323) (lf 8412697182392592056374) (lf 14698586323) (lf 14698586323)) (node (lf 2007253) (lf 6124949611188743929864) (lf 2007253) (lf 2007253))) (node (node (lf 18143619768329) (lf 954863182198259723) (lf 855775193363628070) (lf 18143619768329)) (node (lf 12953559197) (lf 8043600157037493141532) (lf 12953559197) (lf 12953559197)) (node (lf 990912328639266970) (lf 8486421118188385828936) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178765) (lf 882780298319167496) (lf 3178765) (lf 3178765))) (node (node (lf 6644097059) (lf 1008922871206674443) (lf 1044957166320730182) (lf 6644097059)) (node (lf 8412670172895966150788) (lf 9150539918246993887276) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307766132901) (lf 9150548947436481200212) (lf 130307766132901) (lf 130307766132901)) (node (lf 3506485) (lf 8781442889593360089100) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9731907717) (lf 3162479) (lf 747680006213517334) (lf 9731907717)) (node (lf 95119232770189) (lf 810742494416699416) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 9150620987438333214772) (lf 1695823) (lf 1695823)) (node (lf 62129856929895) (lf 9150621013826612281444) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 82814444134824463330082835) (lf 900805696441352220) (lf 127550328602656) (lf 82814444134824463330082835)) (node (lf 34638441930791) (lf 116556688949272) (lf 34638441930791) (lf 34638441930791)) (node (lf 14295916741) (lf 1053942375879884854) (lf 14295916741) (lf 14295916741)) (node (lf 16577781975) (lf 675614713043927048) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111123) (lf 918839882200645639) (lf 93463186440234) (lf 14698111123)) (node (lf 35738356228145) (lf 8043735265026314502172) (lf 35738356228145) (lf 35738356228145)) (node (lf 69825364451415) (lf 9150566955237920948296) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211543) (lf 936823494653034504) (lf 3211543) (lf 3211543))) (node (node (lf 10773348923200854310916) (lf 117655261069323) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453641) (lf 1035922480751755308) (lf 44535120453641) (lf 44535120453641)) (node (lf 108203214782563847118798918) (lf 1035944470044786772) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227973) (lf 8560289126291302236172) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 286725) (lf 3260743) (lf 7231799298206673846292) (lf 286725)) (node (lf 12148121765) (lf 119854284357643) (lf 12148121765) (lf 12148121765)) (node (lf 57729796874249) (lf 7084369478396991160372) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407277777063) (lf 1053958869493825620) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 221195) (lf 3408241) (lf 792716001547780118) (lf 221195)) (node (lf 103915460010125) (lf 94565516541976) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214727) (lf 1116991671688364084) (lf 5302214727) (lf 5302214727)) (node (lf 110621361578709332567834702) (lf 125352782200932) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10403111059) (lf 963856087935844363) (lf 909834881834975264) (lf 10403111059)) (node (lf 93696104730989123407855654) (lf 117656200593432) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002017000365523092) (lf 1116992771602710582) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147497) (lf 7231799291609604079624) (lf 8121147497) (lf 8121147497))) (node (node (lf 15944730714125) (lf 105560632983563) (lf 936845484885475376) (lf 15944730714125)) (node (lf 106115691421873) (lf 954848891365916700) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025195735) (lf 8486529204579442917448) (lf 123710025195735) (lf 123710025195735)) (node (lf 3408153) (lf 8191291192222633558024) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597575) (lf 3178833) (lf 738671706507608084) (lf 1597575)) (node (lf 15503581351) (lf 125353386180708) (lf 15503581351) (lf 15503581351)) (node (lf 99739700883462732043010058) (lf 8486367063997741006900) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642341) (lf 1008923972731666518) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7526974222789667537028) (lf 9059893259) (lf 7453367393773962166294) (lf 7526974222789667537028)) (node (lf 16040583343) (lf 954863182198259736) (lf 16040583343) (lf 16040583343)) (node (lf 62128917192781) (lf 8633977046484216512566) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584210993) (lf 1103509461450686476) (lf 7584210993) (lf 7584210993))) (node (node (lf 99516339626117) (lf 1116987274916986924) (lf 792723698129174564) (lf 99516339626117)) (node (lf 35737953558553) (lf 125352782102552) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108007568553951382) (lf 963875880890449984) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1040505) (lf 74771488571400) (lf 1040505) (lf 1040505))) (node (node (lf 8117414155484147122316) (lf 1026930675532202056) (lf 122052099489848) (lf 8117414155484147122316)) (node (lf 1613893) (lf 1035913684658733084) (lf 1613893) (lf 1613893)) (node (lf 15101321425) (lf 8486457149184428113996) (lf 15101321425) (lf 15101321425)) (node (lf 3326241) (lf 8191020978444014092300) (lf 3326241) (lf 3326241)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 999880487445512212) (lf 4630683653)) (node (lf 1044931881714614408) (lf 128652189499498) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1679437) (lf 918833288486420532) (lf 1679437) (lf 1679437)) (node (lf 1117020816129425608) (lf 1008926171754922074) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1695879) (lf 109960491499544) (lf 6272631660065350516762) (lf 1695879)) (node (lf 3691405331) (lf 105560632983576) (lf 3691405331) (lf 3691405331)) (node (lf 8265082710607389065360) (lf 8634031089679745056822) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007251) (lf 1103509465208782916) (lf 2007251) (lf 2007251))) (node (node (lf 84023517438318590189256710) (lf 1026919677798285323) (lf 792724797640802342) (lf 84023517438318590189256710)) (node (lf 104466222563498) (lf 7379508363183486566428) (lf 104466222563498) (lf 104466222563498)) (node (lf 1794139) (lf 8634112159970596012096) (lf 1794139) (lf 1794139)) (node (lf 3326211) (lf 7674593206973476683784) (lf 3326211) (lf 3326211))) (node (node (lf 53330676293661) (lf 1008918473160097803) (lf 8560226103384309628990) (lf 53330676293661)) (node (lf 125907840344261) (lf 864785694911365164) (lf 125907840344261) (lf 125907840344261)) (node (lf 8634112179769926238370) (lf 1035940071998275660) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522861) (lf 1044912086343483404) (lf 3522861) (lf 3522861)))) (node (node (node (lf 581639) (lf 3359079) (lf 82468069965846) (lf 581639)) (node (lf 26941055131661) (lf 864776894657298456) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301381) (lf 9150566944242804670516) (lf 121510062301381) (lf 121510062301381)) (node (lf 1071986469458493610) (lf 9150612004428334268512) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14026940557) (lf 126453166161944) (lf 91263223513120) (lf 14026940557)) (node (lf 1387137825643986964) (lf 1035940071326973976) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430134419) (lf 8486511180285328752694) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 8559919828922833928200) (lf 8121147479) (lf 8121147479))) (node (node (lf 31337759285257) (lf 1008906378532012043) (lf 909818389160575014) (lf 31337759285257)) (node (lf 69823350956087) (lf 819740902544556060) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853149) (lf 954873079682203720) (lf 14832853149) (lf 14832853149)) (node (lf 3326221) (lf 1044909887320424456) (lf 3326221) (lf 3326221))) (node (node (lf 11476983971) (lf 1117009263874179083) (lf 8560289163674697580624) (lf 11476983971)) (node (lf 56630687948871) (lf 8265123224305089069100) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003056068993060733092) (lf 981901274516242516) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178809) (lf 936825693676175372) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 548875) (lf 3457353) (lf 8191029990041315360788) (lf 548875)) (node (lf 15369281669) (lf 1026943867054456843) (lf 15369281669) (lf 15369281669)) (node (lf 128107132035269) (lf 8043600170231632674868) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266394278) (lf 8265123247394833252438) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1269899) (lf 3473779) (lf 882787994900561942) (lf 1269899)) (node (lf 8707709976289488486540) (lf 918833285130780696) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731143) (lf 7527136373262611120182) (lf 7449731143) (lf 7449731143)) (node (lf 13503584176538450182222) (lf 1117019159479058534) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 14161240211) (lf 1116978478823964700) (lf 1071964470836232224) (lf 14161240211)) (node (lf 105015642742935) (lf 119854284357656) (lf 105015642742935) (lf 105015642742935)) (node (lf 47834326425623) (lf 8412616123096857378880) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905708437736) (lf 8191029983444245594120) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1279039888305635340) (lf 105561572507659) (lf 8191291214212866113584) (lf 1279039888305635340)) (node (lf 12953567408) (lf 9150548916650155622428) (lf 12953567408) (lf 12953567408)) (node (lf 1008928926708973774) (lf 8634112164368642523208) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3195163) (lf 5682263784414951669772) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335443) (lf 3375445) (lf 855765297222058004) (lf 1335443)) (node (lf 11879637157) (lf 125353386295396) (lf 11879637157) (lf 11879637157)) (node (lf 129206509478091) (lf 8043681235024925491252) (lf 129206509478091) (lf 129206509478091)) (node (lf 13282160193960349040712) (lf 1035945569556414550) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 139275) (lf 85771235328024) (lf 8781532967083465801750) (lf 139275)) (node (lf 1369129474381414416) (lf 1026920777309929496) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 101553901283135817486237712) (lf 7822338321638029361206) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129454063665) (lf 1103496267847827476) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 810733704834072708) (lf 864790093830291508) (lf 936838887815708708) (lf 810733704834072708)) (node (lf 66524816023605) (lf 1117021358502264856) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101255881) (lf 8486484164185122619456) (lf 15101255881) (lf 15101255881)) (node (lf 991345) (lf 1071931485487104008) (lf 991345) (lf 991345))) (node (node (lf 4228128799) (lf 1053952271081603083) (lf 1044946171204288568) (lf 4228128799)) (node (lf 55531042054213) (lf 1116978477951549468) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 8412679180088710447180) (lf 6913040483) (lf 6913040483)) (node (lf 3211559) (lf 675616913677795340) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074084997) (lf 3539291) (lf 8560226080294565445652) (lf 11074084997)) (node (lf 1400875) (lf 136348502524016) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 8486457135990288580660) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630363545429098538) (lf 1026940570264436826) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1140957193) (lf 116557561364504) (lf 7453250302382673575962) (lf 1140957193)) (node (lf 12148170899) (lf 981894675969933336) (lf 12148170899) (lf 12148170899)) (node (lf 1008921229187940496) (lf 8265105215404137693238) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023603) (lf 1103509465611436106) (lf 2023603) (lf 2023603))) (node (node (lf 100065692762246) (lf 1116991672695062580) (lf 882796790993584166) (lf 100065692762246)) (node (lf 104465551409306) (lf 810733702350274588) (lf 104465551409306) (lf 104465551409306)) (node (lf 1558297154224209946) (lf 1053947874377547840) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3514795) (lf 765686708141637640) (lf 3514795) (lf 3514795))) (node (node (lf 87046201075363972919820304) (lf 112157702848523) (lf 8191291225207982391364) (lf 87046201075363972919820304)) (node (lf 125908377247941) (lf 8265060173910305767468) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603338648727339076) (lf 1053954471447314508) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3260721) (lf 7231889365801174908940) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1122313) (lf 3309929) (lf 1044917583901622294) (lf 1122313)) (node (lf 1351106279510458380) (lf 981870486713761816) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130305886822541) (lf 9150593965840568942644) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726093) (lf 1053965465624068192) (lf 15906726093) (lf 15906726093))) (node (node (lf 936845489248239752) (lf 136348770959384) (lf 96761721258016) (lf 936845489248239752)) (node (lf 1098981675319574692) (lf 981901273039798296) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1744981) (lf 8486529194683838267446) (lf 1744981) (lf 1744981)) (node (lf 8523800631) (lf 6124985639985762959368) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269787) (lf 100064618741814) (lf 8781559997477323096102) (lf 1269787)) (node (lf 11732696719620923899934) (lf 8265006121918684200988) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 14832804045) (lf 8634040106774604464200) (lf 14832804045) (lf 14832804045)) (node (lf 3260687) (lf 7674701293364533772296) (lf 3260687) (lf 3260687))) (node (node (lf 15235113123) (lf 981902372551442443) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768226848774) (lf 1008900882047959084) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029942616135) (lf 1008922872280514644) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162431) (lf 7674728317161321299980) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 693635710233821204) (lf 77978150488493595035746308)) (node (lf 56628540137507) (lf 123152819290123) (lf 56628540137507) (lf 56628540137507)) (node (lf 128106595131529) (lf 819754095744565300) (lf 128106595131529) (lf 128106595131529)) (node (lf 1108016365720846502) (lf 981902374027870294) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 42334217707533) (lf 3375481) (lf 999881586957025302) (lf 42334217707533)) (node (lf 11879702695) (lf 1026919677798285336) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 8265006136212335362102) (lf 16040730831) (lf 16040730831)) (node (lf 1076488969238724782) (lf 128651317084266) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 46731190542357) (lf 918828887084204043) (lf 130849266253856) (lf 46731190542357)) (node (lf 1107989974220161190) (lf 1035951066443415576) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12618104419007622332438) (lf 8412634137495366893632) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1941725) (lf 6125012661583527231496) (lf 1941725) (lf 1941725))) (node (node (lf 103914386186389) (lf 954873077803057163) (lf 107756837699640) (lf 103914386186389)) (node (lf 5033730115) (lf 981870488190664732) (lf 5033730115) (lf 5033730115)) (node (lf 122610177982670) (lf 1053952271484534856) (lf 122610177982670) (lf 122610177982670)) (node (lf 3440925) (lf 6272559594774731063308) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3490133) (lf 936830091722686484) (lf 1089541)) (node (lf 15637815463) (lf 126452897808486) (lf 15637815463) (lf 15637815463)) (node (lf 129206509461699) (lf 7822338320538517733428) (lf 129206509461699) (lf 129206509461699)) (node (lf 15638257893) (lf 1053959969005453398) (lf 15638257893) (lf 15638257893))) (node (node (lf 9961593097067841011718) (lf 98965375057944) (lf 1071939182068809750) (lf 9961593097067841011718)) (node (lf 11216124835161333661712) (lf 900825483422728216) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 114912858317001) (lf 8486421108292781178934) (lf 114912858317001) (lf 114912858317001)) (node (lf 974931) (lf 16442130464) (lf 974931) (lf 974931))) (node (node (lf 7822230220957683957892) (lf 954862086109429812) (lf 7453340379872779288612) (lf 7822230220957683957892)) (node (lf 11511308769138242387992) (lf 136347898544152) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 16711950549) (lf 8486511185782886891584) (lf 16711950549) (lf 16711950549)) (node (lf 925761) (lf 7674584199774221926408) (lf 925761) (lf 925761))) (node (node (lf 6375596059) (lf 1117002667811340360) (lf 1044957166320730168) (lf 6375596059)) (node (lf 97926090784102505085681668) (lf 7084369473998944649260) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772459235) (lf 981896876469731404) (lf 15772459235) (lf 15772459235)) (node (lf 3326247) (lf 6125012663782550487052) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 6125012669280108625942) (lf 13221601413)) (node (lf 11611234467) (lf 8456634379) (lf 11611234467) (lf 11611234467)) (node (lf 1495237412451287052) (lf 8043744285419708792884) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407546245291) (lf 1053962167089184858) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 2214731785) (lf 119855827861528) (lf 1044919782925074458) (lf 2214731785)) (node (lf 1466531) (lf 109958679560216) (lf 1466531) (lf 1466531)) (node (lf 6107619411) (lf 9150548930943806783542) (lf 6107619411) (lf 6107619411)) (node (lf 1108019663920054450) (lf 5534653800828964536328) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 18143619768341) (lf 900819990092513334) (lf 999890383050047526) (lf 18143619768341)) (node (lf 1548445) (lf 7379517370382741323804) (lf 1548445) (lf 1548445)) (node (lf 999920078253867210) (lf 7822338331533634011208) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260681) (lf 792708305905909768) (lf 3260681) (lf 3260681))) (node (node (lf 2885984291) (lf 963886874261880843) (lf 1071967769371164742) (lf 2885984291)) (node (lf 7822338331541218279556) (lf 918828890439909420) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108474425541) (lf 8043744303011894837332) (lf 128108474425541) (lf 128108474425541)) (node (lf 3391797) (lf 8191120057635816423436) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205138888510980100) (lf 3457387) (lf 8191093041535610290198) (lf 9740205138888510980100)) (node (lf 103915728511147) (lf 85769423388696) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854109071898132620) (lf 9150611980239078457396) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906480301) (lf 1117015861346893920) (lf 15906480301) (lf 15906480301))) (node (node (lf 3422724115) (lf 810733704162213916) (lf 111055640920096) (lf 3422724115)) (node (lf 1098981675319459988) (lf 1053958868151468056) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1531270608053633044) (lf 1026920779055136822) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130791) (lf 7674512142180183867400) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537361555) (lf 100064618856502) (lf 7453277332776530870314) (lf 10537361555)) (node (lf 12819292335) (lf 8486403079600620503068) (lf 12819292335) (lf 12819292335)) (node (lf 53332690034775) (lf 8486484168583169130568) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195157) (lf 8191237149027105013768) (lf 3195157) (lf 3195157))) (node (node (lf 29140078338053) (lf 1035945571099918422) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729259987013) (lf 9150611975841031946284) (lf 57729259987013) (lf 57729259987013)) (node (lf 56631493189671) (lf 9150611997831264501844) (lf 56631493189671) (lf 56631493189671)) (node (lf 3350935) (lf 8191264172823892541452) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3440973) (lf 81367618813972) (lf 1335429)) (node (lf 10847144912192639614982) (lf 1117015862219309152) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15638012041) (lf 7896071253637961613364) (lf 15638012041) (lf 15638012041)) (node (lf 57731273498697) (lf 8486511197877514797142) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 7674701301061115166742) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 98964502642712) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 864791192469504054) (lf 1712209) (lf 1712209)) (node (lf 7584211049) (lf 134699301470216) (lf 7584211049) (lf 7584211049))) (node (node (lf 83418980732527781374738436) (lf 1035922481624170540) (lf 8191102056431446442020) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 1035953265466703896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967038103) (lf 9150539929242110165056) (lf 14967038103) (lf 14967038103)) (node (lf 8523735135) (lf 792708304429383688) (lf 8523735135) (lf 8523735135))) (node (node (lf 846763051944411276) (lf 1008916276754251848) (lf 1044942872669356088) (lf 846763051944411276)) (node (lf 15235326147) (lf 8486529180390187106332) (lf 15235326147) (lf 15235326147)) (node (lf 6510338081) (lf 1117002667207360584) (lf 6510338081) (lf 6510338081)) (node (lf 3178785) (lf 7231790286609372577804) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630585349) (lf 3424599) (lf 882786895523250196) (lf 4630585349)) (node (lf 15637717129) (lf 126452897923174) (lf 15637717129) (lf 15637717129)) (node (lf 8634004080183119200394) (lf 8412634130898297126964) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835899593) (lf 8412724223781565628506) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1695889) (lf 105562176487448) (lf 8560289131788860375062) (lf 1695889)) (node (lf 864788446912544912) (lf 981890277923356696) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912724066449) (lf 8043735279319965663286) (lf 114912724066449) (lf 114912724066449)) (node (lf 679987) (lf 16442245176) (lf 679987) (lf 679987))) (node (node (lf 30238650343447) (lf 963869282075574283) (lf 936838887815823396) (lf 30238650343447)) (node (lf 12819259563) (lf 8486276978811053899804) (lf 12819259563) (lf 12819259563)) (node (lf 136354475983060) (lf 1008911878103760960) (lf 136354475983060) (lf 136354475983060)) (node (lf 3195139) (lf 7010510420318724866056) (lf 3195139) (lf 3195139))) (node (node (lf 18143888220177) (lf 109960491941960) (lf 7674728344649111994430) (lf 18143888220177)) (node (lf 117111478853827) (lf 819749698637578284) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007363) (lf 1008918475173527628) (lf 15504007363) (lf 15504007363)) (node (lf 3375405) (lf 7453178237092054122508) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1105927) (lf 3424613) (lf 765694402843901974) (lf 1105927)) (node (lf 15771984035) (lf 136348771008632) (lf 15771984035) (lf 15771984035)) (node (lf 121509793849541) (lf 963869284760207412) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407411765419) (lf 119855224062042) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5436088337) (lf 123154631229464) (lf 936833390257684506) (lf 5436088337)) (node (lf 31339638464533) (lf 963882476215304216) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916739) (lf 981884781841825846) (lf 14295916739) (lf 14295916739)) (node (lf 2007221) (lf 630578718380752904) (lf 2007221) (lf 2007221))) (node (node (lf 31338296188951) (lf 963870384875814966) (lf 8560145025396877279270) (lf 31338296188951)) (node (lf 12685058221) (lf 8264961085922410414108) (lf 12685058221) (lf 12685058221)) (node (lf 999919527894007962) (lf 918844282663174216) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195149) (lf 74771488768008) (lf 3195149) (lf 3195149))) (node (node (lf 11208532131) (lf 1035944471588290644) (lf 1071978764487606342) (lf 11208532131)) (node (lf 8412670172896167501956) (lf 954857687458938924) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 128108474179749) (lf 963886876946251860) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522869) (lf 855760899175546892) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13490004101) (lf 3244399) (lf 8191102048734865047574) (lf 13490004101)) (node (lf 130303739125901) (lf 819749693805658136) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465227) (lf 1035926878798266420) (lf 5436465227) (lf 5436465227)) (node (lf 69826572574827) (lf 1035953267077333092) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10134659219) (lf 900805692213133323) (lf 130849266139168) (lf 10134659219)) (node (lf 34638441930775) (lf 981902372551442456) (lf 34638441930775) (lf 34638441930775)) (node (lf 14295916693) (lf 9150639002936354357302) (lf 14295916693) (lf 14295916693)) (node (lf 16577781943) (lf 6124994647185017716744) (lf 16577781943) (lf 16577781943))) (node (node (lf 981870491076804746) (lf 954868683179196480) (lf 8560199070791429079082) (lf 981870491076804746)) (node (lf 35738356228129) (lf 8412670146501176623132) (lf 35738356228129) (lf 35738356228129)) (node (lf 69825364418639) (lf 981894678385999944) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227927) (lf 999873890375745544) (lf 3227927) (lf 3227927))) (node (node (lf 12148056227) (lf 1117010364661170262) (lf 12148056227) (lf 12148056227)) (node (lf 57729259986953) (lf 9150638997438796218412) (lf 57729259986953) (lf 57729259986953)) (node (lf 108203214782563847118798886) (lf 9150621005030519259220) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342661) (lf 5682272796012252938260) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p35910 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fc0a7535788d613229aac66f0e394d4e3ed87c391121f0a0d0c6730e39067e0d0871b033d053e035814ea53f03741c082ae8f774a7c3dd5351a5321fc29a7c5930b2a4d36271855c8feb215c3fa47b581b205843da47b180ca06d43d8836aa6970c043da481b8fee206a3c6c89f0f194d2604280d304d6010c04d534781e6055c0a2534580620f72967c73703a1484603492109a57391c3968d2aa4d34b3c12a51fd80a247f205bc0b70d5249a29a1c26b01a649b210dc06504351dbe3b780b6a6831cbc72f533f81da4cf624a80caa5674acc04f533b8572032a3d8c7b10fe14ce6030928ca66f1aa425753358702072a999c089257d4cc694387508e930184045874926214cbe3c78802a65b14242cb532b8e6a0ad2994c4191afd4c9e2cd84b2a64b1cd472f530387324c0a94ad295016d4c8e1f984cca52f200c40ac8a11029488604882950195110604984408ed3018405b8769113e1d4403b800724e1201605b9297028d1db605b87690eda227c44a8751100a01d400483e890034884400531b816e1da43b6889f112a1d44402931b07d111160498444a64301b414b80caa63f100c256531d80c24c6e004807696d30e045b45319892a165a98bc3030f694c5618192bea5fb036424392fca62311fc030839926214c4e030931187fa0faa987c827095d4c36959809aa6170a9c34c530985421a623b9c773016d4c1e05b8769113e1d4403b530580c205740a353038c9610aa980c59d24054bfe3aa882aa5fb0ffc3a0c0610e814bee3b480b6a4d349a415a5271a4e2086a979c06125e54be63aa87cc80f7499c03d52f781ae4bd6030807aa5e700f403952f182ba035c3da52ef8e720732976c061007e101403a52a587020ad293dc59d09651ed603092a510ae1ed410c8011000e49ea952c0610eb21e0c9525295a52a08723f9c8830fe549f605b927d03a14bae94c8790a503005c05b92810e7d1ef642b87bca5d3032426652e780d6147c0a847fd912a1ff2972c41307ad202e3fb880aa5674acc05b476b8ed602da941c0b7250605c2901c0b70966480c3b452e3a586072a970c7271d0d4b7e3aa8760a5bb135c2bb854c84a3022412852db905a1fdc3b352bb8e52353a451c08d01ca0a0495d47458e8a20b2423c8a3108d1dc63b880b69063228c41847b98f72488415752d98e5a1cdc74b47b1912a1ec493752d78e5e3a5a96ac4970d314b4e24b80caa5a312742c9529181c64a42967c0b725021eea966c89f0f714b2e1bd82b4a59307642fc821ea58f02dc94a926ea58b22543d852c38f461d5644a8754a58305740e552bf80c602dc94b814a8ebf22843af526ba4d60ac295ec5d124eb1b0493a885aa577015405252a9811201940ec92a904a61ebc95cc8a10f754a5694a87b0a56f019495452b58356061405b809d25671da444f875ca563034c13582b0a523023402580a4967f2cfc5a681f9173d1eb6025804d034d1d264058745816e1d243b9473d8f5a1ed439e87450ea2202494852af8eda02da3a0c0b70ed21db439e87410ea22014948d29100ed4ab644a8804a5571ed442b8808a553076410d52a7873214441f8477f80c603640b080b70ed21db439e87410ea21dfc952c073000a0512951c09b055e4a863af929f91421f2a94ec0930926032a94dd297016d4a4e94980b6a53322543bf52978efe4a5644a876ca5271dbc90c81448fa31d143e8529180120faa3bdc89f0ef54a3e031803d01ae0574946c07324cf02dc93387508f27220c3c95277a4ee1eb2945c1b302894a2644f87ac8f1f22843c75287913e2002942c0b725071e3c940c8a10ed549fe3cf81cca4fb499c3cf47818f02220c3d9527b828a01cc93cc77b24ef227c3a8477791421dda93ac8a5111549ce3a287b4a4e31ed405b87450ee149be0ec8218a4db0abc935c0b724d31f24933c89f0ed1499611e8390a4c34984931c72724b5498660287291801497e5448729150d49761069224a4b71cbc601525983d207ac36b525786ba48d292ac0a108f51f5e45187d6a4a31b7c92852538de20f94289525185920bc2927c0c90b2949360f280348fc322943f0524b89aa13d2924c1430611223644686c090671e5c3c4c89b10651d2e0a1854d108e1d2c41e85148e9f1d3c3c45247905e211645288448e9b20fc2a5874d10914916417883b914a20ea921c34906960b5c130524185c648fe3ee874f106e13d291ec2e324771e5c3ecc89b0fb148e62988596a46f00bc01885c6a46b15cc05081a4a4671bd4918c1430a2948be1ae871c899f0a7413044c5898a02fc26743078dde0d9c183522d89a613ca915c01d00620f5a0f1c1e303c20d32914c349069a489e04881e1053e0982912c6df06b20bba911c7ad2443227c3e4521f86aa0d323f7c89f0fdd48761ad871ca437201c90cc8830f01485e1a982cb05dd485606180c7006907960f181e50dad484e37c8590a423106c041520f893a032a906c56b08ed214644f8850a41703fc09852098ad611ea903c495099948164009203913e209a900c29b0d3516962d2871c8423024c1cd8210a3ff12542c951fd80d203ac208808284231164249843c840b08441028034a3f715cc1b1871ca3f315cc38e485d914621728fbc56b0e3947d62128550a3e712ec26180caa3e3079c14e822ca3df15dc26b854aa3db128c8f5c3e50811) (ReplayFast.packedGroup 6 0x16bc95e413382720074099545f853e0de2a2ec589087d0f7e07384ca87ab0f5401083dea8b7039c054545980ae11841cd83d6a8af1b2c2f24a418fbe0b8251cca410e5228e2a2ac43527c1514e165834c8d7720c442e85cf0d7613caa28c4dd0a0d513e3808526a89b1c0418c544b86b2083417b544986b21c72a23c2c905e551161ac82f0a887096490f54418cfe1942a1fc565086a155aa1ec567287705ec2ac54398af2153aa1bc0870116505c26a943590921e2427a54338252141aa18c5bb0b7200d2a17c4dd0aad50b61aa871ca85704ac17a542982360642a13c7c704e1509610682eea8470784130542181160214a0d541f81160224a0c541d85760e22a0dc4a708a950662d88652a82f13542a8541580ca20249569273255e003410d54138116122c42c54118aca1572a07c057014d50363af88029fb7036c06780d91fb5502e1cc83ff28130faca03d33100ed50160318511111a486c0a554038312026aa00c38106d54ffe2de8662a7fb0e043b887f506d54fee2b681a8a7f300fc1fc83eb27ef4cc403a53f58096029a9f9c29b092e1a5a9f8c107029d4fbe2c684e30aad4fb605f80bd26f24fae2de8698a7d31a842f7868aa7cf0bfc0a253e583720c0c0a253e38bbe104c1ec53e189c615842c38556a7bf0354022844f013d4e3e336938ea6b71d4403b45c58b8a4d6a9dbd2c5276d171e2e386d6a7bb15c438e53db90160fa2941c08925054f6609893d786c20bba934c08924d11d0e3d58742a7ab49dc10d53d3883613329e8c1350ae206929b4c28526d14f3e424854a84db1f0c13653cd85320afa9e5c1d525e649dc10c53c985920bba9e3d35304d94f162418858a7871cd452953c18072100c227807525bf4b7c04e53bf85360afa9dec66f0cd14eee2db85e2a77314ac0a853ad86f20d5c9d653b7860649ba9dac06b01951ec617e87b0a76716bc2e953b1819e00e403953af8192131a9d6c2d106994eae14c933ea7531a6c34c93a78b7a19a29d2c39507d14e8e2848150a74303fc0a9535f80d64d7a9cfc1cd013a1d7c3d0539d873a0f6a9cdc039030a4b8a9ccc30125154e5e10d801507d54e5624e9378a7270c4c18586d6a72317c4351868aa41f0a9c907538f8b6e19a29c6c5bd0c254e2e180928b0f020872995c7570eb21e943e8932b03a14e2696181cca70f113c04e53858e72072a977d2ef03954e0e36c871ca423012c0719210a70314440a5527f90b249fa987c859261d4dfe0178212a6fb04840ff8034a6f7169c2665379854e1a6a9bbc51f02a94dd60ec92cd04a94dce1bd8378a6e30794109536f8eaa01da9b6c7470fa94dae1ca83eaa6d311b4054428d865e2a6a145c28d0e320a2a9b3c82709594d961538378a6c300bc08482f104254d1e2ef83daa687210c445531f8eaa4bd2989c75500e54a56073846b01511ee61338089252a001c3dc5305811209940eb87b8a6070ac439b82ae873f49e4039439d873e0e7436b52fd80aa0a2423780a8a5f70a249b052f1836e2162964c7e10fa94ad6069804304d64a52959d2c524dd4a9e0ae928a863b1fa43d14315862a1b3c18e52a3a5560faa94ac08525454a3e0429342a4f70214959527180ca49c2452c0652529228606892b4913f022c97e4749890e1d2239ec0670e79226e0d6928e912b036c98f4893890649ea448c08b2605223e03392c8911b12249534889835a4d1a442c1ad2609220e0d692f090fb1204989407780c201da039c06100e501e6030807880eb018403a4171810e05c210cc0650431027e042809e84a702241294173810e05ca0bac08702e90fb603383ec87d7019c1f5409b810a026a214c08b08510fa603383e887e3019c1f843ef80ce0fba10fc065043d0876032821c8297018c0a5414780c6051a0a4c063029105160318144884f022c213409d810a027212ac08904a910ae045842a90ef226c446483f913620fa42fc89b10bd21b644a886c8fd322543f44779912a1de242cc89f25f51cee44f873a9027227c43e47f9913e204a07ec7f901f91f7e3fc87de8f8f1fe43e3479d8ff21e723c5c7f90f15213642c884c90872164421483790b220da411c8591045204642c88108f3721643cd4873911221da435c88910d520864448820901f22244074861911221823a3c8a50e8d21c6452887290cf229443347f78fee21c2416c7f710591ffe3fb87fe90af215c442486f90ae21ba3f6c8570fd91eae42b87aa90ab220c42a47eb91061faa3d2c8830f491cfe450873e8ff722843fd47a991421ea2360c8930d81222e44886c08eeb223c360474791161b0207ec77501f9005e3a380168e871d0c00b473f8e7e005a39dc73b002d4b8e06b806125c54d8e0da836aa4df0194937528b81f6018c945535d83564d72267c091099d10f6049843c815b023405640a9811a02a22f2c6db0bc90bce36f82f285eb1b7c17a443f812610fa221c093088508b6036822c84c30244130415580d60552041c0690105029e04680a6814b023405240ab811a02aa0a9c06b02a5054603581508bc71b6c2f145eb8db617aa2f3c6db0bcd17a636d85e88a0f1b7428342f18dbe0bc217bc6df05ed0bbe36f82ee8e1f1b64387417f811e05fa90bc6df242d47c603691f0a6c30a1c38e535f854e4b4a3dcc7b904a54b8e9718072a6bb021c07a818302e14d6e2e18034a6b3)) (q (ReplayFast.packedGroup 6 0x12041ca95938ea24a1c1f4559180da01a403595679e7a3bfc0af8f1caaab009c00c85db07b541fea7889f69e9312b439a84ae93ef42f424f80692ac641fc299853908420e9c035870f0dc21bdcab7958b1e92559c4ef85f3217e05848db49df92d6277c4fb84d302865552ab3c06b00d23d947878f8b0602559a83fd59120fd563e034958f23ba101c7bf5591a17a01a4387956f2b16563e1fe83fb1f15562e0358069234e3dfc0b090b2a0ff01b403589572b161c3c37b956f135241fc85985f3217d563633a871cab17050c4cc95898df21c3aac3c11909f5561646d84a911d1560e37d954ca7f30e549fc5581a6da0b82abfca4128c555ee9b28614aadf031c37c8594aa9701a40e48f2aa7d7184c9f58614a17b552c85e956eaaef4004abb957b2afb3bc40af8ee8aaf701ac03481652af3055c781557780d640040348efd1dda056c790557580460064098836102694006800816902ba058c8025001aaea407c0b09000aaeb05640b39060aae7087c3c0814aaae3057487d556f818e02ec266906aaadb05640ae9024aacf17cc4b550bdaa96031c2998595217a55aca7c95669e9301b403580691e9241fc0b09156aad7031c062806d0bda1a6c8b9d56b22e245ac2f79172aad755ac8ee85f123bd55ae2f985f923d142f60358069083246c485e81611f0d55a6500872b13e1559e51f872b142155964de872b133d558e37d870eaac3006401286730cee084aa32c36328c9557e2b3817b034555764b281c912a9556e3eb82e292f3267c46281c912f1555eaab88daa3f327c40e4898090870d848fc47e590861f92aacc5670e3925fe46589db039225faaabc739117d555628a924509e5554e03580692aa342447af954f82ba43d2aa6c06d00d60b2418d506b80d601a483590951ec6057487c506b80d601a48358f0d02be3ca2835c16902c241aaaa5c8e90e6a236aaa4c9f10e722602aa3c64107b555164cf873912f1550e378934324a5550606380bb099954fe269953d248a48caa9ec11928c154ee3ab880707fa0fa40048074a80306bca00534b82c24d2a39ec73d043554e61aa8348aa6f075410d536f895a4dbc41555358096038c04155338d2216f43065531817e02f434e552f88c254b61cd843caa5703d40c38172aa53034c957552786fa0ad2a92c35723f1548e2a48174aa4306cc07d814aaa3f018c0dd8770aa3b1394a8dc3a30dad519e02d850507b94fbe2b2842d27dd2dfe439884a96970d44a3345cb8faa1f7c3a3889d0b961c2a539cb4b2a3629cc08c8b7eaa37045408d8af296972a5c5a581171899546603581510052032a53fca7f01322992a8bc3510e39136e26d95158e021b5a2e9c3af09f620d441c88610fbe174c35e82e4aa270ebca88c5b10b9d1ade35b86b92481543e2b685aaaa1b1c6438b950b834a068c02980a8aa1319f42d9864c879b0f041e68034a68b00749a2550780ae02b29d3c09301224e9aa82cf3d229e0fe48a855038b621744520ca4110c9540637b86390e1d4f569ea8076a14720bc41d8514a107428c84d82fd210553a606180c10126024436586f729d153fe08b9460a9fb0c048cd54fb822613d27dac093011e159c2ad4fb1a9f63ed42248fb0a9f7112c22690a8a73706ac9cd54f98dee1c3aa7bd05920aa05a477d54f58286425c83681691e1d53ce322870ea9e3191429e54ef8e4e1cbc52c54e5812602449c7808d005a006c33794e4a9db222ca75c83709e553a634d866aa9cf407c80b81851f35539623c8477097a0f6aa71c8610fb55386104828aa9bf0b0c08a82e2a9bb0b0c17154d986ba023404794d8a9b716c42e854d98ada069249dc4250c992416049808f0ac6532a47bc8f7120a22dc08d88ce920b045c08a893a91ef22bc47b81191209535e7ff8f8d030a4002924c6f5249153563ee883728c1534e26a94d182324902a67c2e3299b1f7c41c53d1811a00a400d808f27a2067aa65c4dd0ab94f0e2ba854c8c03180436b4a1fa786287aa64c8610b9d502e243940aa98f08ec1c854498dbe5122a62c1d126274c4c3d154c3899a11da9a6c093011e4d32964c2e325920c22a60c71b072152fe93c8144a97b015c05454bb83da07bc36b54b98dae07bc1a654b781121dc2a5ac49d0d3552cea2d8363014d52c6243839907e24a5c21554af80ca075439d448b89160e642fc83f0a95b022c2448858a957034c06e8eda83f707540fd54a981ca09e405454a7809e020aa51c7272945529631586271b21528e3978e90a9431884312861d1b11527e39787271b395276a4d949d0e521cb46a8549d9d361cdc6aa549b8e5e1c9c3998d52a933138ca1d54978b62174aa4ad47f0196023c1a65493889611247cf54918e6e3972a47c72f1a614fde9fb83e8a16f42d485b85f120f9523624083fd280e0fbaa45c03908960272a44c549084d521e02c8134a90b02f41bc54838f261d8c04e4171836603ec0b85481a6261d82a3fc091053e032aa3ec0f301f63e3aa3dc73f0ea551e6789864b1e1520160318804a8ef017401a54758b7e1bfc36b47bb855e1eec128425383ae09941295473891e17bc1f554718d520ad2a37c10702a54a6e0d6929b029151b6294852f07ad51ae142946981ca02a2a33c37105a20d1aa32c573014606a2900c49d2401518e2d785d0a8c3134c27a45ff8bfe4af6433885a8273) (q (ReplayFast.packedGroup 6 0x3d8a7c2cf85089a3b92885c1dd1d9701a47af41dda0523ab403581dd08060fe47658537221642c4aa49110a217169c8d350ab818e02ec22d84c89d970fe420183a707e6031c05d806b2902169c2d490b322263b2c0ae957511961c741d784c90ce623820eed0291d5a07742d383f3004e00642878ef92335289e013801907b619cc1eb4843a1f20ff487a41dd87e6009c00c81dd2216143e2828a2683bb469c06b884307e601b403583ff26ae14a429b850511a2229c47690ab22ca0f941f086e70a1e1c2c44b81db03b94d5e8ce9051804e0064513c3db07ae19ccab3484387e6009c0118019144e14141ed83d7026a04c436d86731085289e035905107fa289c8525051a0a242a40ae9108a0a3169c855815d2215413e8cd85a72339412e1fb8f5ca05353c409e8a1b94361cbc50a4ead9d5a40ca812c3f3018e02ec9bd4ead87e6031c05d956f07fa0ffc756904f26f64142756d56f07e63ab4aa0901b87fa40da756c3f32ade0fe41fe8ead0b4e40da807c0c70176008c0bf835726ae4fea756cead00d6413480790430b524094ab680d72af6111c23484592aee412c80d848707320ea42a38557084e13f440b93470eaa4bcc814557b818e02ec264557781ae111c2358fa721470614851556f80d23bc20eec1ad24e1076e0ee81db0e8d55ae40392ad24324abc0058146a9e31664a78555d87ee3dd2a78d4f107e6031c05d84cd2ab9559e0118019026a5586098955f8dbe210aaaec069042e3d8aaabc5550b25228604388a0aaab20543d7554b8e56296aaa4c15d0c2b23b439388f08c23185436586109d5b009c00c86dd0db60f6c75650c1835a4302aa3c039251953c610b83f3018e02eca7884cd206d53c610b83f3027a151428294f0aa8b423c0ae90f2a9e35504a40d1a528130fe48cd5347804e00649a3529b87e655028fcc19d014943160118019032e0d4c09b50a38072520404e4ef59dea43140c38fc49deb06240c18fbc946f04f42a14a2782ba44124fbc73111d9278e181929a842f12a409e8216930707549384981a52e109a4bcc399084d0ea6011952502fd0c160fc85d4842f1cc4527413d80d242f418283a9027a085c4bc83fd07ea3d7428288fd2b0925e6aa98ef4842f0fcc03480270032085c7af95471df1085e1f98069004e00641fe83f5042d252e77c8f5e827b0ea4182813d217a25e44a583b5064e3bd24bfc02700320fcc1ed806d00d6278c5138a3713f60ebc1f290a5060245824a5d0bd027a0ea418289792b063bd4196894b0952250a1dac3b512c925e64c184a913090ea61828645027a5512182c13d217a53c418285332a8a555caaa955f02be01a47af83fb1ecd0c1609e9561060a14e4aa24305860a53c41d48143027a25e439c872b131925e6011801913ee25921d4c13d2a910c161829561027a53c485e849f00d226041d4897902c614e4210897f074e47e437a84d3214613da1d4c0c700d60ea24efc015000e50224c0d561027a53c4063806b2aba0ea62ca906c860b0ea4ab0813d29e242f424f806d00d2559c17c8143133226044f891f90a721084aa58f2d1e3a3c9c1d3956f0be60c0c18289df2af63c8aab3c0c700d2559c2ca8f2aaacf558409e94f12abb008c00c89792aba14e44fbd58313ed558685e958f2ade1c3aaafc06b00d23c441fd8f08aaaf01ac20383fd216a057488a555580d23cb41fd8f26a9e304f4aab528186ae557a09ec13d25021c3c37b956f2ad62392a5ac3b90ff61d4a940d0bd027a3bd2857c5af0b9d41ee26992529df30ff420191969deb1914ac288c4842f551c7ae413d8046006409e9583042e27de09a88fc93230ff4201903e92273bd41fa8ef291fb01ac034957689571cd452a4217a17a031c29685390b2a5594ac5806b00d20ff41fa8f651e1e3ddc0ad85051df104f685e806b027a085c25583fd080623f40b381612012141485248fd80d642448cb81590a0a40ca255c217027a14e429689f7217a1b64063806b133e255c4cc81430c82268c25590970b1e158c47e835d0e3a41ec4898991094e26c2489c93100d6558433b907303f2244a83dc8fd200704ac4d648fd933e01ac47e81c320c126b616582f08957255c4cf80c7018a01ac0b483230c7624c44d489b1094e26442b794490cde1a5c4d6867d20e1085e036806b00d2559c09e85390a5a27dc0358069042e255c4cc81431e0618eca5a89a8842f04f429689f7217a085c25489fb12de050c29683a9818e01ac03485951e1d085e035806912ca27c40a18f0907ca18ec508413d93ee01ac03480270032400c320907b0c8a0f6c09e8965133e276c8578a0c827b19140138019217a19041ed806b00d2017c31d92811152255c4ca89a31352085c4d884ab094252d47818f5d027e04f41d454b5818a01ac03483011e1e3c24a5a85f91e254a06254806b00d2278c4b78a27215f0ebc7ae83011e0d0ed6254896e87530ed41d49280a0f727dca7890bd13ee400c3208027003214cc1ed907b2ac941fe09f813d250141ee1fe8403232e009c00c954702c2031403590ab214a0ff431d89a9296a17e4857500393ee42f436c806d00d6009c011801920fe142429995912b2a565c0b38161200641ec09a813107ae5554421559780da009c00c9547229d5656036806b2b2a41e40ae90e6ab2b00fc20180db00da01ac0b0907d00ee) (ReplayFast.packedGroup 6 0x2226020955c90871ebc10c450f8b4e151c2c743e18aaa05fa128c5a90e39085e12887bd296d077649e83e5129105c60ee811311fa0f84034850f1ec605c424081dd00d63c0c079806d1e7a031402f8f21114e06b406f821710864a649f288891eb60be43b787a526e60742421c06900d63c0c0d6805f255d143e03483e100da3cf40b8850f1eba0e5442187852536169caa98f64908701a41f0817103ba01ac78180f307e63c840d681470a1214444218a368a1f0fcc06380bb099a27dc22381dd00d20f841f98ea10a1e3b7c020806b1e0603cc7908843035a55b428487612532051a4fbc3f3018e02ec0138019098e0f5c294884380d201ac1f08f0302e223442888eac8a1f4d5c06380bb003211ac26394b323f21c721f0c3e101ae033c0b883f907e6031c05d850f09923f0c23590f28a1f0f8406b884287c3077401d80731d8a143c0ee806b114e1d443bd817107fa017c87c9095035a03cc1f081468a1f077403583f30a1e1d4c3af817107fa00ec06380bb26ae409426388db088e11ac82d8ecb0aea42f44fb505ba0c255b47d750258eae1e940ee806b0b3216a42d3871d1d96418484b81b1039a06240c18faf204a4162765c1dd114e1d443bd817101e63b2c87d904f837614440a34ecb83ba03cc3a8877b02e2017c44281ad07c30f8442c4ec58ea21dec0b883fd07f20774035908f01e63b1482790f30a222212762c17107f20ff494d919a9d6b09ac04d433b8676100c20291da8677472420391cc82e343d40b88ecb01ae077401d806b0676085c9899090842f166410b48ab835a4b8a19dc1711d6a3b2c0ee806b216206b4079816301ae00ec1f98073268e1d443a985990ef61ddc442811f0a1213bc29e428781ae01ca0b8c1dd03020a1c0c48fe302e23ad4765833b0176006405380a50cee008c0bf856508c23b1438e433b8176006405380a50cee008c0bf856507e611c4287871c850f060c86941719d6a3b2c0ee80bb00d6006419d81710302060c86f840311563bd486c80a7014a118414390dd2192022c23f889b20b5437e7f9902521bd4c4e0d6934682e33b2c0ee816302e20cec2cc80d7007601ac45580730eae1e940e681ad0356416a455d0251fc50cee76581dd02c606241ab88aa82e33ad419d8ecb03ba058c06b803b00d601cc3a8878d262642c486f818302e14c4e76581dd02c64c4a19dcecb03ba058c812833b1fe64c4e10b88da867707740c49313035a3b2c0b180d7007601b4aa4821722d20cec98b91c2aa9306b406b9346a62701ac8485025817600640cd956e9d6b3ad40d6806b036240948594eb587e6031c05d84cd1d9607740b180d700764c4c2cc8ecb03ba058c06b81cd03ba3ad40c48fe29d6b060c0c080bb00460064053856b2aee3ad40bf80bb0032029c22e856b2a921b1c2d38556aa9302ec00c80a70ad60fccaa44eb587e63ad4aa455778176060400c956f86aa029210bc59d042d55b60c480d1013947e601380190ad247e2aaec189273d442e2f186d10a0d3ca6a0a83f10753003c176c01524e1077606381dd01760fcc26682ed075201a47af8f5d07ea3d8a30acf251e520fd479341dd83ba0bb40348f2083bb185417683a903ba0fcc03481b11d423bc47af8f5d091a0fd41ca8f630b52554caae910b1dbd557602f808501a21dcaaa9c0691ebe01ac7818511091a031c062880b07e217b42fc869b1ed15526aa9871ca217554c38e95492215554e06380bb290311b426453e18dfa184a991c06b00d23c1c855c3f51e1941461fd955c8c2b0bb403680691e790bb6828803f0c2a077485593e1264616642d490f5036240cc75f871d2902554c1769216aaa7008c00c812ea90301ac84880d703024d1a991c0c727c202ec99153e1a0a2100c30a91a4a7130c0c441534782ba4e2403950aba0a200fc2018615075207741f9806b00be520484890ab0376468caa990f50116122406b928ca18b1d4403950a384d6027a828c6150752465a807c5b50bc518561d4806b07f255141fe83f903ba0ea41f980c70176403ca4084cd0a2223442988614a01f01ac847474585f22292258c74509613b260ea821893db1a042fe48d78a0a414222fc15d1d910ea61f9850f004e00641d4845f26ae27b41eb844708d6235c819900f1fc5406e41c87df05d1403e0348f5f019e554c87a871d218a428c86948d791ae0fcc4f6905091af117c1f98027003227b41eb845903ba031c05d806b200a40d428884cd11fa23449f0900f11ae152480b49ed88be0fcc0ee806b0a0a40cc8028511203e01ac80280691de2031c05d815d11a214a4266445f80d2117c2828ef1203640ca22fc3f308be414481b445f93da0fcc03483fd08bd27b61f989ec88cf1c9c3978a5487530fcc2808467075227b6828903288cf01a4280845fa0a23bc21d4c71707e6009c00c850107ae143c2b283a908be15cc233871b03ba15d4035802307fa0ffc81b9095235a43548d981370a2215249a382ef13da1b54ab3c6cf0a4d3b2606b90a29d8b3b242018ec4aa93008c00c835f06c604baaa0c1d924e153c60fc82e929c617529abc0c7017611a426451f98ad60f5a8b2c44d084d442e05d801923f140a63e882ae8a1f009c00c86dd0db60f6a0eed02900d207742878ead8b4e3d92287cead03ba442c1f9916507ea01a401380190a1e3d728b2c1dd00d2)))) (q (q (ReplayFast.packedGroup 6 0x1c8452b41e3815e09bc3368a29129a18e4042808b011219c449181f904e21f144118457075a26cc1d889e508aa1efc4228649010e19640f18fb90b3615d42aa854f140d166e04280890a6a3f5c2cd87c083c702bc32c826f0cda28a44a68639010a022c0448671124607e413887c51046115c1d689b3076227943df88450c921c64043818f0aea153c5038555218e078c2cfc0550425063e04580850c72022449182710f8a208c22a87bf0f36211422380870a6a1f040c7891d140e166c2a7418f810e0214044890d015a063c02a859d224902be1378087011602140448651015e167c7fb8fd31f7e0d0c7f5872314ad167e057894d04de19445228639088e1c5c043808b010a022448a89230cf220743cc884b0b3e2434412891d140e11042218551282e3f44249839b09ae27947ea8fcf13fa0fd429589b28b3f021c042818f0322046c08989e5124a124c2d58a170b3e16847fd4925888210fc26e839b0a0d20960438085099e2494064849b04c200cc0f7844302f615647db8fc11f7a1b344124925888210fc1d0943a9243007c010887984c2032421f46b18bf21cf2057c94d04de194438b86b1015e039c2d58a170e56295a057ca45015e18e42238717010e022ca5e80ab0152014c4918679103a212c13f8a070aa2505c268850713c909fe0bd855a815f18e438b8711015e000c04580850112098c33a92fb050a09fc514912322ee507c43c82b110461f3422b8755075a173403b89b322fe107c7a846b1929a09bc3288a450c72111c49080bf088210fc01086b111c6247405649218c72111c48a80ab0152007c0108443087e0324130891d8e321c5c48cc17b0ab21b541a64915948a1ac6358863891c702f405f8261006610fa328c26f148a2534137865090f71274438c2a1019520962fc86171471194631c86b1088e194433c481d8116021404487c3104221cc13884570ca607cc1d385ad0b66179c31b8a388ca3022c04487c714a2209440e88710ca2194c33d85ad0b6628e437b86350c1920963e38a510aea022c042845708aa20944f283ab136618fc29988eb13fa54fcab18970904b14e429b89b30946285a3e3c72714ad1ac604580850cea28a4a0f88791046115c1d883ad13ca26cc29a8539142e1cc4528426f929a1ac4137872914991ac63368671129a1ac441287c70e522452358c94d0c7219b4042808b08ae09bca1087c108aa129443d88e30d621cbc4f3487b8c7209bca10887b0f81245e3948737131d238e1d888e2922b02140448929146207e413848e38116021448a89a5094a0eac22a881f0f1213ec08c88e2922b14ec48a487b84de18e404580850a6a14dc43d866d122a19c448c891d094a0eb422a881f10be245a48ec72f1371246631486271371245e2ea81f92af524563978a2a90f71cbc52447c18c721c5c04580850112284c338866d123a283c0fc82710f821efc3e287d9108a208c22b83a7075a0ec44ee89150a0e21ec0898a1d11ba0cc41744915810e022c26884dd0aa22812353c17b253509be31c826f01160224353941f288224a433a8a308d4f18e4045808510f2208c22a84a508ae1cbca10826f0d4e24544dc8a2b143a0ec429a89e6922b022c0428879104611542528457284221ee3588a0f13420ec429c89dc8d6314ec29b89a50762265a353c675122a247429d892484df022c04280890d4e194443d88790f8e208c358826e8d4f021404489170d4e09ba48bc08b010a1f1441186a508a918e631c8673139e1ca44ea46398c7228a43948a308c7302140448639122e273c3378a451246507c0fc942710f5245e33b89ce8c73271c31c89170ce219dc4e68993283e21d43c489190e5e274a48cc533138614e44e0953d119118e64e38085011207e413887bf10e2507c49085af14721cbc48c86f70e1e18e44c9866f135d2486044808503f209c43df8871283e1f0442f85d10c32186c3138a3929f22466524866f13a5245e4e38915122e19bc490941f10ea1e2448c957b8e5e24924f0c2d1062d246629c89190a66246ca9e88b0938f27844e386710cde245a4e3c9e10c521cbc39a957b0cee27344e389d3283e21d442f95130a6e2702abdc921124a2474a0f887510be544c29b891893c318a4042808903f209c43e087bf10be21c42ea941f075e1cbc39a957b0cde29244f08537142555ee4e089c70a6e274a4a6d57b12991ac63588454ab0b1cd44a6557b8e52254aabbc353068d1db63b68003001e4fdaab7c859001e0fa24efc9df043d55763698612aaaf16dc33685e4aaa71b5418d54b785960d4c1a454a1872a0fb29fac0e701554dce24d82a10cbe1a5a39ec9df0e794d5e0ec821ea68f0ec4a4b4e7d8c52188c3168e7ca6470ff419d53139b1e365433e8d989b1f1a0433f8d8e9b270d3413a92289b17186c31486271b25361e6c594a11b0d4bae03480e3241d4b8e07193f4a53713742ac45c18b8200d2901cab5153e0c9459b51f9872e112421351c986f20d441a650df81d6107404144cf83ce133a143c169050d437602484010b9a0ee2864c4992aad42f633785c30866198a34ac1df04591a4e34980c90d2917fe2d794630d0217fa82dd2eb02e9409607086af24053b2e02b80a49d8b014420b80829d6b17e410d4ead8ae606a251bc1891d6927de035932307f20ff485448fd8ade141a453c4d509e5) (ReplayFast.packedGroup 6 0x15c45148a2b17d60e8c220844309360e841cd850702262794941872b0e6a14b47fb85391cbe341471d8e912a8636724f2cc231cea33b458e8e7705860c8c7fb82e31cda27943ed4c238e521c9c7228e730a5a3fdc29c8e231faa39ac7eb8d8297d71b6c339952487472d2c1d1844117d6110a1d1c3cf0ce6448ca1d8b4b02ee308c05e80c904b611141d083a32b6e178c20c84ccab7f1bec1688357068e0d2426781772b7d063e31d94f88143159c48c818f0ce6028283ad1390a2241d2ae6c3e5135d572e17087d7107957261cd8442ab8f20fc42446b98d722902ae2c05301493d4608a8f50ab87070c0c655c1a9c6518aaa1c57709ae16cc1619542a6df15e49b755bf82a20c7aadec6bd05cd56ee02980e5014956e62678346ab6f15bc0499369006a0e6c23d95b5832a141aad9c34d06920a7c13055b1864a0cc455755afa52211eaad6c57d1c3948f61618115064648f40c855ab82265372ad4c5bb04021792ad3c6fd0dad56961d381130a0d568e1688377068d568602e80590a0d567e36c82d10df61b5a611cc2304c15676168834eab3753aca885599875e544ca75d4eb10c5565e38d856d02fe0d32acac4d31c3149562b99254ab230ec47df558f9c8e1ce469a558b823213d2611c5bb184550ce1d886baa28308a4a194beb819200cc1304bb98e562f9c5dc8beb09aa0b0c37785b10eea21dc439884922821932abfc117153d55ee1279418aaef21bc404556d85a22d2c1b886fb099e0c5aa01d40310c554ee37d8316aa5316cc3418d52932b05c44ca53e785860b821e9d4e305d102861ab856527ce10b40bd89190ab21b4436a9229069217a414f83d304c20284012947eaa471bfc18d54218dfe5082a38c11914d102860509470a99f533ca9e551b8e121742a84c6d92a2d5396161832103f20b82a59c85f29321742a55c055015924662b38357123152961d0951a97e330143958bf0a9331864387492192420b8aa46c16f0ab12486a0187dc90f316cc341864c831f21e4490818f06ae05eca38c135034d5106744872b1ccd50ee1a882d106e20d22a19c6ff13c121e6017803110f1509ea7182e6a80b218c43287df106e501417354218452184aa02c6bf09f1500e41b84faa7d3046c1d884fa98df322c3958c6ea7cf13ac0be8558a7c70ec491653c18dfa18329c3c4d509a638429bec11b286d0a4e1ad8292a6df15ec70853698ade0f44a19536186b64e0a991d3230e5a1c9c69953239a6a1ccc73052eba5d61ca43938e08a5d7382c3978e0ca5b34b64394872b1bdd4b6670587351be14b5e94192bb9cee1ca4952c7271ce539de9418e750e5e39da941c72b0e6a1cc474d4a29945249a639587351d2d47e68bb917f98da1ca463851778e561cd46444d3d9a7a1cc439987271a7d34f669e872d0e7239da69ecd550e5634f28a0c71f0a9544de0188021026939263418e48897f12fc0655123804e448a149c2bb052544962728034a247031c22250cf89f2432e41b8862a18f041c0bf50a391321f5c41882e30d7e13d2828d1ef248e518280dc7291915403e10485ea9ff318d48074fd78afa3f5a7fbc63529f1380e2bb953e9bf737ec7014feb8dee18327ebc3e523bd37ee3408dfa9b2319fc3418d909fab19fc3418e6a9fa319fc3418dfc9f9f046c08c8a7a9f83139c36b4fbf89aa505c7ded24709e5387e2be8e1e94cf046c08c8a669f7315f4a7a4e6f8d861c72700d221071934767008d210e523472700c72d0e6e382a6cbc67d1c01354e1f285fc8cab16cc34186549457354c39b87391455354e6a9872b0e5234ea6a9cd530e6a34fa692cd290e563492611c1e10bd1281e5038c710e5a308a6c7c3af2459353696c8d4c9a9f363c6cb4d4da576353269ccd390e721cdc7374d399a9e34e27dbc32129b9353e3958d4e9ea30c94a6e4a5b94b61ca43938e9494b74b5c74c4a4d949a1ca43978a5a949b29543938a4e94932924394873718552926644872d18512916393872f191128de4f687290e5e322a518ce690e523992515ce750e5a34ea514ce710e5239ba50bc119023629c2509d01b09f5283e3149512940f1ce44fec72b185527b66448727190d279e080813693cb21cca8449dd8c3655fa4eac0db26dd274e02e93e2939f082c9be49cd836a4a0a4e3c1b524d126e607f93608bff186c2ff49b381ba28da444c0d1111126be37589ec934b036ca9d49a1810a54a24c9c0e128e1263e24a859492e3036ca46492983765012491c48f27d11ee606987b88e93036c3a4491d893e4c8a48ac08d25d5243602190a291c70ffc8284893836e548a26dc6dd09b507ee01e81fa91231874a52488d81aa4e1a412c0412805208e0dc93e6903b03549e047c581be224a3e0c0dd25491efe24388908f37019c446427f8ace09fa353c5630d4d1e6623f91f88e470104ab646518ad6539231cc0d92955166e30d94628a9f039ca59426f8ace526212fc0e726d1078e1659576831f238c49080a8815f021c0458085011209bc05781e3031e3f4c7df865706863fe42cd8fea831f078c057826f0cda28a44a68639010a022c0448671124607e413887c51046115c1d689b3076227943df88450c92111c043825f219e448c0c780550aea02b42a7817b140d097e0f180af04de19b4514894d011619c449181f9010e195c12f859f2282432c1a191370b37)) (q (ReplayFast.packedGroup 6 0x194c625956d29661cd439591f924d238ec6828b351cbe16c437a857709ae0b0c91954b3945630f426e96268ca728acab694f52c72194c39a872b23f2382c6828b3529a6397a329ca2b2c721be439a872b06ae05ec2b38c3d04de4d349f79257269e47e49348a551806108c2d880cb03f252cc1b988750ca553d6515956d29ea593ab29cdeb162659461618323299d593e39a872b23f249a471d8e0b1a0a0b0c2d886f509a61d1c417953d166953d6515956d06ae0b2c920963505de0bc40b7817b03e6044c1c8859104761cd4395926929ea397ab26c1631e1535969a38d64abf70ec49a395fb10c54f3e2be93ceabf720dc45354eba196525a801d4eb268d35d633c871c98e30284afd4c4b86ae400a61ec6d90142159c33c9516982316c461e8c4b18e230441d884d50dde53b4160957a9acb525c1d68d6498c314cc6308cdb161235d45098de08ba704642e9564b89aa5922adcc2d12b722782b24c6292b314f3eb1f93ceac8f389c73a8df128c220d443094db0b361864a7c8e6ca1770d5c01790baac8b37c47138c712a7a2c72b21c74710b6536aafbc3af29d93f567ea95f71ce95906161832302320b8ab1fc2c30dea21dab1ec16f034558ee4088862ac731be41ab82cb2c6f0bbc932870eac6b51bc0a9802f2c670b64ad95233a68648caa7ad6330aee4b74424878928c23334a7a8afcac67377c71d924b106a21842cd94db1c6258c630c94f8ac5f108c239562d8af215ec70b562b8dda1bbc66853538af215ec57f464f8b62193a138c1f904e24d4c17454b9a97256cab14c43105ad589e0bd9411287a10b42ca562588ca0692b11d36907860b5ab10c321155d587e31482c30646540e0fc9502ac3b1f5c3c344bf803e00bc09a44b7896e12fa5bfd41716fe1932b0dc4f921965442a69c2c30646534aa65c57102f6532ab05c3232c0307e49f34a13875e04641918a128817218c408840aaaf710941d888a71f7e20d40b788732af60d32afdc2cb0db20d5c17782f10cf248a40cc871c942707e450955f5ab660d34017803309da52ea735c3b1114e0e8e86585d481434b5c1d192d91cd657ec0bd816f01422facafa4dad9b5a050c6594d259a4a36d2afad1f914525784b0695f509aa0464a1a4e6babf628ac05083a32c1639aaafdd60117d60e8c1ab86412bf257eab00ca2b2ada02845f583a30a6618fcb00816f02f639ac8fc8a2925b25834afa88490f12586ca9e8323199d57d6af095f52bba1ca46de561b82321f643c482e32a7a0b0c667560d963658163948b1c9cd705ec0b78beb06ae0b2c178870f02261bdc51492d92bc2135427a8835105e21cc42295f50e5239aab00c63f06ae5802b01c01f005e580aaf0ce472b1f1ca4722524185965832692ccdb18c22c241918d249c070b0c26a92409a4b336c6308b091aea0b0c08c83ab1241346e0d181a5140f014c09a40a187464b64b028beb01424b5c5038d1b1a4934e608c8a129a4b1cd43958dd31cbe49a4af08d9c9a3755b429987350e5645dc71d8b351cbe380c6824a078e721cac5038d392b1e346c21295e11a2a14cc692905102322b22b02c3a325b21cd4398872b1d36581416587350e562fac1d183571456582cb0482f10a66044c6e98e3b1cbe49a42129050ac0b0d5c165817b2c19575605f859481430e8c05092d706ae05ecaea85670db6586c37c84e30b1a1b5c2ae82d92c09586e2b3817b0746165424c855d0d9a1c3c31f853cac3313941025617893a163ab0ac10b02a5571eae391eeac2705c44d8561189321102b07c4e50dad583691482eeac170d5c16582ef05e248a42ee81992891582638796078df214f2b02c43f0042580e09a81a2ac03575438786cf245256cc1a685e703ce105412455ff89ae15dc91955fd8aea149aafdd5d52b6648a400f803307ae179aafcc6cf0e1d517e1a6945f0691533e08c94ce9cd739146de8e6b084a21e2afbc67d1cd957d66df95dd1c8d57ce14a8346abe3126421f55ef875648b2050c17b0ace02842ad55ed8232492aaf5c1e1192d57a62da85e6abcf0b0c18455e58dfe184aaf1c8990e15578626a83ab0946109427984512bbf208441a55dd89aa47d2aedc01f00660f5aaecc051048d575e10785eaabab1b4c2dd95b2aba712642ca54c3811a024c05c80c32985096e0b888c483e300940f8825b019554fe2bd953eaba3023c01595b2ab9f1b8c37486e519f556de1b8954382a20c52952c6130c1a089c34c43a386ae400c1d191f8a3c715e4341842523c547861a4834b01220b5a891c08f01220d2a85dc1772b6539de05f858e85af0b5c16c80349ce7023c04681a6992f0a5413049b7936e33ac39b8c96936f0c841918ac092e72c641918ce88ca7194c127834a874715c41d184dd0d4e05ec2ae84990b2a14b473b83a309ba15c40bd855d0d4e12642ca852d1ce523b64db897311da0c8c0b84c23873610fa1d1c3a3184639dc1d18c231ce71ca439592a4984714b42c843a387462fac5148a2b1ce639dcab68e770a5a14e426290bb0e6a397c6e98e3b1b3a10942bb8c22a17736fc7238ced163a10941918e751b7e361426284a5235939ce5f587290e561c9c7228e731b7a1094ab68ceb0a5a388c58d857d0286055485d4ff7894e128c6bd4c2389464782307c6ff045216d431b860e93cb05bc8fa43a3874612642c943a38846) (q (ReplayFast.packedGroup 6 0x329cabd83b11c32134c279883510c22f9c9a34ca79b7236cc5758cbb0afa1d2a520ca411cc131ae050856d06ae580cad94b7f814209b4674949d06ae15b40bd8b7e97bf09b4674949d1bba38347028da917be05bc0bd8de918c215f421291f5109621cca0c824f1696332a5efc0a10ada0d5c5bfd2292b664894b014b3189a607e4801437784660c6a136c37714b6527469288411662318413687291c7109b62d880a10ada0d5c376857d25d61ca46008b7f146e07e45ef8d03169650ec1b8824f02de0e342a682ab04da212a5efd63f05862124445854d106e05bca694b7f814215b41ab8a3116661d2c6814b319a4a2bde3948e5c95ab15d4a8784bd0a812106050856d06ae38f47068e611d36134cb248d9f097a543c2ba8b370e96341c518943b191605bc6de953c8e97134c37a81430e9614540b7883d034620c4a7d46bb8dda1bbc66b437786ae02842b6938321760ddc635956d0a7635ec0b7946f10821aec57b84d515aa0ebc279882f108a15342be87291c652b566b78ca71c422b5257bcdd9198e385457b46bb8a76381c71b8e971a02366459884d50dea0ebc314874b02861aec2ba883d2a1e145c23483e5215a18ec746484181420ddc63590bb1af605bc29d956d16fe1ca442084d517be1bdc71383af2b36187c7178cf91c422ca26bdc0a106ae15b49208d1a97bf210426a956d0a8e1b641ab95f502de35ec71348418b62376c6b386ed0afa135c5ef86f71fa237f430f83e524a617f4435884097bf376c26b956d1992151c36c83572bea05bc3a58af896ff16c4050856d0a7655b41ab95d117be13546dd86e10dee3794b248cad137a2f2c6ca93130c36566c72183a7186a49041c582f102de0dcc0ca8b7f187a58ba6ddd56d1b7659246f08cad1ae62b6c728d65118692f7e050853b2ada0d5c6b58bdf1bbe27a47058ccd0c52135c37a8e4318aa490457e838b02de1d2c1b98575187a543a721c5b103f20b0cb214e279ae232a456b8e218afa1d2a70ac57d1bdb135c3a54c6b98d635326ded2470a9931ae1bb80a11a3a13546de86f70a7635e46f2872d1a2631ac6a44de59b3a31ac7484dbd9a3a13542a380a106ae1b64afa816f0a7635e46dd872d1a4e344c2be83af1f7a15326ddcd9d1af70ebca4c959a9af31cdc39496491a290dde05083771a4a36ec37086f70a7635ec6bc8e151cb6379472b8e51075e18a41f285af0d021aec43485fc9af736f46bd87291c3639546f68d7e9af7385c7298d7b09a631aa6f6c4d30c3656626ddd56d014236ec72d87291cad37861ab96369b7f02fc2cb4dbb86ae36f46df8cdf1c2e2c3c2698dbb2ca231926dfc7291c36134cb24853b1afd36f66f387291bd536ee178870f022614ec30c961b075e35ea692c35702f60d241b9802486ef3494adf8377004a34ca692cd251a6734cc6d2c72d1acb1cdc72f4d339a6a1ca4698402586ae5744050817b2b6648d401280cb085a162413f4d2586ae347e0bd945e9997332c3a58afa99d302841ab856d0cf24e0a660cd1f0e6e3822638d4911a6531ae1d7861f2b35318626a84d71bb930f626084b901952a5ead88c1306562a5a608d6230a0d2fb60fc9427292d1ae635c85d08b831bf436b85bf8b7e17022e5c6e90b952f9e0f99224977320b43d34b199aaa0cb459b41f186ae57440bd92292b660d3426781f0863f133c18f487783fe082c01a458d85861bbc43b41f186ae05ec1a681ef0066159c13784e30b1a15740f89257087d028605092bb01424a0a520d57b1ba928c616590bb06ae2d2c1b884cf2b721c04adb4a29a5b612b24b9c7f90eb9172e16183250e8e53b42e5889705c21734385487585860c94ac0474b8dea1d2a329c8751461028632980a11462194c05088758e561cd4743465390ea14b451588751896194cab68357296658d42c88a291c4231ac6748b1912e6390c73881430afa425a514c875296628acab68c4b0ca616c48fc960d2bc229040fc8bb909ae28a45edcced0e5233aa514c2c3064628a4ac04bb9a466389a520cbf30e522fba514c6ef0dea389a43ac653145655b443a9639145230f45208bed1bda36ec6358ce9163225cc72181f909aa0ec4161811905c2533427c4a41814228ac43a9639145230f4329956d06ae14cc5f38c11148213545dc8bdb19652ee621295fb03f22ee45f94bdb85862b8c19194d0948336945ed8cc115e207e419182c3148235925f3cd251bc128a65148a2b10ea58e4329956d0b6231c45f392d923f2583426a811918c21ca45f78ceb03f21bbc161936d05cd318673a96490a6636125f3cc6117cd31c61ab8573145605ec137934d27de495c2ba813d01960dcc1a58295071121d63298a2b2ada21d46388c3d22fe28a496c95e10b6213546df87291b7a388c6758425279d36fe2d88e2717e633b46df86f503f20b0c93a934698e331c443ac653145655b451492d90b6221d4af084d51f7247e4b069269107220dc3ef8fd50e522fbcb058cea9fab389c67686f50586222a7dcc65306ae21d4af08591145228acab682cb2c1a58d417782f103e6044c1c8964704761ca47118fb919d521d61ab8a290ca628ac0bd96272482495c36686d10daa5744914834d2b66093c26781f1085a09fc24e86171faa193c43a878924d1534ea7d81a2a4d347e496c960d2c8a54f4919c7291c45194e329852d1456) (ReplayFast.packedGroup 6 0x141a6cfc08f01220d326bdd175224209ac7e64c11812635ea0bcc179182135f614a829b0cc92236022888c9af70e6c01a4d7981e6051a6bac3a1087935ce0a8831a9ad345ec7a683f922f9343636d8d690db63434b0c4d718da215726b7c2a70d3933063778cc09ad30b24a8a4c218ace13ac0bc8c211ac357c42ae4c218ace30842ac843f02f24852630cc612b2a37a26aac03b00e9354e18d8d2582161b5a68cc3fb080e3d7a686c7011f81342e09080348337066c38e4d01859a0b3c01a4cd785a6335a674c05725293386290851b0dad335e16a8034999712542634cc79e2214447c04b2f965e31a25a5c4d70afa494a58cccc716962c646454cc7959235541988c2a96970cbc5a54cc186ce0c84af34cbb894a47aa653d353161215f45804ca39626320e2bb8b068edb019c3b64c6b80b60f5c09a82c90739319e2b6938298af040c08286d6986719c438e46bb8dc61aea31ac6350dee184a617c2d5062d30862b38556982313ac2ac4bed984215f460f4be989523fdc6ad4bc78ce20d8c5e2c56d0e392cbe62f84d70aa12c461b980ca95ab2bf4555c72915f1290652087370e5a2cd2520cac714631ca4564498993121cb43948bc49313300c39b8bc690eb2b5c42fc72915b5207e6b887291ae507c6050856d06ae07c436e871d0cf20d5c5558a31014215b40f886dd06ae1c7440f852910be2624522870514b616c4393934124b621d43978d0490eb07e437488750e5e135c71d481f89ba207a42fc0a10ada07c436e835715561c745f6885f0cf1284e8548f0707fa429242fc3571462028429b853511da217c2b68a1315aa14a4a6c835707220e2c14c8c3d1482543a42fc0a10a6e14a4692885f17fe396467f8e991c6a2cbc0fc86ef05860c8cae5845090bf14d429b8b1110be2fa43948d0306462cca5f4cd0706462cda42fc5b10a6e14a429a8bc110be1aec3948d031c722ccc161845109ae4d0a42fcc051d36341c314885e962339745f48ce11622587c6be4bed83e226245f6474d8dea135c212857d0e9a11425f6c0a117cf14dc51b4bdf9a1632340a18ab695ab1b549b4817b15a92f761fc816c97ab1b8c3748d04978718743138c7a969730ac1998a9e966305ec2ae4af781420d5c26e817b2b6600cc2b686a728ba1572520c5970932290256ac6d5120a58a42ae4aab83e2028429b949c949f35441968b3294831b4c36a81290a0a0e9416b4a138daa0d5c7398c10941f092ca5382449313312c0f845cb8c3e3a3a0f8c5cb03e21c1452d484d992e0d1a228c57d08a1172e0f8872f0e4e21342e58a411a09172e0f8870525d61cbc39380a10ada0d5c4c486d50d920b2c38e8c890cf2172c40f84d51cbd26260f8870525d61cbc3938a0f142632244c48e5e941f07c438292eb0e5e1c9c050884d0ada0d5ca2486791a4a397c26a8a4f0a5e283c6ce4a4f966a15b471d8ad50e9529061ab8a3186e20e2a509c17b18d5283e1d7862b2b35262626a85cb8b62172a42fc2c32a052136a4d81f0908321dc177445189ae48c20f8c1f108a21b24050856d06ae35d4165884125d6296c050826f0a5e21345bf84d517820ebcb248b3103f23002426cc83190e319cb258c3290830b4436482c10daa02842b68357293a1c74975881f14b602842b683570b62210435d8af718c21d1c445882f109a13d40898ead034611b40b793c32a1d207e1ab885e88a333a4050853106ae0b6440f8d4d06ae0b64228881f9af60d041c5445181420b4416582c11a3a283c22884d50a76207c50989891af21cb46014a1389aa07e459883af1af213066ce872d1a251146228853b098236944c444c183f2284c1d78bed292e046443287df0982539455f4a139afe1cb468644518a761142507c3570ada4e0c36a885f82f658942ae481f89aa16c440f8c5b1862305c37a95f6903f1cdcb248c1a8983328c55583af02322fb2228c5b118ae31946078c2f09a61bd493a8a0e863f308439b8c6484db19f46a941f184da293c52d831f04da07c4527835708a2130440f957b17aa35841d78b3103e607e49128c44903f0d5c18f81f104da293c050826f15ee2902260c0a10a5e09b2228c0a104de0d5c52093232af61cb468c431f84da07c452780a104de42ec5ee8e051b5237a4212831f093e33042978d69075a114440f885f292e07cc0fc922518a50c7e6d48e0504de37a4212950f0b1614bc973844115f60f546b483ad220e429c0af919884df161c13741f184da293c52d84c1293a07c405085b125d60c7c25e8b7f09aa2f041d796491662163660081f9190d0c7e05081f1217615b41ab950f0aea147429792e71a360c7c0b7858d17d2319c5888ce1142635f22c6c4d50a9a21243c488a7075e367c655858d18650c7e5a58371063d1306a4e81f125d62dfc36f80a106ae57445268bc3098212e45188c3c9787135405083572a1e15d428c851d0a5e52e40b7854d10921e2445383af1783367c3948d9a96ff2bdc7304b31a9d6229a527c531014128c61b98e01068d26265e18bc52c962f02279c9890e6e293a136c0a10ada0d5c1368ce9293a2f7c5bf8a311c6a373474c8e5909a60ec42be84f3105e21142a6816f287633fc3a58b2e94630d5c5208a3118d605bc5f3957b07622fa470c8b3118cd2f9e6dc8db3188a31842be854d10921e24a9e8aea946302842b683571462))))) (q (q (q (ReplayFast.packedGroup 6 0x37fe06d8fd4970b18845914b51970a04645a84df79bee382430d8dfe9be718843138df2994f37d430e8dfc9947329c6518b1c816f038405b55cba2b2426418191948aa71b741b193dc87430e842a98444ab7f082433a85e484db188c13655b987ba14d41ec55b7836606ac0db906cab63018403180671e1156560d981ab1df956062ce81ceaafb018406c876eaaf70e0495a55798e2e1c640d252f9a5f24bcaab8c6dd0ac61c7271ac04b1c6955b602a945aa55712749854fbba5563eec0c390c2aad71ce4259530384d6034c96287cd260555a633985eaaab71174029945aaa9b04040828558a96b15c428352ab83123eea8f2d1910be645328ebc5f30751475695592b68d63123c358516f807e0e5c22694b5019e01da8b6c3ad0b9d459e8b3916d23aa17e48f25167a3ae459c2f7916ea3af17cc2f891d6a03340647d05015a02a3e529c6c699271a1a6a80ec23528b9406681181852031405680a818520393eee7e181831f75552e516892703f22542a93c03d00e9545697d8ce8aa071e943e754fb805e04ba04dc039013551ee393947aa9eb1c9c3978baca9db03ec0a354eb8e5229daa72c0fb02e553561ae81a4a9a712642aa952ca9a31264a9654cf80725522a66c54702fd52e62ef93cea5f34be415754b389261322a57c399090e0faaa4bc03900e9308e2498c22a9232cdc3948b32a8f71cbc59a5475864a2a6a7ffc16528e93bae7ff815d1dd551d6800957ca8bb0c3c1c747bb83ae09943dd53059f323e4c9828f96a8af29e43978a76a89f055c0af8f9aa4db0224132926ca2bb45748a883032321457618082ff22b92e963ff876697331914a9a4b71973229d40e48b7096ef2ddc3148ba4a84f041c0a84a6385be05940c48a62a84b013409a43a9a82a0ea41f54d3f8af629b669f81c9038e29b269fcabd03862db25bad4251a7e2b240e18b74a84b50945ce81c1163950960e481c714f549063369240a6a716d49a9541d89221a3aa0cc35b28394ff621a94109c030464aad41e386a22c4470081e28d73046ca6e46b58d6a1ae29fbc2c3064a533a9f7c47f095d4f3e02e8212a6d30834afc82ef0e324da29e4c11709f54f0e5eb872b179d4e0624c843c9b9b1b7c6e6536d8cde4e0a9b4d4570e1d4d6e1ac93c8a6a718dc2f2534d8e522e6a9a3c0e1090649b299ec05d18210f7e22e83dea61317e42f891a8a60f038499b52bb80c24c1a951c82d0fa54a6e075806926794a56048829d01954a4e243839907d14a0e07a81ab02e549a608383e0a4b706ec9c04ccb883603ac2d38ccaa4af197c984524781ce124c22e80a7004210f2920c5b70cc948d62b1929a92ab20c440648bf917e0c8c1968954917f22e419088bea4675354a6e523181b201da4f8c6452ac512ae17d8731095655a228ac15902c641b2255c2fb13e20bec2bd84aa89b303cc26c8514a42b425cab88f64a16f05ec1ab83489ddf123c0ea90ac9443197c21f4a1ba91a063250ac4d30a25284606b81cb258601d2506c3f923a127de2b8922e93e304f4aa549db91e215ec468499f92be15ec4bb42fb85f6286a4b2c7012a99250e8a8851122ad236e36986cb0635235e79e85f91ebd1bbe01e94af26b51436a3d807685f71434036806b05f6236c0348eff20f205a482e450d8a1a1914ab188d712c9143617d813d0aea01b40358069004600644cf81710dde14344f886f90a5a149c4ed84d10daa236c0ad81611dde13d409a9575026220d49eb94250e1e063c43081f3141a1864a318a108ddf0bec036806b00d23bfc83e83ff0dde4202286c99f02e20bec09e806d00d214447a1816111b50bee09e857500da01ac17d894312ca1becab1831b142a186431d86410c8a1b541608a11141a267ca2785af13e21bc41f2850d0eea21ac4d78a2092870bec1808171133e235e29989f10286236a17dc8db018e02ec035806905f619144cf84cd02e21bbc8588f090806059c85288d720111bbe06380bb0c8a13344cf863b14221904013801913ee0f941ed852d13e10bee09e80c7018a01b403580692ac6259490a8943049207cc1068a21141a1bbc91882fb0e1e063c37c8a11142a1a6c4f885af0b3642dc2859274a46301ac84c90910be653e4508521585b648c490a81710a72267a90ac943004600644ed813502324852918c3232ac6259290ac06b202240242f9818f142147d62888fcc8c6b16d403686348bff1bac2ff49b3808226ca4d2c48113491ed618087b4a007055c8014b318ace2cc2486c0d312192096068882482f3159c0bc42038cea080a4d6c353135945fe07f8150a0ff018c83f497f92fe05c24f1c06513c545f60319292a2f70d741c55175835e4ff223ac0632ad511ce23a871708e5441e17e8ec8a1771dc43e89526a15b17e49518eb4a00706b46bc4fd5880600fc03a4fcd82ba26941fe9219110a004c00293f69f83016c91581309f7b0134041435f86be081c1774fb98bc656a41e64e7186be1c7272dc05b07ad3966047808d0349394e244854912f1390e36686cf022138d607180a89c4f16e41e285e29c431b4c36583188c17182c36b4e1986ba4fea70ac5890b55080e2dd82030bc937a60d481a50202521a6f2c05b0269378601a817723c1377627283a49bb31c04b074dcd859251d26ded0011e4255e47784dbb86ae2f1244ec7df113a1c2a6dcc3c509be) (ReplayFast.packedGroup 6 0xae0158593012e0a3c014814f011a006c047812f067622bc4b683ff118e14ec29c88df11ee071c809433b80de0cec0ac816320a9025e0148593029e00ac30c809700de0a3c461892f0052006c047812f11f6045419dceeb202500ae015828f86ae4f42060c61907fe0cea04bc0c10122023cab1870f06961b3c8e4402b803600a409780c3018202e401588f7012e14b4a8c4097920a02340478539012e1454457828f118d1456049815902c6145483490670a9223ba015c01b005204bc046808f0c32262c4b683ff124e22dc46385330a72054446a88cf29ae518441c87df2ac60304046802b011e22f4a6e8301031e08b480a49278c32249a4c5c01b005204bc30c88af124f00a4ab1814f200123be1ff899c851f0ffc4b640978186241429b852d0b1d00b647786192ac600b44e4828f124e27444c589f9137628f40168ea31496272447780c30122023cace8d6f14be1a0c04b82ad14a527e64e8898b005a27241478927137628f47518a4b0186030404680910d2e294c33e82ad22f23f747ac8269046244a24e8c8ef011e50ea4e4c8ef011e50ec4e488ee939717cc7c149c9818202e415f8091011e0b4490f49bb91de00b430c85b5284123be0608091011e186447791c90d9e1c3c4c0ca530e52297a4bac6d30bcd25b677a901892a31b3c95248ef92a21864048808f2bf20d3a147c08d0122538204bd14b0be64632016c02d012e0a3c51688ef12da28f2477c28f0c3223bc4a8ca5306963d3a477c8ef12ea03040468091011e472448f93a7046a08c44a8828b0646249caa59121224e099c7e4491f8d9e5572473c7f70f6d1a767c985cd1f3d0a3e0618093011e526436686f9051e48e418bc5950ac21572147d49901261b34047855f018200ac37b822d01221b3c8e494e90172006c1a5828f0a76020a147c0c1017200a400d802b0c321a7414787170e3219dc15f824504260bc40418e590a7204c2147c08d0052006c048802b062e1c6c2b7857311ce08ec147821302620bc2473c0c101720234048962504891a76349869c812f164c04b469d8d3a239c4e4861b13a1239e04988e714b2286452391e31411239e30d872914651a7651d872914850c5e049808d08ee106ca6140978c3228b4529861b147a1bfc11489fe805b025c016831713f2164e30c9562862f1864ab18a3c812f00b434e80970be6290c2f987291475025e06080c30d360304015822d01263d14243808d1dba023c78b80911e76019c18b8f4b0bde28d4333866b0ce219bc369891f139647242c98099012e273479f4817a8f23c022c9c08f1e2e00a407d814f1dfd0c5e79d864b1e9500b60608091011e0c5c01686cf0dfe4722016c31701820244047861913fe00b430686d3130100b630c89ff005a164c40b813b062e1a7406180c10126006c048802b27524c2c33888e70daa149c4dd48e78182024447349ff818603049f549bba74e063caa5821313fe144479c48e7811e2602016c3170126023c30c8a0b005a157c366870f143d00b618b8a0b0c3200b434e80c30172024c047934f0b2a159437e88e70996238c38789ba941703040498091011e18642b0855d0d9a1b4436a8613130308a48e4402d920a024c016801b0122023c1ee94110aca1b34368855b0c1a4ef49554817862e17b434e80c301260234016801b011e186440b8a0b1dae3c2c2c98547120a45942ca85610aba1b34368860d13023c1c1ee8651255526061cc848707ee11344c083eaa2cb24142a380931e160e64243808d1dae00b400d808f0a12138c1f8941110060f7440a91651e0d164e34e80c3005a006c2c98597247214a429785a707b6238c4dd4a0b862e186428f8a0a9ae306140e64a0b8186024c014808f02a616542cb830f0ac235c4af24817902e0c5c014814f0186030430c86ff061e4faa40bc5ed0d3a024c046802d0036023c30c8efb1dae3c3c7858549091a06dc1cc8a0b084e205c40c92ad0f260faca9583f307ee3ba47838a258a0a0f6a505cf0f01263c2c0478efb0a92023476b802d0036111c2268f072c4e0f645128a0aac4f024c785808d1dae00b400d8447089a3c1c1ec853907b90c5eb188316a473030c91c8592ac4b0a4415f431794be023c30c8317296e254218bd6250dfe0c5ab12c9752c4a0d2c4c5562586ce0c847ad434b8122023c1a543178452184c369831686970d441a554538b4e481a9d3c091011e0d4ca29532f8f363dee99788929e9f1cdc4c54a258126023c2ad88e7818602e4016801b0ac224142b284cb07ba108234ecf5f0d3a58c44738719011e02441a682d1059625d44a8832311dd239e34e9631274e292c0488f4f01263dec3258f83018603049d4469d91ce1a744fcca2d12db186c529469d8c321c3c06180c1005653a437d869d045a3e0c2f88f4291cf28f4512861911ce26ac3148a3a91cf00a429988e702a227e478481432ac625b2b11c15f1e4d4e3e33985e29d470244049938e98e73a8c6398ed0ac3f09e4948561b8b3a06c40e8561989364de2b01d60318a52a2e5458aa702362992b07c7271911582e3938b3498e70ff47664bc3978631cc3108c74ac070ec462255fb8aaa163aafbc1d5043d57d635e82e09bdf1ca46f754b388ba039ca5955e795361ca454f5275a4ea173a9a6c72f15352e769a68b9ca6634cc403c55d188d6503a7eac1b91af1)) (q (ReplayFast.packedGroup 6 0x1f0419a87eb0f9d0c6617f837f06ca057c09d822905a2500418c87f10fe61bec3f487cf066a1f043108e7d1a21133e0f995570bca133c2348f97099211f4936512185fe3e441bf8365027644847108239074e3e441bf836503e63ea42f383f70b9a343c11a838ea24308d41c78c8d04720fdc7d451078d5e23da862c3011f3542b6abb863290e301a40488870843f17cc7d040118372018c18190ad255e4afc9628011043d42b6005800d2ae50ac635480e105460a7c7ca8f9714b23e4c95b92230561415614b82991f2a3e740ec83032033087c3c09520a02b06b40d790139f1a0c3c7ce4d2582123492800d27700ed3ffe0768fa51f9e3e847c880e91daa05740d6808900c203b47d280cd07fa499ca934fdda72a3eaa7e7c4811f413eee0ae8f83829e3e326b7c5090a2235ba4e4c1bb036e27227a7c48326013d162f6869a9e7701a407480ca9e730ff42d38fa49e2f06bc42c4f0b81124aba780c697046619249824ef5a4de3e5a776c4970b4e1652775ca4b054e3eaa74fc39d28ed28260368ea525e601cc7c9803703be00fc01a839d1f3d260e033847f0116037c4c18e9d1f4e09047cc8e9f255e4b145044e9f835a06ac74f498381be019c23f808b04823e644c18eb1a55e06c40d681ab1f4e3a7e7c68f8f1b7b041c973498388fe0e6495683eb0bda037c033808b13063e9c0d8859d10b2209c3e28dbd0d5202f405f869b1f55260e95692930a124b144c181af035a06ac7ce8f8d1f1e51bc17c830f1f2a3b2474f498393063a7e11f8f929307022c23f80df258a260a504cfa1047e3e4c23f808b130708e45048f9b1f2a3eac88389831f3a17b49ca4e9d81160fec7d483f51f3e3e4406f848100ce06c43b892731d3a02fc7624e9d9f2206c404583fb1f5209047cc80df090208fc11c8a091f263e6c7ca8fab03aa441c9388f9d0bda4de2739c1d50902019c07080bf093a126c7d38fa301163e440d8859d24e221642f988271f5236f41fa8ec51f3d39661c181d09b7b12042568ec5292527264e48f8c9adf054c7c64a4b891a292c7d34c23802208625d8c99d0bf220249399536970309047cc4b5381b601da505c0e10d5e12ca504ca0914151a769b98faa85630994158462f8bde3e7c34e83f728e655dc31743a189320e825a6c0650ee649c440d801508552cee120861096730224aa04a7d836206b47d38f8d092a169c53ac51f0b291fde0b482a905fa3e7451d868b90b249c43a88007050d1a26044808b1f2e3e8c249947e85530874452928900064312027c04f01d60aa41b4c3f301050aa6523823f1f521a8c24785f914ea21fc34586490d1a1f34075806905560ea415a83691f3a1a243fb8fa7215a12541cc947f05523e8a53ac5f9091e4ab496283eb14c3005475a4a5992463ea42208a3d847e3b52220c0e107fa1ac2154cf9905523b5406c86b107f23e7c19cc45918450aa62498f991f2e19ec10a809300d203ac11f8fa906720aa40654339891e0ce47d38f9101ba06c451e433989260ce47c881ab143e3e3c2aa84409497121c2408fa31f4a024c94d43398be60224351848f0672291e06e8f90948711647cf46898be21a2432487f704361edc40586a3092228f4346858107de3e823fbc6a303a600540ec8f97053e098413182b10f9a4ab4a398fa08d131a8c2f8802b27221a2424284911f4a3e9c3fb800703b23e5c14f929b1daa290c03b821d0eb20be43e892cb06f11fde35185f104361edc96287f70f9a18cc39982b494871edc3fb87270c6528f635185f1067228ee04480871f2e28ce1a18f8e86730194938877124d6074c0ec885704c63e5c34583390686192419f95b28ed317c45198768946b06f40da8fa70aaa3e3a519c003001a4f5250fc1ad03563e347c7926906ae3ab2505ca0b1da9248e49189930d5203842f783fb0902287c415887f09661cac3464a1f8d5217bc1fd886d0e6618ca491c5ef07f61aa407084810f9a1f243e992ad102620b4a3983ef12461a3498384b307260e642bd8649088e3e8caf88fa694333e64354848101c20ff45058fa9143228b43e882b104c6287c15a4a2d90121d6498e9472943f1ac47ca8f9b03be17bc437862f0c66172419993f91f3e26b49e74a199f32282c7d485ef07fa1aa424080e11f2600f403b87590eb621bc41686330e6212ca505c0e107fa1ac47ca86a9090208cc7c9803d00ee1d643ad87d1105a55ac15a4a098d52038411c823f1f363e547c985f92a6e4b143e682b507063e424ffc14f020e05547c789f9836e274628f8fa693934fc47c749bb83b23ad47d0499d8bf20e5424783f093170a0467446018c0a18024c0c9811d3e0584758498182d2057c74e496d9f76539a34ac695049924ee06b92c0925f230c57e4927924e24bc59d8119167124be08a81171761249e5418a61023629f2482c57308e123eeaa2816902c2419209bc053026d23de22493ee91df4b6c25748df87360f6a46ac80508ea233e00983e8918f29d45c081191699230e7e7957f16a5152e26a94350a9522f60758fbc916f40046de8fff1dda056c77e48af87fa0fd47bc4033803e00cc1ed45938b6624ea22bc12b08ad145691f82e688af0d842b88e72805700ac397802b0e4e29621a5c3511b3d0cee22a840108ad0a3e33b91fa805b1b3c369860c80574e9c016802b1301025e878815d2119) (q (ReplayFast.packedGroup 6 0x6fa42ac31323911fd63948584837f06dc3b78793112506d60da807b020e042c90f81c51f4a1254249855f037e197676a836981ae3e420dfcf8f243e3e942498fa3092a3e9c2a48fab1f22067c06e8f9916763e447ca8fa10bf22e540df8b0c836b041c7c781b5062f06ac7c841b588fa01ec7ca8065020e3e3c043801d0ede1dc4957879324e64ab40da8fab06d2124c7d08fa50bf2298423e80bf07d621f418b4369820e3e3c043847d00f63e54032876f0f2606d47d592af255a02fc078801d1f46224c7d384951f423e942fc839926220fac18bc3691da906d607883168167041c7c780f101661fd43c981b5062f127424d8fa711263e8a0dac7f50f2602cc0e281071f1e06d41b2807b1f2a021c0858109005e3a9442a85ed1f4219747cb80d9062e192432f8fa71f4612342a48b4c8cbb06d4078803103b22ce495b8175090e1ebc2a38fa3257211143248254862f036432e865f0dae1bf418b85250b2d215634d80b29033111421f85650ab11fd608480b3020e3e3c0da808700f63e5403281c50ede11f43d98365005e3e842438fa30d3617b495b8f970cbe03623a0c48d1f4107160118029019a487c06584971f4902ce0838f8f036a0d9403d8f95021203c40118029005e3eac3a080cd243e032c7d2849509263e847d38fa30bf21c942a480b311022064a0e87bf0c9203647cb40b3a43e3e9424a8fa709263e8c2a480b30f2621540b98585038a3e423a0cfab020e3e3c0da807b1f2a01940439121255e4ab43a085091f4217e4176c2ed07e11d162fc8fa08e8344847d0815500f63e542fc81071f1e021c0da874487cf448459c40d9aa72098203dc0d904523e8406c830f1f3a05340838f8f0216008c014807b019a487c0658fa50926125c24a8fa30abe3eac7d385490e4a386c72a85ef07ca4ca47d4407b9f42019c0838f8f01b20c3c7ce81b51f360be4043807b1f4a12043b887f526c60dfc7c8407b820e3e3c06c82f9061e3e747cd8fa10e823eac03381b5029a021c0118029092e3e44065837f01da03aca2e8ed502d22b1455e83e707ca01ea3a0c067036a021c0118029091e1dc43b787f510aa051c7d28741019603b47c894011f311d067d2848f036a124c24a8fa31f4e1524392836f0e7216120a3c48f06da3b5450c83fd046e1d042f78fa881b33e84752810b021200bc11686091f5617b40838f8f13f24c0476a8147091e03c490f80d91f4a3e642498495046e3e8c7d38fa907320ffc7bd83ea828f3a943049301028e3b52980cfab091e019c04392a504723e447cc8f9b1f5206ac1c180dd0ee21f4468849f99d4a042c084802f045a18247d580230052032c4fc8ed506da03ac7d249f98052008c06580cd02160424017822d020e3e3c0a3cea50c123eac24785ed010e055437e86d70c063ea41ff89f90e8103be82781471f4e14242ca85a701de0af49804081846a03ac0408f911f323e94a2786af07f62b5a98ec1452617513c7c852f99f4a03ac7c88ed502ba0ffc97a439f807a0e7c0a24e9d8296486c949460b87fa3a7476a46098c12182a7a7c1b11e9d406628885f920314b6e7c982331f5129d6152803d1f36487c11b8fa90056101c97c807726421d443ab82bd250e1dec3d28f9102d229d47c6930100264b6c34d4a759f363e440b4921f26163e740d7837f0fda07447d3859914e94c2e1879484a6033e447cd81ad104605147ce82f929094be63468fa0866b1d5c3f587510fde06e40ae837f06694b6e2f6887d1f414b2e11b8fa8a5830a6c96952a5848208d430849c7938e4a7e11b8f94938f090476a85ed0902487c03385f91f56127414d8697272a19247ce929f2442032c7cb808f03b2271c7c7529f80d63e340dc9277a6963e6a933c49501d64dea23ac47507d148fe9399356a4731cdc3e25223905a12b290fc0df1f2147ee0f0827504c1478e1fa93a4a31b08f47c9517988b213228b2c0d925e5452e1198f92a25315a42835121891e3e827edc491047208d47d48f991f361a8c06e83832a3e1f4415a4bb79daa3e741c080d7176e3e4c01e92f904c609947cb81e723e209847d085ed0cbe502c7d14e2185fe3e6a688c6a305692ede7ce822f1f320e3c7cd838105fe2a824efc5ef07fe4cc41f7481381b64aea3f8c3ff0be6277a346c481007a101c5a9875b105a1d44409928701b61fc47d586a10bde12cc4b893111f4612647d3857b0d191fc6240803d080e2d4c3ad882d01b612747d386ab264d1fb606d81692c351f3e24f8239046e08cc3038ed51f363e647ed8f93007a3e841fe8b530eae1e943e7849d1f223e9c0b481b1070616740e847cf854a1a6a1cbc47f072e10a2317c2371f31133e7cf83950c5d0db611a82391f32248c7d4431987f6282a0a4c1491f4a0bce7c881ad02be120406f82ff06fe0bcc18c87830fea1fb419ac3350e4e0db218ccf91035a019c0a2800b0edd0bce7c880df02be06b43d285a103a107ae17f81d504321ecc9629219255e002c0a2414985fe3e440af81ad083607ac7ca81d504321ecc90c81490a1214447d385a7131d07ae07582ff1f220dfc1b281f3027644847cf823504723e641c784cf06321b4c0f58e2105e62edc603826503f23e5c64c829d2aae0982267c2ff06fe06b4131929f0f921fbc1b5431981ba3ea417f837f02be06b403384cf0632326464686290c56) (ReplayFast.packedGroup 6 0x3c403d8f8d037e496c3c2880b253206d47ca81bb0a2200b47c7810d00c600bc95f8f0b001e3e5c1f8829d0bda03bc1168fab289a1c9450141b5836a3e647d0850f1f5617e440c8fa100f63e34078829505323e5c7ce830304aa496a40cc07b1f1a21547d0850f1f5617e403d8f8d03761444794450f81de143c7c840ef805a3e3c018808901163e5c0778fa28a1f06d47cc829b038a01ec7c681bb1f42144407884e6836b01ec7c681bb1f4214440788a471f2206d4273d44f100906d604481b51f2d0bb62fc8f28836b00b47c78fa100f63e3407883431f3a0c0c92d8111a6a25002077c49b0cbe05f4222402d9f4201ec7c68063010e06cc0168f95111e3e6440c8a470bda03bc7d38511091a1dcc40582ec81df143c7ce8029111e3e640da8023148e22042738fab005a3e5403d816f1f423e34018801d01de121c5258fa31daa3e4444182f924ae215a077c029111e3e640da8023148e2204065807b1f1a06cc043816f00c603c4018801d0ed61e3c16b81750222151c077450f911e3e640168f9500f63e34181850e911f139c7d5802d1f2a01ec7c681b300520a6c0e288811e7649dc76a488189ce3eac03d8f8d0366021c7d0806308fa126c24e84970ee63e8c7d38fa510160e64288860b07d1206603d8f8d103200b48628f9490af0b5c8e448199f3206d40168f951f4201ec7c6881914963b544418f9090333e642878f9d148e139c7d5807b1f1a06cc0438fa101e24afc28887afa72a3e9a287c1b5148e00b47ca850f10ad18be2a38dbe8a1f3e8403d8f8d004600a423e848101963e940758ed527123e420daca4709ce3eac0168f9500f63e340d98fa101e20a9c1508f9d1f2e0c0c0da885702ea123424085471f4e3e942d392d089cf00b47ca807b1f1a06cc7d085f9091e18bc2878f99148e139c18188191f39143e31780c91f4200b47ca85f900f63e340d980f1052a0a647cb8f9d03b2415418190190a12223c2738fa70f5e487c3c78fa50a1e05d2317cfa1005a3e542fc807b1f1a18bc42ad0c5028d18be03d8f8d005a3e5486284e79f42123c03d8f8d0366021c0168f950bf222920a3cfa100f63e3407880230052033490f80cb1f4a12542498fa712523e8a016cfa100f63e340788023005200bc0168147019a487c5238fa51f320a5c99092c1267e08b42498fab1f4e0be411b8fa31f5217bc494414782de00b4273807b1f1a051c15182971f3a3e647108856828f18bc7d5808700f63e340d9806302de00b4273876f24323e84078802f045a0be416a8147257e496c0888fa50a123e9c27593188c5f021c03d8f8d0366018c0b7802d09ce1dbc90c80f1005e0a9411682f92639139e7d0807b004600a4017847d091e12347d58fa7054a08b406582d5022213ac077c4e71b7d00b60b7862f0546220403d8f8d0366021c7d0806301de3eac0169301091e08cc76a88591f363e4c3a8816125e503be42a8fa502de18bc151888100f63e340d98fa101e2008c0148607092e3ea40658f9125f203ac3a88ed50ef605740774855845221547cc816f0c5e0a8c440807b1f1a06cc0438fa100c612040a387711f561f443038fa90d5e0ad41bd936490ab05bc31782a3110201ec7c681b3010e3e8442a8fa5045e051c11a8f931f5629d476a485582de01ec011802901da4b0442a488180f6291c0e28f9910ab08dc016462f90aa3ea44408a470c5d220642a8fa90c5e3e7442a8fa90c0e3eac0df8fa1091e215e03d8f8d010e018c8ba8f9090ab3e740b78fa100f63e3401180290c3200b415281c510aa11f424080cb1f4a4be407680eb1f221d447cc8ed50ef64a9c0ae82f9176d215603d816f0c3200b415281c51f1a06cc043806301e21dbc90c81bf263900b6721802d0c1a1b44088481985320a7c7cc8f97148e2ce23ddc07b1f1a008c01493ab01da3e7499083031f291e063ab92f48cb7196c03b468fa462196e0038218862f12cc2cc859484ab1e049ab41bf80f638847c641b5a76e1e42059c303043101ee7d0807b036a3eac1528f9501660a847cb82a71f3a49bc17e8f9a816701ec0da8fab054a3e5403281071f1e0a847cb81d905363e6452380b30192021c07880310f5e4b1495c878f255e09540ba84870c920c5a0dac65b0f5e01ec0df8f99052e3e5414a81b48cb7041c7c7807b037e3e6414a8f97052e3e540ec80b3019203c401892b90f1e09540ba86490c960c5e2a384451f4506fe7d081bf1f2a0c5c76a8061020e3e3c03d82a31f3a0a747cb8a470166021c24787710fa2196c1c08f908cb7291c3dd8d1125b50c5e03d81bf1f2a0a8c14e8f971f3a3e441c08a470f7608c47c941bf948e06fc7d38491016601940838f8f010e4abc956877124e63e842fc8eb5114a005417c83f10a1205520dfd121148e02cc0838f8f010e3e842fc8880836b26ec7cb40b3820e0c5c7c7407b9f4206fc7d180b31f5600a401181b50196033403d8f9500ca041c7c78087021603c401885f9091e3e440d5876f0ee2224ca0a92710f26215c7d38819002a19241f8868f0afa05d20dfcfa101663eac03d8f950bf206fa059c1b50d363a940838109021602cc7ce89f90cb63e8c2f681bf1f41196e32d865f10aa1b5a4fcc1b50d3106fe0148023036a032c066807b1f2a041c7c780f1090e06fc7d383171127021c440c8a505f24dda0dfc065010e)))) (q (q (ReplayFast.packedGroup 6 0x216495785f324e61d449568fa907d235bc17c865b14791dce24d8fa3093a3e9c305808b243e11f47398ed5007a4aec3a0c1b11f21085e7d5849d1f4e074c033921f08fa077c0f38f931f2e099410b868b939219460dd81bd2025181e99083359f220cd41b6c1691f350cd61178f9300220cd48f88f971ffe3e0a19ad2cb01da3e947c88f9b202a0be4066840725ea1d443f783351f1a0c3c7ce836b86fe0daa19ac0cd01da3e94203822f1f264bd43a8877b1f223e6c17c8fff25163e5c7c7833506863e72158c0cd00ed0a7e17c814e850f00f452386b100ee3e543a8806d259a094c3588f97252a3e5212ad37301163e8a0e2cfa908323e6c0e28f991f52125c12a80bb017a03ac7c88ed5053e3e541b68f8d05623e5c303828703623e9c154c51f1dd90a1e0b48383148e0aa47cf803f26560a1a154c169148e0be49e58f9303c2004402e8c111f463e842438f450551181e7cd8f911daa3e541b68f8d09cf00440a742b1838a3e647cd8fa904aa3e440758ed5092e0a7c7ca836d1f1a018452382b086db0c0444142b181120044973814f1f4e0be43a081b1258d0a7e05e86070d3509567cd8497099a13247cc8a470b4e3e9c7c8874103620e0c1588f9500ca0a7c2f6836d04aa0a9c1508f9d1f2e0bf49598f0a84ab1a5c12a80ca86db01a40358ed50f6a3e32158cf99148e01b41528607252a3c0214fca4700ca2ce43fb8f9710e23b520e2cfa9092e03b40e285ed0482181c76a8f951f42018431e84c9099a3e6c2d38fa71f221d040d880d702d24fe47cf84591f46022c34541c59f363ea424b80ed046e3e549f98419099213342d38fa71f2206c41208ed5038a3e3403580b504ab3a8c32885370c8d071606b934a837f00449d141b586fa34420a5c14110b1051e1ff9472828300440dc81bd1f1a043e9738fa681df06c4a5640b581da4b0203dd3171f2900b67c88ed50b4e01ec864802c80f751f47c780b508fa165496885090a8e416c442402d9f46121c7d040119f4200b47c78011091a121c2408fa71f463e942d390c8802300440a38fa7021e3eac07781b5037e01ec7c680f11f2206b4273410f9f42043c7ca85f9028e3e9c00881b5037e01ec7c687851e5100460df810f1f2a3e8403d8f8d0282052c0e28fab0bf200447ce8299053e3e647cb82b1256e3e943db880b091626747d182111f3d052e06481bf021e3e540a38fa71f4201ec7c680f10162487c5238fa51f321eec14d829502963eac7cb87830bf248fa0e2c1bf021e3e5403d8f8d01e20a9c1508f9d1f2e06e41819332828306fc0878f95028e3e9c0168f8f00f63e3407885551f46022c0a081c51f560a9c7ce81b9262907160a0802d1f1e051c7d385551f46151c0df810f1f2a3e8403d8f8d0bf20044a588f9d0c960a7c7cb4141819206fc0a38fa700f63e3407880b1243e291c7d28f990f760a6c14a814b1f563e5c3be8815028106fe0878f95028e3e9c7d08509037e487c52381b51f4a3e6406485a70f760a6c14a858f1f563e5c2fc93572aaa05020dfc07b1f1a1e140878f95037e3e747d081471f4e09540878f95005a3e3c59c81c484ab17b42fc8fdc837f3e8403d8f8d0a12043c7ca8063060606fc7d580ef255e1d5496282550be60f947d48ec90cb628f47c94255821e22947ca41bf837e043c7ca8fa10bf222940a38fa7005a3e3c011802901163e8c24c85551b7e032a0dfc1471f4e00b47c780c9037e022c7d1821d8aaa165a0dfc10f1f2a01ec7c68063255e4b140df8fab05423bd20dfcfa10bf20872087c1471f4e043c14e8f97054a3eac04482971f32291c03d8f8d00c60a8c7ce81b90ee6206c0a080c901e23e4499684e6828300b47c78fa10a8e15543df8fa2821f051c7d3802d1f1e043c086807b1f1a03c40178ea5036a05040df8fab0c1203bc11682f90f0a4afa0dfc141037e051c7d381b51f4201ec7c6836d1daa3f347c84141837e01ec7c6825502823eac1b68ed50a1f05747c8414180f63e3412a81410286051c7d381b500c603c4077876f24324c7212ac1bf028e3e9c0da802d1f1e043c086807b1f1a03c40178ea504aa3b547c881ad06da3eac30480ef045a0be48be436d86da3e8212acfa100f63e3428481bf028e3e9c0da80f1005e143c12a8785835a3e423b6c4992bf5143e7d083fd028e3e9c0168f8f0062022c0018fa300ea12642aa843d0eb6163c223882d0b3212b212ac06322fa1dcc99c82f91016002411685ed10f906fe0a38fa7036a00b47c78fa100f63e340318031004600a47d284951f22032c0d680eb1daa05740df85090b4e163c2a385551f46022c1cc876b10b24ce440a8751007e00f421392f91f3e3e4c22389d31f5106fe0a38fa7005a3e3c7d0807b1f1a03c4402876d01160fe47d18f9f0aaa08420dac0230052033490f80cb092a3e920a3c02d1f1e043c0868fa100f63e340178ea50a2206d47ca81bf0546051c17c822d0c123eac12a8a471f3208bc11b82351f363e4c7d48ed5007a05844ef4255805a3e3c0df83431f2e022403d8f8d03763e8428880f1261620120a3c1b51f2a06fc151807b1f1a06ec7d08511005a3e3c0788147257e02240e2c3431f2d051e7d08a47038a051c7cc850f1f5506fe0da8f951f42008c0148f9d037e0954066921f148e3e947cc92c1052e3eac0a3850f8bde4b2a12acf9d1f42) (ReplayFast.packedGroup 6 0x3e8c3cd848b037e3e320fdc3fd16a507ae0278ed5007a00440e2849d1f4a3e9c90f897107fa35bc17c823081fb02c47d4804f1daa00440f58f95047a3e6c7c9803d05223e842fc85fb0bee087c7d581c5277e3e94131921f07fa12044e3829516a63e9c3a88753250e4a243fc87a903f60b7413b849b1f46022c1cc92930dde142c2888d6f0eea1b0417c887301fa49bc17942778bf23eac14d85ed1d4a1a5c324867126ea1c7413b8f9685230a447d0821f816207ac7ca821f1f4a0dec0278ed51f5208f47c9803d1f360ff44e38b531f4e1d5c3d287ed1f210a4638d8717009e3b540588fa9047a3e4c01e8f9b03d63e5415a80c908fa087c7d2921f057e098c148824f1f4217e42fd85f707fa271c7d58b53052a3e9c24d87510ea63e8c94387f90f52022c1cc929303f61bbc285851105ba1dd4360887301fa0bce327854908550ad67d082b51f4a1c6c38b804f1daa02c47d4823d1f2600f40f58f950bda17e41fe89c71f562d4c7d393bf0ea20a44943922126e601ac7d18f8d0a224a4a15ac1eb1f2a02c410f429583aa00f45a981fd0f561d6210fc1c50e8a3eaa0f5d2cb0163013c76a802b016217b40f58f9500da181c1178f931f4217bc7d580b5052907ae10f80b18162013c76a81eb00d63e347cd816111c907ae058806d00d6186448f952303d508c6afb803d200107ae058806d009e3b547ca806b1f1a3e6c0b08301117102c6058861903d61844015804f1daa4c847d0822f1f260da415a41eb8056013c76a82311f2a181c1178f9303d63e8415ac04f1daa00f4a058fa309260a563468fa4846302c47d5804f1daa19747d0848f07fe1cf20f5c04f0cb902c6015804f1daa02d414d8fa50196487c203847d09363e847d193111012202c939875b281600f47c9822f1f2a013c76a80110fe24bd417c80819f763e42027c04f1f3208ec7c982351f2a07ac7d4802b00d2020490f8fa5016a3eac2f895370f661fcc0588f9b1f2208c479d82991f3a0bf41b542319f42013c7cc823b1f2608d47ca81eb1f5200ac0348081243e3e9405a8fab0be254dc3db880b0022124c24a8fa31f4e122c3cd8509029305447c6408183d63ea4015804f1f32020479d847d046a3e547c8806902923eac05a849d1f4a3e847d383fb0be606c41d4414983d63ea4015804f1f32020479d847d046a3e54032823b1f263e442f89537258a3ac47d48f950be219ec3088a388103013c7cc82351f2a07ac7d48f9105360a6414a8fab1f3a3e5c2f881af07cd013e0408fa501d6291c0f58fa900563e4403480111f420ad40a4804f1f56125c06582a505420a9c7ca8f971f3a02240ec92b7070206bc93887b3090e12343d28fa31f4e073c0c083e11f1e1ec47cd404f9f4202047d281eb1f521a8c02791fd099d013e0408fa50462013c7ca414981023e947d082b5148e07ac7d48f910b3205240e491fd1f3e0fdc1ca82f31f563444400947285e71664075849727a50ad607581eb1f5200ac03485f30bde3e547d582a525a505267d081491f1a02047d280eb03d63ea4015806905e60ad4044808b14723e5c7d1849301964a54150861085e703ac0f58fa9005601a4008847d091a123c0658fa71f560a9415092671f2a3e5c1f98411256e05447cf87b70a12202ca5042b59f220ad47ce81af0702019c0758a4703d63ea401580691e2e1f246888fab092e032c26682a507e60ea47ca42b580ce03ac52381eb1f5200ac7c880690d124d7c7d586a3091e0ad43e587c9102a21640d881ab1f4e3e3c8ff84952192151ca3f8fa30f7e3e5a0a4c2ab1f223e6c1c182f31f3a0e3c18c823102923e4a18ccf9b1f3a0bfc09d831515410bce7cd8f91035a02047d280eb148e0aac0f58fa900d21a241798f95048a17cc180804f1dd62292179c06901d61a240f58fa900563e44151929b01963e9c24b8fdb1f5502067d085251f2a3e4418c8f8d289e06b47cd8383148e07ac7d4802b00d2248c1798fab1f3a196c2ce8fa70102483a32dc3fb090207445dc8a0a86333e442928f9503d63ea435780110f06053c1878f9d0f821f4c7d0882d09020c62292c1eb1f5214947c687830efa3e8215aca471f22196c15a477d89020fec2f98a0b10564ab496293968a4b291c0f58fa91f2206b47d0848107f6475a0f5cf910a4a3e3403181ad03d63e9490f8241047208fc7cc8f951f263e6ca27838306023b243d992c524e648643d287cd028a1df415a800b09421dc20f5cb810c3207147d5841d0a4a3e347c880eb289e499c7d38491047e3e4c0d6806300d2291c11c8f951f360c0476481eb258a3e7434492ae8a4b18643dd85090a4a3e9411f81c51f263eac8fe8fa104723e7c5d88f948efb291c72c45258f763e44752877d036206bc0d58fa71f3a3e3c2928fa113063e8c24c8a1f0aaa10f41a0951c8fef126c14d8f3a8f7700440a8477d97023e847cd8f9113063e8c008877d1f3e01a40288c110902019c90f8ea5070608fc0a88f930a42146c93694bb1f2d1e0e7c880110b3a043a3bec48100ce3e4490f801107ea0e5420f823f02a2053c7c9850905f20fa440492ad1f3649cc95783831d9225ec80e8f948ee712041fa936a8c173e847ca860b1f2607543b98fab1d6a4b143e68f911326196e1c18f9a8c17019c90f847d002229647d5849b093a3e8c7d3808b0732182c3a083a90ee2)) (q (ReplayFast.packedGroup 6 0xbe400a8f9500ee0224045800b1f2e3e8c0f380fd1f3e4cf47c98f9102ba0e7a07ec0770016000c17c800d1f1a06e400380cd009e3b5407e8f9901da3e947c8840302ba52fc03a40fd80ee002c17c800d1f1a06e40278ed51f22057408881448163001c066804f1daa01847d280ed1f2245d47cc4077801a3e340dc804f1daa0be403b8f990efe3e6a03bc0fd000d00560068f8d1f3a06e400380cd009e3b5498b800d26163e32006c0b11f2a01dc94484e705f249bc7cb80070f761c0400a8f91019a013c76a80610432003442c89e1035628ca00ac007002a03b47e78fa481fb013c76a8229066902c600a804f1daa08bc7c9803d000e013c76a8015066a17b40768fa50f7614244b88fa080ef001c00a8f9101da3e94066804f1daa00443a88fa107fa01dc7dd92f480ef001c00a80ed1f4a3e443dd851f1f4e167403b8f950f3e03340278ed5061e0db480a8f9d1f360dfc0e840778ea2001c00a8f9101da3e943dd85090a3e3e847d384810362043a00acfa100ee05043a89289250e03f47ca87bb0a12004428f8fa7091a0fa400a829f043101de0a0875101fa3e543dd8509009e3b541fe8fa50162147c03b8fa6828303f47ca87bb0a1227442468741021f001c066804f1daa018479480b11f4a0ff408740fd8f76001c06680b9009e3b54008814f0e020c3407e875103d62822087d31b000607ea07ecfa1009e3b547cc8011029e1eec2848007019a018494380fd1f520ffc9738fa7091a1944ab740fd8022053c18687bb0e02142475280fd0bda180c03b86d70a463e9a07ec7ef009e3b54008814f1f360c3c7ce837d05f2001c066806104663e4c9738fa7091a194493694ad06de3e5c7d187250d3901de2469287000e03340278ed500c20fc4007874110b1001e7d080071f4a01dc53e8f9080ef004407e93a300ed02c62fc814080ef03f40358077090e12347d1810f1f4d01de0038fa5016201dc7ca8a471e520bb40a0c5f3038a3eaa087c0071f4a12540278ed5253a043c1f983f91e72290c263410f800e3e9405880771f2a013c76a8a470d623eac0e282a10be63e5c95b87b72512202c3a883ed001248c207ec0b100ee3e540278ed51f1a1ed47cd4007816201dc7ca804f1daa291c220860b07fa12047d5873d0bda03f47cb80910542032c0358f8d021e09540308859255e4aec98d8751258a001c97a81430431043e0dc81471f3903f603b8f95009e3b540588481148e0ff439e85ed08823eac305801101fa3e741538141028e3e349da808f1f1e06dc087414783761eba0a0c0771f2a07640448481009e3b541fe80b1148e01840088859255e4c6c3a892c50a124bd410c8143029103f603b8f9503b20224240804f1daa0ff40588a4700c2004407e92af26364b1428482190606052207ec481009e3b541fe80b100ee3e5400881b91f1a03f410c87b725121d44918800902a214249ed40fd83723e3417c89fe80ef02c4155804f1daa03f41528fab00ee3e9450c8fa080ef03f4058807707e60a747cb808905463e741528fab148e013c76a81470d463ea42078fa11f3e123c01f81412575051e14e8f9705463e740a3814b0f921f047c8414b8112291c0278ed500c2052a0a3c2a522423eaa03bc0b101fa01dc7d4804f1daa0a8c7ce82a51f56291c7cd8fa1036a0ffc3e88a2c80ef3e8407e829d1f2e02241518f9d054a3eac0588a47009e3b54030848f00ee051c7d1833907361164108864924820f6451a805d0ee23e4c3de8252828f03f41518f9d053a3e5c1528fab0162291c155864b04663e6c1be930480ef03f41518f9d053a3e5c058804f1daa3e7c01f83f9148e013c76a823300ee3e6c7c9875906fa099481440fd80da03f47d2929d1f463e8407e8fa500da02c40278ed5028e3e9c24a929501963e5c0158fa9038a3eac325821707e606fa10bc02b038a3eac7d484950162013c76a84cd1e7206fe143914a828f03f47d280b1009e3b54008814707fe3ea40e28fab037e291c0278ed500c2504c3a882331f264bcc0f5c36d1f21051e243808b01fa3e9403680b1148e013c76a81471f521a2c95d803d229506fe32881bb1f05051e1cc80b1148e013c76a802b0196125c7d585ef0d4628b40a387d110de202c68886330eb63e6c19992f481fb01b40588a47009e3b5403080fd1f5200ac3578407019611f40df8fa112463eac10b849d093608b47d38fa305f2194404581eb1f1a0c3c7cd90bb1f3907ae2888e9d25260014405875b03f506fe7d48fa10bda013c76a840701621abc4918fab093a126c7d38fa326224ab441587c51f2103f67d080b10556013c76a8a190f9e3eaa058cf9901623ea494f80b11f5207ac0df8fa1009e3b5407e8fa304623e7c1fc8fa101623ea40df81eb01fa3e8c1188f9f072a071410f8faa8463103c8bc40fd809e3b541b480fc843f3bbc8c640fd811602c40f581c51f563e8424781bf01fa013c76a80110e7a0fcc2668f391f4e3e440d888a51e520be46b741eb837e3e8407e8fa503d63e8c10f8f97244201ac7c6804f1daa1e143a4421f83d63e8c7d08fa501623ea494f80fd009e3b548ea931083d73e940df809326423e547d080fd0902013c76a83fd243e1cf20dfcfa101fa02c406480c701863ea40278ed5047a08dc7c98f95007a07ac7d595370f6e4a24405875103f63e9499f84931f4e) (q (ReplayFast.packedGroup 6 0x11dc7658470915f0a1c49248aba45a255420448a58c3e16bc8b644f98dde13e244fc90d25424ac244dc8c3125e2e1c08a8c54912700a4097489181ba0abca8181d0911f223c5a88117022a314a447cafb14f2046c54e48858a6228aa441c6412b7d02ce0ea93030165220658d8ac7038e29da438c10902a5144e26b857d0a251b8e37486e319b1215e35d86f51a0d215689192428f6b06ac3da47858c061e12150c20d0541208e1fd88ae903706b449d4819811255f2407c485260d1efe01787be83e317240f8480b890e25e21cbc449072d1a36076868c900b12048f147f781261fda400c0cf292d0f7e24983de8fe7060c94147f18ac650ba3f7c41b11791fb633693ba8fa719049b447cf81ce57423e6d22b18d51f2e1ab8de085ab0b546a947bf803a3082228c6ed08a11ef62b095968f7700744dc47b780b249323dac0d11ae11ece0d994ec80cb019494647b1a5324b1461193e48137099c04d47af80ae0e6c23083d88f570e1c38e47a98d9a554a3cdc94b23491e56b1d91ec8f0b0a3c05047838946102e8b683ad08151dfe3778d8e856b190c15a477d822658f23bac643201d0f1e32183c6862b08a418a477199021ca464247598cee50b23a2d5ef075620d440791ea8e83491428b473d87624f8c377d4c910691b0630591f1068d0cbe08d818c86530cbc6148c870652305a197c6c1193a0cbc68146c186420c946a846b18d623a3c3418e948d6319fc3408e8a8d473a4c74d867d1d31025e04b8f5a8d3b43fc84d815d1ed11a3e0428061019e551a346c49709991a2e0678039010a01840dd848d25191a2628283f08cd3016c5124609817e02f4304869a866b070c0a183348cbb016c282922b0269166e1ab817b2b650f4e1e9859a8cb71904ab14651a1ce41e40ae8f3c8c9f090c305c2a30459181e1648d0c8c0719bca9244e389c650fa2fdc481095d174602283b7174a027226dc1f910ba1f5cade85d0899f07e442e87d72bea1742115c4db099e08ac2fbc35d0a470af41c8450f8e0a4b5a285c53325ad139e20c84c489b729340c79394854f05ec2cb422b89ce142c24e936506ae05ec0bb81a90b2e4b4411580190a52259409a422ba72a133c9b2849d09ce142c0bd85970e020b44115871127da1b5c273850b02f6127428c859684570a9c273850b02f64b449b2849d0b2e0d5c0d4834302ee0b4404792ab0b7a136c334850f187a11ec02d8c110456148a2e5c4811f9914960d681cc8a471c0416882a7093a0c6c9c68523026a1b7c300450f9aea10f46e691368a170d5c0d244e78ace15b496844cf854e1274907947f011e4eb4a6a94d90ace4b42245c15d1155110608a811916d510ae1ac838a878f0f1cab444119eea112c7b9440f9f62429a1f8c05b226e0f6a1f6c09504ce35ea1f3c01f005e04c21e8c127024216fa1d4c63b2ac50e7e463839f022e046c54c439f95ea0454627438d891252220fdc1fb0902564a1b7c1a500a6068a1b6c10522490dae338936086d304040bf433980a6029a19ac115064605acb0e94dc86334c94723430f97d23fdc6db430d893654ba17ac671057d013e0278e7d05ea18ac3128e7a85eb39f474285c91cfa172a179c04501a20614a41817285db50c42f342dd9c9e392472542b59f7256a4a1883cd2bad0a8692e864312e90a7e2f385eb0da61c6417a429d8762173a14ac3d111f90a461b181a2850f00c4010812e84ef09dc08b8119169d09de5c1811518a109560498499019508c638c8388843f12f4904415b82b6403484a81671e19056e0ad8ef702c240da0adc15b02b23d8a10bc5771c750826709857b1c8107ae722962d1cbd079e1a8838a83bf1c6c1c541d9a42a076483681611e5507660b4815f1e1d071636d958c837f16f42db86468373558ca9d8237071106d633b84c882971b7c738414986c250aa0a3d43d2ba62cc20a2c435277905061ab86dd27b9044633a820926a5043e06e92ae81fb41640c28fae81630624abd408186ba0e32004c48301aa112c2a481730f2a1e4c40d8763084e002404e407b81be4f1203bc35924a1013e6c388911b16366a016c05718210056349869b093619a2008c0d723e90036217866f27fd002e23094bc800f001c7d0800d1f1a013c240848f091a3e947d5802d1f4d001e0068f8d009e3b54287800d1f1a1e1400580771f2a28ec00a8f99001a3e3400380cd009e3b54030928d006e001401f803d22fa3e7c7c982f9002101de0068f8d000e03340278ed51f2206b493b4015801a3e340038f91035a03b47d280cd009e3b5403088590ea24bd41fe8fa0801700347c68007019a013c76a8f9d03723e440ae807b001a3e340278ed5000e00547cc8f9102ba3e74066822f1f2600f444d807300161d443bd88231f35005600380cd009e3b54030800d1f1a3e740dc8081255e4b1442c8751002a3e5418193170d1e02c403881fb1f41005600a800d1f1a3e740dc804f1daa018400380cd010221643a880771f3e03f401b803d1f2600460ef8007017a02ec0278ed5002208b42f68c111f4608cc7d0889f1f5103f60068f8d1f3a06e40278ed500c2001c06680810a1e4a3203bc04f1daa00fc03b4081802a3e740068f8d009e3b54001800b00ee1d443bd8f9b02c2208a03bc007019a013c76a8011010201ca00ac00d1f1a3e740dc8007019a02ec0278ed50022) (ReplayFast.packedGroup 6 0x26f68cc844f1fc909b61368f850892113c77149b19fce46b4226919a935f0c841968aa2848b09244d18244935301444d1c0e90105267ea8780cb01ce4fea4ccc8f128e1265615e896e812303940554019803202423dbc0190f6d0bb600c82ec84ab006412a436d80320db22dfc0190b7d170600c85c087a300641e8498580324a72016c019005925fe00c8e9e816b006405a4977803250c24b7c0192675078e00c81e2856b006415a47cb80321f2a4b5c0191821181e00c860692d30064588495f803234024adc0191879255e00c8cd6896f006425b4877803221da16bc01905ad253e00c91e0879b00641e6494b803251fa4a4c0192929251600c89ce927b0064907493780324eaa498c019267d081600c820481970064065492b803247ca01ac0190069246681f90430a22401a478c11b022e2a32476c3b11595052e33b814a91d31d6430181f091cb0064a8780b500bd231624184ac916750ccaf148a98cee4d8235ec1f90236492c41a883910c21f7c17382e90d7a546a420c331064a2a8a3bfc35d0ae64db2333c35905760e4221acd7d01ca0afa0a2c14506864ff20a2c66f086a051433385bd272917160fc89dc8a1b0b64165812e88cf071c5684411803217121dbc0191081095e00c8919287a095c4ef42fd8032049c68542fb9e4a05940af8ef322fe3c1a163cd2502a109b62088ee084b70fe48b141dd8b6609b20edcf1102d241ba0b8c15f1e2505aeb118f08827f51ac0d4413d82c2057c79640c5872a0eda035c66f0ad65122034c2c305c9017e1ae8390804f4394898859d225d008e09f9097036205aa00cc019146a293200cc01905f61cd43958a548033119c0358069004600640138a4d118a017cac18537026a22da02fc0c512ed009e0138a4d00be14c409e8171031e1f4c29b897e82e31ca40c787d3147e28bc311806d0a6e27a209ec9fb0e522802036c3af0b5e1dfa013c2f900be009c036813d0646231209ec027031e14c4035806900460064459893d03ba050c784853702ce04d4804406d91da253a02fc9bd0e5226c2013ca4d02e2009c29885332ac9009e51a825b11ca26540b8899909a622a4013806d00d601a402f8023003223a4ac1895702861bd483c90911e0614f409e811302620bf4a30917b144e20bc8308365211e1f840ed80d7072a00fc92482c70a1923a60118019026a04f2472c53902e214dcab248e18ac65142465c0fb1195234624083e8887b151c21e48cb8a8e05ca2a9c6750aa52316474872911e122fe0d1854f033d22e641a86358c3616bca6444f383620732013c9850e66009c27944cd82560d84a5a84ab8daa0bc21dac8fb1eb904f60358069116e096a013c985004e560c37d806b00da1ea4ab1831b058204f43228737136104f630c8171095614c429b86410c7604f4472832d129104f60b883b5065a2384468813d11950ed649e8945126e04f626986f10b5e0ebc93a40c786024522062c72912dd02ee2d783e50b9e4af44d74027827a0314320863b0c6a22fc4ab896b117202ec298853712be0f9401340bb9172255c06380bb099a0ed4835402792ae25a40358069004e00641ed895b075e3dc40b090a4917f18d44c2832711d21cdc4c24635930a04f439b961285fb008c00c81312aea319a09ec645018b2614062806d00d601a41bc82fd0a7614cc17d813d133e276c0e483270ca2025c181906085fb03141bc898500da01ac31a8171117e0bf44a588c507fe457484e48c580da01ac0348f3f06023c1217ec17100da01ac0348a3b05fe0bf477f83ff20f922fe4c280c506f218d40b888c512d21f4c45f892a8c6b23140368957137a268c1b38635129626a48f283210fa624c2462c06d1496255c4de836712961c3c37b89a923ca0c9c4624a4b82e21c3c37b86f9149625ac19388e4949705c403580690c3e292c51d895f07ca42d47c081611171292e4a591c507ca257a255c06b095657f409e4a479dfa0fe48334a4391f63c1c4c6c15f1e4926164c28729131928f62d7829c94770d94036806b2b960bfc17e9080929701b403595cb1296457a51ac5330a7612aa506c5af0c36173a48ec3450dad208e4118f89141a476a411c91d10463e02519c673079e15bc8854011a36e46a424691a921fa46cc84c80111ecd121675685730e3211ea05bc485016d235638a839084cb09947e4447591aa003c23a40ef8b3a03ba516ca210e522896a778a52944353bc52f46e38dce1b8a50fc089010a022c7e94a199d121ca47424a0990061fec1dd49ff93fe0dfc1c0908693ff42341c1908893f31c9c3978dd293bf13ac2748034881f3ec42078fb3089e42e207ed06120b2424c7d7909701fa06ac00449d3890a1aa425949d186b60e424e4ccc71f1506ce4e481ab036641724e4d0c120ad271eaca8f15035a3bea4ddc5a7098926e60dd9346933b126c510499381c21004883487b900a50349ef4091812221ea4c1c08725e103be23f80df01de4d9a4bccd5d1b4e0ebc6e04975ab5a39a24b2c351068d25560d881bb20dd252e18090a08ab710e42ad493b84ee29dc08d8a9a925f2ebc3948baa925338e43948e3c924b3a4c74d861b1d11248e5fd8c010c362fda2adc5610b12156a48fd21b0f65231e01d80d702c601ca358c3f9118d1a8e35886a2918f4e9401f93309187202c94b9292853b0ec4a01829c88e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x456c2f991ba87470ebc1d18d8e989f19a40188130931f116c3f8c98f0fe130f6a018a0c9847353c6cc4745894a1d12455c623094a0eac4554a3d8c3628f23a1c4dd18460e6c2ae42b58cea0ad20fec74303f91ffe3ff82f0984713746b0923494cf07045b9444194ce110455d497782a622da49dc129024625da0fdc39503f509de49d827715f12d1e297949e93330fe47b344f789ee145a478c8f113322d1a5eec2970459036606c834e89ef2f7427b4b7396e607245cd49d399e633bc67881dd19a11ffe36a87fe877f115c1df436da74e0db212bcfb504ad23a62b988e890af03844e946e78dce215a289c6ed0a25026e067809a97f7037c5fd45cb81ae172a610c32329bd1efe01887be90e30c2c4384065891a01920f1d3a703c507ee1fe81fa87db0aac1f64c1181ba3c5a03dc1b100f500260db800897f706c4ac041dd8de20772167d3a102a60b3ca224bf78c6e57a25dcc6730bc92b761d783ad195e2b740a18da096770ebc1d68adc9673125c2644af7875e32ba519c95b0b55222e51a887705ed1ffe1668a35052a257a1dbc3590daa138426f83b68b630b0c92441118e5e04421e0c35703510a8615f844282230444287429f8402179a088c1110a6a143c58881110a5e0f0414f82a1022200ac38287271116582c2d884bd293a0d842b6805f22f6543c14c82bd0aea032c2c48e5f0e9638ea2d8c705293a15b402f82bb0cf25122150c50f0542044429783c18e0a4bac57d87270e0a28dc71d87ff1a090a8614f802b0222526ca25925d0542049c1e043cd820204d21e4cb3b05030a04a34429f82222bdc2d8829f0b622bdc088802b079a526a14fc3c9053d0f36a25925d05420f9c16783cc91172bec68245b1946616c2383ce2b0c3a38ba2d8c7270e0a2eb4975850f29361c9c59a811715ee1c9c38381110a5e3a1c39387051c76518426988371672296c2d8888a96730b041af8a2687830f044af4af7948a143c088853515ed2cc671d84d71cbd2bde39781110a1e14bc57d8a7f8e4e34147058e3b0fff4fdc59a43bb99e637d459193f71c55005e00b87ff077528ee57d8cf30c3a33e2519ca4d0221254651d861d1d0d238e37386e919a11d3e33f8e7e8d732c9c5578367158518b635c8cea8c4b03ec99744438d2a092a104c2090af2387a1e5c17d2c650efe0958361099a0bc41e583bf12bd1096221820b03fe1092221c36127ae0bdc093895e884b0d8417e895f05e10cee117861085db29fc55242e586f20b2c1a9921728460d1a102c2992be505b61e78a328293046c4904111a93e18943168a3b293e05240888bb88293526c598850f0ad21b740158b3906a2545c33c833b02da0b2c09581491b72068c0bb820482db2bec598862d0a1e2ce419d8bc10dba15a4a8b86790a5216d430c816d0ee2310c54d8c8918b60bb43a68c6482db2cc42878b390dba15a4a8b86790a520cec2da835115f618b45ea87050c320c94161872714b62cd46e98e3b05da050c72f842509ae05b46dc81a30352110c9f8953520d25934805416d82260b943ea87dd10761d3c28b83ff02d90bb63538af70b122542172c11302520b940f982ec915f36fc2d5433b96722cc436e850f0ad2545c33c88e30c5a2bec3828bc10e4e1c2451b8a5b175a2cd46e98c0329be02643ed923d104205bc457833b1cbd2fa61b2838a97831c9c6824b398c322cc45dc85b516712ee6316862b25c12ede39887271ce92ec660b83311565238e015829f289649741e282cd1469030606088e31ee210047be4baf9a323d8c1ff91a496d7393c2bb8e2c8677109419d48af8ad2137491a855d0b1222ba598cb1116d62cc41069216975704cc0034b31a93e2eac0f98b6b0b6a1c1430c862d146e1c9c5d78b3116692ebe1d383ab271e374a5d5d49f16d618b430c95e9074e2bec3828a370e4e1c2468282c31242046459a43078faa1f841834ba58756370a5c3c72d1a85089e05e8227141d2dae3938b6a97030eac6e24b6b96d636343168e8696d7189c3158d9c85db00ac30c850502460bb20e2c36303892d4e05f82be96a30a6c1254b4d98ae04c259dc05500b206a259cc3cf271d0a7e106829e949b1c1429a92d690f3108c43c4a338ae218643398a332ad2048c52647758cea1dd2598c3311a712c4638292ea95f71c14517949c954715b491745bb8576017a100c20f040200d22dcd4871bca179a14fc02b0c32179c14f85b90b7628d2526c6191c4e1b6c01585e30da21b2c5264a7d96e207040e38b168c0f08142dc860694f315dc7364a778ac21c7253ac01d015129864ba8e3e86df0dbc05494d494bf01342834a59a8ce108252ad345084128d60968a3494a742540ae8f62949b1edc2834a4b80ba576251fc5972a1d28ee3938e908667127414d80ca851b0a34563833118510a36199828c946b049401a4a2f86e2079a2e0c72f25c114561b89140863703fc18d42d585aa35ca1e8c4d3023614521b6c9ad059648940ff820b13f61b7c1b68a2f0b820f442de8125144d28be1b695a6944f0b2c1a89225041648a44d68a01820204c24fdc2cb06bd27de3958d82829715ac0a549e9a93e2f024efc03d2a9122be45795f093bb1b744fb46a5a1361a9484a49af935e30241938a8c93b7015ca3549cf9f5e41cc1349084937b1044335440f881e09b40b089b1936226f422584491fc1) (ReplayFast.packedGroup 6 0x20a012c9ad06221f4c02e8311242e017c1c4805d062204ac1ac921705d6017c2b9936d004a06546c9402580ba0c440958359027e14f490b805f045e0b3c2b9936d22f60a648fd82eb29b2256c0a585ab045608f4a7c802503e2165c24c83c910ea28d418e869c879310c418e83c39a162c8a18ec13d063a0ede73c864b19dd04fe22b83c3099904ae02e831102560edc3e9813e876f017c2b6835905ee0f2470c4389847a558a09fc05d024e0484188812b0a6e0f548bd805f053215b4a6c83590dbe485c175871d050619e4208813f0e1e1b342918945129210dc1d2413f847a017a095c05d0a7a15c41ac812b289213346a8813f1b410c4602e83590dbe150ca6c856d00be150409584cd0352354455183c328d50b36234955e842b15c42b983d482d7165c2d5412d95ae2b2c2538ad0824b3db41fa8f6e80bb05ac1ac805d0a462eba02ec16b0ffe26ac4af805d02d60d64092935b244a0bdc1268249274e1b5416689e9025a0ae415e89fb045a26fc21b843309920302092c9ab00ba05ac1ac86df03e6082c0ff89a7049623ec6b0807705920854092809308220edc36b83110711085612582150fda275404680b9018611e426480c10955275603b812506b20edc4fd8411074923ee4d581ff041601744af816b06b24e9c1db89fb137e10dc21988fb1b1526fe2de83a4934f01744d3835902d607fc105809313f610dc4d58433057a1324060895f13d1269e0ff820b00ba05ac1ac93a7076e27ec2e183a488f319bc23c495f935601740b583591b361c3c4af820b03fe1b3436594e91b6e269c4fd49b593aa2c6c2528ae29357357490b49a785720af46dc83a492bf0d6438786cf0a0a0bc240bc72f0e4e2cd41958d048c97205c0b0816920d2417c325907080bb017490b46679a22340a2ffccb51e790f160ac909083c70c04052ca131a86308a02ec16b03c6199c052805d0ad20d6428282f1274e257c1e19449078a19e2255c9a7136a26fc2ff89aa83c702940b585371aba362c0b58359014a15a42558667024a0e441c580ed244e0a6410693a703c5263630a898d02be308e8558f08863b0c744e340a5814a150a5a6cd8519590296052816a946b320461149fb92be28d24eac4a309522ba2255c4ab0a0d11e62b78478939715a490e416b86b21b7c0b589cb244a0bdc36786d3009a2d324e5c16b131f0d64a6348fb8a4613220b5c16b1b411da618082ec82d705ac90b455b831e15020b5c16b0a8110ae21585f10be646aa215d1510bde456a0b5c18f04160d6411e870f0d9e0bc40988101041a27ecb04806b07aa16649d3822f11460af46c8842b12d20d3423e855b02d6030443a87690932357a3b4c0c103b21da447d898f081e4dcc3f3813d138f272c7a185ef1e9523ee06088fb007e0c7400886510fce17cc9b991a5081e275218ec13d02d2058483385f320b905ae11e960906b21c3c36782f1041604c408089fb08564e9c15e82b9031e01ac4b4855b08fa08341ea85990e0a08bc4518d9106f60b6c4dd8497130a05ac43a81d90ed2459c3f3831d05f6271c226898f9ac6356c2be8d588fcf1a7498486508ed336546b6857d1aed0c7609e816902c253dc8388fad20ba56dc067876882d70c743f587e7027a0bec1fb816a8fd723ec1fc8405027a46a218ec7eb063a1f9e7b3904b1ebd0c7619b831d0fcd1fae6d38d71131e0ffc3f595b721b1369e2028da69b7310dc0654db7aac6063c6b049bd8992125c4c280c31379369e1fc911521c24e6c7fa4d5f881e357a65ad15107fa4552332c0150cc92bde57b8cb49b430d641c84d9b8e1e1b3c9124acf95a62b345658e6b159d35c688690db1fe24e6c7bc49cb8be2272a3dec0cf01ae3f0a0edd18523060fe47aa413d827a076a0f1c2eb06b21b7c91487bd03c6366470a836884b7096c6b84d9984a2256c33c4d9186b20b3c16482ee9b1703044f4427584ea57aa6c3cf351e6e0fd47994d858e5232a26b8cd711e8d360e6b58d8d1ac639ac6bf4d758e521cd46c24d719e820fd47a1425b84b6100c1fe916084b7096c8b44d6f807600e40034c81a62632026b0c24b0c160e226afcd5f0e52358a6aec35924c91fae19b87e90fd61e8c3ab93b110463f1c1ff8fc49047035c0e840c18182208a40bc81702be0c0478e4d4f82c2350c509498d931a284a4fdc9fb144d350e20183f92161271e76b815f1db51f9e4e383370fce1dec6a18d4f01a207426a9c64f0711354602d805d05ed353e76b8edd27323b626a1cefd1e3a4e6478a4d398e523752635ce391cba15f474d4bafa94e020c09682f688632ebc218498f9fc223ec879939b21a11ffe28289ac8f371e6c63594091ec50f0e28283c30ffd086e0ea93030435029629b80a4911714448d544319ece46cc1fe91a8814b4e9c05242178cfe19f471840a5876e199c3e983590596485c4d69229041607fc09285030a0a0da444593830cf2263c218855708e6575405241eb842e07aa692ce230e5638ea68ccb350e562c6a673c73519cd28d651a82f09a231ca46834d0d8e5232b2685c729164d34063948b0699e31ca46664cd78e522bf2668c623163d331e3948cf6881712942054caf875e500ca894c8589a656647438e7b0dda54a2640cd911b3907ae7118e750afa07aa10bd62d042e07aa635cef907ea3d72177c2ef05e201649054c53a356)) (q (ReplayFast.packedGroup 6 0x4d64008825d0242044c105820d274e1094625856d0b321b7c21d841102c205c443b8c670c061fa41ea8199068e025c32c82f7074a0bec11e80c68333521432b84c9147d031e0c08349032a1f9c0cc89ff0706031a0ccd063060243a20b8c16108ce26b490b820b274e0b2c9ac801104ba08341af842518961854298864713d2013c31290bd07aa1f4c0b88077117a08eca4282ef0ed2462c881919507062ae20b8d217041a0f5416581ff0d82092c10287fe82c3119c4d68121242e082c9d38411084a10ec30a82cb26b2004412e8113041a07cc625856d0dbe0d941a48347032a13a443b8c670c0606643f4865907aa0bec30c823d02c20f5456783a506fe076c3cd83810b4e43ec0b88f2121ea1a2c7e1437f86fa0dfc78f90ef07f243b21d2cac315762b1c55c8a3d15890bee38786cd0749058612e84670ada0b2c4d687e926b200446259217041a0f541b28349032a18540ff86c103e6186411e840f0b4e07640b08d830e4a1a74103837d17be420c646416182d21c9417d816106fe0e040ed416182e2058479083bd21e50bee6948d451a4201b46a5416185fe058467b8add05f505c6523906482d31a743a5816902e11d2e887911707f23cba207c56d2a1e0db420785751ab63564650874b1aad21de2338c4b0a811ffe1af801108860afc07680c08fd718a430f8b288fd301dc45e88ae8fa70a040548e350fa5189630a80110c49185600886148fcf3d6c878908d299e3f7a274c25d002214c4a4e443b82f6159c274843b0ab9195e064837883330d241a381990cae1c72312c73100ee189212dc25b1fa237ea3e9c0bd08851eee31d8fea8ed33fb48e3844f23811d3e366870e8e6302f405f869a8c4b18941528b508c4b1a6c5a984428c2b063ca4e42179c76085c71b425b9c16365c70341e38f36078c12d460781da0afa2e1ce090cfe38322afc729170d150e6538e088a7f09345ee82488a1714ec20044e58ac25232035c06b1249133625e866f241112de39a8b348957186c59944798e1e14fa233c2cb002226b490b820b04ba100429b81310202517a113c24b044e1b02200c01129390ef61fc90f485fb29c43958a7a85df0bbc17e83bd07f610048de43bda13e057c880435988ce2ada04bc09706b205a40af8f0486b3418c0b08f2285fb46441fd919285e329f456242efa142440c0af919484bb004451542079eb2422c0b0918880d7254431086271cfd00464d69217041a081c0ff8011004a1b7c9d3825d00be15b417e82b9047a08ec03583bd2a2d01ae02f82b922f64e9c10583590a46009436f806b15460a044b49579125610dc1a1950f04560bba12ed21706b2531c90b820b00224e9c178813102020d6410382eb041a0094513834d00d6097449593451356108222fc72915d10bc629a80248507103c0a18db2802300941ac801105060bc2008c025002227c496b43bf8cb20d32177c5c30cd507ae33e874e802300446d0414587623822008d3a705de081c10582b9057a05140908945014210440a780cb09560bbc0128207014210dc1df823d0476083429f87052a021c3c3668147074a484c20681eb00210cde3958b2a80230bbc0c0823d04760dec16d801107920cdc65187e9217e3e2c88d87a3103510c6682872b19d50ef633c83bd096e10821e4c13d1ece43f40ae9098828b0bbc9d3843110ee04141ac81ff041627ec11e823b041a081c01284ab079216441c58937144e051452a43c986b20bbc0ff820b274e10c44fd84ab0a7e21dc0808105040e08343dd88a3045e0af415c823d0476009451394b712d20f2421c855e879354041e481eb83d6117c0ec8735162a186c58b445f88be11e430d936f16d511e61048e550aee38c222fc45f0c36298222fc2091cd907ae0f581d91a310f2622f80b5130a11e465190bf22e247a48db90e30792477222fc4210022519c09e8447194642fc7c590e31ffa117c88d44ab8a16009223cc1d9027a435c8d491af0fce189484c443185de082c0188131004a0dd629c92d685ef2ad43948ab285df489401282838d9e53cc96b4077a94e020c02682f6804b00944c78359072200941ac82f7009a268a012c02505de11e4218917b06ea017ca6c807702420b249ad83590dbe2a8c3038283084a148c6ec80cb0b86162c6cc950e88f30bbc218805f22f60a6401294d906b21094291847900621394065925d029e162cab3447985de10c402f917b0532009429494d906b21094291803109ca032c0a7858b2a1e149c4ad89850d960f546ee44318862368222bc52d25ad10c690b8431004a08f4ac4854488672e946fa443198960bba1edd16329fa42a21b6c79b1a9e2632177c359072226b490b805907b608342198c4f07b6485c219823d06b2083402c82eb11460094298837b05de04c4080836d009e27a42188d7128ae369c7738f2d030a3c6a219c529004910c63f5813d1ecd0ddeab182ef06ed0f6e90b92d7004a1be46ae870e879317e49c5438987f244fa18ecae30e622baa188c7691fe50b3e59183af15f1052e2828fc0824b052c09283f90806470a0acd2791af1052e8df8f6b07fa46f2093c0a5024e18540ab813e8257264482083f92089049e0ac8127025504fe4898ef6825740841fc9022824f058c0ae900707f2402202ec03107b5009602e802506b2531c17b405d804a01741ac81270a46) (q (ReplayFast.packedGroup 6 0xaec02f820680d317240348679040e27741774069856e081ca6c8069057a0ae41b7817701960bbc29486e30e1622640df824706860b8424e84990e4e19ac2de863885c3543c32c8985137a19ac09486d12251091e8bd8206837f1974a5e8e1880d3081ca6c835d05de27740df80bf048e192c0344247a50205ec21d94cb02520b5c1df40698a521b8c38588990fae02fc10386dd01020dcc1b2835d29b215b4382950f0d4e267c07380eb0226048c27f812929aa10440b7834106861b5c38182e1084619ac30086090e5e1c9c1238d05191207cc03442e18dc61c2c44b87e11132211c3938b2f099e2efc5f285b1151106fe103808105de0dcca6c870512d20dbc0bb8343037e543c24e84990e4e19ac2de95cf074906fe24b8985137a19ac00f81290da216f40df860b149644a215bc53505dd081ea4d80110e0a0b841be86270c560444103949f25ae0d6c131866f06f6111c2cc856b0bd212f438e813304ee3abc15d8ea901c20adc95184b4840f081c1be8627176d081e1be862b040e0df43138727175a0d4c6448c031cbe1af470543538222189c170945514fe3222195c1f90d690b8600889f906561c2438292d705c21d2c195862706a607cc38287271a0a4f9c3ee883727d20eec975474b8656189c3a5432ba9360edc19545c780b24dfc097432b8e4e2914287832b06a607cc38285c685c31c9c170862717590b863c587b105c21e2a3dfc89d27cd0b861a981f30f7e0b0c374889d05c11efe3978b648f630c941988a648f171cbc5a7435386a6526a105cafb04151df60088c8886a70d4c28747698b5e5732392ca45066251ea30acae515e60eac56940c79676031a18ac315185e05421a9cafb06a50e9631c95e286a700441a983a50e4a0eee3158206874b0e9417d87690c2a1cbc1dd476986a60e943a1c62714fe189cb0743a5874a1c9617d85c0874b0d4c3158b4686a70bec1d2852900220d4c3978a9711c622743924353874a0cae397801106a617a43a5832b17aa1c2c44c885d0fae1da4a88877d0a6a1d0a3becae9197230845bd4769965a2ea46108cfc8e970044b07435386562f54b0795e306561f5c26783528e870eb4a4f46e7802229121d2c011076e0e92195cbb106561b9a392cb23174231d46108cf28dcf51d45d843a585f6004417783a486070c0c3d846c18a121b9a032c1bb00c91ade03189b88d1700449b8467581be3d3a338c37b14f91966a6c88e480db18a403642f383560bca31cc85d0cb2133c31c4659988e31fc4528c348c732ff431c8bca8c9714a42cb4639914a2f5a1d2c727074a37e2312d511215e3a3230ac72f18e9171e97582db0762175443287df0b8d0bbe3978bd505dd17a636e86711395171e44d82e88b37538c182455187620eb46b5450b9e620fe489643a597460e9463c44e98e5e09da17dc2fb2935119e368893b2969116e2f484170bc90bee51782fa86df15b41ae836e884b30bcaa1440f8e320e42200c35d2ab10ef615d89d085f7004417d83b7876e1cbc5d843b78e5e0c941958a9a85f70bec3978bc085f71c1496b837f0ada1b6c17d8675243a526a17dc72f076e0dfc1de840f29360d7417d86e90e16226400884010e4e211c3eb856d1d2e397c6e994dd022614a40d18b3113c910066328c4319121dc454d874d0a52316a1dbc3bd081e0bec374870b11321cbc1bf87bf2936053c29483b70fae004420095ab250110062b68a9b18b614d40bd92812996050c61895790e86556c71a80a4877b0dfc20782fb0dd21c2c44c8847106215b4200872f29360d743828b110e4e296c4fc83bd1cbd1006008840f06fe1004a4d440f8cda0dfc36d8aa329351006050856d06ba1efc0bd8d1a877b57743be924a876f1b6c55143a582361adc851870a870704cc13b800686ff0bec1bec0110e5e2f543828727146e2eb468283250e1622643eb8c2128f50dde1c0889086bf37f46ed83e51acd0d4e5d98b41177a3d445434347979a0f945e442ef8e4e0bba17dc6192aae0442177c72f1c1622cc4fc42e5873a07942e3428180aa0a0212eccf304971cd467241218e6a399a011cbe3013236ca008c40100460044442402388020b2c90b89ad0046092c090825c8497004451584010046485c1a9853704950b7641994fe84bb1bec38782331ae5092e37d82c906ed05160a28dd0844f14d4027412d936a04b2106c49d0b55082e679862119dd081e29a949e831b07040c64205970236320ffc3692b65076e1bc8346833338f459b81431a0d05c646f920c82c3007c29f40c7959a23b4569409780a2020a03bc4c10e521cdc68a402386a6097428586150596485c0ff86c1135a119c9ac93a7084a0e4c008825d022608341af8c4b0ada1b7c063922905ca166c0b78195017a032403b949d0a62319c2cb86790b56111c474846908b605c40ec8161012e0a641138619004505861b2884d02c105c63498b0315a62c2c5908b23164e2c7c0f58fd6804756c434981d902c2025c9138a1f02e21a7451a825b05ba12440ed84d5249618e441a882f107221ac422878b13a61544011876b102a10a40f58c851c5505c634983b702e2329467b8cf30d0205a20b8c3270c9635020b0c69302c21a7451a872503b63a1c5fc82ad1a8905863498161146a343c1be820682c305a41bf87251a89031e30a82cb242e07fc36089ad08ce) (ReplayFast.packedGroup 6 0x121c3c591530b4e3bb4284851f20f21ecc86490cc83df1d44943875511c645140f785091dda455c45782b1a2fe41e20f7c3e9274a4a4c1c9914f22a611644ce414d81d63cf403080e71f9600e404290e701da451c05c8ebb0ca2058c472902b22fe03fc284851f22a21e2c8ab81b1029a0ac43a88755250e304447193a507d245348a2914f072619640f7805b006905360758f3d21ce19440b1902b22fe148407f88e51d760fcca82805b0a0a1f3409882cd1bc9026e0758f3d01ce3f2c01c90e7019a053424891572a0a026c03a848f8ca2058c28f897e81374544247849122ae03ac79e806101ce3f2c04290e7019a1d4404d885903564332248c14d01da451c33d80eb1e7a01840738fcb21ce12440d889a1255a1d54a8282eb9e7a439c400865102c640ac8bf850910be454204dc7530ebe1d440a6914f01da451c0758f3d00c2039c7e58039010a439c06682eb182221648a681ad20f2267c226915324d2060404d8990933f027c133899186864512175c48f22a105368a8848f01da451c0758f3d00c2039c7e58039010a439c066814d05d626843aa9339118e19444bfd17f20550bae87381b1055f06ac0d6915703cb43346de9078829b439c0a681b1035a455c28f9078829b454424780ed228e03ac79e806101ce3f2c01c808521ce033405c8ebb13421dac42c87550ebe1f2499c88c70ca22394157902b0a3614840a6911d0a0a07944bf82eb1bc919a61ec8669088e1c8c81548e5a1ce3cf4328816326b240aa0e3caf1038e29aa440c6f70dfa1502338c8e511010bc633882f0931f13442ae8c608327045461081c303251c2636d87088f073a4c3948e8e853b1e0c0b3829c931b1164262853707a925ce06b927e911746e4445909a92d71a241ea846f1c31257e2ef83d48de71bcc3758d0692af10ec54b495195360c8456349498aaa4e021c6c039019e0e344b9809c844314146f241e9844207a40ed43cda8b60f340d443b7876e31da4a2c01f29f508ae48a822a927724ec1208235047610ac89991591dde46ea49dcf690bde17e47b382371e7924de2a3859090bf4e941f791a10bf2453a106c0b50419210689a918904d63fa23f6c7ed03c120c621d8841087632ac1918ad88c7318e4260885f08760c8c68646399062009431c492f8ada37a2418c4c1002220c421d8737191a0c8c55b48318e6e306a260c9e915ae24bc6ce8831098227da418c43b064632a2260c5371ace14c440f8d9d106232a40dc84c090630b0c0a18e010fc64924660836503ce344a1a7c7d710620d3a497c01118612496320870e869f0b8c35f958a85af0b5c1a749138bf2123c93848fb80ce022c24392ae855f0374135934903820aba195c32b1bc923b60d481a502025092338cb710ce2070c69b48e596e6070c5338d3a90cb3d847b285491e31084e43283f7080a3c9a0f0c1e10022084a426c67f1a0d16960fc93b28a9f1b6c426405580aa153cab682890b49238e0698f0a91bf0ffc31848cf88fe112444a45fb87ea17ea459c0e124d64c3c13184471c6922be3bd92870a221234467904e915700fc03a8dff01ae43aa451cb1d155a0d9c560489d9a3e165a44ccb050e6a2c0244bcb0711231ca458248858e6a2a1243bca6d160121ae6c487291b19219688283ff1e49017600e805c90bb02f49d7484d8ce647da423cfe31dbe0fe47f0483380c2019c7af47ff95b62cac1f28b0686370a1c09789570635142e285912a8fd3125c34d47e7945e28aa2dbc66d0b6d1f4e81393031d910b5636682d48f6353d4497479586a20e423c5d151091a455a3a5c27711361a041cf474381063b1452f443b802210ea0d0c6db03411c963958bac8c7f18fcab143bb9b020f94731428d851a1ca458c428d851a0eea374c3e5115510ee517843b0cb6527221dca2f0876157c374470b9a723742048d291012252ac12647098cda2a8a37fcc750e5231e22dbc5b70cc91bbe6688ad28dd331e4593832d1a8906862b981a08dc71cd458a46bd8d023a0a23bc96b08ed1756a0285d4832748ec0c946b5875e1bba25bc72b096d19be83a913c8cb3146c9c9443b945e10ea325c52f1c7118e661a8729186104fe5878729162504ae095813e83730b441b88351037118ae19b8b168c1322dca48442f8cde02fc21784b908e113e608c8cae89b72c1c56d8b3515fa01b459541ddaa264af40ee42d58da21b5416a443ba93a2214a4e86fb0022136c515853b0e1e0ea430c8a41087613e43948609186a01b462f4609865a046468a8d29075e16f626985b1a19e283227cc5af14920cb408c8d131a4e0ebc26984f88877290421d87291a920cb463d44dba93a28ac29b8d1c899f3424566832d185910ee5958c7f065a352a208c6f10c3e544c95e9528877f0eb43ca88a48777293c64343b7990e186c63e43a5979607e461a437da27244ec1fe8d8686a71cc49df432b85924f64a23431580b2084a177c85d09b6569418242e180221c92169c89b056f1ca413b422984521bfc18a4223805e0b4c1118d72852703449cf420782ee0d32051c01100d3143c034862b293e14bc29a874280d30edc05182070dba23a403442478ae611bcada41bf81fe346a051c20700d215cc0df80a30cee0d746f48292837f29140df8899099e498a0dfc7270e161ba41958bbe80d31c1403492d681974bec6f4406980d2)))) (q (q (ReplayFast.packedGroup 6 0x120424784450eaa043a259d15301163042257c003013e04240a8448f813e000c36986cf1d760b1c32844178a8e105a133c0030da61b3c36a8ebb04ce123a20bc79922a5027e2579151082e453c0718fcb008a026c8aa844f0a12201440188150ebe027a257c509082e453c04d91551e7a454401f81fa882f026c8aa8417092312048a8448f923a451223fcf3d088b053497b44178a12147c83c839722a2053406690e7035a11d21cbc00321ce055c1c9d02b06d300440818220862f0e4c8a841ef88fe454a0d9c4912055027e0718fcb21ce1c8c81580cd013a07bc0c081850a8e00161b490cc8007000c04d9155019a454418b8fcb072e03a48a390e7013e453c2278045000a107c8ac86af0bf620ac41492ad102a1d7c40281ef0a1218ba002c09b22aa03a48a3814d000a456c35484c0800b026c8aa8481089e0534066800525a236fc2cc8509095a4814402400581364554227848100ce05342a381b3219a15548a988c30a1200120d9c0450136455422788a121cd027e1cb90e7062e3f2c042809b22aa45442408067000603340288415013e111c2259153073653444a483d70a8e433428281ab20564a143f9409f872e10540749147062e3f2c04d915522a212040a680cd036644744868767105a203c257915b0d5e027c8ac41b3872e0c5c7e591510006053475d8417000b439c04d91550902053406695d51b7e16642a384ad10521e3c40a875f03de202c391800522a640ac2aa849122fe43340d98172882f1054028851d0a321b5c2ec939d0a5a27a21ecc50910090e5e001831722a2439c077cfcb1e7a026c8aa8481029a0334077800f0f4620ac195914f072e12b43da844708960e8686694d322a50e5e04d85a122a907be0668723013a202c0f7432b8902113c7a44317800605340718f3d21ce003c97b809b22aa000c8a880e31e7a439c1c98481029a033405f87510eb620b419583168727142428f85cb20f10cae943800301c6003c166914f21ce03948a38f3d013645548a8848100ce053475d86a90d5e456c8ac8413065645349ca85ed0c024c4427e945922a50cae1b2838118220e3c4bd42cda1ce03948a380e31e7a026c8aa91510902019c0a680cd017e02f401f93f900ea17b43a8875b0eaa1fe441682cd0d52456c9ca8697229a19240d78f0b072e451432f9152859b026c8aa9287100a142487380e5228e1204033814d019a23dc25991530b321db486680870356043a007d0e7091e3cf2001c003013645548ab859d21cd000e8ab915100063f2c873800f010a019c04d91550906053406680bf036219d403d92af0ed6209c07792b9095a3cf4223844b089e03a48a9914f228e01443579159082e0b32175c1b101364554241814d019a02fc077882b10a612b425984470896113c8a9914f2a5a151c3fa40ef80de053404d915501723aec9568755100219440b188e5205603fc8bf85090e02146c40288d1229e0e4c02d85050f6e0caa007c067013645540a690e7001e454c22580ee801f456c007914701d2019c79e90e70362456c042809b22aa120c0a680cd0cea01ec95786a10ea2209c9569159100212b40b1844720560bac02d850507364b92007c08500ce026c8aa814d0d5219d48734003a2a2019c8ab814d01364554072914721ce000c8a9808b001e456c3548674801f455c8a990e70362038c79e809b22aa0e843a44003a1ce06c4072914700ce026c8aa8483029a033475d8003095a282c42b844722b2456c22291451e16003c95683d8888b26749b986052949003e072914700ce033405f800f072a1dac8a792b900ae104c16643d9829a026c8aa80e5228e215c8ad80e31e7a21f41d0c5ed0e61000e87380e31e7a019c04d915509060534066882b104e4ab403d80031306003c32890cd07d20abe28494268007018441588270eaa01ec001807484a7018c83c41efa05612448a9414d87e6026c8aa80cd0bfe454407480e300ce12041fa83fb228e3f2c873914f22b202140a6875d0ebe1dac03d82ae813f03a48a380670136455424090e701c63f2c042814d0eba30448a687f9259a01441ec809f22ae07bc8a983990852192495541ef81d2451c87380e31f960214608914d1d760e6c1d0914504a607ba04fd0e70362027a1d0c65f067e0e84300953084a7010c96680850136455405f8253114201ec32490cd22ae155422243d98136455405f84470896454c166c39b133a10fc1ec91450c92177c129911c829b014416684470896454c1cd814d07ae141481542cd921a07be11f911c813f026c8aa848100ce027a0a6c6691366177c88e409f81c63f2c04290e701d2451c066823f223a010c135814d0eba027c4129349088e40ac0c0814a829b033442c409b81ce03ac7e58f3d029a4ec40a6809b22b603ac87380e71f9603b48a380cd0ea21d4c3aa875f03de0aa4166902b09ce0fcc79e8061007202148a895050f160ffc282805b1822238c8ac914d228a148488e9349030a0d0c866452192be177c22381e104c6027a273cf3d0072169c8a8950507fe016c8ac84e7088e243404f911d04c6099c2ef81e1228912460c08185219a04041f041ef829a026c8ad90e701ce3f2c06682a9059a07bc81542cd8eae1e940c492ee855306c40d69157055241e20f7d1510ea21dec0a6809b22b603ac79e806101ce3f2c076914703de) (ReplayFast.packedGroup 6 0x2024a538a0f10de447405a85cd085618c205cc0df284e1424000809f1b7a45448a791570f160fdc402859d255a20ac50587c5095a451c350844922b61fdc8a9409b800a3cf400090cd013640ac0c180f5013e453c05c8029003a020c1f9841b083e45548ac915101be0e54086915701de042a086d15100ce1204000937715f6043449e8019229a27348a2410da2a2456c21594730d4242b2085c00101720074041915100ce106c8aa848101be107c8ac83f3021600c4014802f013e453c866902b01ea060c0d5808722ae16740e58fcb021a45340aa8313145e043c09bd1470d5e22ca087c001003a020c20f91590022027c8a7902b047644742e6810f25c623f41e38a72821f0074041841f296a4f34148856d08f104360438365204a27348a391450f96587a05cc001013e453c866902b25ce455c05c841b22aa45440a880ef87e6060c2848805100e4ab43d2882b24722fea05cd2e722ae40ac000809f219a060ca539535002244747e5819f01a202e48ac8241228e4d243ae91510f16019c4c140b9a23a4b9c8a785cd02a2011c28491510f160e541fb93a511e2282204fcec5082a0144122823b141d026e0028f3d0002013407f801101064ee4a12400f802204ca002c06f001e1e2c8a881632056194407f80d702a214240088221229e541401f94072749000e0088134800302e400186cf21ce00047e580e31e7a00140c0809b02c6239481582c900a60c6a04dc0011f96038c79e809f22ae439c04d9155029a033408680ef2289043603081b109063c2c3aa92f681df00047e580e31e7a01840729147013e455c87381b1013645542ce848300061b4c36786d5019a3aec48e833f219a4534043838124f900160008fcb01ca451c0718f3d013e455c87381b1013645542ce8483029a033400287a30f4e1e943aa882d1032282c8a2915901de22aca938075229e447401b85df04fa0782077c00300023f2c07182d111c900160008fcb01de03948a380e3013e455c87381b1013645542ce8003019a2fec0e68381229a0c2c4724001813e455c873809b22aa1674241814d019a021408784ad1052209c3af8005013a000403d4005826e40ac873810d03020614002410f81364554227810f229d04de04d9155013e455c873859d0906053406680410312072c8a7810f14520272087c10d0136455405f8447089654b48a9410d8a8e043408790cd026e3f2c0c290e6826f027c0018547021e48d4866810d0302439c0c1902b02060b2c09b410f8136455404f91570906000c1a0914d068a0b440de9145021e3f2c07180e51e7a451c87388190b3a0e043d288e51045043e001810d03020d148a280890682453404f9157037a043c79e822b21cd043e04d9155013e455c241814d0072204a086d0e7021e3f2c04d9155013e455c2418003029a03342ce81b10366453408690790396453c0e7858310a64a648018392839f027c4a141cb889e28a444641b3813e455c04d91550b3a043c7e581b317f60e048a380e91e7a0bac8a841b3813e455c0d8809b22aa021424180cd0f3e21640339150821f026c8aa809f22ae120c00180cd01c6039479e914721ce01842ce81b101de04348a6838117f61e7c42889830b060abc866410d82120c2c0a740ef8136455404f915721ce167407180cd20f2194429287a30eaa11fa04fc003029a026c8aa80cd013e439c0f680ef229e072c79e848f115600fc3a887530eae1e343af87a5021a4334087888d142207347e5859901ca39dc8a38547070205cc8a680fb0365043e0878fcb01de453c0e5848f05990436077914f029a026c0e5848f1e7a22ac3a887f9039e000c8aa810d02fe0f8420b410f81de453c0a6809b0396123c79e88ab0ea21fe40e790e7000645540c2810f219a454c086817f0a8e1e620e5c1cf21ce000c0718fcb039608ae0c4902b009a14320e5c0ef229e026c8aa80e31f96000c04f90e703da22343ae878d039621c41a08dbf20f2232c86641cb813645540718fcb01de453c44687630f4a03a48a381cf0006027c87381ed0da61b3c0668ebb229a0e3c1c08b6d03960b1c212907902862d520e7c0ef229e439c0a6809b22aa06040e790cd04a603a407191471f9655e4022844f111a49543b3882d101e456c115914d071e0e044be84911141094e0e790cd030203bc8a78003013e439c0f6814d013645540668f3d091e22ac01f881d0ea21d5c5088fcb0f1a1e9407281cd228e16641c08e77229a151c438817301f641e20e7c18101de453c04d9155039e3cf4247881d059a3f2a0e7c18101de453c001809f21ce07b436986cf029a026c8aa80cd1d7603a407191471f960114227888d04ce1d8c3b287670f4a1f44416880f22b608ac8a68381039e0acc25082c704a649ea077c003013e439c0f6809b22aa03340778f3d01d2038c02891471f9602148a88067090211141cb83692056067c020826726190e5e87380ef1e7a01440718fcb088a1054074809f00060534257887120f20e5c53444afa28e439c8a6838f16d111160018181030a0624866902b059614144f341ed835e06b48a681b390e241e2087c189036503be87384af20f206b4037848f00c2000c04d9155019a454424080ef088a1d54785914503da043c045808722a64334086802c821f01bc873915101de03948a38061095e41e40d6809b22aa)) (q (ReplayFast.packedGroup 6 0x13ca01cc039219a065c87381cb1e7a033c070914f018a06042cc800500023aec282840d0b4e09448ab846903620f540e691510b92176c33687a309924564088886d092e10ac46f4039a1ce072c79e8039019e03848a78095018a15b40c08599000a05bc3da81a50f461e841b087550ebe200404e83f3088e19720e5c0e1229e03be000809e81c3038406a80cf05624552070c181018a166400080ef20f203843f78fbd22aa45441f98481039503861d381810b32001479e90e701c21492077c3a7018a06042cc8005000203fc973915700063cf487381b1039a03863d187552a0a2002001cfbd0a6a000a062c00501c20fcc0778253229e03140f0818103fa111c22e8fcb008a099c158c7ef1e79099e40080cf25bd07f607781fd018b094c8a780ef01c20fcc062915304ce03fc0018f3d08324564159813100a601641588fca8567094c8a780c504ce000c79e803f22a603841f9800503020acc7e58801019e113496f42b384ce03fc0628011140d099e07780e1083241e41339152856344742e6916e84cf094c8a780ef000a1fbc79e9151090e1ac48a885090a22455c07780e122a2094c8a787ef1e7a00fc8ac83f304ce1d4494394af1dda10aa133cf3d000a01e2129c0ef081a03820a6c0df000a00e440087530eae1d7c3d2809d29161ed422383a0828f037c002931f1055000e07f804d0005041679e8005263d03be8aa80e107e6031400290e701be05348a782531e7a01348a88011072a04cca1280ef0302041407f90cd20f2099c8ab82b10a12051c2c842b1923e201200bc0df000a14940e587a71f9620b400b84ac84cf037c2ce88af0f3e1492129c14d229e439c06f80e107e600146ff875b105a094c157826722ae16744624267862e099c15842af8002111c22783391f95099e0d68005229e37fc3ad882d0eae1e9406f80e107e600041338fcb0672168422388230e6e12d2133c0051bfe1d6c41680df07e60cac8a84253800a05348a78dff0eb620b43ab87a50ea21e343bd806f21ce037c07083f3018a044c0c0881d1f9606548668087035607342ce9157062e45fc83c87b329ca094c57c88f720a1053687381e104ce053483c426781c2454420a8f3d01be0fcc00285cb0a1214448ab87810b22151c0d681810f2653940bd90cc83c3031400741d7a50e20148a840e1a1ce00047de81d7000a03840f0802506b229a20f0c0e1018a04ca070c0011f7a3cf4070914f000a06040f0915504ce20747e54267813606040008053032a433404381ab0982020c129c0df000a3cf40308dff0ea21d5c3d281cd094221620f0c0010fde3cf406b8253219a078413387510ff2481c26283df22ae454c8a884471ca5099e070914f0fde3cf401f800503ae01d20f0c0e1229e1fbc79e803f030200140f0425381c2453c3f78f3d007e0604002819503c33f2c0f0809d0ec21d540eb880083c30004223844d10ba26148a941d781c254120b6c2c3060e3eda070c0c50a7a000404f80e1000a1314086c12d22a9038607080c51e7a04348aa846900b655846f2410da2a200141fe90e7062e455c2ce8ad081c30384062805d0a8a000475d86f91f7a315c2eb85d90491038629e80c583ae455427780050a0a140c8a781e10a72043422380c51e7a107c8a8915902da0384122877281c30e5440192ad0ff620ac86e911d0476451c07086af0bf509161158b85164905b6339816d0eea56ba115c61d0955031604d800501890786115844703c108ae0eb91550a0a453c04d84ef000a00047de8f3d018b00fc0628dfe821b04340eb9155000a14ac56f8b01094e2c12086c1d722aa00140f08539063a14148a7850922a20e5424080670a720fcc0028001089e3f2c0468053067202a48738181032a048c8668087035608ac79e841f002e04348ac82b501f608ec83c911d2742173457d8b24845706ac06f80051bfe1d5c3d285a1039907860eb9155000a04b20ebc1d7098a08ac29587f103c108ae0eb81fd8002124c26541e1800a1644651915683af111c2778505229e1fbc79e90e72a0a035c01f800500ea03168a887530ff603120e7ca2f02a906f620f95348367454494983ef22a60c34215414d802204de07f8220821f0354477809c81370fd48a84005a1ce00040028f3d013641e40ab902b013e01343f79151229e020c8aa839507ea120420f801101be456407790cd01f6043c7e58185089e072c44680b905e604dc2ce87670a96451c4168992821f026c83c81572056001479e804d0002027c8a787ef22aa45441ca83f50022037c07790cd01f6021c041841f090206b40318017021e04de04d907902ae40ac0028f3d009a000404f914f0fde45548a8839507ea037c041841f22b2120411d911d21ba1ff441585a10959005e8ac8001088e02a4131810d047652a400b911d228a0ec41d981d703f9005e11d94a9223a451402485cd03ae005a087c087021b04dc8ac40ef820204bc09a8181032a13bc7e580b9889e174204dc0051e7a026c05c915901de45540008ec5229e509c284841f047e09048a89535223a451c7e5826b10f503be05c91590136001479e841d047e22f4a9a8241223a40ac7e59147010a03440c493490eba36f48a891570f16019c0d888588173026ca13850927e2023c0028f3d0002186457d809f1b7a02e48a8914f0f1645541fb93a50836) (q (ReplayFast.packedGroup 6 0x20543b987990856151cb0b40398056000435786a1228e0ccc8ad402d805a3f2c873800320560624009804b007100b68a880032056439c02d90cd030606ac043809308ba4554223802d229e00141fa848100ce037c987873524fd016e049846508c63aec0cd809b00b61554049845d22aa00b48a783f50902439c06f800524d241e40d6932d08e9016e049845d22aa00b48a783f50902439c06f8447000640ac002915700b606c42ce81cd095a060c41590cd255a005c402409b812611748aa802d229e0fd424090e701be111c001902b000a1264216915700b606c42ce81cd095a06040c18827219a22bc86390788127439c016914f000640ac00280010126455406f809b08fa126424d915122ae016c8ad83f5036216740e6818103064b8c05390cd1e7a00746ff93f9028e05fc3a887c50a8e214434085848137024c8aa90e7005a453c001902b013602e4284851f22a241e424083f5274a031690d90028173454404d80031d7602e479e92e31c6a0d8c06285a3052230cc2aa9610818b02e479e8e3525c6026c001876d0522159c2c740b981264554016914f0136439c001902b000a37fc3a8878d017216643b6935d219902e6002809322aa1204033809b21ce000c81580b9043a433205cc0870356060c4b9409ba1ce024c8aa80df005a453c00291570362167402d81cd03a206049718f3d0806051c91c405ba2a21e7c02d809b000a00b48a787a30eaa37fc79e92ad22ae439c0018805002e22bc04ec10b20f1026e016809b229d016e284802d03ae453a016c003205600b47e580c500260624873402d8736000c81580050002016c2308057014e06040778f3d007602e41f9840d22aa036c03a87530eee00b41ee84ef023e03cc07a9079284e4332016c0b90826015c0008461014e52f4101802d01aa54bc2b3809c81ab035405c841307e610348aa80ef00b6454479e80db020a21fc240915900ae000423080a70932126c8ab817922b610ac30895c90d4208243248686813b000423094bd00ae029c1cd809d087d035602b800108c2029ca5e839b0ada0714adc40b980ae000423080a7297a0e6c1eb85530f5d02761b18ebb1865004e05c8f3d0bfe439c8aa80130b42027205cc0ef002745548a7809b22aa453c44687610ef24ab400280032056010400984f1017204748a8888d0ec21ff4956875d089e021403380fb072a20143b983b90e761bc40fa861b058a04e205cc003205603cc07a9079219a509c1ec9150802722343b0877901aa010405c8013023d03ee240844f07ea043a02dc46100ae0e6c002946d00b652cc086405ba2a2015c2308001281e52f41cd8509000640ac00283f3082a1034209852b1e7a45548ac83dd0076036c240820300ea04140168751105603c4943805b036641e428f8178818b1164049c03921cd016e00289a5243212040498003205600043d98fd5209e43348a6915704aa252449e8299088e456c99b9146809711740628fcb0ec21d8c3af808501a24a643d2805b0096433202dc0d1000640ac0c4800503564e143da404b800640ac02585552632142428f900320f1012e8a8806722ae1e2c0d8876a8073124c00080391e7a106c264403980724544249800320560014000806f01ae012c3a88757250e1e9402d818103123f2c05392470f9e4fd40108555229e541421f91570f160e5445783e920f21424a37898504b20d54ad1405b8926000426580050b32169c0e681b122ad012e00188c7205500e68a880032056001486680f5030606ac01c8f3d0076035c02587a30f421d543c7807502e6016ca82404ba2a200e479e80d7000640ac86681ab030600149774039a19a124c00180010836332c26391570b5200e47e5804b117e029a062c0032056111c22e80b18e463f2a02dc5470421015606e93348073000c8158085091a019c2cc8005036e061c87380d124fd005e2848511284e41e2005c0032056001400080b107020ddc7e581d104c6002c259879e801f37fc97f88ce800700040628003002e3cf42cc9151001e01548aa85ff0902036c01c914f0a0a016c22384ad020a20aa02dc039229e036c00180c50b320014000940f1cb63f2c1cd880122a61d6c225922280ab003c02a914f00061f3c7e5850500b603142d3915721ce16a4002814b140204c422c90cd2a9a454c0c2854914dd015606290e70b4e455c0008003002e3cf406b878b22a200141fc803f00ea1d4494388af274a41e4284917e801f031429a8003001d00e600180c50b3200141578dff25fe225200bcfbd0a6a003a001c0c50b320014000818100723f2c029819521ce433404381ab00aa453c0a6915501be07343d187551bfe3cf404d8fbd0006454420f907900ce0e5424080fb002d053602a914f00723f2c8738195219a06ac06281810b3200143f78f3d007e035c0e687a30eaa541403a405580723f2c8738195219a06ac0ce805303020314000814d032e16640028ebb01ae07343d187a50eaa015488e9165228e097c128405599d211ac75d898b04fa01548a391450f1620620a6c001029a065e04f8f3c829b00e47e590e7032a43340d580c50b3200140c0915501be07343d18755033a000475d8cb52a4e447497e8bc481c3111c23081ef095900e606281810b3203848a781cb1e7a439c01c91550bfe02760678005100205343ab91570f4a) (ReplayFast.packedGroup 6 0x1a403d809b0a7601843878e6f0dee06d4a4081a90fde0a8203dc05f29b22654034c56d0876030c06480bf00d2124c4958497092a256c05380b122f60d7401285bb06de4fc40bb8343068202dc38780c50d8e1b44a8b860d0cd619e405c86d106ba01ec26f829e818b0d744ad892b0a4e150436e89dd00f61b5c8948467025226f433c40b7816245ec05f80c9018601a44ad85bb06de10ec24b8343125600941ae805f014e124c2b686cb1cde19ac33c80c5016e14dca7c80b8818b15b4058835d1cde16ec03480c90186256c8bd80bf06de10ec24b834309261b2c33586791256009405386fd0a5202e61e6801f041e14fa05bc56d06ba39bc2a0870300f60cec5fb40b18ada026c38786f7087614dc36c80a7017e03240088443057e0d8c06593830a7e092413d81e8814f01a406480c3125602fc2b695351f7a004470c809b0a6e024e1ab88ec80d302fc064856d0876024c29d80690e1e45ec36786f706ae076c9c191f1014e020c00f8a0f04f60bd413040a78876024c38786f700d245ec06486cf06ae076c8f8856d270602fc05382f504ea0922053c43b01261c3c37b806922f60324367835703b647c429d80bf141d027621d84428127026ca8784990ada030c02f820d017e024c1ab843b0136543c9bb80110b76029c0d0809d0e221b14331890503e210544ab89811649029e29a83570ada0dbc0bb809f084252f41108e18813f38d4476409d86ae10ec0d0860303e2255c67a8c7706462c9204dc0110519024e1ab80bf2a1e162c2a089dd0c7216ec03d80c12a6a3ef470c407b8ada141427e8e190346091ca5e40698ada10ec36c853b0a6e195c387888106a2545c012806900eb54d447640698c72009421d80c112d62fac2f095db0a7d0186030856d0e1e1b3c29d853106ae4e0c6cf806900be543c4b4859701ca05ecabc4069887652141bc82990546283a030c56d0e1e1b3c29890b702d5016e55883211589015ea9a835727f5012e4a88ab2808f32243958c6c80731c1421d8069065100b639a8a9480332f0c1db401791ae3da2009cdef1be1003e282801107e219042a2400b8dca1bca002d4a30f05000e000930918a5000687380050002002c0d8803922aa004c06f859d1f96003c8a78017088e503c0c081cd00061e8a00bc03900263f2c00c801700c2015a00bc00b007245542ce80df005a454c24481b10116001403d84b10f3e4b3a001c0190072004c7e59151000654d42ff4003805a454c1cc8755255a00e48aa80df000640ac00288d1002e355479e400f803200e40098fcb001645542ce802d22a600140078056803345441f980470032453a023c02d22a60e64005803922aa167406f8489000a112400784ad1e7a20ac00b92ad11a100661f9803900263f2c00591550b3a037c0d880050002105408287a3105600640e640398072453c0169153000640ac0238fcb089a1c8c3af805b22a1011e01c9151008e4844a824047800640ac01c914f008e002c0d8802d22a6001402588fb255a1d5403a9293002e3cf202dc02d22a6002c24481b10116019c025876a80af54d479e404b81a2035c7e592111e79005e284800b0aea000c00b8511013900e60169153001612240d8808b000640ac00291fd1e7a00ec06b933880330604070940e8017455c0169153011645440338487007200648aa80130bfe0fd41fd8fcb0136453c8ac8241047e451c88e800b229a24548ad8385016d002e06f802d22a6022c00584a90f8230443e44019a2ae006400094528073455c00c800320560014000804b00b63cf401d80d700ea1d4c3af8039092a169c263844708d602c201cc005000640ac8ab805b1e7a00ec06b80750ea2454401c9079035a024a01cd1570096004c7e58057011a006401c881f22a200b48a9848707320014001902b00b63cf401d80d700ea1d4494383eb0de2019c04580011d76024c0d581ed035e43348a6810728de24f4189915b073a17d401a81d30e7603dc07c934309b1024e0169153090e019c04588588027000c81581890025016e000809f00970064016915322a20e64243914f00b60fac04980b90096035c06e91470d1a24ea025c02d22a645442438399003200e48a780930096019c04580a6817300b48a99151090e0e6400c8039229e024c02580670116455406f80a78ed6026e0d581ad03c9024e8a78019005a454c8a88487000640ac00285990b4e455406f8449001e12b479e88290ebe1c8ca9a8fca80b700e400c802d22a645441cc848710064ab4415804b0b32169c8aa80df089212b2025c815005a454c000804b22aa12542638447126e109a025c815009500e68a8802d22a6000c049902a803345440169153000640ac1f9801900b600e4049c5090a3e4a4c062907880b7000c8158019229e011c1f9802d22a645441cc8487000a16642d3853b22aa037c224800f095a3cf4415841f255a1ff48ac877304560ee200cc3f3005a454c8a88399090e019c001902b000a000420684150826455479e915901be00ec03a802b020a1d4494383eb085624f48a681af1e1600648a24039805a454c8a8848700ce022c002914f0072106c20c8f3d22b2035c9fc92ed08561d4415488588073453c0169153000a455401c841f1e7a37fc3a887f9009724dc3cc4039a29e00b48a991550892037c8a89159007217ec4158829255a))))) (q (q (q (ReplayFast.packedGroup 6 0x23a4647811d875a2294b1d811c82cf02c403d86450c721904298843b0a6e059c5b08b6516ce2d6c0c38b5882cf0d44291807b0a6e02c432286390c8214c436c843b00be45ec2b694d915460ae4120815512d225ac106816506da05a44ad8af702ce0eb4340843282ff05fc5b3407b887606941988d03034a0cc403d41a5816210ec0eb8c15034a302432280d483af063c06a41a5887602c48fc80d50c8214c40538c130a6e30340368c0a81c7020c07181a483a70df46c384030711074608a91f8839b1c5c28341cb8a52115a0e3ceab0e39071635d86c11c7902f605e92e8836f0cd4b288012836b166cb004069951601a45ac8119168506ce9f89359029e29d40cf41ab88d213120cec7311671066e3208e1c832f1ca463f418d8e5238ba0c3c3af017505fe3958b5e8247186c30f84c0820700bc091810303fd03d60b980110032046402780f502fd06160c38627030a28ea0c3c1870416050c71441878c3a1884105818582861c1a0bfc5431be637da0b9c24516522c7c0b6c6270f0505ae0e38aba82cf2bdc2a883ab1985059652183b4821f059c087415f875621d20a6c56b24be19dc9b08a40829715b40e241478586171209ec32102d9003e20f800e80ab06bc02a413b8ad610ba09cc61f077d04c621d89b681231c14048400d8d22003208fc13b050504763118cba821f18a4205410d822a570a085c2c12885041e39484c0820b1be4a7940fb8e6e110207cc0f916ee2e7a07cc61f0c462e82011c023171d03de2208b4481eb14d41ba40ef945e340a070d5c72bfd00b654d872f153a2a3c0778a9901c200b2077c72f031e2a72070c5370a7614c45488a8d0dd22a4a05dc6290175026e6c790cb11490246048809a81bf5184ac383ab103d036e01783ca81ab004451b40cb826622da062c01118dd02de05880b70646015cb0640b780ae00448fc40b180ae016e02d843b17b5029e0088c16812310ec0518a9680b710ec39587351a09015e21d805b05ee016c02b809129d629ea048c05b0122029c576805b08bd029e05386d90ad61d64053870f0d9614dc298805b002202c416180b7150e2be458283d103e607e45dc8b22816f029c008805b00ae02c429b81330e1e1bdc29d85311a0202dc05cc729165502de66b863907ca188c08d90488163016caf340a785c2016ca48409180b602441708b33087600440534091812202dc38786cd0dee14dc29d8531088e016c44b80c50b5226ec05884db164d02c6223863907aa02c426484930aae02e42be80cb07ca1ca416791ca81972bd458f83ab0fd6474a058c43b017a02c2062c05b088e18e444b83d5018a2ca459182cf07ca1fac8e640c5888e12946858b3b0fd6474205ccaff161a2bbc587806d161502de38786cb1105024602d925f05c2016c0488b330122004402d843b014f1ca4901409180ae111c0488057002214dc0998099000e226c3948057002214dc1c1405b8876205c008805b014e14c451b40a780b614c419180a680c3223c5d5405b80220b8402d80610646321c02d82e100c20c8c80d40a78876340c03dc43b1a21018621d82e10cce016e02d8057087614ec29b94f9004a04cc030807b16ae2d8c5ad8b5916860f9408c90490c462d9203dc061087601ec66a809d8e52336203dc43b29f2018403d8cf90e5233ea03dc43b0a76016c01280570a6e04cc030863900d21c3c37086cd07ca41243118cc91a0a134ca30882f107220ec3ce907b1696145c2ba8cdf02be158450d4069822e045460540618a7618e4191805b0a7600940308c5f0e52316a030c14300ae14dc02d853b004a04cca7c843b00c20f941cf815520220fec1fb83ff201a401c8fe8ee880c3050c02b853700b614ec012813308760554804816520cd016e02b809b0a7614dc38786f70d9a1b84008843b00b601844d78c8c80c310ec030832d168630546058c0d07ca045ca7f882f107220ec3ce8a15031a15d427280b680c310ec6038c9319222d5464f8c9b2a7a134c1f2882f107220ec3ce8a150a26145c2ba8c9502be15842ac816f065d016e1918327168a306c60e8c1f184e134ca7f814307ca1d0202bc43b00f6026c298853b0a6e015c40f8011135e133c60d8ab72ca2323202bc07b013614ec04e80bd00ae529c298843b02aa01a403085a70a6e016c45b81d90022029c21d948702f202dc1938bed185502de6068c190afa303a053c43b05b60c8c19694871926327c0bc857d1929016e2cc818100f6026c298853b0e1e1bdc03480610b4e027421d8155017a015ca5380a7016e0b6c02d86230095016e21d805a816f02f4a53843b02aa026c36c80cb016e004454c40b7ab6215b40c085990c4623ac06283e50172444c7bf90b3035a035c05b934b0d0a45ac15291de8197004454940c580222a7a05cc5810afe02dc793927f01ba3d5c14d8297138d02de3478973042654547e240a7887604f405c80a70642004405b40a7ab6222ec55a8aa9014e2ac205cd5b115922af446080a7158902dead88a93153e2a6445a80a787ca27248ee911512aa15fc4b9405780f6026c04e80bd0a76029c02b824c814f01ec04d809d017a14ec14b824900af3ef402b409d80f6026c387806900c21bdc29d80a706c6181c21d809d01d6020c00f822d141d029e21d806900f6026c030870f0dee029c058c0ed01d6110a053c43b0ada) (ReplayFast.packedGroup 6 0x2c4c02d8c6901c2386c0768deb09a6369469a818f1caa043c70082c30372338a087c6f107ca20f428b8143145e338a077ce010fba1e1c41e883709ed03b629b831881c32c4c29680e11c9e00446348deb075e561c0c788351cbe18d472a40e18df2249206fc119069d02ee28d9614815f35ec1f68269224d027622c8e5a81171fb4a114089816252441928011269902068db85f3234d014ea87808b13da02243538e5d0a5238e4a48805b1d36027404080ed00a502761b283711a060b0c22887e52491014ea87808b13da0224353852929b231ac72e8e39292215b4040896f0972014ca6a816f0139022ea6c80250986022a029ce3929220d742b6805303464a040b78e5d18d602766f680ee80a7543c0738dd11c7252440298195015250ec12b8d031d3639743a6809d0bd23a5204ed50f01ce53642a0808b897625a44b7808081133824044811929210226704917b011238e4269950f29b20dcc4ad892b1ba21304af7882f108a017c07685bb130a0dbc13f816f1cba31ac2a640898a523824297826f1cba492c41c87df145e00944f6949100b6537468140878e3211bcabc81a90202088203dc0870f8e01ea043c72f00f7021c03d891714ad021e396807b130e01ec48b40858232004a03dc07b011614ec012810f00f6022c29d8025013a2534044853b004a14c4042835b022e02bc0704085810e021447988b10176246a057c6d9015e29dc06f88ad26fa236206fc087010a0464a1b80df121220e43ce9428822f15ac45440e1810e021448088c9138602ee16e9428813b01ec04585370a7600940438085127202ec46640898a76009429b8087010a022449c88cd013a02ee48181b9247a257204ec53b004a043a044c53b004a2534298853b004a0274044810f11590226298853b004a0274042808900b6046413880bb10721f7cb2080e1021f0d740578c6681c306e447c40bb823250dc29d85310db2037ca3089ef13ea241c4e186730801027604e87970fb21e2405d811b09ea1afc26982e300b6234a05dd5e729fe24fa04ec087010a50a40c8809b822e579a045c09d14a101ee05d807b01360044043810f023a022c466852d0a72234c43a84d70aee4b74424883f24a6063c51c408b823a5614057808b010e03848f79439140614b44f540e18db2021c04580851092212c427883f10421e74086818f1472050407081390a5a240c4cb87851382128c22a40e18116135c2bb80e124a606e44ac4141811614e429989d7037203844ae413993ae0504483411d815e021c0458089282e3efca1b884b074e21cc08e95e7022e23d409c89350efe1dc4a0f8953128e19547fc8a388273022c0438fbf0756564449989470a6618fc49f80e1125904760458087282e212c41088490f1250dc36c80852bda046c45687851192506c475410f8db202144a088d9021e27bc296853313b2266c05781190372258c08e8193138a5494484411d811602140b3410f9282236408789d90372258c19a8909015e2772087d53d10721f7c0dc964112c502ee03d8a1d140a288c0dc801112ce47e405d89f30a5a004c46e8119286d02ee043857d1bda237203dc07b021e237408780110db2047405d84010e56244208ec351015e5424ab885652b0a047439589ea823b021c042811b28521e5c3c484fb28c2047429988d2823b057c464410f802206e436c8087010a016c08780af2a1210042b2811d027214cc0b481c3022e062c3cb87d90f124f2427a86bf05c624cc1d5893482d3022c04288f511fe240408c816789460eac27d95df08a504e609c891111ea241ca9f88f88273021c04281c3022e062c3cb878928c224fc0c98960823b021c04291f912ce48f4485410f80220d44087811d0025043e00881b906a21b64087811d815e55c2087c0851272257405781930802240a05dc011015d02763948a5c81371cac52e407b94ba1cac50e401b8036224a02dc05b064645dc05b805b064603548fc8531064e19143208639013a01ec6148c25183e14dc0368c1c80f702ec02d832301aa47e404d835100f5026e02d832301aa47e429b80b7013a191431c86410c3214c404d8c7518b231343a28c3e8137016c19180d523f214dc04e80b70c8a18e429885af013604746248c39021e28f208ec06d023a30da04dcc5118b6026c62140bb80b60c8c06a91f90a6e02dc04e86450c72190430c85310ee21bfc05d877d18a2104462d40bb8e52317c0ee8c54813b02dc02d832301aa18ec0cb8c7a80f715ac9b6405b816201ec31d805b087633e4673805b00f606941968139013a02c430c843b0a6214dc05d86410c76334c67783a303f20ef45dd4139816210ec31d8c9a817718ec662409d80b6069419880b1013a1e0c31e8830813b02c4322863880b701ec058864500f6016c05d86390a6e14c4058843b0c8202746638cf2813b02c430c843b0b5e027466a8cc90d6a53fa04ec43b013a10ec0368cf0817701ec0b386d9087602ec3c2817e817702c432286390c8210ec0b4852d04ba18e421d81d7027233b46598ccf075a02ea09cc43b0c72075c09c8729197904e621d81390139075e6758cd5027232e20b4c0b10c3210ec0b48ceb19e6332465c85af053905a621d824b0b5e1ca40588619087633b4666829d1979059e03d86d9034a0cb4058843b0a621914320863902ce2d5464e8c991926)) (q (ReplayFast.packedGroup 6 0x8ec2b4949b0072103ca8b41078072041c0a0850f0ad2526c336951682831c1496b8039027e041ca4d856902821774a8b41418222205c0a0818b00ed050601c813f020e526c2b485e12a2d04fe083813f17d60bea09fc37f020d04e66d88ae7028632da083c169293503be01c95a10d15038601c8087154503163af80c480db34cc0b395e10272009409f805b00da041c2dd80e1088e17dc1b7835d028204e40bb917b068615b429881550a6e009403a8077116e0774503948702ca211c1d58d690a1609a45ec40e1820e04e4012806d06ba05040a485310a6e03846588c3b1b4636ac57082c30dea016c0a18e010fc62fa418440e18072041c29b806d0a6204e4012814100ee03844748beb18c633746f18e11161658ac16193870232016c0a180ef29b905260ae8149027e041c03681392c0e1c3c30c816d0efe009403b815f18ca379c72b84f91c9905b61ae81a082bb00e409c8025020e01b40a0852d02aa1e146588db515c236ac2628143061e016c84a414982ce36d20a0c107037234ca09cc0e1020e14ec395958e824319fc3b841178c4601da087c03911d1041e0838b7e81db129403b406d80da03b40ae8abe81bf0ebc03b406d80da01dc087853b01da4c8a036c0ed00da31c439980ed291d01b60878531022e04e429b80df03822df4090965116ba196c1d48b97172601b45ca40df821e14c408b81390a6e0484008805b01da3474b2880df192a21a4ab1865b0752186469880e11a5a1da4697413981da04e469141178242043c29b8117002204cc02d901e82430044076831e821f0504076c10f020e03b2087c1b9021d045e08a811916f903b672e810f0e5203b2087c15f021e041c72e410f8022057c632815f021e14c470b815f161e045c0af965119bd045e0af810f0a6e379a087c10f00ee004408b852d0df2059c8fc8b9119b6004c58482c300b605241d7816c822f048408b80e082db249471f41219c1e1cd470b41178e5600448fc8b9119b62c24161805b18421f543f0924906ca079a087c5390a7614cc090810f01c205b4395811716110486008812082db1cac70741178e56045a0aec737161d048629d91f8820f1c9c07040f58026285c8fc4039807223540fe40b58c3605b2044c5c31c0900e636487151b3e022409080f500721b64120823d1d423ae401e8107016a5242083c0f51d423adc0c080390e261c543888173038e041c0ae417381ea3adc0c080390e261c5408981a3284e057675987330915048607a80890242090475041218dba1b7c09980f50e261c5436c8711024252440e386dd0dbe13a2090c06f01ea00e405a41078e261c5436e86df284e06fa044c6d90dbe022476180390242057405a8235000205cc083878282e700e436c86df01123b0c090815d0db62bec0aa818482bb1b6c36c817282431b6436f80891d8600e43618121016a52440889533132a5272090c6c50d8608d430940b59d6e1c4c38a87111d4202d40b1917f038d041e2f98ebe807300e407ac6df00b61b6c36c8091292102d60ae8eb2807307f401c82b9057a03d405a822f046e3ae47508ec3007a00ac99085ed0a121b1436195331d7e4f044b892d51d8102d607a80390d8a079403b8121018602d4083412183fa1b2438a8d9f132903d601c86c5046a09049f040c5888e1c8a05ac6c50d8602d430b40398db2031469e86d90db600e42978646818b00e436c86db048208f432385090dbe03140488eb91d4200f420c841301e9031601c823d05761b6c36c86470dbe524402d8eb90a5e510436c852f018a07e45f840f59d7e3b040fd8ebc818b1b6429780c480730aac36d86d90dba1c4436f80390f0607d40fe81ff009e006415d80f51246080c17487db10c21f0c13980950242186c2d283a7028a087c96b412183fe00e409042038dbe1b6c36c81ff003200e40fe82bb124607e4090c6d90db63a14027852f024107fe0fa8ec282bb3a840ae8eb683fb1b64a4e41f58db21b7c0444039a9461b6c2e086c503ea1c446be86650c92142430e80391da61fa434d849b1da211f47668ecf073207fc40188150852112c753827903f907fe7668ed1252620141f98c7313523b1a01cc61d1d861b6436f843b0072028c3408b1883fb1b143888435014610ec76141ef83de1a0c33e8e8683d707ac73c41f582221a4c76981f5294507ae0f58e7a83eb044436d86df03ea1a0c33e8e8700723b0a0fac6d914b507be35e8e80820f3a8476083fd1d7d01de08389e9031e36542608d7513d201dc32d89e90a62207c43a85370022130439481ee80ef004403b83bd10d627a426086390e5235d461a83a50a6e0f4c43a81191ad507be6b58e51169906160c28eb283db22e491640af9af602bc1328fd883cb18f49f041e18e562e9a0eec22112ed06465628739162d06360c68e3080ab06bc02a87a50321076e14080e5297a17aa0c9c193108501ee03d891283af01ec93f41a580f61ada032c07b00c9065e03d89e2832b01ec83f419380f61cfa0c8c07b0edd062e8cf8999235105fe32b859482d3028c2e041678e5603820afc72901c10506070872b1a5504e60e08b888113016c044411d80b6524208bd65119b5043e5778cbf16fa06dc6eb40e1802231a40768ce3268239840708d7f0a6614e4b298e1a81db4d047308d65037234d2070ce5f01c21cbc73040e18022) (q (ReplayFast.packedGroup 6 0x4baa02fc0a3146e53c493040178022005c02d95e70a6e015c32086190a76008402f83c315aa037c2ea405f8022005c02d95e700ae19041de805f078501f68239043058a413202fc1f924bd00b60638614802f14ec29b80110042005c49286410d96007c09985b90bee05b4080827a803f00b481d40178a6214ec29b818f002200842cc807d030215b41ae94d90b7601d402f917b0bee06fc51780a502aa09ec33c83d5132a05dc1a1864908fa030c4198017206243cc7ae908f02ca281c0d687bd03ad005e00880d1026a521c503801f006e182c00080eb1e9a005c7988edf04d24aa2075c2bf01cf43d4aa4909081a33bc415f903280fb14ec29b801100420dec099802d207601f481880bf206e169c81c83bd203e40cc24681b100ce0afc7789291048208fc003902d251e409a05fc2c5206501f629b80110266008429d802d20760f542b59033017e40dc15a8ef10482025c207807c817f14ec29b805d00420044099853106f616642d391fd0f9e40e480f8ef1000e03440d88d6f145e0774a62402d805a40c481982af05823bc481b80eb012d00b6154903280430b8c00882d3022638642dd856d005a16ac07381e5004211b42988e35145e06cc12f4021945e044c70c856d005a16ac07385bb03ca11b40548021003a007cab68e35093e0d740d182e328de45ec1a0825f116e063c29d853f02f61864320870d053604742d683c3018e173c4318811106e01dc4538aab0ffd00b65178011022615b41ae81a30b76386417193f103ca00b412e81871c6a169c0ad80bf0a5e07b408c92ea83db27b4076822a817f044c2b681e5005a09742dd8e19030e169c17185411c6a0044089835d03460a9c05f94bd0842190c31e80a3000a4bac08c824513da09440f641878226079401685bb030e0482016c0110b76386429d853100be17dc05285a72a6a0a0405494bd00590b8e29b81130a6a0b8c29b85290ad238641ae95350346509c12f42e384ba0b8c08a85370f610b8e0088be6842b08541e042e1a12a055c87c42dda362152486a4035806a0b5c080825e848f091c0b842db8e5a080a16ac12729c61692168c56902d10b3e15a91b2859b1c6c19e8296859715ac519407987e601e2164c3f325e908761f9821c80ef102403b42c787c601da162c3f500ed0b061fd8076857f0fe403b42b587fa01da159c40300ed01c603880768563101c03b42af87fe01da154c3f700ed0a962028076854312a403b429f87ca01da14ec62900ed0a6e2a384ec80db156403642978aba01b2148c42d00d90a3e21c806c851b162403642838b0e01b20bec17d00d905ee0bd806c84ff13ac036427d8ace01b2123c56300d9066e2b0806c8207066c12340db81b6040a04ec39b0139012e21d804a84f716ec1b7420786ae081a08fc473023d08363cd80768187030c106404b80b6012a13cc41f0e85031e2e480c684eb00bc4a2815304bd09c639c844084df1ce4101420785b2081a133c6a700d9028e0518a1884cb028c33342618146248a029c0a300a5097e051860884bb028ca4841c581460712011c0a300450186051806084b3028c38542578146263a129c0a30b1909460519602828b028c0a241998146066208fc0a3023d093605186a28497028c4874249814638e2123c0a31c4909160518c5c845f028c6d4422b8146311210fc0a31ba1087605186328427028c602421181463a6a107c0a31ba9082e0518d0683e3028c64541eb8146340a090c0a303e22fac50c4091814633fc4268d02811314d4051801102420aec0f7808925ae07ac50c81f90122524408c85d3024e01dc3ed87dd14b6218441b94db2a7a1a7c32541eb814607aca4841ef814630045ff867f180907ae05186a30cf6183c2da86370112004409081ef278207aa0f7c0a32ca2199a0f5c0a3125104860518c8b024227b20bcc20d0d31028e051949a827f05e4036411b83de07aa088c4dd00d9041e168811c8147028c0888a2f020d044652680a38a1e1c9c05181110dce0b84382872f293a28bc09f8d0517aa07cc3df40a39622028c37382e10e0a19b4397949d041605a4517811b0ac23414701806c84171c14397949d0e122eb2051c0a30b81037639b8e2a80ab037402a41e98ad605a20f1c4e300d9074e470806c830f0d742b981fa82e3155c03640a3a9362bec05140e1a46a01b2052c0770e321c5c29b94d901c245ec02f8075014a0a644ad412b8c5a2e6a092c3ab00ed029629b80a52a1e00440998124818346748cc854921a1029609580a5018104ae9bb843b0f3502962988537030e1e6c1b680a507ce0044092c2d30255029621d86410c7605c405281e305fe182c09241878a6214dc3cd80a506da10ec320863b02e2078c17f823723e2049402f860b06ae07a20b8cab515522ac45578aa7030e2aca03ed53500fa05c423d40fb81f609da093c1f905d103ee07d95e681f303e403b402d8a7601dc00e8151024e1e6c0e9812b05be00b2104cb8b16b6051c59e42039a4e1ca4694403980722f1a0ffc03905c907f601c82d483f700e49aa41f5807233820f2c0391545071e01c8602837f00e43d541a180720a3a0c5c0391b75061601c8c5682e700e4a9241698072545a0b3c03924b1057e01c871c823b00e436b4091812204720aec0390f0905260fc83d2828345fc0a884e10a0d041e2878107027e) (ReplayFast.packedGroup 6 0x8040458101069902be00c83bd0e1e1b2c366818f2ac6005c29c80250716077c38c85070bc625142e3853e8107056c05680ae802f006429b815d002d00d610680d501cd005e00c80830ae200d400b870f0d9a141c094835d0a720e444d1820d003214dc00b81cb06ba15c43878e6f006a1b342838129072251aca6a817b126e14e44d1802500b602b408e40afa39e479c1528f868107006429c85370181005e00c89dd0e1a00d42b8835d030214e4012853703960dec2fb8925023e54d413c8241047e08e40418a2f09be02ec08882310f5a05741a184c5126e0a2c33c8649002e016c056812d23023fec3dc918e802f00641458537039624dc31d853906f602bc0008127002e05140b385f9029201ac8ce4167a12246948c281a5234d052649b82c50bf201ac8d84145a34246d416291aa824f26c49e1411f803214e429b811f0183057426240898112030208fc0190a7200d408f820c8243481c106411f803215c429b81cb023e04441338595093205ec14b40e781ce3ddc7c382c51efd039e07382b3056a472a08fc0190a6e14e4012805b039602b449b803502ba0476262812d1f0e039e8e782bf23b100d600c857106ba00d49c140d580b602b201ac0190ae20d7401a95630a0a14e4012870f29f21b3c2fb809701aa47c40738964818701840618f5e81cf0a8c063869481ab006429c80350bee15c41ae8505004a031c50740c380c246a415891a4806b006431d870d0ae20d7428284fd0a7200942fb8a2f012e030c01a80c78352021c4ed40c3803215c41ae85050bb618ec38684fd01de0a241b59419034e0d040ff4035806a354a046c0190a72004402d8f03011a423c15f9090811b004402d8f030032141429c801100b602340d5815a816b00443388133203d02b60568c83163902b62be80ac80e30abc03880e68113219415f8088815b15e458040ab8e522fca054c63b003102969e382e68147493c12a4099926e46c2048c111048d023e1508077853e045c03b408d856a0f148194089a34e434c2a491a280d706342be8a7880c3018415782c11ec501861678f6680bf017c7ae82b5232d017e16282b31ebd014e0689030809f07342f5403582ce090a011d19b1ec60afc8d2402182320b5200cd2d7000a527200bc49b0879003616e91ac801702b42fb80a8800b1e540088017146e005c002801104ba016c010800d058653743ea87e105f2002c00b801104ba016c00c8729144a26542c5849d049205540a192490e42426a00cc00b0572004400b825d00b628841088931132a162c24e815503321a92006c51504c9002e0068529002e4bac005801704b2008400b825d000a003400885150a5e006441c87df00b628dc01094dd00d6082a00cc12509f50036008801704ba016c0108351145e07141c58365001a07c4105819905864b22006c01900160ae415e82bb0022005c12e805b0042003429a892b0b56543c0cd80ab0266018481c857d0045006600b801129b20062006ca2f02aa005c0058005057a004412e805b001a15a42d584c9092e4a940ec871f0d39003600b8540801715ac15d801700160e1c0fd81210ad6002c1c381fb000a0ae415e82bb0022005c12e805b006a153c00c896912b60b2c0bc800d039e126495282750d3a097c64b81ef01220224ae286890b8e047c4e7401984ba016c0478018806b14540024019811a092c00d896c801b0ae44ca858b0595002e2b582b9002e28b44ad85ab000a005c5168995001a15ac15c82bd057624c42c5849d051a12641148155254a45ec238871910aa5334017801d0062325c01a40058576005c00281e924c2005c12c82bb009e1864002801903b6005c008825d00b6017c0f2806101321ec2002c017000a28bc005825d009e004402d801900be19cc3368a5b0b66014c51b8005145e002c05180050cda296c2d9824d0ce61c5c01094dd05861f6c3ea874710e613443268423014a05c426a8593045d029633680a480a7004400b825d00b600844f692eb03d6537416196510faa1d1c124805309aa0a0a02fc02b000a004401085690a6a045c4f682110dd605a4336867314b6093410f85b3145e07aca6e82c30fb61f543a3887309a219342c9842302e20a344ca404f8032005c15c804f0ad2017c05a824d0cda05a205ac01704ba0b44008805b2376190c12085db012b3da48d082bf2355017e90087e90b55013e00c8017000a0ae4008825d00b600840278709145e16dc09991f12076000432182411de240cc15a85f9206e1fa481e404f802e09343498019009e004412e805b00be0254052c00514b616cc126802106a228bc2a7800b04b20994a6e82c30fb61f543a388730c9a164c211819b05060a3412b808f1329028e394820a812b0aac00880170042221c1a8854f00a61ca4359820f093e03b4a8786430266414a029c2bb002e498415e801100a6087c3d880ab0132018202fc7d700be01ae010872929ba28bc0f5405f80425374517820a809f005c06a4019802e001415d82ab0022097402d80a3003228dc15d8011002e097402d802100be013c3ed812724c1013e43094630e52094a00cc22701460014010804f014a098400c806b016a07e409382d5028a1f6c1d384bd0f8621cc1398095099a11cc43c8a5a814b008451b80a324c207e4ae0812680bf084c0a48210809f028c027805f01be)))) (q (q (ReplayFast.packedGroup 6 0x9c03e8019000a005cb0486410ca6005c00292d90032004400b8003000a009c13b96090c32021406f84fb106a2184a888305008e0ef45434047802e0044001802704ee13ec41c87df008e1e740428a2f00b60434610892102de2ef40858cfc808f009c0028a2f000602140088b1b00b604aa013c729003200f400280172c12190400180111136011c0138652808f001401a87351cd900f600b800525b100de896912b057e3cc2013c0df1879006e37586ed03190056051893704fa05ec1a486d5052d003632280188017190400c400981be2a0a001c35d07220024046828100060d740088017125d000e00c835d072200240018017047a5822004c35d07220aec00c8003011a0d741c88017001238d40748fbd27f60904b0440098032002c001808d000a13140c08011002e582432083d5001204d407f820d00b604b401680151eea00f489d400b8032000c0468005098a06040088017006e582432083d5001200349ac800b002b005c1ea8005098a0dec096802d1eea442424590a8801b00640018017011a19041ea8005098a10ec1064009898a0044004800b80b60832004c4c5010a005c096802d2336410416f913a80070064046835d072254042dd864513e2000c71a828102c2002a001c019020a14ec32285bb013e02341ae85f72a1609f449b950d29e61b2c4f881552a020e2c1c8829905560214008819f0226011c116800300b602dc05880ad0586002429f81f3011e005412780a524bd002611d845b00121cac59381f91511002688f830120ed000e00c809f033e041429d85bb011a0d742fb950b04fa24dc4f8815507220e2c0c0837b0012000c04880ad0019000e00c89f105325404023822d0002041429d8645126e000c00d806b004e0f242f99550804f127c20a823b1f92009c8959073089e36b200dc1d9001b08ec8984003926e0034001806b03b2106c8d8400d8fd258640064009803227c41ae838b07220a64a80809f033e011c1168001020a14ec32285bb011a17dca85827d126e5434a7986cb02aa06040428011002e07cc29f85e508361054a1280f1001246c48d291b30be601aa004c001126e0024b0c8003031a01ac44591b70d42006a004c937136203f409c8081001216744ba81f9179d00267e190c3001243da04fc35d07220aec00c835d07160d0c0bb801700224f44a80853b011a0e4414c80a10b6e029c38b809f0c8a53cc4ca86cb015619ac3f484210442031a055c71706ba004424984370842296406340a78032199436594f2812324dc0568f6521f6425c06b82c92586206a047c01100b602dc0569173066d0236002815c8117246416f866e810b004400291f881073bc415a903280b344bc95a9186808f004400b84be804b02148fc401b8be254dc473821c802f006400d8501002e0094023950708de5422023c019004a006c280835b27060a141c84025877a009201ac18f0031009600c801b004a140429c853703565422012c035008e28bc5438019002e14e4012853703962ef45f08bef17660cd45a04047806a28bc00c8537110a006400d85050a72009429b81cb00b602ac1508155010500d600c81b90032063c00d8505002e14e40128537006a016c02c8641003e011c8fc8115173a0a848d9811703c1011e023811500fb1c945ce4059803200d429c802500b6072c00d818f074e005c29b80590c3201f4045808d014e31ec62d829f02860554848408d811a33cc5d083351c5502360da94f1022a2d92045d1f919d606d4732408385c240da03ec019006a01643868539004a016c0e5801b031e140428284fd074e005c29b807d173a0a848d280ef225e2cfc14f8209169101f630c805b23f2045481b903329e20a841dd810280b3006429c802500b6063c00d8505074e005c29b801f00b2074407c8b9d054246ca02cc05b00b203e45d08b65036a2d3a02cc115008d00d600c8035031e14dc68c80190a6e14e400d83a7004a579c1e7850109fa013c0e586e305de20343948b071656023c58e404f809e2c8c0918b28809f0a743774035803214e400b81cb0036063c2828537025a0bf401a862b053e226201ad0451fe60624888401b86a2013c00d82410721006e00c85390a6e072c00d8035098a15bc0a088b7003214dc03e40358032006c0e98539004a14dc0e58034803728bc0f38019009e0ef400b863b0a7200944a286410b8e0164add82b9057a08dc0e593a10a0613fc00d853702d225a4041808b00b602340488297240e0d0c239812d015e030415f80bb216103061ed82ed1fdd02ee1889168815f11cc772826d1ea63cdc1348a80811b0a3c14886788117083409089850121020e00c804f0c76005c29c8025128a0ef432085c700b2140c0b4838705720af40e593a10a6e24dc01a84c5130a4db406d807d00b605940468083299a2192041c2bf2a9d01f625b960c806b24dc01a40598c9e0e3a027c019009e103ca609508809f006438786cd031e558c00b8539004a14dc0e582bd00b254d44d1815504763ef414a804f03a6131449b807d00b6007c17091f9022a03e45ce91b70b3a43f203ec937098a04b4056807d22323fec8d88a632285016600c870f0d9a558c29c85370396055402c81d311fa22dc49b84c5025a020a02cc019015e0e1c15c870f0d9e558c1de834b031e005c29c8025050e251429f85c700b2) (ReplayFast.packedGroup 6 0x112004c0112bce01ac01e803b028e002200cc0c90126002c00a85a7002e00f40c0806b0b32004408984bf004600ec00c81d9006600e418a8037009203ac7af8f030a22013406f8ddf0e520d7a026c0dd00b100ce035803d0d2600cc34e401980d6004425f803d2bce00b40d08019062a00dc0fc83c28077005c01e8165211e465c8ce851111221ffa011c06b002e00f4008803a802b01ac00b803d0022003ca87820d002a016c02695e7000a008c06f91bd056a3daa01dc05b0096031caf380050046134c06f85b115620c8401d404d80b6012c05880ed021e2bb402683671549024e01e95350ada01ac0088092819301ac00b803d0ab5030e01e80c280c30324340867f0e6e0182064cdcb1ba61a0c6e340458e520112028c051037a11da04bd197012e3d7a048d59b0121031e02c80c70e5233641908c5e818f016466a832118b5031602d804b2bce0a8403f40638e6e018a060cbf50342370a05dc0df024a0152001c00301ed00660a680188097000c02540b5931a0062058c0030d7102beab18018815b000c1a940ab8006195a053c0030abd029600184408147196c00c40a18752006204fc0032909026600189888123000c6a6408f8006290203fc003026101e6acf801880eb14cc00c40738df60062036c6f90031018e0018b6e80c3000c6a340598006080a02ac0031a2d01360018ab8808b000c5644043800630aa01dc003158900d60018aa0805f1c3c00c402b8006351200ac00306ae195ca42856d1296005410383411a350056001865706ae2272007c00300220054025873700060054008804b001e28c2011c003087658845614015803200ac00a91b1004614ec299804502f614e401a402b803200548d880230a7614cc322804501c200d413e874f00d9005600c90f9002a008c29d85330b29005600c802313e2000c00c8023002a01fc29d85330c8a01148d9802b001e195c8c988a3005e00ec86a817b16ea34fc8d8849d234a46d42f782f10b7e1eea01dc0030032008c0078657232600ec81b853302aa42540798063035e11f400a853b008a05d40c1879100aa0c0c8c38235000100ee00c80030046005403f853b0a66191402291b3005600440218657005e04bc09a827d02f6044401d8266805f0324017803102fa09fc16c894f05ae036414782cc808727c400c403b89320a5a00ac019004627c400c8003004614ec29985390022003caf3803b02fe464c00a813321f240dc5ba806906ce110200ad5d506ae005201dc0190046191421091a50a7614cc02285391ec6003c00891b1006a04fc1108153206e425401d81bb0a22056403c40358032000c008800f2bce008c29d8533026643e481b887702d62dd42bd8a168067046c06f825a804700d4008802300b215b48d2803300c20d5c03a4033803200d401180592a1e01340c0859921f2010c81b800f0022190402e803307aa4b9c2239465212a52e40d6912f1112277c7f38b991ec5013600c803500b24694021800f233608341549535236612140264059806a010c81b800f0022000c07d40238046000c0219037002200d407a800f04e2579a011c019006a010c01180592a6a5824320821480b3006401190f9006a010c81b800f1ec601647f396090032035c01d864100e60f54062875280b3006401180352c120064320803507aa11bc0b94023806a010c8cd80230032003ca9a84852c120136320802c806b00640018035234a14dc007804d053e0642026c0030396003c1378b00808b003c0568098808700448d28067008600941069535011a08fc1208fe7047243e484a912f230e00040d6821b058e0e149474025844200943444043802246cc03082a9009a466c28282210cba04cc08085730085009600c870d0bae0612007c01100b643e4012801100b6003c7b1816314a640dc09b820c804b0064322801100b6003c7b1842121f2058c5298137206d003e00c8003001e14ec515400f8032004402d802505c240dc026800f0a6e509409981010ada010e1ab80e2801f004402d802505c240dc02689a3230e54d47f38fbd019a003c84a853d0a0a466c0228043047208fc000912f234a075410d9303072a0b1c0ca82188087004402d802505c240dc007853d0a0a466c8d982a92349003e00c81cb0a6214ccb0480190022016c01282e1206e013429989a3230e54d47f38fbd019a072ca1280f10a6242540318239047e003c000912f233646940ea821b00860e5416381950325009600c801100b643e40469037011e072c37c85310a660094a9a81c303923f9c387823f04820162047c0190006004402d808d206e43e404780910a7600940e48d1d023227f2048c08f0022016c0469037284e54d40cf82d2811f006429b87e702a9023607f9425039645fa042d0f51e420afc8794081800628aa03ec003149101ae29b8018808f000c16d403d8a760062013c1c1022a407a00bc5310031004e00182770169001668e80038032021401e80050232009c32280030022005c099805b2076004c01a86ad0d3e1aac816903d206e0ae43f4400580260014b028735002700640138105145e00140018085002e011c0098af91bb6332419a8b82808f011c0028d18808f28bc00284310032011c0138017010a041400281b71a49011e00c80030022009c02d8085023204145178b6524662e32013c0050006)) (q (ReplayFast.packedGroup 6 0x20401e8017000601ac05786190142028c002801d002a006c0998447087600340008233046e40b4813801f000e0094029808304d6227c007802708d2002a00dc89b0e9629cc1cf82770036037c015401f800600f421d8053010611ac0074001802a00340088081000601ac099801d002e01cc11180a3014200f421d80010b3e090c0728ecb003d0006001843b000200540068011010201ac099802100620b4c81e403180220204001806b0266028c0508017007a10ec17c874b00a6001c778902700ba033c9e581510195008600a800d00220204001806b0266007400b80730446028c050803d08764f3c00fc0530e9600ba006c0110102000c0358133003a0284057803d087654d4120823f0472000400689270e96210200ac003010202bc00f8239002a008446d8078804300f4a9a801700220234a13819e803f0204002803d003e037c0e38020805f000c21d809480430e9c00180810146028401e843b0d26046c04a401f803e1ca4010402b941a16bc42d88670bfa1cdc14f80588043000c05080050146004403e84470042043c0604021800602bc30c843b0056046401094f11cf500ae0878b228043000c21d8021014d007e00e80050006028c050843b0022007c7488b351d0e300c0108c88803f000c050801f038e1a4a013c0810006028401780a3002e009c5fe8be50b7a2fe2013c0030102028c05080af0c32005c01e843b29e238b473f8027005500be0408017007a000c21d8011008631fc5da8c5f004f0ab414f9184803f000c21d80050102028c0508017007a00440e3801f23421a248d5903d0ffe046439b8042803f000c05180a1021e046a00ec0270342020400180a1004e00e4349801d000a028c0578619002e00f4014801f023618944318837005e4f8c10b402f9b92374c33e8dce804f007400280030102028c035803d08760044099889b004e0f54016d0310053037c102402780060204035801d0022226c0998005002e01cc11180a3014202bc01e843b088e15ac33b8025206640c43ff805d004e3bc4041800f0b4e1f3c05a9039116e001c81a9427073225b41c69016803b098c040806b002200740118677056e002e04080050006008c01e80170ad6009403580a3088e00440998073044602bc21d90312066017403380271de2020c00785a70f9e002c81c901f1ade001c24681b124f5009e8fe8050804b0044001806b0266028c057803d0876037c53980d12a6a090411f8239001a0002011c0110102000c0358133000a028c01e843b004600b406f812501762de40138c3e8047020401e8003014601ac1ea8011026610ec15b9030803b00140018081014602840578619002e00f401c8693003a037c00f81a100c2008c2d786830d021cf47194023831a134c048401f800601ac01e843b234206841ea401d8102000c05080390d260014051806b002e00f421d811b03420f548d081251b8236bc14f91aa800b020403580048033000c21d803d002e02bc2cc8011004a08348bf85a701d600ea004c003002202bc01e843b2a6a090411f823900020024046800c802b000c0fe851b0f510036001843b05f240b43e98006801701bc001843b0f7a035c23580848013000c03988db0f52041a001c01f0016000c00c93f10a3e01d400b81cb001202a40a78029003a00c4084805d001a02f4262801503ea48dc0f180890cc2472416b401580220064025801700b6579c39a807e801b004400780c50419002e00c806d001600ba004c00302aa005400193f1002202340de800d02aa005c0cf80090046003c06282a112da018a011d0df003a053a00fc01500330554001401580da00ba009c0772c762832004c0110396012c009400381020324004806b0022000c1698014800701ac00880090032226c001801f2bce1cb4052401f802201ac00480ca800701ac00880090032226c0018017007a007c004806b007a1664848953500de46447f1809f0082025c87a8157031206b453581250525007e1cf829f008d0066001801100d60024099803d205e007c80280ab2066407c0d680192a6a08fc1208239000e409c816800101a64de40ea807b20790066008806b001204cc80f8017007a40cc802808300a63bc445b800f01ae579c3ff85a70f9e40e46b7851100b22aa4032813c800700440358009000604cc01e8015002e007c80280191de240cc0298083001e169c3e79039116e407c3de8511091a579c3ff80591552065c09e4019aa6a001c11f82410472409c81680b3000100562cc80b70016008a001c89b00d20d9c052800301360012004c03d00d6002400a800b07aa00442b680870315005604780930012015c06185a7007a005c0c0806b0b32004445b81dd07920274080813f00e22192004c0c9007a024c2b6818100d600440048057005e083436580150066006445b84bf062a14fa019d38f0bce178cab687191bd1006601e8057041a169c2cc803b009e3d9c01f80ea802b00f410685a700d6052c01c81a1007600cc01640098016032400b803d012615b40358011002a169c00c88b72bce00241b181a102be06a401682890076022c06340098126006445b800b0786024c00c88b70192002c00a85a7006e002439b8034806f01ac01e801100962be406f803a8013024c00c88b7019202e40088093003222dcaf380c9001600542d380090642) (q (ReplayFast.packedGroup 3 0x10ec008800929e2017c61c8c410026310a005c0070102000c050803d002e01ac00680a300020f5400e843b1b8a37046d780551b862f44340829f055a002401780ad2309001e00180810146004400b807304460074006800b062a001c0c08001007a01ac1ea8005014210ec092912b00fa026400481f700323d72006c0050022023c08c807c8017020401e8003014601ac00083d5000a028421d903101be04944bc8029017e370c340800f033a40f2003c081007a000c051806b00020f5400280a1015e186400b843b002204cc011801b0059000600e808100060284039801500021a4c09d93790d3608944f040018022) (ReplayFast.packedGroup 1 0x3010201ac00b803d087602840518005003a00041ea800d000e002c06f919700120d1c5e94009807a000c051806b07aa02840578619002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35910 : (runProg 6 (evenMask 217) (s35910,get4 s35910 0) p35910).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h23 h64 h76 h79 h80 h84 h92 h93 h99 h108 h120 h127
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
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
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35910 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R Z7038 u80 80),(R u1 Z3 1)⟩,⟨(R u84 Z894 84),(R Z4618 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1830,(R Z5310 u120 120),Z1830,Z1830⟩,⟨Z2640,(R Z5782 u127 127),Z2640,Z2640⟩⟩,⟨⟨(R u84 Z186 84),Z3822,Z7225,(R u84 Z186 84)⟩,⟨Z1114,(R Z4773 u76 76),Z1114,Z1114⟩,⟨(R u7 Z1984 7),(R Z5412 u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2830,(R Z5857 u120 120),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z418 65),Z4079,(R Z7456 u80 80),(R u65 Z418 65)⟩,⟨Z1349,(R Z4869 u76 76),Z1349,Z1349⟩,⟨(R u108 Z2173 108),(R Z5505 u127 127),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u121 Z3060 121),Z6752,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z652,Z4434,Z7679,Z652⟩,⟨Z1614,Z5016,Z1614,Z1614⟩,⟨Z2420,Z5687,Z2420,Z2420⟩,⟨Z3427,(R Z6867 u99 99),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3675,(R Z7074 u80 80),(R u65 Z23 65)⟩,⟨(R u84 Z944 84),(R Z4670 u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1867 u99 99),Z5344,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2671,Z5798,Z2671,Z2671⟩⟩,⟨⟨Z288,Z3868,Z7263,Z288⟩,⟨(R u71 Z1171 71),(R Z4800 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2038,Z5443,Z2038,Z2038⟩,⟨Z2884,(R Z5990 u92 92),Z2884,Z2884⟩⟩,⟨⟨Z472,Z4239,(R Z7502 u92 92),Z472⟩,⟨Z1395,(R Z4890 u76 76),Z1395,Z1395⟩,⟨(R u108 Z2225 108),(R Z5616 u127 127),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u64 Z3220 64),(R (R Z6783 u80 80) u92 92),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z700 u80 80),Z4487,(R Z7747 u92 92),(R Z700 u80 80)⟩,⟨(R u65 Z1703 65),(R Z5044 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u64 Z2474 64),Z5708,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3470,(R Z6894 u99 99),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3721,Z7147,(R u1 Z40 1)⟩,⟨(R u84 Z1015 84),(R Z4707 u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1921,Z5368,Z1921,Z1921⟩,⟨(R u84 Z2707 84),Z5818,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z325 71),(R Z3999 u76 76),(R Z7294 u80 80),(R u71 Z325 71)⟩,⟨Z1235,(R Z4831 u76 76),Z1235,Z1235⟩,⟨Z2071,Z5466,Z2071,Z2071⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6550 u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z500,Z4283,Z7556,Z500⟩,⟨(R u93 Z1485 93),(R Z4934 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 (R Z2292 u76 76) 108),Z5639,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3322,Z6810,Z3322,Z3322⟩⟩,⟨⟨Z770,Z4515,Z7774,Z770⟩,⟨Z1741,Z5235,Z1741,Z1741⟩,⟨(R u121 Z2548 121),Z5738,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3530,Z6931,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3780,(R (R Z7192 u80 80) u92 92),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1072,(R Z4734 u76 76),Z1072,Z1072⟩,⟨Z1957,Z5390,Z1957,Z1957⟩,⟨Z2764,(R Z5837 u127 127),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z344 7),(R Z4026 u76 76),(R Z7381 u99 99),(R u7 Z344 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z4851 u76 76),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2119 121),Z5486,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3018,Z6723,Z3018,Z3018⟩⟩,⟨⟨Z554,Z4335,(R Z7605 u99 99),Z554⟩,⟨(R u126 Z1545 126),Z4960,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2377 126),Z5661,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3375,(R Z6842 u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z843 65),Z4575,Z7834,(R u65 Z843 65)⟩,⟨Z1770,(R Z5282 u120 120),Z1770,Z1770⟩,⟨Z2605,Z5761,Z2605,Z2605⟩,⟨Z3572,(R Z6993 u92 92),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3649,(R Z7046 u99 99),(R u1 Z7 1)⟩,⟨(R u84 Z903 84),(R Z4640 u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1839 u44 44),Z5315,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2652,(R Z5786 u120 120),Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3830,Z7239,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1121,(R (R Z4783 u76 76) u127 127),Z1121,Z1121⟩,⟨(R u7 Z1992 7),(R (R Z5416 u120 120) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2847 u23 23),(R Z5862 u127 127),(R Z2847 u23 23),(R Z2847 u23 23)⟩⟩,⟨⟨(R u65 Z427 65),Z4091,(R Z7463 u80 80),(R u65 Z427 65)⟩,⟨Z1364,(R Z4876 u76 76),Z1364,Z1364⟩,⟨Z2189,Z5588,Z2189,Z2189⟩,⟨(R u64 Z3089 64),(R Z6757 u99 99),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z663,Z4462,(R Z7696 u92 92),Z663⟩,⟨(R (R Z1654 u92 92) u128 128),Z5021,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨Z2429,(R Z5695 u120 120),Z2429,Z2429⟩,⟨Z3437,Z6876,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3690,Z7092,(R u65 Z28 65)⟩,⟨(R u84 Z952 84),(R Z4683 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1894,(R Z5349 u120 120),Z1894,Z1894⟩,⟨Z2678,Z5802,Z2678,Z2678⟩⟩,⟨⟨Z296,Z3927,Z7267,Z296⟩,⟨Z1177,(R Z4804 u76 76),Z1177,Z1177⟩,⟨Z2047,(R Z5451 u120 120),Z2047,Z2047⟩,⟨Z2888,Z6126,Z2888,Z2888⟩⟩,⟨⟨Z484,(R Z4251 u127 127),Z7521,Z484⟩,⟨Z1401,(R (R Z4895 u76 76) u120 120),Z1401,Z1401⟩,⟨(R u108 Z2269 108),(R Z5624 u127 127),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6788 u80 80),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R Z704 u80 80),Z4494,(R (R Z7752 u92 92) u99 99),(R Z704 u80 80)⟩,⟨Z1720,(R Z5051 u120 120),Z1720,Z1720⟩,⟨(R u108 Z2491 108),Z5715,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3489,Z6899,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3737,(R Z7156 u99 99),(R u1 Z45 1)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4715,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1925,Z5373,Z1925,Z1925⟩,⟨Z2719,Z5823,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z332 71),(R Z4007 u76 76),(R Z7313 u99 99),(R u71 Z332 71)⟩,⟨(R u121 Z1265 121),(R (R Z4837 u76 76) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2079 u120 120),(R Z5470 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2953 121),(R Z6634 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z518,Z4294,Z7579,Z518⟩,⟨(R (R u93 Z1496 93) u125 125),Z4943,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2310,(R Z5644 u120 120),Z2310,Z2310⟩,⟨Z3328,Z6815,Z3328,Z3328⟩⟩,⟨⟨Z777,Z4532,(R Z7798 u99 99),Z777⟩,⟨Z1752,Z5247,Z1752,Z1752⟩,⟨Z2560,(R Z5746 u127 127),Z2560,Z2560⟩,⟨Z3545,(R Z6949 u92 92),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3786,(R Z7196 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R Z4739 u76 76),Z1082,Z1082⟩,⟨Z1962,(R Z5396 u127 127),Z1962,Z1962⟩,⟨(R Z2770 u125 125),(R Z5842 u127 127),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4038 u76 76) u120 120),(R Z7414 u80 80),(R u71 Z366 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z4856 u76 76) u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z5490,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3022 57),Z6731,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z563,Z4346,(R Z7613 u99 99),Z563⟩,⟨Z1563,Z4979,Z1563,Z1563⟩,⟨(R u126 Z2386 126),Z5670,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3382,(R Z6847 u92 92),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z851 65),(R Z4586 u127 127),Z7852,(R u65 Z851 65)⟩,⟨Z1787,Z5290,Z1787,Z1787⟩,⟨Z2611,Z5766,Z2611,Z2611⟩,⟨Z3583,(R Z7000 u92 92),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3658,Z7051,(R u1 Z15 1)⟩,⟨Z910,Z4654,Z910,Z910⟩,⟨Z1857,Z5320,Z1857,Z1857⟩,⟨(R Z2662 u99 99),Z5790,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3840,(R (R Z7250 u92 92) u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1127,(R Z4789 u76 76),Z1127,Z1127⟩,⟨(R u7 Z1997 7),Z5433,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2863,(R (R Z5867 u120 120) u127 127),Z2863,Z2863⟩⟩,⟨⟨Z436,(R Z4119 u127 127),(R (R Z7469 u80 80) u99 99),Z436⟩,⟨Z1385,(R Z4881 u76 76),Z1385,Z1385⟩,⟨Z2207,Z5593,Z2207,Z2207⟩,⟨(R u126 Z3204 126),Z6762,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4470,(R (R Z7734 u92 92) u99 99),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),Z5029,(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z1658 u80 80) u92 92) u128 128)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5699 u120 120),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3445,(R Z6886 u80 80),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R Z7129 u92 92),(R u65 Z32 65)⟩,⟨(R u84 Z999 84),(R Z4691 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1902,(R Z5360 u120 120),Z1902,Z1902⟩,⟨(R Z2690 u20 20),(R Z5810 u127 127),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u7 Z304 7),(R Z3983 u76 76),(R Z7273 u99 99),(R u7 Z304 7)⟩,⟨(R (R Z1205 u20 20) u23 23),(R Z4808 u76 76),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨Z2054,Z5456,Z2054,Z2054⟩,⟨(R u64 Z2898 64),(R Z6174 u80 80),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R Z488 u76 76),Z4266,(R Z7528 u92 92),(R Z488 u76 76)⟩,⟨Z1410,(R (R Z4900 u76 76) u127 127),Z1410,Z1410⟩,⟨(R u108 Z2274 108),(R Z5629 u120 120),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6796 u92 92),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4502 u120 120),(R Z7760 u92 92),(R u7 Z714 7)⟩,⟨Z1729,Z5198,Z1729,Z1729⟩,⟨(R u57 Z2512 57),Z5720,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3501,Z6909,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3750,Z7170,(R u65 Z65 65)⟩,⟨(R (R Z1044 u23 23) u29 29),(R Z4723 u120 120),(R (R Z1044 u23 23) u29 29),(R (R Z1044 u23 23) u29 29)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5379 u120 120),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5828,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4014 u76 76),(R Z7354 u92 92),(R u7 Z336 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z4842 u76 76),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2083,Z5475,Z2083,Z2083⟩,⟨(R u121 Z2961 121),Z6682,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4308,(R (R Z7590 u92 92) u99 99),(R (R Z541 u76 76) u79 79)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z4950,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5650 u120 120),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3351,Z6823,Z3351,Z3351⟩⟩,⟨⟨Z783,(R Z4544 u120 120),Z7810,Z783⟩,⟨Z1756,Z5262,Z1756,Z1756⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5750 u120 120),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3550,(R Z6975 u99 99),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z156,Z3800,(R Z7201 u80 80),Z156⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4744 u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1971,(R Z5402 u127 127),Z1971,Z1971⟩,⟨(R u126 Z2807 126),(R Z5849 u127 127),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z387,(R (R Z4046 u76 76) u127 127),(R (R Z7444 u80 80) u92 92),Z387⟩,⟨(R Z1337 u92 92),(R Z4861 u76 76),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2145,Z5495,Z2145,Z2145⟩,⟨(R u57 Z3032 57),(R Z6738 u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4359 u120 120),Z7630,(R Z620 u29 29)⟩,⟨(R u93 Z1580 93),Z4986,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u126 Z2393 126),(R Z5677 u120 120),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3388,(R Z6856 u99 99),Z3388,Z3388⟩⟩,⟨⟨Z859,Z4594,Z859,Z859⟩,⟨Z1791,Z5296,Z1791,Z1791⟩,⟨Z2620,(R Z5773 u127 127),Z2620,Z2620⟩,⟨Z3609,Z7014,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3666,(R Z7061 u99 99),(R u65 Z19 65)⟩,⟨(R (R Z938 u20 20) u23 23),(R Z4664 u120 120),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R u108 Z1861 108),(R Z5326 u127 127),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2666,Z5794,Z2666,Z2666⟩⟩,⟨⟨Z267,Z3859,(R Z7255 u92 92),Z267⟩,⟨(R u71 Z1163 71),(R Z4794 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),Z5437,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z5871 u127 127),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z456,Z4215,(R Z7480 u80 80),Z456⟩,⟨(R Z1390 u92 92),(R Z4885 u76 76),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u108 Z2216 108),Z5606,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u126 Z3208 126),(R Z6769 u92 92),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z685,Z4478,(R Z7742 u92 92),Z685⟩,⟨(R u1 Z1672 1),Z5037,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,(R Z5704 u127 127),Z2454,Z2454⟩,⟨Z3455,Z6890,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,(R Z7134 u92 92),(R u1 Z36 1)⟩,⟨(R u84 Z1006 84),(R Z4699 u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1911,Z5364,Z1911,Z1911⟩,⟨Z2700,(R Z5814 u120 120),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z318 71),(R Z3990 u76 76),Z7278,(R u71 Z318 71)⟩,⟨(R u84 Z1213 84),(R Z4827 u76 76),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2058,(R Z5461 u120 120),Z2058,Z2058⟩,⟨(R u57 Z2941 57),(R Z6362 u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z492 u76 76),Z4275,(R Z7539 u99 99),(R Z492 u76 76)⟩,⟨(R u93 Z1475 93),Z4921,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u108 Z2282 108),Z5634,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6803,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4507,(R Z7767 u92 92),(R u7 Z722 7)⟩,⟨Z1735,Z5215,Z1735,Z1735⟩,⟨(R u121 Z2541 121),Z5730,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3517,Z6920,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R Z7178 u92 92),(R u65 Z69 65)⟩,⟨(R u93 Z1058 93),(R (R Z4728 u120 120) u127 127),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1951,Z5384,Z1951,Z1951⟩,⟨Z2755,Z5833,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z340 7),(R Z4019 u76 76),(R Z7370 u99 99),(R u7 Z340 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z4847 u76 76),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u57 Z2099 57),(R Z5480 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6715,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z548,Z4323,(R Z7595 u92 92),Z548⟩,⟨(R u126 Z1539 126),Z4956,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2344 u125 125),Z5654,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3357,Z6838,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z823 1),Z4559,(R Z7824 u99 99),(R u1 Z823 1)⟩,⟨Z1761,Z5269,Z1761,Z1761⟩,⟨Z2596,Z5757,Z2596,Z2596⟩,⟨Z3566,(R Z6982 u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3808,(R Z7217 u92 92),(R Z165 u20 20)⟩,⟨Z1105,(R Z4749 u76 76),Z1105,Z1105⟩,⟨Z1975,(R Z5407 u127 127),Z1975,Z1975⟩,⟨(R Z2821 u120 120),Z5853,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u1 Z396 1),Z4063,(R (R Z7448 u80 80) u92 92),(R u1 Z396 1)⟩,⟨Z1341,(R (R Z4865 u76 76) u120 120),Z1341,Z1341⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5500 u120 120),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3047 121),Z6745,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z632,Z4422,Z7642,Z632⟩,⟨(R (R Z1604 u79 79) u127 127),Z5006,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2404,Z5683,Z2404,Z2404⟩,⟨Z3415,Z6861,Z3415,Z3415⟩⟩,⟨⟨Z882,Z4604,Z882,Z882⟩,⟨Z1822,(R Z5302 u127 127),Z1822,Z1822⟩,⟨Z2632,(R Z5778 u127 127),Z2632,Z2632⟩,⟨Z3620,Z7026,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,Z7040,(R u1 Z4 1)⟩,⟨Z897,(R Z4619 u127 127),Z897,Z897⟩,⟨Z1831,(R (R Z5311 u120 120) u127 127),Z1831,Z1831⟩,⟨Z2643,(R Z5783 u120 120),Z2643,Z2643⟩⟩,⟨⟨(R Z189 u76 76),Z3823,Z7226,(R Z189 u76 76)⟩,⟨Z1115,(R Z4774 u76 76),Z1115,Z1115⟩,⟨(R u7 Z1986 7),Z5413,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2836,(R Z5859 u127 127),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z421 65),Z4083,(R Z7459 u80 80),(R u65 Z421 65)⟩,⟨Z1358,(R Z4870 u76 76),Z1358,Z1358⟩,⟨(R u108 Z2175 108),(R Z5506 u120 120),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3069 u127 127),(R Z6754 u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z653,Z4442,(R Z7689 u92 92),Z653⟩,⟨Z1623,(R Z5018 u120 120),Z1623,Z1623⟩,⟨Z2423,(R Z5690 u120 120),Z2423,Z2423⟩,⟨Z3428,(R Z6868 u99 99),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3677,(R (R Z7075 u80 80) u99 99),(R u65 Z25 65)⟩,⟨(R u84 Z945 84),(R Z4671 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1871,Z5345,Z1871,Z1871⟩,⟨Z2672,(R Z5799 u120 120),Z2672,Z2672⟩⟩,⟨⟨Z293,Z3875,Z7264,Z293⟩,⟨(R u71 Z1172 71),(R Z4801 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2041,Z5446,Z2041,Z2041⟩,⟨Z2885,Z6022,Z2885,Z2885⟩⟩,⟨⟨Z473,(R Z4243 u120 120),Z7506,Z473⟩,⟨Z1397,(R (R Z4891 u76 76) u120 120),Z1397,Z1397⟩,⟨Z2228,Z5617,Z2228,Z2228⟩,⟨(R u64 Z3221 64),(R Z6784 u80 80),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R Z701 u80 80),Z4490,(R (R Z7748 u92 92) u99 99),(R Z701 u80 80)⟩,⟨(R u65 Z1704 65),(R Z5046 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u108 Z2481 108),Z5709,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3471,Z6895,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3722,Z7149,(R u1 Z41 1)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z4708 u127 127),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1922,(R Z5370 u120 120),Z1922,Z1922⟩,⟨(R u84 Z2708 84),Z5819,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4000 u76 76),(R (R Z7297 u80 80) u92 92),(R u71 Z326 71)⟩,⟨(R u57 Z1239 57),(R Z4832 u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2074,Z5467,Z2074,Z2074⟩,⟨(R u121 Z2949 121),(R Z6562 u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z503,Z4286,Z7558,Z503⟩,⟨(R u93 Z1487 93),Z4937,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 (R Z2293 u76 76) 108),(R Z5640 u120 120),(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3325,(R Z6811 u99 99),Z3325,Z3325⟩⟩,⟨⟨Z771,Z4519,(R Z7777 u99 99),Z771⟩,⟨Z1743,Z5239,Z1743,Z1743⟩,⟨(R u121 Z2550 121),(R Z5740 u120 120),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3531,(R (R Z6936 u80 80) u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3782,(R Z7193 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R Z4735 u76 76),Z1076,Z1076⟩,⟨Z1959,Z5391,Z1959,Z1959⟩,⟨(R Z2766 u125 125),Z5838,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4027 u76 76),Z7395,(R u71 Z361 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z4852 u76 76),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2121 121),(R Z5487 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3019 57),Z6725,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z557,Z4339,Z7607,Z557⟩,⟨(R u126 Z1546 126),Z4961,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2380 126),(R Z5662 u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3376,(R Z6843 u92 92),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z845 65),(R Z4578 u120 120),Z7841,(R u65 Z845 65)⟩,⟨Z1771,Z5283,Z1771,Z1771⟩,⟨Z2607,Z5762,Z2607,Z2607⟩,⟨Z3574,(R (R Z6994 u92 92) u99 99),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,Z7047,(R u1 Z12 1)⟩,⟨(R u84 Z904 84),Z4644,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1844 u44 44),Z5317,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2657,(R (R Z5787 u120 120) u127 127),Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3833,Z7247,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1123,(R Z4784 u76 76),Z1123,Z1123⟩,⟨(R u7 Z1993 7),(R Z5417 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2848 u23 23),Z5864,(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨(R u65 Z428 65),Z4095,(R Z7465 u80 80),(R u65 Z428 65)⟩,⟨Z1379,(R Z4877 u76 76),Z1379,Z1379⟩,⟨Z2200,Z5589,Z2200,Z2200⟩,⟨(R (R Z3095 u44 44) u58 58),Z6758,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R Z674 u46 46),Z4464,Z7703,(R Z674 u46 46)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u128 128),Z5023,(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z1655 u80 80) u92 92) u128 128)⟩,⟨Z2432,Z5696,Z2432,Z2432⟩,⟨Z3439,Z6881,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,(R Z7097 u92 92),(R u65 Z29 65)⟩,⟨Z958,Z4687,Z958,Z958⟩,⟨Z1897,(R Z5351 u127 127),Z1897,Z1897⟩,⟨Z2680,(R Z5804 u120 120),Z2680,Z2680⟩⟩,⟨⟨Z297,(R Z3974 u76 76),Z7269,Z297⟩,⟨Z1182,(R Z4805 u76 76),Z1182,Z1182⟩,⟨Z2050,Z5452,Z2050,Z2050⟩,⟨(R u64 Z2895 64),(R Z6130 u92 92),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z485,Z4254,(R Z7523 u92 92),Z485⟩,⟨Z1404,(R (R Z4897 u76 76) u127 127),Z1404,Z1404⟩,⟨(R u108 Z2270 108),Z5625,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z6790 u80 80),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4496,(R (R Z7753 u92 92) u99 99),(R u7 Z707 7)⟩,⟨Z1723,(R Z5054 u120 120),Z1723,Z1723⟩,⟨(R (R Z2504 u80 80) u128 128),Z5717,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3495,Z6900,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3738,Z7160,(R u65 Z62 65)⟩,⟨(R (R u84 Z1021 84) u92 92),Z4716,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1928,Z5375,Z1928,Z1928⟩,⟨Z2735,Z5824,Z2735,Z2735⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4010 u76 76),Z7314,(R (R u71 Z333 71) u79 79)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z4838 u76 76),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R Z2080 u120 120),Z5471,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2955 121),(R Z6642 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z519,(R Z4302 u120 120),Z7587,Z519⟩,⟨(R (R u93 Z1497 93) u125 125),Z4946,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5646 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3331,Z6817,Z3331,Z3331⟩⟩,⟨⟨Z779,Z4536,(R Z7800 u99 99),Z779⟩,⟨Z1753,(R Z5257 u127 127),Z1753,Z1753⟩,⟨Z2563,(R Z5747 u120 120),Z2563,Z2563⟩,⟨Z3546,(R Z6961 u92 92),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3789,(R Z7197 u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,(R Z4741 u76 76),Z1088,Z1088⟩,⟨Z1963,Z5399,Z1963,Z1963⟩,⟨(R Z2771 u125 125),(R Z5844 u120 120),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4039 u76 76) u120 120),(R Z7418 u80 80),(R u71 Z367 71)⟩,⟨Z1322,(R Z4857 u76 76),Z1322,Z1322⟩,⟨(R u121 Z2128 121),(R Z5491 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3029 57),Z6732,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z569 u44 44),Z4350,(R Z7615 u99 99),(R Z569 u44 44)⟩,⟨(R (R Z1574 u23 23) u29 29),Z4981,(R (R Z1574 u23 23) u29 29),(R (R Z1574 u23 23) u29 29)⟩,⟨(R u126 Z2388 126),(R Z5671 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3384,Z6848,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z853 65),(R Z4587 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,Z5292,Z1788,Z1788⟩,⟨Z2612,(R Z5767 u127 127),Z2612,Z2612⟩,⟨Z3585,Z7003,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3661,(R Z7053 u80 80),(R u1 Z16 1)⟩,⟨Z915,Z4659,Z915,Z915⟩,⟨(R u108 Z1858 108),Z5321,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2663 u99 99),Z5791,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3841,(R Z7251 u92 92),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1128,(R Z4790 u76 76),Z1128,Z1128⟩,⟨(R u71 Z2007 71),Z5434,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z5868 u127 127),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z440,Z4206,(R (R Z7471 u80 80) u99 99),Z440⟩,⟨Z1386,(R (R Z4882 u76 76) u127 127),Z1386,Z1386⟩,⟨(R Z2210 u44 44),(R Z5595 u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3205 126),Z6763,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4471,(R Z7736 u92 92),(R (R Z678 u30 30) u46 46)⟩,⟨Z1659,Z5030,Z1659,Z1659⟩,⟨(R (R Z2451 u79 79) u127 127),Z5700,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3446,Z6887,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3710,(R (R Z7130 u92 92) u99 99),(R u65 Z33 65)⟩,⟨(R u84 Z1000 84),(R Z4692 u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1903,Z5361,Z1903,Z1903⟩,⟨(R Z2691 u20 20),(R Z5811 u120 120),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u7 Z306 7),(R Z3986 u76 76),(R Z7275 u99 99),(R u7 Z306 7)⟩,⟨(R Z1206 u23 23),(R (R Z4810 u76 76) u120 120),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2055,Z5457,Z2055,Z2055⟩,⟨(R Z2901 u54 54),(R Z6194 u92 92),(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨(R Z489 u76 76),Z4267,(R Z7529 u92 92),(R Z489 u76 76)⟩,⟨Z1413,(R (R Z4901 u76 76) u120 120),Z1413,Z1413⟩,⟨(R u108 Z2276 108),Z5630,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6798,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4503 u120 120),(R Z7761 u92 92),(R u7 Z716 7)⟩,⟨Z1730,(R Z5205 u120 120),Z1730,Z1730⟩,⟨(R u57 Z2518 57),Z5723,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3503,Z6911,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3753,Z7172,(R u65 Z66 65)⟩,⟨(R Z1046 u23 23),(R Z4724 u120 120),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R Z1946 u46 46),Z5380,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5829 u120 120),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4015 u76 76),(R (R Z7355 u92 92) u99 99),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),(R Z4843 u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2086 57),Z5476,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2962 121),Z6710,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4311 u127 127),(R Z7591 u92 92),(R Z543 u76 76)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z4951 u127 127),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2332,(R (R Z5651 u120 120) u127 127),Z2332,Z2332⟩,⟨Z3352,Z6824,Z3352,Z3352⟩⟩,⟨⟨Z811,Z4547,Z7815,Z811⟩,⟨Z1757,Z5263,Z1757,Z1757⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5751 u120 120) u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3551,Z6976,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3801,(R Z7205 u92 92),(R Z162 u20 20)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4745 u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1972,Z5403,Z1972,Z1972⟩,⟨(R u126 Z2815 126),(R Z5850 u120 120),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4055,(R (R Z7445 u80 80) u92 92),(R u1 Z389 1)⟩,⟨(R Z1338 u92 92),(R Z4862 u76 76),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5496 u120 120),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3033 57),Z6740,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z621,Z4362,Z7631,Z621⟩,⟨(R u93 Z1581 93),(R Z4988 u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u126 Z2394 126),(R Z5679 u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3390,Z6857,Z3390,Z3390⟩⟩,⟨⟨Z864,Z4595,Z864,Z864⟩,⟨Z1818,(R Z5297 u127 127),Z1818,Z1818⟩,⟨Z2623,Z5774,Z2623,Z2623⟩,⟨Z3610,(R Z7017 u99 99),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,Z7065,(R u65 Z20 65)⟩,⟨(R (R Z940 u20 20) u23 23),Z4666,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u108 Z1862 108),Z5340,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2667,(R Z5795 u127 127),Z2667,Z2667⟩⟩,⟨⟨Z268,Z3861,(R Z7256 u92 92),Z268⟩,⟨(R u71 Z1165 71),(R (R Z4796 u76 76) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),Z5438,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z5872 u120 120) u127 127),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z459,Z4219,(R Z7486 u80 80),Z459⟩,⟨(R Z1391 u92 92),(R (R Z4886 u76 76) u120 120),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u108 Z2219 108),(R Z5607 u127 127),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u126 Z3209 126),Z6777,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z686,Z4483,(R Z7743 u92 92),Z686⟩,⟨(R u65 Z1692 65),(R Z5039 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2462 64),(R Z5705 u120 120),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3456,(R Z6891 u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,(R Z7135 u92 92),(R u1 Z37 1)⟩,⟨(R u84 Z1008 84),(R Z4700 u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1914,Z5365,Z1914,Z1914⟩,⟨(R u84 Z2701 84),(R (R Z5815 u120 120) u127 127),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z319 71),(R Z3991 u76 76),Z7280,(R u71 Z319 71)⟩,⟨(R u84 Z1219 84),(R Z4828 u76 76),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2061,Z5462,Z2061,Z2061⟩,⟨(R u57 Z2945 57),(R Z6410 u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z493,Z4276,Z7541,Z493⟩,⟨(R u93 Z1476 93),Z4927,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u108 Z2285 108),(R Z5635 u120 120),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3317,Z6806,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z723 7),Z4508,(R Z7768 u92 92),(R u7 Z723 7)⟩,⟨Z1736,Z5217,Z1736,Z1736⟩,⟨(R u121 Z2542 121),Z5734,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3519,(R Z6922 u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3775,(R Z7181 u99 99),(R u65 Z70 65)⟩,⟨(R u93 Z1060 93),(R Z4730 u127 127),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1953,(R Z5387 u120 120),Z1953,Z1953⟩,⟨Z2757,(R Z5834 u127 127),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z341 7),(R Z4022 u76 76),Z7375,(R u7 Z341 7)⟩,⟨Z1288,(R (R Z4848 u76 76) u127 127),Z1288,Z1288⟩,⟨(R u121 Z2112 121),Z5481,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6716 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z549,Z4330,(R Z7596 u92 92),Z549⟩,⟨(R u126 Z1541 126),Z4957,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2345 u125 125),Z5655,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3359,(R Z6839 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z825 1),Z4562,(R Z7825 u99 99),(R u1 Z825 1)⟩,⟨Z1762,Z5270,Z1762,Z1762⟩,⟨Z2598,(R Z5758 u120 120),Z2598,Z2598⟩,⟨Z3568,Z6987,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3809,Z7219,(R Z166 u20 20)⟩,⟨Z1106,(R (R Z4750 u76 76) u127 127),Z1106,Z1106⟩,⟨Z1976,(R Z5409 u120 120),Z1976,Z1976⟩,⟨Z2825,(R Z5854 u120 120),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z398 1),Z4072,(R (R Z7450 u80 80) u92 92),(R u1 Z398 1)⟩,⟨Z1343,(R Z4866 u76 76),Z1343,Z1343⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5502 u127 127),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3048 121),Z6748,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u93 Z635 93),Z4423,(R Z7644 u92 92),(R u93 Z635 93)⟩,⟨Z1606,(R Z5009 u120 120),Z1606,Z1606⟩,⟨Z2407,(R Z5684 u120 120),Z2407,Z2407⟩,⟨Z3422,(R Z6863 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R Z885 u20 20),(R Z4610 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1824,Z5305,Z1824,Z1824⟩,⟨Z2633,Z5779,Z2633,Z2633⟩,⟨Z3633,Z7028,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R Z7043 u92 92),(R u1 Z5 1)⟩,⟨Z899,Z4623,Z899,Z899⟩,⟨Z1834,(R Z5312 u127 127),Z1834,Z1834⟩,⟨Z2644,Z5784,Z2644,Z2644⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3824,(R Z7228 u92 92),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1118,(R Z4777 u76 76),Z1118,Z1118⟩,⟨(R u7 Z1987 7),(R Z5414 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2842,(R Z5860 u120 120),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z422 65),Z4084,(R (R Z7461 u80 80) u99 99),(R u65 Z422 65)⟩,⟨Z1361,(R (R Z4873 u76 76) u120 120),Z1361,Z1361⟩,⟨(R u108 Z2177 108),(R (R Z5507 u120 120) u127 127),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3071,Z6755,Z3071,Z3071⟩⟩,⟨⟨Z654,(R Z4458 u120 120),(R (R Z7690 u92 92) u99 99),Z654⟩,⟨(R u64 Z1626 64),Z5019,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2425,(R Z5692 u127 127),Z2425,Z2425⟩,⟨Z3430,Z6869,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3679,(R Z7079 u80 80),(R u65 Z26 65)⟩,⟨(R u84 Z948 84),Z4676,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1879,Z5346,Z1879,Z1879⟩,⟨Z2674,Z5800,Z2674,Z2674⟩⟩,⟨⟨Z294,Z3881,(R Z7265 u99 99),Z294⟩,⟨(R u71 Z1174 71),(R Z4802 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2042,Z5448,Z2042,Z2042⟩,⟨(R u64 Z2886 64),Z6030,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z476,Z4247,Z7509,Z476⟩,⟨Z1398,(R Z4892 u76 76),Z1398,Z1398⟩,⟨Z2234,Z5618,Z2234,Z2234⟩,⟨Z3231,(R Z6785 u80 80),Z3231,Z3231⟩⟩,⟨⟨(R Z702 u80 80),Z4491,(R (R Z7749 u92 92) u99 99),(R Z702 u80 80)⟩,⟨(R Z1706 u99 99),(R Z5048 u120 120),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2482,Z5710,Z2482,Z2482⟩,⟨Z3472,Z6896,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R Z7153 u99 99),(R u1 Z42 1)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z4711 u120 120),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1923,Z5371,Z1923,Z1923⟩,⟨(R u84 Z2712 84),(R Z5820 u120 120),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4002 u76 76),(R (R Z7300 u80 80) u99 99),(R u71 Z328 71)⟩,⟨(R u57 Z1244 57),(R Z4833 u76 76),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2077 u120 120),Z5468,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2951 121),(R Z6602 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z514,Z4290,(R Z7568 u92 92),Z514⟩,⟨(R u93 Z1490 93),Z4939,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z5642 u127 127),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3326,Z6812,Z3326,Z3326⟩⟩,⟨⟨Z773,Z4523,(R Z7780 u99 99),Z773⟩,⟨Z1746,(R Z5244 u120 120),Z1746,Z1746⟩,⟨(R u121 Z2551 121),(R Z5742 u127 127),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3533,(R (R Z6939 u80 80) u99 99),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3783,(R Z7194 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R Z4736 u76 76),Z1077,Z1077⟩,⟨Z1960,(R Z5394 u120 120),Z1960,Z1960⟩,⟨(R Z2767 u125 125),(R Z5840 u120 120),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4030 u76 76),(R (R Z7401 u80 80) u92 92),(R u71 Z363 71)⟩,⟨(R Z1312 u58 58),(R Z4853 u76 76),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u121 Z2123 121),Z5488,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3020 57),Z6726,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z558,Z4342,Z7609,Z558⟩,⟨Z1553,(R Z4963 u120 120),Z1553,Z1553⟩,⟨(R u126 Z2382 126),Z5665,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3378,(R Z6845 u92 92),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z847 65),(R Z4579 u120 120),Z7842,(R u65 Z847 65)⟩,⟨Z1773,(R Z5284 u127 127),Z1773,Z1773⟩,⟨Z2608,Z5764,Z2608,Z2608⟩,⟨Z3578,(R Z6995 u92 92),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3653,Z7048,(R u1 Z13 1)⟩,⟨(R u84 Z905 84),Z4650,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u108 Z1855 108),Z5318,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2660 u99 99),(R Z5788 u127 127),(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3837,(R Z7248 u92 92),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1125,(R Z4787 u76 76),Z1125,Z1125⟩,⟨(R u7 Z1995 7),Z5431,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2850 u23 23),(R Z5865 u127 127),(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4111 u120 120),(R Z7466 u80 80),(R u65 Z430 65)⟩,⟨Z1381,(R Z4878 u76 76),Z1381,Z1381⟩,⟨Z2202,Z5590,Z2202,Z2202⟩,⟨(R u108 Z3105 108),Z6759,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4466 u127 127),(R Z7717 u99 99),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5026 u120 120),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2438,(R Z5697 u127 127),Z2438,Z2438⟩,⟨Z3441,Z6884,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,(R Z7118 u92 92),(R u65 Z30 65)⟩,⟨Z969,Z4688,Z969,Z969⟩,⟨Z1899,Z5353,Z1899,Z1899⟩,⟨Z2683,(R Z5806 u127 127),Z2683,Z2683⟩⟩,⟨⟨Z298,(R Z3975 u76 76),Z7270,Z298⟩,⟨Z1197,(R Z4806 u76 76),Z1197,Z1197⟩,⟨Z2052,(R Z5453 u127 127),Z2052,Z2052⟩,⟨(R u64 Z2896 64),Z6138,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z486,Z4255,(R (R Z7524 u92 92) u99 99),Z486⟩,⟨Z1406,(R (R Z4898 u76 76) u120 120),Z1406,Z1406⟩,⟨(R u108 Z2271 108),Z5626,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6791 u80 80),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4498,(R Z7754 u92 92),(R u7 Z710 7)⟩,⟨Z1724,(R (R Z5055 u120 120) u127 127),Z1724,Z1724⟩,⟨Z2507,Z5718,Z2507,Z2507⟩,⟨Z3498,(R Z6902 u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,Z7164,(R u65 Z63 65)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z4719 u127 127),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1931,Z5376,Z1931,Z1931⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5825 u120 120),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z334,(R Z4011 u76 76),(R Z7322 u92 92),Z334⟩,⟨(R u121 Z1270 121),(R Z4839 u76 76),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2081 u120 120),(R Z5472 u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2956 121),(R Z6646 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z535,(R Z4303 u120 120),(R Z7588 u92 92),Z535⟩,⟨(R (R u93 Z1498 93) u125 125),Z4947,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5647 u120 120),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3333,(R Z6819 u92 92),Z3333,Z3333⟩⟩,⟨⟨Z780,Z4539,(R Z7801 u99 99),Z780⟩,⟨Z1754,Z5259,Z1754,Z1754⟩,⟨Z2576,Z5748,Z2576,Z2576⟩,⟨Z3547,(R Z6972 u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3795,(R Z7199 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4742 u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1966,(R Z5400 u120 120),Z1966,Z1966⟩,⟨(R u126 Z2803 126),(R Z5846 u127 127),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4042 u76 76),(R Z7436 u80 80),(R u71 Z370 71)⟩,⟨Z1331,(R (R Z4858 u76 76) u127 127),Z1331,Z1331⟩,⟨Z2131,(R Z5493 u127 127),Z2131,Z2131⟩,⟨(R u57 Z3030 57),(R Z6733 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z570 u44 44),Z4352,Z7621,(R Z570 u44 44)⟩,⟨(R Z1576 u29 29),Z4982,(R Z1576 u29 29),(R Z1576 u29 29)⟩,⟨(R u126 Z2390 126),Z5675,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3385,(R Z6849 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z854 65),Z4590,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1789,Z5294,Z1789,Z1789⟩,⟨Z2613,Z5770,Z2613,Z2613⟩,⟨Z3586,Z7007,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3663,Z7055,(R u1 Z17 1)⟩,⟨Z917,(R Z4662 u120 120),Z917,Z917⟩,⟨(R u108 Z1859 108),Z5322,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2664 u99 99),Z5792,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨Z247,Z3854,(R Z7252 u92 92),Z247⟩,⟨(R u71 Z1158 71),(R Z4792 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),Z5435,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z5869 u120 120),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z452,Z4207,(R (R Z7472 u80 80) u99 99),Z452⟩,⟨(R Z1388 u92 92),(R Z4883 u76 76),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2212 u44 44),(R Z5597 u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3206 126),(R Z6764 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z683,Z4474,(R Z7739 u92 92),Z683⟩,⟨(R u1 Z1663 1),Z5031,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5701 u127 127),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3449,Z6888,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3712,(R Z7131 u92 92),(R u65 Z34 65)⟩,⟨(R u84 Z1002 84),Z4696,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1905,(R Z5362 u127 127),Z1905,Z1905⟩,⟨Z2694,Z5812,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z315 7),(R Z3987 u76 76),(R Z7276 u99 99),(R u7 Z315 7)⟩,⟨(R (R Z1207 u20 20) u23 23),(R (R Z4812 u76 76) u127 127),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨Z2056,Z5458,Z2056,Z2056⟩,⟨(R u57 Z2939 57),(R Z6266 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z490 u76 76),Z4271,(R Z7530 u92 92),(R Z490 u76 76)⟩,⟨(R Z1419 u20 20),(R (R (R Z4902 u76 76) u120 120) u127 127),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u108 Z2279 108),(R Z5631 u127 127),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z6799 u99 99),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4504 u120 120),(R Z7762 u92 92),(R u7 Z719 7)⟩,⟨Z1732,(R Z5207 u127 127),Z1732,Z1732⟩,⟨(R u121 Z2535 121),Z5725,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3505,Z6912,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3754,(R Z7173 u80 80),(R u65 Z67 65)⟩,⟨(R (R Z1049 u23 23) u29 29),(R (R Z4726 u120 120) u127 127),(R (R Z1049 u23 23) u29 29),(R (R Z1049 u23 23) u29 29)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5381 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2745 u61 61),(R Z5831 u127 127),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4016 u76 76),(R Z7357 u92 92),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),(R Z4845 u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2089 57),(R Z5478 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2963 121),Z6713,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4318,(R Z7592 u92 92),(R (R Z544 u76 76) u79 79)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z4953,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2336,(R Z5652 u127 127),Z2336,Z2336⟩,⟨Z3353,(R Z6829 u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z814 1),(R Z4551 u127 127),(R Z7821 u99 99),(R u1 Z814 1)⟩,⟨Z1759,Z5266,Z1759,Z1759⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5752 u127 127),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3563,Z6977,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z163,Z3805,Z7207,Z163⟩,⟨Z1103,(R Z4746 u76 76),Z1103,Z1103⟩,⟨Z1973,(R Z5405 u120 120),Z1973,Z1973⟩,⟨(R u126 Z2816 126),(R (R Z5851 u120 120) u127 127),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4059,(R (R (R Z7446 u80 80) u92 92) u99 99),(R u1 Z392 1)⟩,⟨Z1339,(R Z4863 u76 76),Z1339,Z1339⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5497,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3034 57),(R Z6741 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z625 u29 29),Z4364,(R Z7633 u92 92),(R Z625 u29 29)⟩,⟨Z1584,(R Z4990 u127 127),Z1584,Z1584⟩,⟨Z2401,Z5680,Z2401,Z2401⟩,⟨Z3410,Z6858,Z3410,Z3410⟩⟩,⟨⟨Z873,Z4599,Z873,Z873⟩,⟨Z1819,(R Z5300 u120 120),Z1819,Z1819⟩,⟨Z2625,(R Z5776 u120 120),Z2625,Z2625⟩,⟨Z3611,(R Z7020 u99 99),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3671,(R Z7069 u80 80),(R u65 Z21 65)⟩,⟨(R (R Z942 u20 20) u23 23),Z4667,(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z1863,Z5342,Z1863,Z1863⟩,⟨Z2668,Z5796,Z2668,Z2668⟩⟩,⟨⟨Z269,Z3864,(R Z7258 u99 99),Z269⟩,⟨(R u71 Z1167 71),(R Z4797 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),(R Z5440 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2877 u127 127),Z5962,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z461,Z4227,(R Z7491 u92 92),Z461⟩,⟨(R Z1392 u92 92),(R (R Z4888 u76 76) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u108 Z2221 108),(R Z5614 u120 120),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z6780 u80 80),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z695,Z4484,(R Z7745 u92 92),Z695⟩,⟨(R u65 Z1694 65),(R Z5041 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2463,(R (R Z5706 u120 120) u127 127),Z2463,Z2463⟩,⟨Z3458,Z6892,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3718,(R Z7136 u92 92),(R u1 Z38 1)⟩,⟨(R u84 Z1009 84),Z4704,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1919,Z5366,Z1919,Z1919⟩,⟨(R u84 Z2702 84),(R Z5816 u127 127),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u71 Z321 71),(R Z3992 u76 76),Z7284,(R u71 Z321 71)⟩,⟨(R u84 Z1225 84),(R Z4829 u76 76),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2067,(R Z5463 u127 127),Z2067,Z2067⟩,⟨(R u57 Z2946 57),(R Z6538 u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z496,Z4278,Z7543,Z496⟩,⟨(R u93 Z1481 93),Z4928,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z5636,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3318,(R Z6808 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z725 7),(R Z4510 u127 127),(R Z7769 u99 99),(R u7 Z725 7)⟩,⟨Z1739,(R Z5219 u120 120),Z1739,Z1739⟩,⟨(R u121 Z2544 121),(R Z5735 u120 120),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3524,(R Z6925 u99 99),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3776,(R Z7189 u80 80),(R u65 Z71 65)⟩,⟨(R u93 Z1064 93),(R Z4731 u127 127),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1954,Z5388,Z1954,Z1954⟩,⟨Z2758,(R Z5835 u120 120),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z342 7),(R Z4023 u76 76),(R Z7377 u99 99),(R u7 Z342 7)⟩,⟨Z1290,(R Z4849 u76 76),Z1290,Z1290⟩,⟨(R u121 Z2115 121),Z5482,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6718,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z551,Z4331,(R Z7598 u99 99),Z551⟩,⟨(R u126 Z1542 126),Z4958,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2346 u125 125),Z5658,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3372,(R Z6840 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z827 1),Z4563,(R Z7830 u99 99),(R u1 Z827 1)⟩,⟨Z1763,Z5275,Z1763,Z1763⟩,⟨Z2599,Z5759,Z2599,Z2599⟩,⟨Z3569,Z6991,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3818,(R Z7220 u99 99),(R u84 Z179 84)⟩,⟨Z1108,(R Z4768 u76 76),Z1108,Z1108⟩,⟨Z1977,Z5410,Z1977,Z1977⟩,⟨Z2826,Z5855,Z2826,Z2826⟩⟩,⟨⟨Z410,Z4074,(R (R Z7451 u80 80) u92 92),Z410⟩,⟨Z1346,(R (R Z4867 u76 76) u127 127),Z1346,Z1346⟩,⟨(R u108 Z2164 108),(R Z5503 u120 120),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u121 Z3058 121),(R Z6749 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u93 Z644 93),Z4425,(R (R Z7645 u92 92) u99 99),(R u93 Z644 93)⟩,⟨Z1611,Z5013,Z1611,Z1611⟩,⟨Z2413,Z5685,Z2413,Z2413⟩,⟨Z3424,(R Z6864 u99 99),Z3424,Z3424⟩⟩,⟨⟨(R Z887 u20 20),(R Z4611 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1825,(R Z5306 u127 127),Z1825,Z1825⟩,⟨Z2634,(R Z5780 u120 120),Z2634,Z2634⟩,⟨Z3635,Z7034,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3647,Z7045,(R u1 Z6 1)⟩,⟨(R u84 Z901 84),(R Z4639 u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1837,Z5314,Z1837,Z1837⟩,⟨Z2646,(R Z5785 u127 127),Z2646,Z2646⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3827,(R Z7238 u92 92),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1119,(R (R Z4781 u76 76) u120 120),Z1119,Z1119⟩,⟨(R u7 Z1990 7),(R Z5415 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2846,(R (R Z5861 u120 120) u127 127),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z424 65),Z4087,(R Z7462 u80 80),(R u65 Z424 65)⟩,⟨Z1363,(R (R Z4875 u76 76) u127 127),Z1363,Z1363⟩,⟨Z2187,(R Z5508 u127 127),Z2187,Z2187⟩,⟨(R u64 Z3076 64),Z6756,(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩,⟨⟨Z657,(R Z4459 u120 120),(R Z7692 u92 92),Z657⟩,⟨Z1634,(R Z5020 u127 127),Z1634,Z1634⟩,⟨Z2428,Z5693,Z2428,Z2428⟩,⟨Z3433,Z6875,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3689,(R Z7085 u92 92),(R u65 Z27 65)⟩,⟨(R u84 Z950 84),(R Z4682 u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1893,Z5347,Z1893,Z1893⟩,⟨Z2677,(R Z5801 u127 127),Z2677,Z2677⟩⟩,⟨⟨Z295,(R Z3895 u76 76),Z7266,Z295⟩,⟨(R u71 Z1175 71),(R Z4803 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2044,Z5450,Z2044,Z2044⟩,⟨(R u64 Z2887 64),Z6094,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z483,Z4248,(R Z7512 u92 92),Z483⟩,⟨Z1400,(R (R Z4893 u76 76) u127 127),Z1400,Z1400⟩,⟨(R Z2241 u99 99),(R Z5622 u120 120),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R (R Z6786 u80 80) u99 99),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z703,Z4492,(R (R Z7751 u92 92) u99 99),Z703⟩,⟨Z1712,(R Z5050 u127 127),Z1712,Z1712⟩,⟨(R u108 Z2485 108),Z5712,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3475,Z6898,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R Z7155 u99 99),(R u1 Z44 1)⟩,⟨(R u84 Z1019 84),(R Z4712 u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1924,(R Z5372 u127 127),Z1924,Z1924⟩,⟨(R Z2713 u120 120),(R Z5822 u127 127),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4004 u76 76),Z7308,(R u71 Z329 71)⟩,⟨(R u57 Z1251 57),(R (R Z4835 u76 76) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2078,Z5469,Z2078,Z2078⟩,⟨(R u121 Z2952 121),Z6622,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z515,Z4291,(R Z7578 u92 92),Z515⟩,⟨(R (R u93 Z1495 93) u125 125),Z4940,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2295,Z5643,Z2295,Z2295⟩,⟨Z3327,Z6813,Z3327,Z3327⟩⟩,⟨⟨Z774,Z4527,Z7789,Z774⟩,⟨Z1750,(R Z5246 u127 127),Z1750,Z1750⟩,⟨Z2556,(R Z5744 u120 120),Z2556,Z2556⟩,⟨Z3534,(R Z6944 u80 80),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3784,(R (R Z7195 u80 80) u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R Z4738 u76 76),Z1079,Z1079⟩,⟨Z1961,Z5395,Z1961,Z1961⟩,⟨(R Z2769 u125 125),Z5841,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4032 u76 76),(R (R Z7413 u80 80) u92 92),(R u71 Z364 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z4854 u76 76),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2125 121),Z5489,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3021 57),Z6729,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z560,Z4343,(R Z7612 u99 99),Z560⟩,⟨Z1560,(R Z4965 u127 127),Z1560,Z1560⟩,⟨(R u126 Z2384 126),(R Z5669 u120 120),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3380,(R Z6846 u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z849 65),Z4583,Z7846,(R u65 Z849 65)⟩,⟨Z1782,Z5285,Z1782,Z1782⟩,⟨Z2610,(R Z5765 u120 120),Z2610,Z2610⟩,⟨Z3581,(R Z6996 u92 92),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3656,Z7050,(R u1 Z14 1)⟩,⟨(R u84 Z906 84),Z4651,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1856,Z5319,Z1856,Z1856⟩,⟨Z2661,Z5789,Z2661,Z2661⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3839,(R Z7249 u92 92),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1126,(R Z4788 u76 76),Z1126,Z1126⟩,⟨(R u7 Z1996 7),Z5432,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2851 u23 23),(R Z5866 u120 120),(R Z2851 u23 23),(R Z2851 u23 23)⟩⟩,⟨⟨(R u65 Z431 65),Z4116,(R Z7467 u80 80),(R u65 Z431 65)⟩,⟨Z1384,(R (R Z4880 u76 76) u120 120),Z1384,Z1384⟩,⟨Z2204,Z5592,Z2204,Z2204⟩,⟨(R (R Z3119 u92 92) u128 128),Z6761,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4467 u127 127),Z7724,(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),Z5027,(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩,⟨(R Z2449 u79 79),Z5698,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3443,Z6885,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3707,(R Z7128 u92 92),(R u65 Z31 65)⟩,⟨(R u84 Z997 84),(R Z4690 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1900,Z5355,Z1900,Z1900⟩,⟨(R Z2689 u20 20),(R Z5808 u120 120),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u7 Z302 7),(R Z3976 u76 76),Z7271,(R u7 Z302 7)⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z4807 u76 76),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨Z2053,Z5454,Z2053,Z2053⟩,⟨Z2897,Z6150,Z2897,Z2897⟩⟩,⟨⟨(R Z487 u76 76),Z4264,(R Z7526 u92 92),(R Z487 u76 76)⟩,⟨Z1407,(R Z4899 u76 76),Z1407,Z1407⟩,⟨(R u108 Z2273 108),Z5627,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6792 u80 80),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4499,(R Z7757 u92 92),(R u7 Z713 7)⟩,⟨Z1726,(R Z5056 u127 127),Z1726,Z1726⟩,⟨(R u57 Z2509 57),Z5719,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3500,(R Z6907 u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3741,Z7165,(R u65 Z64 65)⟩,⟨Z1023,(R Z4722 u120 120),Z1023,Z1023⟩,⟨Z1937,Z5377,Z1937,Z1937⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5827 u127 127),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4012 u76 76),Z7337,(R u7 Z335 7)⟩,⟨(R u121 Z1271 121),(R Z4841 u76 76),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2082 u120 120),Z5474,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2957 121),Z6666,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4306,(R Z7589 u92 92),(R (R Z540 u76 76) u79 79)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z4949 u120 120),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5649 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3337,(R Z6822 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z782,(R Z4543 u120 120),Z7809,Z782⟩,⟨Z1755,Z5261,Z1755,Z1755⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5749 u127 127),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3548,Z6974,Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z141,Z3799,(R Z7200 u80 80),Z141⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4743 u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1969,Z5401,Z1969,Z1969⟩,⟨(R u126 Z2806 126),(R Z5847 u120 120),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4044 u76 76),(R (R Z7437 u80 80) u99 99),(R Z386 u80 80)⟩,⟨(R Z1336 u92 92),(R Z4860 u76 76),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2136,Z5494,Z2136,Z2136⟩,⟨(R u57 Z3031 57),Z6735,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z599,(R Z4358 u120 120),Z7622,Z599⟩,⟨(R Z1578 u23 23),Z4984,(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R u126 Z2391 126),Z5676,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3386,Z6851,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z856 65),Z4591,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1790,(R Z5295 u120 120),Z1790,Z1790⟩,⟨Z2619,(R Z5771 u120 120),Z2619,Z2619⟩,⟨Z3606,Z7011,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R Z7058 u92 92),(R u1 Z18 1)⟩,⟨Z932,(R Z4663 u120 120),Z932,Z932⟩,⟨Z1860,(R Z5324 u120 120),Z1860,Z1860⟩,⟨(R Z2665 u99 99),(R Z5793 u120 120),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨Z263,Z3858,(R Z7254 u92 92),Z263⟩,⟨(R u71 Z1161 71),(R Z4793 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),Z5436,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2874 u120 120),(R (R Z5870 u120 120) u127 127),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z453,Z4211,(R (R Z7473 u80 80) u99 99),Z453⟩,⟨(R Z1389 u92 92),(R Z4884 u76 76),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2213 u44 44),Z5602,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3207 126),Z6766,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z684,Z4475,(R (R Z7741 u92 92) u99 99),Z684⟩,⟨(R u1 Z1666 1),(R Z5033 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5702 u120 120),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3454,Z6889,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3713,(R Z7132 u92 92),Z35⟩,⟨(R u84 Z1003 84),(R Z4698 u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1909,Z5363,Z1909,Z1909⟩,⟨(R u84 Z2696 84),(R Z5813 u127 127),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z3988 u76 76),(R Z7277 u99 99),(R (R u7 Z317 7) u23 23)⟩,⟨(R Z1208 u20 20),(R Z4826 u76 76),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2057,Z5459,Z2057,Z2057⟩,⟨(R u57 Z2940 57),(R (R Z6310 u80 80) u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z491,Z4274,Z7533,Z491⟩,⟨(R Z1420 u20 20),(R (R Z4903 u76 76) u127 127),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u108 Z2280 108),Z5633,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6801,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4506,(R Z7766 u92 92),(R u7 Z720 7)⟩,⟨Z1734,Z5209,Z1734,Z1734⟩,⟨(R u121 Z2538 121),(R Z5729 u120 120),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3506,Z6919,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,Z7175,(R u65 Z68 65)⟩,⟨(R u93 Z1054 93),(R (R Z4727 u120 120) u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5382,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2749,(R Z5832 u120 120),Z2749,Z2749⟩⟩,⟨⟨(R u7 Z339 7),(R Z4018 u76 76),(R Z7360 u92 92),(R u7 Z339 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z4846 u76 76) u120 120),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u57 Z2095 57),Z5479,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6714,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z547,Z4322,(R Z7594 u92 92),Z547⟩,⟨(R u126 (R u93 Z1536 93) 126),Z4954,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R Z2342 u125 125),Z5653,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3355,(R Z6832 u99 99),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z817 1),Z4555,(R Z7822 u99 99),(R u1 Z817 1)⟩,⟨Z1760,(R Z5267 u127 127),Z1760,Z1760⟩,⟨Z2589,Z5753,Z2589,Z2589⟩,⟨Z3564,Z6979,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3806,Z7212,(R Z164 u20 20)⟩,⟨Z1104,(R (R Z4748 u76 76) u120 120),Z1104,Z1104⟩,⟨Z1974,Z5406,Z1974,Z1974⟩,⟨(R u126 Z2818 126),(R Z5852 u127 127),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z395 1),Z4060,(R (R Z7447 u80 80) u92 92),(R u1 Z395 1)⟩,⟨(R Z1340 u92 92),(R Z4864 u76 76),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5498 u127 127),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u121 Z3046 121),Z6743,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4366 u127 127),Z7637,(R u93 Z631 93)⟩,⟨(R u93 Z1590 93),Z4997,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2402,Z5682,Z2402,Z2402⟩,⟨Z3413,Z6860,Z3413,Z3413⟩⟩,⟨⟨Z881,Z4602,Z881,Z881⟩,⟨Z1821,Z5301,Z1821,Z1821⟩,⟨Z2629,Z5777,Z2629,Z2629⟩,⟨Z3613,Z7024,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3674,(R (R Z7072 u80 80) u92 92),(R u65 Z22 65)⟩,⟨(R Z943 u23 23),Z4668,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u108 Z1864 108),Z5343,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2669,Z5797,Z2669,Z2669⟩⟩,⟨⟨Z270,Z3866,Z7260,Z270⟩,⟨(R u71 Z1169 71),(R (R Z4798 u76 76) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,(R Z5442 u127 127),Z2030,Z2030⟩,⟨(R u64 Z2883 64),(R Z5970 u80 80),(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨Z462,Z4236,Z7498,Z462⟩,⟨Z1393,(R Z4889 u76 76),Z1393,Z1393⟩,⟨(R u108 Z2222 108),Z5615,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u64 Z3219 64),(R Z6782 u80 80),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R Z699 u80 80),Z4486,(R Z7746 u92 92),(R Z699 u80 80)⟩,⟨(R u65 Z1695 65),Z5042,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u64 Z2464 64),(R Z5707 u127 127),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3469,Z6893,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R Z7145 u99 99),(R u1 Z39 1)⟩,⟨(R u84 Z1012 84),(R Z4706 u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1920,Z5367,Z1920,Z1920⟩,⟨Z2706,Z5817,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z322 71),(R Z3998 u76 76),Z7290,(R u71 Z322 71)⟩,⟨(R Z1232 u120 120),(R Z4830 u76 76),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2069,Z5465,Z2069,Z2069⟩,⟨(R u57 Z2947 57),(R (R Z6542 u92 92) u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z499,Z4279,(R Z7547 u99 99),Z499⟩,⟨(R u93 Z1484 93),Z4932,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z5637 u127 127),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3319,Z6809,Z3319,Z3319⟩⟩,⟨⟨Z769,(R Z4512 u127 127),Z7771,Z769⟩,⟨Z1740,(R Z5221 u127 127),Z1740,Z1740⟩,⟨(R u121 Z2547 121),(R Z5737 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3527,Z6926,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z88,Z3778,(R Z7190 u80 80),Z88⟩,⟨(R u93 Z1067 93),(R Z4732 u127 127),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1955,(R Z5389 u127 127),Z1955,Z1955⟩,⟨Z2761,(R (R Z5836 u120 120) u127 127),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z343 7),(R Z4024 u76 76),(R Z7378 u99 99),(R u7 Z343 7)⟩,⟨Z1302,(R Z4850 u76 76),Z1302,Z1302⟩,⟨(R u121 Z2117 121),(R Z5485 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6721 u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z552,Z4334,Z7603,Z552⟩,⟨(R u126 Z1544 126),Z4959,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2347 u125 125),(R Z5660 u120 120),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3373,(R (R Z6841 u92 92) u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z840 65),Z4570,(R Z7831 u99 99),(R u65 Z840 65)⟩,⟨Z1764,(R Z5276 u127 127),Z1764,Z1764⟩,⟨Z2602,(R Z5760 u127 127),Z2602,Z2602⟩,⟨Z3570,(R Z6992 u92 92),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3821,Z7224,(R u84 Z183 84)⟩,⟨Z1112,(R Z4769 u76 76),Z1112,Z1112⟩,⟨(R u7 Z1981 7),(R Z5411 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2827,(R Z5856 u127 127),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z415 65),Z4075,(R (R Z7452 u80 80) u92 92),(R u65 Z415 65)⟩,⟨Z1347,(R Z4868 u76 76),Z1347,Z1347⟩,⟨(R u108 Z2166 108),Z5504,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u121 Z3059 121),Z6751,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z647 u79 79),Z4430,Z7676,(R Z647 u79 79)⟩,⟨Z1612,Z5015,Z1612,Z1612⟩,⟨Z2418,(R Z5686 u127 127),Z2418,Z2418⟩,⟨Z3425,(R Z6866 u99 99),Z3425,Z3425⟩⟩,⟨⟨(R u84 Z892 84),Z4616,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1828,Z5308,Z1828,Z1828⟩,⟨Z2635,Z5781,Z2635,Z2635⟩,⟨Z3641,Z7037,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35910 ok35910)
