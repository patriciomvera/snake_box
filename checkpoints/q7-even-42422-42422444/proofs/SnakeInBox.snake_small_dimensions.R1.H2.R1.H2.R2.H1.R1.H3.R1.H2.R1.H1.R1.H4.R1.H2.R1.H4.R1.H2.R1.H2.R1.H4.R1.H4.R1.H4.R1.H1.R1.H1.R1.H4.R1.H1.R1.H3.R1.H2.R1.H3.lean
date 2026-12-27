import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s31154 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 104463939911706) (lf 57349)) (node (lf 10805829783) (lf 7084252369413516525592) (lf 10805829783) (lf 10805829783)) (node (lf 12953575585) (lf 1008905279020531764) (lf 12953575585) (lf 12953575585)) (node (lf 15504007363) (lf 1103475377126588436) (lf 15504007363) (lf 15504007363))) (node (node (lf 1138699) (lf 3539321) (lf 7969885257028256448574) (lf 1138699)) (node (lf 125905692565667) (lf 9150539907251877609496) (lf 125905692565667) (lf 125905692565667)) (node (lf 12101532535098123534404) (lf 1116992771199664182) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16175145189) (lf 7305541231908302716936) (lf 16175145189) (lf 16175145189))) (node (node (lf 1812127763) (lf 1026915279751708683) (lf 1812127763) (lf 1812127763)) (node (lf 1062946280693858444) (lf 1035913683047874588) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531272257522515988) (lf 981890277923422272) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1666396739890462770) (lf 96766150443016) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 48929945329673) (lf 139647305891898) (lf 48929945329673) (lf 48929945329673)) (node (lf 11437512784544503578662) (lf 8855301941074556616748) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066907) (lf 1080990361923141704) (lf 122610245066907) (lf 122610245066907)) (node (lf 3318163) (lf 82473304375316) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597575) (lf 3342667) (lf 107762877497376) (lf 1597575)) (node (lf 53330676293657) (lf 8855211858086892765208) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235342531) (lf 8486457135990288580660) (lf 15235342531) (lf 15235342531)) (node (lf 9003074085041039229092) (lf 16442982432) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 95117487743109) (lf 702645113813434392) (lf 8781623064364780814404) (lf 95117487743109)) (node (lf 10847144907794593103878) (lf 7527046286976412385308) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8043708269824413548682) (lf 918839882200645690) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974509) (lf 6124994647185017716744) (lf 1974509) (lf 1974509))) (node (node (lf 29138736029701) (lf 98965375221812) (lf 29138736029701) (lf 29138736029701)) (node (lf 11745452199) (lf 9150566931048665137180) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834291348) (lf 8855392024062220468288) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023543) (lf 8191246156226359771144) (lf 2023543) (lf 2023543))) (node (node (lf 7969714099905612644488) (lf 119856096297032) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1581237) (lf 8855355984270085161004) (lf 1581237) (lf 1581237)) (node (lf 14832738461) (lf 9150593983432754987092) (lf 14832738461) (lf 14832738461)) (node (lf 3293455) (lf 87970862596116) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483200005) (lf 3375457) (lf 7969876235535350530084) (lf 2483200005)) (node (lf 123705863905425) (lf 9371765728147973521432) (lf 123705863905425) (lf 123705863905425)) (node (lf 125908377182403) (lf 8855473082258443518004) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407277777095) (lf 1103509463463952426) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81605370723245044590002182) (lf 954846693215076376) (lf 8560289168072744091736) (lf 81605370723245044590002182)) (node (lf 1351817) (lf 9150395794262824747036) (lf 1351817) (lf 1351817)) (node (lf 1062970472097464460) (lf 136347495497786) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13503584176538181550126) (lf 8191047997842755108872) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 99516339626117) (lf 1116991672963498036) (lf 99516339626117) (lf 99516339626117)) (node (lf 16174686383) (lf 810742495758942252) (lf 16174686383) (lf 16174686383)) (node (lf 1108004269683425430) (lf 9371981922920320254016) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2039929) (lf 82472767504396) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 1008922873824018516) (lf 1286173) (lf 1286173)) (node (lf 483373) (lf 7084369478396991160372) (lf 483373) (lf 483373)) (node (lf 14967070927) (lf 9372063005305799114848) (lf 14967070927) (lf 14967070927)) (node (lf 3277083) (lf 122055723565076) (lf 3277083) (lf 3277083)))) (node (node (node (lf 188423) (lf 3375473) (lf 8560181056392919564330) (lf 188423)) (node (lf 15235063971) (lf 8855301930079440338968) (lf 15235063971) (lf 15235063971)) (node (lf 12027736546106405347334) (lf 864791188845625398) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 62129454243941) (lf 1103509465343000646) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1187857) (lf 85771235688476) (lf 1187857) (lf 1187857)) (node (lf 26941055131661) (lf 1144000075715264540) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 1144034160575987770) (lf 6107603027) (lf 6107603027)) (node (lf 1974385) (lf 7231871349203642138632) (lf 1974385) (lf 1974385))) (node (node (lf 10256632915856606773254) (lf 9328721978) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12148170915) (lf 94562832302124) (lf 12148170915) (lf 12148170915)) (node (lf 14564368537) (lf 1080980466318344264) (lf 14564368537) (lf 14564368537)) (node (lf 1720444884563640382) (lf 8560027917512914272268) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 990879889489084564) (lf 1144037459715145824) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 140200686117047) (lf 1080962874132086836) (lf 140200686117047) (lf 140200686117047)) (node (lf 123710025179297) (lf 1103489669972656136) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162411) (lf 7231979443291280621590) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548871) (lf 3211591) (lf 7969876230037792391194) (lf 548871)) (node (lf 12819095707) (lf 8412417942723020161048) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 1116991671688036404) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1103490770289606676) (lf 1876069) (lf 1876069))) (node (node (lf 614411) (lf 3359103) (lf 122058542137406) (lf 614411)) (node (lf 15369347237) (lf 8486511163792654336024) (lf 15369347237) (lf 15369347237)) (node (lf 1663051) (lf 9150539923744552026166) (lf 1663051) (lf 1663051)) (node (lf 16040960203) (lf 5534689829625983565832) (lf 16040960203) (lf 16040960203))) (node (node (lf 10403094675) (lf 1080958476085461003) (lf 10403094675) (lf 10403094675)) (node (lf 4228259887) (lf 7822338307344378200092) (lf 4228259887) (lf 4228259887)) (node (lf 119311307530437) (lf 1080969471201968192) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007219) (lf 104462731952136) (lf 2007219) (lf 2007219))) (node (node (lf 88520954929289) (lf 1008911876090232839) (lf 88520954929289) (lf 88520954929289)) (node (lf 12282388631) (lf 954857684640268332) (lf 12282388631) (lf 12282388631)) (node (lf 999920078253801626) (lf 1144046255204073544) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3383707) (lf 5903651739295679725588) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 3490125) (lf 118757993938976) (lf 1335443)) (node (lf 106113677910173) (lf 7084360455804573614104) (lf 106113677910173) (lf 106113677910173)) (node (lf 1613893) (lf 8412697181293080428596) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1103478676735262756) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049477) (lf 810731499300257799) (lf 118760544075846) (lf 95118293049477)) (node (lf 15503581351) (lf 9150359765465805717532) (lf 15503581351) (lf 15503581351)) (node (lf 1495237412451287052) (lf 1026926274868150330) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177957) (lf 7305586267904576503816) (lf 16175177957) (lf 16175177957))) (node (node (lf 83417800140907063963435012) (lf 954862086377865268) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452263) (lf 8486529180390187106332) (lf 16040452263) (lf 16040452263)) (node (lf 14967054535) (lf 9150566950839874437184) (lf 14967054535) (lf 14967054535)) (node (lf 8523800679) (lf 118756383326216) (lf 8523800679) (lf 8523800679))) (node (node (lf 85232590831888008332066826) (lf 126452897726536) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581209) (lf 8412670155297269645356) (lf 1581209) (lf 1581209)) (node (lf 69825498701855) (lf 9150611997831264501844) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227925) (lf 90169885884436) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 8560262117887677497380) (lf 10000343173)) (node (lf 8264866511433774596240) (lf 954846689523875864) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 125908377182341) (lf 9372026952319524274228) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526599) (lf 1103509463866605616) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433745) (lf 1035911486239457304) (lf 1433745) (lf 1433745)) (node (lf 1908913) (lf 819740898920677404) (lf 1908913) (lf 1908913)) (node (lf 5302214727) (lf 1008918473160097850) (lf 5302214727) (lf 5302214727)) (node (lf 16175194287) (lf 7969714090555602108424) (lf 16175194287) (lf 16175194287))) (node (node (lf 6641530511650192507012) (lf 100064886734902) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16174686381) (lf 8264952087519248678956) (lf 16174686381) (lf 16174686381)) (node (lf 53332287332425) (lf 954875276826345544) (lf 53332287332425) (lf 53332287332425)) (node (lf 206716307046488) (lf 84671790792716) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 18143888187405) (lf 1117009264881107028) (lf 18143888187405) (lf 18143888187405)) (node (lf 532509) (lf 8264961099116549947444) (lf 532509) (lf 532509)) (node (lf 140202699612319) (lf 9150666049822886068324) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244321) (lf 5903651740395191353366) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1237127) (lf 3482023) (lf 8560145030894435418160) (lf 1237127)) (node (lf 12013887651) (lf 954846689523990552) (lf 12013887651) (lf 12013887651)) (node (lf 15503843527) (lf 8265006136212335362102) (lf 15503843527) (lf 15503843527)) (node (lf 62129454243913) (lf 16443441240) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 2214731785) (lf 1035913685262712860) (lf 2214731785) (lf 2214731785)) (node (lf 3288702989) (lf 8043645193033766928412) (lf 3288702989) (lf 3288702989)) (node (lf 14295916739) (lf 1117015860944044090) (lf 14295916739) (lf 14295916739)) (node (lf 132507192107241) (lf 7969741112153366380552) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282159251) (lf 119856096297018) (lf 12282159251) (lf 12282159251)) (node (lf 819754100241744018) (lf 1008900880973905964) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 136904298930389) (lf 1026940568519524424) (lf 136904298930389) (lf 136904298930389)) (node (lf 140203773386943) (lf 8560081960708442816524) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1302559) (lf 1117018060974129252) (lf 1302559) (lf 1302559)) (node (lf 140200551833759) (lf 7527136372163099492404) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709958095008) (lf 1103466580496564236) (lf 123709958095008) (lf 123709958095008)) (node (lf 3178801) (lf 107762206408726) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 8560262112390119358490) (lf 77978150488493595035746308)) (node (lf 14966841503) (lf 9371648634557661675544) (lf 14966841503) (lf 14966841503)) (node (lf 5570617411) (lf 8265060178308352278580) (lf 5570617411) (lf 5570617411)) (node (lf 1603338648727339044) (lf 1103478675795738646) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1663115) (lf 3506559) (lf 8781623061066245931070) (lf 1663115)) (node (lf 99517413499013) (lf 8855464059666025971736) (lf 99517413499013) (lf 99517413499013)) (node (lf 12175256455500754599946) (lf 9150593966940080570422) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040878251) (lf 7231790284410349322248) (lf 16040878251) (lf 16040878251))) (node (node (lf 12013723795) (lf 819754091852234763) (lf 12013723795) (lf 12013723795)) (node (lf 7449468971) (lf 9150503880653881835548) (lf 7449468971) (lf 7449468971)) (node (lf 121510599237829) (lf 8043699256020504772672) (lf 121510599237829) (lf 121510599237829)) (node (lf 1859795) (lf 7305793433487435923464) (lf 1859795) (lf 1859795))) (node (node (lf 88520954912905) (lf 1035933476740448320) (lf 88520954912905) (lf 88520954912905)) (node (lf 16577388695) (lf 1035922479140896812) (lf 16577388695) (lf 16577388695)) (node (lf 14832853205) (lf 9371927886321861476428) (lf 14832853205) (lf 14832853205)) (node (lf 3293449) (lf 84672327663636) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3490133) (lf 8560054952304818077732) (lf 1089541)) (node (lf 123708011454623) (lf 8264952076524132401176) (lf 123708011454623) (lf 123708011454623)) (node (lf 46734412161093) (lf 8486511179185817124916) (lf 46734412161093) (lf 46734412161093)) (node (lf 56631493189671) (lf 1103509463061299236) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 6346382602072256233604) (lf 83571943882776) (lf 122059347443786) (lf 6346382602072256233604)) (node (lf 11879637157) (lf 810733699665920028) (lf 11879637157) (lf 11879637157)) (node (lf 121509793849541) (lf 1144019866924613690) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906676909) (lf 8191029983444245594120) (lf 15906676909) (lf 15906676909))) (node (node (lf 117108257235091) (lf 1026919680415924276) (lf 117108257235091) (lf 117108257235091)) (node (lf 11215908654132681342992) (lf 8855473069064303984668) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14564253847) (lf 9150593972437638709312) (lf 14564253847) (lf 14564253847)) (node (lf 16712130791) (lf 8560262102494514708488) (lf 16712130791) (lf 16712130791))) (node (node (lf 120407194837147) (lf 136348770959432) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341787) (lf 9371900847131911159852) (lf 4228341787) (lf 4228341787)) (node (lf 15101321435) (lf 9372026969911710318676) (lf 15101321435) (lf 15101321435)) (node (lf 3277079) (lf 7231979442191768993812) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074117765) (lf 3391845) (lf 7969876236634862157862) (lf 11074117765)) (node (lf 8265006124671490523280) (lf 1080947480969297944) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1026937276495052932) (lf 918834384642457654) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135805189808295) (lf 1103509464806129726) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695883) (lf 774704907143184412) (lf 1695883) (lf 1695883)) (node (lf 90067113590792198824411146) (lf 85766739279900) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 1008922871206674490) (lf 7449862223) (lf 7449862223)) (node (lf 17114718439) (lf 7010501413119470108680) (lf 17114718439) (lf 17114718439))) (node (node (lf 7822230220957683957892) (lf 1026920779927552054) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16174817457) (lf 9150395803058917769260) (lf 16174817457) (lf 16174817457)) (node (lf 48933972287513) (lf 1035940071326974024) (lf 48933972287513) (lf 48933972287513)) (node (lf 1121531563521933528) (lf 7231844329804901122060) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 121506840682651) (lf 1026940571136852058) (lf 121506840682651) (lf 121506840682651)) (node (lf 11658630516849915559964) (lf 864790088797077556) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1843297) (lf 1103458883646619656) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 87970996813846) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40133852209157) (lf 3424627) (lf 118759067680816) (lf 40133852209157)) (node (lf 55528894341157) (lf 1116976278525247512) (lf 55528894341157) (lf 55528894341157)) (node (lf 40136939708425) (lf 9150449851752004452406) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500738633) (lf 1103509466550960216) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10805715085) (lf 1116978478823964700) (lf 10805715085) (lf 10805715085)) (node (lf 95119232770189) (lf 8855301932278463594524) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728659) (lf 1144039658134208570) (lf 1728659) (lf 1728659)) (node (lf 132507124990128) (lf 7231889363602151653384) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 18143619768341) (lf 125353654517818) (lf 18143619768341) (lf 18143619768341)) (node (lf 12148170917) (lf 1116987273641410604) (lf 12148170917) (lf 12148170917)) (node (lf 52232909905947) (lf 1026943867054456904) (lf 52232909905947) (lf 52232909905947)) (node (lf 140203706269886) (lf 7969876222341210996748) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 6375612447) (lf 1080990363735162982) (lf 6375612447) (lf 6375612447)) (node (lf 1144019871287591070) (lf 8412580087702768582708) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 6913040483) (lf 1103475376589717516) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 127553416003606) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 7231979448788838760480) (lf 1335429)) (node (lf 35736342732825) (lf 774702703623634968) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161584323) (lf 9150503893848021368884) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 1103509462121775126) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 80999653353768227677749252) (lf 112159246352395) (lf 8560199085085080240196) (lf 80999653353768227677749252)) (node (lf 8412526040113556504708) (lf 6641602571436743295004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698520779) (lf 9371981917422762115126) (lf 14698520779) (lf 14698520779)) (node (lf 130857723248810) (lf 8191020976244990836744) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1220629) (lf 864790088797028363) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 8486457122796149047324) (lf 11879702699) (lf 11879702699)) (node (lf 9003002018649834406084) (lf 9150503900445091135552) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2040053) (lf 8781532959386884407304) (lf 2040053) (lf 2040053))) (node (node (lf 10805780617) (lf 112159246352456) (lf 10805780617) (lf 10805780617)) (node (lf 1581239) (lf 7822338316140471222316) (lf 1581239) (lf 1581239)) (node (lf 15101305037) (lf 9371981929517390020684) (lf 15101305037) (lf 15101305037)) (node (lf 3162383) (lf 7010483405318030360596) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630585349) (lf 3211615) (lf 104464611000356) (lf 4630585349)) (node (lf 106113677893777) (lf 9150395792063801491480) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042086981) (lf 8486529193584326639668) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 1103500667102363686) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7527046286980775231620) (lf 83572212432920) (lf 127557845188696) (lf 7527046286980775231620)) (node (lf 1368201) (lf 8264952078723155656732) (lf 1368201) (lf 1368201)) (node (lf 130305886822541) (lf 123151745351738) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574799) (lf 7231817306008113594376) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 99516339658901) (lf 1080962874132037643) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702701) (lf 9372062967922403770396) (lf 11879702701) (lf 11879702701)) (node (lf 14966907031) (lf 9150611986836148224064) (lf 14966907031) (lf 14966907031)) (node (lf 17114783927) (lf 7453151215494289850380) (lf 17114783927) (lf 17114783927))) (node (node (lf 8043492070650799079562) (lf 1026932874555457612) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 32439015923739) (lf 9371972904725949218860) (lf 32439015923739) (lf 32439015923739)) (node (lf 17114603743) (lf 9150612004428334268512) (lf 17114603743) (lf 17114603743)) (node (lf 3490073) (lf 7969876226739257507860) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221798021) (lf 3457383) (lf 8560262118987189125158) (lf 13221798021)) (node (lf 3422871587) (lf 7822284261949826400280) (lf 3422871587) (lf 3422871587)) (node (lf 56630151028807) (lf 1035927976698921014) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076843046387410583718) (lf 1103503967650562116) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1433759) (lf 85765799510023) (lf 1433759) (lf 1433759)) (node (lf 11745452195) (lf 1008892084880883740) (lf 11745452195) (lf 11745452195)) (node (lf 14966972615) (lf 1144030862041055290) (lf 14966972615) (lf 14966972615)) (node (lf 17114718383) (lf 90169080578056) (lf 17114718383) (lf 17114718383))) (node (node (lf 30238650343447) (lf 105557411708935) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466419) (lf 819749695013699628) (lf 1466419) (lf 1466419)) (node (lf 66526963769369) (lf 981901273039798344) (lf 66526963769369) (lf 66526963769369)) (node (lf 16376496348) (lf 7969714092754625363980) (lf 16376496348) (lf 16376496348))) (node (node (lf 88521223348365) (lf 1035951068658057312) (lf 88521223348365) (lf 88521223348365)) (node (lf 69823350956087) (lf 981883680853540916) (lf 69823350956087) (lf 69823350956087)) (node (lf 1585320401457315872) (lf 1103472077786349576) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227943) (lf 7305649325995941199894) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740205138888510980100) (lf 3424633) (lf 7969876249829001691198) (lf 9740205138888510980100)) (node (lf 11611185315) (lf 8265096191712208519192) (lf 11611185315) (lf 11611185315)) (node (lf 57730333745221) (lf 981884780365283382) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257893) (lf 5903588682303826657288) (lf 15638257893) (lf 15638257893))) (node (node (lf 11879587985) (lf 94567328596012) (lf 11879587985) (lf 11879587985)) (node (lf 792728653582860428) (lf 954848888547246108) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933972369429) (lf 1144046255204073530) (lf 48933972369429) (lf 48933972369429)) (node (lf 974931) (lf 7010555456314998652936) (lf 974931) (lf 974931))) (node (node (lf 48930482233367) (lf 136347495383051) (lf 48930482233367) (lf 48930482233367)) (node (lf 1499191) (lf 7822284272944942678060) (lf 1499191) (lf 1499191)) (node (lf 1558297154224275482) (lf 1035953265466703944) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227907) (lf 8560262104693537964044) (lf 3227907) (lf 3227907))) (node (node (lf 4228112407) (lf 1144050654123114616) (lf 4228112407) (lf 4228112407)) (node (lf 4362592305) (lf 9371810779537410097204) (lf 4362592305) (lf 4362592305)) (node (lf 1876195) (lf 1103509461450686476) (lf 1876195) (lf 1876195)) (node (lf 3424567) (lf 7305631313796454940698) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3506497) (lf 8191210137324945391642) (lf 155653)) (node (lf 12819112095) (lf 702645109585575960) (lf 12819112095) (lf 12819112095)) (node (lf 106115691323553) (lf 1026919677798449204) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 1103478675661520916) (lf 15504007331) (lf 15504007331))) (node (node (lf 106507) (lf 3187075) (lf 8560181067388035842110) (lf 106507)) (node (lf 125906229436579) (lf 9371900836136794882072) (lf 125906229436579) (lf 125906229436579)) (node (lf 99135754527523827993837576) (lf 1144014369366540342) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16712016101) (lf 7453115184498247565320) (lf 16712016101) (lf 16712016101))) (node (node (lf 3422740499) (lf 1026915282369413164) (lf 3422740499) (lf 3422740499)) (node (lf 1433647) (lf 1080949679992668188) (lf 1433647) (lf 1433647)) (node (lf 12544182333624451366932) (lf 1008911876090298432) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023669) (lf 7231979435594699227144) (lf 2023669) (lf 2023669))) (node (node (lf 10330573015638421438472) (lf 105562176553024) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 11437512784544503578646) (lf 9150449846254446313516) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245001371) (lf 1117019159478976584) (lf 122610245001371) (lf 122610245001371)) (node (lf 3482023) (lf 7969669061156398088212) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204363) (lf 3391821) (lf 7969876233336327274528) (lf 1204363)) (node (lf 87045020344130017658339344) (lf 9150359763266782461976) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14161633475) (lf 8855392017465150701620) (lf 14161633475) (lf 14161633475)) (node (lf 9003056068993060733092) (lf 1103500666699710496) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 95118293082253) (lf 702645114081869848) (lf 8560289157077627813956) (lf 95118293082253)) (node (lf 88859811120685952352403462) (lf 7822194192156302082076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 954868679756480570) (lf 1679437) (lf 1679437)) (node (lf 1941733) (lf 6272568599774962565128) (lf 1941733) (lf 1941733))) (node (node (lf 46732801155093) (lf 918833285130780683) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226795) (lf 8412724189696705167388) (lf 12819226795) (lf 12819226795)) (node (lf 14967054547) (lf 9150539929242110165056) (lf 14967054547) (lf 14967054547)) (node (lf 8523817079) (lf 8781541966586139164680) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269787) (lf 123154362794056) (lf 1269787) (lf 1269787)) (node (lf 12953493657) (lf 9150503889449974857772) (lf 12953493657) (lf 12953493657)) (node (lf 1826911) (lf 9371954912317672259668) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 7969714097152671875092) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 108862657576996) (lf 4630683653)) (node (lf 123708011454617) (lf 864774695634288664) (lf 123708011454617) (lf 123708011454617)) (node (lf 125908377247941) (lf 9150620987438333214772) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407277777063) (lf 1103489672657010736) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1187979) (lf 1008889888475185176) (lf 1187979) (lf 1187979)) (node (lf 1908901) (lf 9371756723147742019612) (lf 1908901) (lf 1908901)) (node (lf 8707854107422429315212) (lf 139646433034298) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194343) (lf 7231844327605877866504) (lf 16175194343) (lf 16175194343))) (node (node (lf 117108525670533) (lf 1144013269854748679) (lf 117108525670533) (lf 117108525670533)) (node (lf 132504104607919) (lf 7527082324569524437036) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108007568620961942) (lf 9150666030031676768320) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 1693419988264484952) (lf 7010456379322219577356) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 18143888236565) (lf 1026937272333533268) (lf 18143888236565) (lf 18143888236565)) (node (lf 483357) (lf 819754093060210740) (lf 483357) (lf 483357)) (node (lf 17114587355) (lf 8855473108646722584676) (lf 17114587355) (lf 17114587355)) (node (lf 3293467) (lf 127553281785876) (lf 3293467) (lf 3293467)))) (node (node (node (lf 319495) (lf 3408241) (lf 127554758180906) (lf 319495)) (node (lf 11476983971) (lf 9150449835259330035736) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106338197510) (lf 7527136373262611120182) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500755045) (lf 1103512763877933126) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1140957193) (lf 954848892238331932) (lf 1140957193) (lf 1140957193)) (node (lf 24741897609229) (lf 864776895194464284) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933443) (lf 1026943867054456890) (lf 5704933443) (lf 5704933443)) (node (lf 62129856913457) (lf 7305658325498614562824) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671562903) (lf 112155286781963) (lf 10671562903) (lf 10671562903)) (node (lf 12148170899) (lf 918828887084318764) (lf 12148170899) (lf 12148170899)) (node (lf 16711950553) (lf 1117009263874179144) (lf 16711950553) (lf 16711950553)) (node (lf 1720444884563509310) (lf 8560054939110678544396) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 990879889489084556) (lf 1035953267949748324) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 140200686117039) (lf 1116991671687921716) (lf 140200686117039) (lf 140200686117039)) (node (lf 123709890961569) (lf 16442785800) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195179) (lf 104463671476246) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286739) (lf 3227975) (lf 8560172040397571784730) (lf 286739)) (node (lf 14966579355) (lf 8486204919017992585240) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 1144013269854912564) (lf 4765294659) (lf 4765294659)) (node (lf 55531981545509) (lf 16442884116) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1155211) (lf 3383707) (lf 127556100358206) (lf 1155211)) (node (lf 12148056197) (lf 8855446045267516456984) (lf 12148056197) (lf 12148056197)) (node (lf 50033081294923) (lf 9371900852629469298742) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040960171) (lf 5682263782215928414216) (lf 16040960171) (lf 16040960171))) (node (node (lf 12013707411) (lf 1080958477897957420) (lf 12013707411) (lf 12013707411)) (node (lf 7449485359) (lf 8043699236229295472668) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530389) (lf 1116998268757803072) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023651) (lf 7969849198544423469064) (lf 2023651) (lf 2023651))) (node (node (lf 10805780631) (lf 1008911876090232843) (lf 10805780631) (lf 10805780631)) (node (lf 12819292327) (lf 981879282807144492) (lf 12819292327) (lf 12819292327)) (node (lf 990912328639266970) (lf 1144050653250650184) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178761) (lf 7010456383720266088468) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3391829) (lf 127554087092256) (lf 1597587)) (node (lf 123705863954589) (lf 810731500642664472) (lf 123705863954589) (lf 123705863954589)) (node (lf 46734143692867) (lf 8855419039062914973748) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029942616135) (lf 1103489671851704356) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112710479093893) (lf 810731504870522904) (lf 122059079008326) (lf 112710479093893)) (node (lf 15503646887) (lf 6715425576528734748700) (lf 15503646887) (lf 15503646887)) (node (lf 182524098199564) (lf 1035933474257109050) (lf 182524098199564) (lf 182524098199564)) (node (lf 16175177933) (lf 7453160220494521352200) (lf 16175177933) (lf 16175177933))) (node (node (lf 83418980732527781374738436) (lf 981883680853491723) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040583343) (lf 8855464061865049227292) (lf 16040583343) (lf 16040583343)) (node (lf 16577716441) (lf 9371927879724791709760) (lf 16577716441) (lf 16577716441)) (node (lf 8523800631) (lf 122054918258696) (lf 8523800631) (lf 8523800631))) (node (node (lf 85232590957989897477251082) (lf 126453166161992) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 2040001) (lf 8486457131592242069548) (lf 2040001) (lf 2040001)) (node (lf 12913153249393756454942) (lf 9371972926716181774420) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293461) (lf 91269397528596) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 104464745218086) (lf 11074084997)) (node (lf 8265006124671624773784) (lf 981868287690752024) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1026937276964839618) (lf 9372062981116543303732) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 127008828350631) (lf 1103512762401538096) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695889) (lf 1080947482513244184) (lf 1695889) (lf 1695889)) (node (lf 1908873) (lf 9150404801462079504412) (lf 1908873) (lf 1908873)) (node (lf 6375989323) (lf 1080976068271767610) (lf 6375989323) (lf 6375989323)) (node (lf 140203907735783) (lf 8191075019440519381000) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7822122132367603810436) (lf 864791193073483830) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751766673) (lf 8412526040109193527340) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769429) (lf 981896874993221704) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130793) (lf 7969687071156861091852) (lf 16712130793) (lf 16712130793))) (node (node (lf 2214830101) (lf 1117009265149542484) (lf 2214830101) (lf 2214830101)) (node (lf 434221) (lf 8412535051706494795828) (lf 434221) (lf 434221)) (node (lf 17114587343) (lf 9372026978707803340900) (lf 17114587343) (lf 17114587343)) (node (lf 3277089) (lf 7010456384819777716246) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1368199) (lf 3506545) (lf 107763951239216) (lf 1368199)) (node (lf 15235113123) (lf 1008889885857742872) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177349128326) (lf 8412580088802280210486) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500755017) (lf 16443490398) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3288473609) (lf 1035913683047514123) (lf 3288473609) (lf 3288473609)) (node (lf 3020201997) (lf 8265006121918684200988) (lf 3020201997) (lf 3020201997)) (node (lf 14295916691) (lf 1144037459110920250) (lf 14295916691) (lf 14295916691)) (node (lf 132507192074417) (lf 8191102041038283653128) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12282224791) (lf 123154631229498) (lf 12282224791) (lf 12282224791)) (node (lf 1482805) (lf 1026915279751823404) (lf 1482805) (lf 1482805)) (node (lf 123709622493337) (lf 1035947767908483144) (lf 123709622493337) (lf 123709622493337)) (node (lf 140204243271902) (lf 7969849200743446724620) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 2214846491) (lf 1117018061242564708) (lf 2214846491) (lf 2214846491)) (node (lf 864796144030826654) (lf 7822284277342989189172) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709958062240) (lf 1103469879031496716) (lf 123709958062240) (lf 123709958062240)) (node (lf 3211569) (lf 108861718052886) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1106053) (lf 3408201) (lf 90170691190816) (lf 1106053)) (node (lf 8191210140627843104918) (lf 6641602569237720039448) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6644359235) (lf 8412634130898297126964) (lf 6644359235) (lf 6644359235)) (node (lf 1603338648727093284) (lf 1103489670912180246) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1155085) (lf 83571943604235) (lf 108864805060676) (lf 1155085)) (node (lf 125906229502117) (lf 9150611964845915668504) (lf 125906229502117) (lf 125906229502117)) (node (lf 120410416455883) (lf 9371954895824997842998) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040681643) (lf 7305577260705321746440) (lf 16040681643) (lf 16040681643))) (node (node (lf 12013756563) (lf 98959939239947) (lf 12013756563) (lf 12013756563)) (node (lf 4228243495) (lf 9371864809538799108124) (lf 4228243495) (lf 4228243495)) (node (lf 121510599237781) (lf 8265060184905422045248) (lf 121510599237781) (lf 121510599237781)) (node (lf 1859763) (lf 7453367386077380771848) (lf 1859763) (lf 1859763))) (node (node (lf 10805780629) (lf 1080969473014235200) (lf 10805780629) (lf 10805780629)) (node (lf 9076653868811560468630) (lf 1080958476085690412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853197) (lf 8855464088253328293964) (lf 14832853197) (lf 14832853197)) (node (lf 3178765) (lf 7969687075554907602964) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3391835) (lf 7010555471708161441828) (lf 872488965)) (node (lf 88521223381137) (lf 8412526029114077249560) (lf 88521223381137) (lf 88521223381137)) (node (lf 55530505183301) (lf 8855446060660679245876) (lf 55530505183301) (lf 55530505183301)) (node (lf 65428391780423) (lf 1103478676869480486) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 7526974222789667537028) (lf 83572212318232) (lf 127556905664586) (lf 7526974222789667537028)) (node (lf 1368229) (lf 7527082315773431414812) (lf 1368229) (lf 1368229)) (node (lf 130305886871749) (lf 112155286896698) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906480301) (lf 8559964864919107715080) (lf 15906480301) (lf 15906480301))) (node (node (lf 99516339626131) (lf 1035926879402246196) (lf 99516339626131) (lf 99516339626131)) (node (lf 11216124835161333678124) (lf 9371981903129110954012) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16577667223) (lf 9371954901322555981888) (lf 16577667223) (lf 16577667223)) (node (lf 2040055) (lf 5903624713299868942348) (lf 2040055) (lf 2040055))) (node (node (lf 120407060603027) (lf 954875280248963148) (lf 120407060603027) (lf 120407060603027)) (node (lf 3959840795) (lf 8412697176895033917484) (lf 3959840795) (lf 3959840795)) (node (lf 123710025195727) (lf 9372062998708729348180) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293463) (lf 104463537258516) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221601413) (lf 3424613) (lf 108862791794726) (lf 13221601413)) (node (lf 2617548835) (lf 1116976278525132824) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 954863182198292534) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266394310) (lf 1103490773510832196) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1302663) (lf 810733698323546119) (lf 1302663) (lf 1302663)) (node (lf 10994466657705893576714) (lf 918820090991296540) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893198023) (lf 1035944469373550650) (lf 13893198023) (lf 13893198023)) (node (lf 16040911055) (lf 7231862342004387381256) (lf 16040911055) (lf 16040911055))) (node (node (lf 7822230220957885309060) (lf 1035927979182309430) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16174686353) (lf 9371756731943835041836) (lf 16174686353) (lf 16174686353)) (node (lf 66526426865689) (lf 1080976068271767624) (lf 66526426865689) (lf 66526426865689)) (node (lf 2007277) (lf 7305631306099873546252) (lf 2007277) (lf 2007277))) (node (node (lf 86322065875085) (lf 1035947767908483083) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 98960878813236) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 1103463281693196296) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309861) (lf 7969714098252183502870) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 8560262124484747264048) (lf 40133852274697)) (node (lf 10773132750418740527108) (lf 1143997876692123672) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57730333745223) (lf 9371810780636921724982) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642313) (lf 1103509466953613406) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11879456909) (lf 810742494416699403) (lf 11879456909) (lf 11879456909)) (node (lf 130303739125925) (lf 9150449837458353291292) (lf 130303739125925) (lf 130303739125925)) (node (lf 14698569923) (lf 1117019159478976570) (lf 14698569923) (lf 14698569923)) (node (lf 132507124957360) (lf 7305676339897124077576) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 13745439023113) (lf 126450682773515) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148170901) (lf 1144008871808286764) (lf 12148170901) (lf 12148170901)) (node (lf 52232909840411) (lf 1080987063388209224) (lf 52232909840411) (lf 52232909840411)) (node (lf 1148553160883421374) (lf 108861046964236) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 2080595991) (lf 1117019160485757030) (lf 2080595991) (lf 2080595991)) (node (lf 9371810785588483047582) (lf 8486367063997741006900) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6778806339) (lf 1103478675124649996) (lf 6778806339) (lf 6778806339)) (node (lf 3522869) (lf 8560289131788860375062) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 104464342564896) (lf 1597573)) (node (lf 53328528777241) (lf 7527046284777389129752) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235326147) (lf 9371864822732938641460) (lf 15235326147) (lf 15235326147)) (node (lf 130307766132933) (lf 1103469879971020826) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 81000833945388945089052676) (lf 123154362793995) (lf 118760409858116) (lf 81000833945388945089052676)) (node (lf 1368103) (lf 774704901707366428) (lf 1368103) (lf 1368103)) (node (lf 13893198019) (lf 9372026953419035902006) (lf 13893198019) (lf 13893198019)) (node (lf 130857723052202) (lf 8559955857719852957704) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 29138736029715) (lf 864790093830291508) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702695) (lf 8855392004271011168284) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834406036) (lf 9371864829330008408128) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007269) (lf 7453376393276635529224) (lf 2007269) (lf 2007269))) (node (node (lf 119307817394313) (lf 112159514787912) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953510041) (lf 8265060173910305767468) (lf 12953510041) (lf 12953510041)) (node (lf 15101304989) (lf 8412724220483030745172) (lf 15101304989) (lf 15101304989)) (node (lf 3211535) (lf 7231844334202947633172) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409392645) (lf 3244383) (lf 7969849213937586257956) (lf 1409392645)) (node (lf 123705863938193) (lf 9371756720948718764056) (lf 123705863938193) (lf 123705863938193)) (node (lf 55530505150469) (lf 8855464075059188760628) (lf 55530505150469) (lf 55530505150469)) (node (lf 131407277777123) (lf 1103509463195516966) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 647179) (lf 918817895927611416) (lf 130856380121176) (lf 647179)) (node (lf 1908903) (lf 8412526031313100505116) (lf 1908903) (lf 1908903)) (node (lf 1062970472097464516) (lf 125351037042746) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826572574767) (lf 7305604282303086018568) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117108525703317) (lf 1080962875944468532) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751783085) (lf 6715425585324827770924) (lf 106114751783085) (lf 106114751783085)) (node (lf 1108007568621060294) (lf 9371972915721065496640) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2023655) (lf 81373255860236) (lf 2023655) (lf 2023655))) (node (node (lf 981871590655615114) (lf 1035940071326973963) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 11584834533905444192282) (lf 9371981911925203976236) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101321375) (lf 9371972933313251541088) (lf 15101321375) (lf 15101321375)) (node (lf 3522841) (lf 108861583835156) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7231862348606289805445) (lf 3244399) (lf 8560081977201117233194) (lf 7231862348606289805445)) (node (lf 6644097059) (lf 8043645190834743672856) (lf 6644097059) (lf 6644097059)) (node (lf 12027628456416746422278) (lf 1080963973643714614) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 9076870068535266164902) (lf 1103509465208782916) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695903) (lf 85765799510027) (lf 1695903) (lf 1695903)) (node (lf 783720904639398026) (lf 1026906483658801180) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714439) (lf 1026940568519524410) (lf 16040714439) (lf 16040714439)) (node (lf 140203773452495) (lf 8191093033839028895752) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 84022336846697872777953286) (lf 105557411708939) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691421747) (lf 7527091331768779194412) (lf 3691421747) (lf 3691421747)) (node (lf 66526426767385) (lf 1008922871206674504) (lf 66526426767385) (lf 66526426767385)) (node (lf 2089087) (lf 8560009903114404757516) (lf 2089087) (lf 2089087))) (node (node (lf 121506840682637) (lf 1080987064931844192) (lf 121506840682637) (lf 121506840682637)) (node (lf 69823216705591) (lf 1008905279020417076) (lf 69823216705591) (lf 69823216705591)) (node (lf 193520556769312) (lf 1103473177297993736) (lf 193520556769312) (lf 193520556769312)) (node (lf 3260711) (lf 90170020102166) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9740205143286557491204) (lf 3449251) (lf 8191237178713918963774) (lf 9740205143286557491204)) (node (lf 12148056227) (lf 8412670144302153367576) (lf 12148056227) (lf 12148056227)) (node (lf 48933166948361) (lf 1008906378532159542) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175145191) (lf 6051162634893771505672) (lf 16175145191) (lf 16175145191))) (node (node (lf 792721505079361672) (lf 864785695783780396) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1062946280693907620) (lf 981870486714122268) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 46734814781461) (lf 1144050653250650170) (lf 46734814781461) (lf 46734814781461)) (node (lf 811091) (lf 7231916385199915925512) (lf 811091) (lf 811091))) (node (node (lf 48929945346057) (lf 136348770959418) (lf 48929945346057) (lf 48929945346057)) (node (lf 30239992635415) (lf 8265006130714777223212) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558295504352788506) (lf 1080989262411497544) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3252619) (lf 5682272796012252938260) (lf 3252619) (lf 3252619))) (node (node (lf 6375596055) (lf 6346382606463792283672) (lf 6375596055) (lf 6375596055)) (node (lf 35738356162593) (lf 918833285130944564) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789635) (lf 1103469879568367636) (lf 15369789635) (lf 15369789635)) (node (lf 3522871) (lf 87971265249306) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 8560145018799807512602) (lf 286725)) (node (lf 14966595743) (lf 7822122132363240767512) (lf 14966595743) (lf 14966595743)) (node (lf 12953460897) (lf 1035926877187407924) (lf 12953460897) (lf 12953460897)) (node (lf 1859779) (lf 1103486372243030036) (lf 1859779) (lf 1859779))) (node (node (lf 221195) (lf 3219847) (lf 111063425695806) (lf 221195)) (node (lf 12148121765) (lf 9371927857734559154200) (lf 12148121765) (lf 12148121765)) (node (lf 12101532535098123534344) (lf 8265096208204882935862) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16712081641) (lf 76974940848136) (lf 16712081641) (lf 16712081641))) (node (node (lf 5570224147) (lf 1035922479140667403) (lf 5570224147) (lf 5570224147)) (node (lf 3288719403) (lf 1116978477548503068) (lf 3288719403) (lf 3288719403)) (node (lf 1531270608053633044) (lf 1026926274868215872) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007267) (lf 7305766411889671651336) (lf 2007267) (lf 2007267))) (node (node (lf 10268893333) (lf 105562444988480) (lf 10268893333) (lf 10268893333)) (node (lf 11437512780695877238806) (lf 9371810775139363586092) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999920078253867210) (lf 1144040757645852744) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3514795) (lf 8191029990041315360788) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 3440973) (lf 108862389141536) (lf 1335435)) (node (lf 87046200935750735069642768) (lf 9371720692151699734552) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15235375299) (lf 9150539922645040398388) (lf 15235375299) (lf 15235375299)) (node (lf 9003074083391570215076) (lf 1103509462792863776) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112710479126669) (lf 774702707851493400) (lf 8781695121958818873412) (lf 112710479126669)) (node (lf 12282290339) (lf 8412490002516081475612) (lf 12282290339) (lf 12282290339)) (node (lf 42336231399437) (lf 981890277923356730) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941709) (lf 7010438362724686807048) (lf 1941709) (lf 1941709))) (node (node (lf 46732801187861) (lf 954862082686615559) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452267) (lf 9150593952646429409308) (lf 16040452267) (lf 16040452267)) (node (lf 14564352199) (lf 9371900858127027437632) (lf 14564352199) (lf 14564352199)) (node (lf 8121147495) (lf 111059801817096) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738724379) (lf 125353386082376) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482905) (lf 9371864818334892130348) (lf 1482905) (lf 1482905)) (node (lf 69825498701915) (lf 8486529211176512684116) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178773) (lf 8191075026037589147668) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630814725) (lf 3440993) (lf 8560181053094384680996) (lf 4630814725)) (node (lf 123708011454609) (lf 83567716024344) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111747289221) (lf 9371981916323250487348) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805324288199) (lf 16443113520) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1187975) (lf 1026904284635267079) (lf 1187975) (lf 1187975)) (node (lf 15637717129) (lf 819740897981153308) (lf 15637717129) (lf 15637717129)) (node (lf 1062970472097415308) (lf 954875276826345530) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17114734831) (lf 7305631303900850290696) (lf 17114734831) (lf 17114734831))) (node (node (lf 117110136348821) (lf 1144013269854748683) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953460909) (lf 7822230229749414133804) (lf 12953460909) (lf 12953460909)) (node (lf 1108007568218308758) (lf 9372026958916594040896) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 206716307161192) (lf 7231817308207136849932) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 18143888236557) (lf 1035944471588290644) (lf 18143888236557) (lf 18143888236557)) (node (lf 532533) (lf 7527091336166825705524) (lf 532533) (lf 532533)) (node (lf 14967070879) (lf 9150621013826612281444) (lf 14967070879) (lf 14967070879)) (node (lf 3178785) (lf 130851816718356) (lf 3178785) (lf 3178785)))) (node (node (node (lf 581639) (lf 3441009) (lf 104465416306736) (lf 581639)) (node (lf 12013854883) (lf 9371810764144247308312) (lf 12013854883) (lf 12013854883)) (node (lf 13893165251) (lf 7822284278442500816950) (lf 13893165251) (lf 13893165251)) (node (lf 57731273498697) (lf 16443326538) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 2214731789) (lf 1008892087498440732) (lf 2214731789) (lf 2214731789)) (node (lf 3288703013) (lf 7527136358968959959068) (lf 3288703013) (lf 3288703013)) (node (lf 1745107) (lf 1035951066443415610) (lf 1745107) (lf 1745107)) (node (lf 202317723713640) (lf 7453232278088559411208) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 12282175639) (lf 116553870163979) (lf 12282175639) (lf 12282175639)) (node (lf 12282388643) (lf 954857684640153644) (lf 12282388643) (lf 12282388643)) (node (lf 15101272217) (lf 1144030862041055304) (lf 15101272217) (lf 15101272217)) (node (lf 140204310388959) (lf 7010555458514021908492) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 990878240020267148) (lf 1080989262411497483) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 140200686117023) (lf 1144013269854797876) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709958095064) (lf 1103500665089097736) (lf 123709958095064) (lf 123709958095064)) (node (lf 3244331) (lf 7969849206241004863510) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548883) (lf 3260743) (lf 118757591285786) (lf 548883)) (node (lf 12819095703) (lf 8855139800492854706200) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 7822338320538517733428) (lf 5033730115) (lf 5033730115)) (node (lf 57731139018789) (lf 1103500665894404116) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1269899) (lf 3408255) (lf 130854635290686) (lf 1269899)) (node (lf 15369412773) (lf 9150593950447406153752) (lf 15369412773) (lf 15369412773)) (node (lf 99739700883462732043010058) (lf 8855419040162426601526) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906463915) (lf 6124985639985762959368) (lf 15906463915) (lf 15906463915))) (node (node (lf 14161191059) (lf 1116987274648551468) (lf 14161191059) (lf 14161191059)) (node (lf 3154468903) (lf 8412634117704157593628) (lf 3154468903) (lf 3154468903)) (node (lf 121510330785989) (lf 1144019866924679232) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023635) (lf 8191210127429340741640) (lf 2023635) (lf 2023635))) (node (node (lf 10268893321) (lf 1026926277485690944) (lf 10268893321) (lf 10268893321)) (node (lf 12819292311) (lf 1008900880974020652) (lf 12819292311) (lf 12819292311)) (node (lf 999919527894007962) (lf 8855392030659290234956) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211529) (lf 7231817312605183361044) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597603) (lf 3424597) (lf 8560262115688654241824) (lf 1597603)) (node (lf 106113677910169) (lf 7527082313574408159256) (lf 106113677910169) (lf 106113677910169)) (node (lf 55530236715075) (lf 9150566944242804670516) (lf 55530236715075) (lf 55530236715075)) (node (lf 61029942616103) (lf 16443015204) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112711552835717) (lf 810731499300257803) (lf 127556637229126) (lf 112711552835717)) (node (lf 127005875298467) (lf 810733698726395932) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495237412451287052) (lf 1080969471201902650) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177901) (lf 82472499068936) (lf 16175177901) (lf 16175177901))) (node (node (lf 83418980840616371454885892) (lf 1008905281637974068) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1450033) (lf 9150611967044938924060) (lf 1450033) (lf 1450033)) (node (lf 14967054487) (lf 8412724209487914467392) (lf 14967054487) (lf 14967054487)) (node (lf 7986798647) (lf 127552476479496) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590957989897410068490) (lf 131950724382792) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 2039961) (lf 8855392013067104190508) (lf 2039961) (lf 2039961)) (node (lf 12913288357932668928030) (lf 9371981933915436531796) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3162391) (lf 93468420816916) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221568645) (lf 3539297) (lf 7969849215037097885734) (lf 13221568645)) (node (lf 8265006124671624773776) (lf 1008889885857628184) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 954875284410613892) (lf 864791188308705334) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805726941383) (lf 16443228222) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1302667) (lf 1116976279532273688) (lf 1302667) (lf 1302667)) (node (lf 1044931881714614408) (lf 9371765730346996776988) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 6375989319) (lf 1117004865827602490) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735759) (lf 8560009900915381501960) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7822230220957885309074) (lf 1008906381149601846) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 132504104607917) (lf 8486313016404165951532) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287332377) (lf 1008918473160097864) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712130777) (lf 8559982881516640485388) (lf 16712130777) (lf 16712130777))) (node (node (lf 88521223397525) (lf 1144030862041055239) (lf 88521223397525) (lf 88521223397525)) (node (lf 434205) (lf 9150404814656219037748) (lf 434205) (lf 434205)) (node (lf 17114587295) (lf 9372063007504822370404) (lf 17114587295) (lf 17114587295)) (node (lf 3178789) (lf 8191048005539336503318) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1630343) (lf 3359091) (lf 7969876242132420296752) (lf 1630343)) (node (lf 8338730055520019054755) (lf 1026904284635660312) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964805) (lf 8486367065097252634678) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642341) (lf 16443572328) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3288604689) (lf 1080949681804935196) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292645) (lf 8412580074508629049372) (lf 97318390292645) (lf 97318390292645)) (node (lf 1794259) (lf 1080989262411497530) (lf 1794259) (lf 1794259)) (node (lf 132507124990184) (lf 8781397851398063046664) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 6715326495144419672198) (lf 125351036928007) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3557072917) (lf 1035922479140782124) (lf 3557072917) (lf 3557072917)) (node (lf 1117015867454554264) (lf 1117012562409111624) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 140204243271870) (lf 8560145011103226118156) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2214846487) (lf 1144039658134208523) (lf 2214846487) (lf 2214846487)) (node (lf 1144019871287656622) (lf 8043645206227906461748) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 123709823844512) (lf 1103472078054785036) (lf 123709823844512) (lf 123709823844512)) (node (lf 3244337) (lf 8191246163922941165590) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 91270202834976) (lf 1138821)) (node (lf 1318945) (lf 774702702684110872) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 8486421107193269551156) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132963) (lf 16442900502) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 24740957921293) (lf 85770966892555) (lf 8560181070686570725444) (lf 24740957921293)) (node (lf 125905692565637) (lf 9371972893730832941080) (lf 125905692565637) (lf 125905692565637)) (node (lf 13893214411) (lf 8486529194683838267446) (lf 13893214411) (lf 13893214411)) (node (lf 15235375275) (lf 81372987424776) (lf 15235375275) (lf 15235375275))) (node (node (lf 14161240211) (lf 98965375107124) (lf 14161240211) (lf 14161240211)) (node (lf 7449468967) (lf 8265096193911231774748) (lf 7449468967) (lf 7449468967)) (node (lf 119311307415701) (lf 8486421113790339317824) (lf 119311307415701) (lf 119311307415701)) (node (lf 1728691) (lf 107761266884616) (lf 1728691) (lf 1728691))) (node (node (lf 10268876937) (lf 1116998269764829248) (lf 10268876937) (lf 10268876937)) (node (lf 12953510069) (lf 1116987273641525292) (lf 12953510069) (lf 12953510069)) (node (lf 14832853149) (lf 9150611993433217990732) (lf 14832853149) (lf 14832853149)) (node (lf 3195149) (lf 8559982885914686996500) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409359877) (lf 3440987) (lf 8560081973902582349860) (lf 1409359877)) (node (lf 106113677893785) (lf 8486313005409049673752) (lf 106113677893785) (lf 106113677893785)) (node (lf 55531042054213) (lf 9150593965840568942644) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808136231) (lf 1103489671985922086) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7527046280383705464964) (lf 864774700399067160) (lf 8560262138778398425162) (lf 7527046280383705464964)) (node (lf 15637733541) (lf 7822230220953321111580) (lf 15637733541) (lf 15637733541)) (node (lf 112713566560397) (lf 116553870278714) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 5903651732698609958920) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670547) (lf 1035926877187244043) (lf 117108525670547) (lf 117108525670547)) (node (lf 11216124826914795126800) (lf 9150666010240467468316) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14967005383) (lf 8486529200181396406336) (lf 14967005383) (lf 14967005383)) (node (lf 17114783975) (lf 7010429357724455305228) (lf 17114783975) (lf 17114783975))) (node (node (lf 120407194820755) (lf 1008918475777507404) (lf 120407194820755) (lf 120407194820755)) (node (lf 3959775259) (lf 9150593961442522431532) (lf 3959775259) (lf 3959775259)) (node (lf 140202833862875) (lf 9150612001129799385178) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326231) (lf 7969849205141493235732) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074183301) (lf 3457381) (lf 118758396592166) (lf 11074183301)) (node (lf 2885984291) (lf 1143997876692008984) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276964839556) (lf 1008906378532044854) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9076870068535266394278) (lf 16443277380) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1433735) (lf 810733698323546123) (lf 1433735) (lf 1433735)) (node (lf 11745468587) (lf 954848888547131420) (lf 11745468587) (lf 11745468587)) (node (lf 14966972619) (lf 1080980466318344250) (lf 14966972619) (lf 14966972619)) (node (lf 16040911023) (lf 7305649318299359805448) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237015) (lf 1116992772206690358) (lf 1237015) (lf 1237015)) (node (lf 132504104607889) (lf 819749694074175532) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769417) (lf 1117004865827602504) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007261) (lf 7453205258689818394636) (lf 2007261) (lf 2007261))) (node (node (lf 121506572230805) (lf 1117012563684425818) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738356244535) (lf 918833285130829876) (lf 35738356244535) (lf 35738356244535)) (node (lf 193520556818520) (lf 1103464381204840456) (lf 193520556818520) (lf 193520556818520)) (node (lf 3162407) (lf 8191075027137100775446) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9739988966106397196292) (lf 3375481) (lf 7305793463174249873470) (lf 9739988966106397196292)) (node (lf 10773348923200854310916) (lf 7822338305145354944536) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166964745) (lf 918834384642572342) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789404901) (lf 5534653800828964536328) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10805715081) (lf 810742500255236140) (lf 10805715081) (lf 10805715081)) (node (lf 130303739125901) (lf 9371810766343270563868) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698569875) (lf 1144040757645852730) (lf 14698569875) (lf 14698569875)) (node (lf 132506990739632) (lf 7453250292487068925960) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 48929945346069) (lf 126453166161978) (lf 48929945346069) (lf 48929945346069)) (node (lf 12148056213) (lf 864785691287486508) (lf 12148056213) (lf 12148056213)) (node (lf 50033349713947) (lf 1117015860944044104) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162371) (lf 118756651761676) (lf 3162371) (lf 3162371))) (node (node (lf 4228112411) (lf 1117019160754192486) (lf 4228112411) (lf 4228112411)) (node (lf 1144019320927797406) (lf 8855301945472603127860) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6778806307) (lf 16442818572) (lf 6778806307) (lf 6778806307)) (node (lf 3359031) (lf 7010483408616565243930) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204359) (lf 3260747) (lf 7969849211738563002400) (lf 1204359)) (node (lf 53330676293661) (lf 7822194189957278826520) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624729795) (lf 8265096207105371308084) (lf 13624729795) (lf 13624729795)) (node (lf 128108474179749) (lf 1103489671180615706) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 81000834017446539126980612) (lf 125353386082315) (lf 122058944790596) (lf 81000834017446539126980612)) (node (lf 56628540137507) (lf 7084324429206577840156) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698537163) (lf 9372062982216054931510) (lf 14698537163) (lf 14698537163)) (node (lf 129757540335786) (lf 5682272789415183171592) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 29139004497941) (lf 98965106786356) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819243183) (lf 9150539909450900865052) (lf 12819243183) (lf 12819243183)) (node (lf 9002984002601856041108) (lf 8265096213702441074752) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007253) (lf 108860778528776) (lf 2007253) (lf 2007253))) (node (node (lf 14563942553) (lf 116557292929096) (lf 14563942553) (lf 14563942553)) (node (lf 1499289) (lf 8412634126500250615852) (lf 1499289) (lf 1499289)) (node (lf 14832804045) (lf 8486511196778003169364) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 7305631310497920057364) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 8560145024297365651492) (lf 2483134469)) (node (lf 123708011454621) (lf 819738698957897752) (lf 123708011454621) (lf 123708011454621)) (node (lf 117111747289283) (lf 9150611980239078457396) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108608643271) (lf 1103478677137915946) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 385055) (lf 954846692946640920) (lf 127558247841886) (lf 385055)) (node (lf 1450149) (lf 8486313007608072929308) (lf 1450149) (lf 1450149)) (node (lf 990904631520952460) (lf 126450682888250) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826438291503) (lf 7453178234893030866952) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117108257235077) (lf 1116991672695062580) (lf 117108257235077) (lf 117108257235077)) (node (lf 132503030849709) (lf 810742494819418156) (lf 132503030849709) (lf 132503030849709)) (node (lf 999917878626533526) (lf 8855473088855513284672) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 16577781943) (lf 7969660049559096819724) (lf 16577781943) (lf 16577781943))) (node (node (lf 981870491076804746) (lf 1080976069815566412) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 532539) (lf 9150666019036560490540) (lf 532539) (lf 532539)) (node (lf 140202833862863) (lf 9371981940512506298464) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195163) (lf 111060607123476) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1105927) (lf 3285391) (lf 7969876238833885413418) (lf 1105927)) (node (lf 11476967587) (lf 8265006119719660945432) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 1116992771199549494) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 16443293766) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695919) (lf 85771235573788) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 1080949679992553500) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 1080983764853276730) (lf 16040845519) (lf 16040845519)) (node (lf 140203773452463) (lf 6272640657369000624136) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10256524826167014998022) (lf 105562444922938) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3959873587) (lf 9371765739143089799212) (lf 3959873587) (lf 3959873587)) (node (lf 15101272277) (lf 1026937269984591944) (lf 15101272277) (lf 15101272277)) (node (lf 69826438225983) (lf 7010501415318493364236) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 121506572181645) (lf 1117015861950873696) (lf 121506572181645) (lf 121506572181645)) (node (lf 69823216672815) (lf 1026919677798334516) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025212121) (lf 1103478674856214536) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309863) (lf 91269531746326) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10268844169) (lf 3473785) (lf 8560172060188781084734) (lf 10268844169)) (node (lf 15369281699) (lf 8486457120597125791768) (lf 15369281699) (lf 15369281699)) (node (lf 57729259970569) (lf 1026920777310076982) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016103) (lf 6272523563778688778248) (lf 16712016103) (lf 16712016103))) (node (node (lf 1543675923) (lf 94562832187403) (lf 1543675923) (lf 1543675923)) (node (lf 1062946280693907596) (lf 1008892084880998428) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48933972254741) (lf 918839882200711232) (lf 48933972254741) (lf 48933972254741)) (node (lf 811059) (lf 7305703361494888349704) (lf 811059) (lf 811059))) (node (node (lf 18143619751945) (lf 139646432919559) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638307581975) (lf 8412580083304722071596) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610379350219) (lf 1117018059967332424) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260675) (lf 7231799298206673846292) (lf 3260675) (lf 3260675))) (node (node (lf 6375858207) (lf 6641530511643681980440) (lf 6375858207) (lf 6375858207)) (node (lf 4362477601) (lf 954862082686779444) (lf 4362477601) (lf 4362477601)) (node (lf 15369789603) (lf 1103472078591655956) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 7969714100451206758426) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 548869) (lf 3162439) (lf 107762474844186) (lf 548869)) (node (lf 10671579287) (lf 8264843990133075312664) (lf 10671579287) (lf 10671579287)) (node (lf 106115624206496) (lf 1080962874132201524) (lf 106115624206496) (lf 106115624206496)) (node (lf 1859747) (lf 1103489670777962516) (lf 1859747) (lf 1859747))) (node (node (lf 352267) (lf 3416479) (lf 118760007204926) (lf 352267)) (node (lf 11611185285) (lf 8412724187497681911832) (lf 11611185285) (lf 11611185285)) (node (lf 12101532535098123517960) (lf 8855392018564662329398) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1117024664621465828) (lf 8190984947447971807240) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10134659219) (lf 1035922481624170540) (lf 10134659219) (lf 10134659219)) (node (lf 3288719399) (lf 1144000075715379228) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522401300) (lf 1035933474257174592) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007251) (lf 7453340364479616499720) (lf 2007251) (lf 2007251))) (node (node (lf 119307280507029) (lf 954868683179196480) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819292339) (lf 918828887084433452) (lf 12819292339) (lf 12819292339)) (node (lf 999920078253867162) (lf 1117024657037197384) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3547567) (lf 8559964871516177481748) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3457357) (lf 111061412429856) (lf 1597579)) (node (lf 88521357631641) (lf 810731499703140376) (lf 88521357631641) (lf 88521357631641)) (node (lf 8338874188302428700867) (lf 9371900851529957670964) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041038983332) (lf 1103475378200330276) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552868493) (lf 774702708119928856) (lf 111063962566726) (lf 112711552868493)) (node (lf 15503515811) (lf 8855211860285916020764) (lf 15503515811) (lf 15503515811)) (node (lf 182524098199620) (lf 1008911876090232890) (lf 182524098199620) (lf 182524098199620)) (node (lf 1941677) (lf 7231799291609604079624) (lf 1941677) (lf 1941677))) (node (node (lf 46732801122309) (lf 954862082686615563) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819226791) (lf 9371954881531346681884) (lf 12819226791) (lf 12819226791)) (node (lf 14564352151) (lf 8265123235300205346880) (lf 14564352151) (lf 14564352151)) (node (lf 8121147447) (lf 8191264170624869285896) (lf 8121147447) (lf 8121147447))) (node (node (lf 85231410240267290920763402) (lf 125353654517832) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 2039989) (lf 8265096202707324796972) (lf 2039989) (lf 2039989)) (node (lf 69825498701903) (lf 8855464092651374805076) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195157) (lf 8560009907512451268628) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9463472261) (lf 3473761) (lf 118758262374436) (lf 9463472261)) (node (lf 7084274890716363292816) (lf 918817891968040984) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 125907840311429) (lf 9150666023434607001652) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608413863) (lf 1103500667773452336) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1302673) (lf 1026904286984699928) (lf 1302673) (lf 1302673)) (node (lf 1450121) (lf 7084369465202851627036) (lf 1450121) (lf 1450121)) (node (lf 1695823) (lf 981896874993221690) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 87970057289736) (lf 16175194319) (lf 16175194319))) (node (node (lf 117110136283269) (lf 100059450884107) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879686289) (lf 8043591158634331406380) (lf 11879686289) (lf 11879686289)) (node (lf 1777753) (lf 9372062987713613070400) (lf 1777753) (lf 1777753)) (node (lf 206716307161176) (lf 7305604284502109274124) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 15944730714125) (lf 1035944469373550603) (lf 15944730714125) (lf 15944730714125)) (node (lf 532525) (lf 7822239241346715402292) (lf 532525) (lf 532525)) (node (lf 140202699612367) (lf 9371981942711529554020) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211553) (lf 8560262109091584475156) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1122439) (lf 3457393) (lf 7969849220534656024624) (lf 1122439)) (node (lf 15235080355) (lf 918817891968155672) (lf 15235080355) (lf 15235080355)) (node (lf 15503777987) (lf 8043645207327418089526) (lf 15503777987) (lf 15503777987)) (node (lf 66528037642343) (lf 1103509465611436106) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288473613) (lf 1026906486276390940) (lf 3288473613) (lf 3288473613)) (node (lf 26941055082509) (lf 7822284264148849655836) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 1080987063388209210) (lf 14698586323) (lf 14698586323)) (node (lf 202317723664432) (lf 91268592222216) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 10671546515) (lf 116557561364538) (lf 10671546515) (lf 10671546515)) (node (lf 12282388627) (lf 981879282807029804) (lf 12282388627) (lf 12282388627)) (node (lf 16711884953) (lf 1008926169741606984) (lf 16711884953) (lf 16711884953)) (node (lf 140204310388927) (lf 96766418878476) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 990879889489035404) (lf 1080989264223535204) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 140200551833775) (lf 864790089333997620) (lf 140200551833775) (lf 140200551833775)) (node (lf 1013431976714764448) (lf 1103509461182251016) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309867) (lf 8191210135125922136086) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548899) (lf 3293511) (lf 127553684439066) (lf 548899)) (node (lf 14966579351) (lf 9150287705672744402968) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 8043699249423435006004) (lf 5033746499) (lf 5033746499)) (node (lf 1603338648727339076) (lf 1103509461987557396) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1400971) (lf 3441023) (lf 8560262132181328658494) (lf 1400971)) (node (lf 15369281669) (lf 9371954879332323426328) (lf 15369281669) (lf 15369281669)) (node (lf 12175202411205714526218) (lf 8855446061760190873654) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040878283) (lf 7010429355525432049672) (lf 16040878283) (lf 16040878283))) (node (node (lf 10403111059) (lf 1116987274916986924) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 8855355975473992138780) (lf 4228243499) (lf 4228243499)) (node (lf 117112149942421) (lf 7822338327135587500096) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023603) (lf 8560145008904202862600) (lf 2023603) (lf 2023603))) (node (node (lf 14563877015) (lf 1035933476472012864) (lf 14563877015) (lf 14563877015)) (node (lf 12282290327) (lf 1026915279751938092) (lf 12282290327) (lf 12282290327)) (node (lf 15101305051) (lf 9150539935839179931724) (lf 15101305051) (lf 15101305051)) (node (lf 3227913) (lf 7305604288900155785236) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3473749) (lf 7305676355290286866468) (lf 7158066364012550996100)) (node (lf 123705863954585) (lf 7822230218754297856024) (lf 123705863954585) (lf 123705863954585)) (node (lf 55531042021443) (lf 8412724202890844700724) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273252903) (lf 1103500666968145956) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112711552966797) (lf 810731505138958360) (lf 130855172161606) (lf 112711552966797)) (node (lf 8486322024707295297670) (lf 7084360458003596869660) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 182524098150412) (lf 1116998268757737530) (lf 182524098150412) (lf 182524098150412)) (node (lf 15906676941) (lf 7969669054559328321544) (lf 15906676941) (lf 15906676941))) (node (node (lf 86321931657363) (lf 1026919677798285323) (lf 86321931657363) (lf 86321931657363)) (node (lf 62126769446957) (lf 9371972895929856196636) (lf 62126769446957) (lf 62126769446957)) (node (lf 16577667271) (lf 8855446067257749012544) (lf 16577667271) (lf 16577667271)) (node (lf 17114800375) (lf 130851011411976) (lf 17114800375) (lf 17114800375))) (node (node (lf 87421711769747) (lf 136348502523976) (lf 87421711769747) (lf 87421711769747)) (node (lf 1116998272919437464) (lf 9150539918246993887276) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 12913288357382577569822) (lf 9150666041026793046100) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3227927) (lf 96766955749396) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10000375941) (lf 3375461) (lf 107763280150566) (lf 10000375941)) (node (lf 8265006124671624741008) (lf 1026904284635545624) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1026932878448541828) (lf 100060390441014) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143297191) (lf 1103500668712976446) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433739) (lf 1143997877296545816) (lf 1433739) (lf 1433739)) (node (lf 1400875) (lf 864776894657544220) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 1144026463994478650) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735727) (lf 6272631650169745866760) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7822230218758660702340) (lf 1026920777309929483) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953460881) (lf 8855247897879028072492) (lf 12953460881) (lf 12953460881)) (node (lf 66526426865737) (lf 1026932871938015304) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712016089) (lf 7010483400919983849484) (lf 16712016089) (lf 16712016089))) (node (node (lf 88521223397517) (lf 1144030862041055243) (lf 88521223397517) (lf 88521223397517)) (node (lf 368669) (lf 9371765743541136310324) (lf 368669) (lf 368669)) (node (lf 9371954918371161129118) (lf 9150666050922397696102) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195173) (lf 7231844335302459260950) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3391859) (lf 108863462883376) (lf 1122313)) (node (lf 1351717) (lf 1080947480969412632) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 8855301946572114755638) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454227529) (lf 16443621486) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9731940489) (lf 1116978478555529244) (lf 9731940489) (lf 9731940489)) (node (lf 97318390292621) (lf 8486367050803601473564) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728707) (lf 1117018059967332410) (lf 1728707) (lf 1728707)) (node (lf 1085498367919587504) (lf 7010528434717234380808) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1253401) (lf 125351036928011) (lf 1253401) (lf 1253401)) (node (lf 1387137825643986964) (lf 1080958476085575724) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1794139) (lf 1144034160575987784) (lf 1794139) (lf 1794139)) (node (lf 140204243140798) (lf 107761535320076) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 4228128799) (lf 1080990363466727526) (lf 4228128799) (lf 4228128799)) (node (lf 1144019871287656606) (lf 8265006135112823734324) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1859683) (lf 1103473177566429196) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 118757322850326) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204357) (lf 3490121) (lf 96767761055776) (lf 1204357)) (node (lf 53328528793625) (lf 7084324427007554584600) (lf 53328528793625) (lf 53328528793625)) (node (lf 13624713411) (lf 8855355988668131672116) (lf 13624713411) (lf 13624713411)) (node (lf 128108474425541) (lf 1103500666028621846) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 42334217805837) (lf 100064618266635) (lf 111063828348996) (lf 42334217805837)) (node (lf 125906229436549) (lf 9150666008041444212760) (lf 125906229436549) (lf 125906229436549)) (node (lf 13758980291) (lf 9371972910223507357750) (lf 13758980291) (lf 13758980291)) (node (lf 130857723248842) (lf 7969660047360073564168) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 7748434236364146507923) (lf 864790093561856052) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449600047) (lf 8412670146501176623132) (lf 7449600047) (lf 7449600047)) (node (lf 121510330671253) (lf 8855355995265201438784) (lf 121510330671253) (lf 121510330671253)) (node (lf 1108019663920054450) (lf 7969876220142187741192) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14563877013) (lf 1116998270033264704) (lf 14563877013) (lf 14563877013)) (node (lf 1499317) (lf 1144008871808401452) (lf 1499317) (lf 1499317)) (node (lf 15101305045) (lf 9371972922318135263308) (lf 15101305045) (lf 15101305045)) (node (lf 3244301) (lf 6125039689778361270292) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3473755) (lf 7305766427282834440228) (lf 2483101701)) (node (lf 123705863938201) (lf 8855247886883911794712) (lf 123705863938201) (lf 123705863938201)) (node (lf 55530236715013) (lf 9371954894725486215220) (lf 55530236715013) (lf 55530236715013)) (node (lf 65427854647335) (lf 16443031590) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 7527046286980976582794) (lf 83571943997464) (lf 122060286967896) (lf 7527046286980976582794)) (node (lf 1450151) (lf 8043591149838238384156) (lf 1450151) (lf 1450151)) (node (lf 121509793800333) (lf 119852807815226) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574823) (lf 6125012661583527231496) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117110136283283) (lf 1035926879670681652) (lf 117110136283283) (lf 117110136283283)) (node (lf 11216124835161333678096) (lf 9372026939125384740892) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14967005335) (lf 8855464081656258527296) (lf 14967005335) (lf 14967005335)) (node (lf 2089207) (lf 7305577262904345001996) (lf 2089207) (lf 2089207))) (node (node (lf 711654513434574986) (lf 1026932874287022156) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 34638576050203) (lf 9150611975841031946284) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321423) (lf 8855464099248444571744) (lf 15101321423) (lf 15101321423)) (node (lf 3424537) (lf 107762072190996) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3506533) (lf 127554489745446) (lf 13221666949)) (node (lf 2886000675) (lf 864774696171208728) (lf 2886000675) (lf 2886000675)) (node (lf 56629748359235) (lf 1026920777309962294) (lf 56629748359235) (lf 56629748359235)) (node (lf 8781695141208057757862) (lf 1103500669115629636) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1695879) (lf 810733704162213916) (lf 1695879) (lf 1695879)) (node (lf 11611234467) (lf 981870486714007580) (lf 11611234467) (lf 11611234467)) (node (lf 16040714443) (lf 1117009263874179130) (lf 16040714443) (lf 16040714443)) (node (lf 17114718415) (lf 7453223270889304653832) (lf 17114718415) (lf 17114718415))) (node (node (lf 30238247673875) (lf 1116992772475125814) (lf 30238247673875) (lf 30238247673875)) (node (lf 8855301943827497320592) (lf 7084369473998944649260) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332287234073) (lf 1144026463994478664) (lf 53332287234073) (lf 53332287234073)) (node (lf 1941725) (lf 87970325725196) (lf 1941725) (lf 1941725))) (node (node (lf 121506572230797) (lf 1026943869403299936) (lf 121506572230797) (lf 121506572230797)) (node (lf 69823350956091) (lf 954862082686664756) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401457315872) (lf 1103469878763061256) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211559) (lf 8560009908611962896406) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760533807327459983364) (lf 3408249) (lf 107764890763326) (lf 79791760533807327459983364)) (node (lf 10773348927598900822020) (lf 8412634115505134338072) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729259986953) (lf 954863182198407222) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835916005) (lf 5682227753418909384712) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11879456905) (lf 94561892663307) (lf 11879456905) (lf 11879456905)) (node (lf 130304007577741) (lf 918820090991411228) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 1117024657037197370) (lf 1744981) (lf 1744981)) (node (lf 974947) (lf 8191120055436793167880) (lf 974947) (lf 974947))) (node (node (lf 18143619768329) (lf 131950724382778) (lf 18143619768329) (lf 18143619768329)) (node (lf 1098977826827436180) (lf 7527136367765052981292) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1558297154224275530) (lf 1144037459110920264) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195139) (lf 127552744914956) (lf 3195139) (lf 3195139))) (node (node (lf 6375596059) (lf 1117024658312331376) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 9150449850652492824628) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 1103500665357533196) (lf 15504023779) (lf 15504023779)) (node (lf 3408183) (lf 7231844337501482516506) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335431) (lf 3293515) (lf 8560145022098342395936) (lf 1335431)) (node (lf 53328528744465) (lf 8264916047727113371672) (lf 53328528744465) (lf 53328528744465)) (node (lf 14161600707) (lf 8412670159695316156468) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229124) (lf 1103509462390210586) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 86321394720901) (lf 126452897726475) (lf 127556503011396) (lf 86321394720901)) (node (lf 10846928735012479320070) (lf 774704902646890524) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698504387) (lf 105557948629050) (lf 14698504387) (lf 14698504387)) (node (lf 130857051963562) (lf 5903633718300100444168) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 46731190542357) (lf 98960878764043) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040468655) (lf 9371900838335818137628) (lf 16040468655) (lf 16040468655)) (node (lf 9003002017000365523092) (lf 8486457142587358347328) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007221) (lf 7969885227341442498568) (lf 2007221) (lf 2007221))) (node (node (lf 14563877001) (lf 116557561364552) (lf 14563877001) (lf 14563877001)) (node (lf 2039991) (lf 8486421102795223040044) (lf 2039991) (lf 2039991)) (node (lf 14832803997) (lf 8855446078252865290324) (lf 14832803997) (lf 14832803997)) (node (lf 3260687) (lf 7453205263087864905748) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630618117) (lf 3342687) (lf 107763145932836) (lf 4630618117)) (node (lf 106113677861009) (lf 7084369463003828371480) (lf 106113677861009) (lf 106113677861009)) (node (lf 125907840311491) (lf 9371972909123995729972) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726957799) (lf 1103500667370799146) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 647215) (lf 954846689523597323) (lf 130857453863016) (lf 647215)) (node (lf 11879620745) (lf 8855247889082935050268) (lf 11879620745) (lf 11879620745)) (node (lf 1062962225558880396) (lf 131948912115770) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13503521126143398363182) (lf 84671522357256) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 117110136316053) (lf 1116991671687872523) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953460911) (lf 7084360466799689891884) (lf 12953460911) (lf 12953460911)) (node (lf 1108007568621060246) (lf 9150620994035402981440) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2023607) (lf 8559955859918876213260) (lf 2023607) (lf 2023607))) (node (node (lf 981871590588432522) (lf 1117004867103031372) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 483381) (lf 819754092120686644) (lf 483381) (lf 483381)) (node (lf 140202833862815) (lf 9150666047623862812768) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244315) (lf 118757188632596) (lf 3244315) (lf 3244315)))) (node (node (node (lf 73735) (lf 3309935) (lf 8560172049193664806954) (lf 73735)) (node (lf 12013838499) (lf 8412580072309605793816) (lf 12013838499) (lf 12013838499)) (node (lf 12027736542807803314182) (lf 1144014369366425654) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908841) (lf 1103500669249847366) (lf 1908841) (lf 1908841))) (node (node (lf 7600842271574581133446) (lf 864776899690758172) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055131685) (lf 1116978477548388380) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 1117012562409111610) (lf 1728595) (lf 1728595)) (node (lf 9372026984762097385646) (lf 7010510420318724866056) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10256632915856673923078) (lf 9060286522) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12282405043) (lf 864785690750566444) (lf 12282405043) (lf 12282405043)) (node (lf 16711885013) (lf 1035944469373550664) (lf 16711885013) (lf 16711885013)) (node (lf 1720444884563640414) (lf 7231862344203410636812) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 720662262378037388) (lf 1117015862219309152) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 69823216672799) (lf 1035926877187293236) (lf 69823216672799) (lf 69823216672799)) (node (lf 123710025212065) (lf 1103486371437723656) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326247) (lf 96767089967126) (lf 3326247) (lf 3326247)))) (node (node (node (lf 684626317392527492) (lf 3506553) (lf 108864402407486) (lf 684626317392527492)) (node (lf 99517413499043) (lf 8855392002071987912728) (lf 99517413499043) (lf 99517413499043)) (node (lf 57730333745161) (lf 1080963973643829302) (lf 57730333745161) (lf 57730333745161)) (node (lf 136905372803301) (lf 7010393326728413020168) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1812111379) (lf 94567328710700) (lf 1812111379) (lf 1812111379)) (node (lf 1062944631225090188) (lf 1026906483658915868) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1531272257522516036) (lf 954868679756546112) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 679987) (lf 7453277314084833198088) (lf 679987) (lf 679987))) (node (node (lf 48930482233365) (lf 139646432919563) (lf 48930482233365) (lf 48930482233365)) (node (lf 65424633159703) (lf 8486367059599694495788) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245066955) (lf 1144039658134208584) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293443) (lf 7305586274501646270484) (lf 3293443) (lf 3293443))) (node (node (lf 10805829787) (lf 702645108646051864) (lf 10805829787) (lf 10805829787)) (node (lf 1441187619047604256) (lf 981883680853655604) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1892579) (lf 1103473178103300116) (lf 1892579) (lf 1892579)) (node (lf 3277117) (lf 8560009910810986151962) (lf 3277117) (lf 3277117)))))))
set_option maxRecDepth 524288 in
private def p31154 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20143f947bb900a1eea41fc84b109120c642588309053212c41448179096205a41ec86910b1209e4348826902b21a440a480190d22152380c88b0e011ffe400883e8fa720f442f47cf907a1f4a1e8c85d07a11f2e42e87ca8eef22143bb477d910a1f3a380c86d0e010f463ff83d080231df400847798ef200423bbc77700211dd63ba8010a30f03a402f9186a387017c0f580eb02fa00d40e19186a3830dd402a8193029146ee0f591baa2eb080c8ba5115811e4452250c091094102e604580b8816b022c05a46218e3618821bbc71f06ed0abe03582ae85b7023c16d4263811e098a3a8c7190ea1146e38e851a88d701b4235416d80d205b2059c08b016502c604580b0816f022c05b461f8e36187a313c71b0c4d188e38d86228c4b1c6c31245218e3a148228ec71d0a39146638e85188a3f1c7428f41b9811a06e20dbc08d036d06f604681bca31706148c5419b809a066a861c06b218546fe3578758a37b01a410091bca30f461c03a51bd831605b28ddc08501fe070c0d351b98c0a00ba8b8c0eb22e146de35086f4a1af1d64382869c9f3f03c404580b30162435c1244f5580d208040c4816c9e733d540e281c31e713d567aa81c71f3d46d618480ed07f60cc28c1c1f500c60df48c15139808e019c89c51b38bc61d628d8c4ed0b1946be2e791ad89da162a8d5c6a705f946a636287709043200441047dd8106039c173803d01311dfe008877f0fb9469e015801708a10e3e0358201071e05b28d2c20101bd0a8603182a08f3f0f04567407f80ce01fa060c79f01811e4e3c9809ca3472b141ec8acea3430d0406f519f8bc215028cec8070f15466e1648658a333202440dc8851035465e0e288a2863701ac18d80dea32b09cc1e28330800b0df40025193806602723d1c7a30181464602f817702b91e663cc80c0a31f0d442035143a2860a82437c88710de1c028b0c05f006e01d28aac17701d20c1c00247b387f60cda002c05f0f6620f43ee829f001600148aa47b380be1e443d99160a2b3004406091590eed1f9e41e87e6a31b097417e518b820e45da408c80110211e4e3c980c08f371e6c0605189863e1bb28c3d173044546163c78796a30704040ad42d1876e0b428c0c08705a11ff644387fca2ff45443e4477f907a1dfa899c4e10aa644ca3c2c785106145f688585d6a2f71c8c3a24833910e20ca43cc87b10f11e863d080c09057221c415512b847a101a444c88b111244aa8bcc4dd0b9d45ae077916aa27b031c066913ca2ef01a4106838d02d945d60cc840101ea091a3f0c8830fc11f6643987d8a2e71f243c7c8730f1d45c603191708f5f05dc111477b80c21dea3cec0db07e91dee060879d0ef61ebc0b05171806a01d23cac8850f2945be308914d8e02453442747e3910a1f8a8b1c06322c51e4e3cc88830f2545b607382e7066945ae0458047016145a6023804903c9459e3ce80c0901721cc40551658fba20f4407516384ae0a820c8c0490321458603a800302b5457e04c833122bb1e5444287ea8fdf1fbc060515190e61eba3f7c7af10e61e723c0c7810fdd0e2e1c583f48f5b220c3d6513f80c200dc074817700ea030489f878a8f8321743e047d5a2a21f528adc8830fa91ef644287bc900f220c4035159910a1e6a8abc0ed0446030489f87c4837702340dd47db81821e743bd87af02b91ec63d8885d0fb545560ad807522a71eb48a8c8830f15453e11181290f8e1e9e44287a6a29b222c436514b81da45028a4c38d07e9451e1cc83f4a28b1e043ee51438fba03043c087a0837f023408781bea2830cc406087e9227f220c3cc513d809e02c289dc0c701920fd2433c515029d1e0e3c18866a27303bc03f50cd8e461d848668742a26f02340df51358a7e150426c90e4a1a31c8c86843ef911a1d821f6c3ef01b20fb2887c3510de91fee365876c8f0f1554339910e84cf1e1c3fd426584ca099c38b51338a0244c641887470f0b1e1443f512fa2461e263c48888a25b1c943358742a2571c8c3b147f1910e1fc23c4c78910ea1d1a894cb7d077a2daa893c7230e8d4496130802ea2471cac3b147f591161fd2890c5d51056221c421511f8e3a13942b0859f0276146a438c8710e0120b643d882ca23b1cbc3b647b98f0a1ee288dc23d0bd944662bc8701106a21ec4384343880e0d541a180dea22f1c1486e511586460b6a889c6a50b26126425d51118ebe1b94444888b10c1443e3a1910d8baa442e43c887b1089442600b802b089943a620e90e8a20f18f438b51059e523cb42398f1ca2070cd43ea88830fd1440606580db0491064603380f5032201fa87fc85d0f6143f606880d7005d098612f82610e2d14f639d853d00da134c23550fb8e661d4287cc74f033a15b287bc0f50402062412350f58dda1bd418f90f389ba037a878c599098143be38587110a7d066e07a8067033601fa128c5990989092e12880c7049543b63598758a1d703e41ab50e98122134c25045438a861c3429e50e78e3e0a3431350e580da105423550e38e4e15643a350e18d66437e38390dd8b421d62131c26305b5436e3a2861121b321dc428c88710a1435e35990d58b321d62869c7230cb2197432f86b521a31d14867c761219b21d4865c88b111143263938746a18f431c1de83c915b9431e57883c31959431627484eb005d430e1318321055d) (ReplayFast.packedGroup 6 0x71479a4f59838e3d6296dc05301694b66134826b0e2d4b5e264840f08c64664248477580c6094c3ba52d5862607f48b352d384a609ca968c209036d4b3e3948760a59b03e410180dea59703e410280de85db0c6417692c984ba0b6a201c203063a100c1f552c78ce219b46c052c58cce19ac3318d7a9113222443a52c39a160f1c5ca52c18cda184c86c8744a56f01a495b52bf8b36157491dc4e5247526de86182cc934b1c9c3a14999934a266421a89b6934b10e421889a4a57b1e0c43e52bb90ee20ac2804077881e132423a807708b54ae634f86a509414ade0368542a56b136c3b546498a5210843b5864908d54ace02a814ea563193c15741a783e604040d352af91f60f1447a52ada30a0262955c6a50d314aa608991370b860fb2953c113226d4a963bb878c8fb701843ed52a380b200ba8c0c25505c64602182c30504aa0b7c169528789a64a1a7c2cf831f0a14a47bf47ef83da1fbc0af52a184120c8c1f5529f85ee03cc05a512f87b644ba94ec5a1015e079a94dd0cb0ebd4a661e28be4a52f2f941e58b72a52b090c2cb85eca5272b541e48ca2a2df17c48b752918bae4a3e41f8890a51b165c3ac528b8b2e1462944c7232265054e2768586829b054c00b814ca50f107423552858e32493222ac6a90de9112e225801b08a94a0e25a8454a503014c25a927f882e113293ec7130c4949ee3508758a4f316942ea52778b4a175a93ac59109ce146a939c4992451444e9388429222549c641588510c1e1bec27f526f89ce147a936c71b0eb149ae1498376a4d302bc262525f8b261c8c2fc84990b0a497c34b526782ca499639f8544a4c70d44377526189ca147292fc6b50b461d7a92ec35b07b20e0a92dc4e50a3549662218624a4af1c7c3ac52558bf21a5a482c5931209494e42185d4a4a317f4017524f8e3e49363538758a4971aa490052498b2646fe38d91bea48f210c422882b10f2140437c8746a48b08842ed52438bfa17ec01752418a9613fc21484c493a7139c2c249c78d9e037a4ddc23b0456037a4b9c14506ed24d639b876e920b12642c248eb8aba179241bc837120a1d6438f8935077e25ca41bc973010a02241e188eb0b3e16542d089c713a626ec8018837104e48f291fc34d0de148f60448083095524163538905078225ca91dc1450a35400e270857a9fcf022c07880de9f9b164c2c54fcb80a602ca0fac1f503e63f9a0fac1f51f9607ec80141f583f207d40fe8fcc9fcf07dc0fa8fe6a33b1e544044f6781c603ac7b34f0d881e11dc22e919d00f13a967868ea503fa3ac2786c1f903f63c3291cc47d00f148de2ff8696a46b166c0f34077a33a01da023c047016517062e084ed0b0948ce103810f036d48c635984c2a45f044c0db522d830a05b2915c3fb03de461a0adc1f906fa056a914c4ed0b1e16c42c25227821207fc0e681b6885f1a8c2174277836e06ec08a8584825b1ea43e8877904ee04b2912c203049d46e626d8426a163181c8dc50a7a1621334853464d8c92193438b52238b3a488638e8758a43f167c3ac521d8e721daa90dc203048d0e461c483912433108420f87168fab1f54150518386fa460c3d8829ea42f44fc2265215873a0faa909c1db0eb148462dc85e49093212441a8576a41f1b343b5520d84a645843ea829ea41701a410680dea4131cdc2dc876ea40f083c0b652058d4a1a72901c6d70ed548062fc861ea3ff1a848fec6c50d35469603491a4a3f7038c0198074a3f308441f551f78d561d628fac6ad05fd43ce10890f2a3e71b7c8f8c5ff0d3947be36380de8f8f01642264225844a026c3ca87c6a3db44fc22850f3865643ca217c5f90d3909de2178276a3d717fc32c5173a2e608928f4c59d0a3543fe8eb80748023057487f8010a2bf457c3c551e7882a11328f2c02d089d478e38c8758a2ff45fc0ae5103860e18b437191030541478619586dea3a347441f551df8d3a17e43038298a3bb0b7405a51db84c20a628ecc4db21c9475e3c587ad02b9475638f8719075d474e1f683eb0e6e4746195876aa39f1cdc3b551cd820e05b28e5c6a705f547263528758a38f1da419583f2a38b1874228519383d6070c01a9186a3231054227515f8f5a21528aac41508a1454e8a8815ca287454c03a513f8836106438b50fb8406093c87bc3eb07da0cac7cfc7370b721daa445c83f0ba9221e0a7859f03c52216183888381ce00f4173886890f7039c183803d04a60b9c14f87d722b61e543f48099066207041fb90f690e743fc0b04871809e07647cf486d82020582434c08322bd1e4e041879290bf018c8a1453d83da44fa168c53d0a7d021e04382d08f670c243d9485d8e3243ea42cc65f220921560f6919090a707b48aa484b8106464a03cc05f00f101d602f807480f7017c03d407780be01da0d3c085034d0a7e031829e813b020c04e42d3810e0b4a0d4c085035106b604281ac88bf019422f445d80ca117204cc0830131123e044848e88b7019422d446380ca118a230c06508c106ae04281aa8547018c151416180c205820aec06102b9057e030815e82b701840ad448d8112123204dc083013512460448490871f062c1c7484990f621c23fcc87b0ff11ede43d87b6904721ec4294819910e208a3bcc8730ef11f4643987d08f5321cc3d4479991061e623bac8830ee9201644188188fe7)) (q (ReplayFast.packedGroup 6 0x225c3f749e9921a24f413889e89cf33fb473c81c71d693fb60e481c31ced3f562f8860e9f4b164c92b4f85923a0efc4af4e8f82b2055c8ac4e8d8042004c30d84509d13048c28349a38e6624ca455c3ad1155245e069806d00d23fbc854837d0c6a421c8e390ba91571ccc45587510756034c062806d00d601a4033824f05920b0c33e89171e523fbc82a90a9208e40a4838817726ea0c1c44988c908b214f248bc9a31266245a4d1c8c3116e24cc2a488bc926701b403484e50a81245e48b85510a9a268a48bc9c10aae2672455c917115624cc74448e9a1ba23a24d4cead131f05c474a493381ae034c2e7855f0a561c644c7874f075626a42c989330eb126a60b7806d00d60084009844d1d1a3a3c8159025204240549c0862f133a26a49b989989d1f05bc036806902ee4df49ba4e8d80da019c7638f2d1e3a3c5423793749267035435580c50d660d5c0358067074e24cc1664e898abe22ac033874f131e3cac1d5816f003a004c74689871d113a3603680691fe63fb47ea847726e93a260b981771f49263e0b780d3018a0eac1274987874e053a455c5671155252e94d884091231d8c445c88b112122ae1d383ab1155245e2b383a70756245c45549338026007c35786b30531245e9c28f85073e1cbc3a783ab074e159c036806b00ce0074009894b122e0884496898f0abe053c4c393871d12048c4998e990ed2196a4c7c06b00d2019c00e80131d4205c4746855f029d245e3a783ab270a3e141d3856700d6019c00e8013122e3a3c4c7855f029e261c9bd938780da019c00e8013029e261c0918e930c5e3a6a747c3a70e5e1d3c1d58917073e4e144a58f850ace01b40358067003a004c32d855f029e261c0918e991d1a1da4744c06900ce0074009814f130e048c744837d1d1d252e4a6822112954e167c280d30ace03141d5824f26ff019c7634f85874e0eac7c28983078a24729bac9a3116e08844c14f85803a159c00983a70abe053c06980c50e5e1d3c1d5824f0a8e01a49ba893326fe3e14455c8b5078a22aa7c2c17702fa3e1c23b8f84a6ff01b40359015204a18bc815537580d20084009937326fe11449ba9381270705dc0be8f80a703408423e902a9267263c1e28932a6ff01b403586cb0cb54df67f584771fe14dee0918e8ca6f34dcc46353778b2a1d624c3c8bd138208844c35375916e232c46188c724a622f29b9c06d00d617dc32c5253a662494a42fc30710bd4dc6388871504d94dbe1298315054143f687e846aa6db136c235536b8bfe1a7a9b4c6d326cf17fc3295365896a4d8e20b84a0a6c31ce43b645818b0244da0d6c573035921b60f9886ca6bf01840fd87a0a6bb13bc2128716a6b7015c227535986f20df41fa8f08a6af164c24985c0a6ab1c7c8765353848a17a29a8c1e3246a042489b534f8b7223aa9a6c9bb26754d2e9a5934d1412048c58b534d823a049453d534b94662aec08f8c1ea69321dc428860ea2330d740d29118a68f1b2c9a2c7350ed54d0e3928742a683139499fc73f0e2d4cf637e836ea677166c2f453398e720f843b7533789da16149438544a66b10cc338860ea6671c8c3a153318a9219bc997c43524e14cb643186e6a657078c0f0804f01694ca624c84c2a4ff188430f805924fd4c9e39f853aa64b0d8c09b8376a64716942bb53218d6602bc17e531f8ad649d28f8c091011e47c2432c82310c94c76045808f0d620a4c17f531b8116023c1a2828505f14c6633989608fab1f5403c47fb8e6a1fea98bc941024a23c298ac7110a894c4e048808d0b2a1622970c3c125c14c0e2cc9302a623432c3b052f98122023c217808b004e005435292f8a3fb1a848fe530f906213fa986c6a90eb14c2e2d084c0a6131a7434f86a10dbd4c062c79300a5c30f0c46847f3a6121fcc97083a1077e23d2981c6ab26054be622884c2a5c30d144b5c08b011e46aa46ec28905f11fce98488f907564b844a487f312d6237296ec08b011e0d3497a496b87424b723f9d2ff25f225ac137930b02320dd448a835b06de1fcc44090e3075222ca985c08b011e02340ef81e5080a1d5c17e530987824c2297fc08b011a4bfa984c3a107962452983c5970aba496a982c3db21a13d9617182df1ec93d767ae82e120654c0e048808b09814c06048808d0b6a162297fc59b047a078a97dc54d1253138428048e3812202342c892fa9183238c49488af024a2302494c11f023a24a2471c8a311ae048c47152e1a5c225ea97ec3c1121d221e0458023002a023444381dea5c30e8497052fb89ce162a97cc08b011e023417c82ff080a4bde3ab81e29f170334011816d07523e2a31dc63b0e2d4bd635682fc9e1b132478652f38eae4bb6047808b25d94bc6048808d25df13b42e1858ca3fb024404791fca5db0d1417e52eb850a0bfa7a1c08b011a3cd679a8f429feb1c9c9754f4f84864b9279acf351f32071c7a74f439e863fd2133c26707054bae1c1874704cf099c44052e58b72179a7c5d2e51f160f0c1de88dea5d316942bc51ad812202348d652e580460334972816ca5cf022c046859b046e078a972c08b011a062c0c281dea5c70ef44cb52e1877e25027c5c023019a05b40c280231f162374045808d237a077a7a4c1c903863d2296fc6c50de13e2e7c592dd879a24527c5c023019a0e940b64f439f1607247a14f358386) (ReplayFast.packedGroup 6 0x102c44d806713ae10dc16186e701763b624dac92d11562774033912d1e5924b69c78021002624b428a837e925b11c40348fe9032e230c0bb93a311cb0b0c81f4637827e057c49688e508ee11d44da806b0c6e4152472c92d02be22ac4ee806713c24e444ec866b11ca3cc24f0c92d027e057c03580670cbe23947748637136b4e444ec46379156277431b86350e863ad443a929b13c124b60af88ab13ba019c4e0854f1e52057c45589dd1382153c09f847108ee27044778748827f057c45589dd06f601b409f89c10a9e42a445581970ad904fe1bd892d238a04fc32f938e827f47141bd892d0a261c740af813f136a275c98688c30a8e22ac9bc89dc936b230c2a388ab13ba26d49bcc9db0e9221f43c180d3018a01b403580691fd642b482986e702ee0b0c812939d0492093c0e081d907ee4e824dac06d215a22ac2a389dd0cf6276439285f10e8621dc428933523ee26d28e2c06d00ce3c72896c66b0ce219cc4ec89d726fa276a496c06d215223960af88ab13ba0dec2ad88c3027f04ec09f88e5079a24b27fcc06d00d6414a746d0a908fe42b21bdc06d06f63eea477c8771056141a429c59d0827139428f437b84b611dc7e1825b02be0dec7e0847501a6031403580691f023eac7df8413118605dc7d0824f08020e647d9837d1299104e9c383a90592214c7d7437b84b611c423a837a88230084009837f8cf211421bdcfc1260e47140348021002616c47c08fb71f7e3fe4746844d0bc23ea47f68fa11f2203a49c1810122be458212dc0671d29096612d82590e01003631a831522ce202c231800d082610443bd837f06f61d0c29ec70110e9057e03385d102be3a542e8815f00da019c78e88ab11de057c29e87b79156019c3db935922b23dd6796893d88de3c523dbc06705863b622ecc8cd0e8e44b43a487211192197c33893788a7b057c45580670a7a23bc2ec884510f21edc0c1938d0cbe11bc49e8f750c5e233446486710e8e231c3909372a71b057c455853d11de176442287b7030621e49c68749032e23329c6c15f115623bc9acc0671e513dd60cb81931d913a3e0338f2c92ab17dc310493d80d6019c77491591dc124ce388870b0a8114f60af853c912b0b9c3c94817803a004c0a7814b0f431c7c86e479b8e921dde243881710fd14f645580d501a601ac03480671dce3ab429e8f290aaa15244e48eb512661cfc9ac89548a7b019c79588ab0a8e45640cb8f15081601142378f2d0a7a18c605d82c91e0102ee03480671d5a07b40358ee704a603b405d81028a7b019c041808511263a1475f821b03a62252081c30700ba1e6c3d0885f0eee451431b86310206041414f87011d1e21d43a188cc817701ac0338ee7060e01a475680d300ba007405d845909920a8479287d70eee040475f8583226d057e455806b00d2057c9c6893d22b2065c7ba939f08e24e8c074904f1fd2094c0bb916111261e2c164915b20d60c1c29e845905414e8e455915927453dbe0cb80d3018a01ac810904f217609242028f6ea747065c06980c500d6408482782c9217609247b7c1d920d60fdc0e088851edd4e7e0cb854701a60314036806b273e414c81282c9217609240ec906f07ee07049d0c8851ee54e7e32f88ab00da01a47f581771f5a23327bad38d1eea11c4161939d80da410a7bac15f127a22ac8ac903f05864e3249ed38d0cbe24f423a8fad1ee94e6e1898004a7330b24838539785420de448b4f75927a11d49c6815f115601ac95b90550586411c01b8253059241c407583071eea233403a920d07520e743c5891722b60a827bac06b20aa0c1c0348fef01a603140b781772052092412781c103b20fdc4418f74927b057c455939511df15542a485571392233409f813b127a0f34477539580da42a29c8c73b12654e3e9c888ab22b24e3c9c9c471213d4e4623f847d08ee01b49c8538d82be01b49c6938f08fe11f49c8d0a9115601b48ac9092a71f01b4856538d88e211dc84f84751156057c8ac938b88ee42e20afc15f0cb64e2623b8fc293d33fcc231465b80da3eea32bc65b0e16195a0afc06d02be3eea486c59d24b5057e010801308e211d48e28fb71f7e057c288890d089e27a49c3c2c31f5127a632f93851f7e3f04455885321da3eb41d089e890a701ac7d5830701d6094c0348f8101a642ec7d0938303da214c8b0800506f21e2c7d9915b238e0a8431a8fc4a177034c06290ba921b01ac7d588ab01a6031430484430c3a3ea401b8253121a0b7413a87d10efa1fb43c682c91f5e03ac183833100ea0fdc110816f049e3e82486c65f018a004c05a8f3b121a0b9c9c2c2c91f5d24364868fada21a1d220afc47508e23efc7db806b1f5601a47c088ab0042004c00f856d21f211447fc816f1f4218247d480e903da00dc8b082530f161e343d6877d0592057c13a8faf06fa0b7416f8fb3222a3eb28e2c02100261c7438d84511c0d3fe6010801323893d4e25c87589e8f3d1c7fc81c71ea53d1e0e481c31e8d26f638d87590d5e1aa44de53818c361d628a1c0fd10ab450c42a537d8cea4dee39d9372a6eb1c8c3af526989321a5a77dc6b324d13b4e34382c9058618a477d8ed304a6217a8ccc02100261aac354844ea2b3065c28a856ca17706741274ff3a33212327f6c0d3003a43740dc4eb58e6e24ca44bc5910eb11fbe02e837d0626))) (q (q (ReplayFast.packedGroup 6 0x13022eec1ed01d222622d6d18522e1026e0e4809a8a1700ec04dc0e50135096e4e085551391089601080130b2e26ca0afc59923ed040e0e48224808b214c2b6400d820601b40338f1d02be040c12d87b90bba374c0cb874f0cb601142d1806d00d216b42b6850b0a8a1cec39b88710dd24dfc3bd865f0a8e133474f806b00ce01747738f2f0c6a276446489f3113e087c006487181ae035493d86de8f7301b40338f751e391ba602285a300d2040c033825b0bba065c06985ad018a093c2008ea5049207640e0840507ee01ac16186e9099a3c047428ee70106017418380e70f724502374c06d00d6019c7718efd1d02221476a45ad8206057c2ee804500da019c496903f1e3a019c78a846f081613347b38dd30ba2035c06a80d300ce017412d8e9f1d8e3cb40cb81fb0eb221c474282c91e02411440887ff08c616b431486350eb63cbc37486dea08b020c18380e70f4540fe02285a3042a17740818f670bd13dbe036806b0e7619627b3c01d0026165c2cd825b032e052a74fc06900ce3ab26e9c067003a004c38f871d1ba6065c0a74e7ba57a1b92496c10305e701ac0338ee6820701b4035810320a60bcc496847d020617740368fbb1cba42b40cb874f0cb61d6244cc17722e601d232dc01d0026144c0a5859b0ad90bce496847d020601b432d889904ae094c17982c320850bce0368013003e418482282f306ea1a8c14c4899925a11f4081806d215a17743a782c9020601b4837892d00d2040c0368feb008a168c07583070d4239ec31486790542451444c935f099613448538689215d2276173809c9133227421986a5113139ee3518686925b040c0af806d2125239620090fa9197197c33586730ce2232446588c70d52217e2fb861e8fdf3df40bb8f9a8eef0b2483541cd8b561ffc3da410388e2057c2ee8fb7032e01142d1877708ee11c4266815f0bba151c036806b00d23fa4827874f03f6040c2b6850b0a8a1cfc39b81931ede23920c9c05d01d205dc44988cd0fde064c467410388e2057c0348fe900d6413c2ee801d002617442ae814b029e07041ba903f04a6040c81081771259040e022847102be01a47f481fb0bba1d3c035904f099a151c0e681d90592401c7b3906b010a040c22b885e8eef11dc238909f02bf177401080130eee057c22685151cf64e2403380210026113428a8e949cf7004c010815f089e186c2ee844d08b3144473d415f8bba057c22c477b80d2019c0f881fb1d3d11660228777099a17742a3806b00d2096c23b8fc30e9e3e047d581fb08b23cec25a8fbd081e0b247d7808902070c1c075847700ba000c8b3816f00e2202c081846300160a743bd445989464e14071803300d63eac02e8459270d458e8cc8758a25b1a94910477780da1ddc7dd51058f461ffc2d54ed384a60a7a3bbc5dd0042004c3bb47858f0a1d22767c06d00d21c44385854482bf065c0af4e7b886e1d624f0c715136b1c3c2a246378f0a13fa2eec04506f7168c95b400381d60c1c3cc87db0f16000c03a4193801a43320bdc06d00ce441405dc475271501161bd8045017618dc0bd847108ea064c4da909a832718dc0bd80bb08ea11dc23890b91cd2426c3ac91990c36177444d417b86f6011405d863700da01a401080131d1a4e5423d90931fd639744da82c302f617b482181930eb20b2430d906f089e1acc25c88a505ce3dca4edc62d26dd275e1869162800b07e40024637817601141bd806d00ce3c740338f2900da019c42c846d1e5a18dc78a49c3911245ea31bc9b500ce378c2f681930c6e1d648cc861b0bb918de01080130c6d26d601080130a2e26ce2cc844c93471ab43ac4459860e094c1738793013a11643cb87d9054126661f58f04902f1cbc3a847b981aa019c00f82dd05b61ee473d82df1cf91ee617082e71d9d1856368876c8bbb4e444d18686886f0084009871d0e3611420afc515086d02ee05d806702be3caa21bc437102d14ae35086a31da510de28a889a82bf057c05d806706f6011421b8f2d0aba019c0cb8de30bba0074009814f0eb20dcc295852311361c5c78a86150d4a1ede4cc89b30866270a21bc0670042004c23787771e29057e8e280bb808a0dec0af80bb0aba11c40368069003a004c8558feb032e17840a7814b204a0dd40e080e902ee07b421b904281770dec0cb837b008a057c3db85e10f72177405d855d003a004c0a7814b0e3e0dd40e08759113624b607480691fd240fc0f684369137008400984510d5e11323dcc02100261ddc81047b78042004c3bb909c8c6f114431b844c8eef1454228844d032e18de35788168c6300840098451237e113221bd17322c102ee010801d002605bc05d851508a211340a5813f8e361abc86e40bb80d242747f485e102ee4082022c37b02be22ac09f863701762764022847113ba19ac0349159032e230c21b82c31fd240fc0bb8f6e886f456484f404582be02ec4ec88ab13ba19ac0338f2d02be22ac4ee80bb13b219ac31b85470e4a1d0c43f87b9027e226c1bd81971186060c21b84571156019c3db80451e56019c3184437915627744ec866b0e4a1ddc3a140bb8c6e22ac1bd915902be0dec09f8637125a019c78a863711560dec0cb806d00d21cec2b6850b0a8a057c461813f136a197c496854713ba19ec3a4887f0f72060c33c865f13ba276c3a4887d0f06) (ReplayFast.packedGroup 6 0x89606b80d50e9e10dc02e82250ada14443ac91990c361a1a112c00d02324c1c11286308327138427f417b8a8e176c461415d80ce05cc76340d581ae0014006815d02f605cc74781930abe0354288843700d6019c773862f13e619cc8b189ee81ab05cc0c980fd0232019c314831701aa3b1c79284c9081e4c1c03580671dce42ec20084631e1220340fc837d10e50c5e0b98459032710dc010801308a2113444d937b00d6019c74781930c5e3b9a0c9c9c5023e23a20bdc0d702f6157c06b817b0e9a0574214805d0a8e01b403488bd0ac6230c45585a30a8a137c27f882b1086176a0bdc05d02f6035c21b856d11361ba20bdc05d02ba035c2a387751186176442a887e82bb0574006817101ae151c02e817b0bb221fc41f887d102a23342e8856d0a1207b4214800500da01ac03485d50b46133476785451ede1cfc39b88c90cd6121c0c9905682f705742e8800d02e2085421b805d01ae01b4034802100261d3445585a30abe1514226889b09da3fb43ac84f70c6e22920aec00d02e2017406b88c30ac600340b8805d118607b421480d70a8e03f40028021002623343ba8451117a05743da87ff0cae0c5c3a384cd02f616aa32bc7210e4a4dcc464431780ba035c0068171119a1dd445e889303da10a42a380fd000a01b4035874710ee21f443a882b102a432c3c488cf0ec61d7c35a84cf062e195c3ed88c901d218ac243478980da01a439b85b90a8a137c27f4775801a12ce08c930682071e243af403b8076040a22bc4370dd103560108013096602f6351844e80bb001400680d700ba02f40ce816f01fa01ac0338f251dce3b1c264840f03da0354780815d0f6a2044231862f05923cb206ac0671e4a1324044806b1dce05bc07e80d4817b02f406b80210026115c2b0844c8a170b244e4445781ae01740ce80671d8e02f425a84a300ba019c22b8e8481ab0c1c06a445783da05bc00680fd03921e44285437b8e0e1c0c2a240d583da226205ec05d00ce02f478080d7001a0354179819d26fe03b40f6816f01fa034c033801d06f6056c8a887c9044607040e181b71d7d0dee033819d26fe05bc78481ed01fa45fc1bd822281ab019c02e80bd1e02035c0ce937f07f6019c06a8f0886f7019c00e81c103864b4475f40d587ee03540699214817b017416487b8813b396c3ac405d800a003406b819d02de0dec2388477006a03f40359021202a40ac02e8f57058602f4809405d80ba0b0c809405d80d6405401a805d04a6027425a82c9204e405c044840f254a45c205ec2530106038c8b0878b0f5a456c3ba815d08ae02f41504637801a0dee07e885284b71d240bdc4e10c6d035e06b800504b611d4238909b044a05ec006837b216e17b49cc806b20aa05cc07e80eb22e20c1c3c587ad22b60b0c0ad9047210e48341298401272d1e9e0e481c31e95035e1bd800501ae096c23a800d02e600d407e811901a60314035806900ce22ac46681a102f641541d48995049a0704164907122e21e9c3c640d7801a096c0b9800508ee11c423a811900da01a40bd909b0a86168c06b8fad122e230a06bc06900da150c06b80d31161245e03590550042004c22883a9073a19e44a6891713b1215641f85da84b70014006811900ce4d642368f1510aa035c069806d00d20084009854304b61134458d2751d6a173a42ac00526b211b40338f15001a08940338de310a9096e03680690a8624342d188ab04b615242a789dc914b04640338e7903be228244cc0ed0fb51e9e3d383c50251200e41f880290ab1d6408c87cfa60e226a3d5c44d089e14449c04791a2a61e5a374c2250eb1027606280210026113c05a809d0c120b743d587cf04e913de0108013096e1ba2095c0fd02b9007e0fd815c800b21548e2806d125a41bc00288a510aa00348e2803500da008400980eb136605cc07e801f1ba63fe418391710f161e343c8915b0f4e1df43c082c32086094c150862902561144304833585ca09d2095c09d01a6031400984f7088604ac0e080b105ba0cc419a83f70dc2091c1d68686813b03140108013016611340e08898803f01b474689b302e603ac01a806d1ff245c43c5878d0f5a1e543be82c320863dcc12980210026007c17384a304ea1824227401f80da007c04e889d05ba0b844589115205d39861738253060e220c45a83f70f2e1f443ec92d3053e0dac4e0c379075d22d61738098916301b40348fd9206e03f40ad4005801a471442a892d00da01ac4d9817301fa001420090bb0bc2414c83790ab22e207ec8eb4005936601b4035905320de41fc18380eb000922968e2806d1d4a21548e2800d0232034c062806d1382067445290f90492104e2cf8412914b47140368855138239742f18759238a01b40068855138206744d98173114a08f445083c31161229642a91c500da00344e0819d136605cc45a86a7078e22924d9c06d00d23faa496ce6113660b244964e61880a01b41648e611d4b424c23e90ac9cc303540628021002646641ab86b30d62113a6e9c06d1d1926ce03682c913663a324e4c2bd0c4126ce20289b2938342a423d9092936746cc85d492d80da10dc730847d1ca5227e0fc939a90ab215403690248ef703f43bd489989ee04aa438c1ed230d21568e2800d00d201b47f580fd02fa214e074803510a91dee8af91708dd31444226465b8b26)) (q (ReplayFast.packedGroup 6 0x14027b3c3cd078a2bca7b2cac107922fda7aec8770e893d6643b87489ea710a42824f4f89e2041c2a2485f8cee217a466c34511993d2e39486b70ebd3d0616383009e5f04940918a109e031384991450989e21c5a05dc0bb0a113bee278816924c93b9e93888769db3016422842c5858a1bd2767c4d70de13ad689885069d3f0f146574e8f8a96141a746c34b06013a161e28ca29cf32f5c1de8bea9c2703641274dd38bb6442c3a44dc591121d1a573c3450601297e33c86209407111c14ac2950c4927ce43c917a93df1c8c1b690da93bb1adc96749d983fe037a4e4c6810c4127160918125140d26ce2a4854b1af9268e21a92c0933b21dc3a148cd85120c0245ec8cd1179265610d8a5e929b00144ce493d97c20f0c55f492d8e5e1dba491c21d1a8524761df89fe8f2713443c94917868e0c02480c901079a24261df8ad892032f6c1e18ab891fb233c474c3bf079a2b52467cab507862f5a466c3c5079a0efc56748cb8e461c9c5e748bd917a23261e483bd1559231e002891c918715242a58c08917b2abc1e18bd091772f9c1de8bd2916b2ac41e18bd29163166c9a846498a5e1922455c72b225d2296352925e90d3039c43440138cc6004a01dc0e5007522867b28f5c913b018c96a489b84224aa244cc3132305224e01e889c83ef11dc49e41ad83ee06b2442c593265121ce38e934090b300dc96948558cc64b1a429c31d2599212e2b28f4e905305f48c94087861e021a3d9c0ed0f65035610580d4904b168477d48238b324be2406c32925611ffe10891c68fb7038c42547cf8d46495222bc20b08ad098e19082628f9319ec23547b989ba1ede19280de8f6b0f141df895a8f5b1a9c35189008f570f2c47e47a7847a4cea3cac3cb12110b9617286a512450b9635388f3123e1a8449c87950d4624bc2198089010612ac41288230cde0b9430947958f2a1a8449c479b8782244a3cac6a70d4623cc49783c712321e5433683ab127d1e5635289230d4624bc3ca8433123d1e5604186a512460224256882910d61b9a3c8c3e126c11e2639b876c8ef7041c00b802b08a21dde486844e8eeb1c4c32c474d8bf21a8c3104721a5721a62374c6e7257a1d2232bc40b08bd18de39b84ed0b8614ea318c5c302a5186e1df83bd1451180e94983bd07862b9a2ecc3cd079e2d422d6c1251456153c51c45ab940a280c2a78a0e8b031e9c7ac8ffc8a7b165c28d452b8cde19a43398dc4817702ec42c450981763cb227bcc031aba049457f40bb81763a32259c6610cde19b46c144599afa4b146bc412d806604b222bc1150b0103be1298313053d011e0778046886f2a845528439154510462738586844b180c017417b8c824db2096c0e3255a01d206bc3f1243a0faa06ac4d50b06173a04dc10f22ed01763528605092e1a5a021c59b1345008608383892459007e021812c80271c942f893490e890036331853d0e8900160348005003e003474f84751fdd00360348067003e001406a800d1d5a01a4010801308e211dc06b809b00ba1eac7f8409b88e205ec208809a82f7034c06280690b423f440ce8248813711dc03480d3018a01ac7ee8fd11fe23d040ce82c3217609241648fdb07ee07044428fde801b01a400f8005001a01ac112803508ee05f40bd84a3086e3f747f88f410592026c2d68fde886f05ec21b84f700b910de238841181ae3d4c02e417b82fa03a423b803500d203140358021002601747ee8ff1089e182430e82c91fb63f7c12991610f1a1e543be817b04ea47747a0437f8b42079a112c067003e01a4756417b839222d206bc069086e384a06ac01f000a003408c805d0f9e007c002845700bb01a474f84711fd1007e00280d701aa0894238805d02f640842f0909d03f6007a0bdc005044a11c423b80d5213e01ac827800d02e61dec3bb405d81ae0014112847108ee035484f874f001a05cc02e85470bb221fc41f863702f50bce2ce851e803f1744006822502e6001423b847100ba035c2a380fd0232133400f93070f6a158c45e87ff119a096c2d54225801a001406b805d01aa08940b8841100da01a49bf85e106f6019c00280d501ae003402e822502e210449bf85e11e56003400280d700ba0354112845902e210449bf85e30eb2001426681fb001a08940b880d505e61ee406b805d08220464983837f00ce0b2478084b31d0a020c07386a30f6e14aa259c0c500ce004c05a86b10f6e3c5222cc17108224dfc2f191c88823046406980c506fe15b4272851f0b3e09249bf422581aa017406b8005001a0894208837f0ad9104608c80d3018a019c00e801309ca147c2cf859d0b22092445081b9016639e21bfc0670e9e3dd2112c05d01ae08942b188cc844b035c2a3805d01aa232c3a4887d102a121c02e800d02324c1c45e8431117610d4463815d8d5e1c6c86a40d580ba035c2a3800d0852035432f874f02ba05c446682250f350c5e07e803501d243fa112c15d01d2003401a81712285057606a8021002608941bf800d02324c1c00680d700ba035418b815d0e9e151c22c4317844a035c06a874f00ba151c006831702e61044259845982f6442c2ec431781aa035c112805d001a04640108013062e4c1c1bf4317886e0b0c0338ed900d63b9c3a780d3018a0084009856d21760924288875905920fdc0e0861b1e02221422784b91d09) (q (ReplayFast.packedGroup 6 0x32c41df8bf8844f4c941bb8361005d04be0d7812f044e077aa08c73f09e20d9c38b540f8b3e431401781350a354e462d189f29b8337046bbcd7727214c2e66c83bf184d499e057930a9923499c2b64c89992232229c5d38b1a16348c2a48d30a7174e2c2a7854b1a0537066c58db30a9237026bbc54f0a9635da670c3bd19c150361ea8a54a817328c1ed8c64a8130f641eb8c5ca80f33641de8d24a4cb05ac932488f9a52169469847f98ff2223aa02c10b021a1c5aa01c0cb01b6093a7fec2331ff9500610281e0a463168491853ff8b2a16129fec24f03bd4fee0888540a75716949d553f98146078a9fbc9bb01be028c45853f589ea161a9c6c74522f64e329f9cbc107b62f429f8c28905fd27ce4f99374a7df1a9c9f6c59b0eb12a1654285511add4fae51793e98ab62ff250cd3e90a9e154c50c53e99712156c50e53df80464f7a9f3c73b0ca94f962a092070a75326e391872719353106331866d18814f8e06480c707e54f5e9eb8c469b9f19946e753e1a70a1d0a9bdc3c51685252e9bd894aa7b710e49ed53df802a053c9a853dd8d0a1d42472c23711c94f6e21a8d54a7b310e421a8d4aa7a3167c28d4ba9a7a22ea29ebc66f18114f5639d8717044b180411253d3887a147a6e2c6b50ed50a2e3918dc484f709ec145802ea5634ac461345778b4612242bb53d18796307a9e7cbb7078e34e29e6c6cb0dd94f2e2e5876aa7930a2c1bb53c78866004a9e2c439086a354a9e1c5471062064a988c439086a3532430d31110c14b56055837e97df4b545f7529183460782929c54924a52ece5d98c288ec74a443b153c184de0dda9bdc3c526f5252e9e08bf48baf252c2eb53c187962e02426c7bb109947160a281e6a37f47141e291bea38b47145f853bfa27e113a90ac3c524294ef629f854109b2173a9ddc43121354ee60f081e3009e053a867d0cf0e8d4ede2ab8d629ea713841bb862502323d4a9dac55118014ece1928788a76313bc85b53af89de1c5a9d6c141052e0dda9d5c4310a924ea6890819290d720fc43553a7a73a4e9602981e4a7474c3495e8faca5f7048c97d50fb8d5243ea9d0c6a90c4d44c6393913103254e7e2188192a21b44343a3539d83c2079407880b4a7370064016844ca733013416652e989c24ba29cbc681051e189a9cac43f0c494a4e9ca9388a4bf152c2a7855314d546ce949925e97d7458c8d98beaa72b15342a88d74a723368c2aa8d64992332442a48c80a71f1e14281538ba71634729c6c7251889230e4618c09186a152461248c3a71a230c2aa8bfca71b30042a78c1ca717155467f4c85990a153c63d5389951a4e1e53885491501231e46383c513054e1639187270e4a32629c0c55514554dfe2ad8c00a42b48545a1537d878e2cea987c59f261d4dee5a783c717e94de615e8406a6e7080c0f0535f818603341278886a6b342242e9901aa6a3023404581e4a693093c0f1534383c20794078824ea6831a0c40b533b8e4e1e1a87fc6a921fd4ca633987488bfb17f42fb90fca61f13942af8518a61b1adc33386e4a5f339ec8bd52d587960f145bd457b834615ea7eec4e51fb94b4e0b68544910322048644fdd8abe3f7292fd25f17ed4b4602780f301614b3e1e58b7ea59b11e42399092a2fb45f43a352c78bb22b0286cd0d90e854b162fe827d0c414ae639d8716a56f016402a851e884b1aa421252b187962ec291fc6ad247d46ce1e38b44a3334c3c42b515fa2be0f141e691b2954b0f34552515fa2be4662956c7d3101d4aa65f983c716994a4e1e29292a4ab105c76c4befa4aa2fba94dc43924e12ece1e58bb2a5270f2c5c1525f878e2d4292ac3c7169149069209251878a0f2c5c2524196a60f1c5fc522d823e28ea910c5990bc92ad65a283cf156944be8978856a43b0f345505215878e2fa2906c3cf157547de1a986f4a3bb189c310844724a146268c486f4a3af1a0437a45678ace21728e3c4ed264d47161e58b7ca37f0f1c5a551a186a646828d9c3cb1539466654c83c7155d464e35a86f0a3070f2c554517f8486179a8b9c7d104e5457e1e4915ea2e30f2c5515163878a0f2c5bc4aa587962a928afc3cf167d454e2268624a287198c9a1512f9062141a885cc25079a2c72212c425082e43fe340861ea1f717dc33a8620a1f32acc1e48be8a1b710e400950bb86921bd246dc28905f5235646a83cd077e236a46ac8d50786244a01fc03f10d142de39b8716a15f087410c8a86a1571cec32e50a787862ac2838c091218a146428d8417026a00ba7b3c66d0ce2301a7b2cf671ec941be3368671160526564ca8aeca0d741ac6b8855b150d41ae2aa855914d9418606d83f2a0ab175c8858742917722ec1e283bf193d26be00289ae930700144c15053847a22c274fc3bf1d3d413e015801b029d411e1de8bd89fdb152c7f68748a08b0ef45ef504397b63a161de8bee9cf339e41df8e84a07f0f141df8ca6a06f0f14817c3bf1949409e0149136a02f152c3a188771fda214437d861104de2b9a80ac1232265404e1a483008ec31cac1ec87609ffb089c06f4ff9834607927f7c6f70e853fb62d08877105649027efc42910492ade1e18ab69fbb1ccc29d4fdb8a0a20c442b4fd98e6a19724f9c9f3111d3eb633393429eeb1c44385853a9ee719cc3a14f6f8d6e199c86641b9840e043c0dc46ff8dfe) (ReplayFast.packedGroup 6 0x2846110821d1421520e3158463255a1afa993c4d10ba943ee351932694bf17dc52f438580c2018c1c24ba38d5a0bea5d0c4991f991d7e35c85a70ebd2e7e2c88630884b43ec5d1842517412e761e68b42884b43ec5d18b9f16862e1c33884251739487611e83ae884b109490e5481877e2d8a9bdc059053143ee1d58b7726f62e7e5cf83a717452e7e87d8b9f0cd62e1a87dd481051a43ec5d0cba10ce62e1aa40cb9d0ce22e1a300c60108ce1962a3fc7370ed6170ca3ec4d50941287ea3e8a1f0a9628725dacbaf176a1534511547d8ab2154c5d3547b8d6e199c98254778866515637288650c1d50ee15583f4a85717fc32a4ecf9d9e1b1c34b4ab9893e1612484caeb0742242455c53fd8d6a48fa9dec34d080d4eb602c9444a69f170ca0e436d90a220ac309836d0a094d260ff81b68643023c19080dea67f03fc0f581a884d70b6c1358696a64f17e434c52bd8d8a1a62208c591082101e60758078a577122434b517d8a9645f292cc4ed0b861512925d2bd0e893b360b981711d9948c695d8742a1cf1ab41a686ee9f07094c3bf80ee935f1ccc4d74efb8d423e0a746c0af2461280e3598a029cc31abc92c49c9878a2322449c0e7112522163528884938f163ca2a45ad8b2a4cfa25fc0e31cc112f608f85ac869712fc3ab84bc86770d2c19d80de8bf7163c2fd49bd80ae44240a549af8ac61d424a6c67d0ea1231e02b844c916f09142fe48898d522722366c6cd138d17f61f283e301bd17ee2da85e88987165c9a7412f91124cca087c5a52245034e0518e8c818b014c02b81de803b1c6c3548681003a439c1468621074a0e5c38887130e1617ec9f693ad06ee456409985fd27c901f6046808b269100763548425003a02bc1449012803b10942d084a30d021b8492589bd0d521a0421285a1003a4c0c37a835323121bb4887812f258a10fc01780c500fa16dc26d8efb075d031635486810dea0d4c2b285e50bda08ac87a407d9376506c06f401d884a04bc2d086a90d024b14887801d088651dc30f87110a3e04d403388c7005d019e04580910985007603e8425221e04bc2b6810f003a019c03480c501a6053c127894d135e001492f88b68ceb0234048858a821f1aa408786812401059e94384ba821f01f4212910f025e1aa434092c5087e043c2fb870b0e224ff42b683af02d21504a1f853e821f01f408784250d521a04962812f221e10fc9fe80230e364c9c1d7410f821e1aa4340862100fa19d40b3943a835f5064a154167884a1aa434092c5025e443c21f93fd0ada168427881af020e059c9a141afa50e51ec2a0410f8d521a049628425025e443c03e843f27fa045408781af0ada4ef4a3dc73f075d4ff60179461272f023404580c3019a4ff203ec4250d021aa42fc807d0886187a097c6a9088e4e5a03ec425221e1aa434092c50bf2187c310844728764a0424a947b118e0244a22812f01be3ff41a9807ca8f70d04a3cc6c90de5443e34086a9221d1096354868121761092a3bc5fb0882187aa35c59528d551d631386210bf61132a39c3c5132d10963548681084a1bd28a9c9910cd62612212c34106a60d448a986810d5217e430f86210882112496d827d084a50ec24e88c711c6167ca07944501be145499f81b3040a077a3c6c7bd0f19454e3409152a8e308f491a546f89c2141251ec3d7147951b638d93eca3af1aa48eb51538d5217e493f9152a8d74ffc2c585c10416037aa34c6a90d0217e4310407d80fa03eaa33c8c319130f149c54c85990a3222a00c44928014d7e2cf935102764d7aa32c0c91c25518e0ff9136a567079c0f181092565518602b814e993b32746a3545f8406077aa2ec52f2431516e2778426a75f1cfc9d754598d921a62a2bc3bd167951562d88152a63f04ec98f5023888213a428f4f838d861a62212d43b2046109412e8f828a131cec28446758bf21aa433a86c30d32514e13193e6a2a750ec8a95027a04e0b6a9a4c0c3019a4d22a22c0912889514609c823303cd513e1ec83d716a94c9ea0c9326a89b0ef45b653f587aa2f3a99fc1b327e94c9e276933e99233244993544b87a64342a24c3bd16e5511e103810f02d93a5e1049136916f3a5c45b5445882e00baa21c4171d9e1282a17d42f1972153c668542f8a9650ba8a9d1530f9d51061e583bf16d1470e1e083bf16a5454e35485f92852006401691529f07037416d4e979d5e3e8c74b81771f05408e2fc86a90d321a743638425884a12827e9c34d06013b262a58a489d5f3b24757817d1fa53b260b881731d9140268118f1720da3ee48e190088847108c2504c85990a1554a1b543f89b211aa64eccfb07aa3272a1ec5470a8550ee2fc86a90f9e1a7412e942898cf319c2d28c68a87306c42c3543798ee31ec2a58c8084cf1c8c1339126a8130f041e38cb0a71350249c4543587ae313aa19c41521f950c620a9422a85f155465a542d9a460f5c66b542b8e7e1422a14c69d0d920b6aa13c133005d50965c6854b1711508e1b08363005d50062209400a8330d94a0c5421972a2ed42a48baea83f036c23545338a66149c38b541d89da4ffaa0dc5bb0bd150661b3802ea82f505c53485591ab5505e2a9854b14d5433e39190ce82071c8c081400380c6000aa0ac6f909fd50060a28226a76f50049a15389995e0f6c6385293a5264e249db8da0a827))))) (q (q (q (ReplayFast.packedGroup 6 0x1c6425e89fc80f71c6438f85530246047c5604069801e1c7438f8b1d00d20f349f54069963a1c74502855b15f1003e1d4800e80774594231400f801e08cc1658e6c801f08cc38e871f1bc600ec32384cf02de378c03485b70076191c03d878b22b6201c38d87190e3a1c7c34382bb05860b24314800f068218a47298e351c561904230948a8c8f11ec72a4461862a0c1c725445f84a602fe18382a0801f195c230845f1c6a02fc00782a0899f396c1a0c4fd0f9100ee0b780690b6e00ec644878b046639747368475099d00ee38e871b0896128c2a385b702de04643aa87531ae6014c02c84c1250e191c0d08539068238846fa8e6b03e200ea323c16f0466062c314805f1cda38547168df50c8e190416480fd0106038c71b8e6f1c8a01d4129831526de001c9524c8980f6190e23a8e5c899f456c403871b0e321a1c314846108be02fc267800f054239bc3218e368f932ff41e28cfe8b6f00d46f143419c42174c73542418e361c6438f8c3d024a2cb2034c3a9191208cc1208547231201a43e485b7262e0d0406f53178eaa08bc2dd85e68b6f1d542db85e48f93151c38d871d011a023c00a80270f92114472d8e1f1c82394427e83b712cd0d061a087050ea651621a0c3410ea60c943785189873a151c6449317298601a48c454c3819e0faa98bc755045e08442f35189991209041f686cd1f3d43d62e5920e8f931c0c383802701a21f242a081651f1509062a38c890eaa09027fec71f0e321c74461871b284209c44d9cda9136636e24d0c54f1341322638f87190e3a230c1d48c8889ef35c44d98d5c846708cc27b871f0e321c744618e59877e50ba70ec7530dda462403487030e0e43d406f84db0a7526862aa8d9a846739647fe82330a8e197c38e89a109fa267c98b49a180d2197c3aa87530bca46242f693170b6e16ec2d88fe7046e023401389a111c2531470e81a512c13ff627b82330a8e197c38e94c71ffa505c98bc0690eaa1d4c2f291890bda1bd42db92ca9ffb1c6c38e854f29a513de119865f09ee3966239847f08f21c6c38e8e551bc639746d7c04d22a935ce38d871d22a913de98b81190e321c7438f8d63181204940918b0514e213dc3a991f689ef151c03487030ea61c1c27b8d730a76136c3764d7381b61d4c87a44f78a8e01a43a984f723123ff227bc54700d21c0c3a987070a7e058c8c480de8467151c034865f02321c6c38187190e3e1c1ca6784f7262e35cc27e8daf1b0e30246be84b3024a2c14a688d75046639642d185d30a7e062c71042338eaa1c6c38c871d0192031c065823329860ea40f3938b01460294a10844b065e390a72cc5470eaa1c6c381871d0e0e535429d853f1cb2119c22880530316079aa6ac54700d21c1438194d51ffa11a426e86529ffb3ff406f820b1ea1535638282a90daa4f9aa68c75529a936be27b8d73299e151c3aa871b0e321c7c2a48daf187a36e409294d5165936be6b987550e321c7c3378c471b7e0494a6a8b349ae71c6c38c871d1b5d13de38d871d09ee534433886731b4d13dea6785470eaa1c6c38e871f0a9e152c6b98d7129aa13da6b9c7550e3e3d9c3368125160635cca6ac2370bd9533e38d94cf29aa153c2a98a6f0cda29b2a6ac71b0e3a5344a69c55b0ce229eaa68c71b0e3a35743368d60a99f1c6c38c871d299e53446d7cda91b5e19bc6b154d182465332a67c71b0e322a4c54b866f14e1533638c871f1472154460454cb8e061c1c10282010a7d36766ce855914f92c7638c871d0e3e3094540811d16392a262a585531511532658e81231581531e08c87550e3a1c7c9a888c09517152c2a98a8a99a7334c1df8c20a62f04643aa87190e3a1c7c9a89317139501a6381870700d201b42a054c58eaa1c6c38e8753002a02442608452a9871d547fe80df01e6079a120c2410bd9530639e8392a97f4db42a254bd8d4e17fc34c54bb8d421b1437654b1a97629741d094b0a3f30c8c8fc521f8e3a487aa5dc3bd149952e63a7909aa96f49c44ce54b58da2194a8f2c01923c952ce0759160a96328c4a57c3bf149952b63688790a9570a243588620835f06bc01754a98d521bb2a53c7370b9a1dbaa52c7350da21952a51c4ed084552865c28b7f13ba2e029bac4e50e7e05942a048978e3a225a8f5c5a526e9465698385970aba444602b85189df717fc77d400785ce039c00780071fef1f5c3ec877d0fda4652313c6af0c4d3e8e2cf851e9f2b198435b872922213e3e36192369ea31d540f04c6d9a8232ac1ed8c6c9c3717f43b74deb8866183a6f4cdeb1c3607246f44deb838e070c6f54f459e8a071c0e18f509e8b3d140e48ff69e6f3e3c79b4f93a3d61b7a79ecf3d1f2607147d14f8d9f1a07147cd4f8f9f3a07147c74f3f9f4e3cfc0e28f949fff07240e38ffea497492c373490f93d6243c1388940a93f1c74946549d804e113aa4dca99077e2a6aa4cc10103514b6696c82da9e433c842b98f1aa92f13549b15495a5b24452a49c40f09921172a47c017291d02f601580170d4a02f27bdc3bf16dd3a2e7bd81771d15524602c802f08824deaa47c02b089d5236016802b06d244faa45c25305412cc6580866f1661522607a8201049d4d669ac9086a90f17dc33b8620a6874d0c10081e0a90b01240a74b2781ea093a508ca111a66299410d8af4942328445938219151d) (ReplayFast.packedGroup 6 0x123423784a3089e3b82040c0d1019e024404793088077033c066887b0076020439e83f48103021c04a808102aa4c5432f8659007621ec06780cd2875021e01d887b019e0334048808d0cbe069c043858c834f21ec01d81a701a20334048808d04ae46ba0d3c0cf019a0244046865f0b1e162c043c70d0e2250ec32c40818c5205e4048808b004e005404080871cea3aac04a856f11c6069c2288ea6834f103c264846f094a3fcc22e4095810e21ec0bc80d1019a009c00a865f0b9e07e439d809508a207dc4d8409589ca15742a0408790f603440668027002a197c39d85370a5a021c2e781f913d6095c0d38095089e14620d3d303071502564e589eb02f2009c00a8453137e10e44d884731e2d021e0488027002a023447189c71f9a114c3a889cb13be26fc4d8854927750206040887b0076033c0669148810318a40bc8091011a3a747588eab0ae6133420789e901223aac0458e75004e005404a403b90f605e40328091011602040138015011e023401d839f1f163c2420581f5034e3a7473a8ea31d623aac2b984cd081e021c2468095894612942278ea6810f0c3c2b983b7103e207441087e70f821e8c0d681ab012a002c043440b8cbe3c240fc88e308161f8c04780911dea022c73e8027002a11443de8ef08fc7197c0fc88e30122022c0138015011a0edc73b8ebd08a23ae43dec34b03ee2282205c65f03f2238c013801508a207dc4b041f981a203344d785ce834f3c240fc862900ca024404580810046023c046840b1e4e3a1c7608ef709920edc18788a71012202c3f187bd22ce46040d380e51db607040e38ecb23823a62453c0911e4e203e20784c908c5102e0fc86290122009c00a808f011a13344078ebd1dea0edc18788a708c6102c7898fdd08a1229e048808f1dea022c74184cd00ca0204404880b0fc6459c8c080e71dae0af477f480f8c5202344078ebe914312944cd480f8ae64b5a01dc87b0c5205e4048808f13f2203c4bd82ab0fb6265c1eb8f071dde3b7c264840f0076275a407c87b13f218a40bc89570fb6265c1ec880f078a2502407c0911e0e103c264808f1dde022c73f836b08c62024407877d228a275c76f82b3056e3b44450803d04aa09ca43dc65f0349219ea3987db87321fca33ac97112ee19bc4b043f1926224ec3378920871727dc33789b0834b1cd42ff94b482f3197c3ed8179034a095e3ab91f0834b219c0d2873526ce1da412b41a590ce0e2c33a89d5011a3aec0478ef312a625ec0d283b71e090e2e06780cd0e1a1c449b3865904ae1da41c541a5819e03344bd83f1034a4bfc4784867811a3aec048887a84af023475d808f1de63c141db897a82f3023c779808b07560eb41d3839f04ae0adc15981791dfa0be476a82df114d095e314808d1d76023c77980cf019a00540128ee304ae275c3eb87e312a23b5414c82dd10cd25460478ef304ae023475d808b1d02033c06682e310cf021c4cc4179819a008c1cf83ad02da3aa41d3808f1de6030c045865f056e0acc77e82f91daa0b7c481860d1e2226bc0bc824f1d891f6e06680c3004e008c00a87db138226e44f789510cca0eac1d683a7073e05b475488b902f23b141279303089d05e6011801502e205e474988671e3d25460468ebb019e03340488023004a0eac1d6839f02da0abc4a88ea91dc60df43168f051e460fcc97887ff1e4227424f7c9ef134e19844d649ef8cca19a44f349b98122022c7408f1b1e2212941a589b90cca266a4e0c9eb0cca26c24a9c9eb01a203340488027002a02344a991af0b9e164c47189bf08a6272c21c8f1092a7023475d80911e4246c44ea487b8b123c844ea47db93ea033c0668023004a0e7c15789531dc60eac1d6816d1d520df44cc47c98d5e477232bd2870981187e016802b06d1179e357861e8b672bc457a89dd15dd124e24985b30b0916de358926c89fb023c048842e852b1ac4224829489f30bfc25ec0f301650d0614282fa863719bca3b42338b86473a090d1850fb5046e24a869681df310461c8667187501a60758e44801f0c6c32a40078e36003c034800701de048c08d854f14da001c007806901de048c08d854f0242151c38e9417068229ca090c0070466003c03484fd09f203bc091811b0e460db47ae411b8e321c749c387190a8e2a3407787190eaa17b411e83c514c503bea66871f0107153c2a98a2a800f003c38c871d0e3e001c51793e91849001e003800f0e321c740418a810aaa29a2041c719000e1c742ab85591ac5001e003871d001e1c646d08a790ab6505a003c069001e151c08c8341000e1c741e58a1d010651c404dc3c514b1020e38e8a690e3629ec89c80af14ea112c21986471bc1001e034800f0466046438c871d02ea05fc0c0811b0242020c6d980072272375425e8399071a50b46ef40078e321c7ca3889c1000d020e090811b030205d4034800f0466046438e855b1aca1c8c8bd88750fea020ca38800724ba33fa041c71d0e3635741e58b89227202bc6f3844b058637846ec860b13dd001e3aa81e703ca16dc6f38dd51ba20aec16182c90136020c6ed8dd91bba377c03183131f06001c07745b7858e0b0416582b91c32133e7248e311bf221ec71d44bd8e321c7c90e8dd686831d54908407b847a179a034c00f0e3a1c64034807b068204942d54461a29a183a1a0c07b0e3e)) (q (ReplayFast.packedGroup 6 0x1b0ca15422f845e17aa3f3ca0b1632048c55e47e3947a28fa3decf2f245a2b0a3bac26b0d3519d61eb83d918a915f61ec94348963322c66c83d51a49103e3998774861b0f241de8ad085330f1c1e48a9e82f3341c1de8cbc81c712c42be9496812b00640168450807705e41868095053200ec3f188fe807700ec33580e302f20c3404a82990cbe19d420783c7120d19d636594a881c7038c1d2830d02f200ec3a0801d053202548af462b89ca4ae2207d15300750a663f9817925ba0e5414c430d80760c34338840f11fe0f2c315803b061a19c44c287bd124118ae20783bd078e23e21f8c14507e1103e2078178861b0c34498862b078a2632315c30d126205e496e83cb12050c364b88179103e0f04481417982f219d4186862b121519d6186803b0ce619d41e089608fc70f1c4c24675807619cc47f43f18b3e4d4209cc13926a105e60bc803b0ce219cc4f34179807626b433689a6812b0d2404a40e381c61f9c01d931912ed038e07187e702f21f8a071c0e30116023433a81df07e24c74970467587e21f9c0bc867512764c741e0890a8ceb0f0c1f8817901c600ec0458023002a023432f86730cce19d40a5814f25ee4c7440589550782241a405c28d07e119d6490814511c1114e357880a87e31f9c01d8675104219b41f883c311d90fc63f383f10cea038c045808d08a520863f383f10cea038c045808d1042239c229d2f710120f0422948218fce0f0c33a481d89c2047c28043f18fce05e41f847e789fa1f9c40e8821103e0ef447c481d8fce0e841e3881c9043207c410481d811e3bec40e4821874223ea40fc08b011e1ab4975481d8076263433189909013022c04792ea8fcf13f40bc803b011e24c43318efb126d16062c08f3c82f30f340bc80e3011602343f381df10111f9e1b580e3004600543f34809878a0f2c46f92dd11a105e601d81790ce620241e688e090171674221806690130dac07188868fcf221c0a4417981c60dac1e6888711d9038e01d865f01c605e43f187e7101226b433589f10bee52ac1e5890a901305e43f3803b13ce19c44d647e781c605e43f1803b0cbe19b43398667134e26ac2fb94ab079623fa3f1c03b127619cc49047c18d62233214cc29911ea0f0448a4299877e0f2c47c41798fb6038c14c84fd010e05e4045808f23e9021e00a8025010d0a6627e80e3002a00943e0840b05311f063ed80e30116023c17c8179a55e0f2c1e3891a81c7038c06680c30f7a091c127859b26a205140bc81190f821f8c1e0840f11f505e607187bd019a030c12782470b364d4408c81450f8205e41de803b131a19b44c9417981c6033406187bd048e093c2cd9351028a4c7408c87c102f21f8e07187bd019a030c12782470b364d4408c8145077a1f0601d895d12ce22cc4b487c1130244cc39289751f3e0f1c36588f9263a19d23e0c96711664a244b447bd872a1fca315c3c112ed114e01d890b0cda240a071c0cd0186038c04689c70491038e2ca91ac807700ec4bd80e30076114a043c349053100ee01d8015004e009401190fd010e030c3158015019a0eac32f83ad049e022c04681df004621742af89868c570eb4398865f0c561dd62af87508c570e7c1d58087019a008c0b680c3049a0e9c00a80230296030c03f808b011a230474a8f3b1f223e849c19196810f197c4d780868b5f0d2437745678d4e47c229bc6b321b9021e04392ff11e20f0c4bd445b819e03341f5403b80760e9c22d448d8122023c9b5445d8e1e1c4c329445b807625ec071c0e326364b8a071d2fd12f500ee01d80e308a7219c4a0440f8692102e045808f25e90c3e8f9869a81c70eac071839f075a102c066802302da030c0458015011a0524123830f00de103c0b9817d1f91103e7458f8881c7197c2b380e30817221c32f83ab019a030c4d7824e8717197c23b8ea481c70eac06680c3048e00540118149019a038c460838b073e05b21c5c55f00de0e2c0c08eae8717022c046830f9146095c23b88b881c7005401181490122022c046830f04ae3ce407183cd115d038e1d58477130a033c045802504323ccc0718033073e3c34314862f055e3e5a187c8d707560f1446f430d8d62022c04793f084af3d1c79b403b89fa00ea0fcc5f70e621964159895482f30f0447d40958116023c46e403b807602540bc41ad819e03340fc417982f206b20fcc7f307d506b63f9808683571c3c3ba41a78186005403f4179818600541d6807e812b0e7c04a8399132d02561cf83bd12f5021e971897a8077021c01d8095073e270204ac39f13e9021e01d8179010e025431787f313220ef44ba4095819e009415780cd011e023476e8eb707ea3b7c3f983b712ba25241ec8980810f033c01282af0122023c3ad8087012a3b747728eed0992103c31583110d82278c42d91ff101627c4337845c812b197c31789f5102e18bc4f18091004e0054047855f13561144237866f1de23c4c78c830d0992103ca414087810e18bc4fa862f07560e9c4c883c5126d021e0678025055e197c04389f5102e009c00a855f135611442378ee0810f033c01282af010e3e2c7504087819e0094157875b010e3bac3b4808f1dba023475b8edf076e009c00a89610cca11cc23789eb1dd23b842af8450810f023475b81f301223b9420784c9004e00542b985af107620e4405881b08b6) (ReplayFast.packedGroup 6 0xf64778c3d7177d3bbe9fa8be49ddb3d9c9eb4acd87ae0f545664eeb9f4e3b347eb4c9989da3262774c3890a813b9e2fc8ee58d0652aa771c22104322b62770cee115aa048c4ff4ee1824a04745244c9999321612318c4ed0b8618c439b92330a7d3b7e69b83bd19d93b761e68ae49b7f0c1c1298dd1053d248e6df8923166932662768c9902a53b6e1c383ec9daf13b42e186310e6e1dbc85b8209245d3b5646e93369da3271c2d893490bd12376296923302a5235e46b88dc9d9f1b141194ecb99520f2456d493d927a0efc1e68adc9d8b19b43398cbb07862bfa760c5cb25692a2636887208b172a242c54ebd822606f275dc70f0ed504f61df8c2c826304c409e802e9b4317fc6d045af8d0a16ba14fc313053d18ae38e862a8f5f07b43d74eb98d423b3a75bc3f126bd3ac63598fa491c30b744704eaf8b3a4f4a249c58f09253aae2ff94a49d53159498b4ba3869a2e8a0c4c18929113a9e2b093748c031cec3004ea583864cfa190c6a1257901ae03583209d471ab47e94ea18b324d4a4e9c59113a527ee0ec89fa9d3b1a8c9004e998e6e43d2749c6a11f1d081e2729194837f081c0df4e8b8d4250a22b5c56b2529239611d88e487c70f8c9d9441f8b3e41c20e6c415083e147a095c1cd02551ede34b869d09b61eda743c0f11f95241e02a912482b70c1c483400ba2a21f64005815a896b014c20b84b5089d240e06380c91d2e409c08489029d073a0c47fc8ff08ea11b478a4e83a152424c23d8f1c8ad3165c2b485e49d034f0430948798872152ca5b48458aaa1754421884510a221e47f793349ba70ff46e94e7f9dce1d2273ec6ad243d39de1ed8f6e9ceb171c9074e538ce24cbc7ac4e4b8b36446a715c4e1125215e408c929089531224254407b8b3601ea3cbd1730f2d378635b872910c1377e2a7939e91d7165c4754ddd841206ea6edc5511f71278e13e89e29bb31a144d746398be2199431c48db8d620d1446d4dd7824a141a6eac44b08a2014c8784dd184a60b9c073803d1fed373e0f881ef025d09de13b85889b93370c06f85c91c35370e2e392029b6751ac24e80df0b8b171443d4da18da248dc34f86a704c5367608883689b371a04a554d8d8d3a1a5c6b9c3250dbd218643086e499eb1adc4c845198b3a146264ec51514f9326691982d0991317dc95c4c6d81f2093a635c3bf1681316630f92189883150408393e49873015c28a9109029d0c9e19382ae830b0f0c54f402189ca496c28c8057089e00ac20d84150a761504107818502da00844394b71877e2dc24a4c6a312912f461ae886e976b170c5c1c4ed12092c766ae855314d92c669e28d6108663632577cc47077e33da438c17710e12af62fe94a70d992a8e39a85bd153b1b6c3b5479f8f3e2a741de8a9a8f3f0f1c3cf406d80da50c2544c1b7037a082c2c24a7d80ae413c2284a79803200a40a547c9805200b49cd87c908a1290602b91ec8fcf1f9c520811f024a28d2520ca7d023a308205bc0f1016d1e463628790947f13342314a3da3a21dba50ec3d507b63432505c05500a20792126c0c3019a0932503c6ad112d28169218293130927ee07889f9809e02ca4fbc293131b1d5c4c6927d06ed27d638f94230e2d175e2d285d693e31a7417f84d726c914ae35086a706ad116622c852b13d619c43358dc293d714ac4f58dc893df1a9493449eb8c1214ac6e749e992e219c486c49e7805a0b6c192805c93c7490c311461190a21fc499e861093bf1ab4143901293af1b143b649d58d5a0d3437a46c98d9247ba4e8d42306ed111621c860e85e7111417949c182820dda4dcc6b3060126b665283c315d126ae65b83bd1a01266e015801b029126664cc811f02462afa4cccb1b023a308a4cbca891b39215642a8f691ec20b7c7b149938bfe17e434349918cc217c4a2a498d8882112428b8226930f0d8c099926a930b1ac431247d5806e1f524c0c7030eb125de1e08bda92eb0efc67549718ce2184a4b4c4992409259e148814706ed2576359926691731ac41448a5e8fc71f8c45c83d907b6290a4abc0fd06fa3e0a42ac85520b60b8c81a485585ce0b8481844b38412517a22cc45910aa12cc6c349558dbe135c34e49538d4a48da4a8d2870d2d25262fc8624926f1904872817b0d0e10843518624923710540bd486d8d4e0c0214fc37d053d192e32586510e2d1d9e3b386910e2d1ec62ff86930ca90a8e1be82a30f6221b248ac1ef06121e62485d13f2545002e005829e920f18bc150463fa33e151231dc63f0c75240e05181e691ff426c2388f2891f74a4ca0b925f0ab6155453c48f9940a281c2a58a0e91eb504c1de929891db154c2ac8d9a91cf2e0c1de8b7091c71ab41a4834091c3219c1e083c717a1237e6368cf507aa326246ecc971a760f5467848d791ae31ac1ed8ca891af0f641eb8c5691a331b41ec83d718b1233629785250e2d23064608b5716be0f6c5c248c1a89e2d741ea8b7291731f8ca068a648fc71f8c52048b3a7123272457cc6907b6329a3d7c0e90f5d229e1de8b649147287c5da48a18f7a2a0a443c88711422a8c0918a989143047408f8b44910f28744fd8125142521ee2ca943890cf0f141e583bf16bd217630d8a43078a289a252cfbd094a3cea42dc123182520ee71780071bf920e6029871b0e3a4a0a410c08705fd207e0298d729017))) (q (q (ReplayFast.packedGroup 6 0x122c6ac8d5d1ac6357c6b5800c8917027422c868708ba112c245884f190135ae38684230afe480a245c09d08b21a1c22e870709be112c2454575a49a40d2245c68708b20f042ba87590d4e40d45c884390916402a2bac3bd1a0a342c86d8d0688bb112c65d8cb5196e330465e84390e4a435c43c8e671972108c36b8f9e813b02741dac3ab07630e9c45d409d813a1d543ab83b10e6a17fc3688f210e2e43a422e82bb1fb10ec604e83b11a9635546598d531a92353c6a884e10be20ece39283bd077e0f0c67e8bfb15ee166c6a6854b1f5a21dc5e8839518e90ec63438459013a35ac65a8d5d1abe0ef467f83b321d2357c80790ad076a0ec4831908b0d260f8485f90c30c6a415a1d9cd631ab200362f887252166403c2ba83b3001935ae34384590896213c65d8c819afa1a1c22c83bf0786300c57f859b1ae2152c85c83a50ad9213e21c909e891717c47ea884f07660ec4380907d0e4a1cb41f08c80813b122c04e4b198b461e9a04ec09d19660ee61e08b870d4e0efc3ac871f17f5027604e90e9077217fc3688fd905760692360ccbb1982313c65c872710f10ee604e90e90896116434383b9196e35a46ac8d6d1ad64f64392900b10f20ed46b3905f0d263e7a1dcc3b9196a1a361e090990d4e2e221dcc68d0d0e116422584e10d8232fc6c38d811af62c6439285f12016417c1dc84608d831a34343845908961b0421c900b20be0ed421c8cbd21ae43e442b8737278614ea360d0350d4e1b02346c68d212a32d484cc3bf24ae2ff284ac68708b2112c8f186c09cb710e4660801319791b0665d87590c671c7c30ac3bf1805027604e848ba50a0eac188c311076f0f041de8b7486232d841e38c9e813b027472d920f1cb60edc22583110c290ede2ff86d10d3d0c4622c8687206a428c3ad84e10872417c733900b2132122c86b83b7077241f43b4869f214a17bc302831108c250fc84a86330d82524a86bccc1197a1c9443c85b91971396e35390d69c3f487465a468b9ce632ea04ece5b013a1c6488e868b0eb1027672d8e1f013a483e65983c1170d027672d8e1f0139185665b83c11715027604e87350c29027622584590d0e40d404e90a3996a0f045c4409d8872027434587888d834ab43605035a06a32ea70fc6a71e421a1c22c90a31c3e32ca851c6a71e421a1c22c844b21461a9c9078e1f196948761de8cfea41f1a9c8f1c4390139428e34384591976387e3ac8e1f07623942739c3bd1a09396e1918e5b0ea61a9c39b92d89ccf428c84c85732015396e8f1844b0eb21c1434b87690da211643438e671c3e39cc72d85731ad24f646ac499188722642906c67924fd48066b193db1af92ae600284f3157200ba8fac7172163001485851f38912129a8f7c5b50ed547b62c991c8a3bb10e467f51d78d0a52ea8e8c60528f9470639b8153288e4cda8dac59309321a94482858921be13d40db51af8b1e151c31851a38a6e2d828cfc5c30a7d278e00289e2a32f1b449a25195a8c6079a21ec43d0a3146260028141284d46167b986731cf53e16149830092bf1a942cc9256800b257c00283a11f0946062d1807a9b8b175437285a31b8944fe89f8376a2cb05144b987151f45457e0a289730e2a146a8aec72b07b61d8a0acc15903fa3fd28a9c5a51c5514f629e8376a29b11c4812453d8e2a14f28a4c1451f4545162c8926ea27f1c5428f49b98b624cda4c1c28512e5200e05789b887ff200c1ff495f930600141de895ea24b1ab492b511b8b2e1792882c9ef0e22241287cc5f10cc2183a87ac23927f1437602b93a4954b2a949068b4aa1532a9c1e68b4ea0e310cc257505b9e5a4e4c85641858782061281ac3c1171d40c634b869d064a4b627abc3cf15a12af62cf8520838f2af42fe8788838b159411741c38386071c0e28fa083873cec0e18f56a04f1d4c376501399ee19bc66049d9811a27627ffc7550bc93fde1df8b649fe7134ca514fef8ed60fd27eec46f215115fe2bf84d508453f5e1ed8cac835f4ebc0d74fd3826214727e6c71709e713d4279802e9f9317b410285e49e1b17e47868d8c8baf1ca42eb4fbd896e3f2a7dcc9c9155d3b7687c83c51db93e9e21984a69f2f17e47ae437d87860efc560400b86fa46d4184800b0fd91e36752878d1ed13c1e353860705ae1a623dcc08f0f712b367838acd15c124ce49990ee9f1f153c2a58b8c9f17181424f869e9f131d5c34e4f83933228340928a369ed300d4074817d00e909ee38a84e909d609ec4b94f63887244bc2224f618e1e1c4c32a4f5d851226127adc6650be237aa7a6c2d704d93d1e24c89529e873d1c7a193b518393d1e5158a310a9228ba7a1c5570a9a2ff20dcc1bd037606e408a802b01b63cf623585449e73062c1254f37841606ea799c67d081d224e449915d22d93cbe2be8cc29e4f152c4944f238cf64f32790c6d1246d3c7e10194a69e373ffc7ad81c31e993c6600a949c9e27135c2504f118692475a450c7370b721dbc972820314791ef67a188f0823b1ef44508b1f023a309a08bc169022d24cea1f89329e1b1b5491b4f07959a468a77fc0850ae6132c8824efd84f20a1c0174acd959a3bf457a464b84ca192c15583689dfb0f6c5634ef7838a04b2770cef71dc2289a77bc11d023e2f5a77ac4e525152a0654094c9023e04746124a819502283c0928a389de7) (ReplayFast.packedGroup 6 0x144294791800a3f9a37cc00513751b2e00290f281bf001406f402f800a00ba346c005218918de30293b08ba710e45334423a402426a14cc29915c60f3c5ba43b5876a2b8c1e68be6876b0f141e48ab0830b342c1e48b04813b10e457b400d801a108c04e83b5030a0d56362923e801b108c04e800d000a165436286a123fa49ec3818e7513ae0d542fe4423876a108c2d7c3bd07862b8a2bac7371daa18c2211c00d0b2a027445d83a38e3e49ea04ec09d07560e8a1d8c00501b64d321d1c3b1013b0ed404e83a30f210ede1de8d0a874702741da800d07460f041df8b931d62301a1d1c09d0d960ed400683b70746170c00285930846151c47d86310e6e4bc49ab8e1b014a51441df88c288474ce41e083bf0b5e108c3938b591d622f0a211c66d0e86396c640877310ee3f7c93843b7801a02742c985b526020e8c75086f90b6a15d21d1c00d013a0ed41db8eb1117502761da800d013a0f0c57c85950d1902760028423089600343fd809d136248046ba83a3213623ec39b85c3046618dc84e84db0ba6386c11f902087470ea42b6409d8ff6108c36583b5001a027442588fb077e0e8c461484b87820efc1e186fb170e2fec57b871f0b2a49323fdc423076a1fec04e44458dee1c9c2228c748ff700342da84230d960ed41e187fb0f4e2c123fdc58f18d616d437d87a715ed1bee3368d5888470ed490e86cb076a1bec1de8cfd1a164e2c21186c11a051bee00683b50b1e0edc92788ba8df3001439a8aa31c351b2e1da8615076a0ef41d08d0489271bec22243b5876a0eac1d883b5801a124c1da86ab1f4a2f4c1e58d4d16c10ed60068cbb09260ed46608cb519661b2c2da858f268e15d699c848b909647021daccc109160ed4659448b996a122c39c85750d9732e4a1786c10cc632f436582328d8310e443c86f70df2466430745758d8a47ba245ccb50872313c3938013197a1b2c9a387fb091617241f58d81063a197c3794493998232ec00685770aea1b042498da1189d124e2c98cb512c21c9c72d8bd307962d8435983cd0eb22b440578493202e32e2249c0050e061c1c2da84931d42386a72dc71f23d91b062ba8cc10aee32d40068cb30d8236862e193388d83330465d86c1189e16d43938d810a8e01ec8d74d81a53626722bac8bb193e00346c08eb10ae9360665a800d19660e5c6c04d878aa635626c0ccbb087233042bb86c10b6a004c8cb8cbc916322c45684d51875223ea1dcd42f198100366a8800d077236040c2800d077235446c086ab0f421dca6c0cb611eae1aac3d08d069ad70ea45224d5d87862c126a9c3bf181135460068d4d0771353e2448e928af702bc74681e5091215ea6a6c6ab1a971b141a486f09a930f146014c6b8a8e4842581c3c316051dce1e08c6a87730ee41d587729a0f0f2c5e94c81877e429a458c3cd17a51dce1dc8719001a22c43b94afb8d4a1a6a458c3bd076e0f0c29b8ae28ee71c643b98c9e909f1efc3d481288ee70c341e391a2877300341dc8cb50b5f0f041df83c317122ff42d78af8877300341dc87730f2233023b9c5770ee60f041df83c30cda2e4c77685af20dd15de65d866d197d0ee61dc800d116215dc3c8c3c1077e0f0c5ca8c090b5e2c122bbc00d07721e4445883c1077e0f0c2bb8b8b17fe16bc57d457787860efc1e0800d09c215dc4908b4115621acc05785370e06213c7f68c00909f00144274577872a1c7c27083c30d4a1e8486a8ac915fa1c9c2a5874310ee20cc5e885f116023c842bb9196916333040028cb709c225841d08bd307960f345b08ad10d6602bc29b8fed0e0632e4427c23d1162031c06d85bf1c3521261d18a448f23003465d877387820efc1e18b8f18062bfc2d7c71f0a6d0ee600683b90b5d18ce35980af05fd0ee61db86b3077116be00683b5993e0ed43598575878e2d8222bc3bd084734243368d0a87730ef41e188bb0f422b8a1dacc9f11761e84186426b864609ac6b5949483ab1ab42d7400d83aa475c00643b3a3fe474419041d5801a07546a58cb31a920ecc67e83b50d960f0491f8b86876b35546a887251a9e17c427086c50d421e4463a835d17a221dc1da85a32232212457b84890d2e1c149f683a91a9a438c53343b58d8a473a1d9c3bd1965075600681d5038f001436286a123fa3a640e3835586aa1bc20eac1d5243a00341d9867b08b90ece1d9800d0d8a0ed46858d070e4a198c43c8f9f1a050ed61de81d4876739cc0eac00d197632d465b8cc10872075465a86c50f22122c8988c4e83ab32d421c8cb7196a1b142458193117620c438f887f2286432465e8c4f0e6a17fc749835f1ad61c5a0dfc3bd1a1202761df83a1180d00361da800d013a1b442ff87350ed61db410884571d2e4a9c015871728fa1d4c34b409d813a352c6aa8cb31aa635246a78d5109c217c41d983b8813b1a1c22c800d037e112c04e84231aba0ef41df83c30d1a2be40ea81d703a2427c7f88fc31eee40ac21d80fd02e203940f6914e88471a1c22c844b109e027464086330ae9027665d8e5b196900361da809d0e221c3400686d10846368432e8535232d108e388870d084643a42bf80dd01b63f643b982ab1fdd356694d8f5889173e7ca17445d834a3aac8748da0801b027426f800d1aaa32cc6a98d491a9e35442f883b30e0e0f049268b86801b1a1c22c809d08ba)) (q (ReplayFast.packedGroup 6 0x21dc43a86bb0b4621443fe90cb0c1618fc273841113a63e8c0d1841708520eec3098e8104aa0b4c4dd87e5006245ca31fc3a11a01182e08792bf0742340a2bdc237088a115c2d58727001a32fc2bb863f0a8e182c65b857b074215f22bdc14509ce3e8c214933310ee20640978a670b4615ec659463f828a167c8af8abd04de3aea305d33310fe20fc95f9279197116ae1f881450b3e32ec1e08b8f09d610a492d92bf0a8e35c486488ab10ee168c2d288191ad22c0c2bdd1f313a5115e0068cc3077a0e846864445989e0ef41df8c6106230e845e14237846e3a4c11b800d11761b741888c81077e302c5fe8c03180e2f0c3918eed07b6115c6c08e77219a11145fd8c050d6a3d1c5ff44578a8e15ec461444589c21c8c6c0812f24622fec2d28119015e51c46004311846e1b7445d800d197632d46278bd3198615dc39583cd06b645ec568887710ea0c4465b84570a8e1114a1744579b0249c46598429015e2212188c83309c21c041b6860b085210e4308863f196508de11b8a9f046e26ac00682370faa1dcc186831108ae0f0c1e08af915fe1a2c2a3854b0aa62bf42d5858f0b6245fa345c72b1b022bdc2c98b0288af0c3465d8cb5197e2b4442486fb079e32cc7588b60846f08dc66083bd0742342a222c5b100f508de11b83a108ad08de188800d148a0ef44cf8547134e08dc34583db0af60e9447d42378a8e4e2c11b8444934f151c6868e4b1b81267e1e0859514e24ccc43b87fd134e2c1c4cf8c771ac22e241ae83db1cee43340978ac91abd2c1e3918d8107821654581c71f24ae47b43538b86934f4ccc43b87fd0b2a269c6bd8c7d171e0d741ed8e77219a04bc6bc8ac98d6a168ca5e8f070b5a0b3c55c83bb015205047fc4a71801a35fc6c48d65172e1bec7588d56948b003465d8cb514e2151c2a9942f148a08de11b85b10bd529c6627872719864ccc6c08877222632ca533d0cd1ede1ad47a38cbc935715dc7628b02909332d42a9884890df16649aa47d599860f0c58347738ee6313a345c5471c96321231fc11909f515ee8c089c286230e8418844fb8b4215ea188c30d08ae0c441d284459c3e11142a983b6888b341c52b4311862200342be83ed0c7e423c1d2856d0b360a1481e868b1c3e0edc3a489ab10ee0464428927106ee182c27d835906c621bc34480af088918fe006857d07da18fc3ea49ab8e9221dc4158929135518fe34383a505920aec161856d001a15f4188868b1006299c70f83b70e9221dc43a882b10661fd453887270c7e046489993d924e118fe393859b0e760ddc9a8871506b21c4c1b183830d12055405489d108ce1514869863f0b4635947158d6e94e331dc63f86fb18e9287636986d501bd115e2bb84570d1515f62be8a1d18c129be01b85dc8fab1a1c16482bb05960b0c3149067209a3c2c81d830704a603ac3ea4a1d8afa287464f44d38da64da4269923694cf29a45378a6714d915f679783d50afa320a533ca710df6299a135c6c50d4209ac4eb4a9f9aba33023dcca9f0f711dce1e18ac88dbb1dcc36e4fa5862239f41864d07877a29121d9c7370b861dba135c26b076522c664088b0801b00341e183cd1a0e2f4a006c00d1a0e32045684d078742341a75dc4292581341e006830c89d7147c89f84eb09d20a4413f802e8aeb170c2ba45af86720d1c06f430d861a16bc64f4b9f80fe0b3254ec5cb01bd2a262cf92750a3613ac34441cd87c206b42fe400d801a25840e649fb8b7e1dba4b0c59f2259248639b85cb15391a268ca81e4839b0734006859f0e3a1d647d28961026a05140a184e513f61a2439b89211f5a42c40f190b7047208a4544876f0eda172c36c80de951317f42e586d71d7527ee27287370286051409a859f0e3a1d6404581d313f602d494f90b1173e03240658407216e4b641f0918b0c3e1c845448769297d25862cf871d0eb213947d180bd274e3eb4344d34f0d1208ca290c59f24ea146c29084eb09d2113c68380532329248649089609f5b3a5ca53913692430efc4904fa5801a3d5e2cf8ed58e3a493275bc30b042e2d0610f9140839b00345a08eb7039a22ea683d0dd089d1b766838b60839b07345a0800d0b3e05141888285074a1b741bb43b7876e330236ed3b70416170c95341cd839a22ea326c20d0a8907361cb800d16823b541d281450b3e1c7413d851f0e6e1dc477e8545039a246c9b6864d0c9e01b40298059009a43740f382cd09b603e436e89d89dfb511c9a14ed5872e3b522bbc57719813b56006859f028a39d48e94e939aa6330217bd13905ee0b321d8c0d9076139d610493729683130c0064ab194f20dda54fc3cd079e2d023dccab107962a7a002c0050f71276600289d89ce700147e644f3800a13ca0d7c005035d399e0028fd2920f0014483427b800a09ea72dc0051df904c600281308f6f00143db4db3800a36ca6e4c0051b91386e00291a093ef00144fb49d1800a2742502c00514091f2600287c8844b00141124d75800a4f524c6c005131927d600289f4868700141a146c9800a1b22485c0051215356600293ac98d700149214be7800a386a5bac00529210cee002833a8bfb00142fe48b7800a22da366c0050d992b8e002944495470014a0749bb800a508a4d8c0052801089e002822690f30014a0c4853800a4fda20fc005083d212e00292ca8ff7) (q (ReplayFast.packedGroup 6 0x259c9df4a119422407a541c54f0ab62a0a6e3c43508663312678ccf116ed12c6258940b07b20ef4629465d88ce19726bad1ad09da35d26e0c71f00da35d26c9ceaf1b25367e2e691369b270d8442482f3137536262aa855b296135ee61183bf19a935e63c485cb0bf935c66b58d6f968a0f045eb4d6b87963fda5c9cb93259e4aa227dc42909f52e3e5c78eca9ad324a493b91bb25d12e3e1de8b8e9607031c5814297812612ba141c14522ca3e8c14b82829acf0794a0189d89ac3086c92385da936f011c4db4c8f991e152c6434d5f8436176a6aec3ed0496084a6adc20d0edd3566617854b183d32ae8228bf296ff0efc1e28caa91bf02a44ef48d18522028418044f591a2237a0dac4f50b9206d42c645778aee2dfa4cbc9970cc623b25afcdab0aa62a52476c8ed16bd355e1e08ca69aa7470c94b4c8399060f041df8b3a9aa31c541b193e4970b5024a248b849a1708a42034d0796d61a2a680c0c9018e032c11c83f506852d5668083c7077a2d52680cc4d07822d5a433c86711c2515c59f4ca396f20f046514cf18782328258ac55316292ac61b08ab099830f348b84c0387421e7a475c5b111d52f7e6018bde85070a0c3464cbd81e60fd4895438ba2720b320fbc38b03ee3c7265dc3cb16b932e6983820708ce310264fcc9f077a0f1c5b74c9f97020f046564c4f829a3cea615d2090b723a842fe4c01832630aa54dd0a9189e300254cca9b07820f0c1df8a989537327c59e83cd1535327e1e783cb1559320e5df83cb16a931f62188d9296c344a41e38b60963b31f458e4c818e8219c41d14c7f8e8201ea63ec55b0a9e29ea5b5c3bf07962daa63dc441154531e687d842f0dae128263bd40502950146028805503cd1bfe4cb866715151b3e2e18591266d05e637f817887cf0f9c36793608bcf110c2f34c758732219a630c5b90bd1313e1b583cb21512eae1e58baa975b0f2c5d64bdf969a0f045ef4c0387960efc5b647f18fe22f865a783c117c130061e78abe95172a2c6cf855914fd1fc61e58f7a8dff1cfc38d803b0cbe17e4351874d1d3a27eca5592c50dfe356420c90308dff0a3c13e802e86df1d1c43b882b0fe21bfc1b7410d821a51825e1c6b11f0927ee38d85f928211dce363936287d31ce41f489fa8c7f1dcc31f4b93878a4aa25bfcb7f078232aa5c8c3c319552e3e1e18aec95b70f3456d4b61878232a25afca870a9629ea0bcc17916be0f141de839717b92d7e1cc8ca9077e0e5c5f84577877a0f1c5b641798aee19c4331839902f12d662c787589697005c05a4b1989ca1512583c66b1b8d2c0e114859503624caa2e2c4ed0b892c06a0e923323612bf606380cb0b9d2bde38e871695a30f9c06f479f8f3e0f241e783c316bd2b26027830095130f1c5b44849828e21223bbc7770a39081e1038a88957b444428d46158e46169488645778c2a15da544c44f1de929c63a986f4901701649cc46158cbe0aac39e880a8aef0e6430a866d0ce21d0468483bd0aed29ae1df8adc935726ac533c3c5148b0ef45f049d3877e339a4d5ccad077e2fd24d3cc03077e32ea4cfc5b1238d212609b802e8fcb0f3461f460b8c162aec1df8ada8fab0efc6784615872e18542d58c3a8c2b0e5c33987410c2a15da3b9c3c5077a2f72345cbdd07822d2a31fcca9077e2fc2305c3c3079a2f722d5c3bf19d9150e401895d24aa2092290c4ef1ae9111658083cf17210ee635a944a876f17fc31543a380f633040a983a11aa5054e03d83b6825f1b0c931407b80f604bc1e1815280f701ec0978ad107423202186c55d1de9054e1e683a117a504be186807b825e054c03d42d18b3e48ea0a9c59f0e3a49ea03dc07b0772354409783b900f6111429082d107520f6c86786b506ba099c0aa88ab0b4615b40a987570b2a1684877854321d21a5a0a9c3db219e1ad445585a3224e21d4865872702a616ac6b38d5b14d640541d18c008b570f6c08783c1247e2e2a168c12f077201ec22285210e4e16ac8c783d3075232e4893887521960a2c08782d08b5732e465a912710fe20fc10a823522fa49dc168c5a305a232da222c07b077204bc0068c83189e11141e983c116b24ef410a8235286e449c43f883f0e4631ec63b917d24ee168c63c82d18b2a054e0a984ed05a25072222c00d190650dc63d828b0b46169463c83118b2a054c276941d07520b4203dc3b9025e166c11e83110a42111431f828b0b46157403d4311877204bc18885210b5608f42cd860b0c7f151c2f6460b963222aa2d5c445196a16ac2a98d6a8b572c641454521801a330c1d083bf18150c461dc8311189d11161e9835122550c461df831084f70fc413d43b9825e3e942228521077216ac1de88bb2716340c45585a30b4a34042ca815309da50741d282d08b5716ac09743b9825e00342be85210b560ee465c828b0b46169465b859509da054ca0e82d1074a22ea168c56d288e150c1688467250d16ae45d857b8b360e8a290c00d19860ef468644578d561e82222cc61077a313a097c12f046f33041de83bf1a160e84604412f825e22c409783a1061904be09786dd1eae08da169c521015e2a2212ac5ad06d104be11b859f088a1c9c0a284570b5615ec1de83c1025e151c8af8abd0a422a241378429015e4b045c9412f825e0e84684412f87b60d741f8814506d619b499990cd025e) (ReplayFast.packedGroup 6 0x2a4e83a8f0308ea41e2307c3ed0232183c54950afa88e14b4208446d88f611b47824eb1959a12c4857860e9b8f10cc6e384351d61328614686790e99318e63183db07b23282631cc5107ae318a866c56d11f6423a857c11f0fc510869438775084211946c650a588fa41da05ac3630d1242bc9ce80b5018e44da830c3c1078e32ba802cc9f0cda2d827eec3ed0fc62a448474f6d804e3e726c8c0dd20c12e666e383c11731109e38a84269527422c549907e9a87350c1de8cf69a2320ac46b84b1253624a46888cc707ae364209cd3e110ee2d84453929b16c501f609c807c9d5f0a344a4441b805a00ac20d8eaf1b293a2e30289e793ce42921eacceb1a660f546494d8b8192032c36f4d858c0a3a2a4d9c31f06ad26860ee925689ef13dc4d089b2994736146c58663194523be7b692cd11de427a7b6d0b91fba426a477c46d215915f645984b10afa402c9c288ef0e853bde38987150d2646e436f4d8fa00a407c7878ef71ed913e627c82fa8c1f235c45984b1201619c421a8507105e20c4400887f0e861bdc30747bd8f7a363c6d44c998b623262805c8b30a9e12c26cac6a5240a402c34b4d8f886210d46ca47bd886610d46c7424d849a1ef2546c5e324ad086610d82191a61284612590cd14210876546821d14c52a4e237907695232a4454950e3a0f23c2c23e908ea1bb235c45990c70c06436e37d8ae4952319cc3388a90a1af298c1de8a52a1a733a41e18b24a15f26ec4f390aea18b13d433288d68eeb11ac9b6928701ba1dd277dc67b1df617fc361945294b7296c2d28a5c9d171a847458696a1033c2c2389080a17f1cdc36b93caa15f1c4c85289ba92ab0b6c4aa50a9999a0f0c58850a796720f0c67d50a5892e4812851c6050d3d170624e85c0a1331a944aa4c7d98fa369a5ccc433086a2e62103c55d061a10541034bbd976e19bc5de5013a02633ba84aca4904362b52841d1f11f3926364c6853e830f061c2a24f7783ee3ddc05d507d9e3201b20c3c1870a7541be8ac856d1b27364c1bb4f778a2a26f2374c6e91eee40ac0e48fc2a0c7155c2ad8b24a0bf18f4466505b8e76441c6204eeb9dd63e1e0be81771f0d415e46681f6a07b02ec8f38a2394463b3423f84791e2940d683b8a979e1211c483f498f931e2a5a7cec5ff0a113df639d85ff119a19624c7cf7d131e3b1a211c44b084514262848521005d3dfe9b18d8c9efb05cc7be8f7e894b12947db4f7f9f3611c47ce4f7d82fa05dc7be84711efd3fae28e91910175288e766909f08f63cb250cca19175e1544511498d81b6473225dc4bb250e07da113c98d044d108e76684229fd31abc3d0442398fe108a766d09b1e5211f485c4eb39d9a3aca756c71509d221241bb4a979fd23fac7564a93952e19bc549502f8d4e2b9a811c94915c610ba374ca0d0dd2283a4aac9550d31405e0658d8ca0170c9416d4ff980ae11427fbc44b1d05052e015801b0295092606480d9049107de0fb905a9fd711c47f54fef84a6255c05f44278e26109a7f6cb2d078633ba59acb35078633da3cec0dd0f39213642681829fcf44bc87c4ee3823e19842f88f6298d731ac43c88729b67331c5238ccf19423b8c93b8cc89a3b1ce48f74c57801a302a62acd130872347252cca590ab2154c68e432986521db2521cdb31485314e6298c5518ae1b046284fdf978e2f243608bc49fa713b439b919e8927152c2ed436d89260db27e6c6e50bb617543739327061607c48ab4fad8a9e360227dc9290326046427d4a03811e022c17f429385261acc1bb8a030e264e52501c293263a0ddc4e88713140518c62c9863090431ab4047808b10420bf27d2c43323b92dee453854b15132dec1de8a8885d30ba49254f8fa05e2fb27c2c6b11ebb1c6c9bb4dd398d63d72113d023227e11241134d579ba6492a4fbc0c3019e0d5a4cac9f7263a0a4c4ca926b204611244dd4b7b9aae2dea7c1c3c7078a284a52cca590a9629727b7c06d1aa13d1e517854b14613cbe9c08a309deb156c63f4eed8b1e4492765c56d27c93b160a1813518d53abe4128ae312b933c660e8d8118212bb67578aed178129fe1858b4093333e0c4cc8a7e96c733c41de83c716c532e639d84e50aba32e254ec5cd15393b061df8ca09d771d041d74eaf878a4df2750c71f27d9374634093a09b670f241de8ac4941310a4502c27b22910a0e14682829363165c8924995a64a28144c289678e26259a422ca09215e265469646499afe1922360c54b0d811f2633888448a1f00943e4428393620fc4141410d8a1e04320e2c5bb038935fe39b8ec0994700346bf49f189d23aba4abc3071ba124de4f88698897f018c4ab4033806612fa33bc4db126d07e633b81f8974f13b46d94b57806e48aa3e4c0190f912456076891496472e9ca1049f7a63a27da502d31d14092bb61e58b56885b10b42f9860e94132bb4504822116452e9ea128f8f0aaa2e9a52bcca30aa6153c52b4ca394b2156c67f48a799460f1c4534ac78aa6280650083c9077a27fa03dc7410e9221dc997807a948731341e18ac6940328041e18a4295d72bac1e18ca693630fc44d84ae59d4232841e18ae49d630ef46874ea187920ef45694e938d5a527a48bc6b3014e245a740d0831e1e11c483e465d8e761c4c32e89ba9b271c541b98d929c571be40f04a75886a10cc53a4e1f8e3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x156c500424fa0ae288a022c045049e4c1c010412b9f623c0c0be9018808b0e841d383a500420b0c15d8045049e0b2412883770e26054c75883ed0a8e197c09590ab152e1ad47588fed0c06290c93890a70e560fba095c3a1074e0e9401082c3008a093c164825106ee1904233836306c2054c246802f0256112c02986a5108904ae24684690a6214a41f68eb10ba242347d9805b0f3e1a9ca5e82d5151a2344056923701be1ef487481e920f63c0c80c8fe10ade13440bb812a84a3054c75883ed0e3e0944036844b206909461bb865f0c8214a4298846908ce12344dd848d06b2151c3a488770ffa0fb40a98eb105d63ecc3cf86a7297a0b5454688d1059e037c10981a307760944210c60321b62e3a128c25115b90bae93986a512a60bac9b2884485d70894056879e84a3335408f8a50849f011401083a1074e0e942ae83730e3e43641f681531d623612112c5990d4a1312022c2c3059200841d083a7074a011429e815307da3ac4112844b08da19040a98eb107da112c236879f0d4e48dc874849f0b1e3262112c37702a63ac41f686a510461e7c18080ad1376089402e864108d908963878f6e808b0aec1618021074a0e9c1d08373008a32e42ff86a523e206ac13682d70f3d06ae756843d109101161b9871f156243641f681531d6211b431e86410c8a31dc38b801507da054c86c8eb108da01147f986970d3e1d5c35382db01922a4a022d0d90d4a0112036c59923910116128804f0a1100861d283a7074200843438459008a44e416382c1057201b40d5856d028a28142cf819b03cd06ae0e0836b05a223ec8248f7920e6416401e87dd05ce094c3cb406d8d0e093c03681ab0d0e093c27291390e3e0ddc992870f0e260d8428f804d0a2201fc57187590192362c34f86a725b106ae38f85131ab901b61f6868708b201b4459908a80db054c1f684590d0e42e42ad87e3211501161d3802108b21a1c1d083a50e3e01140368a0508520fb4126815280db1a1c47d856d12ae108a022c3a70042116434383a1074a092c03683ed02a606ac1128547008a422c56688b30fc6235c27a93e11b1e004c1e1887f215e10cc41f8db2808b054c1f684590d0e0114139c429049b4204845422582a61a1c92d87570b3a3a0405d850d250e47642108feb12ce1a5a0d5c6870e3e0dcc0a38137035614540fb852f119a486430390fc843b087450741ab828e1a1c38f83a31db63ddc8c88e8080db0e841d283a700421a1c1754021874a0e9c1d0802105960b1c16082b9044a09344b98a0507e206ac026806c849b054c1f6913911f615b4126844b1aa21edc866904920e63de443682e71181093635287a0844b0e841d383a500420b2c16382c10572093c0a983ed22721c7c992822506ee1c5438783611ec206ac13985470c02146c459824d005e013428fc51f0eae2116180879e8a371ad41f687b70daa28444368e1f118109ce38a851b0a3a1674026907c844b093c992804906e601fc06182250c55093e125815307da23ec2b68eb1203a423c42287b7124500861d383a1074a09cc6e08021140a09ec39d859f028a3bf41f881530e3e3b6c1db8759291e0dc435393a7016a171412787b720260f045de424f87da422c46087e31b1e073c12780c901f2387e96c88549b1f3bac7598e9a8f6f19cc3388ede816b02d402986888b033c3c7c3901e80430e846e08273074e0e9401085810f6d248e33789228f6f1cec0a9871f076e0dcc1b887b70a2235763ac86a70f3d1ede1db85ff09ca1c7c8a2851f03ee3af487487570a5214c423391f1206235744dd87b70142016a2c0cdc10742387a010c3a1074a0e9c6e082730496054c1f6871f0bfe3b6c74091e51e32523c05d8415005e1cec272862b1092014c01092750eae3af4874903105ba16046c790630ab622cc79a4d8f87da1f8c5488d8e8b030fb42c08acd210d3b6e2ce91c89d03288c1d14dc184e60e9c1d083a50e3e23ec2b6842312ae0bae47d856d02a63f741f6824b1d62438c785901d21b205f47da42738c520e9c1d083a505920b0c15d82eb1b8223ec2b6871f06d6054c13989578b424722139c3ed04963ac48269067203a40ec785830704a600dc15087d722b6255c3be878b1ed609cc7b494b305ba3ed40bb913d239a3f926e0c59d1b81387e2ce93550f3d370638f91c885d70e841d383a505d623ec2b6844b0746355e1f690870962235c21a909a9aa31ef484d42eb85d63d5c17582c305920e9c1d083a507da197c0a98d57264a1c7c39d84e51c3e0ddc7408f19249a1d5c28883011aa2014c6e04e8187da44fc81a91450eae190487492369c3f139439d871f06e6416c70f8d85a0be40d26abc8b30fc6235c2ad86a70e920c0443b8093103241c457242eb8586197c1d083a70f3e05144b982d106b23b6c2a382eb1aae239e83088e69aaf07043a4887710fa21d443f88190f061fd441f8c9f16aa2a245b18727070a355c91e85db1f9a3c240be8fb285d7054c168854722ca10a432f88c11166235c3a4887710a220644b88b6305d612ba534ca691d012bfe9438775005a361204ecaf9013a2bfa534ca691e0611dc83a4a6988fa11bc78245d394d2174c53650c5a18a12c446b8435210143660a58ff8a10313d445987e311ae3f549c2855b21b13f2602691f700fd2a4e7e482470bd911b6549846d2101) (ReplayFast.packedGroup 6 0x26d4935423b82320dcc2838f531509089e1d080210d463abc113824f0525089e04f823b074200846509385051a1d3432f874510ee20ac16484fd0bf21a8c757879f17864a0402987cf1b1a501c6c580db09ba3f2c7de8277087e26ec7a98ce0813f08ec1d083a7004232849c2828d0e9a197c3a28875219621f43c182c91d5e027c14183c7044e2f0c94087cf0d6a1b92113c8c113ba513204fc4fd0d46027c113824f8e3e094204fc09f0bf21a8c127879f04c62f0a127c4fd088e10fc4e8409f8e9a197c21481190afa434435a87cf2502027a11dc3a1004232849c2828d0e9a197c3a2887710563abc3518429074a1c7c1278cb11a1a29942ad823b050634940c993771a55093e1d0802119424e14146874d0cbe1d1443e87831d5e17e435180b105920e94127827305060ddc38a870f06c60a645e192810f9e363406d84dd25a50a66986857684e709cc149c9950f3d09ce2fc86a30f3e2f0c1498263a502405c7e5424f87420e9c0108ca1270a0a343a6865f0e8a21d4865887710560b247578429074a046402b824f050604cc52b82632736200c139857713ba12c4494850309be22941e08ca484e72304a50426388522b8c3e786b50afa4342127c6a30e9a197c38f824f04a3145c3ac424f823210a42be89dd172216ca126ccb104770f0c57a422599f20ef46a2420787ae0f6462d41f58e8e1bfc3a241ab887213847ed8fd482cf0d8c05a84a11f11012602483bd07862bca061c421218d012656f83c9195d01161de83c915bd008601080490b361c7c02292bf2392112a022c049140a0e841d38045074a0e8c22c868707da43148454049874a0e840249139058e0b0404f40b1a50e476434b404987420e9c02283a300920e9421483a308b21a1c1f6824c809302c40458049074e011422c868700420e941d08c0307da02e4758908a8173165c27540b1874e0e8c02483a7008a1a1c1d0879f050a1a9c02d837710120c0417f89d10e260ce477b895103ed01261d3804508b21a1c01083a5074202c489c804900fe032c9f1815304e61a1c05c830d0c1d02e6943846b0696081c0a540b1874e01143438021074a0e8406182b72186059c0278185053202c405c8d8b0b321a9425d84b50d350616353834082cf430c34391ab0532059c86c851501764a1c8ec8afb040d059e1128f77061a052c53c846b01ba0aba061c375074e01143438021074a0e8416680c301164b4402782f705de0ce425e90990b32054c3028607109243640b3860e81870e9c022868706ea0b341b98021074a0e8406186a710120bfc0a982d703ea436428a81ab030a21220fac1530d0e0894511830d0d0e151c1f6845921ba422a061c6870e3e0a6406190d900ae03cc2278185882a3dda079c6a52445030e1128a231eee030c065945d08d5030e94389b306ae037418c90a308d5011601083a5008a0b2c16082b90186166c89c80f303ce0ddc9a8822b047628747b040f38b361c7c0c883731efa17b2061c04505820b1c1d283a12272027e436879e808b027c02280210b36493a04fc021008a4afc04f844b01860084022859b0bfe279c07993c908a1030e061809f008a1c7c1ba8373028a05047fc850f1ed9030e04f8021008a0b0c0618377257e166c22580f386c60d8438993511b2a126405a40c38e3e0dcc0a2814102663fe40138520813f011401083a70742027c14280c302a603cc353859b26a2288c0fb8a8d08ce48d405489d081e7027c14280c3008a0ddc010859b26a20a1416482bb0d4e0c041a080a9137619742338693084d030e04f804506e60e9c1d0871f0bfe054c12785670d4e05041b9871f05920d0416b8f9c813f0114010859b074e0e8407980c326a206142ff83a10e3e093c0fb87150e1e0d841b8846713ea016c04f81f5059a26cc7b041f588d2119c2ff82a904c620345d38720830b030c0228a0500420e941d383a105920b0c15d83ed0b364d4407985ff030a42ac81a86d50da61f8c37c8e2b288e263a0c2c3ed06ee197c2cd935101e617fc320846708d21974018805b015606142a385290a6209443a4887703ea235c99784b083eb0d841f681c10ba207d44e381cf20363c242ee8fe283eb0fb439084a105b6036418192a703ea412c784906520024214844806301d63bfa0c2c3ed030a094645987bd20ed06161f681852016355a0c2d08714ae0f1c50c40c386e60e841d380f30bfe1c7c061824e81e731fc96140c3808a04cc0a083730232281401083a1074e1c7c0a983ed0cbe17fc2cd873b1aea1c5c26f80c3206a22cc46b84b1201610d49c740c38bfe1cec38b84ef0c82417c2348535091a1c842f5850905b21be2022c021008a4c1c1b983b6808b0e841d383a50186061475883ed008a422c7f6866f1669030e01083ef260e030c225895f0041030e1f783a1074e0e8c0228021074a1c7c75882eb0e2a0d841b1837104a20e841f683a7074a3ac453490e30a62119c39d85ff05ea0adc9f3831f01860d5c2958567151a274402d80ad08da143450040c3818603cc02d89f485eb29a4871853108ce11a439d83a10bfe0e941d382cd101a12344fa805b0846098c17a8a8d015a11b4548850d8ce619c463e812a88db160450044238d321c843ab8ed085d70fb453485ff119a0baa1f7c373076e1c7c1d383a5008a0e8c2ff837321b2093a175d0e304a3)) (q (ReplayFast.packedGroup 6 0xe5c3538809017602e4125828506ee1c5428e854706c6057c010874102a6116434390bf02ce16bc19682c7294e07dc8bb846b1b1e006c25e86e8817701ec14283770e260e5c35380210176449436283490b22510c34b40bb874201ec142874102be0e5c1bb86a702a61c4c058871f0d0e059c16380bb0a221d620b3c07b072e1a9c1428301136e06120afc07b050a3abc3a6815f05922f0c25b85b682bf057c03d82850e9a3abc3538809074a0b245e1818505ae059c4de81dd0b6d057e03d828507420e5c3a685f90d4e3abc05880210e821c7c1d2899524d60b2488487150e1e061416a815f04334fb4765415f932a44245e1926b0e1e1c542fc86a701621d047e580c707d64824765407b872e01ec0af8fe91805059e220884882bf01ec1468eaf0042300c141939b2212059c0a0815e82cf3abc146828327361a8c2fc84fd06ee1c3c0b38699222a1db20b3c71f06ee1c3c38a9031082e1a4c36b937702cd06a63b2947d0d2d057e8118ae305b61b643e741478d921a62033c2b1056a1bba013c02708a2019a06bd47d09421dc406d80d6827313746c641378aca4842087c5c30e6e3f4c6ad8a3c816b139438f8373026e051c09c407b80f60e5c010871f1806167c0a28a0504f60fc40af87350bfe043c38b9325016a170c8cb415f80f6300c50283a108522d840098576829716442ba4139a16242da03dc39700421c7c03d81390d8a1cdc767814a82af1c9c6c0414b84d61daa09cc3a100f6115c3cf407b872e0e84010807b0e3e327c3cf8b61114e01b42cd8b630df6151c450407b872e0e848028b61114e2dec03d412b8ce631fa087c2c305663aaa010c021021e0a34a34410f80420e8408786a11d421e7c1d0812b0042043c1d388b30d423a8456688d7074a1f8c77689b110de12c40a98551023e19c46888f588257008408783a107da0e941d3871f02720a141a486ad060226c475091390c06054c5c78a01086a15440af844b20f22a3437a812b0de240d433d814b26d904e61d080210af61e7a087c3a707420e9408788b30fc6235c112855902ae21fc41f924507420e9401083a702720a141a4886d021e22cc46b82250fc615640ab88771032024c0d48cb107862b344018d1b0432004c2568d4f09e906a61d083a500420e9c09c82850692102c43688e3021e22cc46b822505aa0dac0d483db1486200c0518c63049e1f240a9424f974e319a0d4c8b3044a1f8c2ac88d702ae21fc41f822705ba31344ad895903520f741ef81c107a20304126c21f0bb5089e99385a7020506a645988d7044a1f8c2ac815710fe20fc6af8acc82af1d243388152821f0e9c1d0810f02ae33a41de8d3082af043c010813906920a14436809311c60b3c16a840b07420e940ab83bd0792338c67581a915b2449c4018877199220641138013095a353c6724227885210e45028cd082af21b40498d2d1a66329c634898b1312297457588030146344c5d38d2702ae151c1688a5882af0d74391828b219e449c133887710ea055c3fe88190fea0eec1c085710ae60c545e88259095a17c42f982a108761dfa0d4c3a5074e0e84526855b02a5043e010813906920a1443688e305aa102c1d383a1074a06a486b810f077a0f241108c5d19f62b7c39580a3044e1d8c2a3854d05a2335a113c5a5174e337a087d0d710da351c65783c315e6028c5d38d29111e043c2a3854d05a2348a087cc711116043a0d4c3a7074206a42aa815283530e841d2813900420d24142886d11c60b5420581a9077a089c52a8c5f219208ee43f883f2489089e1de828b224e169443f883f044e028c9228ba71495089e9228a0083530e841d2813900420d24142886d044e024c0d48d3b1a3632c463983c321922bd443b88190432004c2568d4f1a8108661d084290872281469241a9804204e41a4828510da238c16a840b07420a2c0d48a430476319a0d4c3a1074a04e401083490816238c16a828510da0a2c126912710fe20fc43a87f510ee1ff42d285a90b4e168c39190cf074e089c16782dd07da1b841b582190382028c127835d04ce0eec1c08157062a06a43df87c30fa21e043e983330d7e40cc316885920d20b2c77c424f974e329210ccb8f049e0f0c1ae8ae90776068c2088218849f357c567424d9402296c11dc0a3174d089e0578a0114861564864887510fe432c41f9245049a0a2c867810f0b461ad488289ac844b0f5433a88ae82730e9c1d088e718060e8411382251806008477d83a116c215dc3318013141204e2113c54705a22dea112c02108ae300a10cc1530ada112c6e39078840f086410382211649081e531821915e5027e763914d204100861d083a7013e350c04f83a1044a0e840108ca1270a0a343a6865f013e3abc1648429074a089c10390d10d6a1f3c8638283250221b464f42278e8a21d43fa887d102a342469e8c6f195a298498283db06ba156c1c086350901027e1d083a7013e00846508eaf0d460a343a682c9074a089c127899511cd089e2fc86a30162089c4738bc3130e200c94080a9089a1f3c6c6841901b613740b689a104a1089e351871f11ce2f0c94087cf1b163ef43ac409f874200846508eaf0bf21a8c058828d0e9a0b2432f8429074a4e143a288771056027c1138283170a2f0c4c38803250202a422687cf1b1a501c20c80db09ba05b49ff823b04a3) (ReplayFast.packedGroup 6 0x1a8c38d801d26ee1b1491f80a0859f0f341df8ac4856b30340c98c0e81ef03dc18042af861603b40f8914085271b1487d41bb848a1b22023c28300420a643588ae711b622e41a2804721860b3434081bb0d621c6c2fc894905ae014c7e58e872502442422680cb0f9e0da420c8d8d0ece101a133c021127906ee14182990d622b9c02383451172236c86182cd0d020abc0458093004209ac38d85f912920b5c0588295085211047e5868d005e031c06581bb0526151c13393851b1a1d14244887710320ad2149c71b04d6008414182990d6222e41a28ae70126011c46d90c3059a1a0415785f912920a5404582d70d1a11040178fcb018e032c0dd842901621d2443b88190526363424482b5879a0efc2568ad285271d642888266837710a405881bb0a8e0a4c1338d8d271a122443b8819095906ee1fb874910fe20fc3ac85910a2e144448081bb0bb63ca47df882920190ac660d8bc517aa39dc60a42af8d621c6c94642a999822ad2145c28b15650a660108a98852730442aa8bfa851b0f3c1e68b4885170f3c5ce4285879a2c4a090c12123f50a0e01088bc81af1b1406b84170f9d099e39b93fb216d035e36280d70f9d028635189490bf24e6c88482670db2028416d902284f7129c37284890d6a1f3a13bca831aca154c53942738a9e064a136c5531b0109ae32f874c84cf43ec3e782db01ba4d8a128c4fd03090896943936d0d3508662b0926083ef282c9ce41858db21b5c06f41679086218c6e2415f8ab23b220a5c8bf1f99051635092de821f154c52640b991f2156458a40b599ce332c67686c119a902b666890950bb501f632f8e9c80d70f8c96440458d5a3c8a010c3a7072e0e94022873b0e3e01f4276802106e617fc38b402180fa00841d080ad00d615b4087406b8742008403e80ad25e249d48a280b5050a41bc03540ada412271c10490f680fb02e405a80ad0042011403e81448173008402286d11f3d01ae022839700421cd435386d10ace52f40a2923701721ec424e849f00d5051635380b908b901161d3804480db13b485b4045815a011438f806d016a01f61d085a100fa0a141d2891702890506223862482673f2416640bb8f7a480202ec95501ba3dfa024c69d0d2e1b6496440458092057c353880904320e5c1d280450b2a17142e085af0175011602e815f050a08643a683a7072e00840248ecf074a0e840a5810f0a8e0112024c15f072e008438f804906e618dc12883730d4e202414281410266462485882d703ee09b2024c15f0d4e20241428219072e00841d283a700ba0e8438f83770e2a1c4c1b1816700924fb411280bb850a061405d886c82cf0e5c010815f050a0ddc1b187130d4e202439b83a5074e01741d080490b3e28140b38689016224dc0518b1905aa2a72131cf451f1a3cea12cd3831351093e1578327065101ee903807a808b011459a421985920b0c0af86a710da09444d0815f05920e5c01086a725be0e9c34382c306ee1c4c12883a706c6093c38a870f043109461d380ad80ba0e8402440459fda01140564219872e0e941d3871f1d5e1a8c0588218849f0a0c34340b5874202d20afc3a1074e02d602e88e6815b2bcc5318d3f1a323b8c69140a18036006436c86d705b6128434e407ba2ee1dba02ec07b072e008405a86d11e0e17fc39a86a710120a1438f80a100ba057c75582b7060202b44e89405005d057e050807b072e008405a86d11e0e1a9c40482850e3e0b2415d8301015a197484140a180f60e5c3538021016a3c8439a8809050a02e475581a509a6117420e806b80d60adc436406b8da23c1c2ff87350e3e01ac1b9804f1ce501ae36894bd13a2028403585c9268902e679085ff0da20aec7ec846728fd02d605c824f074a057c05a424f80f60e5c3538d4b0041057e38f807b07421a9c86a8285122e20240a2c0af100618cc19c82d7028a05048c4849708363a320a2c5a11ace0dfa05ac1450e3e01ec1d083970d4e008405c90d50e820e94142891702be20241258737176a02d412782c706722a7412883730e820e8c47d856d14823b32128c3770e2a0d8c75e845911f615b4765902d1e623f1c80890c1250e1e342b990b4849f01ec14283970172245c3538301030a02b48618b9e816b02d46c940bba1860e2a05cc07b072e00843538d4b017201ec1cb86a710120084142871f01760dcc0a081330c6e42c48c490b705ae4dc40fbc2b7030902ee1d280b9017601ec1cb80210e3e1a9c9f68809050a1d041bb87150e260d8c0fb8339068e2e9c112c7370d4e0894177869d21d23b2a112d0bf0b5e12cca5341f780f60a141cb86a70602061405180a9218605145cf41538b9221ea0a2c15f03ed030e24d86d70d2d02ee03d839700421c7c1d086a727da0a144c18145140a4c942cf870f0e2602c477e8b190d9e367c9db40b980f60e5c35380211a960e941d080b901762b1c30140bb874202e40af80c2817302e403d83970d4e202405a802081730e8403d839700420a141bb870f0e26054c05c807b050a0ddc1b183a502be0e5c0108741074202ec47d80c283ef1d04343416782da45dca5340bb8e1e1c543a08f9f241216e487b90bf22ee15140638f1f08d619dc22c801b00fe02ea05cc07b050a0ddc389870f07420e5c01080b902a71b144eb832123f21daa05dcd8f140102e61d083a500f6))) (q (q (ReplayFast.packedGroup 6 0xf2c9998875219602741a883f115421ab450383ef16150a1601083df050a4ccc43f883f10ea432c43e878310ee2064391802102560fdc14582dd04ce40bc4808e7b0126176c2ea86e70ebe1aec25584af01da1694198840d0922206c3f5428ba66621fc41f887d102a21dc40c885105510a16999887521960274010812b06a20fc41458c110d5a0a12154c02105510fc6999887f107e21f440a887710322144010812b01620e6448083db86da31fa154c28d06da1ee2097c6a10cf604ba142ca0707e102761d4809c817319b413340ad986e309c3608c1a813b0e64058809d050a02b4133866d081502b614280b108161d04095809d050a0f3405c874910fe20fc1df844702562b4c3a080b90df602b2142c12b013a008405888cb07b60a146178d5914662aec9a58d61183d0a163368a8b1332308c2568c16813b008409580b10966027432f86a124c61b0c9c2899706aa0f341e582a9086e221c75a409d896604ac1fb83cd12121d0405c802101621d2443b882b050a4d2c58b8b0d1d1e10c404e42858e8204ac1e680b90e9221dc1fb8909096a0a141998b1e896b02c41e6874910fe20fc43e881510ee206442884b516120db457c44b58e9221dc73f932f013912ce010812b0162232c1ed865f0d42498c361899706aa0aa4552828b0872198c3f38eb487b700844658021025602c43a2887f107e0f6c6178d591466357c55d43db80420f6a04bc271012e3d7a041c08327d512c653b8a7b086229b21ddca750ba50c569149287062904ae1cc812a848b1b2491f412b804212c412280b10776102c0958c3a89630eec0588c80895b10e475a43db87b6233c6c083de893728ec6138d871835111e1e68b1b141a361c58741578796055a1ddc29907ba0eec1d4802107b623a42a9841087b70f8c2a988ce87770a641ee80210162182c010874910ee20ac1dd83cd077e23a41ed8ad28777233c41583db07bd0d561a28ae7136e0bea16cc34f067e1fcc06f424586a2126c122867b05b20a62122c0b105322e8c751835507520d4491f86b50776151c12284070bda0f4c2cb90d104ed09161928231048a00143c880b309b6005c25643bba47e1ad49c2874307760f4c25843bb90ee214401090d10776108c22344b1a5ba4ef40ddc231037512b68de943c8937197c8db448d8e82328c3388b0685b31b0c8734025a8820b6200cc0190049115e351845681871814061443d89d210f2236c0210c95117601091da8083010425f40e381c62ae2012c02513c5115e06e8f0c889f0704770444d92063772224c851089a0f2c224444d983631147ad8c5688932eec5cb8f5b1749111e0108c450042306c7ad8c0a851b0a34484443f88e2395a21dc5950d4e034c3ac92ed0e063722213c70d27fd0f9e1f38c1688470f341df8ae088430efc664441ba2f621dc1998419877e3342199c851066510461e6891c88170efc56d43dd8e3a0f721f8cc0f07df464c8f5426d983a09b451843e798661b0461143e393fa0f0c51343df95660f0c5ea43038d4e0c0a1eec6a725190f6e21c94151b010f4645688a9146e3f34518436d9eb60db21ddc7e5165d0dd635b86e486db15542ea84330b4a129c96b8480868f1b046c0872719250cce21c836c82af28945ae8ba51762154c0ab42d18872184a15ac5550ba90a963a088c307962c8a149c347064d09ee30f935c81c70234048858881af4e143a1887710a220ac06b8fd524e22eac61040d79766064c5d440b1808e22e41dd4047808e02c439c871b09fa25242fc83bb01ae112422088790e2e0a9434640d786ea0eec19980b112921d0402380d70852008413583d111f61d247c2827b077e21dc41582d081af17e435187390e360f9c14986c50d2e1dac071857f0b6e4b62058c37501ae1d04199825b07a20dd400e804700421a8c4a485f901624424a3083bb1f0a3dfc06d9403226e077c06282b487ab1d04a3343d1873a011a199c37506660eee12d80a0874f0ef45f443a58dca129c1d1c6b525750d8e27e894913f60d8a1cbc4e50ac2399a1c5c3cd15a50a961528f4c86ef17e4351869d0ee643ea18ac73f0b1e0c5446e899e86eb096c14143738e223b147d143718aaa156c54743638892110463543618b3e005c0a18688868f3a5c1a0cb4b20a50c9e11e859b26550c66284802f0e2a119c2a243158b1e26e215ad281089a1f3c20c91791921096e1cc804680bb447c7974047808e017406bc6a3243d017615a8047004209ac3a086a3129217e421483270682017449b82d501ae096c642874904f60efc18c425b990e323c12d8c8c85eb008464142b580ba1ac4023921f129210a4023805d0bf21ac41938727004209ac3a08341126e0b5406b874510ee20ac15a83bf285e0b4618c831481af252416880d700390ad6461827a80bb0174050c02110cd017635180470e3601749bb921f014101763a0804705a225242fc86a30682297c02e921f273509ee43b882b056a09ec17a4341808e1a8c7ae4295852a31ea199c59b0b6d0cb61e08bd88653139c5818fa328e24b6c0648cbc864f1a8ca36804686431c6c35193ec863321dc415827b198e064c662431599ba064c66a43038b8a034c2ca85c1174e0cec17fc2d505f50bde1df8b6685eb300461142eb96860f045ea42d18d46487c16842d992ee2d2213dc87d0f0621dc40c827a85a3) (ReplayFast.packedGroup 6 0xac498288ab0bfe1ad42d183270c563c1c12a40018baa176c373923d0dca16942d480ed06160cc48a087eb0002002440d8869092212aa181c0d70606305c1df8cca860745ec43b829310fe20fc43e88151032214430483da8527052c122815706060a4c04e86090a8e31fc169855b027652ba149c09d052605bc02e430382ae0c0c21080d702ae091418189d322f621f43c188771032214439183f7013a070430486a718fe10cc99a86e513d217bc92586b50d76220c25486968607055c06b824518221a9c6198bc922f621dc40c860917b64be4a3d86b5186248dc2448fa718fd071e2aa8c7e8297071c12280d702ae1f6c1d4814a844f21fc41f887d0f0621dc40c923d1f99052e0a5833f0ab2152c1df8a4882970fdc16e833f22f621fc41f88750fea21f43c18877106620ac40c8723013a07043048227077e02d4629835b070a052c6628a4712c610340918cc70c2209bc181414b8df61b9c91e86e50baa176c194814a867f106c21041c7848a0b7406b815707ee0ea439181c7067e15647a3433f87ce1c8c0e3917b10ee182419f84b318190cfe8bd887521961c8c3af887f107e21f43c18877103202740e086fb0dce0f4491e92f90baa176c4928329861616a45a043278b4a18241ed8c0e848b354c0ab82448527182477a8a30848b182463f917b10fe20fc43e881510ee2064428802506da0914136c3cb290109168bd887f107e21f440a88771032214412283c11685071e1368c1082af055c04e855d1c95055e04e8157068a44ac1d4860918fe0f4c04e87a70b46270c13b849b0e9221dc99783bf19b1055e04e8157069e0cfc97f8ba7038e16ec1d841c7864e0d0489b4157813a4bfc1d4912b07a61e9c2d1821113860fd40ab80c906460cac19382930b060ca47c581b30d3e050c303802e82af055c24d40d7838e035c38e809d0b3e49ea122cbdb06da2f52095c2c313a9035e304809d01ae2084095812f270a027446f83a90e82182422588fb0ada1d0c43e883d18fe3404122807f247e23fc35a863907be3662122cd01048a0f4c9fe90d0848b4ef41148244825704bc1d486ad069a166c11e912b00861c1c38187051d7204ac06980a3256504ae2cd812b01be482c73a8211209e3cf206bc60918fe02741d4874106a204bc9c28449077215b447d860908961a8457f842326ee2e6406b44238d421bd472f82cb11fd0ee689583b908451126304844904ee2672211c6a10de1046e352818502350fc65ed854b17ad027601088bd013a0b3e33882858c1231fa04ec021013906d62118284813b121454c84ad013a1c9c167409d87e20274304874510ee20ac0da83cd077e113c00641b590ee21442c98499097a47b421487070e0a184c2c5890513de25a413781b5122e00121f8c3f1084512b625a84ad0c122404467854b1cfe10d400644bd8d6612648f6888525da1c0c38280a70d3a0b546e444b5895a0fc430488cb184e30dc3a2854b10ee12ce9978c7e895b027441183f1050a42fc615448581e60272206c7230a9613849748f271e0235a40c9870101fe049c20687bf0bea1de2223c6bb0aaa45ec43a90cb0e461d7c43f883f10fa20543c385db0b521d7407687990f463fd43e288110f5e28fc24243f180420fc21d1d1eb07464c8a1f8c09d0d4a488c223860918fe0ea41f8444f95ae0e2c56a43f1a2f621dc1f883bf119e020c99743f18e460fc41e6844f119e0f8c8998bd887e31c8c5568ad715aa40544ff42cf859e0fc2223d1ed0e0e1c14222c9ef120a1ad49c8409d8c1202721efcdbd0d8236b204ec02101390e2e21a8272813b0f7c04e838a87bf0f7c04ec09d078a232404e43c987923ee204ec09d079a22f422286710cc63d9c0978c04888b02741e684ad013a0f0c022826f088a1d1443b88510c2610cc62b44458e4e2efa04ec4b3096a111c33686630ce2111425e809d14d512f6599812f166d111e022826f096a0b3c3938446896b12cc56184b50cda027455f44b595561c9c022826f088f111c3a244b3990212b6022826f22f6111e43b88510c2610cc63f4445801a343221bc3e90e7206143b593610b7a2b42205c4390a09011601080451179087e2b790e8842f45ec0a3c87d0f064c32095c6a101b20c8c0a3404581620114154409d8cbe52ea022c3a9013a04ac0588045017336240064045813a0e6410f80211532011405c809d0732087c0108a99008a0b7409583f70042240449e8217059e1c9c88685a3232d085e010821721920fc65df83c31555087e1d480210256087c480855906ab10441f1421f85320d5404e812b07e2008448087370815085e43f883f10fa1e0c43b881900420f8c73d83df264e48f437385db0616086c10b821f11a64502205c93d0e9221f443f8783107e37121f8c299068a051404e438b877e0e2a1aac65f0d4e0d52154c0210c15027604e80210162182a04ec09d07e2155405882a9073631fa154c09d07e2156420882a887e30aa409583f7079a2422154c09d00420aa42aa88b4855300840958900813b027432f81790cda198c33882670d4204bc1aa8444813b0274211809d00420a1656183c317c9027609583f7050a0efc1e68909013a2b4c1e683cb077e4ccc43f883f10ea432c43e878310ee206439183f704ce48f43af85db0dce1b9446c8dcf05170c2c8a5409d82560fdc14283cd1212)) (q (ReplayFast.packedGroup 6 0x112c84d41f58aa23a220f7cc470cc2310a0e7c37d17c60f3456f41cd839a2d441e08be2839b0f2c5b841c78baa21ac37241b18c0a24ca071c6a5120a1264071405d80ba15649bf41af85ae00ca08bc4f1022d06b6047808b05f9057e07880b282b313cc482415781520d820a5c4350866343a013c015004d046e38a81ae820f11447fc92d4815b0274352921f013a041c05686091046052c057811a829708ac4ae84950df216bc09cc2d5264104b605785a1253a078c08494611049046e35285a121e2131491a84971ff1041e05280a081c704e434b40ad8c12008464080ad014a3aea05acb7f195502b604e8609015a151c05a80e302760b4a071c0a507a902e62a5903f1d0a0fc205ac09d223e02b40528bef0a962faa056c16f013a070405a82dd015e14dc0568e711bee0b2c0968de4816b03cc3048c7f014a1d2443b932f17d502b60ce8197253902960108000806716542d680e2801302bc3528ae70b4202d49594001859e0004079809d000200cc00480b900f31684359911721c202bc94e81e3021202b474b89ef0ed22412004c009013a029411a8079042a00cc08387370ede168c08d87271905046e82a8024820f100405240ab8b8e1b6c9a240a580020ea4352809d000200cc05581ad222e0f9408380a502360732083c5a1020e0dfa056c9810ede082c89b8583098100ce04e8001006602b405cc5a1046a4f7c05ac23904520d1499082d501be12544ae40ad813a000401980af0b421acc05c40798e82228c1e58f470aa6156460e40338e8200240198001013a01e410a8235016a17fc9c281f510fe20fc0ab80ad029605641df8b53169a4e8c5a7415996de2dcc9d18b6c82af1c4435284991742073c32d40b5813a08e411a8229042a1d040048001016a02b43a4887f107e055c6a9802524ee0bdc5a341578e9221fc41f814b87960f045ed8be524ee2f6205ac9ef12d200148da40798fb6002401980010d4a02742d080ab0f3a44ec03c87110e0a1c2c2ff9495270a47843a2869b10ee12640a54079816a1e7404e80790d4a12644f7815f143a3632055c001015602720a5c2a502ad01e6152809d0b421d2443b882b106601e43a48877106620ac04e85a102960f040ac414b97b6052c5f2415f8b4212640d8858882af02740af815716a62d3c59d8b3d28f62d320afc833105601e61e5807882b32d245a98b4522a62d1a0abc833105602741e08d53004a052e5eb915317b102b605683c11145043e1968b46820f078c0849461110a44da055c5a107ee07048e4840726f20b2416383a91c4a38c47288de703de00dc8c3887102fa38647079447020e4ee2019c001001200cc04e4079877e2d9c5b48b7322a62d92019c5a124f61b841fb81c10e8218241a883a9025e0a942b68e711c8e0b0c15d82cb1c5e38e46f2803700660c1c0758df7066e02ac3f6878f00f21a94745877508a210fc72f40098002002404e87a70b6a16f42df82d922560734052905281730ea49598ae68013027400086a5222e002405a85a1239208f489582c901724de471840b98b42472489582c70592379c11e8e250ba20704725852d14de386205ac21107ea0c8c19592aa80131e9c04e40018002002404e83a90a8e392c30480b8815b057c0878cd0801302740a58f57013a00040a583450752002405a80ad0e9221dc04e81c70e4e20ac1df8cc9198a291c97d8123198e0dbc1378216816b052c05a80d79eae027205ac0d7000200243a4887710fa1e0c43a87f5253605641e5887f107e0fdc04e81c1038e1c9c1ad8385016a0efc0ab42178d4e0bfc21d415799a225940ab40b58c120efc05a41c78c120efc6294159815a02720a5c00904da035c000800902961d241e5887f107e21f43c18f7b077e071c5b4414b800200242618749029621da0abc5d50dce1b942ed81591f99052e94d8d6a80130274004921f0d4e035c000874910ea21fc41f8009013a447c90f814b17c20b943fa887d0f060fdc0ab8727042e0d741c282451692284c2ea86e70dca176c0acc4d102b229fa122c00101ae1d240a5887d0f0621fc41f8be10782085e5ed81c78e6e37120abcb3b07822efa0a5c00109860026000875b0c12027406b874910ee21f43c18009015a3f7c3938cf107ce0fdc43f883f05ba052c606933118ad052e40c929b0baa48f437386e50bb6249426882ae815b166c11e8c6080130bac3a48877253635ba000c157000200246bb809d0c1231fc88f837080130004004814b1835002606b8157048a0004004809d015a071c3a4887f107e21f43c1887710320b741fb82170baa176c373923d0dca0efc26881f1061603b44be9140842f035c0ab82450002002404e89750159071e1df8cf8815b1d2443f883f10fa1e0c16e83f7128a250c61b8c49223e17542ed86e70dca28ec2688eb68013035c0ab8001048a0b741fb80ad0012052e1df8cce80131d2443f883f10fa1e0c04e81c1068e36c44e689cf1b46322c2ea85db0dce1b947e6835b09a2056414540018c120a4c0e38245001202740e083f705ba45ec43b881910fa1e0c43f883f05260c0c43a90cb0e461d7c00087f510a2182463f842d042e1b94925814b06b60efc1c28963088d052e1df8c50801302740e083f7048a0b748bd8877103221f43c1887f107e0a4c181887521961c8c3af8001029620544288bc517aa) (q (ReplayFast.packedGroup 6 0x10bc144825a885f10fc8218c35088602942178c2e888f1e0c41388011bd610cc2f783a488870e64821443f8756410a217c2010049104e06e84a085f3034c17c8757089a4bda1f5c61f0c6d0e461c8824a87b73fc40b98fc2862b0fac674831500422f6c1e68ad907b6329c157802487e31d3c7df431580422f6c18a83eb19d20084671839907e10fd60918f6287e32f6c052831487d70eac65383db80420f145ed4315878a329a055c5b5232e02aa11ec23d16622ca211ec6650cd22caa055c5fb260202ac39c823d07b60c5211ec0ab1a3a135c91440aba412080c0558f9f06560faa055c0ab0bf608f414c40ab8b6a4ce42c783f10156122a1f8c58f0b6a4c0492687030ede22dc2fd43cf9cc202c2197c3bf004208be2098a33045e04fc1e7422f885e08bc1f88a36845f08bc19783f5147108be1978a39075628a45168a2b045e3e0a21dc683081d0f3e4fe83cf0402284a1f8c3f1085f104c51943f187e23c4450944238a161152209c41b082628e2210c3990149106e20d80a510b9106e1cc885c845f28d420984a314724f1c1178a328827289c1de83ab14510f8e1d5885c865f0f8c515841310fa1e0c19744138ce64ca4041805d098645ec51d432f945a19cc05886e7065e104c514432f865e0a2450944138ce6070445483f706420174518822726510dde99c88bc8137026c517425d82ba0972011c5df00461bc212ec5f921fe17e444485f90c3a09742d888eb09da104a12ec61d0bf20ddca55825c88331c6c64443738bce110c22983728827163c2c286a9120a49fa206ca81189d0ca689c833e861b06b41174295861a0a54058828917c10c3649e8295035a2f82140c399015908ee2708328800324f411d894b000230ec206822e8477000461d82af0fe1000611d800102f20a04619840d182e447c51b85590e9221dc43e887f10a2206440a883f180e0ad41b685a32672312211dc28118662fd488f8a370ab23d9c11d8748836f487c0db428185020a5661d8295073226aa14ac00113550a0620680b1127624f4209894b05020c342ae86190529104e1578be0881b258449e41d3809e04240e9814888171aac37843f58bee0eac5148ee51f050fc61e08a2683df138427d40ef81de07ba0fcc85f290e07e402c91e687cf008420c8c1c87bf16642cd804487b71be42da91ef06561dba18fcd79239d003e064831f001d0f461e58a1887731ecc48a87e8876b00846b843b18042186a090c2e702410e46209856c858b128c02242bf9c1e1d6212ac49912b9090e0108c1e845f0a2405841af8d4e0c048e580a9035d08062fc82890d621c6c4c282010eb212dc1804201868a0a0c0d6c71b0a6d06ae3408e9c82a333cc1df815082bf1e4475141518042310a092d1f1143902de30e844a812f15a42f285991ffe17ac40b80970b3624b48ba93411fee0032011c021024a1bac05b85e50b36488401180450bd605440dd83b482a31d5c0478015012206b48ef4125a44217942cd802302a2011205bc5e50eae166c9108023008a049488d80b70896016430e903c816f48842f287570b36008c02281250586288a011c023016e1a142f281518eae0af437a4125857e0b1205bc1252236488405b86090176008c13785e50b1e166c3ab85eb02a2057c885946f079a2c820afc82f1002184c32f86f51eca0d3412a4125816e17942c7911b244230b460c8c2518120494270840b105e20043618f5b188502de01185e50b3602dc61e8ac1079e0a245a84125a23617942cd81510bd502de2f2859b016e17942cd911b221617942cd8125079a2c12092d2210bca04942cd8431079a2c42092c0230bca166c88d85eb1eca442c12a83cd048627545078b05029a2a0430e8dda816f0f34596409782f61ccc01584ef0a7e062c100839102d9008e2f2875700461a049d0862114be47647ba4023824a1bac4d785e50b3648842f58125069202dc375911b0896163c05d809709b643a40118e1b045e05345408fb682a32a041218f64824b488488d85e50b36163c3ab86f50cbe1a1433d8125089605441658e8282a317943ab86f50b3648842f5817b0036057c2f28757060217942cd8254824b30246be8d55160a358c6b68d83024a06aa04bc8ef1ba230246be8d55160a2e5405d80968047005401188f1137e25044e58151024a12921d1c51528c107be0f78c3c86fb1d040bc80a5075d0dc61b8902a86eb4094763847520510dc681284771d8d09161228b5086870d0c11c80de84ab0954963405d8e8201721b0c7cf0bee19e4351927e80bb017446141bf837e32fa1a7c72b07021fe489142af868a0a24157434798160efc661425f84be36721a0c3071da50cfe0f381e302125212176c7571e810b6e361867b1df60d24379425d84ba0b6c1769478866f19bc21986e510ca184a198c42f08ae4b22196c0c9018e0faa194c87710ea20cc86583a2864f080c102892c8607500c6c58e130dbd0bfe84590a51e110bf6346851c85cb3e8476381731fa1011e02384430c4d0b4e02281ce859f13bca2d854509aa173a0e1c1c31ff6070c7a48f90856316948908928855f200c0584235846a3a7c5f142a589e6229208bc367022d0a4e33483748517164c24c858a84db17549478f4a84ab17648c14245975e049455440a7814e03ea11ac3bd077e2fda115c30710d1085e47d856d0176) (ReplayFast.packedGroup 6 0x1d14335800c825f06c404481b703ca052c052808522f604bc41b866b08850226044814b036206dc21089e4836f008404481b71272052c1008794836f443c0d840898296021404484910e8a19cc63f814b010a02243a286730cce20dc010891f11721eaa044c14b03621c9c3918725106e02240db8021295a25120dbc021122102260a58727077e251c1df81b102961c9441b8723295a25fa042c877106620640d8814b010a02240f280a5043a0b743d68021036e23540e1921f1f0a0efc10c421d843a008447983bf11ed08761e580210f3508664939003125507961cc81b0838706b491e8962836f00840db414b829600843da891903730ef448941b792de0efc49741b192b60efc010891882970eac4bc83ab077e008449f40e5a5ba023a049c09d01321c742cf924d014a2a2407280a501322d54304872701261f2463f40938b4602740528609029631fc2cf8671086615543a2887710fa21fc4288819102a20fc257836d0bb6024c92082152389052e3048021001a10cc0099197172503960a180a5013a026405680e5170e2ddc5ad8b9b084a1c9c2aa874510fe20fc88f92451435039604e8f57013302b404c83e72622182463f867108d902663048c7f0132152c7294099829602b404c83c502d102661428671013a07040a185550f9210cc3a4801310ee21f443f88511032205441f842d12e2129c25784810bb6132c072803d01324674231414b815a02940a18741271606c40a58d0f16f2319467f8fa50d4e1c9c33880130e8e347c43b887d1032111c2538d4f1a41052e05680a5036e33f4338814b1cfd06de3048c810d8106c60528741271602b462a83e71a0619c473f4169804230320b2c0211cf101462ca81af00a200ca0a1c42100422382098cd0b068503469b6898e812310bc12d408f811e024406780d1061d045e20a935a81e30964172409f80420faa02dc021039d015e8c6830080ab0294305404f805a1a9c30382d701ed012e2028c6c802b0e74025805b06ce1a9c0108015243e0522025c0150d4e015c027804b0b3a1312025c39f0042005402a814305a50056353889701e2016c04f8f570e26139417980210d4e43a434b801500b2246c022840f039d005607886a700b61c4c272809f05e643a434b8f57003600541b28021072e49842af853102f6073c1aa8179008a012c1ed8f2c81e3027c14380f081ef1a64789869c81e3027c272802105e6016c7ab8045022e073a04fc6a7243e016c1b283670d4e027c501802f01e2105408b8ea713e24c1c01080450732092c54f820701ed045e39f84e50abe3ba207bc6a7008a03dc1b883750e9e073a07bd13901ee01fa078c05b06ca0d9c353809f140600bc4f88363260e13948a282fd1f4608642af81170d4e011454f854706ca0d9c501802f0e2604c420e84670a62119434b80f10d8a4ce433b89eb0496081c81540f18d4e1a5c35a804502a22a7c6c68349060244e405980f10732081c86b849702ca10cc85441659b9a36e42eb8db482630e244f04117808a2a7c27c8367037a0d94501802f0e261cfc294852d28b61a4c0988afd00fe045a098c73f070e1db208bc2cf15fa08144c780b30386283a04fc05b0e260d941b3809f022e00841cc88bc822f1a9c272859f1f46079457182f10d39027e02d836706ca1c4c39f84e50e3a02340178117041605ac9328319082a027a08bc05b06ce1a9c0db405b80b604c443983b70e7e3b542cf85910372045c14386050c0e0874017405b82d204c41db86a70e7e139438e8a0300b647d408b81b109ca027e8a28fa30371016e0b4855f02ca0e64098930710e60edc35384e505e612dc7d1839100b644e47a0405b808a2a7c10386a70c0a016c1778225013d0bbe02282070bf21a9c34882ef0de212f225bc71d03631444926416982ca0e64098930710e6181430383b70d4e1cfc272871d27a249848f481b102d212dc5018045005e014c4ef824b0bf20e7c10384bd9326116481544b79216087615e896a836306c4439416590e605942b081b082631cfc01088730c0e181425b81310d4e087425e802f057a280a25ec1431179087639f802110e6181c30284b7068a04c6272871d12d604c48fa8143043912de439816903621c74289924c843b1a9c4b5899b120e2b240a44207840e0872259c5c316024962256c021083704fc45e431f88361cdc5f3831f0db22a72250c5571abd05b625084b3291e47940b644a9895a12a20fac43103e9128627293e50942150225ac22f077e0f8a250c111094105b60b69432894313c4015801709424982259c4e5226a4982256c99b029a11aca1f84e5131905b600b801b283e05b2254c49b0299128657b86170eed0c7636680df0eda0c74378449b89ca3102193c327164d125e7e78ec302e63e6a24ac6ad0d0a42ea20dc0cb01a21b5c18f43e380420f8c20843af80420eba208ca530042104420d8a4e892305e43a2441194a6008411783cb10ba10441578a1489170efc5274485845e0efc52840238bc6008a236c54f1cfd06c62ff81b0805307cca4c40198052006222bc295188d0c6639d831888a7194423641a98e1606a2227c1ad0a8506e679b81b8889b1a8457f44498be210e42304201851208040584443888634141d089a6888700846a4443f8d022752217c3bf0629096e8218025087e30d422180a5185e))))) (q (q (q (ReplayFast.packedGroup 6 0x3438f894b0e361c643378673279d003e0078719075e0204051800f08b6033c108820d0e061c1c29f820303d205bc16381971bc6388470583171c29033e19c85af12420fca051c339001e020438d87050e061c6438382c9056e0af416391d50c0219640518469001a16bca538ea902c6033c29f819d0426037417f88b30126235a06ec71b0e3a1c1c22591a7020e0a2c0de40cf801a0204234871b0e3a212c2948a231ff20682007c00f02d6036c06680810eaa1c0c38487190e3a1c1c155839d29821fec108853f0bd215b2007c0810e0a1c0c06f80cf01ba0b2400740df81021d5438287030e3a1c7c09880f905560e7412393df01be04e6234919a82631c6438e839d001a04c40bc8139017215b41648e7082731d542f685e901020aac3828703027104c604082ab073a1d5438287030e321c74098856d0bd204e6294919a82631d542f6800d01021c6c38c871d11f6085c16482c71c46180410381071445020638d871901021a1c09841378e361c744768143143d04c604080998e361c64043c4591cd9020616382c91cda0adc71b835101021c641648099010e05448ea83530c5e04c40b58e5d0a623872098c71901320544316862f056e02041a883530592021c8ea87030e120e4c0988e630d960dea098c349089902661a8808123aa05e41648e6c81030d44164839d06921c6438f813106a646cc81386b50e361c1438c871d01021b240e2809909ee39b4006848d0cd6433c64a83d91a6904c6164871d00da021c1a98e990e3a01b481387530eaa1c6c38187190e0e0c7417791d9001a12ec05d8e54810f0d2438d87190e3e00ec043890f1c61039623f800c81471d4c50189f680bb0a444e0400d80ba0eac010800d0d4e1b72006c05d026e00342cd8277046e16dc210844280bb008445d400d804222ec13b8237026e04e413b8141001a1d6c07280a3037e008409b8237014a051c0db81311cb20172098c877106620ac11b866d028209dc09b8131077e0ab465a81ef04aa32da098c2370cda050413b8021001a1c8c09b825b17fa30146c085ff17f608ec12a8bfe81470b74010800d0eb604dc11b843f088602940bc81b7026221dc05183bf04b62ff43608bfa828309dc7ab8136801b0504304800d00420d1a0a0c021116208dc01086dd02730c342214137804222c2098c5a1046e06dc0bc80210d42445c86f8139015e04dc1a68ea307363ae49598401026104e65cb8b89171a111411d8b8a826f0cf409c40a3855a2f4a045c2c3129101e6147814080db01e4036406b878a01aa03cc079061a022c05180990092032e010863e8193008404640a381460c3403c40a380f2022c02480210192028a05cc54f05c1028e73c89ab0172028a064c079011601240108d4d0187024431f81791cf21b0404640a382f239e431f86fb1cfe10a4412808d85c60f14760408b811601b42cd80490e8204dc1d7408b80da01e4010808b0b364b9c9ef408b87d202ac064843680f30124050406d80920a0a035c3c71685016e1d580490fb60c7c11c805a809301e410080790042012409f8a988093008454c806d00f202c403587370e36008404583e10d4617e4024827b18f1022e03c80b10e6e1db49bc82290472094203cc07907ca529a03cc399014a0894046815300da1a9c051808b080e01e419d86d701861db40d487708147054c1cc82390fe606143c4408d8732054c0468239080625ac18f408d82a6022c05180cb02a60c7c045c08d01164bcc0f140a382a601b419d85fd014603ec16082f885532aec11784a104b5097e05282a882a700841cc805480db170c0109339014a01b412f82fd02a6341c02bc239018e4c4c353833b0146015c028415385fa4c4c2fe8be70ee21c340a9818485fb12742138dc284bf4ce4052806d055108ce05282258042341a036c2fd0e36368411983b307ca01b41128593027e15d42fb8ed6844b0894058406d8e6e4d3c97784b3245e192403642258e6e1c6c010827b0d1e1a4c35186d100da089412f925885fb1c6c0108da104663f4c2e18b0105fa02c4347825f00d90bf609f863085e7165495942f185e60d4417842f7a8064692179c67f08a90bc677380a0828f051c0db42ef8b9a1934a5340c18f960302172c6a9243e0a620a0c14101610b8e1d38bd4836f06dc17184c302f245ec01080151aa50b8e0db801505c60096010802485c705e43a48555036e005413bc0210db906de0bc8749036e0e6401083d4836f09dc2dc802102f21d242a381b706ed0b862aa83e684ef05e43a4917b073a09da042c08507710046042801080830214020401f810a007a001c08500050b5e042889c8183021406042d3810a459a167c08522810ab665983331969082e7eb8d4484130824105892c812f158c2dc80971f3d0a1e0109046850b008410cc3ad045d04f666f80210279043e10c810e84ff30a41df8cda84b300847c740c98192032c429421d82460dba10cc3cb05ed079613f82ad05ae4dc20e1c1c305c60b9c71e41c39c4e0b847144039807248e2088c18f071a45dc8ea81110a6506e60c79446836f166c90841b1865e10420a5c32f07c504be1448a98811312e497b81e702120e8a042c089004206e40424089878a021604481b70362052c0f280a5025e27b435080851e4620da042c1b7029606c40f280a5025e27b44a78727010a) (ReplayFast.packedGroup 6 0x1600b800300821d4c007802d07520e7415c82fb05ba06540c6819f02de00ac00287190e3e001c7118e471c2e38e40058e4f25423d447b240418582000a016c003002e06540cf802b001a0014007871b0e320b2c0168041000e39c45388bbc80831d546fe8e0d0bda041a016c02b0006005c0ca8755005a45ac0f083a9073a001400780411bfa380c6fd80df05be0fec70092a11c0901060158003002e06543aa802d22d607841d4839d033e001441d80df000e003c723808105be4a8471f402d8006005c0ca818d033e00ac002875503ce00b40988041009a001c717404d8006005c0ca802b0eaa079c0028153033e063401687190e3e09c41ce83a915822fdc6f492a1000e0202020c00f1bfa380c1738f3a805b0034001871b0e061c6438e871f0e0e2edc5d78245086a381c02691550a81005e015800d000a000c00787550e361c6438e87530e3e0b0489c832906022a04016840d1bfa380c17382cb0572005c15f8133177900ae00280030eaa1c6c38c871d0ea61c7c07a81990582064403f81a7227201341658017150245a40ff86c9024a021a00bc753001e0c043aa871b0e320afc6fe8e031c0e3cec30682e7176d0016001800f0eaa1c743a9871f00da00ac10a81990582001400b819122720b2c1808df91c9238c415f82e7014d005e38e806d000601bc38d871f02f20df402c8dab152a30fc64b812303061eec44040058d6a001486783d3000600ac160819901ea00340c8807f2272005c018804d05960ae407d91d51eaa029408186730cd60214716800f017e390c7088e031c6610ac02040bf861202fc71a8def0862224a05fc253017e1f5c3be83348207003c6fc8e491c6238ec6df8e1881f7000c00787030e120de40bc84cf0725001600285471ffe151c002800300560b040cc800f0e061d4c3838137299614ec18082fb09b60c943c840598e361c7438f837d16390016001802b01ea1ad4007871b0e321d4c2d18205000a27cc32f86f5024a1162002c00f0ea6000c01582c101ea081400282fb03321c74036871b0e3e01645af837d01f60b2c0a040fb80da28942a98bb080b3003c3a9800300560b0407a8205000a0bec0cc871d00da1c6c38f80591c8e38bc71f82df05962ee41be8e7080b300ac2f08058814f28945d8812316a502060078e4f1c8e0fec711402b810200ac2d1871d00da1ad438d800d000e029c08186730ce212343618dca814f0204003802b0b461c7403686b5000627cc053819f059639c2053c0030eaa1c7438f83290239020600187550ea60034040819f032a38342a7808505960afa042c71b0e3a19cc338866b1b4e1b0c6d24081801a000c00787550e3a1d4c38f913905820ca4162802d1c063cec6fe82cb05720afc6ff8673060e224a034c3e7138a096a016c0030e3a1c7c0ca814c805700ac006802d00b3000c38c871d033e15b2016c71d017239a2015c7550bd1009e001871b0e3a36ba001c027000600343218de2804f000c0068de300b2003c3a98a710de2246c32340039bc6000c01585291cd1000e0068003004e1c6c38e844b1ca9000e00680031caa009e2388e5c8007397438d871d0ea61d54013805f005601640078e69000617842058e2100d237547328409099200b4716808102ee14b470a402d805a38840078e4500560164370871b0e3e4dec05380850d963932040c00f1c8a128ca59878b100a123a034ce21001e3914015871b0e3a105c41c8ff91db237d407d8e0b1c5a1b2c0be81c916ae3932001c71d0e3639a4251802b001e1c642b6852d02de391470a80031cca105c41c8ed91bea04847164003801e01643a986f114e21c6c38e8755004e00ac264800f1c8a01a40b782bb1c6e0e7444f80031c9a07b43ff86cb047e3882015cde30056020402c8e150272003c5388e690a6239740068e6b099a003c72280690eaa1c6c38c871d08e215b472a85e9234e0e3c8bb91bd1c6e39341bc82d70fb20d041618e2c827300ac70a8081031e39a2015c139005607ec735402b8ea6003c02c8a710cf605541bd92870de205ec00d802b1bc61c7438f8e6b1cca132c15d8e37000605bc0b9814f1c15020602c8de30102001c70540818eaa151c2f2800f0ea61bc453887030e321c74383800d11f6191c48d818680b300346f1813900b2003c38d87190e3a1c7c0348e3702c639543238471010239a472e8e6d0d0e18a416185311c5a385422f8fef22b637d43c5916102de05cc0bb81431c15058e0b18e5d08ee39b4161871b0e3239b4343862902c6397402c8e37027238b422f8fef0fbe37d44088839101e39920b1c71b0e3a112c02c8e3702721d543a98415103e3b6432b8df51c5a18a47f741538e361c6438e82411b51016602c871b0e320aec0434143829a07647104141801e392471882df1c81037e38d87190e3e037c69c405980b20aec7364139801e391202cc00f1c8a378c02c86e31cde193c0518e5c80b3378c38d871d001a020423b8e5d1caa4554327844b103e016473784a31bea38b418588928263003c0e18df31bda0b7c6f84107801a1c7405c8ffc81bf09c45fb40dd88fa0032067c4710019020623e8de2801f003c1cc82b70101028e23b800c8103020438287030272003c16c800f07521c6438e80a311f615b473440a3801e1d54118941a801f1c7c007834910cd003e164800f1cda)) (q (ReplayFast.packedGroup 6 0x4960108281117a029408e40b98b4202e2090c585000d047621080a0823710c4006410799de0efc083410f8d5a02fa083c0211879040e359859900c903ee0ca948481ef3a0c00640f5847a0032076d3ab0019038e929800c81bf153409182b08007000c62c409f8006027a06bc003249903060018b58817f000c9bb40b980064722021c003008502de00190ec815f000c22940ad800649ea055c0031199029e001948c814b000c29b40998006484a049c003242d021e0019404810b000c9f64083800642da035c00304c9019e001826080cb000c3ac404d80061c5a024c0030e22046a023c027008200840008741001a011c041828907a1011e013806d008209bc009802100021d0400680470ce6012422b4047804e010413780210002011c1448d7100da01343918727197501361df8741043a1042024cc9b05122eb410e83cb1441011e013806d0082004c01080010e82003422b874910ee20641448049009a011c5a98c1b179e10c4257872705d1011e02687410026008422b874910ee2064000800d00ca019c35a86b70f9e3054244804680cf0084009874108ae39ec3a4406580021a8c2fc80410026009c036920d066101363a080130042115c3a4887d0f06009c0368001001a2f1c6138727230a0a4c35a83611841012600080210082009c1448d7100021abc020827d051e003401080130e82115c3a484fd0bf201240ae872304b608ec3c380070b460562024c001001a0084020802700ca0a243a4887f107e08bc1fb806d009216842cc8ac309420a32024c00102ba0084013806d179e1c9c020800104fa0a3c3a0801308ae1d2443f883f045e00342b6825b0f0e12842d18ac3092600cc10a8007065244cc0be8f28808f10c425340278002009c0208021025d009e88f80010d46011c02080210e820134032804900ce1874962844109fa167c5ba813503ee06cc0134067800201041618e9c80cb1d041d7404d861a0002023c00106e60b0c020c047000e00040588949085217e41e78041035a09ac010800d1ae2153c3c28272808f00042fc83cf00da1d340588041035a004c24c89691b2a09a4276800313de18ec0714041801a0004010804704d617e41e78949085202c447e89c902ba153c3a4890110ee21f443f882b102a1e0c41f84930dca1b9c24084870a0e01042ea81f102fa03b411193270616019406040478026099a020c3cd0396176c12d4013800217e46cd80010d0200043a680130002011c020800d04ba02e401094a90d6a01b49c28e9d085209749248747000e21dc43a882b219601b40c983e723d64ac2023c0010bf2010435480b1008e02dc211404783560002020c0010d02010445c8289008d0106172800080271a8c2fc86c300ce4f9a000c02100020104026800d010a000c049809d27de2bb439380ad00d62fac3388fac800301340568041010a000490a80d700990006006804d0ce20264043917b10ee214443a87f510fa1e0c40c87230082021404e80930b3610cc0098deb0c2617bc37e8003078a49ec00083a50d4e492c2578aed07f23fbc1c04099809a130c0494087809a010404e8f57248102163a0804d013a02140498087263e01041d74087801a01340208165086a153c04980850156021c3388741015a112c6c08d1b075e02ac2b283ed18c641e2043c7230e4e31ca042c00d009a19c40208007010a01b40b2854f071620c443f9333134a31ca042c04d013a01043a0808502760eba042c04d260e024a02ccf57237d015600192b708b9013606580418742029468383a100aa013404280a5068a01041d4880320d601641df8315015e0e84893887f107e18542ed8007042a3d5c1794041801a01340428049014a010464b8dbb0e4e15543a3887710560ea46cb800d152a07d47ab8daa8083000c0268085014a1c8c04386ad07524ddc83580070e8e21d48658041150e40547ab83e6810f1c8c0068085014a1d0404386731b6e155488686150b460262043c085001a02943a0917b10fe20fc0438db7056a168c2d280999eae0c440034087809a02148bd81c1014a0fdc1d4906b010e45ec43f883f10fa1e0c39182dd0dca492c35c86bb085e02641df896c813317542ed824d03e20b3a043c8c514ee089c543408580064fbc12f408180064fba02cc049014a1f52026c003014a0e840068bcb0e4e013461d80591ee621dc41582330d4e02041d493ef07ba2d641178abb183e20740034081814a30ec5e5872700b23dcc43f883f01020ea4154408184b60d1402480a5187e24c404085a30b4a001ca0e81af0b5a127c72d408184b6029499d8bca80b3156c2aa854f045e096c2b58c1e809b0e84052868b001a0e840528351179601540268f57089e304a026c0030d5a0ea49bb822f000e156c864887710563d5c6ef8c1e8083000c1a686ad07de4ddc003c00700820962003c3ab000d01061e28286805b19a4006402b8aae0032003c02b000e00848238bec8057001c81b40278bf21a8c07b801d2592104c19840078042001c13f84210279001e09e8007055e008408740178cde0032007c4350019002e339800c800f008400383bf156d001e56b83cd17b100160108c3e8007000c165800500061c14381800705721952003c005001e1d4c3788098800b000c3aa8753001a005c0cf81950596001470682bf08e611e470480271c0d) (ReplayFast.packedGroup 6 0x2b406b412b8a4e001a092c0210756020405840e781ce3eba021c043096104760458120821f008405d410780422fca081c02100350036241800c81e7121c00640ed88ea0032039c0730019038e23d800c81a311bc00640cb8aa20032064c5490019030e2b785ce817f15bc89b40078b0e001a059c58d000d02b62ca8006811713b40034085a8ca0bda02bc3c50791013e04b83268037006c061401180c20042021c6090775009e013801b08ad009e02180850002015c0038027011a02c4040825b0b4a3e54353804f01820034337808b2756111c35a805d108e48dc0ab85d50a8e107a013c057000e021400080430206096c2d2802701c6017202bc057011a164c05b4057811e128c05680b1017e02cc35a94bd0d4e0b5491b8ba7093a02042ca90f501aa015a056c08d010a000402180c10d6e02b2059c085000202b6045800c810b010c042801b016202fc22b8081117203047ab88c30102096c7ab808f04da168ca0e85ad0f8202a4050d2811ba5021600386b10086028412d8085016100fe2d185a5007d009e05d8f57004d028601381ad011a03b47ab805c804f009c1e1807c811719bc02186e510c62064219833704de0284056808b068a0a5c43640ad87ae01f2050c66f06361bdc43040998042026204ec09d014200ce24a80328007000c235409d875600ca04cc0a708a10246342803280d701ac127407180064db2019c0210035008e2e18006803702fc00d80ba803b008405f401b803a040c00e834d0d5a006c9de802300c9006e00d80c7069a1ab4378832b028a451a00dc34d0d5a1bc421f801b089602744ea801d01020e8496e81bb0d9208341d482cb036202440a687ef1d21007600d834d087e0fdc35683a9036215b447d801d03820294032809d089600cc04c81dd03ae44e48044033869a41b400683f705ba3a8c7b882c105663c5c8288071045500761d083a9003623ec2b68091029a3efa00dc0151d260ea400e8e7d001a4b741a686ad03621004019832302563a8c89c89d50cf61bc405680f30d8a1b1c89d920b1f7a02cc4fc801b01a100ce0958ba2803b39f49de801d075209249de83a9025644040af401da77a08b40d88205042a39f45038007001a032c064801d235200ca00ec3c3003900ce2ab8107078600ca083c5a522b9032e1d0807d00830f3402040018002041a064c00121a5030e0008aee818300040a840bf800208d205dc001039902c600081ce813b000405d409180022a02047c001128102360008c18811700045fb407d80022f8a036c001179901760008c2480b3000467d405180023332024c00119ed011e0008cd6808b00044bd40438002312a020c00115bd00ce0008b38804f0004560401d80022b2a009c665001900060008012801716b4003400180020c3402280a080030114000800b00420162009c2990016009c00a800b8016080402e80430016080400e83c5077e00041d48ca88017004c005801d0752458a009c08b06f2011a005c03301161c9c00e835b0e8e21d43fa838500920de4020826f043a0efc028874100da104443b882b00160ea41e283cb079a00845f78b770026089c4a5400b87960f3403e84290326001c35180bf0026002c553406d81161c9c3a3801d06f20144024806d008e02341d49250811b011c2fc86a310ea432c020828f04fa0084046800704760ea45f7408d89fa0a92045c01d18ea0bd2028c0490642014412e802100162a6a028c04906421a8c04583b5003a45ec43b83cd079620ac060815d15420144003408b80da00846a94049803a00045b5401d803a012401080010c1501261008299003b0084036801d00920c346a9401d80920c34010801d1ae101e60458e9c80a3377c006401d803a0c8402440338a9e003200ec0490042007412d8051000e02342d186a30bf201e4019827d170602c2046c021052a096c3918787001901462a58614809301b4010800104860014024825b0a96449c43f883f00ba176c2ea8d070c2a08542d18345000e014413c81ae80bb00040654049804200040408d06803b0074022c3a900870e64023401d804201b40008043003a2f72021c02100020ef45f8830d07822cfa00ec741003900fe5c180068003000408e8f57013a000400a811c800300fc3048000807f05e401f80490086361c1ce83e28087010c09280c8808700fc0218125009205e40db887700da02346658ccf008a09bc39189a3001901160db8877024a0474022839500b9023608e86a710a21b04168831504de0f7c0324049807e06dc43b885102f2049408e8049011a1b04168826f072a01140408090811b010c01f8021036e21dc092811d0e820efc1e18ab308ae0176040809126620032024c049077a01b401f8179024a346c6c3839d14c9012601f81790092361c1ce83b0809301b4021811d0d4e023c09283bd023a345c0a38d1515ca023439e85ff06be017402681e5009100fe01f8125198a0efc0b4403f836e21f43c18179008600846bd811d018639e437286e706161ad41fb810f038221dc40c82dd0d4e48dc24484ab007e129a087c02119a6010c010806d1af6051c98540c3804223f2021c021073205940618179036e21dc428810f04de0e64092811d05a2010c76e40c387320494061410f873206dc43b882b001a043c003838b02c9043e08e8125021e0112061c6090185))) (q (q (ReplayFast.packedGroup 6 0x3964d7800081c70164a0140e180b2494206fc8170001036e02c889a81b3158c00040d58ea20002069c74b000103463998000819f1cc400040c78e5e0002061c0591a35028602c8d16813f0164557409580b22bc2047c05907d9021602c8d3680ff0164125407780b2299203ac05917e501ce02c8bf480c701645f8406180b22fe202fc0591a79015e02c8c6e80ab1d3c000405380b22df201ec059142d00ee02c8b8080730164697403780b232a2018c001075a00e47d780371f8600c415c82c11f563ea4183825322723cec07382e70076440c0ad845f1f8a3eec314802d250e476425288928063000401c8faf1d2a03ac02f803700c201547e18015073e01fc06e85310a523edc7c08fc1082a4554225809503f63b6401880531016128c4068fa91e763f14173830b0f2500de0008059002a00e47d7839f07e20aec161867d0d060b2c7d58fa91d2a018c183803701d603b407180571f763edc2638d7f09b236448aa844b1f823ecc02984a303fa225479d403b807a0b9c3eb87d90efa1fb413a801722d900e600082c9135e00041648fc300760adc7d582bd1f52094c16383ad004200e43c5915b13b63f1402a84db00ee3e0414f8fb30ff603c425a40398072016400082c91f8600ec15b8fab057a3ea412982c71d2a0eb407080e91f420214a019465016e27647c08fb31f2201cc44c40398002016415b8fab057a3ea412982c71d2a00dc1648fc3075a00e403a807f00aa3edc29884151f0203c407c940328ca02dc4ec846b1f663e443148313054501de02a853100fd018602a80611f560acc3a6406180b23f0c74a80dd1f6e105400a802105360b3420d87c680af00041f880e301da3edc8728fba805300041cf801f804202c40008057018e033c01080a11f663f8c10c805900c203f42e8816f02ea05cc0b890871e12406c0cd82c10572092c59390772072412c0e0820503fe094c00f908920021efc2d2802880af016406380cf004202842e880570316062411780b11f663c240c090870a62023c83f405780ae070406380cf004202842e8809f01621d6c7d9901b2112083c296908702fe08bc0c68f0900be03a401a8077200207ac07f80d10252030c3d287a9098e136426e84d5100e0b4c83f908d210a1af440740778a5a421c29c80d520fe01dc84240d181fe213c752409f8b46169405680b1013e4d6202bc00100b202842e88f39075a0164010805b019e028402b822e818f000402c80c680af015c557821b023e3e8202bc0590042015a067c00100b20304063c75b073e0fb2060c0a1018200ac000839f004203040b7814d0232028406380ad0162421c04f8fe3019e489c0e9901b067e05dc78440cf804202c4060816f029a028408c80c7015a421c04f8fe3038240040f9810100521efc8a881610e5622442d18130818f0ac402d40c1850a000205dc84d0bb5021602c80f9010902de02c922481430084050825a8163016477993f281430164000839f014202c47788bc08163028402d83d9000201643998563135e4f7433e868317ea041c5f880a9801e33d2050c00100b20eb4117839f0eb6158c4d782cb0142053402d80cb210e3ca47df93e3243605f481440a1800226bc341867d073e158c1d6873327ba08bc2cd85ed0bca23942d190870196308c6108f950485027e000839f037214b4095408f80021d3c84580d1014641dc0cd8f08811b01646a280171a7502061d6800080fb0e8c64e810b083101b6065802b07cd01761cf800080b7059402cc3ab00010146131825701a23c6c79f4049801e3f9a023c683000100662878018808b03cc9388812808303740688f1c804f42b40678f2c803b031c00e802701ba04dc75f4027a12e15cc803401d9e56037484e401b8cfa0002004c2c105d9000600a8021017600040138021003602dc2d080b080030dac058800100360dac05280ba8003040c00e804101020efc18a804500b2011c00081ad11721f0402880c101520324099826d015a022c2d1812100160282000c01d00020ea40d84001800201041df80470012014421c808100b20c5406f854d1d1202b4417882b104e210c25385d50912168c08e400980820efc022801d06d60ea4004404186d602ea00dc0210036043c02083bf003a008400a808d011e01740588049239e1ad4353831f232e034c060899105120002024c5cd0042023c00e85cb0676005402e802309c202c4020809d00b61a9c18f840701a60f843b4826f013e01b4a3f87cf06ba48dc00080c101de1cb48b74041821e007409286a70082007406c80470e6e008403e809d00920c541d481b125f61534415884302ce17542d19197005a030206cc021243e02c2020c6a7004201f403280ad008103360769024804f008401340158042005405d8f57002a02c2063d00f217a15cc859407f9d2a3efc0728fc280ab3a547e180a31f7500561d68015081e19f409a401588761ccc2af8015075a126c03f8055022d01fe1d680210e66157c00a930f1e6612a202ac4e50abe167455e843d0a32005439983ad093600849ee843b075604e429f877b239a052406680d9018e036c7ab8aa306ae01fc8728055054e19f416641398abe10f400a8733075a126c4a6943e826f3c942b98f2a826b157c4869261081e10ec399816d002b00841cf8015017504ce2d2811b275104c60458006825f) (ReplayFast.packedGroup 6 0x1ca006d2711086041a004c0d30cbe1e243b786b50b46071a002c0810296008400a800502720022002c0110046039400a801306f205bc008825b00da001400380ed022e005c00a801f211a422c0068060800b096c0098379002200140128221011e407a012c01506f20092002c01504b6004c1bc8011000a0884012c01f00c100160028017948a01ca002c015002601b412d8011002e176c42090cb000a00b402c8c45001a1d82002c011004a04dc0024025802a0de400f4013802201745e78015003d0026072801100260024010802380ba02c200ec01500b5002600a816f00ba004400480ed0042025c00e812d029a00c200ec0150026008412d816f002200c48278029118e309c0308c1b0442046c8104009802a004c010809702de004400e8031209e002400a802104b600ac05d822101820182004c01500de02944638008801b1b8c006401d802a096c0b7814d00fe3e64110821b013d0066822807480270f14009816f00220dac0708015002206d4018904f0032045453e88248033005402d80110186231c08d8f97011a427a009c0e506d603fc00a805b085e004c1b5810b056204ba009c0150196016a008c0810042042c00a801101be01740638013003a031404c8019027e005402e80c7013216dc0108c392739006600a80df003214b402e80c70022004c00e80c5013200843ab85a1187251d4160828901e200f200cc0150022004c00e80c500ba031c04c8019004a008c2d091090126479c03d89e0804b000401084ef09e20434087802e8047031c008801301be00748e7802103c20054a30904f00fa4db47a7401d802a000478f804b009e001c00880df00ba008406380eb014e148c03582cd1db204943e340138022007400981d100ca04c405e80be803b04c402e80c7004603aa009c0df0022008400980150262004488480be8027168404480648023037c010801d009e44e40098011004a077c0854025802a008406380fb00a619247a74011802a004c00e82c122720b1c02780210b46008c00881df25ee04641808d7101be151c494882b1086175400080248023005400880df0002148c04185290046168c009801d058244e416385470042053403c804d006a0d2c08f869510da014201ac015029a00c409e93a900d1004e00880df003a017401080c7034606e400987110c92151401a810900ae3e5c07f4057802a037c01185a32272013c2a38021009a13842bc8835105a140427f813d001e0dfc9a5404d802a0b0489c804f004235c447e82ed067d00d60a08022802704c4063804d01aa02fc045401181be007415c82c122720b1c06387150e26188c008865910da014c00980350046015c3c4869300a203540a04051858244e4163804f004201440ef80f510aa526a02bc0df0e2a1c4c0088035003a014c163913905820174010886d009e036c0ef8a98806b031c49a81110a89004e38a80350046004c0594035803a44e41a587130022014c16382c10572031c32c886d006a00c2029c0150042031c04380fa806b0b04389862306b2008401a80151ad6048c01e4035802a01740108d7119061fc45ef82eb1a0e1384396802d0891007606f80270a4a14a4009801d023e4a1a00ec01d0165004e02e80c7026203aa008c0df1afe017401080c7023e000a006c22107fe4912005c00d00161adc35a805d0042015c0798c8280170084006800b0d6e01cc35086b501221bb2006c6b50d6e008407f80f314cd002e1b586b7020202441e286b70eb61ad400580530255002e00986350c5a0a7400580850fee204c446872906b60e0c0aa91230b4607ec00a805b01a2028c26f8067020a138c29f88570a8e20c4007800d1d12141c01a8010814717c4394803f08c10216009862d00162144033cfd5007f005409d4013878a002c1ad86b70e521d6c35a8013002a016c0728053025600e41c0834f007e1fdc19980a080a70dac07980fe80170f2c35b86b5078a002c04280f300a5002e09980f90075001e00d80a3033a001c06c807e800f028c06c8006801341dc78480dd2115001e05c80a3033a0b6c2ff80e3025203dc06780150896047c00386531f260ae401340078146067416d85ff0252017401080f7019e149429480ab001202b4005800701ae0da405781ff01fa019c07382cc801300542258021043e03fc06b81d103b6002400e411f834a14a48cb403d845e3e0c01e40f7804200543518135023d00f61e5803c804f03dc02a8026828304c405f413d8086003c08d885a808b003c022413b801e016a09cc12300b504de45c8d52822b354c0d681b4820f041c2ed403780c60efc01b4077878a01da089c00f1bad041e064800f24e20ff499640eda27602da06ac11502260132066cf0920fe03b484340b181623bbc03040a3819e035200cc04704fa006204bc02101fd009e013809680833b1c0669028804f010401340979e2a427c051909280b301640834001812e000209ac059083504ce178800082630824000412b80b2082a088c059022104a602c9464809f01640278000824b016425640b580b202d2090cdd90001047e0fc80008137016404d411d80b20cb208bc0590605043e02c93968217016445e410380b218fa080c059135503fe02c886681fb016487540f99dce0002079c1d5000103bea5c800081d7016451e40e980b223d2073c059164d)) (q (ReplayFast.packedGroup 4 0x22000c01105860b24165809100aa18a4000875b0016006400b801500260204225804320da3c5c82090a129661e2c3f0830520ba35cc26d8026802f007400080130152005a00ec0150032020404d4019803a004c008800302460124081401780062dac052860a8003004432f80030002004c081400d878a000a000c01500b6003c87c885710623a2400790f910ae20c4089883f002e000402485d50bb6049c00681f1230e011200bc08100ed004604880810006007406580c90012004403b800181020004a574011803a032c00980810152122a004c0810909000e00b801b0032005400480030eb6005c32f808100ba024411780b101963784611400981fe000c3ad805d0162005c15d8055011e4134161903b04a60b24833830705963c2c00d80d305ba21643e6915b0542002c84880710199000e001825b000203a2001c015002e0244040822f0596006c02e80d3002217447a18221003e42fc0018a450ba20154004811d016e010200fc0150ba2005c04880811e860044009865f187e309c624800f0019005e07f80330009004607f801500b60204117801300c6004412d854d013a0014039865f0036003c03a804524e20124421817d0bb500460098063007e0042009c133008e0012008c01100b2006c16d8004802300040308cf50066) (q (ReplayFast.packedGroup 2 0x1400d8001800202d2004c00100120484002801b00bd002600a844b006e016c0078009006603fa004c01500b6001401c80c901dd0006000809d000900060008091000600241e283cb079a00ec05280948013000c0008091002616ac00a800900020044048865f000617c4006805b07ea0282004c0010122) (ReplayFast.packedGroup 0 0x10801300060f140858001000e001407f8015010204b2002c0090dc2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31154 : (runProg 6 (evenMask 217) (s31154,get4 s31154 0) p31154).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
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
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h40 h64 h84 h92 h93 h100 h104 h107 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31154 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R (R Z7365 u40 40) u104 104),(R u1 Z3 1)⟩,⟨(R u71 Z736 71),Z4738,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u92 Z1638 92),(R Z5356 u100 100),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u121 Z2547 121),Z6122,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z194,Z3864,Z7778,Z194⟩,⟨Z897,Z4866,Z897,Z897⟩,⟨(R Z1839 u40 40),(R Z5452 u100 100),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u84 Z2705 84),Z6724,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u1 Z398 1),Z4231,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1128 u94 94),(R Z4997 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5590 u100 100),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6834 u40 40) u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z561,(R Z4420 u93 93),Z561,Z561⟩,⟨(R Z1363 u28 28),Z5244,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2334,(R Z5699 u100 100),Z2334,Z2334⟩,⟨Z3326,(R (R Z7048 u40 40) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3670,(R (R Z7463 u40 40) u104 104),(R u65 Z27 65)⟩,⟨Z777,Z4781,Z777,Z777⟩,⟨(R u65 Z1701 65),Z5377,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2608,(R (R Z6330 u40 40) u104 104),Z2608,Z2608⟩⟩,⟨⟨Z285,Z3974,Z7814,Z285⟩,⟨(R Z940 u20 20),Z4926,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1919,(R Z5510 u93 93),Z1919,Z1919⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6751,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z454,(R Z4268 u100 100),Z454,Z454⟩,⟨(R u71 Z1167 71),Z5034,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2188,Z5614,Z2188,Z2188⟩,⟨Z3018,Z6866,Z3018,Z3018⟩⟩,⟨⟨Z594,(R Z4484 u100 100),Z594,Z594⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5265,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u126 Z2394 126),Z5772,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3388,(R (R Z7077 u40 40) u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,Z7542,(R u1 Z43 1)⟩,⟨Z802,Z4812,Z802,Z802⟩,⟨Z1746,Z5409,Z1746,Z1746⟩,⟨Z2645,Z6486,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z317 7),Z4012,Z7849,(R u7 Z317 7)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z4950,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R Z1974 u104 104),(R (R Z5530 u93 93) u100 100),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2851 u53 53),Z6776,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z483,Z4308,Z483,Z483⟩,⟨(R u84 Z1215 84),(R Z5196 u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2239 107),Z5646,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3071,(R (R Z6912 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨Z652,Z4562,Z652,Z652⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5314,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u107 Z2438 107),Z5852,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3446,(R (R Z7164 u40 40) u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3826,Z7671,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z847 65),Z4835,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1790 u43 43),(R Z5431 u100 100),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2667,Z6646,Z2667,Z2667⟩⟩,⟨⟨Z334,(R Z4076 u100 100),Z334,Z334⟩,⟨Z1079,(R Z4978 u93 93),Z1079,Z1079⟩,⟨(R u57 Z2089 57),(R Z5565 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2878,Z6810,Z2878,Z2878⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4376 u93 93) u100 100),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u121 Z1270 121),(R (R Z5223 u93 93) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u107 Z2272 107),(R Z5669 u100 100),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6957,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z701 u94 94),Z4670,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1586,(R Z5337 u93 93),Z1586,Z1586⟩,⟨Z2487,Z5998,Z2487,Z2487⟩,⟨Z3517,Z7257,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3644,Z7373,(R u1 Z11 1)⟩,⟨(R u71 Z745 71),Z4745,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,(R Z5361 u100 100),Z1659,Z1659⟩,⟨Z2560,Z6142,Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3880,(R (R Z7788 u40 40) u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z903 84),Z4884,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1871,Z5471,Z1871,Z1871⟩,⟨(R u117 Z2748 117),Z6731,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4243,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1137 7),Z5002,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2164,(R Z5595 u100 100),Z2164,Z2164⟩,⟨(R u121 Z2953 121),(R (R Z6851 u40 40) u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z577,Z4441,Z577,Z577⟩,⟨(R u92 Z1370 92),(R Z5248 u100 100),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R Z2345 u125 125),(R Z5706 u100 100),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3341,Z7053,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3677,(R (R Z7479 u40 40) u104 104),(R u65 Z31 65)⟩,⟨Z787,Z4786,Z787,Z787⟩,⟨Z1712,Z5391,Z1712,Z1712⟩,⟨Z2613,Z6358,Z2613,Z2613⟩⟩,⟨⟨Z290,Z3985,(R (R Z7823 u40 40) u104 104),Z290⟩,⟨(R u84 Z950 84),Z4935,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1947 u40 40) u54 54),(R Z5515 u93 93),(R (R Z1947 u40 40) u54 54),(R (R Z1947 u40 40) u54 54)⟩,⟨(R u126 Z2809 126),Z6757,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z461,Z4276,Z461,Z461⟩,⟨(R u71 Z1174 71),Z5042,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2220 107),Z5630,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u57 Z3029 57),(R (R Z6874 u40 40) u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z621,(R Z4494 u100 100),Z621,Z621⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5271,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2411,Z5777,Z2411,Z2411⟩,⟨Z3415,(R (R Z7090 u40 40) u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,Z7562,(R u65 Z63 65)⟩,⟨Z806,(R Z4816 u93 93),Z806,Z806⟩,⟨Z1758,Z5416,Z1758,Z1758⟩,⟨Z2651,Z6526,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z321 71),Z4030,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R Z4954 u100 100),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u7 Z1990 7),(R Z5535 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2855 117),Z6789,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z487,(R Z4316 u93 93),Z487,Z487⟩,⟨(R u84 Z1221 84),Z5201,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2253,(R Z5653 u100 100),Z2253,Z2253⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z6927 u40 40) u104 104),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z663,Z4582,Z663,Z663⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5320,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2443,Z5860,Z2443,Z2443⟩,⟨Z3471,Z7173,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3830,Z7703,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z854 65),(R Z4839 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1808 107),Z5436,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2672,(R (R Z6674 u40 40) u104 104),Z2672,Z2672⟩⟩,⟨⟨(R u7 Z339 7),Z4102,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u30 Z1090 30),Z4983,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u121 Z2117 121),(R Z5570 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2905,Z6814,Z2905,Z2905⟩⟩,⟨⟨(R u107 Z535 107),(R Z4392 u93 93),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1282 u93 93),(R Z5228 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2280,(R Z5681 u100 100),Z2280,Z2280⟩,⟨Z3257,Z6990,Z3257,Z3257⟩⟩,⟨⟨Z705,Z4686,Z705,Z705⟩,⟨Z1598,Z5341,Z1598,Z1598⟩,⟨(R (R Z2504 u104 104) u128 128),Z6038,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3545,(R (R Z7267 u40 40) u104 104),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,Z7393,(R u1 Z18 1)⟩,⟨(R u71 Z751 71),Z4750,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1674 1),Z5366,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6190,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3885,Z7793,(R u71 (R u65 Z233 65) 71)⟩,⟨Z907,Z4891,Z907,Z907⟩,⟨(R Z1897 u53 53),Z5492,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2758 117),Z6740,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4255,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1145 7),Z5010,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2173,Z5600,Z2173,Z2173⟩,⟨(R u121 Z2961 121),Z6856,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z583,Z4452,Z583,Z583⟩,⟨(R u92 Z1377 92),(R Z5253 u100 100),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u126 Z2380 126),Z5731,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3357,(R (R Z7063 u40 40) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3713,Z7510,Z35⟩,⟨Z794,Z4792,Z794,Z794⟩,⟨Z1723,Z5398,Z1723,Z1723⟩,⟨Z2629,Z6394,Z2629,Z2629⟩⟩,⟨⟨Z294,(R Z3994 u93 93),(R (R Z7834 u40 40) u104 104),Z294⟩,⟨(R u84 Z997 84),(R Z4940 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1955,(R Z5520 u93 93),Z1955,Z1955⟩,⟨(R u126 Z2816 126),Z6761,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z470,Z4292,Z470,Z470⟩,⟨(R Z1203 u20 20),Z5048,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2224 107),Z5636,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 Z3046 121),Z6879,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z629,(R Z4508 u100 100),Z629,Z629⟩,⟨(R u30 Z1450 30),Z5276,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u107 Z2428 107),Z5787,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3427,Z7137,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,Z7608,(R u65 Z67 65)⟩,⟨Z810,(R Z4823 u93 93),Z810,Z810⟩,⟨(R Z1762 u100 100),(R Z5420 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2659,Z6594,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z326 71),Z4056,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1044,(R (R Z4967 u93 93) u100 100),Z1044,Z1044⟩,⟨(R u7 Z1997 7),(R Z5544 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2862 117),Z6797,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z491,Z4348,Z491,Z491⟩,⟨(R u84 Z1226 84),Z5206,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2257,(R Z5658 u100 100),Z2257,Z2257⟩,⟨(R Z3118 u128 128),Z6938,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z682,Z4628,Z682,Z682⟩,⟨(R u30 Z1521 30),(R Z5327 u93 93),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2454,Z5954,Z2454,Z2454⟩,⟨Z3491,(R (R Z7197 u40 40) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z156,Z3837,(R (R Z7723 u40 40) u104 104),Z156⟩,⟨Z882,(R Z4847 u100 100),Z882,Z882⟩,⟨Z1822,Z5441,Z1822,Z1822⟩,⟨Z2680,Z6694,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z362 71),Z4116,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1108,Z4988,Z1108,Z1108⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5576 u93 93),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6821,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z547,(R Z4400 u93 93),Z547,Z547⟩,⟨(R u92 Z1316 92),(R Z5233 u93 93),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2308,(R Z5687 u100 100),Z2308,Z2308⟩,⟨(R (R Z3261 u125 125) u128 128),Z7012,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z4700,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1603 u93 93),Z5346,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u57 Z2509 57),Z6054,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,(R (R Z7285 u40 40) u104 104),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,Z7453,(R u65 Z22 65)⟩,⟨Z770,(R Z4772 u100 100),Z770,Z770⟩,⟨(R u65 Z1694 65),Z5371,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,Z6226,Z2596,Z2596⟩⟩,⟨⟨Z268,Z3931,Z7806,Z268⟩,⟨Z915,Z4921,Z915,Z915⟩,⟨(R u117 Z1905 117),Z5502,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6745,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z440,Z4263,Z440,Z440⟩,⟨(R u71 Z1158 71),Z5016,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2183,Z5606,Z2183,Z2183⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6862,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u92 Z589 92),(R Z4470 u100 100),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5258,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u126 Z2388 126),Z5746,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3382,Z7073,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3752,(R (R Z7534 u40 40) u104 104),(R u1 Z39 1)⟩,⟨Z798,Z4797,Z798,Z798⟩,⟨Z1729,Z5403,Z1729,Z1729⟩,⟨Z2634,Z6434,Z2634,Z2634⟩⟩,⟨⟨Z298,(R Z4004 u100 100),(R (R Z7844 u40 40) u104 104),Z298⟩,⟨(R u92 (R u84 Z1004 84) 92),Z4945,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1969,(R (R Z5525 u93 93) u100 100),Z1969,Z1969⟩,⟨Z2833,Z6771,Z2833,Z2833⟩⟩,⟨⟨Z478,Z4303,Z478,Z478⟩,⟨(R u84 Z1209 84),Z5056,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u107 Z2233 107),Z5641,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 Z3057 121),Z6895,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z647,Z4532,Z647,Z647⟩,⟨Z1464,Z5302,Z1464,Z1464⟩,⟨(R u107 Z2433 107),Z5841,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3437,Z7148,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,Z7628,(R u65 Z71 65)⟩,⟨(R u1 Z825 1),Z4828,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1771,(R Z5426 u93 93),Z1771,Z1771⟩,⟨Z2663,Z6618,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z330 71),(R Z4065 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u117 Z1062 117),(R Z4972 u93 93),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2021 71),(R Z5550 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u117 Z2866 117),(R (R Z6801 u40 40) u104 104),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z499,(R Z4369 u93 93),Z499,Z499⟩,⟨Z1235,(R Z5210 u100 100),Z1235,Z1235⟩,⟨Z2261,(R Z5664 u100 100),Z2261,Z2261⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6942,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z689,Z4654,Z689,Z689⟩,⟨Z1560,(R Z5332 u93 93),Z1560,Z1560⟩,⟨(R (R Z2479 u40 40) u64 64),Z5974,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3501,Z7208,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3860,Z7772,(R Z164 u20 20)⟩,⟨(R u84 Z891 84),Z4861,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1832,(R Z5446 u100 100),Z1832,Z1832⟩,⟨(R u84 Z2696 84),Z6716,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4200 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1123 u94 94),(R Z4992 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2140,(R Z5585 u93 93),Z2140,Z2140⟩,⟨(R u57 Z2940 57),Z6830,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z553,(R Z4415 u93 93),Z553,Z553⟩,⟨Z1341,Z5237,Z1341,Z1341⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5693 u100 100),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3321,Z7032,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z722 7),Z4732,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u30 Z1608 30),Z5351,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6094,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3575,Z7300,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3618,Z7367,(R u1 Z5 1)⟩,⟨(R u71 Z739 71),(R Z4739 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1640,(R Z5357 u100 100),Z1640,Z1640⟩,⟨(R u121 Z2548 121),Z6126,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3866,Z7780,(R u7 (R u1 Z195 1) 7)⟩,⟨Z899,Z4867,Z899,Z899⟩,⟨Z1842,(R Z5453 u100 100),Z1842,Z1842⟩,⟨(R u84 Z2707 84),Z6725,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u1 Z401 1),Z4232,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1129,(R Z4999 u100 100),Z1129,Z1129⟩,⟨(R Z2160 u58 58),(R Z5591 u100 100),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z2949 121),Z6848,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4422 u100 100),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1364 u28 28),Z5245,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2336,(R Z5700 u100 100),Z2336,Z2336⟩,⟨Z3335,Z7049,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3672,Z7464,(R u65 Z28 65)⟩,⟨Z779,Z4782,Z779,Z779⟩,⟨(R u65 Z1703 65),Z5379,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2610,Z6334,Z2610,Z2610⟩⟩,⟨⟨Z287,Z3976,Z7815,Z287⟩,⟨Z943,Z4927,Z943,Z943⟩,⟨Z1924,(R Z5511 u93 93),Z1924,Z1924⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6752,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z456,Z4271,Z456,Z456⟩,⟨(R u71 Z1169 71),Z5036,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2216 107),Z5615,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u57 Z3019 57),Z6868,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z599,(R Z4486 u100 100),Z599,Z599⟩,⟨(R u92 Z1432 92),Z5266,(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2401,Z5773,Z2401,Z2401⟩,⟨Z3390,Z7078,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R (R Z7547 u40 40) u104 104),(R u1 Z44 1)⟩,⟨Z803,(R Z4813 u93 93),Z803,Z803⟩,⟨Z1755,Z5410,Z1755,Z1755⟩,⟨Z2646,Z6502,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z318 71),Z4022,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u92 (R u84 Z1011 84) 92),Z4951,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨Z1975,(R (R Z5531 u93 93) u100 100),Z1975,Z1975⟩,⟨(R u117 Z2852 117),Z6785,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z484,Z4309,Z484,Z484⟩,⟨Z1217,Z5197,Z1217,Z1217⟩,⟨(R u107 Z2240 107),Z5650,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6923,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z653,Z4566,Z653,Z653⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5315 u100 100),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u107 Z2439 107),Z5854,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3447,(R (R Z7165 u40 40) u104 104),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3827,(R (R Z7680 u40 40) u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z849 65),Z4836,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1791 u43 43),Z5432,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2668,Z6650,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z335 7),Z4084,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1082,(R Z4979 u100 100),Z1082,Z1082⟩,⟨(R u57 Z2091 57),(R Z5566 u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2885,Z6811,Z2885,Z2885⟩⟩,⟨⟨(R u107 Z526 107),(R Z4379 u93 93),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u121 Z1271 121),(R Z5224 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u107 Z2274 107),(R Z5670 u100 100),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6980,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),Z4676,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1588,(R Z5338 u93 93),Z1588,Z1588⟩,⟨Z2493,(R (R Z6010 u40 40) u104 104),Z2493,Z2493⟩,⟨Z3519,(R (R Z7260 u40 40) u104 104),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,Z7375,(R u1 Z15 1)⟩,⟨(R u71 Z746 71),Z4746,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),(R Z5362 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2570,(R (R Z6150 u40 40) u104 104),Z2570,Z2570⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3881,(R (R Z7789 u40 40) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z904 84),Z4886,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1873,Z5472,Z1873,Z1873⟩,⟨(R u117 Z2749 117),Z6732,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4244,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1139 7),Z5004,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2166,(R Z5596 u100 100),Z2166,Z2166⟩,⟨(R u121 Z2955 121),Z6852,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u92 Z578 92),Z4443,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u92 Z1372 92),(R Z5250 u100 100),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R Z2346 u125 125),(R Z5707 u100 100),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3351,Z7059,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R (R Z7481 u40 40) u104 104),(R u65 Z32 65)⟩,⟨Z788,(R Z4787 u100 100),Z788,Z788⟩,⟨Z1714,Z5394,Z1714,Z1714⟩,⟨Z2619,Z6370,Z2619,Z2619⟩⟩,⟨⟨Z291,Z3986,(R (R Z7824 u40 40) u104 104),Z291⟩,⟨(R u84 Z952 84),Z4937,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5516 u93 93),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z2812 126),Z6758,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z462,Z4283,Z462,Z462⟩,⟨(R u71 Z1175 71),Z5044,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2221 107),Z5631,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u57 Z3031 57),(R (R Z6875 u40 40) u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z623,(R Z4496 u100 100),Z623,Z623⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5272,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R Z2423 u43 43),Z5778,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3418,(R (R Z7102 u40 40) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R (R Z7600 u40 40) u104 104),(R u65 Z64 65)⟩,⟨Z807,(R Z4818 u93 93),Z807,Z807⟩,⟨(R Z1759 u100 100),Z5417,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2655,Z6530,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z322 71),Z4038,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u92 (R u84 Z1016 84) 92),Z4964,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u7 Z1992 7),(R Z5539 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2856,Z6790,Z2856,Z2856⟩⟩,⟨⟨Z488,Z4318,Z488,Z488⟩,⟨Z1222,Z5202,Z1222,Z1222⟩,⟨Z2254,(R Z5655 u100 100),Z2254,Z2254⟩,⟨(R u92 Z3106 92),Z6928,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u30 Z664 30),Z4584,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5321,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u107 Z2444 107),Z5861,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3472,Z7179,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3831,(R (R Z7707 u40 40) u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z856 65),(R Z4842 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1814 u100 100),Z5437,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2674,(R (R Z6678 u40 40) u104 104),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z340 7),Z4103,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u30 Z1093 30),Z4984,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u121 Z2119 121),(R Z5571 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2911,Z6815,Z2911,Z2911⟩⟩,⟨⟨(R u107 Z538 107),(R Z4396 u93 93),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1288,(R Z5229 u93 93),Z1288,Z1288⟩,⟨Z2281,(R Z5682 u100 100),Z2281,Z2281⟩,⟨(R (R Z3258 u125 125) u128 128),Z7005,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),Z4688,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1600 u93 93),Z5342,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6042,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3546,(R (R Z7273 u40 40) u104 104),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3653,(R (R Z7406 u40 40) u104 104),(R u65 Z19 65)⟩,⟨Z754,Z4768,Z754,Z754⟩,⟨(R u1 Z1675 1),Z5367,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6202,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z247,Z3895,(R (R Z7798 u40 40) u104 104),Z247⟩,⟨Z908,Z4892,Z908,Z908⟩,⟨Z1899,Z5493,Z1899,Z1899⟩,⟨(R u117 Z2761 117),Z6741,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4259 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1146 7),Z5011,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2175,Z5601,Z2175,Z2175⟩,⟨(R u121 Z2962 121),Z6857,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u92 Z584 92),Z4460,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨Z1393,(R Z5255 u100 100),Z1393,Z1393⟩,⟨(R u126 Z2382 126),Z5740,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3372,Z7064,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,Z7513,(R u1 Z36 1)⟩,⟨Z795,Z4793,Z795,Z795⟩,⟨Z1724,Z5400,Z1724,Z1724⟩,⟨Z2630,Z6406,Z2630,Z2630⟩⟩,⟨⟨Z295,(R Z3996 u93 93),(R (R Z7835 u40 40) u104 104),Z295⟩,⟨(R u92 (R u84 Z998 84) 92),Z4941,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1956,(R (R Z5521 u93 93) u100 100),Z1956,Z1956⟩,⟨(R u126 Z2818 126),Z6762,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z472,Z4294,Z472,Z472⟩,⟨(R Z1204 u20 20),Z5050,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u107 Z2225 107),Z5637,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6886,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z632,Z4514,Z632,Z632⟩,⟨(R u30 Z1453 30),Z5286,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2429,Z5788,Z2429,Z2429⟩,⟨Z3428,(R (R Z7140 u40 40) u104 104),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3778,(R (R Z7613 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R u1 Z814 1),(R Z4824 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,(R Z5421 u93 93),Z1763,Z1763⟩,⟨Z2660,Z6602,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z327 71),Z4057,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1046 u53 53),(R Z4968 u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2016 71),(R Z5546 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u117 Z2863 117),Z6798,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z492,Z4352,Z492,Z492⟩,⟨(R u84 Z1227 84),Z5207,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2258,(R Z5660 u100 100),Z2258,Z2258⟩,⟨(R u126 Z3204 126),Z6939,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z683,Z4631,Z683,Z683⟩,⟨Z1553,(R (R Z5328 u93 93) u100 100),Z1553,Z1553⟩,⟨Z2461,Z5958,Z2461,Z2461⟩,⟨Z3495,Z7198,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z159,Z3854,Z7728,Z159⟩,⟨(R Z885 u20 20),(R Z4848 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1826,Z5442,Z1826,Z1826⟩,⟨Z2683,Z6702,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z363 71),Z4191,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1109,Z4989,Z1109,Z1109⟩,⟨(R u121 Z2126 121),(R Z5579 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2929 u104 104) u128 128),Z6822,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨Z548,(R Z4403 u93 93),Z548,Z548⟩,⟨(R u92 Z1317 92),(R Z5234 u93 93),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2310,(R Z5690 u100 100),Z2310,Z2310⟩,⟨(R Z3263 u125 125),(R (R Z7017 u40 40) u104 104),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z716 7),Z4702,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1604,Z5347,Z1604,Z1604⟩,⟨(R u57 Z2515 57),Z6058,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3570,Z7290,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R (R Z7456 u40 40) u104 104),(R u65 Z23 65)⟩,⟨Z771,Z4773,Z771,Z771⟩,⟨(R u65 Z1695 65),Z5372,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2598,Z6234,Z2598,Z2598⟩⟩,⟨⟨Z269,Z3947,(R (R Z7808 u40 40) u104 104),Z269⟩,⟨Z917,(R Z4923 u93 93),Z917,Z917⟩,⟨(R u117 Z1909 117),Z5507,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6746,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z443,Z4264,Z443,Z443⟩,⟨(R u71 Z1161 71),Z5018,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2185,Z5607,Z2185,Z2185⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6863,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z590,(R Z4472 u100 100),Z590,Z590⟩,⟨(R u92 Z1426 92),Z5261,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u126 Z2390 126),Z5768,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3384,Z7074,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3753,Z7535,(R u1 Z40 1)⟩,⟨Z799,Z4798,Z799,Z799⟩,⟨Z1731,Z5405,Z1731,Z1731⟩,⟨Z2640,Z6442,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z310 7),Z4006,(R (R Z7845 u40 40) u104 104),(R u7 Z310 7)⟩,⟨(R u92 (R u84 Z1005 84) 92),Z4946,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R Z1971 u104 104),(R (R Z5526 u93 93) u100 100),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2834,Z6772,Z2834,Z2834⟩⟩,⟨⟨Z479,Z4304,Z479,Z479⟩,⟨Z1210,Z5193,Z1210,Z1210⟩,⟨(R u107 Z2236 107),Z5642,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z6896 u40 40) u104 104),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z649 u93 93),Z4535,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1473 u61 61),Z5306,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u107 Z2434 107),Z5842,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3439,(R (R Z7153 u40 40) u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z87,Z3821,Z7641,Z87⟩,⟨(R u1 Z827 1),Z4830,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1787 u43 43),(R Z5428 u93 93),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2664,Z6622,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z331 71),(R Z4067 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1070 u93 93),(R Z4973 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2022 71),(R Z5560 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2868,Z6803,Z2868,Z2868⟩⟩,⟨⟨Z514,(R Z4371 u93 93),Z514,Z514⟩,⟨(R u57 Z1239 57),Z5211,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2262,(R Z5665 u100 100),Z2262,Z2262⟩,⟨Z3211,Z6944,Z3211,Z3211⟩⟩,⟨⟨Z693,Z4662,Z693,Z693⟩,⟨Z1566,(R Z5333 u93 93),Z1566,Z1566⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z5978,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3503,(R (R Z7210 u40 40) u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3861,Z7773,(R Z165 u20 20)⟩,⟨(R u84 Z892 84),Z4862,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1833,(R Z5447 u100 100),Z1833,Z1833⟩,⟨(R u84 Z2699 84),Z6717,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R Z386 u104 104),Z4204,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1124 u94 94),(R Z4994 u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2145,(R Z5586 u93 93),Z2145,Z2145⟩,⟨(R u57 Z2945 57),Z6831,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z555,(R Z4416 u93 93),Z555,Z555⟩,⟨Z1355,Z5240,Z1355,Z1355⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5695 u100 100),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3322,Z7037,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z723 7),Z4734,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1614,(R Z5352 u100 100),Z1614,Z1614⟩,⟨(R u121 Z2541 121),Z6110,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3579,(R (R Z7302 u40 40) u104 104),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,Z7368,(R u1 Z6 1)⟩,⟨(R u71 Z740 71),Z4741,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u92 Z1649 92),(R Z5358 u100 100),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6134,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3868,(R (R Z7782 u40 40) u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z901 84),Z4882,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1843 u40 40),Z5466,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u84 Z2710 84),(R (R Z6726 u40 40) u104 104),(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u1 Z402 1),Z4235,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1132 7),(R Z5000 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5592 u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2951 121),Z6849,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u92 Z575 92),(R Z4424 u100 100),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R Z1365 u28 28),Z5246,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2342 u125 125),(R Z5701 u100 100),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3337,Z7050,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3674,(R (R Z7469 u40 40) u104 104),(R u65 Z29 65)⟩,⟨Z780,Z4783,Z780,Z780⟩,⟨(R u65 Z1704 65),Z5380,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2611,Z6342,Z2611,Z2611⟩⟩,⟨⟨Z288,Z3982,Z7817,Z288⟩,⟨(R u84 Z945 84),Z4931,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1931,(R Z5513 u93 93),Z1931,Z1931⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6755,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z459,Z4273,Z459,Z459⟩,⟨(R u71 Z1171 71),Z5040,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2217 107),Z5616,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u57 Z3020 57),(R (R Z6869 u40 40) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z609,(R Z4490 u100 100),Z609,Z609⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5267,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2404,Z5774,Z2404,Z2404⟩,⟨Z3412,Z7079,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,Z7550,(R u1 Z45 1)⟩,⟨Z804,(R (R Z4814 u93 93) u100 100),Z804,Z804⟩,⟨Z1756,Z5411,Z1756,Z1756⟩,⟨Z2647,(R (R Z6514 u40 40) u104 104),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z319 71),Z4025,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1012 84),(R Z4952 u93 93),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1976 u104 104),(R Z5532 u93 93),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2853 117),Z6786,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z485,Z4311,Z485,Z485⟩,⟨(R u84 Z1219 84),Z5198,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2241 107),Z5651,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6924,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z654,Z4570,Z654,Z654⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5316,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u107 Z2440 107),Z5855,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3469,(R (R Z7166 u40 40) u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3828,(R (R Z7700 u40 40) u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z851 65),Z4837,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1802 107),Z5433,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2669,(R (R Z6654 u40 40) u104 104),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z336 7),Z4094,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u30 Z1087 30),Z4980,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5567 u93 93),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z6812,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4383 u93 93),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u121 Z1276 121),(R Z5225 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2275 107),(R Z5671 u100 100),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3254,Z6983,Z3254,Z3254⟩⟩,⟨⟨(R Z703 u94 94),Z4683,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1589,(R Z5339 u93 93),Z1589,Z1589⟩,⟨(R (R Z2501 u104 104) u128 128),Z6014,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3521,Z7261,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3647,(R (R Z7388 u40 40) u104 104),(R u1 Z16 1)⟩,⟨(R u71 Z748 71),Z4748,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),Z5363,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2576,Z6154,Z2576,Z2576⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3882,(R (R Z7790 u40 40) u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z905 84),Z4887,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1893,Z5485,Z1893,Z1893⟩,⟨(R u117 Z2755 117),Z6735,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4246,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1141 7),Z5006,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2167,(R Z5597 u100 100),Z2167,Z2167⟩,⟨(R u121 Z2956 121),Z6853,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u92 Z580 92),Z4448,(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u92 Z1373 92),(R Z5251 u100 100),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R Z2347 u125 125),Z5714,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3352,Z7060,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3710,Z7484,(R u65 Z33 65)⟩,⟨Z790,Z4788,Z790,Z790⟩,⟨Z1715,Z5395,Z1715,Z1715⟩,⟨Z2620,(R (R Z6382 u40 40) u104 104),Z2620,Z2620⟩⟩,⟨⟨Z292,Z3987,(R (R Z7825 u40 40) u104 104),Z292⟩,⟨Z958,(R Z4938 u93 93),Z958,Z958⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5518 u93 93),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2813 126),(R (R Z6759 u40 40) u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z465,Z4286,Z465,Z465⟩,⟨Z1182,Z5045,Z1182,Z1182⟩,⟨(R u107 Z2222 107),Z5632,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u57 Z3033 57),(R (R Z6876 u40 40) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z625,(R Z4504 u100 100),Z625,Z625⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5274,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R Z2426 u43 43),Z5782,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3422,(R (R Z7113 u40 40) u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,Z7601,(R u65 Z65 65)⟩,⟨Z808,(R Z4819 u93 93),Z808,Z808⟩,⟨(R Z1760 u100 100),(R Z5418 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2656,(R (R Z6582 u40 40) u104 104),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z324 71),Z4042,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1019 84),Z4965,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1995 7),(R Z5540 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2859,Z6791,Z2859,Z2859⟩⟩,⟨⟨Z489,Z4342,Z489,Z489⟩,⟨Z1223,Z5203,Z1223,Z1223⟩,⟨Z2255,(R Z5656 u100 100),Z2255,Z2255⟩,⟨(R u92 Z3107 92),Z6930,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨Z679,Z4585,Z679,Z679⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5325,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u107 Z2446 107),Z5862,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3488,Z7185,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3833,Z7708,(R u71 (R u65 Z127 65) 71)⟩,⟨Z859,(R Z4843 u100 100),Z859,Z859⟩,⟨Z1820,Z5438,Z1820,Z1820⟩,⟨Z2677,(R (R Z6682 u40 40) u104 104),Z2677,Z2677⟩⟩,⟨⟨(R u7 Z342 7),Z4112,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1103,Z4985,Z1103,Z1103⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5574 u93 93),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z2925 u104 104) u128 128),Z6817,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨Z540,(R Z4397 u93 93),Z540,Z540⟩,⟨(R u30 Z1305 30),(R Z5230 u93 93),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2294 u100 100),(R Z5685 u100 100),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7007,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z4691,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1601 u93 93),Z5344,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6046,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3547,Z7275,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,(R (R Z7418 u40 40) u104 104),(R u65 Z20 65)⟩,⟨Z758,(R Z4770 u93 93),Z758,Z758⟩,⟨(R u65 Z1689 65),Z5368,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2587,(R (R Z6214 u40 40) u104 104),Z2587,Z2587⟩⟩,⟨⟨Z261,Z3899,Z7801,Z261⟩,⟨Z909,Z4893,Z909,Z909⟩,⟨(R u117 Z1900 117),Z5494,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2764 117),(R (R Z6743 u40 40) u104 104),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4260 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1148 7),Z5014,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2177,Z5603,Z2177,Z2177⟩,⟨(R u121 Z2963 121),(R (R Z6858 u40 40) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u92 Z586 92),Z4462,(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u92 Z1421 92),(R Z5256 u100 100),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R u126 Z2384 126),Z5741,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3373,Z7066,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,Z7520,(R u1 Z37 1)⟩,⟨Z796,Z4794,Z796,Z796⟩,⟨Z1726,Z5401,Z1726,Z1726⟩,⟨Z2632,Z6418,Z2632,Z2632⟩⟩,⟨⟨Z296,Z3998,Z7838,Z296⟩,⟨(R u84 Z1000 84),Z4942,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1957,(R (R Z5522 u93 93) u100 100),Z1957,Z1957⟩,⟨Z2825,Z6764,Z2825,Z2825⟩⟩,⟨⟨Z473,Z4295,Z473,Z473⟩,⟨(R Z1205 u20 20),Z5054,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 Z2226 107),Z5638,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u121 Z3055 121),Z6892,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z638,Z4526,Z638,Z638⟩,⟨(R u30 Z1455 30),Z5296,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2430,Z5826,Z2430,Z2430⟩,⟨Z3430,Z7141,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3780,(R (R Z7623 u40 40) u104 104),(R u65 Z69 65)⟩,⟨(R u1 Z817 1),(R Z4825 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1764 u100 100),(R Z5424 u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2661,(R (R Z6610 u40 40) u104 104),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z328 71),Z4059,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u117 Z1053 117),(R Z4969 u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2018 71),(R Z5548 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u117 Z2864 117),Z6799,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z493,Z4362,Z493,Z493⟩,⟨Z1228,(R Z5208 u93 93),Z1228,Z1228⟩,⟨Z2259,(R Z5661 u100 100),Z2259,Z2259⟩,⟨(R u126 Z3205 126),Z6940,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z685,Z4644,Z685,Z685⟩,⟨Z1554,(R Z5329 u93 93),Z1554,Z1554⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z5962,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3498,Z7199,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3858,Z7769,(R Z162 u20 20)⟩,⟨(R Z887 u20 20),Z4849,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1827,(R Z5443 u100 100),Z1827,Z1827⟩,⟨Z2693,Z6714,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z365 71),Z4192,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1112,Z4990,Z1112,Z1112⟩,⟨(R u121 Z2128 121),(R Z5580 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2930 u104 104) u128 128),Z6823,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨Z550,(R Z4404 u93 93),Z550,Z550⟩,⟨(R u92 Z1328 92),(R Z5235 u100 100),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2313,(R Z5691 u100 100),Z2313,Z2313⟩,⟨Z3317,(R (R Z7027 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z719 7),Z4704,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1605 u93 93),Z5349,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u57 Z2516 57),(R (R Z6082 u40 40) u104 104),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3572,Z7298,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3666,Z7457,(R u65 Z25 65)⟩,⟨Z774,Z4774,Z774,Z774⟩,⟨(R u65 Z1698 65),Z5375,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2602,Z6262,Z2602,Z2602⟩⟩,⟨⟨Z270,Z3951,(R (R Z7809 u40 40) u104 104),Z270⟩,⟨Z932,Z4924,Z932,Z932⟩,⟨(R u117 Z1911 117),Z5508,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6748,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z452,(R Z4266 u100 100),Z452,Z452⟩,⟨(R u71 Z1163 71),Z5019,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2186,Z5610,Z2186,Z2186⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6864 u40 40) u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u92 Z591 92),(R Z4474 u100 100),(R u92 Z591 92),(R u92 Z591 92)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5262,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u126 Z2391 126),Z5769,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3385,Z7075,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,Z7537,(R u1 Z41 1)⟩,⟨Z800,(R Z4799 u93 93),Z800,Z800⟩,⟨Z1743,Z5406,Z1743,Z1743⟩,⟨Z2642,Z6450,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z314 7),Z4010,(R (R Z7846 u40 40) u104 104),(R u7 Z314 7)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z4947,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R Z1972 u104 104),(R (R Z5527 u93 93) u100 100),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2843,Z6773,Z2843,Z2843⟩⟩,⟨⟨Z481,Z4306,Z481,Z481⟩,⟨Z1212,(R Z5194 u93 93),Z1212,Z1212⟩,⟨(R u107 Z2237 107),Z5644,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u121 Z3059 121),Z6897,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z650 u93 93),Z4542,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5310,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2435,Z5846,Z2435,Z2435⟩,⟨Z3443,(R (R Z7158 u40 40) u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z88,Z3823,Z7663,Z88⟩,⟨(R u65 Z843 65),Z4831,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,(R Z5429 u93 93),Z1788,Z1788⟩,⟨Z2665,(R (R Z6634 u40 40) u104 104),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z332 71),(R Z4068 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1076,(R Z4976 u93 93),Z1076,Z1076⟩,⟨(R u71 Z2023 71),(R Z5563 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2869,Z6806,Z2869,Z2869⟩⟩,⟨⟨(R Z515 u43 43),(R Z4372 u93 93),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u57 Z1248 57),Z5221,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2269 107),(R Z5666 u100 100),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3231,Z6950,Z3231,Z3231⟩⟩,⟨⟨Z696,Z4666,Z696,Z696⟩,⟨Z1571,(R Z5334 u93 93),Z1571,Z1571⟩,⟨Z2481,Z5986,Z2481,Z2481⟩,⟨Z3505,(R (R Z7222 u40 40) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3862,Z7774,(R u84 Z184 84)⟩,⟨(R u84 Z894 84),Z4863,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1834,(R Z5448 u100 100),Z1834,Z1834⟩,⟨(R u84 Z2701 84),Z6719,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4207 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1126 u94 94),(R Z4995 u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2151,(R Z5587 u100 100),Z2151,Z2151⟩,⟨(R u57 Z2946 57),Z6832,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z557,(R Z4417 u93 93),Z557,Z557⟩,⟨Z1358,Z5241,Z1358,Z1358⟩,⟨Z2323,(R Z5696 u100 100),Z2323,Z2323⟩,⟨Z3323,Z7045,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z725 7),Z4735,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u30 Z1620 30),(R Z5353 u100 100),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u121 Z2542 121),Z6114,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,Z7303,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3642,(R (R Z7372 u40 40) u104 104),(R u1 Z7 1)⟩,⟨(R u71 Z742 71),Z4744,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5360 u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6138,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3875,(R (R Z7787 u40 40) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z902 84),Z4883,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1844 u40 40),Z5470,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R Z2713 u100 100),Z6728,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u65 Z415 65),Z4236,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1135 7),(R Z5001 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5593 u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2952 121),Z6850,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z576,Z4430,Z576,Z576⟩,⟨(R u92 Z1368 92),(R Z5247 u100 100),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R Z2344 u125 125),(R Z5705 u100 100),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3339,Z7051,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,(R (R Z7474 u40 40) u104 104),(R u65 Z30 65)⟩,⟨Z785,(R Z4785 u93 93),Z785,Z785⟩,⟨Z1706,Z5381,Z1706,Z1706⟩,⟨Z2612,Z6354,Z2612,Z2612⟩⟩,⟨⟨Z289,Z3984,(R (R Z7818 u40 40) u104 104),Z289⟩,⟨(R u84 Z947 84),Z4934,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5514 u93 93),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6756,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z460,Z4275,Z460,Z460⟩,⟨(R u71 Z1172 71),Z5041,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2219 107),Z5625,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u57 Z3022 57),Z6871,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z620,(R Z4492 u100 100),Z620,Z620⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5270,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2409,Z5776,Z2409,Z2409⟩,⟨Z3413,Z7080,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,(R (R Z7557 u40 40) u104 104),(R u65 Z62 65)⟩,⟨Z805,(R Z4815 u93 93),Z805,Z805⟩,⟨Z1757,Z5415,Z1757,Z1757⟩,⟨Z2649,Z6518,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z320 71),Z4026,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z4953,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1977,(R Z5534 u93 93),Z1977,Z1977⟩,⟨(R u117 Z2854 117),(R (R Z6788 u40 40) u104 104),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z486,(R Z4315 u93 93),Z486,Z486⟩,⟨(R u84 Z1220 84),Z5200,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2242,Z5652,Z2242,Z2242⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6925,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z657,Z4571,Z657,Z657⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5317,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2441,Z5856,Z2441,Z2441⟩,⟨Z3470,Z7168,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3829,Z7701,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z853 65),(R Z4838 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1805 107),Z5435,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2671,Z6666,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z337 7),Z4100,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1088,Z4981,Z1088,Z1088⟩,⟨(R u121 Z2115 121),(R Z5569 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R Z6813 u40 40) u104 104),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4384 u93 93),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u121 Z1277 121),(R Z5227 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2278 107),(R Z5680 u100 100),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3255,(R (R Z6987 u40 40) u104 104),Z3255,Z3255⟩⟩,⟨⟨(R Z704 u94 94),Z4684,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1597,(R Z5340 u100 100),Z1597,Z1597⟩,⟨(R Z2503 u128 128),Z6022,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3524,Z7262,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3649,(R (R Z7390 u40 40) u104 104),(R u1 Z17 1)⟩,⟨(R u71 Z749 71),Z4749,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),Z5365,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6162,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3883,Z7792,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z906 84),Z4888,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1894 u53 53),Z5491,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2757 117),Z6739,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4248,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1143 7),Z5009,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2171,Z5598,Z2171,Z2171⟩,⟨(R u121 Z2957 121),Z6854,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u92 Z582 92),Z4450,(R u92 Z582 92),(R u92 Z582 92)⟩,⟨(R u92 Z1375 92),(R Z5252 u100 100),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u126 Z2377 126),Z5715,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3353,Z7061,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3712,Z7505,(R u65 Z34 65)⟩,⟨Z791,Z4789,Z791,Z791⟩,⟨Z1720,Z5397,Z1720,Z1720⟩,⟨Z2623,Z6386,Z2623,Z2623⟩⟩,⟨⟨Z293,Z3988,(R (R Z7826 u40 40) u104 104),Z293⟩,⟨Z969,Z4939,Z969,Z969⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5519 u93 93),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z2815 126),Z6760,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z467,Z4291,Z467,Z467⟩,⟨Z1197,Z5046,Z1197,Z1197⟩,⟨(R u107 Z2223 107),Z5635,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u121 Z3045 121),(R (R Z6877 u40 40) u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z626,(R Z4506 u100 100),Z626,Z626⟩,⟨(R u92 Z1443 92),Z5275,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R Z2427 u43 43),Z5786,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3425,(R (R Z7123 u40 40) u104 104),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3775,(R (R Z7607 u40 40) u104 104),(R u65 Z66 65)⟩,⟨Z809,(R Z4820 u93 93),Z809,Z809⟩,⟨(R Z1761 u100 100),(R (R Z5419 u93 93) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2658,Z6586,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z325 71),Z4046,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1023,(R Z4966 u93 93),Z1023,Z1023⟩,⟨(R u7 Z1996 7),(R Z5541 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2860,Z6794,Z2860,Z2860⟩⟩,⟨⟨Z490,Z4347,Z490,Z490⟩,⟨(R u84 Z1225 84),Z5205,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2256,(R Z5657 u100 100),Z2256,Z2256⟩,⟨(R u92 Z3117 92),Z6937,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨Z680,Z4587,Z680,Z680⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5326,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2451,Z5866,Z2451,Z2451⟩,⟨Z3489,Z7194,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3835,(R (R Z7713 u40 40) u104 104),Z141⟩,⟨Z864,(R Z4846 u100 100),Z864,Z864⟩,⟨Z1821,Z5440,Z1821,Z1821⟩,⟨Z2678,(R (R Z6686 u40 40) u104 104),Z2678,Z2678⟩⟩,⟨⟨(R u71 Z361 71),Z4114,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1105,Z4986,Z1105,Z1105⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5575 u93 93),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z2926 u128 128),Z6820,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z546,(R Z4399 u93 93),Z546,Z546⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5232 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2295,(R Z5686 u100 100),Z2295,Z2295⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7011 u40 40) u104 104),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),Z4698,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1602 u93 93),Z5345,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2507,Z6050,Z2507,Z2507⟩,⟨Z3550,(R (R Z7283 u40 40) u104 104),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3658,(R (R Z7439 u40 40) u104 104),(R u65 Z21 65)⟩,⟨Z765,Z4771,Z765,Z765⟩,⟨(R u65 Z1692 65),Z5370,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2589,Z6218,Z2589,Z2589⟩⟩,⟨⟨Z267,Z3915,(R (R Z7803 u40 40) u104 104),Z267⟩,⟨Z910,Z4901,Z910,Z910⟩,⟨(R u117 Z1903 117),Z5498,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6744,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z436,Z4262,Z436,Z436⟩,⟨(R u7 Z1149 7),Z5015,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2180,Z5605,Z2180,Z2180⟩,⟨(R (R u121 Z2964 121) u125 125),Z6859,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u92 Z588 92),Z4464,(R u92 Z588 92),(R u92 Z588 92)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5257 u100 100),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u126 Z2386 126),Z5742,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3375,Z7069,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3738,Z7532,(R u1 Z38 1)⟩,⟨Z797,Z4796,Z797,Z797⟩,⟨Z1728,Z5402,Z1728,Z1728⟩,⟨Z2633,(R (R Z6430 u40 40) u104 104),Z2633,Z2633⟩⟩,⟨⟨Z297,(R Z4002 u100 100),(R (R Z7843 u40 40) u104 104),Z297⟩,⟨(R u92 (R u84 Z1001 84) 92),Z4944,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1968,(R (R Z5524 u93 93) u100 100),Z1968,Z1968⟩,⟨Z2830,Z6766,Z2830,Z2830⟩⟩,⟨⟨Z476,Z4296,Z476,Z476⟩,⟨(R Z1207 u20 20),Z5055,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u107 Z2228 107),Z5640,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6894,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R Z646 u93 93),Z4530,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1461,Z5301,Z1461,Z1461⟩,⟨(R u107 Z2432 107),Z5840,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3434,(R (R Z7147 u40 40) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3782,(R (R Z7625 u40 40) u104 104),(R u65 Z70 65)⟩,⟨(R u1 Z823 1),(R Z4826 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1768,(R Z5425 u93 93),Z1768,Z1768⟩,⟨Z2662,Z6614,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z329 71),Z4060,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u117 Z1056 117),(R Z4971 u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2019 71),(R Z5549 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u117 Z2865 117),Z6800,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z496,Z4364,Z496,Z496⟩,⟨Z1232,Z5209,Z1232,Z1232⟩,⟨Z2260,(R Z5662 u100 100),Z2260,Z2260⟩,⟨(R u126 Z3207 126),(R (R Z6941 u40 40) u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z687,Z4650,Z687,Z687⟩,⟨Z1557,(R Z5330 u93 93),Z1557,Z1557⟩,⟨(R (R Z2477 u46 46) u64 64),Z5970,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3500,Z7200,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z163,Z3859,(R (R Z7771 u40 40) u104 104),Z163⟩,⟨(R Z888 u20 20),Z4853,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1828,(R Z5444 u100 100),Z1828,Z1828⟩,⟨Z2694,Z6715,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z366 71),(R Z4199 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1118,(R Z4991 u100 100),Z1118,Z1118⟩,⟨Z2136,(R Z5584 u93 93),Z2136,Z2136⟩,⟨(R u57 Z2939 57),Z6826,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z551,(R Z4412 u93 93),Z551,Z551⟩,⟨(R Z1339 u94 94),Z5236,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5692 u100 100),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3319,(R (R Z7029 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z720 7),Z4724,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1606,Z5350,Z1606,Z1606⟩,⟨(R u121 Z2535 121),Z6086,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3574,Z7299,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3668,Z7459,(R u65 Z26 65)⟩,⟨Z776,Z4777,Z776,Z776⟩,⟨(R u65 Z1700 65),Z5376,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2607,Z6286,Z2607,Z2607⟩⟩,⟨⟨Z284,Z3955,(R (R Z7810 u40 40) u104 104),Z284⟩,⟨(R Z938 u20 20),(R Z4925 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u117 Z1914 117),(R (R Z5509 u93 93) u100 100),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6749,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z453,(R Z4267 u100 100),Z453,Z453⟩,⟨(R u71 Z1165 71),Z5020,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2187,Z5612,Z2187,Z2187⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6865,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u92 Z592 92),(R Z4476 u100 100),(R u92 Z592 92),(R u92 Z592 92)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5263,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u126 Z2393 126),Z5771,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3386,Z7076,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3757,(R (R Z7541 u40 40) u104 104),(R u1 Z42 1)⟩,⟨Z801,Z4800,Z801,Z801⟩,⟨Z1744,Z5407,Z1744,Z1744⟩,⟨Z2644,Z6478,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z316 7),Z4011,(R (R Z7848 u40 40) u104 104),(R u7 Z316 7)⟩,⟨(R u84 Z1008 84),Z4949,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1973 u104 104),(R (R Z5529 u93 93) u100 100),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2848 u53 53),(R (R Z6774 u40 40) u104 104),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z482,Z4307,Z482,Z482⟩,⟨(R u84 Z1213 84),Z5195,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u107 Z2238 107),Z5645,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6899,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z651 u93 93),Z4548,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5313 u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2437,Z5850,Z2437,Z2437⟩,⟨Z3445,(R (R Z7163 u40 40) u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3824,Z7665,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z845 65),Z4832,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1789 u43 43),(R Z5430 u93 93),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2666,Z6638,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z333 71),Z4072,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1077,(R Z4977 u93 93),Z1077,Z1077⟩,⟨Z2083,(R Z5564 u93 93),Z2083,Z2083⟩,⟨Z2876,Z6809,Z2876,Z2876⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4374 u93 93) u100 100),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u121 Z1265 121),(R Z5222 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u107 Z2271 107),(R Z5667 u100 100),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6951,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z699 u94 94),Z4668,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1572,(R Z5335 u93 93),Z1572,Z1572⟩,⟨Z2484,Z5994,Z2484,Z2484⟩,⟨Z3506,(R (R Z7243 u40 40) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3863,(R (R Z7777 u40 40) u104 104),(R Z189 u100 100)⟩,⟨Z895,Z4865,Z895,Z895⟩,⟨Z1838,(R Z5451 u100 100),Z1838,Z1838⟩,⟨Z2703,Z6722,Z2703,Z2703⟩⟩,⟨⟨(R u1 Z392 1),(R Z4208 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1127 u94 94),(R Z4996 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5588 u100 100),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z2947 57),Z6833,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z559,(R Z4419 u93 93),Z559,Z559⟩,⟨Z1361,Z5242,Z1361,Z1361⟩,⟨Z2332,(R Z5697 u100 100),Z2332,Z2332⟩,⟨Z3325,Z7046,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z733 71),(R Z4737 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5355 u100 100),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6118,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3602,Z7305,Z3602,Z3602⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31154 ok31154)
