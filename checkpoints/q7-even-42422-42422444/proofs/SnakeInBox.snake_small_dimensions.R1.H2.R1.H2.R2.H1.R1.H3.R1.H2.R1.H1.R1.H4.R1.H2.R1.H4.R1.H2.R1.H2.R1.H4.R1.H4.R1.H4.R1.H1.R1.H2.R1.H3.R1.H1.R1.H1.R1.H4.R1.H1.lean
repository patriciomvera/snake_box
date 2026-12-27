import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s29871 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375413) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 1080976068271767592) (lf 12013838499) (lf 12013838499)) (node (lf 12027664488512300269574) (lf 8486511192379956658252) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1099008066820260036) (lf 792718203792261146) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 81000834017446539126980612) (lf 3506539) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129205167038635) (lf 8265105209906579554348) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898083468) (lf 1103458883646619656) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15906726061)) (node (node (lf 46732801122323) (lf 10469310492) (lf 46732801122323) (lf 46732801122323)) (node (lf 131953275027600) (lf 7822257256844736544822) (lf 131953275027600) (lf 131953275027600)) (node (lf 117112149942421) (lf 1103492970118201376) (lf 117112149942421) (lf 117112149942421)) (lf 1728691)) (node (node (lf 102265185853586) (lf 8855446047466539712540) (lf 102265185853586) (lf 102265185853586)) (node (lf 846779546229620890) (lf 9150593969139103825978) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1008927826794610844) (lf 747672311913824264) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 140753998954686))) (node (node (node (lf 1597575) (lf 3211591) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 128649974726696) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564253833) (lf 8412724220483030745172) (lf 14564253833) (lf 14564253833)) (node (lf 131407143297191) (lf 765702103586127908) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81605370723245044590002182) (lf 3375481) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 33538393350181) (lf 102266661453876) (lf 33538393350181) (lf 33538393350181)) (node (lf 14966972619) (lf 1103512759717183496) (lf 14966972619) (lf 14966972619)) (lf 132507192090799)) (node (node (lf 14295408773) (lf 98966515908636) (lf 14295408773) (lf 14295408773)) (node (lf 1482805) (lf 136351656640566) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 1103512761596231716) (lf 122609976533143) (lf 122609976533143)) (lf 7986798647)) (node (node (lf 103914654638221) (lf 1080958476085461032) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564735) (lf 131955086458956) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 7453223273088327909388) (lf 53332690018385) (lf 53332690018385)) (lf 3514795))) (node (node (node (lf 11074084997) (lf 3424597) (lf 11074084997) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 7527082324569524437036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113813212455107) (lf 9150593984532266614870) (lf 113813212455107) (lf 113813212455107)) (node (lf 66527500738601) (lf 972874283515314224) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3288473609) (lf 963856091224653852) (lf 3288473609) (lf 3288473609)) (node (lf 8707709974640019669132) (lf 8265060178308352278580) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16174948559) (lf 1103503963892465676) (lf 16174948559) (lf 16174948559)) (lf 62129454063665)) (node (node (lf 14429905047) (lf 837755298638151708) (lf 14429905047) (lf 14429905047)) (node (lf 3691405335) (lf 1116992771199811638) (lf 3691405335) (lf 3691405335)) (node (lf 15101272279) (lf 1103496270666399806) (lf 15101272279) (lf 15101272279)) (lf 140754200477940)) (node (node (lf 10805829787) (lf 963870381587218472) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 136353804124246) (lf 14161584323) (lf 14161584323)) (node (lf 9445746396616225063072) (lf 7969687075554907602964) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3326223))) (node (node (node (lf 1122313) (lf 3490145) (lf 1122313) (lf 1122313)) (node (lf 3288670245) (lf 11543461932) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939107644646129676) (lf 1117024657037197402) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1062978719843958954) (lf 1071971067906293840) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1204243) (lf 16644104312) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 1053941275965472820) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 1103469879702585366) (lf 6107619411) (lf 6107619411)) (lf 974931)) (node (node (lf 118757994446996) (lf 8412634117704157593628) (lf 118757994446996) (lf 118757994446996)) (node (lf 3691421737) (lf 128655343566906) (lf 3691421737) (lf 3691421737)) (node (lf 6510321755) (lf 134703731245130) (lf 6510321755) (lf 6510321755)) (lf 2007277)) (node (node (lf 10805829789) (lf 1116994970222805032) (lf 10805829789) (lf 10805829789)) (node (lf 15369543875) (lf 131956831289446) (lf 15369543875) (lf 15369543875)) (node (lf 8634112179769926238370) (lf 765694407004733462) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211553)))) (node (node (node (node (lf 155659) (lf 3522869) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 1008922871206674472) (lf 15235080355) (lf 15235080355)) (node (lf 14430036163) (lf 8634103159368411021388) (lf 14430036163) (lf 14430036163)) (node (lf 1099008066820014244) (lf 792721502327144480) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 95118293049477) (lf 3342703) (lf 95118293049477) (lf 95118293049477)) (node (lf 129205167022243) (lf 9150593961442522431532) (lf 129205167022243) (lf 129205167022243)) (node (lf 6376005711) (lf 1103469878763061256) (lf 6376005711) (lf 6376005711)) (lf 15906676941)) (node (node (lf 10182836931262867980292) (lf 85767947091996) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3959857203) (lf 8412553067204515938358) (lf 3959857203) (lf 3959857203)) (node (lf 9002984002601856041108) (lf 134700912672800) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 958565)) (node (node (lf 33537319477275) (lf 9150611967044938924060) (lf 33537319477275) (lf 33537319477275)) (node (lf 4094124077) (lf 9150611983537613340730) (lf 4094124077) (lf 4094124077)) (node (lf 53332690034719) (lf 7305577262904345001996) (lf 53332690034719) (lf 53332690034719)) (lf 2105585))) (node (node (node (lf 873787397950718084) (lf 3342663) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229436579) (lf 1053965465221333032) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564335753) (lf 8486529211176512684116) (lf 14564335753) (lf 14564335753)) (node (lf 1071983720075411622) (lf 972867686445547556) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1695889) (lf 3473785) (lf 1695889) (lf 1695889)) (node (lf 90673421238057828838834188) (lf 8633913994989921583156) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040845519) (lf 1103469879031496716) (lf 16040845519) (lf 16040845519)) (lf 16175194319)) (node (node (lf 117110136348821) (lf 8264952078723155656732) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557072917) (lf 8412634131997808754742) (lf 3557072917) (lf 3557072917)) (node (lf 9076770979996205891734) (lf 1103490771497566246) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16712130775)) (node (node (lf 8117414157133615939724) (lf 954862082686615592) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325111) (lf 123159530176596) (lf 12819325111) (lf 12819325111)) (node (lf 12986944728738600517712) (lf 6494001588452941152268) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260681))) (node (node (node (lf 11074183301) (lf 3359063) (lf 11074183301) (lf 11074183301)) (node (lf 127005875364007) (lf 9150395803058917769260) (lf 127005875364007) (lf 127005875364007)) (node (lf 113263389532354) (lf 9150621006130030886998) (lf 113263389532354) (lf 113263389532354)) (node (lf 59930564976683) (lf 972881980096708670) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 5436219409) (lf 117656804573224) (lf 5436219409) (lf 5436219409)) (node (lf 3288719399) (lf 7896161325630509187124) (lf 3288719399) (lf 3288719399)) (node (lf 14027432081) (lf 1103469879568367636) (lf 14027432081) (lf 14027432081)) (lf 13577312604388730732592)) (node (node (lf 10805764245) (lf 116558702215196) (lf 10805764245) (lf 10805764245)) (node (lf 105015642841239) (lf 8634103147273783115830) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272277) (lf 1103492972534120516) (lf 15101272277) (lf 15101272277)) (lf 1007707)) (node (node (lf 10671579287) (lf 1035927976698888232) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 16107044954) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 7674566191972782178324) (lf 7181492323) (lf 7181492323)) (lf 3211543))) (node (node (node (lf 1188972292462395396) (lf 3424613) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3288670217) (lf 128654404042796) (lf 3288670217) (lf 3288670217)) (node (lf 114912724082829) (lf 9150621011627589025888) (lf 114912724082829) (lf 114912724082829)) (lf 7315742821)) (node (node (lf 10134659219) (lf 1026937272333533268) (lf 10134659219) (lf 10134659219)) (node (lf 12819226791) (lf 9150593965840568942644) (lf 12819226791) (lf 12819226791)) (node (lf 14430134467) (lf 134700241584150) (lf 14430134467) (lf 14430134467)) (lf 811059)) (node (node (lf 1269787) (lf 8265096193911231774748) (lf 1269787) (lf 1269787)) (node (lf 171527438237736) (lf 7896161328929044070458) (lf 171527438237736) (lf 171527438237736)) (node (lf 6510321749) (lf 134704133898320) (lf 6510321749) (lf 6510321749)) (lf 1941693)) (node (node (lf 15100813469) (lf 737320) (lf 15100813469) (lf 15100813469)) (node (lf 14295867589) (lf 136355548954736) (lf 14295867589) (lf 14295867589)) (node (lf 55531981545509) (lf 909809595080851478) (lf 55531981545509) (lf 55531981545509)) (lf 3178789)))) (node (node (node (node (lf 548899) (lf 3506491) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 1080980466318344232) (lf 1351717) (lf 1351717)) (node (lf 15503909063) (lf 8855491109851092566092) (lf 15503909063) (lf 15503909063)) (node (lf 57731273252903) (lf 8191237162221244547104) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 774704907479523460) (lf 3482023) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1053944578930204834) (lf 9150620983040286703660) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6375989319) (lf 1103486371437723656) (lf 6375989319) (lf 6375989319)) (lf 62129856929895)) (node (node (lf 14295408787) (lf 1080949679992406044) (lf 14295408787) (lf 14295408787)) (node (lf 12550840499) (lf 116560447045686) (lf 12550840499) (lf 12550840499)) (node (lf 52232775720983) (lf 1103486373316771876) (lf 52232775720983) (lf 52232775720983)) (lf 2007269)) (node (node (lf 33537319477269) (lf 837764092583575592) (lf 33537319477269) (lf 33537319477269)) (node (lf 4094009373) (lf 9150639005135377612858) (lf 4094009373) (lf 4094009373)) (node (lf 15101321431) (lf 6125012663782550487052) (lf 15101321431) (lf 15101321431)) (lf 17248952545))) (node (node (node (lf 2483101701) (lf 3457357) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436549) (lf 1080989262411497512) (lf 125906229436549) (lf 125906229436549)) (node (lf 118760544960648) (lf 8855473099850629562452) (lf 118760544960648) (lf 118760544960648)) (node (lf 62129454243941) (lf 891806191687614506) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1433759) (lf 3375485) (lf 1433759) (lf 1433759)) (node (lf 103915460059301) (lf 12080332852) (lf 103915460059301) (lf 103915460059301)) (node (lf 62128917192721) (lf 792710508083281932) (lf 62128917192721) (lf 62128917192721)) (lf 131407411994799)) (node (node (lf 10256632915856606773254) (lf 100066027552796) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 99517816152213) (lf 8265096208204882935862) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348821) (lf 134701315325990) (lf 53332287348821) (lf 53332287348821)) (lf 2023607)) (node (node (lf 2214846491) (lf 1035926877187244072) (lf 2214846491) (lf 2214846491)) (node (lf 12819292319) (lf 131955623329876) (lf 12819292319) (lf 12819292319)) (node (lf 123710025212113) (lf 7453367388276404027404) (lf 123710025212113) (lf 123710025212113)) (lf 3195149))) (node (node (node (lf 73735) (lf 3440987) (lf 73735) (lf 73735)) (node (lf 1035927981531652230) (lf 8633895976193365557292) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128656686538946) (lf 1035951066443415642) (lf 128656686538946) (lf 128656686538946)) (node (lf 109412288176133265261412394) (lf 909835983359918150) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 14026940557) (lf 12080701492) (lf 14026940557) (lf 14026940557)) (node (lf 4228243499) (lf 8486457135990288580660) (lf 4228243499) (lf 4228243499)) (node (lf 16175079633) (lf 1103486372243030036) (lf 16175079633) (lf 16175079633)) (lf 1085498367919390896)) (node (node (lf 14563942551) (lf 125354795368476) (lf 14563942551) (lf 14563942551)) (node (lf 135802505322647) (lf 9150666024534118629430) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711950553) (lf 134703328591940) (lf 16711950553) (lf 16711950553)) (lf 893021)) (node (node (lf 14966579351) (lf 954865381221548072) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 128657893703776) (lf 1613893) (lf 1613893)) (node (lf 15772459235) (lf 792714905257377812) (lf 15772459235) (lf 15772459235)) (lf 3326231))) (node (node (node (lf 106507) (lf 3408231) (lf 106507) (lf 106507)) (node (lf 58826892337187) (lf 918828888023990316) (lf 58826892337187) (lf 58826892337187)) (node (lf 121509793849485) (lf 9150621013826612281444) (lf 121509793849485) (lf 121509793849485)) (lf 7584194637)) (node (node (lf 10403111059) (lf 1117010364392734806) (lf 10403111059) (lf 10403111059)) (node (lf 62125695672361) (lf 9150611980239078457396) (lf 62125695672361) (lf 62125695672361)) (node (lf 48933972369477) (lf 1103496268250480666) (lf 48933972369477) (lf 48933972369477)) (lf 2007267)) (node (node (lf 85232590831888008332066826) (lf 8855392004271011168284) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 94905178124558541550665754) (lf 8265105217603160948794) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241820701) (lf 118755511042136) (lf 6241820701) (lf 6241820701)) (lf 17248936127)) (node (node (lf 1335331) (lf 15704342568) (lf 1335331) (lf 1335331)) (node (lf 14295801989) (lf 8855392030659290234956) (lf 14295801989) (lf 14295801989)) (node (lf 107598678076773038304280644) (lf 1071939182069088278) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309863)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 1035945568885194792) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564253893) (lf 8855401042256591503444) (lf 14564253893) (lf 14564253893)) (node (lf 131407143526599) (lf 1071944679627227168) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 918828892453707908) (lf 3424627) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 33538393350187) (lf 100067638165556) (lf 33538393350187) (lf 33538393350187)) (node (lf 14027448519) (lf 1103496267042521096) (lf 14027448519) (lf 14027448519)) (lf 13503521126143398363182)) (node (node (lf 10537312389) (lf 7527046286976412385308) (lf 10537312389) (lf 10537312389)) (node (lf 12282388643) (lf 125356540198966) (lf 12282388643) (lf 12282388643)) (node (lf 103367511405016791359471638) (lf 1103496268921569316) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 8121147495)) (node (node (lf 88521223397525) (lf 94564040146984) (lf 88521223397525) (lf 88521223397525)) (node (lf 12685058221) (lf 13690945612) (lf 12685058221) (lf 12685058221)) (node (lf 14967038159) (lf 7969687071156861091852) (lf 14967038159) (lf 14967038159)) (lf 3227907))) (node (node (node (lf 2483200005) (lf 3244369) (lf 2483200005) (lf 2483200005)) (node (lf 1026919682161262724) (lf 1080992560946429992) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 58829979623499) (lf 9150666041026793046100) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454243881) (lf 855780693203468336) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1140957193) (lf 3473789) (lf 1140957193) (lf 1140957193)) (node (lf 103915460010125) (lf 128654940913716) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396716473473078771728) (lf 1103490769752735756) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 16040911023)) (node (node (lf 10671546515) (lf 8264961085922410414108) (lf 10671546515) (lf 10671546515)) (node (lf 1098977826827436180) (lf 8486466144289054965814) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709622509781) (lf 1103496269324222506) (lf 123709622509781) (lf 123709622509781)) (lf 2039929)) (node (node (lf 4228112411) (lf 837769590141796392) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 125358687682646) (lf 5033730115) (lf 5033730115)) (node (lf 8302034753247350751392) (lf 972854492306014220) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3211535))) (node (node (node (lf 1122439) (lf 3318163) (lf 1122439) (lf 1122439)) (node (lf 3288670247) (lf 9150422824656682041388) (lf 3288670247) (lf 3288670247)) (node (lf 42336231399437) (lf 1080989262411497562) (lf 42336231399437) (lf 42336231399437)) (node (lf 129207851638955) (lf 1071965570348154950) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 11879587985) (lf 1116992771199516683) (lf 11879587985) (lf 11879587985)) (node (lf 7449600047) (lf 8265105214304626065460) (lf 7449600047) (lf 7449600047)) (node (lf 8855446076609906966672) (lf 1103500665894404116) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 958563)) (node (node (lf 14563844233) (lf 136349911810076) (lf 14563844233) (lf 14563844233)) (node (lf 1107989974220161174) (lf 12482986042) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 104576584825608357357961242) (lf 134703462809670) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105589)) (node (node (lf 53328528777233) (lf 1026922976333217832) (lf 53328528777233) (lf 53328528777233)) (node (lf 46734412128261) (lf 128658162139236) (lf 46734412128261) (lf 46734412128261)) (node (lf 15504007363) (lf 936830093333495828) (lf 15504007363) (lf 15504007363)) (lf 3326235))) (node (node (node (lf 1155085) (lf 3359083) (lf 1155085) (lf 1155085)) (node (lf 102816082665643) (lf 8855355984270085161004) (lf 102816082665643) (lf 102816082665643)) (node (lf 8117504253868195217548) (lf 9150639029324633423974) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7315497005)) (node (node (lf 14161240211) (lf 774704900767809564) (lf 14161240211) (lf 14161240211)) (node (lf 97318457409680) (lf 8855491096656953032756) (lf 97318457409680) (lf 97318457409680)) (node (lf 102762974726248130400632900) (lf 1103473178908606496) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2023635)) (node (node (lf 837756402579759250) (lf 1053928081825939484) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 102816351084699) (lf 1026922976333479994) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101304989) (lf 6125057697579801018376) (lf 15101304989) (lf 15101304989)) (lf 16577716415)) (node (node (lf 6644080675) (lf 1008918473160097832) (lf 6644080675) (lf 6644080675)) (node (lf 125907840311429) (lf 9150548943038434689100) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307497681093) (lf 6494001596149522546714) (lf 130307497681093) (lf 130307497681093)) (lf 3326251))))) (node (node (node (node (node (lf 286725) (lf 3391797) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 1117004865827602472) (lf 15235063971) (lf 15235063971)) (node (lf 12027736546106338197510) (lf 8634085144969901506636) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1099008066820260004) (lf 891797395594592282) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 95118293082253) (lf 3162479) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816082649251) (lf 9150548925446248644652) (lf 102816082649251) (lf 102816082649251)) (node (lf 1695823) (lf 1103463281693196296) (lf 1695823) (lf 1695823)) (lf 16175177957)) (node (node (lf 46731190509573) (lf 918820090991149084) (lf 46731190509573) (lf 46731190509573)) (node (lf 131953275011216) (lf 7896044233139708969014) (lf 131953275011216) (lf 131953275011216)) (node (lf 121510330671253) (lf 1103496268653133856) (lf 121510330671253) (lf 121510330671253)) (lf 1108019663920054450)) (node (node (lf 1286173) (lf 9150593952646429409308) (lf 1286173) (lf 1286173)) (node (lf 855786745484361882) (lf 8486529196882861523002) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826911) (lf 792708308187611144) (lf 1826911) (lf 1826911)) (lf 140753462083774))) (node (node (node (lf 1335443) (lf 3227975) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 136347495645224) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564335813) (lf 8486511196778003169364) (lf 14564335813) (lf 14564335813)) (node (lf 135805189808295) (lf 7674638258362913259556) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187975) (lf 3408249) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 7822257255745224917044) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 1103463281961631756) (lf 16040714443) (lf 16040714443)) (lf 16175194343)) (node (node (lf 14295670933) (lf 7527082315773431414812) (lf 14295670933) (lf 14295670933)) (node (lf 3557187605) (lf 7822338321638029361206) (lf 3557187605) (lf 3557187605)) (node (lf 9076798002144061571270) (lf 1103475378334548006) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7986667575)) (node (node (lf 6936696433977169445004) (lf 1116987273641295912) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 34638576148527) (lf 136353133035596) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690018337) (lf 7674584201973245181964) (lf 53332690018337) (lf 53332690018337)) (lf 3178761))) (node (node (node (lf 10000375941) (lf 3473749) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 7822230229749414133804) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509478091) (lf 8486529212276024311894) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642281) (lf 891817186803892286) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5435957257) (lf 98965106622504) (lf 5435957257) (lf 5435957257)) (node (lf 8707709976289488437388) (lf 8412634130898297126964) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132506252353743) (lf 134699570495500) (lf 132506252353743) (lf 132506252353743)) (lf 13577312605488510992464)) (node (node (lf 118209782145171) (lf 8264979100320919928860) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309015) (lf 8412724203990356328502) (lf 4228309015) (lf 4228309015)) (node (lf 16711885015) (lf 1103500668712976446) (lf 16711885015) (lf 16711885015)) (lf 136905708437720)) (node (node (lf 10805829783) (lf 100061598367784) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 15033172058) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 693635713455046676) (lf 1859683) (lf 1859683)) (lf 3195157))) (node (node (node (lf 9740061023700435124228) (lf 3514795) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 2751766537) (lf 123156845821996) (lf 2751766537) (lf 2751766537)) (node (lf 100344827939109294114897932) (lf 8486529217773582450784) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1071985919098699946) (lf 999917871512141912) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1543675923) (lf 16643981323) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 1080962874132348980) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 1103472078725873686) (lf 14430150867) (lf 14430150867)) (lf 1007715)) (node (node (lf 118757323341960) (lf 8633995046589074866204) (lf 118757323341960) (lf 118757323341960)) (node (lf 8120623157) (lf 131953878499386) (lf 8120623157) (lf 8120623157)) (node (lf 6241869909) (lf 1103512764146368586) (lf 6241869909) (lf 6241869909)) (lf 2007261)) (node (node (lf 123705863954589) (lf 13690830888) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747289283) (lf 136354877866086) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876069) (lf 792716004769005590) (lf 1876069) (lf 1876069)) (lf 3244321)))) (node (node (node (node (lf 548875) (lf 3277113) (lf 548875) (lf 548875)) (node (lf 12013887651) (lf 1026937269984591912) (lf 12013887651) (lf 12013887651)) (node (lf 15503777987) (lf 8855464088253328293964) (lf 15503777987) (lf 15503777987)) (node (lf 1892455) (lf 855771897110446112) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093893) (lf 3408241) (lf 112710479093893) (lf 112710479093893)) (node (lf 837765199746654370) (lf 8634103141776224976940) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 7449747535) (lf 1103472077786349576) (lf 7449747535) (lf 7449747535)) (lf 15906676909)) (node (node (lf 10182981059645083369476) (lf 1008892084880736284) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3557187603) (lf 8855274924974350483510) (lf 3557187603) (lf 3557187603)) (node (lf 9003002017000365523092) (lf 1103512761327796256) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 958549)) (node (node (lf 15944730714125) (lf 9150620974244193681436) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124061) (lf 8634112156672061128762) (lf 4094124061) (lf 4094124061)) (node (lf 53332690001951) (lf 7969660049559096819724) (lf 53332690001951) (lf 53332690001951)) (lf 2105569))) (node (node (node (lf 1089541) (lf 3195211) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 1117015860944044072) (lf 99517413499013) (lf 99517413499013)) (node (lf 118761216065732) (lf 8634103163766457532500) (lf 118761216065732) (lf 118761216065732)) (node (lf 1108012517094375590) (lf 792724800862027814) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1302663) (lf 3506553) (lf 1302663) (lf 1302663)) (node (lf 90673421238059478307602444) (lf 112162266251316) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8781650092566125297862) (lf 1103472078054785036) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16175194287)) (node (node (lf 117110136283269) (lf 8412526031313100505116) (lf 117110136283269) (lf 117110136283269)) (node (lf 93091568025196665124454420) (lf 8633995060882726027318) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061472918) (lf 1103492970520854566) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16712130743)) (node (node (lf 8117414155484147122316) (lf 963869282075574312) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819325103) (lf 125358553464916) (lf 12819325103) (lf 12819325103)) (node (lf 12986944728738600517664) (lf 6494019602851450667020) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3293449))) (node (node (node (lf 13221666949) (lf 3424599) (lf 13221666949) (lf 13221666949)) (node (lf 819750800901554310) (lf 100067101294636) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1053955576194228418) (lf 8855491115348650704982) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 61030076604459) (lf 1071961172301643838) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 9731940489) (lf 123154362794024) (lf 9731940489) (lf 9731940489)) (node (lf 4228259887) (lf 954862083089530932) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353741) (lf 1103472078591655956) (lf 132506252353741) (lf 132506252353741)) (lf 132507191877809)) (node (node (lf 10134659209) (lf 117658213859356) (lf 10134659209) (lf 10134659209)) (node (lf 100617327796375) (lf 8855464076158700388406) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272277) (lf 1103496271069052996) (lf 15101272277) (lf 15101272277)) (lf 1007675)) (node (node (lf 12819095707) (lf 1053942375476805672) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 16643981402) (lf 14161633475) (lf 14161633475)) (node (lf 6913024067) (lf 7969714097152671875092) (lf 6913024067) (lf 6913024067)) (lf 3227927))) (node (node (node (lf 1188972292932182022) (lf 3457381) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 7046832169) (lf 131952938975276) (lf 7046832169) (lf 7046832169)) (node (lf 121509793849541) (lf 9150639026026098540640) (lf 121509793849541) (lf 121509793849541)) (lf 7315742797)) (node (node (lf 10403094675) (lf 1117009264881107028) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 8486529193584326639668) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 1103469879971020826) (lf 14430134419) (lf 14430134419)) (lf 679987)) (node (node (lf 50029725442067) (lf 8412670146501176623132) (lf 50029725442067) (lf 50029725442067)) (node (lf 1531963) (lf 8265096210403906191418) (lf 1531963) (lf 1531963)) (node (lf 6510321741) (lf 1103512764549021776) (lf 6510321741) (lf 6510321741)) (lf 1810621)) (node (node (lf 123705863938193) (lf 15033172008) (lf 123705863938193) (lf 123705863938193)) (node (lf 15369609413) (lf 954875277229064268) (lf 15369609413) (lf 15369609413)) (node (lf 59930430971973) (lf 936831192845123606) (lf 59930430971973) (lf 59930430971973)) (lf 3195173)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528357404707) (lf 1117009263874179112) (lf 55528357404707) (lf 55528357404707)) (node (lf 127008023044291) (lf 9150639015030982262860) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029808136231) (lf 891800694129475616) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 918820095555379332) (lf 3506545) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1053944579064422562) (lf 8855491092258906521644) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7449731143) (lf 1103489669972656136) (lf 7449731143) (lf 7449731143)) (lf 62129856929839)) (node (node (lf 99516339626131) (lf 1116978477548240924) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170915) (lf 117659958689846) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 1103489671851704356) (lf 48934106488855) (lf 48934106488855)) (lf 2007253)) (node (node (lf 51129505521677) (lf 11543085096) (lf 51129505521677) (lf 51129505521677)) (node (lf 12685107381) (lf 9150666026733141884986) (lf 12685107381) (lf 12685107381)) (node (lf 123710025162911) (lf 6272586616372495335436) (lf 123710025162911) (lf 123710025162911)) (lf 3162371))) (node (node (node (lf 4630585349) (lf 3490125) (lf 4630585349) (lf 4630585349)) (node (lf 810742502000967812) (lf 1117018059967332392) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 118761216065672) (lf 9150621005030519259220) (lf 118761216065672) (lf 118761216065672)) (node (lf 66527500755045) (lf 909820590197129258) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695903) (lf 3391869) (lf 1695903) (lf 1695903)) (node (lf 95119232770189) (lf 123157382692916) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716473473078771788) (lf 792710508485935116) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 16040943823)) (node (node (lf 10256777031044682629126) (lf 7527091322972686172188) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 103915996881045) (lf 8412670160794827784246) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426882133) (lf 1103512761730449446) (lf 66526426882133) (lf 66526426882133)) (lf 16577781975)) (node (node (lf 2214846487) (lf 1053941275965161512) (lf 2214846487) (lf 2214846487)) (node (lf 860289795624386718) (lf 136353669906516) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025179297) (lf 891789699013197836) (lf 123710025179297) (lf 123710025179297)) (lf 3244301))) (node (node (node (lf 188423) (lf 3473755) (lf 188423) (lf 188423)) (node (lf 2751782949) (lf 9150404810258172526636) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 1053965465221333082) (lf 1679437) (lf 1679437)) (node (lf 109412288167125515646877738) (lf 936857581124190278) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 10805715081) (lf 963869285364187188) (lf 10805715081) (lf 10805715081)) (node (lf 7449468971) (lf 8634031088580233429044) (lf 7449468971) (lf 7449468971)) (node (lf 15101206673) (lf 1103489670777962516) (lf 15101206673) (lf 15101206673)) (lf 9445818464107209818288)) (node (node (lf 14563860617) (lf 126454307012636) (lf 14563860617) (lf 14563860617)) (node (lf 135801968320663) (lf 112162668904506) (lf 135801968320663) (lf 135801968320663)) (node (lf 2040025) (lf 1103512763743715396) (lf 2040025) (lf 2040025)) (lf 892989)) (node (node (lf 14966841503) (lf 963872580610506792) (lf 14966841503) (lf 14966841503)) (node (lf 46734412128323) (lf 131956428636256) (lf 46734412128323) (lf 46734412128323)) (node (lf 15369789635) (lf 855765300040679444) (lf 15369789635) (lf 15369789635)) (lf 3162395))) (node (node (node (lf 221195) (lf 3424615) (lf 221195) (lf 221195)) (node (lf 58827831877675) (lf 8265060173910305767468) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724033677) (lf 8855491123045232099428) (lf 114912724033677) (lf 114912724033677)) (lf 7584194605)) (node (node (lf 12013723795) (lf 1053968765702455398) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914795126800) (lf 8634112153373526245428) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 46734814781461) (lf 1103500666297057306) (lf 46734814781461) (lf 46734814781461)) (lf 2007251)) (node (node (lf 102815008792731) (lf 9150539909450900865052) (lf 102815008792731) (lf 102815008792731)) (node (lf 94905178115550791936065562) (lf 8634040099078023069754) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241755165) (lf 1103512765085892696) (lf 6241755165) (lf 6241755165)) (lf 17248805055)) (node (node (lf 2617548835) (lf 16107044904) (lf 2617548835) (lf 2617548835)) (node (lf 15369543813) (lf 9150539935839179931724) (lf 15369543813) (lf 15369543813)) (node (lf 107598678076773038304280612) (lf 6125039693076896153626) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162411)))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (node (lf 55528088969221) (lf 1080981565829988392) (lf 55528088969221) (lf 55528088969221)) (node (lf 13356277897) (lf 9150548947436481200212) (lf 13356277897) (lf 13356277897)) (node (lf 131407143526567) (lf 6494001601647080685604) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 253969) (lf 3473779) (lf 253969) (lf 253969)) (node (lf 26941055131661) (lf 7822239241346715402292) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 1103500665089097736) (lf 14966989007) (lf 14966989007)) (lf 132507192090855)) (node (node (lf 12147990677) (lf 774704903854850076) (lf 12147990677) (lf 12147990677)) (node (lf 12282388627) (lf 126456051843126) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881943) (lf 1103500666968145956) (lf 122610110881943) (lf 122610110881943)) (lf 8121147479)) (node (node (lf 88521223397517) (lf 1008900880973791272) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685058205) (lf 123158993305676) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 6125039685380314759180) (lf 14967038111) (lf 14967038111)) (lf 3260675))) (node (node (node (lf 4630814725) (lf 3342673) (lf 4630814725) (lf 4630814725)) (node (lf 1026919682631049348) (lf 1117021358502264872) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 58829979639883) (lf 1117010363385856086) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500754985) (lf 891809490222497840) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 2214731789) (lf 3506557) (lf 2214731789) (lf 2214731789)) (node (lf 130303739076749) (lf 131953475846196) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448525) (lf 1103492968776024076) (lf 14027448525) (lf 14027448525)) (lf 8855513644349823500462)) (node (node (lf 12282159251) (lf 8412535038512355262492) (lf 12282159251) (lf 12282159251)) (node (lf 9002857884217955877012) (lf 9150548930943806783542) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384981) (lf 1103500667370799146) (lf 14564384981) (lf 14564384981)) (lf 8121032793)) (node (node (lf 6375596059) (lf 12214255656) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 126458199326806) (lf 5033746499) (lf 5033746499)) (node (lf 9445746397716005191840) (lf 675621314945531924) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3244303))) (node (node (node (lf 1237127) (lf 3342687) (lf 1237127) (lf 1237127)) (node (lf 2751782921) (lf 112161729380396) (lf 2751782921) (lf 2751782921)) (node (lf 44535388872717) (lf 1117018059967332442) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071986469458690250) (lf 936859780147445834) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14027071633) (lf 1116994970222804999) (lf 14027071633) (lf 14027071633)) (node (lf 11879702699) (lf 9150548929844295155764) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 1103503964429336596) (lf 1728595) (lf 1728595)) (lf 958547)) (node (node (lf 14563942537) (lf 7822338307344378200092) (lf 14563942537) (lf 14563942537)) (node (lf 1107986125593821334) (lf 123157785346106) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 104576584825608357357895706) (lf 1103512763877933126) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105581)) (node (node (lf 1297054836638056464) (lf 1035930175722176552) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 11953940561512599404548) (lf 131956697071716) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15504007331) (lf 972858890352525332) (lf 15504007331) (lf 15504007331)) (lf 3490077))) (node (node (node (lf 42334217805837) (lf 3391851) (lf 42334217805837) (lf 42334217805837)) (node (lf 129204361732267) (lf 9150503889449974857772) (lf 129204361732267) (lf 129204361732267)) (node (lf 8707800064226900869260) (lf 9150666050922397696102) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16175177963)) (node (node (lf 7748434236364146507923) (lf 810733698323644444) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131953275027628) (lf 9150639001836842729524) (lf 131953275027628) (lf 131953275027628)) (node (lf 102762974726248130400632852) (lf 1103475377931894816) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2023603)) (node (node (lf 86871888846994) (lf 8412724189696705167388) (lf 86871888846994) (lf 86871888846994)) (node (lf 855787295844221098) (lf 1053944574500356154) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14832804045) (lf 6272631650169745866760) (lf 14832804045) (lf 14832804045)) (lf 16040845503)) (node (node (lf 2886000675) (lf 1026932871938015272) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 1008918473160212556) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307497681061) (lf 6494019610548032061466) (lf 130307497681061) (lf 130307497681061)) (lf 3375405))))) (node (node (node (node (node (lf 548869) (lf 3424565) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 963886874261880872) (lf 11476983971) (lf 11476983971)) (node (lf 12027736550504854511622) (lf 8855446073854818779212) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1099004218327990436) (lf 936833391868379162) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 112710479126669) (lf 3285391) (lf 112710479126669) (lf 112710479126669)) (node (lf 129204361715875) (lf 1116987273641672748) (lf 129204361715875) (lf 129204361715875)) (node (lf 5436465227) (lf 1103464381204840456) (lf 5436465227) (lf 5436465227)) (lf 16175177933)) (node (node (lf 46732801187861) (lf 954848888546983964) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 837769592289312822) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 1103500666699710496) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2007157)) (node (node (lf 18143888236565) (lf 8486529180390187106332) (lf 18143888236565) (lf 18143888236565)) (node (lf 1548349) (lf 8634103149472806371386) (lf 1548349) (lf 1548349)) (node (lf 53332690034775) (lf 972852293282758664) (lf 53332690034775) (lf 53332690034775)) (lf 135255903944894))) (node (node (node (lf 1597587) (lf 3260743) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 1026943867054456872) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027366537) (lf 8855446078252865290324) (lf 14027366537) (lf 14027366537)) (node (lf 1108016365720846534) (lf 7969786163542802956324) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1302673) (lf 3424633) (lf 1302673) (lf 1302673)) (node (lf 33538393350157) (lf 837768492777685044) (lf 33538393350157) (lf 33538393350157)) (node (lf 14966972615) (lf 1103464381473275916) (lf 14966972615) (lf 14966972615)) (lf 132507192058063)) (node (node (lf 99516339626117) (lf 7822230220953321111580) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074917) (lf 918834385582129206) (lf 4094074917) (lf 4094074917)) (node (lf 8191327264458147414166) (lf 792724801734443046) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2040055)) (node (node (lf 8117288054694580748428) (lf 12080021544) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11732412989545260630046) (lf 117661971955796) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332689952801) (lf 738667311682322444) (lf 53332689952801) (lf 53332689952801)) (lf 3211529))) (node (node (node (lf 11074117765) (lf 3490133) (lf 11074117765) (lf 11074117765)) (node (lf 100617059360931) (lf 8633886968994110799916) (lf 100617059360931) (lf 100617059360931)) (node (lf 129206375243971) (lf 8855464093750886432854) (lf 129206375243971) (lf 129206375243971)) (node (lf 13282196226605860044900) (lf 909831585313407038) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 3288604689) (lf 1105960) (lf 3288604689) (lf 3288604689)) (node (lf 1433647) (lf 8633995059783214399540) (lf 1433647) (lf 1433647)) (node (lf 15101206733) (lf 1103512759985618956) (lf 15101206733) (lf 15101206733)) (lf 13577312605488510992432)) (node (node (lf 118209782210711) (lf 9150422815860589019164) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638307581975) (lf 9150593966940080570422) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777879) (lf 134702925938750) (lf 1777879) (lf 1777879)) (lf 140754200461528)) (node (node (lf 12819112095) (lf 1008906378532012072) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 15301640282) (lf 13624729795) (lf 13624729795)) (node (lf 6913040483) (lf 6125039689778361270292) (lf 6913040483) (lf 6913040483)) (lf 3277077))) (node (node (node (lf 1188959098322862084) (lf 3375461) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7046766629) (lf 125355869110316) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082885) (lf 8855464099248444571744) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 1071975465952804952) (lf 1941613) (lf 1941613))) (node (node (lf 1812111379) (lf 963886877550231636) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 8486511179185817124916) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 1103489670912180246) (lf 14295916739) (lf 14295916739)) (lf 1007699)) (node (node (lf 118757994446984) (lf 9150503880653881835548) (lf 118757994446984) (lf 118757994446984)) (node (lf 8120623145) (lf 136351925076026) (lf 8120623145) (lf 8120623145)) (node (lf 6241869901) (lf 1103500669920936016) (lf 6241869901) (lf 6241869901)) (lf 2007229)) (node (node (lf 15100813471) (lf 14227767336) (lf 15100813471) (lf 15100813471)) (node (lf 125907840311491) (lf 131957099724906) (lf 125907840311491) (lf 125907840311491)) (node (lf 59930430972003) (lf 855766399552307222) (lf 59930430972003) (lf 59930430972003)) (lf 3277089)))) (node (node (node (node (lf 286739) (lf 3359035) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 1035944469373550632) (lf 15235113123) (lf 15235113123)) (node (lf 14430101703) (lf 9150611993433217990732) (lf 14430101703) (lf 14430101703)) (node (lf 61029942616135) (lf 7674728328156437577760) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112711552835717) (lf 3441009) (lf 112711552835717) (lf 112711552835717)) (node (lf 1053937981860438178) (lf 8855464070661142249516) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 5302214727) (lf 1103473177297993736) (lf 5302214727) (lf 5302214727)) (lf 15906480301)) (node (node (lf 10537312403) (lf 1026906483658653724) (lf 10537312403) (lf 10537312403)) (node (lf 3959873587) (lf 9150422830154240180278) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834291348) (lf 1103473179177041956) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 958517)) (node (node (lf 33537051025429) (lf 9150666010240467468316) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094074925) (lf 9150620990736868098106) (lf 4094074925) (lf 4094074925)) (node (lf 105784551419033653416149022) (lf 5682272791614206427148) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 17249018097))) (node (node (node (lf 872488965) (lf 3293515) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 1035953265466703912) (lf 125906229502117) (lf 125906229502117)) (node (lf 972891882010476680) (lf 8855464092651374805076) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1108016365720617126) (lf 972868785957175334) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1433735) (lf 3187075) (lf 1433735) (lf 1433735)) (node (lf 97318390292645) (lf 116560312827956) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 1103473177566429196) (lf 1712209) (lf 1712209)) (lf 16040943847)) (node (node (lf 7822230220957683957892) (lf 8633886960198017777692) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103915996995749) (lf 8855355989767643299894) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798001593970114710) (lf 1103496269055787046) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023655)) (node (node (lf 8117414157133615890572) (lf 1008905279020367912) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819325087) (lf 126458065109076) (lf 12819325087) (lf 12819325087)) (node (lf 12986944728738600452128) (lf 765688909446594572) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3326217))) (node (node (node (lf 13221798021) (lf 3359067) (lf 13221798021) (lf 13221798021)) (node (lf 1035923583015338118) (lf 7527091331768779194412) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128656686547147) (lf 9150639020528540401750) (lf 128656686547147) (lf 128656686547147)) (node (lf 109412288176133265261609034) (lf 8191291225207982391364) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 10805715085) (lf 126452897726504) (lf 10805715085) (lf 10805715085)) (node (lf 7449485359) (lf 8265096207105371308084) (lf 7449485359) (lf 7449485359)) (node (lf 123709085556881) (lf 1103473178103300116) (lf 123709085556881) (lf 123709085556881)) (lf 1153054011731837136)) (node (node (lf 14563860629) (lf 10469720092) (lf 14563860629) (lf 14563860629)) (node (lf 105015642742935) (lf 9150620988537844842550) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777877) (lf 1103500669115629636) (lf 1777877) (lf 1777877)) (lf 1007725)) (node (node (lf 14966579355) (lf 1116992771199516712) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 125359358771296) (lf 15235375299) (lf 15235375299)) (node (lf 6913024035) (lf 8191075026037589147668) (lf 6913024035) (lf 6913024035)) (lf 3277079))) (node (node (node (lf 1122437) (lf 3506533) (lf 1122437) (lf 1122437)) (node (lf 7046766601) (lf 136350985551916) (lf 7046766601) (lf 7046766601)) (node (lf 130305886871749) (lf 9150666047623862812768) (lf 130305886871749) (lf 130305886871749)) (lf 7315742765)) (node (node (lf 12013707411) (lf 1008923973335646294) (lf 12013707411) (lf 12013707411)) (node (lf 16040583343) (lf 8634103146174271488052) (lf 16040583343) (lf 16040583343)) (node (lf 963886882651390098) (lf 1103472078994309146) (lf 963886882651390098) (lf 963886882651390098)) (lf 111830139851395718072385586)) (node (node (lf 50031738724379) (lf 8486457122796149047324) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576050203) (lf 8634031091878768312378) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321693) (lf 1103503968992739416) (lf 6510321693) (lf 6510321693)) (lf 1153055660864929980)) (node (node (lf 15100813457) (lf 15301640232) (lf 15100813457) (lf 15100813457)) (node (lf 13758931077) (lf 8265096220299510841420) (lf 13758931077) (lf 13758931077)) (node (lf 57731139018789) (lf 972859989864153110) (lf 57731139018789) (lf 57731139018789)) (lf 3260709)))) (node (node (node (node (lf 1106053) (lf 3277119) (lf 1106053) (lf 1106053)) (node (lf 29140078370853) (lf 1008923970718318632) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466157489704943750) (lf 9150666036628746534988) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798886) (lf 936836690403262496) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 918828891648401540) (lf 3359091) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1417261) (lf 9150638997438796218412) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 1103490769484300296) (lf 7449862223) (lf 7449862223)) (lf 110620845065368920025317422)) (node (node (lf 117108525670547) (lf 6641602571436743295004) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170899) (lf 12214550582) (lf 12148170899) (lf 12148170899)) (node (lf 52232641372183) (lf 1103490771363348516) (lf 52232641372183) (lf 52232641372183)) (lf 2007221)) (node (node (lf 85837127663781805736280084) (lf 918828887084204072) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107373) (lf 116561923440716) (lf 12685107373) (lf 12685107373)) (node (lf 15101321423) (lf 7010456379322219577356) (lf 15101321423) (lf 15101321423)) (lf 3187075))) (node (node (node (lf 1409392645) (lf 3178833) (lf 1409392645) (lf 1409392645)) (node (lf 1026919682631049378) (lf 1080990361923141672) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 118761216049288) (lf 8855491114249139077204) (lf 118761216049288) (lf 118761216049288)) (node (lf 57731273498665) (lf 936842187961401386) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1695919) (lf 3416479) (lf 1695919) (lf 1695919)) (node (lf 130303739125925) (lf 125356405981236) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396644407632502292496) (lf 1103486371706159116) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 16040943791)) (node (node (lf 10256777044238822162438) (lf 7822239228152575868956) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1098981675319574692) (lf 9150539923744552026166) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 66526963769431) (lf 1103489672254357546) (lf 66526963769431) (lf 66526963769431)) (lf 16577781943)) (node (node (lf 4228128799) (lf 1080962874132037672) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 14362034262) (lf 1597507) (lf 1597507)) (node (lf 123710025113761) (lf 7969903243938975268876) (lf 123710025113761) (lf 123710025113761)) (lf 3260685))) (node (node (node (lf 319495) (lf 3490139) (lf 319495) (lf 319495)) (node (lf 22542605918217) (lf 102266124582956) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 1117015860944044122) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411962027) (lf 972886378143219782) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 11879456905) (lf 12214919222) (lf 11879456905) (lf 11879456905)) (node (lf 4228243495) (lf 8855392017465150701620) (lf 4228243495) (lf 4228243495)) (node (lf 16174948497) (lf 1103492969312894996) (lf 16174948497) (lf 16174948497)) (lf 1153054011731607728)) (node (node (lf 10805747849) (lf 128653330300956) (lf 10805747849) (lf 10805747849)) (node (lf 855784546461073558) (lf 116560715481146) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 52232909840411) (lf 1103496271203270726) (lf 52232909840411) (lf 52232909840411)) (lf 761917)) (node (node (lf 8191210140627843104918) (lf 102260621656104) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55530505150531) (lf 136354475212896) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369789603) (lf 891794097059708948) (lf 15369789603) (lf 15369789603)) (lf 3195163))) (node (node (node (lf 352267) (lf 3457383) (lf 352267) (lf 352267)) (node (lf 90067113590792198824411146) (lf 8412634126500250615852) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301325) (lf 9150639028225121796196) (lf 121510062301325) (lf 121510062301325)) (lf 7315693645)) (node (node (lf 14161207443) (lf 1117019160485757030) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 8855473082258443518004) (lf 132503030849709) (lf 132503030849709)) (node (lf 48933972254741) (lf 134700510019610) (lf 48933972254741) (lf 48933972254741)) (lf 2007219)) (node (node (lf 102814874558611) (lf 8412679153700431380508) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911276715) (lf 9150548933142830039098) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305045) (lf 134705073422430) (lf 15101305045) (lf 15101305045)) (lf 16577847519)) (node (node (lf 2885984291) (lf 16643981352) (lf 2885984291) (lf 2885984291)) (node (lf 125908377247941) (lf 8265105227498765598796) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076771388835266596) (lf 7305631313796454940698) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195179)))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 1117010363385823272) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564335815) (lf 1008922871206723668) (lf 14564335815) (lf 14564335815)) (node (lf 127008828350631) (lf 747687705076613156) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385041) (lf 3506547) (lf 385041) (lf 385041)) (node (lf 33538124898341) (lf 7896026217641687826484) (lf 33538124898341) (lf 33538124898341)) (node (lf 16040730831) (lf 1103503963624030216) (lf 16040730831) (lf 16040730831)) (lf 16175194347)) (node (node (lf 14295474325) (lf 8412490002516081475612) (lf 14295474325) (lf 14295474325)) (node (lf 12550824099) (lf 128655075131446) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631495) (lf 1103503965503078436) (lf 122609976631495) (lf 122609976631495)) (lf 8121147447)) (node (node (lf 86322065875085) (lf 1026915279751708712) (lf 86322065875085) (lf 86322065875085)) (node (lf 12684992669) (lf 125358016593996) (lf 12684992669) (lf 12684992669)) (node (lf 1008928926440472734) (lf 7305631306099873546252) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 3375445) (lf 9463472261) (lf 9463472261)) (node (lf 56628540153895) (lf 1117024657037197352) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979607107) (lf 8412724221582542372950) (lf 58829979607107) (lf 58829979607107)) (node (lf 66528037642341) (lf 909823888732012592) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5435957261) (lf 3539325) (lf 5435957261) (lf 5435957261)) (node (lf 8707709976289488486564) (lf 136351522422836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132505178595533) (lf 1103496267310956556) (lf 132505178595533) (lf 132505178595533)) (lf 1974385)) (node (node (lf 12282224791) (lf 9150404801462079504412) (lf 12282224791) (lf 12282224791)) (node (lf 1098981675319459988) (lf 1008906378532306998) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14564384981) (lf 1103500667773452336) (lf 14564384981) (lf 14564384981)) (lf 13872496543863466164312)) (node (node (lf 4228112407) (lf 918834384642424872) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 128657222615126) (lf 13356277955) (lf 13356277955)) (node (lf 9445746397716005126304) (lf 6125012668180596998164) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3260687))) (node (node (node (lf 1368199) (lf 3408225) (lf 1368199) (lf 1368199)) (node (lf 7046766631) (lf 116559775957036) (lf 7046766631) (lf 7046766631)) (node (lf 100344827939109294114947140) (lf 1117019159478976602) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1071986469458690218) (lf 972888577166475338) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14027202705) (lf 15435874315) (lf 14027202705) (lf 14027202705)) (node (lf 11879702695) (lf 1008905279020679220) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 1103512760522489876) (lf 5839167571) (lf 5839167571)) (lf 1007735)) (node (node (lf 87970997764232) (lf 918820091930968092) (lf 87970997764232) (lf 87970997764232)) (node (lf 1107989974220062870) (lf 125356808634426) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 104576584816600607743361050) (lf 1103496271471706186) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 2105565)) (node (node (lf 10625756950164884652048) (lf 1053944574500093992) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13758931139) (lf 136354743648356) (lf 13758931139) (lf 13758931139)) (node (lf 15772442819) (lf 693636812966674454) (lf 15772442819) (lf 15772442819)) (lf 3522845))) (node (node (node (lf 80999653353768227677749252) (lf 3441003) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102815948431523) (lf 8634031084182186917932) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854109071898132620) (lf 9150666053121420951658) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 15906726117)) (node (node (lf 1220629) (lf 819740897712603164) (lf 1220629) (lf 1220629)) (node (lf 1080961229026328720) (lf 9150666023434607001652) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 102762974726246480931749908) (lf 1103489671583268896) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1859795)) (node (node (lf 102265185861787) (lf 8486511165991677591580) (lf 102265185861787) (lf 102265185861787)) (node (lf 855787295844221082) (lf 1116994970223067194) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832803997) (lf 738665112659066888) (lf 14832803997) (lf 14832803997)) (lf 140753999085790)) (node (node (lf 11208532131) (lf 1035940071326973992) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 1035940071327088716) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 125909316706469) (lf 7453250302382673575962) (lf 125909316706469) (lf 125909316706469)) (lf 3457325))))) (node (node (node (node (node (lf 286727) (lf 3473717) (lf 286727) (lf 286727)) (node (lf 12013854883) (lf 116554273030184) (lf 12013854883) (lf 12013854883)) (node (lf 13893165251) (lf 9150593979034708475980) (lf 13893165251) (lf 13893165251)) (node (lf 9003074083391570215076) (lf 972862188887408666) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112711552868493) (lf 3309935) (lf 112711552868493) (lf 112711552868493)) (node (lf 129205167055019) (lf 8634085127377715462188) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436465223) (lf 1103466580228128776) (lf 5436465223) (lf 5436465223)) (lf 16175177901)) (node (node (lf 46732801122309) (lf 963856087935942684) (lf 46732801122309) (lf 46732801122309)) (node (lf 3691421747) (lf 8264979114614571089974) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406036) (lf 1103503965234642976) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 991349)) (node (node (lf 18143888236557) (lf 8855464061865049227292) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094124085) (lf 8855464078357723643962) (lf 4094124085) (lf 4094124085)) (node (lf 53332690034767) (lf 6124985642184786214924) (lf 53332690034767) (lf 53332690034767)) (lf 2105593))) (node (node (node (lf 1597603) (lf 3293511) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 1035951066443415592) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564237449) (lf 9150593983432754987092) (lf 14564237449) (lf 14564237449)) (node (lf 1108016365720846502) (lf 792723701350400036) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1433745) (lf 3449251) (lf 1433745) (lf 1433745)) (node (lf 90673421238059478307651620) (lf 8412553066105004310580) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040714439) (lf 1103466580496564236) (lf 16040714439) (lf 16040714439)) (lf 132507192058031)) (node (node (lf 117108525670533) (lf 810733700873879580) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094074901) (lf 8265060179407863906358) (lf 4094074901) (lf 4094074901)) (node (lf 9076798002144061571222) (lf 1103489671985922086) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16712130791)) (node (node (lf 8117414157133615939732) (lf 918833285130780712) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105015911309471) (lf 14227816532) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332287299617) (lf 6272640659568023879692) (lf 53332287299617) (lf 53332287299617)) (lf 3227913))) (node (node (node (lf 13221601413) (lf 3539285) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298467) (lf 8855247897879028072492) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206509461699) (lf 9150611998930776129622) (lf 129206509461699) (lf 129206509461699)) (node (lf 1925227) (lf 936853183077679166) (lf 1925227) (lf 1925227))) (node (node (lf 5436088337) (lf 116557292929064) (lf 5436088337) (lf 5436088337)) (node (lf 3288719403) (lf 8855355988668131672116) (lf 3288719403) (lf 3288719403)) (node (lf 16174948557) (lf 1103466581033435156) (lf 16174948557) (lf 16174948557)) (lf 13577312605488510795824)) (node (node (lf 7896026205551422750854) (lf 112160655638556) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642841255) (lf 8486529194683838267446) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885015) (lf 1103490773510832196) (lf 16711885015) (lf 16711885015)) (lf 1007723)) (node (node (lf 14966595743) (lf 1026920777309929512) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 15704342618) (lf 14161600707) (lf 14161600707)) (node (lf 7181475939) (lf 7305631310497920057364) (lf 7181475939) (lf 7181475939)) (lf 3162391))) (node (node (node (lf 9740061023700435124228) (lf 3391845) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727112224777) (lf 126455380754476) (lf 57727112224777) (lf 57727112224777)) (node (lf 121510062301387) (lf 9150612004428334268512) (lf 121510062301387) (lf 121510062301387)) (lf 7584194667)) (node (node (lf 1812127763) (lf 1008922873824018516) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 8634085131775761973300) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 1103496267982045206) (lf 14295916691) (lf 14295916691)) (lf 811091)) (node (node (lf 118757994430600) (lf 954848888949997596) (lf 118757994430600) (lf 118757994430600)) (node (lf 8120606761) (lf 9150503897146556252218) (lf 8120606761) (lf 8120606761)) (node (lf 6241869853) (lf 1103503968455868496) (lf 6241869853) (lf 6241869853)) (lf 1941725)) (node (node (lf 10805813393) (lf 14362001448) (lf 10805813393) (lf 10805813393)) (node (lf 125908377182403) (lf 136355146301546) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731139264581) (lf 891795196571336726) (lf 57731139264581) (lf 57731139264581)) (lf 3326241)))) (node (node (node (node (lf 548883) (lf 3440955) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 1053958868151468072) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503843527) (lf 9150621000632472748108) (lf 15503843527) (lf 15503843527)) (node (lf 61029942616103) (lf 7969876233336327274528) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112711552966797) (lf 3457393) (lf 112711552966797) (lf 112711552966797)) (node (lf 1053944579064430763) (lf 9150611975841031946284) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 7449731147) (lf 1103475376321282056) (lf 7449731147) (lf 7449731147)) (lf 1957999)) (node (node (lf 12147925139) (lf 1035913683047612444) (lf 12147925139) (lf 12147925139)) (node (lf 12282405043) (lf 112162400469046) (lf 12282405043) (lf 12282405043)) (node (lf 52232775721031) (lf 1103475378200330276) (lf 52232775721031) (lf 52232775721031)) (lf 2040053)) (node (node (lf 18143888187405) (lf 810742494416699432) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094074909) (lf 8855491099955487916090) (lf 4094074909) (lf 4094074909)) (node (lf 123710025162959) (lf 675616916899020812) (lf 123710025162959) (lf 123710025162959)) (lf 17249018081))) (node (node (node (lf 1409359877) (lf 3391821) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565637) (lf 1053967664244621352) (lf 125905692565637) (lf 125905692565637)) (node (lf 114362498449544) (lf 9150611997831264501844) (lf 114362498449544) (lf 114362498449544)) (node (lf 9076870067985174806694) (lf 792726999885283370) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695879) (lf 3219847) (lf 1695879) (lf 1695879)) (node (lf 97318390292621) (lf 117659824472116) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192781) (lf 1103475376589717516) (lf 62128917192781) (lf 62128917192781)) (lf 131407411994831)) (node (node (lf 1237015) (lf 6863008536317934354460) (lf 1237015) (lf 1237015)) (node (lf 103915996995733) (lf 9150503894947532996662) (lf 103915996995733) (lf 103915996995733)) (node (lf 1777753) (lf 1103500667102363686) (lf 1777753) (lf 1777753)) (lf 2023639)) (node (node (lf 1302559) (lf 1026919677798285352) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 128657088397396) (lf 12819292335) (lf 12819292335)) (node (lf 12986944727638820388896) (lf 792710507210866700) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3178765))) (node (node (node (lf 7231862348606289805445) (lf 3391835) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035927981061849222) (lf 8412535047308448284716) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128656552321218) (lf 9150666042126304673878) (lf 128656552321218) (lf 128656552321218)) (node (lf 109412288176133265261609002) (lf 8191327254005001420868) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 11879456909) (lf 12080021511) (lf 11879456909) (lf 11879456909)) (node (lf 3154468903) (lf 8412670159695316156468) (lf 3154468903) (lf 3154468903)) (node (lf 132505178579089) (lf 1103475377126588436) (lf 132505178579089) (lf 132505178579089)) (lf 1153054011731837104)) (node (node (lf 10805764233) (lf 123155772080156) (lf 10805764233) (lf 10805764233)) (node (lf 135802505322663) (lf 9150639002936354357302) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843417) (lf 1103503967650562116) (lf 1843417) (lf 1843417)) (lf 1007709)) (node (node (lf 12819095703) (lf 12482723880) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 126458870415456) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504023779) (lf 765693307493105684) (lf 15504023779) (lf 15504023779)) (lf 3293463))) (node (node (node (lf 1187977) (lf 3359079) (lf 1187977) (lf 1187977)) (node (lf 1400875) (lf 7822338316140471222316) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 8855473108646722584676) (lf 112713566560397) (lf 112713566560397)) (lf 7584194661)) (node (node (lf 14161191059) (lf 1026938371845161046) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 8855464075059188760628) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 1103489671180615706) (lf 1744981) (lf 1744981)) (lf 2023669)) (node (node (lf 85231410240267290920763402) (lf 8634031075386093895708) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 94905178124558541550665770) (lf 9150539925943575281722) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241820749) (lf 134704670769240) (lf 6241820749) (lf 6241820749)) (lf 17249001663)) (node (node (lf 1008894837821505680) (lf 15435874344) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15369674949) (lf 8634031101774372962380) (lf 15369674949) (lf 15369674949)) (node (lf 59930162274341) (lf 999881587628425238) (lf 59930162274341) (lf 59930162274341)) (lf 3162407)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 1026938369496236072) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027382981) (lf 8412679184486756958292) (lf 14027382981) (lf 14027382981)) (node (lf 108203214755541699262988326) (lf 972865487422292000) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 918828892453732493) (lf 3391859) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 26941055131685) (lf 9150666019036560490540) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 1103492968507588616) (lf 14027448523) (lf 14027448523)) (lf 13503521126143666798638)) (node (node (lf 117110136283283) (lf 94568469331996) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550856883) (lf 123157516910646) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151126) (lf 1103492970386636836) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2023543)) (node (node (lf 85837127663781805736230924) (lf 954857684640038952) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685107357) (lf 117661435084876) (lf 12685107357) (lf 12685107357)) (node (lf 15101321375) (lf 7305604284502109274124) (lf 15101321375) (lf 15101321375)) (lf 3195139))) (node (node (node (lf 4630618117) (lf 3211601) (lf 4630618117) (lf 4630618117)) (node (lf 1026915284114751620) (lf 1117019159478976552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 9150639019429028773972) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 972870984980430890) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 927837191354318982) (lf 3441021) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318390243469) (lf 126455917625396) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716465226540220432) (lf 1103489670241091596) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 16040911055)) (node (node (lf 10256777044239291965446) (lf 819740900128636956) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1098981675319574676) (lf 8412679167994082541622) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 66526963769429) (lf 1103492970789290026) (lf 66526963769429) (lf 66526963769429)) (lf 16577650871)) (node (node (lf 2080595991) (lf 1116991671687872552) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 123159664394326) (lf 4765294659) (lf 4765294659)) (node (lf 9445746397716005191888) (lf 936825695286984716) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3162383))) (node (node (node (lf 581639) (lf 3539291) (lf 581639) (lf 581639)) (node (lf 57727112241189) (lf 837764094731173932) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388921869) (lf 1035953265466703962) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411765419) (lf 999907975907491910) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14026940553) (lf 1116992771199516679) (lf 14026940553) (lf 14026940553)) (node (lf 7449468967) (lf 9150539922645040398388) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353681) (lf 1103496267847827476) (lf 132506252353681) (lf 132506252353681)) (lf 1153054011597390000)) (node (node (lf 14563942549) (lf 131951865233436) (lf 14563942549) (lf 14563942549)) (node (lf 1107989974220161190) (lf 117660227125306) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 104576584825608357357961290) (lf 1103500669249847366) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 14020074998952721350716)) (node (node (lf 1318945) (lf 1008908577555300392) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 126459138850916) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772475619) (lf 8191291198819703324692) (lf 15772475619) (lf 15772475619)) (lf 3244315))) (node (node (node (lf 614411) (lf 3309929) (lf 614411) (lf 614411)) (node (lf 90068884478223274941366282) (lf 8633995055385167888428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898132676) (lf 9150666049822886068324) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7315693613)) (node (node (lf 12013756563) (lf 1117024658043895920) (lf 12013756563) (lf 12013756563)) (node (lf 132503030833297) (lf 9150620987438333214772) (lf 132503030833297) (lf 132503030833297)) (node (lf 51132995510293) (lf 1103472079396962336) (lf 51132995510293) (lf 51132995510293)) (lf 2023651)) (node (node (lf 102815008776339) (lf 9150548916650155622428) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911211163) (lf 1008908577555562554) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305037) (lf 134706147213416) (lf 15101305037) (lf 15101305037)) (lf 16577847487)) (node (node (lf 3422855203) (lf 954875276826345512) (lf 3422855203) (lf 3422855203)) (node (lf 117111747289221) (lf 8486466156383682871372) (lf 117111747289221) (lf 117111747289221)) (node (lf 107598678076773038304034852) (lf 7969714100451206758426) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3244331)))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 1335431) (lf 1335431)) (node (lf 55528357404677) (lf 123151745499176) (lf 55528357404677) (lf 55528357404677)) (node (lf 14027382921) (lf 1117009263874228308) (lf 14027382921) (lf 14027382921)) (node (lf 135805726941351) (lf 7674611236765148987428) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647185) (lf 3252619) (lf 647185) (lf 647185)) (node (lf 24741897609229) (lf 8633895980591412068404) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 134699302060040) (lf 13893198023) (lf 13893198023)) (lf 132507192090831)) (node (node (lf 12147925125) (lf 9150359765465805717532) (lf 12147925125) (lf 12147925125)) (node (lf 12550824083) (lf 131953610063926) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631447) (lf 134701181108260) (lf 122609976631447) (lf 122609976631447)) (lf 7986798679)) (node (node (lf 88521223348365) (lf 1035922479140667432) (lf 88521223348365) (lf 88521223348365)) (node (lf 851282596235411612) (lf 128656551526476) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 1843297) (lf 7969714092754625363980) (lf 1843297) (lf 1843297)) (lf 3482023))) (node (node (node (lf 10000343173) (lf 3391829) (lf 10000343173) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 98967589650476) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291179273090748661770) (lf 8855446079352376918102) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454227497) (lf 936845486496284720) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 2214731785) (lf 3383707) (lf 2214731785) (lf 2214731785)) (node (lf 8707709976289488486540) (lf 918833286070501428) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101206735) (lf 1103500665357533196) (lf 15101206735) (lf 15101206735)) (lf 62129856716849)) (node (node (lf 14429708439) (lf 102265050841116) (lf 14429708439) (lf 14429708439)) (node (lf 1499191) (lf 1026920777310224438) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 1103489673596534846) (lf 15101272279) (lf 15101272279)) (lf 1153058410315284696)) (node (node (lf 6375596055) (lf 954863182198259752) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 131955757547606) (lf 13624713411) (lf 13624713411)) (node (lf 9445746397715736690848) (lf 7305604288900155785236) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3293455))) (node (node (node (lf 1630343) (lf 3440993) (lf 1630343) (lf 1630343)) (node (lf 57727112241161) (lf 117659287601196) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114947084) (lf 1117021358502264922) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1071986469458493610) (lf 972891875701358672) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7674638256168252833928) (lf 16643981319) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819243183) (lf 1026919677798596660) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 1103466581167652886) (lf 6107603027) (lf 6107603027)) (lf 974947)) (node (node (lf 972865490509791368) (lf 8265060165114212745244) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9076653868811560468630) (lf 126456320278586) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 1103503968053215306) (lf 1810525) (lf 1810525)) (lf 2105533)) (node (node (lf 1297089471455674384) (lf 1080966172666970152) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 14295802051) (lf 128658296356966) (lf 14295802051) (lf 14295802051)) (node (lf 15772442787) (lf 720658410730946582) (lf 15772442787) (lf 15772442787)) (lf 3178785))) (node (node (node (lf 81000833945388945089052676) (lf 3457387) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129204227498147) (lf 9150539918246993887276) (lf 129204227498147) (lf 129204227498147)) (node (lf 8707854107422429315212) (lf 134699570651148) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15906726093)) (node (node (lf 46731190509587) (lf 837755296490520604) (lf 46731190509587) (lf 46731190509587)) (node (lf 1080961229026328720) (lf 102266795671606) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 102762974726248130400518164) (lf 1103490771094913056) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1859763)) (node (node (lf 102265051635858) (lf 8634085118581622439964) (lf 102265051635858) (lf 102265051635858)) (node (lf 855787295844155546) (lf 8634085135074296856634) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832738461) (lf 6494001586253917896712) (lf 14832738461) (lf 14832738461)) (lf 140753999085758)) (node (node (lf 11476967587) (lf 1053954470104891432) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 1117004865827717196) (lf 1630279) (lf 1630279)) (node (lf 130307497435301) (lf 765696606027989018) (lf 130307497435301) (lf 130307497435301)) (lf 3309873))))))
set_option maxRecDepth 524288 in
private def p29871 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cea76dc3931db53b063878ec08e8b1c3c3a247278e1e1c9a301c7110c050ce638a833886771c5419d424b80ba092a127c05d049d093602e824c84a3017412845078e26141a0a3c05b028d180638886008c131c4430446058e221812303c7110c0d1436389850c8a131c4c28445058e261412285c7130a150cde38a8336867b1c5419e43358e2a0cd23a0c70f0e811d0e38787429d731c5475c4f998f161db27cbc2ed1e493c2e78580629f2b01cc072818502dd1ff62ee8028834b22443fe41a3834a1dac0d1473f8a861ca439f4f359e6a076a3dec68d08ed0e963de83a4882b017c20a4f938d3a3e463c487829f1f131c23b47d3915a1f4a7c6c02507f93e2e0e68f789f13070c05b4f87804e0ff27c2c1fd046d3e0e20885289f030b741804f7f86ca2d927bec54f0b813dee06e8499016d3de606e8f77893602da3d7c7af01013dd626885c09ee7035405b47c5910a1f127b8c4d10dad3dbe17580b701b603440d64f6d804a06027b5c0b7019e03640d64f69903e1e8a7b3c0d1012d3d9606880909e070b3c781482b915e20aa7b1c2db016d3d8617b80b69e37011c04940a181423c6c0994f5f80ba0b7405b4f5d808a02623d5c3450f553d6e26480b69eb300b40404f578f4e1fda790c48500a23c827aac2e71ea70a4c01384a308a13d4617382928f831f040504f4d9e9a11f27a7c04701213d361df84509e971e9c41c47b78f6e0282035c05100d53c7e1b6864b0aaa2dea3dec7bd0141225e45a88970dd93c4602882550062018a032c05100c92056028803300c91fc62d284b88f5701443d588590fe208fc00680031e211eae02887ab0f9e3c7a3dec7bd110a2052789c0a11e26077a3dcc01301421ee43cb4829902e20a23d7c7af01413d260ff82329e2b0db40508f1502dd20d605084b9106a1eda7a3c2e10d993d1606782f89e173c2c0ed4f43809207f41194f3f80a202e479f4f41814a0be279fc07d00ca3cf63d387b29e77158427085850ab13be602e8ef884eb01d413a4f3985ba0be279bc38716c13cd63e587e29e67033c15b82f88f77033c15b87ba9e63081417182929e5f0b741254f2d8eae228c45a88b29e5714fc2dd47a18f42211277cc2dd1df1213e45a884e914b229c452483f916a20fa794c63d17b13bf60668efc9e4f11cc04a4f25893a02da3cac0cb0f291fd613b80a10f721fd23f9c8ad0fe53c8e0e980b6848707ec30982429e171f8c3d3c89f0f4d203645f880c8f6322bc3d84e878dda1d5c74388948fdf1bb478588648f77011404847af8f6e22b43d7479d808e02523cac03d012100163f787f10f2a1e743d188270009019e3dd80a0800b00140334823913e208a790c3bb08053c7e031800102613c7624b80b68f7f1efc05047cb913e1f2a78dc7cb113e1eea3ffc6bf177d1efe3de87cd02610bce05086bf0f7e0bcc3ce87fe800b00142014efd833e3bf23e3c8ad0f8d3bfe0508eff0f453c3e78787ee9e3306dc0984f17915a1fba3eac8af0fa9207e456881e9e2b1f543dcc8af0f713c4e77f87de9e2304c403187c71e1f22b43d14f0d83b604243f087c3915e1f0a785c8bf11291fa63f48f0983ea0886194803904413c1e3ce87f09e0b0ba41ad487b916a21ea11dc2e5051d08d611a801904753c0e0fd823e9e0303c40c04eff915a1eda77ec04301213bee02e82e91df307f4125488f80ba0ba40fe824c8f3f1e7c4474ef78036009c1194ef5895a11da779c7890d461dfa778c71307d215ec2824207840e082438147a18f4222aa777c14106b53bb604284809dd70f442404ee982da0652401c8b510053b9e1cd811b1dc31c5418783368b5b1d5c2d68ee111653b96100802890bf16ac38584dd10be210427d4ee3808a08da770c8b510b93b7e0f3811d034d3b7638984e30a7a15f408e85069db71c4c1888123066d226644c86ec9083229c4204ed990aa218c4084ed7907a213645f884c9dab213445f88a09da7036417c4ed18e1e1cfa767c5591d9b1bb442888a71131212645f8848900b229c4024ecb804600942f04ec9841a0b9c1464ec785ca0a2a762c2e305193b0e38886010ece1412760c7870e813afe1be838103fe3af6172828c856307fc158828a8a570f14295478f893e0f1422847458f1e1d1275dc39507011f3644287cc9d730e4c18883349d6f02bc0144eb58cde3ace38485f71d631d5c43488a7116d080610082030e053abe25084509d5b1b3436b82e11d5712a405b4ea981de13b2753c57708f93a9637b86fd0a4d3a8e0e3859c8e4f1c9c3a14ea18aee1202055c0a3015607ba74fca6d072a2d9274ec3011d3702c40f74835915a20d274cc10f044a00a2295c49f0891149629586f90a493a5e24b84489d2b13a427587010de60cd4749c231045200a2748c57f073a1db2747c57f0ed93a362b28749087219ac745c5571d131d5c4268e87917e22c2742c2e7051d3a0e102828a9d031d2433584390ca139fe4518867916a219a73ec7570ffa224445c4e7b8aee1db273cc7010df207240e583589cef1d242b284390ab939d62b08558897f12fc26980b69ce703e40bd4e718dfa1be4315862505d6092a61fce71184a14cc61f4e718a6a14dc60c4e6f92ae0e2c5b14e6d872229aa735c4e509ce00a2734c5610e92161427085569ccf399c1b28b130a6a2c5a733c9e70a6a27aa39ec7070e79) (ReplayFast.packedGroup 6 0x20341b7420b8416083438150478e0608341c04e4f9cd214d42c2884f10ba16aa708d047073a024a707ce0f0b42169c7084e0f9c9e1694707508f83960ddc0bc508d81b2422e0e280b6a1130364843c1c7016d421616d82ad1b0707fc145426984d2360c12d8e2a84d309ac12c82691b01420e3379060a0f7016c83d50818b8e08fa83fc84110f941f6331867f089141ee02f8524a0f3129c3be407f88ae01fa83bc861116d41d63258696a0e70b9405b50718cfe1972837c0f70301028602980a0a0db0134014506b8bb241a639a8702a0cf021c15f5065892618342014303839203c40a342fd85ba0bf217dc303014e0bea831c57f011e06b23a2c74520c626dc31f8af0a0c7190c31e89ae8e8b2bf44da864115dd15462a8874490bf1d54298885ea0c317142f9505f89ba14c427d505d82360cda82dc6410e7941660918336a0af15d4282505581d605e2829c3ef0c010ac617382b0a0a319ec3b6504f90d221f2826c78d0ed9412e34186d6a09322743cf86c8a08f034404a50458dfe181a768c845116d1ca63948ed09fe319a47f85043907e219c2f886e709f14106116833aa07f0c4419b503d916221e4328503b861e409281cc73706b140de2718508a06b0fbc286503381b216dc0e38eac9eeb1e447ba5031913a40be43f864ea05b138c283502b861e0ce2814c5490a09409e1fa8606a04b1cdc0a08358a04708b475c502185023aea80fc5d10cb540763ed88b6a0371cdc0a085450a4d406642e85a89d870fbc76150178baa00a280acfe509be2144809c84109f540461f58480a01f17542e98028a01b14dc27d84f901fa0f440d6848103ae12b42d74f6185ea3d82805c3950ed93f962b18fe4a0131aac05b41eb83d6078c05b5007823a141a802c2ed0d75400e2a485b6a003105c2824fff850219727fec8550ab53fee4588309101a0dca796cf2d0e793fe6140837a9fef20c44294ff586120dca7f9c1ff05193fc603b80751fcd3fbe094833c9fdb229443e4feb89363fa626b80b69fcf171c3274fe589be15727f1c72f0f093f8603b848f0f6d3f7e06680b69fbb005c1194fdb8ed21dac23b48958c2a21d444a4fd9889a11441df8ea08b6b036c2da4f6988063da40314fd7838e036c7bb407d831e01f27eac7150e2208e27e9c5d70cb50e9616583a49fa315e40d64fcf807a024a7e6c1c901e205e27e5c68d08fd3f261a181308b7f153c2dcc5bf0eba16e27e3c1b51e153f160a3851b02cd3f0e11a839b046a08dc040c313066d00de05e803708b602027cec67d1f391ff62ef87fc8bc317843814fc18afa1db27dfc7310ef93ef62c885b687930f241e387029e2b01d41688f149f770e6c19a4fb9897a1b32788c42902c13c3e354877c80ab07cc7888f0f00a93ede18783349f6b039401c406b84b601aa7d9c72f0f1616443c04fb18cfe19827d7c6b30ef93eb62e886009f5719ec34e865e9f13016c7c44fa98f4e01927d3c02d00c916d62da81ee9f4b074c1d94fa38af61db2456c36d037205ba3f2c32111591ed603e87e50f693e8616f81d31ef13aae0e98eaa9f3f14ec2718ef09f2f1e243b6435181d2051a084c1cf00b63e5a01cc039065204221a4c35106921c0a755c2ed1d553e762e886609f370c241b742bb8b4e077215cc2bb05721db27bdc201046d3c9e79383b29eb30ef420a4f3f87661cbc793c2ed0ef93a7624c84149d331cbc3be4e75898e1b5a736c045019a0ae40d0c1a1012122fe33f876c917b21342ab48bb81a23c9a45cc4ed04010f0e1e183c10e0522d63c58e7a91671e2c39785910ef91f963f281da915f22dc43085a8915b0a54119435d8e6e0d5a1aac3550df60d72453c7a700c51ebe03887ae800b015c002489f823e3a623f8c4890fe1090e02b8242913301c479f489181b23a72444c05f1ef5194e0388f5880c70144031406980a201a2328c7470ca1193e3a386528c9b1d1c32745f58e8e19322adc7490ab5155e3a48556847f1c242fa416f80e605ba02ac055047d0206038808084ef01d413b417180e605c2201c057080501f6038807c887f01dc21f440180ae1002202c0570809090602a82408267014c099413580a604d209bc053026d04c6029813080ff01c403f432b8e1a0caa27fc70b09fd13f638584fc89f71c2c27d436f8e960dba2aec7490ab915663a48558910f1d2473a43738e960dca1b8c74b06e113e638584f8910b39b44ab45f78e1217da2f8c7090be117ce38485f28e7f1c3c39f4883914e2262439c8a710e5212e453884a90d3229c4344863916a22ca417c8b5105d1e6644f87988f6f22b43db4793915a1e4a40cc8ad1105204e40c88129013206440447dd90321f72430c86310c121564318854908b218c422483390c620ca3edc8630fb521fe448887e90eb224443a4831912220c2435c89110d51e6e45f879a90f322fc43c486f917e21ba40bc8171111216e40b885a9077205c41d485990b2221a43bc85910ed202e442880a8fcb22143f24797915e1e5a40ec8af10391fae45787ea8eaf22f43ab48b791761d5a459c8b30ead22c64588756913b22e43ab489b916e1d5a376c89d0dd9225644d86ec8f37225437640138f36004a3ccc79900251e5e3cb80128f271e4c0094f0b817e01447854f0380aa3c0a78cc0e700a63c6276fc57d1dbd3e560d88f949e5f01747974f3b8e92)) (q (ReplayFast.packedGroup 6 0x46561c78954a327228c39e519195420e2c490518f8e162ae48c6d1751569462e0b0842702b94626556838f1291461e5678ad3230b1c248ba518397ba46061b18b18a2ff1e0c3c0872d000945f620e8628a2f71c943c04ffb8cde3fea8bcc3ed090145de3338669130d45ce6848d750b4a35a26b6c74722e62eaa683cd6d0b42169c6834aa3959e24945518ad322da1c2433485c7071640c28bac74722e719a42e390309ff71d2c7fd4e4d870e0e3c49f4e0f97ce38361b18b1c9b9b31f43378c749b9314bc6e485a10b4e383c27a8dcc9b93372472685a31c1945c632786e90b8e0dcc553516f957219a455a516d8e961d1c5544adb8a6e14c456d4d6d9a0a16946b6503d838207ba6ebc7472079372627a8dd70b46372257ccaf915da199c5774af98cde19a457c44b5818612d234ac48f0d29118e2b984629f8b07447e24f1583723c5289dc0c32275443e251910e8cb31d8432c50ad8cde42b28a2c66922893ba61c58ee885631da415850df8e26437a846c2df21193cf63c58f3c80fb00d403e4f718f223dc273ac6851ce91fc606387f084870b4c1214899805a2262814c575205145760e6817aa22315fc88850818cd2420229cc72f0a71433e33390ce85fb035417e505d87364172841c6312105417e2b4905e9c23034470845b5838e16d2872c31122b9407e33e901e9f9307347e44ec98f12439232ac6551d913a0e1718e82a2d702d422540038c26000a8b4c6e70ab9459e3808380a2cb1bec1bd5163862e0d5a856c2192159458629d8504a2bf1514292515d87260dea8adc635042e19dc830515985ba09428abc023002e08e20d0c0cd034145560fe824ea2a719bc2f851518ba219f4301507da0fa19728a7c70106b50d461a88166800b128c17386570d75000e0018004a29b1e2c3c0514b809204b28a4cb55071625228a3c38b129525762b1895ca28b0f5c8404d9f9b3e4514338866f181145166cf8c730cea30426cfc6670cd619a4605495d8ae215bc4ae4d999b32367c6fb51438aea141a8a0c0dd01b216e289fc7350b9e189289ecc3307ae303a89dc5a709713cd6073818701763cd27e7c0cb1f9d44e60ff82369dd3159c77451378e060f0c89ac5db005144ce2b485372135443e32b84509d8b08147624fc981f2060279ac1b31e6a3f227dfcfbf076524761cc910e922b19fc2ee84450cb508568998215122a086448e4215842a085c495513391f2243410e88faa26344c45d4853317a944c6298853517651ee603980e7036e1ee2476c6750be1239e47688e70a6a2392476c5370a6623b2897c57b0a1544b62b184df09f141de83b85aea257063c3dac0bb0f6944a627687029b33063c0c28d98a24f06fc28a8132a24b017c00a801f1faa3452891c60122431bf4285485b80be0174399862a8b1b163442d87d0a23f0b5c3d7511d80be016c37e86f70a5909561cb817a80ab095402a50a98ac642a2004c82510461f34033800902653f862e386690be53a3e2e786029beb1bf437b85289b3b1c5474747ab9fc21e8a316c5c50be10b5616a87aa8c5318b437b86289b2f365c6fa818b1b39365e0c781851b2d4446346808f09013da639691108023087433b85f6800700440018f68a237114c1fe51198d06180240ec3db103a1e9285fc66f217d445e345876ca22b137427c511380be016c2718528a0c70e74831511180be0174351862c9d1f0e6c7474ec18e4a3b02887c68b045a411419a510d80ba016c187835aa217017c02e91098b9e18aa32cc7651faa0b02120c6570cb21892002c0050481441e149828d062e44161ca837c92eb25d429a897a914f07cc16b8240896b12d44538838a207006c01080271cd61422787c7891e1d440635785d70c4943fe23790fd877e112287dc7310efd20b6103824a8d2b10fc34a8859105943e6048809521ef0e5c74750f5819a066c04850f3837a038c7e4500189d21b561e687028147028c1df804b00511b46368875b0da93cae7d988b305da16443c58f2b038a14fc2db907b097d14e62c8878b0a7216dc27190010a4507ae26681eb21b143c644e887f0be943be43f8852a1db091c1ab50eb80b602da874c05d016d439e45188670be13b3e2b38749061a05b476750e58d46438e396877ca1c31c6439e50df89c6437639b87029d3b10c474e8434a1b7171c2f850d98af216f286bc1c520e513ce37384f3047d118e1c88462856317447ce82b10cb543562e78600a1a720cc43644638cf201ec44e883108c5434618a81170675433e34885c90be943361ce868d011e0afa865c3e107e600a27c6c0171f1943260238098a18f0f4428450c58e4217247434ef38e5a3bca853c66b214d430e2e287091d0d430625788aea17f41dc2d550bd898a170285dc6ed2173211427c50b7908a1bb285ac4391cd142ce2bf847ca1631534283480790d6201a6cac0fd035536362ba853920590d166c68d91068a3652857c5c70be537f60b68dfca15b18fc2f950ab8872155a854c4df09f5429e2e382730872193a6fec273087237f2852c89d0f3e1b0a851c89d214321ac2f850918e960e24848509f908a13ea79ec5910b75194e01680651e7a194a3d0c7a109f5404e809889aa13b3b4427c509b8e0e1cf4451909990ce218c37185f29b3f062c6cf509785c60814126509585ba424e0fe824ca12319b4139836f9162) (ReplayFast.packedGroup 6 0x9bc21b918f230d261e3c588b50dde1df2495cf610da51336266892b130b39348c8492b899a24ac7a98b6d17161c347aa8f310f1e09bc21b8985130e2dfc4ab86671bae1a444a949878e8e1c344c386670db6375c818816d0d22170c56f8b5e930f2d8c0b68ff5102221547f28bb0930b1c348ba8747130e199c36d8dd720621a442e18adf237205b44c24987985a261c8b68b8697171c347aa8f310f1e09bc21b8b8516b22e9c4a683090e8e1c340828bc90cce226c81888051082170c37391de970b45d462c86671bae40c434885c315be315a5b6c4cd12562f1c7a98b6d12a92dce398878496db1e1c7aa8f310f1e09bc21b8b6d02da3fd440888551fca30d45538c2a96db1d243868b8f16da2e4426f810516e613ec42288ab116e468c3378b8b170a2dfe39685cf0c5d2dce29b853316fe22cc5b9516d82da3f9476c8ff4a2d321144364f539eaa1e247c882e50526009c22880b31f7d1b6e7a986d90db6193c877855c9ea722c4818884d22d124ae2668aa712552b7e396862e954f24b414980b508a22a8e1e683bf0c0124b610691ae925709bc21b8aa322de1c2c8b688b1109a24b48ba9171154e2b7c0b6892a925b2aa4570892d02da3f92569c4a30d991e1e392878722f61df41728f528ca30a4c0138450899b2b4c8d08651099945de8bb90cea0ff41fc428518da31a2af28d1c63721c1441e1f590d4a05f0d6456ac1c901e205ea328c711072a10dc45a91a30e8e2b54386902f071e469c8c48959129a137c32891070f0a3f8c38b87310e5a252c4988953221f39a418385c91d99441e1d491ac8ca314dc3a9826f086e1a3c8bb8650a05f2b5438691a30f1e09bc21b902f1762199c6eb90310d1e1a442e191d9175940be56a870d23461e3c1378437205e255c3338dd720621a3c34885c323b2254a817cad50e1a468c3a3826f086e04148f08ad5205e0e5438888b504fa09e40828711086e2f4c5e4853709be13ec41e884d1cd23f945df8169221e441c7f183a923c5441e3b8910723c70d8c58f502f886e09bc3c791a315aa1c3481751e18cce226c81888051082170c37386e923bf0cac27e821123bb0f4430351db9cd23b5c82f502f97d2199c6eb90310d1e1a442e191d917c52b568d1878f04de10dc8d48abd205e2b548c486671bae40c434786910b864764568502f872a1c4445a878f04de10dc8ed8abb12421d4c5598ab10a6e40bc86786510c9e2adc34785c323b140be26f887d1102210442a902ea3b710dc137878f1576199c6eb90310d1e1a442e18ab723b31cb431251a3975e25541ca8711116a2ae421b8be7020a2f445e3853709be13ec41e884d1fca05a48d183a91c19468e13e8279220e3832887c72f22fe1df41ba9001221d13368d08ad3099946361c78958a2ef21f483fc841064e13ea817cfe5031a13ea266c395205e15dc3c5876d22fe1bbc1d6877d094611448ea83bf099a021c750502f84de10dc817907f234645dc8c48d6ca2ef46348bb895712b225344a8853709be171c31e864f10fa21a442085f3065213ea8c6c70d071e45d4082874717b6199c44d903110821b9c27d853717b941fe5d7919512aa2f44082870d17ca2f9c5e38bd90a6e1d2426f866f202540be21b8ab315f2471c55c89212352463455e8ab5156240bc29b85c709be0634327907f09f5475e80084509c1f383c55c51d588a2008483951d38b8a18c433790a2a3a3172481851cf8b8e42b22a1c5430a45037606e8300a3870e9c1ac51a18e1e1c943c3877d09464682569cad3097a128c8e1875d0d994736014831f239713ac38151c98e4a3c3a8e1c395233546f626f8fe51dae13e28cdcf0f0f1246f276ad04311452b4e228802115a63b547b0919b0eba0eb488286fb0f01468622883cb079a1c948d0519b88a20efc157919a9dab3b5415991c8a3431c0c1ba8780a337131c2405015875a46fa76ac45100420e54161847104f2021c05b83ad072a46fa6e4c70d071e45d48c14ad388a200941df83cd079609bc21b816906f20ddc0bd81c123860abc15691c50c0e472c56984c70e1a181c13784810ec61c0c76a8dc9231246826e4ced5004a006c096826f2346372480a919a9dab1cc457dcbe7163a2b9e1b289f095a7009400d812d077e0f341e58437098e12043b187030e2e40bc5698ae115ce26cc5768afb1fca372476a905aa3971e348bd51c3a386472280ac70d071e04148ba90151789472622883bf098e4722826c70f20994726240875d0dad471e8c49186a05f45bc8178aaca38b132c7ec51c386ee0e5423891bea3831e442de51bf8f121e048dec6ef0ed940be5588ab51fca171c817885283d70b940f59072a377273c1b28afea37345d48dc8b870d222e0a8dcd1751bae199c5c3435186a205928dbc3871fe946d62e4879aa367220c43e864ea36307fc30351af83fe180a5b0cb6117ca2ef45ec8be722621d2c337871b235d0dbe5b08be517b21d2c184866f06dd46be431863d23253bae38588b720ee21142568eeb09f146b61b189309adb1c346b651ab87f208bc3034ffb898e0fac2174c2b8e1a30ac7fd8b6ca3531c1c3858ad6a347468c8d3c38f129d46961f58606a3472f343869174a0631d1c81851718eae2274409887f22e146868ba8a0b06ce30ba8cfd04f0be546763338c76a33725648ccc3671201465e5f3836713e1))) (q (q (ReplayFast.packedGroup 6 0x2f0a905c4df213948261eb9042a4070e349014461871a1182002c467000a4332903c5630ad22b725fdc5630ade15a45fd5205a32e41348fec4cb089941368cb904d089947165518fe308a141362bb91c10aee465c826845123fa4712901c21d1bad48063368a64a3ff3f945e251fd803606828f3c57723cd47ee26886d088c31d1c2304af384de2e3a576c4dd0f351bae375832a88c315bc2304a9f86c6292a49cc569127126ce5798a9f148a2bb436b82351366456410b8635047a38728fcc68f23ef306455a516f8e8e46bc2b8870b157a2acc55a916f156e14dc43188a322ed405e304860307f2405a8fac78d22e93d1e7a386d6a3e71bfc75f51f18e6a0d6a8f7c79508694276385909ca3db0e3448b51eb8ad2253a5e4c085179147a639b81410a4d479e26585b6a3cb45dc55b51e18e66104429151df9d8a458a8bac4c70d9911861eb866b0e1622dc44d9175106621a4230829f22891b561e586d4a3ab14cc29b8c3ca34319a48d051d18cda19ac52051c78f1a1b328dcc4d10d9946be1c88a3ea35b0e3452e51a790d24512604cc090cee19d453b4c09951619e460451a18cda19ac53a51978f1a3f8a4b4cba90ada25224afc95f232e256c2b58968a32f15b42b98bec92bf15bc2b4857112bd46560228092a31f25748c7519192e615cc5f9518f972a15cc4a45187976645fe5788aac9dab2af45598ab515562adc29b83d70c663b5487051778c6643828b6c669173945961b389eaa21f19ac3348ac2a1e3465c55c50678cd619a460649618cd619a44b0501986c618cc58d500d86c62c3a7f6ca9906ca26927f1c49715a53d4e1b389e29e6f125c25186d29e53432c3004aeb892e112a3c3d1c7157a2bac3a98787156a2adc5c7863310fa21a486d83d715552bae3858aeb230a2ae2775c3a90e621e02575cac315da2bac768c66b23a1393e76884fe98b3319c2988c4697171ccc3124471878a127c225446b8a6a3082233c4711c9e11ac23380b31715119e002839508e2393c3ae846708d63bac0578c590d993bae1bd86ff0c01316625182ed16fd11c600280af072a393c3ae847108ce0b048ab83951dae0eb462c817b1e1e1bec1c04ed7a2ca1e02727c395202a0e540028e4f07021bd43c4900a9c9f0e540bd8025233611426ebc7470b8e19a46b6ceb10be531667b08b7f05da1b4a60cc7470b8e19a48784b7f9ec2419c05b4651814a1942232c57b08ca125c5bf8504970b1cbc3814b7f89ca11425b0d0cf1fda468a56dc5c30c012a9e228849709011e1e8ca8ab88ca305ec054802508a1133676c8372879b04148ed437997962f8c5ea8bc11642137c887436f84f202bc787878108a20dd41d683cb079a0efc38180b70ec6021c2678480800b1e3c266857f073a023c0028c590ca22a9c0c081ab0352075c0f48157029214941b78baf06f21c347aa8f310f1e09bc21b878715b62e9c5b08b7f170a199c60c83871bae1a445d64c1996d6393c5b44b859832393c6124b619ada0e1c5aa4adb8e1a2dbc60f8c391fc60e1c5bf916c86f310dc5668acb15921e1c7278ad686df0dbc1bc4aa78046009414980b508a1194605880b30ca1261e427901886df3d54798839d0f1e09bc21b89871ea60dbc553870b170a137c5b0838715b62d8c29b91770c522d7a5b0c70b22ea137c3a3808f0afe2b6c5ed85370cce2d8476b4b85970a0e1c5ac436f9eaa1e1c1378aa71e6e0e744c3870b06dd2d860eb8eea86df2d84794836e9ea70e747aa89870f0e1c2c798878f04de10dc7a98bcb1fc62dfc806916d22e30e1c5b2516d8cce1d1c6eb88b10d2221344068b8d18d239a47cd8f29189140363c38be89fc72fa45b28667070e375c81891750d22170c56f8c709ea71e1c5f34f2987423f8a1bccf55073a261c5538af91e521ce43c7826f086e2ae41bc8ab09e531e1c55e4c59800a3d4a615c36713d12b6e5e68b5b070e45d2440c01b047100162668c2b11023ca456d800516e62bc61b18b1091033ca462c8adb04f209bc21b800516e62bc47fa8881171e46027fac36316293ca679491a117653ca65788c5904f209bc21b91a1179622045f486670c9e171c5ee4ed789be023c1ce857f20c606a407e816909f63b5c7f24c59975e2bc45e384df18b2023c1ce800516e6261c5e8853711562f94794873d1fcf1c7458e4af18afe0e7413e8279011e2bc4057c021015d3936274802898b346845f34c2b985613325c7c6691fcd2e1e0a0915e96db03f48314adb84fa2e3c56d4af1970e444424b8c5902e63d6a440c4df011e0e742bf843710fa220442088551fca05a40d580fd09fa0f44888849708a2008462c4adb98562db43a9839d0f1e09bc21b91a1157200145588987155a0de6047839d06f2137c55a857f0b8e193c43e8881108221848068ab286f3137c047839d0afe2bc42e3864f10fa220442088551fca05a40d581a901fa052427d84fd0a5e0f44292911115b61314574400584f2023c1ce857f09460014228872d00420f2c1e683bf222231641bc83770e061d648bf4c598352036c62bc1e1016d30ae047839d0afe46fc8cd901506ee47545e4c1e703512db613e8b6d171f0e740478b8f07ca2e1c057c0af08a12e3e8888497171718041e6845096e70ea45b948ab8afe22aa5c3c57f07ca0fe40148175021a06aa455c8a3115620fc430900c96db) (ReplayFast.packedGroup 6 0x117c1528a3ea4331724348864c95c31d243a38ae0a42f1c7438d8a9ca42b04a419b5213838a069a57ac6430c762bd2562c6791589483e2718b84a4170e5c18f802902ea2b02903c0a90b392a165428f3b150548161cb91fe863f0c7418f8028a403079c0d680cb02bd47fe18b83a90e622ef28fecb1f163a433c58d51f98e3a1c6c58951f79cee3cec5fc51f58e921d1c62f4b4f96822cec5978b4f0b0a3a325e3c7490e8e2f1a8f9c56b0ac22c92553caa708fd47b6173877e95970c5c1d4873115960d7a8f5c75b0efd479605a859c96e70c5c5b983a90e620dec32a8702a3b71c045b983a906f60b9c8ed51df9162213473b51db8e021be43c0837b0eb60d028e4c7010df20ea41ac4f978e221a0c7cb50c18ad643028e2c711063a1754381516189c6458253bca770cd619b43338a78a37f0fbc8d74f919f2219b43338a96a36346c4335866d14f546c654a8679182546be2be811d233715342865189a312465e335866d14b546265348679173d460e0b48e76a2f718048f98608a2df2f5489bc363162d443e175862aa20f1a2488350f98e221a2487b50f587ea180285ccb3d0aca2c9a82dc201046536560b4855c85531c3444d889d100a069419582a900f23652826c3cb08a1151e2a38726a0330c5c1d4837ca02b0c5c1d4837aa0171d249054fe3895e01ec22f4f9198fa19cc54a4c118e5a44da549cec117cd29de53b8c110cf22a4a639c3bf089d29de338867314ed2a2e63986730cde2a2a639cc730cee2a4a4bcc56d0ac225e2796c38d14d13bb634186089d7b0e345334e0f871a298a3c7c38d043a1e3a6e4c2dd0d9d30ee61d85650ac2301a61dcc550ad62ffa60cc8050dd31ba41954bbda3be0dea56ec38d14d92b3e39a85db0e052b2e762837a95830e0475e837c924f249c494856715b9249e2b0856d124d2a8e5518b9b0aca2f0a551c5610ad62e62521ce7f0e7926ce4a68561129d25563838f2c9247159c2b68bc28f1f226c328c80510d20cac328823e8a87150c5ea478d8d064352392c7330e051c5e33492008ca30f4407e850a8a8715b44ac446788ce25942b5898288cf15cc2b68c0686df0dbc5cd83cd8ae6253a1b7c56b0ada251a057c0af158215cc49440af8ad615b44914005800a2ebc05783cd0d0a2a8c233836f079a1a14057870f0f1a43dc00291890d0a1c3c3c690f7240a25a421b85430d1e1c3460c8baa8a871a148fa436f86de0f32233c005015e0f34342870f0f1a43dc56589250ace119c8cb8a4307222b3c384843723f219421e6c44d239202ba1bcc6870d990d068d8828c815f001405787891dd62bc45d941eb8a6a0d02057caad000b1e241bc80050f123bac76480af0f1e10dc0f5870f0e4a45ec8e4871707560eb4228844d016e150c342836f21ee133c4d98bd1178e2ef41e689548f0f21ac8ad41eb800a1e247758e0e800b1e24002871706f207aa38bd0f923921134342836f209907ae00290f90f121c5c342857706de47043c381ea96ff436c43ed0b910d91e1e251868510f91c5e00290f9089a113c05a80270f0e0a3438b4abf89be2a0626e8c3a8e2f128c78787170df61e247758ec9086e2a0443e87670ed216dc1c0852f02d2483c8d0874723fe406490991bd07ae2e8a540cf0f0df61e2421b8abf15021d9c3b485b7070214bc0b48ab51562485c5554a81894621f63c486cc8f0f113425187891dd63b242278f0f0e2e1bbc37d80051166009405984370d0e402c2af857902f63aec1378787150246145c7838f10fa25644a58901114a14cc82d4a819b9225421bcc6832389001600286830f124712002c7890f1e10dc1bc868506de00143878725239243dc3be84510d1e150c5bf8a809daf087410c899296ff2b4c425870b1832254408291da95031e24392877d0d1e212c385843708c247da2a1c3cb0a8511868d78920800b00141bc836f08c21e24775870b015e10dc22883bf0ca21a3c3558a811096460c60c8ad3871e47b2540c685072e15fc80a80b7099e2fd2328c451077e009c3428789015e3e443be83ab075a1bec377828d016e43dc26786510da60e04067876b0901212e2b891ea86df1a143c480af072a47f4805919b237e405437783ab06de2dfa002c379156a171c3349207000a1a1476487890e1602bc21b884b08a2009c1df8a810d1e1aac60c85f5051a0e148d7887d1dae22941d680b7099e2fd455e89290a6e2b4a5fac57f1dd92b4e8f28abc95030de490380050d0a1e24764877d0dde43dc8b7892090970de4230c6850f1212f456940058d0a02bc1ca91fd000a40548cd8f608683161473488511096220c1a0851686f31e247758ec9086e113422780b51e1e472401386fb0e2e1cbc8878fe30cca1da4343828d070205a45fd874723fe0de480c85370a662a042308bf4a033406487a43798e8e1c2c1bc50f58e16480c90a88a30e7a29ec87a921787ae46f290ac84f1fca29828ffc70b14ca0e3445b885523fd3f8e3c48fe2a3b72f345dc91db1789443e5fd910f1da92afe2b1856f157d484e5ff8461150946c62ea91b08bcf179c74352118cee29a28e3c67507ae4272551caa308a2113c25e84a3238d47f62af857f08cd43e624b91fca1eb2a149018c5a83d702bc2288fd9003603340d090f921ea024437a838106fa078c0f5520f8ac615bc5cc4fe39fc61132906c5630ad2)) (q (ReplayFast.packedGroup 6 0x228c45488a1109e21ec3cf8849110e469c36485170d2612c43dc4f8f843a0e348068e0d0e121d1c7c74fe78ad21c2410e838d23c618f489992031fcd48768fe856914de1c24760839717822f9c5368abd09ba1d1c33485c7071a22dc44d885523a22c8480c81691e762f2a0b9c789072e0ea439890191dd61dfc0b9920b8d5216728fecec114de2ecc5d28aad14ba2ebc898871b043a19dc8fb86330c7a2eb45d88ef307522bc28fbc73d1cfe42ba8d6c867107e42bc8d684faa1ef1a1487b498789c216142578439130d45168b491449fef3fdc22e48bd917a21925dec317177920062e387470e1213743cd88651002420427b832a9c1f383c55951db860e1c248e884db0ca147461838723110546d60b4830506f946b607e8211067541de2579076a33f084419a42998b8e1b1414c82a1233e469a545ca8b0cce19b43348a8c9d133a2479d42a9843a0aa28d3c5c70c99411e8238ac0a3431d1c75890da8e871cac3a151838b921c843488615847a18528bdc3e9235d459e2cc840d0a4944de250859c9eb7128c36a8450897712ec7ad511da1de17d2885c02709d943e627e916921b51e663cc8c1ca0ff10e422e4f8fa34e226a579c43907ae44b47c7884302d221fc57983809813468460450699e7621344324f2d8792105277ac7091bad3b4626e8bb49d9b0f5c5bf4c0587a244625fdc2eb10592d86333866d14d52d3e1e88ef480f329bc760807889d313a47494acb83fe3ae2562c365149529f6396877e94e70bc44f24a6f862241724c3c561130e155a46cc4db0e49235e24b844c8faf21043eb84fa91273afc75c4853909a156240dc84d0ca91fde092823106751f5e07e83368f332144420912c8b532184449451f9806011c0d543d987e618121e9c56f180904061f58476815b1284225407982022ac40808abd015a04048df91a91566291457091bf16560e5c55c8aad09be14dc555843907a60f644288853109e2104418885d09f644b455d80fd07a212bc5b0845f0b5e2adc03c81d721aa1d9c0d643d9872e2b84522843907a614dc26f8fe51cd2155c0b4858315762d8455b9069155d0f4e29b86830f120f4c4288853109e210443f885d225a0f4488c85c30dee17d434786cd0efa12b42c185a887a71a0c26f8fe50aae05a42c1917b14e63b241e88305225a2adc41e871923690c2e2e790f885071aa426086cc84e33b3473b4101815a0a0c5e58add23ea46c438691bf16560e5c45b883310aa1e4c26f81010a5e2f9c5ea853107a62e8c73b84391d1a05a42c185a108ba117c27a8bc117f60c2c1388a5286171c3418390c517c509c61ec84390e1a46c48fa889b100a09c45a6830b1da20a7c19543d3a03205a48fb810782822b2a080c79309be46fc595870d23ea46c445b8855108a0e5c80584fb07a203f4080810717ce2f5428f87f707a629ec5298e7708723a3486281691cd2160c548906915050f4e38691f5236222dc42a84df07a21fdc1cb8271218a2e8c73b8e8d02d2160c56286fb17c6442c86a875b0ece1df43c081a703561adc35c83ad1fbd09c626f91f5236222dc42a839703060dac59788d711b22d3c73b83d308723a342a281690b0616245fd816f169a1f5c76882710f311fde1828307158a460c5974793a37e2eca141c2830f2509d60fa87990fee09d23c9d2051fe90a0e0568a6f050614dc53e8f2d071a2a7a1edc79310360f6a796c38d09be46fc5958397203205a47968a5b20fe39da53ec2830a6e137c3a4870d237e2cac1cb851f14fa22dc45883632016215443c83d1161e44740b48e0d08723a347348583162615145fd917b0d0647f288ec4df1cee38325b9c5cf0c09147e3a491bf16560e5c3889019159640540b481730a3e29dc45b900b10aa0f4460e858323b62dca562c39715890a0e7078bd10506137c3a4870d237e2cac1cb88b710aa2e6c73b8169203244da87cc411171541a62a28bfba43a1044399862b0a463b148b34bed8d063a3a537d1bf17f62bc48df8a6f0e922cac1cb9019202a05a413791ad17da2eba5fdd1bf17292cae5fd8aa694fb0d8c53e86790cd6294253ecb2b0cda2932537ca6f0cf219ac53e4a6f97de19b45374ac5a43a3afc560860700321d9c6014a45a3a22b145224c1d89be221a601c1a70356033404a465589be39da28fc73107520c5c3c48eeb21f61aa432a859d0a3e1c0a5f6c4390db52a9e553856b0ac22faa553cbed0aca3072543c6e1213929ce90e8ebf0c050d0638885cf20d10a0e141866b0cda29ca141cc030cf22a1a056c68907d60d0487c8283154e02b430083970dfe17541bd920b0ee64472913c3e50c0d489656e8abc954f15fc344801b01160fe4553522385e24122910cb3506c2284a90fc3631389487637f85d5158131562b4856318a9486e590836113e947161b38363137546f61b389e485070fac1414f8f8ac646f276fc31f06f51dbe2b08c1e85071a248df834105061a242bf805b00b2007c1a08aa7072e3e3c0cd8ede850743e42bf8689072e2a9c141808b0df61dbc056837a9f1f0e5c0ae819d1dbf180437f8ac08683174c30042838afe1a245538edf011647149054005800a3e3a056c341015a0a0c9054edf872e1bf438084ed0c0e05d475f479d8afa047476f879d035520be79d8585130d0a9639e8955114622a455c882f0f3e2aac25784390d92) (ReplayFast.packedGroup 6 0x3f167e2815ca1230c2484851cb955e47161b389e6a36b46f4556518186b603d4381517f82260cda8bac7372395459630186ff066944d633086a1051544c60898028a1ef0c4c18a8028a1a30c6486848bb808e22ea868c31b005142f6175824ca16338dc724836d1c0d42be0cd819d02cd40b6868833b062600a2771cee31565404639b84eb06361c0a806c1ad035607840c04ff5827a057a7f6c08f21650d560a083549aff046c19e42c98e020d5a02ac2c900a909a6134826d04d609746bf4fe981da03bc3814fe78afe404262bc1e718ad3ef62bf8fca9f73361444c8db89f1f0d9c4f94ee3a2ca2f5276ac67112a93b467448ea7a4362af2744d1c51fd9383e00a802100b2017c1fe84309c1b129421944419d4e3f642208eae9baf137c2b1885298bf0c0c0af4bff8af20fa42628ef10a1a13945ff875b090211dc0cf8eaf0b712ffe2bc85c10b6e067c75784788c9f09bc3274bd38df21412327c4370c9d2f4610e821913452f3e0f485c09793130c7f44bbd8b8e17d25bfc3a91de52d3e39a8626967b137c7684af38a9e3dd2576c5911d912b7629f90bc959f15e42a081e91e792a7e3c58fbc90a7214c458472b8a9e10d2349c72b0d252a5654a85630aca2fca54acc1f0ade2ffa549c7ef21052a161d586ab0efd2a0e8418be294d30014513c78b0af207a43c7c4c51ef91d0626f84e118351a4e3c58740853318c43488298820f0eac8f6837a810b43bc73b407983fe3b8a002c00500f2041c0428317062207ae8c08ab4800b0e5c8ff8005010a01e40839180800b041c03c8ab5072e4854002408580f20214083c1eb020e0c5c760916f020e0c440f58ab2860f158c59e41eb820e07ac1838693062e3832349c1eb1525194608e90b0860f07ac0838311157107ae18380050afa19442e386690e8e041c18b8311060a1c040f588cf0ac22a7c384878e83d700143288107062e0c440f588ce8ca33b045368ec10d262b74002857d0b8e19a43a38107060a1c04384821d0ca2226c443c56117951a4e08383110d250aa63a3856523bd041e15481071d8248148b747998bb244d221dcacf00510aa6083905d1565084e1f1850a820f084c154810706c6481458e4213800a0aa410981070ac21d241cb843b23fe2a7a21dc5c70cd21c2410e838d113621a4150823e8553417455c82a9060f3b7400242a9872e47fc109810720ba00140f5ca99242e171c3a48709155e13840f5843922f62aaa109d205020e41744674107800a3b749028887000a15f4760905d0d26041c0b482a8820f2b742b08749020e1c241098307043a2a0c270843a8427041c37385c704263132183c5610e922b74083870911362c848ed8bc0855341744438397070209bc34985610e9200142be8ec115ba041c536839705520c1c59046939d822af217ec66923ed0a9629d902c85430f448d7429d95da219210fc68522e905ce39b8eee820f19dc3348a94800b041c03c800514de0e5c55a836323fe2c62083c00500f202167608bdc800b0014531800514de1a4c083870917a22f0c559856306c6480c58b86330c7a0ea45e78ef317a500160b9839714de041c0028085147e1cbc5de8a9e810b0ea454f8a3e800b1a4c0838173000a19dc29b85690e5e1c241cb8bc7010a0e341b18863114645dc5de86771fce3bcc58d4085872e1cbc5de8a6f157223441cb85690a6e087c26f8bc70cee1cbc760807915321c7414e8abb0f123bcc15286850efe1e0455b86a90d56166c8bb80b7010a22aa14ec5c70cee1c2431e89550e7a47dc451829d112e46d43cc421f8e5e2ef446740058d2615a408383a90cee00147f38363043e2c72002c69302e629bc08385370752233c26f83ab075a19dc7608079072e0a8455d8005054b2ae42b48ed515561a8c2088af30dfe2e2a002c78907522a6438e8ab911a20eb433b85370ad20e5c2bf8685054a2dfc39e83d11156001426380851d590a96319882f156d0a8654c871d157223442b48537119e137c3a486770d7a18f4152829912aa2dfc8fb84bb0d1e1a441e8829d05422adc208842f0c520bf47628e2e919f3fd4558410782e63b045378397157a041c90d48879d822f2a417c7890d463b243678fa10d99206e4268c1c9003206c43247b98b321df214cc6770e120a6443188b11bae222c43c86c5052e469a349c173072e1a4c53787b885330a64445886710f642bc14e91a68f731ee43978bbd22fd1ee61d4917e8f33213c43d8559234e160c34787848d273b045d944b18f1243da21ec6330c82289a109d1f50e12084c2e38a9518be0e34744421388760e34542821314a510ee44d88b723a2215479d8b4084274744428417394de05cc7608ba91c1e2f545318bd1176e2acc33b821d22621c6c8fb86330c7a2f3c5e98ef307522c5c21e8307100105ce03c81730cee1c5c5344173a3fa48742b48a6f042605cc21d843d9c1a2a7c10fc7890e123e3c901868506c618cc10f8b1a88772f1c29b870911a22ae454c9217155e2ac42e384dd03d610dc21c8aab0afe1a1421e8169087510f62c28569105e2d3c3cc443b8f1243dc37a86850afe0e5c1c0837d075a2f2483986a91f71087e351917484270e5c8ff82131fce2a7a109cbc70a6e15a43848a3f119e2ae455d8a99242e2abc55885c70c7a13742c281eb23ee1cf44aa843b087a0a7410f82130542)))) (q (q (q (ReplayFast.packedGroup 6 0x14a40e887110de223a4475849b21d6443c508c7110e1e1c4c63184d118dd23ae26a84d318c923a60e8805b0ec61c443ac87610866053c2e08c6500de3ab2463c7110de21bbc3ac870f0e261d8437988c711d630bc474863b0c8630a496e92e1185923ae37886ef0eb21c3c38987610de618d4320863f186623ac9718c38918f1c4437886ef0eb21c3c38987610de6231c5058a130c7a18cc5088a0d25c71044970c5290c4a148c0e884a90d4e02dc96fc4d50dae035421952dd8e221c4c2088c28a5b71c443898c170c82281296cc7630eb2239626988d383da1702460c7130e2a2394460810511a54b5e3898715174a2abc082894aa5ab1cd41af52d38d02175c32e52d185020a2411b46158e4218528acd2a522b21b3a967c5d70d5a1972966c08305854b2e0e9859ca4d30bbc9344fc18e260e747e0482d8c5e20b41a38702a593085c7f0482d85d220b2963cfe900510a9e1c482a6a58b410c8c952c38d5a1892887d10f0c494b060218098a57f1a2c1168e8ea57b1a2c30152bb8af60fd428242e189520b8295cc72f0b361e0290ec1cd24394ade39686ad0c4d4ad62a483fc9bdf06dc0dd8deea49f138c39b81410a5100f601e924e917b158c26f85c707ae23b421c88bca15713848554fbd8bae3ef2715c6890c11386e2be850a9bff1d943b181a69b23063c0c28d9085931be41644dcb80ea01cc6ff4dc783fa0d34174824a8007124c001481d80660ee422c881d1b8b02e40314dc18d7612a43c0426b9b8209ac132825d1c3537066e0825304c238aa6e0ce2704b238726dfc57b0a1936f62db80db0b753626385857110c5361e6de8d8898f731ec6c34d8b9b1637040c38dca9b7b371c0c38dbe98f736f40c38dc498df28d463d8a33147a18c451b4a3598de28d45188637145928d6319863d146931be31d86410c8631ba82dc04120b531ee63d8c770c7231c263dc6350c7e31ea959c03100c94ac6105828aa55f128487e52ad84163b1a955c30d06e14aa603a80731b254a9e020823904661a2c30042bb818e0aea102c20505c6092a7c0c0d51f01318e6318c290a6e31c21e2c49f078a1052940c67d25014a961758250a5471ccc208862ea54305040b2529f82460cf294ec6a30c494a6e24284b6a53343dc014810f066d4a5e1c9833aa52b0cd43b48602a46f0c3c91b91e2a52718f433792918e12426c36f86dd1ad91cae268872aa51f048c2a68508a51b1284224528b8736046c900506b8e2a41aa79bc57b09011a7e79b869f0cb53c8e2678f22a5131dac28352878716218a942c363139149a62e3886b10fe49a42f94ed9809a47d2609ced90ab127fe33889fe902f199c3358a008ff331d433a8c12850f0a1c13c80048d2f070406d8f1c800f1afc064864b05a612140398007102e1a5a003c7f90f82001c13b5283846640fc7634f7783fa092a3eac1710faa019206bc0d700b2074c7bb448d891a0eec200420d851e0a2c106865aa503174432e50538cfa1744829527f8d3a1972470cec111a223841b388c4a4fb0fbc34590d4a4f7175c7ff52798a5e401c4735275a4ea49de76088e0a4eb23441b1873111a9401e2be9006a4e7195c225527182da3cea328c57d0ca149be184838706e149b675888ec8f370c143cd47a18f421cf2935c78921f549a64b4821104de0af2933c8a3107e44527fcc3951ff13ffe3408ffea4cb0fbc86a522d8c4242f28d5c239046e469e1cc8ee09f7b19ec9164a858f122a126bfc08f1f792ef61cd8d7e95a719a45de49698cd2469a3fbc39b0fed212e425896888c32b4c23050db8d1a46aa7aac6571ea9431633490daa04f1a24813407d817601f2113c68b044d40fe1c9903e8a7315d429c50bf8e8e43123dfc709217d11ee02987be874b06d41d2400980a6002223cc47b0ece11e2931c0411dc949862088545086542663849098a4bf159444d525d8e5a1ae43bf525b8a823cf2792c3990ed90dfe06d8f24820f1dfc173810706fe03dc0bd5259842217da92bc54b2285402626886d29dab1aa48044adb8c6e3b52170c2e121110c8e44d884109f6427419183d115b63a1a92ad25518fa19c460952558cce19ac60a41e38f2216dc2e081e31d59494e0a1835aa4a304ec1ad524f81960252926c5d307ce1802918d231173215bc5d3516fa2de2aca805c5632015492e37f86f706b11f563ea87a4a493187c38152478b0616ea922c3bd21a1490e39a862a844f17541138602925b24b414952418d361a9c149523f8baa48a291ec2c105860bd4149523b823a07a42a585bb03463f24283517f846245fa7a9cf53155548e6119923783fa05ca91acc2b15613a061398e80a0d70c3c83552338d42485c36942a784e60a9a918c5630aca2e52917c3e709ca142a916c69b0cb948ae3af81ac97e748ac613856b17e548ae2b4856f180d48a63418602a43b074c1be521b8ad216ba34ac3bb0c96184c34a51ff816a47fa90bc2db05c2197290ac2db05153d060588f40a4070b7c17c51ff81520be28fec1cb03013f760118fdca3eb0efc014413381c604ca7cdc3871f3547b61e58448a2eb016c0e780f51c9a051a540c701066d13a63888a810e2245d427451a98e1a46a28bfc39b22fd478e0a0817320724376174824c95030c3c86e47418e822a0460f517f9d2643dc8bf51df8e6a434438151db8c961a528e8c8790c99) (ReplayFast.packedGroup 6 0x9946c052799d76072c1bd41e583ca16e2930c1e50b7548862b4856d1209480607b8178a3a3269476b89ec8d4319ec90b86a10d9d3cd67028e471bd6385479a8db6855319ac1544e918d063a423c6c5cf0d461cb43c686248e4b138c39251c5882e18028d0c57903d22bca715c3eb1c5541de2b59076a2431bf437c929c8b5f12bc2d7432389ba0c8a88ec4dd0a6613ea6ccc3ef16e5362e6cc8d8aa21f15e47cc50ad87de4582851c5750a9240d2819c4390cd644742ab478d8f121e3434184170d99405e168847a9d231e4435191b89b371a3474847fb8df61bfc3124743854e09cc8e887fa8aa7154c3a14d978316366a6c3cd971b0d3e760c381dc9eeb208c2014f6f8e5a175c9614f6b87fa10ba777c689202d35be37b86fb252934f6344860099f315ec1fa9121204d314e3a3866b0ae6218a5bbc92112ae42b448049b3948643124b5c9730ad2260a4a1c56d0ad225aa4a0c94316ee15b44a049438ace15844a14923924626ca508cf9d1357128c224497f8582033c049497992f225fc2b38c5291ef3ae481f804925a11b061c8856d10c5034629a80d089eb1b0427a89ab142113d669e8cf911ee0d9c1b183290d822304387810511e203f43b187650ec213d447e4d3d99f23bbc47bc6c101fa1c3c47b8bc093571d844d544f5835a13d42a28d1a89eb1c4438a84f48ec303f43b04cf98e2a2abc36080fd11ef1c3c38a8ed10ec305043b048ef87ae43123b0c54502c11b0667c870f17821d6447787610dae35bc46086c10a8a3592360ccf911de23042a28d3d0d8223da6b7c8c10a8a35ba67ccf6b11de23043888715155e2ad42a28cf9157618f46b74f6b91de3bbe3ac876106ce3bbc36b89f29ddf0d9c38889ed06ce1c4c4f288c1064e0ca4949863d0ad235bc2a2854f176d33e63ac87610dad243e026823891df23bc4874af187ae269a487c715121e2aba54dc8f51e1d243e38788f1a38a2f02477c0d901fa1514475c6ef0e1e1c5437a8ed11dde0174812890f11d5230607e852f01a233e446088f111d723bc47549ab8e1e1c4c38a89ab24422b5a4d5c71315e21c4c38a8a9b06ca26a2475c8eb0e1e1c5476881ef0282034c0b148ef8dde1bd438787150de6079c7688141204a3bbc8f4852905d2129447748f199f21c3c463c715142226ac77148c199f214bc38786f3118e230493c88f09d4f038c09a4cf981a207b429786f50e1e1c5467c8ed1121e40926ffcc2f0432284a67cc0d103d24b5a632c70f0e2a3b42068c52f01fa03440b344f5856e08d2068c52f01fa1c3c38a816101a228440a08ed081a313d40688c65084a3542632c0d11a1214bc3b187590e1e1c542e08d69188b169c7714c178e221c4c38a8a05182e08645644c3d8b4e3462618c7110e261c546108a0904322b323f7c7ef0be130b62978d071a06168c2d38d66985311bc1fe4bcf837a04ca57bc5c5214528463898ba4935714dc5e049118cd24682487c90f0dde1bd437988c723d23bbc2c782e9016d243e3b1875903ca074c2dd48e98b323c3a34accff1a1633ec67c86951a01239e297870f0e2602dc47488e711e1241e26b88d291eb02cc3ac876109363ab2477cc57016e07346ff48eb8dde1bcc0e381c30a4d23a646388e9016d232e3188c32919330b43198c30918f1bbc379805b00be14a2353c7590ec2130436684a70865078e3b187590ec210f2068c52f0ec61c4438787610e2a03441b086a7119226ac50e8a17020a14dc31e8907142a078c50d46a78d4e1c3c5e041e3a5b213440f146a78a5e1d8c38887590ec214dc3218641187a3114477843d89a23dc48198f7486c31c3c38992db1835034629788c706c223ac29b80d1118e1c443878715087a04143a289af0d4e18cc4d8443d8e22243431e863312221a9c48740d18ec61d6447a8bcf0e22232c51280d1087923d607e86ef0de623d4294805b0e221c3c0688c6f09a210f451248f58ec61c443ac88f503d216ec290841f02bd23d65128411087923ae1b0870f13e923a637787590ec21bcc054840d09823ab4291485b89aa1b5a068c0fd0ec61bc437787650de6104429485230c4a18ac09f80d086c314bc1b088e88d4f1bbc37884110c4a1bcc29184a90a5207443ac87610d4e4b7c8754361918e18d4320863f01fa1bbc3ac870f0ec21c54379836111ee3d1c36686d710b62bdc47a8105131623ac508840d0952148a508c7630eca3daa42dc7590ec21b34378885b24c21a940378a1091ef1c4437886ef0e1e1bcc47b8c6f0822498429485230c4a18ac037813f09520bac05b4361918e18d4320863f01fa1d8c38886f10dde1d9438787150de60d8447b8c6f0e8a104408285290a461894315898d027e126c7b7436181fa1c4437a87590e1e1c4c3b08715098213542638e0f14222bdc082898b11d602dc1b086cf1ebe0b7c1ae8ea691d71bbc379813f03c2149c475852886c31c3c38a8af70dea02dc17582ed06ba0d845a64a118de21bbc37984110a52189409f86a7016d23a64748a1081a312a417590eb01a2315c0d640d181a2032c2194a118e1e1c445ee48eb8ec61d9490087590ec2057c6ff841f039a3ab2474c52f118e14dc31d864311d223ac02f852f0c761c443ac870f0e261d842088c6318de284496c85931d5923ae29787630e221d6438787130822318c50885b691d31bcc377852f0a46)) (q (ReplayFast.packedGroup 6 0x4c389871505ea1af4414883b0fe2347425083b508a6444404684b7025a45742458ccb19da34847ca877b06da34421dacd1f089214ac2268027076a34547de824d090e100c3088d0c86c30a5417a81370c1e00cc1e887630d0e1af42408361197a32ac156865900ca1eb441d87f1198202b42548695089232ea34ac455253502b63788cc50cba122c05684b708aa32ea1b0c013052a00cc34a83611a311a5601987130e2a019444c87a50306063c3d8914b006e335a307c03319ee340c7998ca906c300dc7d487b2826f014437886ef05ea1a1c35e86cb044604dc67b8cfd1a163ccc15680331952196467d865d05a60d8468284c7083a2bac3128d01212a116434a43618d96342c1698ca919fa14bc3658d0b0e221c4c14a84c709822bac7078f611a0206bc24784590f5d04de11186cb0de21bbc17a8687052a0d84313862500ba12647b0841d026e344c79981fd1faa32dc0248899031e334a09bc1af00a21bc40198137055e0adc687865d1a420b4c2348d170f56019209bc03300c204dc0fe8ef91faa01247fa4137835e01743b282951a360b04655820500ca226419f87a3030e1f1c676813d1f16338c68e8511026d0d8636580510de20bd4343836100ba42541269097004e07c4687865d0d9634841698075052a131c2608aeb1ec2345c0d7864b091e1fd21b0c2230d960d84307801f002a3f52307c6cb0d0e1bc41118361055a197417a8f330cb2014414a86bd098e13042258f61035e183c6a88d7719863584698803308b2123c88f460f8e1e183c6a98d33198a358c12f881d08b227bc3198a028c1f183c4f7825f1a4e32b46918d2b05a60ee422c91da8c1f01443078cad1a4634ac7d382d30f550d8638887131a3e34846868d130c1e097c5168a0d098e0f5c4fe42238d961c4437886ef0e2a0bd426384170c4a03ec126890f0007347c6908d151a1a0b5c12f800281f71c4438980191f0d004e17a80230dde1bd400980e90e2a1c3c768835b049a0d6400e8687105d00ee3e687a900d1004e00980610dea1bcc01d813901f607040ae409ba45a1b3201dc7150e1e00ec07087150e22455c0098223003a3d84260809b0906009400b87590e261a1c35e83611a32332c671802f0c8a019468a87a30f5a1f1c41d9127096e347422984a107fa345c22a8d1286c3038438a871122ae004c111801d1ec2130404d8361002600c42418061004a005c38887590e261a1c35e864500ca1eb441d84b708a63daa1b0c01301c21c543889157044600747b084c101361d6417b868719ce0d843d187c70c8a355489392c31acd191625386cc86c34acc009409b8e1e1c5414a809b018602fc05c8cd71a0632f40a882af19ce34e4768833f02621f1c68c82630fd1088e00980610445095e06184b91e960192111c7150e1e00ec0b141f38e1e1c4c38a81f3044614c429a8ad6844707cc387871515d230c20f9c7110e1e07cc618853318ce086451541f38e221c3c38985310a6a37fa0f1c6ef0dea1c3c38a8d8080270bdc1118715003a1d6438782f50d0e004c36681f30d4a02dc09c81e304ae3b420f1c7590d9a04e4352801d00461bbc37a8f2f06c2078c1ac801d0e1e1c54755908d0c2711ac6168ee288d71c3c38a8d651a0e3b8a1b0c1390dde1bd4379815906b2072c07d42578dde1bd41ad41f385ea008c1268c650dde1bd41ad870f0e2a00ee09d8ed080271c543889157003a008c37886ef0de61b2c20f842509a2130426384290c4a02dc12681af027214a40098d5119ca351c6898d4d1a4e191428982571431004e37786f30a521bc431287150e22455c070870f0e26004c68f8ce31a363454322851318c60d841eb8bf680271bc43778625007611ac6328d7719d23564698833f00a604c41db81f30c261f3446e801288d717b423586458c8a183c3088d5a8c8b34cc3068d2888d71c443878713145a318c12b8d2e8447005c38a871122ae038401280230e260bd435e8c8b18ca0cfc09d8c85044632643658c9f19421e5c64481b302621f3c783887709a2131c1fe8c930bda11ac1268c8d0c1e095c453446b993e1c4437886ef0e26182c3128645083a104464d91d508d6305a3cbcc650276007437786f5098212ce846835884471c4c38882231f1a114c96884ad05ee319409d8c85067e038400e87590d0e1af436682e1193a12240df81310fa220ec25b84b3017a16846408c9b011e055c94a4223a5a212b4632813b190a014c19f87150e22455c64580e1003a008c3ac8687052a324c01d8c9f0d9a17b41708c9d037e04c43e487b10fd600dc64082af191e01d40fa879704460edc12b8c95245a3232968cc89018e319419f82f701c20bd435e92d901d203ac0868c85190e06dc09887d110764b4464e810d25b603a4063801d0dde1bd43878715096e120c05b81d325bb0d6476852db804a005c388871308a60ff40498c9308b6320296cc4ad05ee1a1c9618c89095a1d8c3ac85bd193a169496bc70f0e2a3b8a574c53315d14b462448025002e1c4438987f1096e114c04983fd1952116c67e52c3803a1bd43ac86f31d5a074494ec1cd01f54a5600e86f50de64a4c0e181c101f54a4e0f7854f03c541d684b9095058111a623484708cb3009c00d86589c3b0cfc7684d8186b63b42050c2d320e9003e0508009001e10026bccd811c3a09b46bc4d8184c6) (ReplayFast.packedGroup 6 0x335c65186cb00e202e444c8fa719ba060c3d1801f199216d466d8495005a331c0dd87b705b20b5c6688ccd038a01745e481ee805b134481e401f830601c40c38cc7211e33440da82d90f6e12548ae8cda80071a1c3b2800104220b0417b82950006018437786f50e1e1c54768832904c613044618f63027a12cc0ae40038e1e1c4c38a8cbd1132060c0c7818b1a0633c481e832909ea098c4db89a90a9e14cc6b24001805a030c001802f055a196400082f50d0e1af402f806b003e32dc40a87ad107612dc2418489090e33048929088803f1a1c016805f095a1d643668003005e1c4438a804d047207f46568687005a12b43b18713055a19641fe847d003e030c00082f705ea128c6618f891ec2423412f8ca5035e0b5465a406b8e221c4c229806b013f01341fe406b88a6030c256805100c21af465b8455102a32ec3d187ad107601ac40f8caf00ea1bc432e8cc5015a11c424582d3198232e425c87b7076e162c200406b894610bc21a844b0a8a3ef420a405f805a000c01782ad0cb21c54000806100261c4c17b829500be01ac22d88990306452c669818b19de1cac81e406b8186194a02fc0c30e221c4c026806a805b000c01782ad0cb21c443898295005a01341fe8453098e32f405c8652805b000c00082f5005a017c65e86cb198a12542498cc1224a3f5a02fc02d013e00040178003055a196414a805f0ca622642298183089e00cc36585b50142358c24a8d5e8143123c22c8d528067352c22c8d5c805b000c01782ad0cb200043788687005a32f4365865d006632ec2638aea80671b2c66282ad0d0e1bc432e8cc3195e1bbc17a864b0066222465c86250c1a23cc04ec4c11ec100ce3778759038a1dfa016c2950172194c001802f055a196402886f105ea1a1c229802d197a32bc65b86cb00ea00cc661865d198a2bac1698cbb077201943d1881f0f6e41940d78889197100b62298003005e0ab432c800105ee0a5435e805f089e027422c8d4b1a6a1b2c6a9802d00ca1e8c40c80a0813b00b403880511aba34dc3658d6305a6019444c87a303061edc0d784d103dd017e01682ad0de21a1c14a86471f7a197484a86cb1a5a35a469c81fb059e097c13b8f571b8900be001800100a21d9417b82f50d0e0a541608cab00e202e401680650ca622643d18183005e346436582230b6a34846898d1d08b2125468b84971f12338c0df87b705b20b5c6888d0d038a0174839402f800632ac01680b900ca1eb441d82951132060c329845300021c4438982f70d7a115c22d8d171a260efc01783fd1a2a012c2438ccb0972062c2cf903d19d900be02f84ad000632ac016868700021d6435e84190d9a346c1708d1d0912168412b4003800602fc04e82b7055e343c03a800105ee0bd434381370306066c0cf8ced199600bc072805f095a01443ac86cd094e0b840328fdf1f12423468e87a3035e338c68884890f8e1f4c3db816f074604c209bc00300be02fc04e82b7055e343c03a800100a2004c389871505ea1a1c35e8021199600bc0e08019011a011c6898137094e0b849168fdf1a3a343403281af09120b3c77f41379a1e1bc432e8d2108e2122c68b83b9026d070617b80930006017c05f84ad013a0adc00080130eb21a1c35e81f10d9a12241708d1c800702fc256809d056e0004030801305ee1af468a81c1000610ba010c0430259000e24382b70e221c4c02380031a2e07c41fe8f1b0042060c0cd819f05c233b46658d1d01ca00bc2aa81bb0fa907c6389871508a6023c25b812d1072332c3d3802f00c9070605f84ad0eb20de2001c0470e221c4c001413788aa1a543258837105610fa05fc09d056e0abc68780010de20bd43438d190d96088c32e8d2105a602fc68a8493026d02fe15b82af1a1e1bd43b281c0813b0adc1578d0f00021bc437a876505ee0bd4343809d013e030c68c86cb0cba348405f81370383017c24c888908d23f5c84681c124f2345c68e8d111e3e33b209bcd130d96348468f86bd1a2a0edc832860d104e216434c40bf8e221c4c023847301260ff4260802118ad000617a8001017e02e467b8f33195100061b081370e221c4c17a8295000234646a58f33055a013465e865900d7446c329400186c204dc00987130e2a0a5400083b500d633f465b88990306063c8a58cd280d70ab432c87630e221c4c3438295009a0ff4229847d00d6194c654406b8e221c54026823903fa07c400f8713055a19641fe845300260a5435e806b2296194c6578cad19460b3c01780650f461eb43f9883b04ee1fc43238eaf198101ae38887130cb20ff422987630eca0a540c181a9113232b430788390f4e01aa307c6bd0fe212dc6608483039a3d821dac7130e2a33dc6898cab1132060c0c78ccb02e3012c096400186c21c4438982b71a26011c0008003877e30a2000c361056e344c02382af1a1e01d467b805100261c44389871505ea1af468b8485076a0194000802f199604b40ce8183011e33b478a80fb07fa06c468883bd00061f643e0817105a61554690877b1a39000e68a882910763c843f8860b1a3a09343bd8002876b12143d187ad103e20ec89d84b71a36114c20c80fb1a2a3c8468f860b0c2209346864361826e0bd414a86bd07a200cc3078361056e346403287a70f5a20e41da86951a2d0ed615b80650f461f4c68c82af1a1e))) (q (q (ReplayFast.packedGroup 6 0x4f425981608057016401087630dde1bd438787150de605540a5815915e63414768835b06b201a467b801f0a4e14a420681d31ec1008638787151c3a075c015802f02ba0004017802b190a018c64c8c6500a200cc02e80130dde1bd43b2875905ee0bd4343835900d6027483a824d0042009c241854508290276123809a80d71bbc37a802b000200bc6328359190a018c64c803300ba004c3b282f70d0e3254243802120ea091c03580491fa901ae0198c650d0e1d9483a824700c601743ac82c100d61b32010c1b3018e1c4c38a82af004206746478183190e01d40738f1908f61f2c16987e31942077475585a5193900be02881590e1e1c54768803300d20144015806300ba1bbc37a82f70d0e00bc1ac406b8d4a49041d38f60805f075c3b1875915e6108421386cd005e3aac05692d7013a01aa056c70f0e2a45cc77140a19d5601aa04ec5a519ae339c6aa851509e901ae13287110e2a336c6a783290bda26ba017c70f0e2a346477185a5005d01a6020806080570144019800105ea0a540a98c65029a0d346418c91036a01a46458f3300c23204015912a80d31c5419489a504ca327a031c0510066000437886ef0d96107431290950852327c6508c951916183413289ee80a300cc02e86f10dde1bd417a805100c61b2c034841f098218947b0825107620d62034c05d18ca04f404e40638eb2075c3b185c100a200cc02e806300d61c3c38a806d00c23b440a0806880d71d640eb87630b820bdc632846b027a23d47b0406380661bbc37a870f0e2a0bdc34392dd03ae018a034c70f0e2a3b8c00f8c3c80cb0174755842b23d2017a031c7590ec6170402e870f0e2a1b34755861280a3075c028816480bf129c02f40618e221c540fe823880bf48b43108027082900e601c8ee280a3016c0008c65027a3d840eb870f0e2a326c01884c1188a3262019c1e305ee016c38787151da204f40198f60807744f463840398e1e1c4c46080d1006f14c45d9403180b61d8c3ac85c10b76130c0e88f60805f3aac68e400d80ea405a001c5951e1d000638a87130026000c006802d055e000438782f705ea0a547688263006e05447c481c3028200bc0c1819b03d2007c69d8cd919e607d41108fb50f8a1fb2017c48304c600c43b1875903de167c26185b7094a00e478d845300d212d43d287eb005d00e6030842c806f1c543878ed10dde1bd41ac835b038a3d7c02e80338dde2a6a016c19f00410036006876315e5003600182af000200c403080130eb21c3c389871505ee1a1c14a86bd1da2098c006802102ba016c09e8f610906130403486450f4a1eb43f5883b005e030c25b84531e3610ba006c7150e1e3b4419f800104c6000c157803100c20a540c1802d001a05740ce803319d6338401d8f188067098c018803319be06c4785403383663c2a006c2630062053403487a30f4a3c5c3e187eb0066333c110800d007100ce19f8263006207d47818221199a33241a68fc719a100be69c8f0919ad00b60c187150e1e3b8c00082631da2000c157803100c21bd43ac82f5215e059475d805b027a05047b0801f1a0a34ec0168fc71aca350c3658f791f7d00b619f86ef0eb2030c6838063095212943d18f170efe0d346978d730486355a00fc70f03e6231a001c00100621d8c3ac870f0e2a0bdc3438003095a030c03287a30f8e00b400f8263006632fc480802f19521704622402f83d21c543878ed1067e12b477181f30b4213d46608ca3038e05240f78ca5033200ba019c263018600c403287ad10761e943e1871511c200cc654815702a2328c65280e3007100ce25687590d7a1fc47e38cc1196a074c756402f9e32329a00fc183005a000c0618001006201943d6883b0f4a1fac3e184ad0d0e1d9410882c100261d8c3ac87130e2a0a5435e8263005e0f4434a8481197600cc651812d0036007a019c7110e2a0884194800d135e2bc4085402f830631fc38787130e0a1c5465b81711946088419484f5001a07e40fb810b136e15c426e871b0a6642ea016c0030186000401880650f52202c3d287b1095a1c3c38a82950ca6226401b845308ae060c7688263067e00bc016832906d100be38a86870eca084416080130eb21c4c096801b0096007c6a4402d852a000c061865308ae114c000803100ca1e943d88037095a1a1c3b2821105821d646698cd5077e007e22786570d99000e34387650002084416080130e261c5417b82f5052a000c00f802d025a005400d804b00be02e432988991f4e1e8c019908f00a2061c684802f19f90146677802f19e900ce22980b900e201440358d411a0600cc0da8187089e33c432b915d1ad6359c16c84950f6d01ae05c807100a21b2c0358459005e35846848d771a8a125c0c382d9036a3d8c67a87b7039a12546ba402f8e2200ba035c0711a7e354c67e81b505b2061c3db8cef092a3e2c6a7405f8e2232dc661802f84ce17b44f6402d80621d8c3b281830352226465e8ca90d96330c133802d1f8e32d2016ccc519861bc4377875903960ddc4448fbf0c4a32e47c5860d1199007e0ab8149005a071400f818303d2226465e8cbf03e61304473401f8e261c5409680150096007a016c6ef0dea1c3c38a92dc803f1d8c3ac81c520e607bc2618cbd0b6e02e432984a10065000e343876500020844160805100260bdc17a82950006) (ReplayFast.packedGroup 6 0x1d2436d485986364602429c67b226920e6343923c906f19a4766482f8cd243e2415c56d1fc50e9606283a4904f15e491d42998e8e0a6240fcf69105d207633d92328f1f15dc3c7458d8aee2b72141c789050504ce2c6813290330124772481581763e7223dc24f049a0cfc162847a901705041a980ac900f1be48a741018aee1a24262810090071e448f347f59d92191c77947f38ad60f5c29b92c48fe3048c15246c98ad22a1c24b46318a9a40d200fc4ad086e007a2d7c4db0dfa301427c441f8ad616ba177c2ef095a1b22121c5c5048618c48b4841e8b9b1a1c7e043db8b8a17341ed446387a2118a3f6c68310b51fae4aa873d0dc6439a3f4c4351eb210ca3ecc12107e21422241c67109051f56123820e8f9f1c2c80947c987be14123e3c11d02cd1f162a781668f87152c803415b95aa056a3e0c73120320c5c1d4902e8f6f159c0b688528f6715bc90447af8e22445a3d6c49d03c51eae7d981e311651ea6082857103291e9e2f9880706551e9655d8b1f06c62fa23d1c7330a511e5e33492108edf4a6408f8ee085570e4403d85731cfa0aaa3b2c6ad1fa6198c3408e828eb3175c2ed82928e871744395c3eb22311c3e2bd85048e0b01d43fa46f39fba452a374c639230517d6144820e86570c241c3832a801f0d641ad82e9001d021621c80850be916ae01e815c8323215442788b710ba06442d544e9861e13a20cec67d03391b2e0a08ef70802434491c46c38e960c3444b4615911a21cc30a46bd8cee087443388030dd217ca12dc53523ed090e298824284a7096c12946a78dfe0c6c18c90cb22311a6639685950d6e1df234ac917071224fa32cc39114c5195e1c8838b14b1194e3858e4e8c8f0ba47d24097819a025a322c74b250d184e22884788c1f034c86b460d8e5a1e022f6cf270f0116d60e782e9076516960e281ef014e0eca13bc27304ed167e1dd8c6e8b1f0f5c87c458b81de393228ac58f0b721264292443b861e41ac21d4503a01e08b413144f58716407477444c3873208b4816409381d605ea021c04301250b3e3b3876b059e411419d44b78e2a43dc38144b58a8a3e0a259c69d094b1cbc3c4877e84bb198416084a321fd096e12e8d7884a735e412d82531af90a46013828b05220b9c48a44978a6e255224ac023002e08da247d00f0c0912263408281072a0b02241c4af0d8511ae34287911cf511a634e877e88b304f418b91c288af0e6487b833a887f181430486ff0ed20cea20fc3d711d910761fb912e87b3173c1ec440d861e047c19c44038bb2104c3124401809201040b143bb8c060ee63b48fb6876f0c3c0b943b5882244221d3c39920810e8e7a6848086f307b42df425584aa0dea1b6c53f0282459a1b4c53f0a490d86250908683bb07746d78da5052e36b2176c4c51d410b860e6913685b31be4380835885af159433584391fee42aa16ac78b0006241c05b405d80ba06ea167c3e707f6140c81642af87320c54089904085471c5479242778cce4862133c3e91b7d098e345860684bf1bdc37c8ec284af14cc121425187a24962121c4dd07ae15bc27c42238d020a043304221845604ac19d420b92d615c42b68c2683f731543b78c2683f31d243858dd683ef1a347f641f38dfe1bdc1ab41f18ce61a442e4874283c70bb484541dd83ba38bc14f8e2683bb0a8c14d8e2083871d7491541c18e6a0d620dfc311252d06ee0fe8082835f14d429b8ba4833f3e148d38238801f081c126400b87763dd2004c4870366144c004800b001d00260d98513001106762e8860683370b7c76941998e620d620c7c5d7256d05c630e86230e0505be30d924882b74414762838282a71df437b865a82a3027421740098012100209bc12f02c1042e105829281f7175c32b862681cf1d9c36b40d18fa220a420240c38a2a101205fd07d209902e62538414813706f404d40ad80ba0d2c38183c301ea39ac27640a18776100a04ec0591ee5026e03a82d100cd020e1e1906c80d712848264069827a0d62032c39d010606b201cc789016e3b54787849b0da500863a38020805700ac01c8a3e80c71da419a4051979a14dc5d5403980560e245504033872a49e2018cbb312b2041455e402f94ba298c29b8a6c805b434481c402b871a0e1c52a40218e921d2c5bd401f8afe11da009c7892571000637786f5000200ac632801306b6016c0108c8903863d8401786a6802700ac00080211912319437786f505ee0bd402e801309823e242594013805e0084000802b19123194009875905ee0bd4343801f048e026c018401f993631943b186f10dea1d943ac87130e2a41d484b9095005a323c6458163190623ac00f832903863e241a685b703d232441bd84a9094205ec650865d192e321c325836d155100c60158433005f00ac00080211912319437786f50eb21a1c0ab815119060d6c1ac8c8500ba07147b084c109ea191464a8515193a12a43ac86cc80571c3c38a8ed1005600843878715005e00cc0a78031199200e46824033805e00ac37786f502c20d6c1ac8059038a3d843ac868709821b340e28f6109821bcc17b86870d4a01942519293217a3fb407d402f805e00ac02c80210dde1bd43ac82f70d0e056c0a98cc919fe33841ad835900d233dc214842709ea1b346848515014100be01580590dde1bd43ac86870842107c36684a71ec2)) (q (ReplayFast.packedGroup 6 0x1d478947cd8a52109c20d842503fa01641028ef904963bec8aa814b1ce20b1417584910f9a37c46f58de71bca19246f18de10916031c35f8057036a01d441a47cd8da21f3472c8e531c7621dc72147cd8da21ffc41287cd0a26399472f887786861afc58f48259c7e002472047ff9c8e0024724452982aa109c20d81fd00b2384c70b814b1bbe144c2948efb22aa39c470584910f9b0d0c5894529884e055470b841b1c26052c6ef8513084a3854243804100c207f402c87cd1186093485e8e090a52386436887fe8f9b0cfc3058735080a20943e6813501c2215e04190cb066208e2423c847033f07f4020819e908f44fc2e7841b0c01204677087690c01070684a814b0381203e0fe804100b20e548728edf047200942e9868b135d14062808ea88fb715942e486912065036e3c5914d0b76036c2db47a78ade14cc43b47618446128c7ff473f816611221e6c56b07991ca60f680de870730fc6368c4f0a6230e212ac2550705113e25192728483081484b87350482113a386ce1f1b460a6c71147058bba177c08846f58e263e8a324cded0b4e37aa2c4c059007e4b1a2c3c10d034515668c885710ade25922a3c703066e03bc04144f5938a273429b89be89df1a2c4fd8227219512d637d86ff0c4d126623e8f4f08ed10f621e8c0d0cf22a3a21ec6770cea29ea184c6770cea296a042c4e102da0212168c76b0ebe1da42a7843c84cf128c87e41d9a5761bf481340f78a9a099a00ec52f02c1005600a84990ebe007439f8bd4803b00743af80151351007600a86f503b22ecc3b590ad002a1bd45ee81d91766007433a80f6803b1bd400a81d917661dac00e8be3054a03f4168863513e90b4600e801517c6171414a8e9f06121e9c0fac21913e907663af81d90a5e1ca42778309002a0e741cc875f052a3a7c4ac803102da13d493783a115ae1cdc2a38c1d10ae1f7425a81d711cd0766184801509320e741cc829503b21bd474f816d12b10766491875f0e7e137c277870d070a3a7c4ac88df006213d4854819524de46dc41e884705a221343ee88090ab23f9425a832b0b0e162432481d903ea1c122d1c66f21850c2637a83088ab71d243a58aa487471c24337864486e31c2448843098732005455e40ab8ed61da41d1401d802a0e6437a8abd093200541ce86f50a86007439983990ebe1da41c282950e1a3a7c5e58bd50e960c240b680ab00622ecc26f84f506e20e842a38c1d10a221544028841065613f41088e8f116e17bc5ee45478b061e0227ac80f102221043ed8855215212d42d18c1c832b137c0b6874b03f2404c2d184f48157005437a82951d3e00745e5816d06121d2c24c870d073a150c399875f0ed20e1405588b711622154406837107421e043bf85830d5a156c5f3843901ef3e7c5d140ab81560e84937881101ee2f9c356877d1fa6160c21b8ffc81ef19a43358bdd1746173c87a40ab9de61dfc5f486ad0cce2f9a00ec39d002a151c4ac40158e720e643b580151da214ec47489fc802b02ac00a836713ca065400a8367073a007407b873907322a7c42387dd0ec2075c76888e78a8a05040b08a0d004613ac076849123c51d861ce8ee9120106566158014825b19ac32940ab89320e6439c8ee280b70fac44c401d872a239c00ac49907320e740ca8015003a016402d80ab02ba059429e812c832b0e641ca8aa10ec212641cc839d124e03dc3b583850a8a2acc558816d15b627f45568a9f107a211c42687dd183a06542c181d7203613ac5064adb8e722b5e1cc8ed0953f14dc85449fd89c60a948b0860f07be27f408890d1041205ca3b0c399073a248207bc499073a0e6456d8ad70ec203dc49047618e723b8c29b91b481ef03dc0eb8761153d2aa63568fd281ef2a7c1cc849915b62aa407e839d072a1d7c558816d028203dc2a281631bee01bc0f781c5257103de07b817d0396409254fc39915b62a7c54c4adb873a2b6c082919895b746f456bc76b01fa0a92554c395073a1dac1cc80fd127e2a8408282a516a92a7e1cc833f1d112a6e1f5819c94b31cbc2c887811e7a07142f64a2d8822230250cc5251d4a47124fdc9fb0c0114a639b8528941b05040b092a1007e04b24fec8c1248a437a4fdd00f045e18224d7c2271e5126a639f8bca92d715c40b684df18264aaa494c9010c86255a24cc54109321dac54f491598de42c2294c529121f0b6417488068f57434448744998ebe15043b5859120f616ec6de8fb3122a149424c87aa922b0424459490f8e6e3c1401649078ad224a247ac66f158d23ce37f831b1e5123ae4fd866f140110a6214848091d349d488948e786ce273a37ac75f0e7d042e37d86f50e02042a470c59920f12376356907c81ef03dc0bf48158b0a1ece25782d68223044409080288f5b06c440a47658bae1d923d4c6750f65036e06d87ac896b0e3c3d444918e6612d2061c4910185002606380088e4b1c4c39242a78cda0a9a466c56521551a7e33d869e918f1a247f3481f8a922ffa3ecc81f1de5183e2a687d886f3134c1bc45b580b2183a1a6c34d0b6911a63c4846891870b7412644038e66100a03cc2b300f108861cc8220842715ec10948c18a7a493a453c67b24fd1a663c58698913319f47d648898e5e23a2038c071255107260e48f0090ef1c6456d41078756041a42ec05924c5216e38590ba8db7) (q (ReplayFast.packedGroup 6 0x15e1e5906a806b010c19b876921a9002e34682ec800f001c212804103fa016400580351186455486e90bd0da2154c63783e121a20662029c78b0efd00d601a805700b201bc00587350082106c02983e121a201c41ac86b703c501c602c804103fa00d402b83e121a2432c005842700ea0582033c5330a6e285202bc0590082106c01a80530c361cd403081fd1f0a08e48d583990662151a029c73503fa44fc3128f85047217641cc876e806b106c020806103fa01641258e7105d61fec6088041006a3e140fe804104720e6402c8025253100d620d81fd04960bac01a400b883607f402080590296002c125915505d61fec01a804383fa3e1411c8399066d00d62fe91d8801b0d9458f400ba35604ec865400997b62fa432089f2800f106c21281fd008201640038009001637ac0068e0501e2432c7c2823907323b8419b824b22aa0bac3fd400d884a01040a78e151b8e391c0da8dd900c207f40c2800d1b6e032c01a87d30fbe076c0628e3f056e3ce201ac18501ca22b47ca8e3506d60b8c84b82050eb2202a006c18501ca02ec01a8f0d0fca1ed2005c00700860bac7bb819f00860bac7bb81fd217a186c305861f001a014c20d8427000e002400584870082018402c83eb00ae432c8088133015a36ec6f48de31bba028406488210f62019c6c782b30079019e01a818b00fd015e1f0804305d63ddc0fe90bd0c360034029841b084e001c004800b0082018402c90cb00ae03d48ef4057a17a186c305848700ae37a46f18de1026601dc05080c9058e377441180671bde06e43bd8de4808700340298009000e109c212804100c207f402c86d100e2010c84b91ab0aa617f41f792812196404409d8ded1bd2378c6f88de10c961afc63e8c4b0a6630d2038c00703fa092c77d915500e21d7c92e4071884e1c9c20d87fb066e3b42029c00703fa01041df805300e608141259155016a01c47c2823925a60e64225846f08da0afa038c3bf00e101ce1df800703fa01040219097049a02d48d5807187d64a04225405385d63ddc13383eb033d003677c909500861a8c7c0400b884a010403080591ca639546ea8de7029e371c7098e43018e169c0da81df0fc21f9c3d8883b0016035479c82b7052a01f46d9400b9c26031c0068353069607f471d800b1cb242f40b780f5037500360fe8ef9049638ec1758e590017122c35f84b88013001c213841b084a07f402c812f0012081477c824b1df6455473882eb0f46002c7298dd51cb238ec7188e4301c6122c06481bd06860032005c6d10c16014c039848700e2026c2898405104602f46e78dd10016374a05ecea7179e392c71c86bf0e4e313c1b28a1a8137376c8798e4880e3121c3e887cb105201c4289840480e7376472f8e471cc2144c5e7849301a1002600384270836109402081fd067e00246ec8e5f1ca6144c75391ab0fa20f841f58829091a396c1208267227e4a048b5824c80130cfc0038427083607f402080590012230c84b824d21ba42f405a91ab07c20fac94090cb089603840398e591c7638c4721848b019206f4006407380e604d40988513037a3922039c48700a61f443e5882900e2144c2468e331c7a002c722407180a6390471b8e490017032404d40098016109c02c860b049201c424380730fa220a400480c3080a144c70b8e6301a60d82039c0430c360cfc0038427008201840fe80591e3246ac0398ea70a2604cc70340738266370a038c0430c360924305833f0016001c213841b008201840fe80591c2639546ea80d323560f842ff83eb01de04cc70189ab036e3c643e888291ca212140718e5500b201cc288807080e7038c72a80591ca201cc038ce5709521dec0e38fdf00e202f46d9413387c2432c07c91de81df0fac1f08735025e113c47990cb23be39441ac80f9090a3aac7018def1cae1444039c5550b4204ca038c0091c62390c728848500190026243800880871cd400384270836010489f88470c4a3e143b3868d0dfa176428383fc8017109c00381d7026d001e21281fd008205543e6800b025e001c18d80eb0086043c0868075047243741f58fcf1e69010e00380eb01c20094294800b03661f3419f8427083607f4020805902621f2c3f180711caa380c2d382bb0f5a060c6d987950196010c44f83eb047101c607081b3018e03ac18d804103fa121c03a90971b9611ea003c05903fa0104030800710ad002620280a10a263972003c7cd0082154c02c81fd1db214a400581b3025e014c19f8155084e106c21286fb0e6a0d3c0e09097049a42f405882c50da2432c0148f8504720f7414a880f02363f3c82a8f3500e201cc00387ff090e002448a83a4800f39647188e51000e380a039c8251c75002e3e68529084e106c039814b01de06d41d08425008201840fe80591bd6379c3248de3090e031c84a860b0e6a492c7f48ed903be37a400587e281df010403081fd00b20b2c6f290dd069e0d1c041807581de043c1a0823880e71f34294841b084a010403081fd00b2031403a82cb1bd6379c6f2848700ae43741a78347010603ac0778ddd068205bc03981b11f0a37c414a82cd05e50b2e020806100b203a41a58353037501d60a5841b1bce10946f58529059606d406287cd084e010403081fd00b2015c2438075106a1cd484948358742492c7f4885680eb0b8c0a58de10c92) (ReplayFast.packedGroup 6 0xcd2462c7670a09230e3a684048bcb15fc2f248ad8d0a3672151c57705451ac62bc81e9034e07240b046af8d5e1ac405b449f8d5e440424f8fd2899b09cc266489f8b0a3b3a43ecad506bd21de1cd8fee88db1e2434e867b08da11a241acec9106a3bca2aec2732365133621c84e102da13342ae485f8b2e4982411c397104506460c8846a8aaf1a74366446d8aae11b242bcdc10efd211e432887912d1210e46980b681b7036c3be483b82da39da41ac1d323ca0eca1a1c3990a160d0c27384e5045608940144829814e3a6a413c72d0d5a1e122ccc599016d20968fe81810b2e4532411c11d0afa1e2c0f4854b035a170445d813285df0bbc888409b875e026a3e1ce8504761e122f3c39d011e4032160c39d0bcd033e15e82c1019e0c02239c1cb24250aee3f08336808f15f441387c3023a152c0f481330b8216ec02384731f920aea0dcc17b012612540df40db8372036a050c1b90141031e0dc80c68e0b06e43824819837220622a3c1b90a8d04460dc811089df06e427742d183720b423d5c1b90f5520860dc89ae903706e447946cb83721b2a3b7c1b90edd130e0dc84c2891f06e424746a783721a9a22bc1b908ad140e0dc850286c306e41b0458b8372162a3ccc1b90f310b3e0dc82ce896f06e425b443b837210ea16ac1b905a920460dc8f1c810706e4041480f83723b620f1c1b903c500b60dc802c807306e401c480b8372477a401c1b9201d1ffe0dc91cc8ffb06e476f437f83720dfa3fdc1b925311fce0dc8ed48fcf06e462b47e5837247d23f1c1b922fd13a60dc84e88fc306e487b47df837240b23e9c1b921a112ee0dc84ba863f06e418f47d183723bba3e6c1b921951f2e0dc8f628f6f06e484647b583723d823d8c1b91fbd1eb60dc889e8f4706e4749475983723a5205bc1b9016d12fe0dc84be805306e4014474d837239aa393c1b91ce11bd634387d88de31e2439883a91dd6482c3bf46ef90f621c20d9c71503651b8e0dc872f111216447d98541150a0eb45e480b703da16e2151c68d05451afe18b83a920491a7e1088ef48d2f0b94234466384223f822f5c5c50e3e2a4a2f2c1b9011e418c8888d7f0d2e06aa0efc1df0bca17ac42d46498c7a1d541eb86230dbe1b8443e91528c5b046c83142398ade0f5c11c86df0dc221f447646238f52464a310c1ff114d187e37d86ff062611a476388a68c3b172485b42938f12366c377800104b643340ff861d05263d44172877e8c3b06e43c48d9b0002433437886ef0d0a1a74234869f04f61b4c791877c88830e740478d7f035610dc6ca41918aee132c34288030b82110406681a10932006c757418d8b0610820c4c585031a42a442f883d0312206a0c6c18d03223072305c84310d63f822f3c68d011e0b022e5c79f0cde49a436245ab87320cd22d4c2110671162618690be8b0f06e43c480031fd624aa2abc2e5041a12a495645558aae43bc853446d9f5611b445340e588720392294c6f708d1144e0dc873121f63e843be45118046442a25ccf6f031e14ac3b244a98df247b406a8fae89270e1484e448d8bae1ab4331448b8e5a1ab48f58aa885ff485c06782fe890f1d3437191770c66439a242c1b90ff911ee356927a88db1774946444f8d5a438a225c5a9090505d60ba8586884f175c356865d0eb6438a210c7491d1510161f1870e880706e4092913085b7036416d830087b71e448dc43a5848e2d3a0c9c19312a90d4e36e86e50f410d3e116868b22c90d2e11682c2868f1a1437a4343858a0cea196c58507161eda165c2cb06750bce1c58d8885c739fc31642cd8c6a18b2165c70122850b1e71e864b1c5d0b16380850a8577069c70881a2856f199c74342678e92497a12dc39d011e1a3416142418f1629f211cc6750fe5077e2f3909c83b719d42e2926c838f171485041c182520e6c5408e1a837b1a1c15141b98372235493b88c506ce2344398910c837715d480141b9a4ee0d9446241b78cd246b20dac5cb07b506ce1c9846a83631c248e9419f87120e2c48f41998dfe1bec380862b17f61fea0cac65b0cc20b9c958418b85ca042a0c3cb0906ca27620a7c1ad060616aa09bd09722c504d634483f50af6448a099c57d0a1903c639880f0826317540fe860281e70ec400940f1800a03be1d4846881cb43148278ad281c715040f240e1902246aa06ac4a123d9034e31f89f481a338246d781871c01032e437861680e31c243858c2e80c31a1c7b840598a9215d4286403596262f041b289e6800f001c0fe804100b201840a580cb00e200d4079830f065a092c94c80b105d6100c0a340cb829607f4020805922aa04ec8d5900f0195018600381fd00c2455486e924b254e1cc406240cb90224a9a030c00703fa010402c807101a201840aa80350ff6102c87b406180b201040fe800700e2034403080cb021e1e648ec40cb81960582030c1fd0082032c03086230c3a102c2c4816081a3032c0fe800700e201bc02c82eb1eee187c062862105d610ac24e83b1016d032e0fe800700e201042108159006a0c3c3fd80c985d6092a063c1110a1103161878358818713845d3405380a6167205ecbb70a662ea205dc71b04b502b61c581948143015c3b7409b8f16497203fc567174d01f61c58aff1efe273a03bcb1917ba0d944f64073920224c41b2895880e3010411c85cf254d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x151c0a8820f03e60e841d486a5045e013444c85cf1a7a18041e9876712550f4e28f85f907a6190c50d91b48bf31ce438390f106ce264c84889ce8a273f7477b88b9046507ce0f983b982a2151a07ac0f506b107ce10783b9009a1a9438885cf07c2202c2ff851303e6208228fc9a50c862aea289c20f07720134352871107c21f4c3988fdd0a250ee635291070b9e083c39888990c0219943ad87670ed21a2c3c0877f24ba24ac7f98ef70b061adc80a83b90fce13a411987d321d913a6022804903590ee639c815101d227f4383869523963b8c8da90f11ea613743a38e8d21823e3c571420f82a2083c2a342d98a32165406d420f8d4a45440a880e90e621c442e78e8f16e64af433287670ed21a241e883d907c2202c3e984db05b20ea410787cd1fd203e4010851f0d2a24ac4fe8b2b213a46d216cc6a50e22173c1ec8b7307c2202c07484ed03e703d416c415181d21cc435287110d061e343c486ab09d21aa40f9830f1e5a0ee4114823118522fdc0a883b113f61b5c04e842f0bfa21620a8c78d0e621c4434184e90d523cb435587890f022f242fc81d121d613040a887ec877307cc352878d07710eee48089cf02da27a20f9c6a50d0613a4354878901d21cc438883bb03e617f435383e10e0617e41d889fb15663f7427645f98e221cc42fe86a70e061a0c3c68bc901ea144e02e835683e71a9434184e90d521aac3c4878d01d21cc438891190dfe3cb40f983b113f6054436b41f383e64462274c7890d9a144c36743bb8d4a3bb491483f30d4a1a0c3c68b688643241c492856d159903a619086a517ca2edc28d80e9179e13a42fd8c2c81d30c845db8be50a361a9407483f30bf2050c40183ba8bf32f945db86a50642146c07483bb0bf22f5a28dcaf5136103a6352915106da38ac19087310e72181430485d50eb61a2c642851b21ba0bec074826b13610d7e398885706be1dfa5dbcbb717cb1cc435287110b9e10448089109048e1f345b9800717c9146e3c088570a42146c625842a86bf0bac1af436d9f6622cc1d7836d0d750c865f883210a8d321639886a50e22320e3028c7f8dfa1bfc0074bf1976e0c8619087310d4a1c442e784112022442412387cd16e64a9c5f2c54508610da60a083688d570ebc355926a97c3181430486fd0ba617543b381110a1529ce5f2866b17410f4e1e98c250ad62fc21e9c56907a517ee2fd84e88a8f2f8463f449387a208a42e78735061e1c441a0854709b6124a0abc1570b6d0aae53982aa98af27dc2b9890497ff15bc481425f800e01041f787110a9a2ffc62b825f0ece416c3188c818296201a4dac0eb1d7d0d2e345834a936326c431b89b4918b181430486fd118931fe63189f298e3181421f8c6d8ba617544214c658d162082631c63713dd315e3458c55845e2ffe5b486008c0712ec5ff842e81d30c3c2cf83391ade3edc2ea835b0ed203a43e6860885bb093416e82bc87730ee43014be18c8618ec5f04c4b814e02d426c4c3f8712264a4fecc3f0c86019e03389fc941b28343024c458b9e0eea609c6a50e22153c60944c39086130a61ed097217a1972530ca6107222532301c603081a2da261ac7cd10061802618d1ed09461972616c14317ad30ae0a1800e9853093485e8dc8983b1a0c304923f0f99305e1f7854d018d2ede5db86a483e7175412681f2976f1a9c3418bb696d71354212842302ce058c4148f8896d32f5c09d880288372da429a8b6a835f106c0039108817b06bc05e4c1382760d6c0038c119fd2058a602cffb008a2ffe1e2847897f7465415f40c7a49a180437e85d5018d2f5e37f8bd697ef1c44401808322312f5e37b8bc8979f1e8c2e984e897930d6c1ac813121b904d692683f5026a18042ea8110976f478c098817296f7133c25e80b6969f02a405981ee96131cc41d885970f012bc6864803d08692bae003843095d329941c48b5c95bb299c1c48b5e95b70e3c08287ce81bf026406f4ad78cf61cc43c4869d08d227ec3664ab38d0e2a963da86d68d4b1a9452aca9317ae18ec4f646958d2a0e2c1c88a54953f009c00d8236952718cc32089ee94fb3c440ae420d841a197a0eac74d0e0505160a281d4943715a42b789f8841f091c1d28e85041d28563b487d893f70ec41d784c091db05b4154403f87e210d401f850c8d4b23b435188ed0d4a092450a8a1b03a613044fd86d10fb21d9c343892b23fe1672352ca151436074c47686a513f61f643b3892b0b39286e77988ec942b3b244764a0d800e10ba260c4c109aa02da0b8c40b09da05c24feca050a6a28224fdc4110282448424849af892a20624d5c3af016d26a624a84ec8b631e443b385b10d99210e095884292f7047c11b43e38af60fdc283850507c604421fbc57b09ca1d3408883f70a1925a62ed86fd0bb20444283496798a6099c4b340e78f22450426b80e71b791a96352840f0c51241e2b8890692cb104439b81410a8a12445c38df505b21dec31248ed91da18f400447c783d21f1a495c699013614620efc57103bd002639c800883bf13740ef492783da078a48fc59101b5245633c82aa9087045c01445198a9e1e2c42f84bf10850ffe1ff812f0a31244618d925081b71e2c06d48f38ce2099a476cbdb0c8627b2474c67120ed23561e492428657084407e832a91a7250c2b8897a91a30e6418791a70f5a) (ReplayFast.packedGroup 6 0x441c366864300be487c856864300be1cec1b189bd1382272c4c389c2871f0e3c366864313490e3e20b838f0d9a190c02f836311f9105e06c8547097e441c20b44bf81b2151c20b88cf0d9a190c31b805f06c612fc39c8707138a26f44e588fd09ea26fc2578747115e136456d858309b615148f0441780be1b34321863d082d04d6344813491a7159c5f548cf81b2257c4b68971220e18f4469482b9572017c4158439119d25b64b8863712da15a42b8897c92db308c2b6896c92c726044b7856f12c526062b8857317dd1f26082911c8dd714dc2998ad889b31c1c45b884509b2041437583d1223a08445b98b388d9b017c06c86cc8d732d0c2b6893a897f199c4ff441786c6271a174c78b0aea152439680db0b2e12fc35c925d05d21f2431486fd082e40a24b8c98112e215b461249818ad215c44c049db9f66401445949d9956e0e3c4a947a58822089c2e783b501922e2a0f5c0d900be1ce43d2863d03d526e629d90368fdb210c19b47c98c5245f4313841717a51b3e1f880490a1918463a6854d0a0e15343e48110896b102c0cc41e38b363a6206cc0d903c6249406f41e381b21a1c3ec8a54827313bc1cc822d0c82043c19d40e78456047c0df40d981b2039c52786830506134425a878913b6153c3f440d9949e036402f89d91d11036652780d900be3a244dc903e81b3017c25a8a4f0d061e248ac82830a421ce40398e8914a219040f189b9067208c41148099186a009420a813900de1fb406c815d1f9a361c30885a598f636446cb8df2827326e40f186830f1204e42d2920320961b3c0848a7c93731a0c08f810f183a108e1148c348273190434182830f12108c82586cf0fe604e41f08b6b021e1e8c60e41398f12446477686fd0dee17541188bf70f0204e4087929c894b20144dc44238d061e247a082f90fe607bc7a3877f0dee4464211842506a1078e3c4872f0a8a129405284d500de1fb406c81e2894b1a0c3c484a52406412c36781090ef62862252c78925721fcc25246138b9210e42ae45b98e961d1c4ee4521898e38ac1f5872b1cea1eec2e9861281d303a459941e3886617b4290816481cf13442c88889116614fc7d980e703c616e2009c3ad0025276e36b8f471e820272483c719120d276682e86418dfe0c4c18a863b8f9a4462119d05d046518ce31d89d90c66276a31dc6410c762e0a352c6a512a1293e02f84b50e72293a533c39114cd29464f783651635293e5498076943723ec1c8898e9077137c41d4a11866e28261f883df0fc126c68c3856922dd216e1eb885a935f0e6c7dd833d024a1f82201c39b0805073e0e981cf0a49100e3f08403066d24d657f838914951fd649885711621127e24f8b310ada24d21e6c3cd13f215b448144b58f1a12d23cbc797149e19a452847978cda19dc5a447178f2e1c5c5ec44b581be12d475c903f092a01243cc8f85136112d606f871500be1cb43ec86a30fea189c3b484b50dfa176419a89af066d26c639686a30c4d20161b289ce8dd704141c7889b15b62014375494392862c8c2b98934928715c42b789328e67315c2b88bfe876b1ccc1da48d39286234c610451f8a3e488450449399ece2bc2492c399069d1576186855c920f1c6c38e8b38917308445f048598aca15ac628482197f60af240bc4e70f45202e186827302da0dca3b7ca6b071a2aea372cba10ae6255a366c7390f491aa62b9856716491a961c88a648bff1ce403b45fb8e221a2445a45f994d60e245b144f98dca13e228fc5710ad2242a289c3911325136684e865309ba041454e44cd861a133224fc57112710b761c5838911f1097e1c8900a81d3158c59f40df9d12017e35280df20a6037c352805f061e048c063c3370ed618c202fc2dd01be03a435283ef0a9a031c3458ef700be097c74e405f81be1a941f7854d018e1da434582dd0ece18c40248f49202a14143808689093e03a4495805f07422a8c2fc851e893f037c35284938d06305a1dcc6ab0f121cc42ba8b090a960b5216ec0df0d4a07ce1f78be082a300f40d640f587ca34f2034c3b100d1037e0a8854702a207cc35292bf05f603d404d878b16121a6405b8c450462441c25f8ee700de07b406f42ab94224a02107c6b30891074684b82dc81eb0ee40f987310d4a03d433e8aa91132127c02b83eb089103d61078b2b0d4a03a40f98c4503a217fc3b480f507520c3c1a092bf02a2083c53b84db13fa1c1c15543d395d64422155c021046208a495f85cf1dce1dbc0708695081603f444e913f0f9e21fc3478a5d174e2e545aa8e81175d074635290d50d4a07cc0748c4501ea0ea40108211257e05441078a7713fa1c1c7738493125229745d882ab172903d635281f3061e03a4622820f02a203d402fc5cf0e621d6c2ff87810efe1adc2ce80a503a2136496a805f141903d635281f3061e0d04622823104521cc407a8c34841f441c35241f382a2151c0f985fb041e03a439886a50e22173c1e9868b044e206c6098c3487a71cc428941f382a2151c0a8851f0d4a07cc36686a907a51b361d4910709711aa6352910716550f4e352815107a6441c39c90f106ce205a1e9c6a507a61a2c2e7860107a2089c0f9815101d227f41d4881b0682136c01091b506ce42741c389ce87a705442a3820f0bf608cc0fe86a503e60ea41d08151031e441c1e945fb82a2)) (q (ReplayFast.packedGroup 6 0x247475c8335067a0f4418a831301fa047c01484ff07ca25248a48c5317290fd61fa88370426205c89741b782663a2438e8365036e036405e80090e7a228c49286c081b3048c2a683ef0a12440c40b80d8836f002432780bd10961ce401a80090e7a228445187470e0e06dc38b8863070a1dbc35241b78e8e1ce4383839900ee06dc4f2464f8246153407b864f1146399c39e464f90ce213c49990c51fc20f4410880d88a031d1c4318c5322d90e9e48089570dd2254a18ec5c70e8e219c44b90c509b6431a019c31d04fa0e040198092826704cc0f485791d12046c1cd81a70606153c0b042cb81ea1e8c280415f823615e40f4839b035a153c157815f0bf600f212bc75f072e011a06fc05901be0894165413386ca27ac1b28133017a1d1c38e80090e721cf44518867107e095c49d83a713ca125c3368ed1055e264a1d3c7470e3a1ce41d384970cd201da1d3d18717560e6c331833c84af1c7409980bd00121cf4451883f06ca1d1c39c89e504ae193c01a905f01fa0e9a327c7530012001443b43a7855e3b4212bc71d026602f4004873d114621ec43382570bfe3f843278211177a0ed212bc71d026602f4004873d1146095c3d48bb884af04cc1b289e50eaa0e1438e80bd00121cf4451883f11420d8c3a387070bfe06dc12b42af845a0abc1d386ff06261f34131493b81fa046c1b18aad20be2aba3d4cb970f522e92099ce67026524de8c991af07a2219c42790c5126d04ce08e871d00121cf4451884f0a9a04cc1e889b3126f45ec8df8933973a2f345dc90b5178924a61eb80e4898708b4261491f809244e247eca2f0cde28e2094c1c1025123ee108822d1fc22c62470c7e1066921de4f589e51326273c1c4849685b7096c16d82c0838307041f387d685e724044e782f313c91b063a38707120227ac3608992824f0f9c3f04115824e045440141f7a2221f940fb412990ee04a40e0804d1f85042e34380a705ee042c15e48d79dae474410b8a3e84af2abc555825715590bbe177825a919f2c5c5888b1b0e32125a456cecb170922ae336849690171e2445641bd8f1206f22cdcbc310162d6a2ccc59b0b31193e334864e90db0c1419a473b8cda19ac526464f85fa171c4d9821107a2193a354c73b069d06ee15784ee80d71314814875f1fb601ac0dd42678d5224cc13389368d8319b4360485f8f12173241bd02718da33e2261c68b249a089c30483fb09851076380841c876b0ed423047d18f16217a3e3c54b0f8d1af6397891e847314dc11c4593871a1af205fc4a1017d140607a87d0874b176c1d240e38b26038a1e0c3c10a0120ce39788e086eb1e2c58440f58ba603d2038c70700e1062e1ba818a84271394109482b8ad222aa364c5370d91097612e865c8b1f19d42c744978ad2125a21dc71508750f2e0ff9282820f02c408340bf879602fa3fdc56520651fde18791e28fc715bc41b47d78fc626ba327c2c10c9e35fa3cdc2fd10da1b8484f476f836e1b323a2c9310722292a32cc659129d1cee52f8391129506de2e381b68e672bfc1c589308e4f451c5ab41b789ba1e6c0db46cd94ba0e444a4463d928e0e4452d46378c56188c8a4462b96a60e2c4a34629879e1be4315460d87860ff602583fc83ab1cb40ea451b81be40a2128cbbd04a207020eac79903a913663318bbc897f1c04109841c894724ec2b38b3e883b0c4c421841d0fc10c1e2b4830687571e2c52c434f974a36244a542dd875a0eac05b4113875a487430640c381862e9206fc3f107be210c3a6925681b314343b5833c80c70b7447f8391132100260048063070a017c39c834f00c6036406f876f0c8603e64d2838d1325037e06c80630946017c004838501f217e41888eb9207e3afc3fb87e30226200c2a380f507c2037a07cc05f01b2018c2518009070a18dc32184bf06223ae481f8ebf0fee1f8c089880307c203d44f780df81f2102c06f83ce869f0d3c76844bf987e273a251c8850c86144c49444179d7a2ada1dac005005504d609a8b5c83d7001457441358716254206fc5cf11ae113450684a30c51018e004806301be07ac8df813483d7037c0f583ef16e60f64114874d251d037e06f805f03d60f640cc806320ba105a064c3b501920c2a1c7cae50ad22b420f5c38f0c86318a031c0df00c604961f790a3205231c408b84e50f45018e06c805f03d6151c1cd857903d2046c0d38fd1024a153c8838063257e0254181928a83d703640f58546896b15e492d443f8246363207cc0f90f46009c1e38726824b0fcc2748125087d092e18a87cc83d7037c06c805f0e0e002495f910714ee018c1c7864303d61ccc44d873b0495018e1ec819900c5105e06f805f00120f640cc841700c70c2c03183b483331c540cc441781b2037c00489fd071e190c88392bf14ee233c383824b03d6226a125c9e510820f6438a805f0e7200d426e911507a243545b9876904521f5c25a87fa80c70bac125822900c604c21ecc23107b10e3e06c805f001b00344f9400980be1ce4004863d00ed002606c80088333066420587e083d71d243a38a20826b03643668643071e07ac20b81350a3649f450d413583d6036428d86cd03d62ae43338747071e105c09a80af0e0e22dc419864324fa26b44d388fb1056263a20bc1eb01b21ce43a241eb8d9a190c31b805f250a07ac1c792650ece) (ReplayFast.packedGroup 6 0x1b474484d989b21d14811873289b306ec22844b1962e14dc58840d987ca036474443e580da0f941f3d1f321710f960368009096201b400483e707ca136439c8edb09d2140228ac1231dea0dc410883d1253e0ce43b582c48a031d1c38383f5113a21fc5878b1914962bfc8538b1489d30e6494f869f00ed13662588edb0e6512c658b8b0f1632115e11c8b1087cb01b400483e488a3001449a43e5961e0f9458c43f58cd219ac59443e780da2a641b389ba87cb2c5c11c8b111dba2c4c8fc8535126d0bce09183f485a7048c07b42338be21b9c27e41b38a6e486a036c06d15cd05d6299862282671374415406d80da04cc3a380091d12065c0ba81b304662d840728500846708cc0ba813300da3a240cb871d00120e9c1b289e507ce1cf436088a2836708cc03683e502ea04cc744819700120e4c0d985fb16c21d1c38e873906ca01cc4f589e50a26125a0d9ce89046605d4099806d032e1d1c38e80090e7206cc1b2807313d627944c98513115508ce1f28e8900da04cc2bf811b073629bc119854103d2069c0e485150202131422880e31ed908ce0ba806d1d120f94169823316c20bca119c2290462190411943e580da0f942bb8f2b02650f960ba8717026601b474481970e8e1c7400484d907ca04cc0368e89032e05d438b871d00120e4c1888365066a084439c807300ee27944f5851322650f96744813302360e6c1f2854114de1ac21f2ce8900da05d438b82f38266065c3a3871d0012001426c4175826601b4744801502ea07de11681f7023e043c28183e511c107de116868d067607dc37f922683ef08b419d84570dfe436a0bac13300da3a2434680150e2a22d40ba41bf8ae21d4a0bac009026601b47448175032e1c741b280090e7227941f380770cd21d1c39e82fd1146084475c82f2832f15ec3f8417582ea08b416941758e7218b476e871d06ca01dc5de89eb13ca084429b82fc80cb079c03240e58a82004e2bb86bc8003023c2bf80150d0a1cbc14984b111122a140098001037e1f9c5bd90cd09d205d40ff81f680db04cc03681971d122b3c2a0872f0b221e2c06d876b01ca04fe3ac872f0e2a149c09f8ad50bda0c4482344f18cd6259a1d3c79109a2038c39785910dc617b20cbce89124a039639c836500ee278c004819706ca2794099806d07ae22cc34780e513d10d8e8ba8524863b40fc07e858e857715cc2b2894c832f01b429c813280db0c7403684f1074e465c15d836f026601b431b8197129e298c3a387390e0e1d5c8b788131db6166a0cbd1970a5e1d1c004870706c61d5c44e87dd1062065c091845f8fe240dc3b58a10832f465c4908aab147e01ec0cb83d107de0dc455a41978a5e40dc07e8ab1032e10e42d3845e8c6f1a5423086590a6e3b6c36645018e3a1362278c537106d0e9e1d38e89057604cc00a806d0e8e1c74004870706de14041b2892500a219a42e383711dea226c1088335060a220c27889e48a0314bc00487390246130c81b83d106e201da1d3ce89057601b41d3836509ff27941f3c53713d50e9e39c80731db601f215dc06d057614dc18ec36513d50aee0998edd106d01b609987470e3a0024036831d232e14041b7863705762554388871d00120e1431e86950d9a1cf418888a3115220fc427887507ce0cec27f80fd023e043c34184fb100623641d343e78d2a0c441c28ebf02d2195453042bb8c6e01b4099853d02461fc481b876b07ce0fec15d46378a020dbc18e91970e8e1c7400483b512a9140618e919702661d1c38e8009000a3b7426cc36510ed07ae4aa81eb154d0c760368e8909860c741b7871d00121c1c39e864f11450c7603681bb1d1107ae3838863092e15bc5cd41bf8f6a4b3405b406d8e8e1c740048e89063a1c5c0368bcd173a15ac4aa81eb0d4901b638e800900da0dbc280863d0d2a196417e823904221b3409181be80db1c74036431d8e3a002426c836f0a0213640998e8900121ce403b871d0e7a228c17e8211063a3ae431b431d8a7a0c7226cce890e3a17fc036c0090e7a228c43384d8809f01b402745018e8e1c1c39e8955114614044b0415f83d2046c1cd81a70606057a316c1e90c590c761cc8707024621b418e44ff837e03f408f810f09fe200c8ee42d38d120e6c19a86ff062a0c4c30383e507f200a213acff115a62e3c1698274835b15d42a5812303d20e6c0d681a701be00f462f46a98246084c20e905c86a31a242a7910707d6040426282ed078a1e5421641b78dd62b2429a8acc82671d1c38e80090e721c1c09981b70d520d44744812506ca27cc01a807313ca199c2b885330e7a2554451864f0a251d4e2b1894c874f0e9c5b087470ea6362444285130dd2299a402c2f11c811d4e5d88bad0dd227921a8c1b70d523a2409c86830f22153c2688f711e8e3d048ff8ed3013a0d42354c73900ee0d943a98e8902661c7400487390e0e201441b88170b8e19a43a386a9069e13741c283930d86362449f483786ca2792402c0090e721c1c1cc89e5102e0d3e334874710ce20147f084dd04220d3c75c8726902f228c39e8533006920162e3874710ce225c7f087a9860a467a3b7c3c50859030e59e80c28ea73a240db871d00121ce4383854b0aea048c283850d09b61c041e8833707321c5c3a9830d0cc601da3a9cedb1009198e3a385c70fdd193e41f8399045a))) (q (q (ReplayFast.packedGroup 6 0x198435a828a8a2b17e428a89550e361c6462145f98bf21b7c36e871915ba166a2fcc73d2136228c43385f915d2420c56e46a587261f0223bcf6508ed13ee42584fb17591a7e3b784768cb328d418341eb83d6228a323c72d0d5a175c31384278bae1ab43968e83084e197432391ea8c9f193c34a8a351096196220dc41b0a6614dc5b8469ba0c212bc1b982972091090e5af8b6316aa2d5c5a98b5d04862d6a32cc9550e321c7458d46578e921d2c5ac446d8f121a74397846c8cab1e2434e846d88da1df2329c67f1169193e32786730cee2f6a327ca6b0cde29921c8c39114d91926560828d012518f61c0837b012518de34284c707d23cda146c0b1051a0dea14ccbe7053229b2316cbe317460f5c8e945a79b122eca09ac1351cdd0dee1bd81cb070104d68a485a7026913a62748a970cde2a3a2ecc57b117d06060c08a6c838f22740e385d88c57153c3b5875f11c9146e095851a87f7170c2cd412787f6049a162c2c5067116f67e285bc8c2b2e241398a8e87130f2475b8f2c812b0254806418187122d9204ac095014a06022eccadd06e231e2169cc3705a62dba1e7c5d9079e18922d4c5a90c2a31da279c89d0ca6427443584f28523177414884448c53176431441e5a43a0792311d1490a661c9a30ecbbb0a662eb230ac66f0cea305215ec97f057917fe3378675174106fe33d869b07b501fe0df807e8b1f232461c45078dee163a1f2c67f1f620f9432d4451833a19f43f2819480970cdc37f86fb0e021c5428384510ece012c0ca4391872225622f8c6770cde29aa2d4c6710cde303228dc74d0a35169e324862a8a4b0c443f082910a49166e3848d6c8b1f19ec429865a8acb2afc3e74415882a10b22b1c72f0d661ee2296c7490e962df2292c6ff088a1f8228ac7490e962de2222c4451f61142674b852b0855097e60a825f18ee0f5c61c43dd87ba12ec2174501881e175c83e44f189e219cc338866f14e913c62788a8d0cf2302a278c6750cee29e212fc98d1872097c63044e98ce619dc63b44d99c5a09647204403935e08941158402833f067c32b8944896b1c7424b44b18a5a053429144a38f4649343b3922e893f0b5451d44838cd2199c518404b80960efc23fc7e10fd911465408508887f15ec23f43cf8df20f3a1fac5df046d0f9e89c834e87cb0b9c145434f890a197218ec04904021c0c40c85d3046d0c1e4838954860702d4029404b8096013419e42d5940610e451142d384e629fa165d05f09ba1c2c391830d0c390aee7c881f724a90a9e30a848284cf21645fe85611801084e3aa84f111a6256a0e4cbb50a662e9a0d6c57706ea1cc435582d4835706ac2b98565123506ae48c856714e104fe15d8b990ace251a096c9090ac6241203fc07f129101ae1f4806a824b242c2b38a1e81d31c6438d8bba81b32e6c1eb8ba880db1c6c29a8954803b115422d8db4802701b458e80e91d12007400980d9124a15043c586bd0b221dac09f40e981b207a425a801d803a004c06c806d1d120494074894306a207dc4a14125803a1d1c036800901d247e40928745025a0b2a092ce89124a004a074ce89002603642bc815e803b004c06c81251d11004e06c8e890026007403681ab159e1fd200ec06d01b2004c74481ab0fea01b406c80131d1206ac0748e890736036400491f9003906ae2af87510eaa0024383854b024614341e881ab0946431443480f704cd06ae21f881f0359069658785731261004e0368b1901b2084c2a080130012072438386690e8e227443581a500da06aa0e4c0d90426150474481a5002603640368009070a2c4458781c90e660c7426f8b14839315040f48579023605840d3903f0391084e39c8077054e3a248fc81a50e8e01b4004866904260b2e4aa8b110a662c4a109d1f901b201b40048707070a084c5888b13069e14cc8c942a780da2c6403683f51d1247e40d280d90e8e002438382a7113a21ac0d542a7870a00743998b11207e2c4c58780fd09ba163a00ec1e90af2046c5de81a704220c0c00e82fc842718b4534893483572c3c4778b10834b03640048e890246495c3808337070a1ce428a807681b301b439c80d9034a06ac109849f1362417418a82ca84270bcc76841ab81b201b40d5821305a612c2109c1a500da084c1838450842706ac0d280d900da00240cb812323f2084c35486b905fa10742d441ab834a03640368739136245bc2b6917b1261069606c806d1d1206ac17984b107ce036474481ab03ee01b426c86890e8e00243838b17149619b444e86c912aa06941e886e10e321f3c58d80fd0b9e1e3481f86071376003457f821105e20a9a0fbc39903ed06ae036874700121c1c0d5879707ca226c43485ff1fc201b4525821713750f9e1f3845180da2c420d5c06d162e01b406c8e8907ce00240d58b11073214dc58c87470cd23bd44aa82110dc20cf407e87ce83572c4458b8537163206ac3998eb9207e084447d80fd0f3506ae1cc808f023615fc831905d035640fc0f0906e87cf3a2416980d887cb11443a2412d8cda292a06cc06d07ce01b406c84b1001201b41f284e90e8e04b439d895523f21c64036800914962c6c3c689bb05f62c7c2a28804825b01b41f280d909d23a243a38399045a247419e83d101fa1404598812d164d140648e83d100da00243a38b0f162219ac36444e987ca) (ReplayFast.packedGroup 6 0xe1407b81250533004c14c412585f62a7c24a9155042204943f98268824b13c40928a3308ce1c242cc412589e231bc483807700e6399c84d856d02490a2e155828b05060aac14582b08557051c15582f307ce111a0f8cbe914da2f8c5b281f117cd111e35e8be887eb14c45a243e780b6004a1b0cc490a6230ca1a2c78312b10b46339867114b50aae41b82b082ff112c1964147866e0ce40bf82ab092a1dac3af87690a9e13143c7862b0fa216dc7368499028e16541b084011fb21ad41f342ab85560ac6009839085572a7c3b484a9013e2a7c2a78e9d0a1201041fa82c482ff0cdc168817e8337066c4d1417f86720cdc421835102fe428c0098f910c2505fe118885306a21d7c15885d122aa1dac3b48f5d0556153c3158025088e1f4405b817f028e1ad40b08163250216d41a2485386a2428c1c28657006a00341b28b1b16221e9c5874843902e0d4441bc339066e0ac43af823104521da4155802518690a765908be317822d9418687210b8a0a748ad481f947628ac51989130ada0dc240cc067145628742988a128d431a7433d8fab0cb61bdc34b463b900618ea145c7890d3a174494086a10515205e00989f48517360c91f828a8f77004c5908be317d21ba45f34783976629b45b28ba317d21c2c178874b12291a162988bf88a53171444f45218d0a1e2434e84c70da647fc7a0859d1f260b7c7df44cd8cf61a7432a86f7114e196c39d8f9309424a342ce802701620a2a0cdca231226159c266401b8f1219ec34e801b0aee132c36991ff0f1e14640cd8529242d006e34e867b0f121c5432a86f70036229c89c84d106762074369862b05f10a0e341878905061482266ca231476244c50e89cd13c2133450147278d061e242a784d10dae3d1c1418f41013a1fa22c7c52d17962f744fa8a6d16422f8c5e08b6517d2138438482170b1d158e3a4874b14ad12a63b587690f16495c37e84a90ac6196a35eca6d0ce60cb62968bcb176625645e08b6517aa030c385832c8c4314c44bb450785e208f403d8da887cf12541f3444b8e4e29ec3388a9683e30bc40f8441f8896107a183c063060e1d243a589d4897b19cc338899487971c5434e83cb092a2a7c28384c70da61eec8428481009a0d3a1e5c69d0e2a08a42e89281097a111c35e42ab85564a341e58f550f05141e32a85070dee1882402d22f153d1fce02084852272083a3f6c56d00d912f628384bd114e20746c143fb87921b5431443c78e2a0ce4381821107f50d262eb86ad06922b7c1e384ec8fcb25641c58b648cc71c245908bc117962f9c39184e10cc51f866e6866923391f7604184308acb14b40fd85648f7315fc1cd83150a4a022c80640698e6201a20e6c1cd16c91e6e3378be8839b082c0e689588b3314b42cc43ab8a820eaa3cbc57705b11e4639882d88f031b7c30347759316312462e927118d11dbe296807109d21a542ccc89d10d61662375cc1b183e49c4613459997d22a0c5ee453b8a7616da0a2c0b70b320ec40a246db8b8a2f8a1fcc6890dfe1f841fc86068167194c05946978f1218b434b85ea8533150c14c43ab8aee0eaa29dce0d0fd1117e2bc839b066e300c37d831510490a961f788c4838f1c240e340818a76117a025c53b054a1dac040804a8c2b2e344c58c4918ba2d3460784cd152117ae3c4869d0dd611a22c7c30d0bd5158e35a86b30a3113ce6048695181a31d45c4898918b613cc0b684390db50b662a782d889e7185463a425f8a5a01c44af84f104be13cc6338c5b0b0a311a279cc0d171231dc633874b218110f66248c330a6231a212fc43d00e22274435825f09e6420c01d425f887a097a279c071113a21ac2fb84f31196163a162c6610cb61ad46c141958e2a0cf43b4876b032a197416286b321f9083e1a7820f0cc102ce3c580b284bf097c54b41078e5e041c2b180b689d713ac456415380e2054c5f446138a5a29b45908be317462ecc5b280c317962f9c390870b0c2508fe11f90810b8a31e23a9c5c509ba216a1c8c39114da25645908ba317822d9409f8bcb099a2f9a39fc5b30bd91b9663e8c1516a2313c54b898d0dca31842668b92810b1a4404246cd8e961d1c5c8429997d22f7414c8be28c5b3a1411d877e8bdb17b40e287808167276c7d9859101663cfa1a2c34514d907365e58bb3015a2f520e5c78920a1014e1458ec7016202d435a805282a72f743168bb280a7014c3c2401b80361bdc36681cb02a6197439d87828397006c00c86b50d660a2c224866082fb05f40e581cd0f011cee76382e50766009c39f4345974625645908b65179601ec1a247278cf219cc60a4447888e1acc32d47178d020af4330865d0036083a375cfa50ef9084e38389550e7a258c4ae88a3114a084a1a2c16d06891b9e38a8127241d1b7e1e19128877f1e2c38086fb032a0efc22492af016617b2366c775251a196a095c12b1186210a360c3750fe5099e271853d0246099a27dc707116e255442286e10e3213ea0abc1572381141e33d87890d3a141c32a86d30dee485445344bd8f121a7426584bd0d7a229c37b846925961df235ecd831d8e02c42ce8f928a0f195474b850684cf4a2477041ab804221944358879113a250413389790dca09dc0d546b9861e043c19c813b1222001c0b145f9890a17e438180271d511aa643788b08bf3121401486d50cb6)) (q (ReplayFast.packedGroup 6 0x64403e81250f160a8c00992550ab2051c36687e517661d0438581df15f62f8c2e4818716762c3449e8b51165e02145a041878fca061c18682430c722fa2121c23d0b9222543488be8830f061c5c641df802628ec51b89cd0b1227820e6c7e10313218c43887ba830f2e4c35486e8830b1d2c0a38071061a01dc0c28bb3030e07341eb8675087a171431a81890fdd07363428c06830f1d2c0a3830d030a2ecc0c386351316077c62441878e96061c5d9418989ba00d20c3cba307ae19d48e38af709ba31220c2ca37143a284c40c87531405030e62c8c2e80fb0644092839900fa061c4928c6f018601c4296818517ba07340c48819048618844c14243839a0a2c1868383028e1d04425838b048621c412582a70b460d82153cc691882171411e8ecf0a1e185a145c3f51675092e62e85a318c1090e0a3884f0eea17143618b3b168249c45a241cd828e1d046198c2712e62cd460d8529183d06260a387410a5a01c442587e517661e6c2cc81cd1136427410885e901fa090c44141858a5a01c4425894516fa2dd45c48b8116de2e4c2c285310cde06242b287bf030a07e2061c125032201f40c389250186399c03b890718de212c39e88a300e60e8c006418780fa0644092868107321e240de869d0b020a64263824a818701f40c8841b0e0e212c09280c3047e18cc0c382a706ca2c045828b07160624bc1458b0a854f106c383884b13a2275c4ea89d311fe277c145c7490cde06240364243860a0cea11fc22d1535030e0c8807d024a2494121407d80fa08fc38a81250732194c0c8828b018631bc15340c3824a0a6406142a797662f740a3874100e21e6c590852d061a2e8c1eb86db0fdd0a2e03e87e5032214b411f80710e2a049434083991f32157c3298b8d13c22e245b78b6703b718d40e4c3d703b501f6483823f0e2a049434083991f32157c329819123761d2c1458305053231bc03e8733054e0ac44aa8035001a072430e84e10b4501f603e8076851746ec3a58907047e1c54092868107323e642af865303220aac061828b0e660a9c1588955006a14cc58842b18cea19bc59642a7968e2cdc5998b4b0f4e2ca2145c0c323761c54092868107323e642af819100fa0a9a061c28b024901f6186874b120e01cc1b2807d001a030c2d189ee855708fc092828b18dd0a9e11f807685331bfc37d85eb04f6229a145c69d07321e2c34084d104971b4c17a85eb0dee229c1568334847f1c5409283990ca608b42e8871704fe08b40ce824b045a16aa0f8cbcb12b2051c01a870909c2161436d8ece832306443808a09251d06961108399066a089423f4191832204920cac67511d506461cc9058828f051c59d871f1699051e39087231891049e50782a713ed04960928127028e06540c882990f1208fc1a3832f097d06460ca81470e2a049437d83150f1615dc0d2800308d6132c0c8832f01561cfc3ca85bc834b065409380130b1d06560a38127024a187c148841d032a0f9c2c74195824a0c4c37d81470dfe0f940298291088641f435a8796828f0ac40ca81250c3e049c637858f09e21a5448386571cce051c4aa8365034906561588125024e187c2c78127024a0c4c37d80530e021bfc0f8851b032907c609381250c3e0ce20cac5752286142c0ca8805009a4ad20cfc3c50855051e0ab8306824f04940938147042208c429280130506067a0a3c6890dfe4692093c125024e08440a386410026067e0f889f4828f0b14093c28b024a0b2c093831506261bfc0a380fd0555051e19e87690f9a181a093c6ff028e1a0c0938606828f004c2338147033e2bea165c31506261bfc37d87010e2a06741f9845085170ac414582c58462049418a83130cfa30d2145c715024a0ac437f867d077e067213bcc4d18d614c461b419f833e1b9422582770c720a2a031c00900c616e44aa42bb93ca27ac11c89e28557004c3668bd516422f8c5e08b6517660b2c5f3429d845218ea127cbe70c72066a0bfc67d0262093a0abc4bd134219e4500412582ae1c54092829d02fe08fc155417f824a05fc3a1828282ff055c179812582ae049407e829d02fe01c41f384e9039905fe14e8157024a043c0bf82c500260aec19642c585221e8c54d417f853a055c0bf829d024a043c08f8715002619f42fc84231add0a76091812482af0b140928715023e055c1999139046e080c14e846b114e0ac214ec12502460b143c5854f079615dc2234157824a043c08f878b0e2a0cd43b584a909a2153c579815702aa165414e81910a32121440e429d853a0ac2254c3350ed6049409182c50f16153c1e584478f1e13140aa853a8797163c19cc4f118de01c434a8077231e00d432b8659113a1874299886b20c2279410b8ac4858b0d44158812522a208a42e8867d058a043c4078898860f0f34183423f8a4212a201dc217007608fa153c9d1214e281a096c12d0ace15c4503403ba2b600ea14ec67b0d3a1a84242865d078a1cec7c984d1255e10b2145c467033e1b9413b85c90d22066c5298a89054e29ea13bc19f0c29066e17886910d8a222c446887b10e609dc3748b0c828f067c0cd4125866e0ce43b4875f0ed6051c145812500e2111c1e5829c895301c414ec0130d9a2ecc40b8bdd053a29b2223c21107ce082c3b743e78cae399c3274125824a03dc179c7150557133415841258ed2) (q (ReplayFast.packedGroup 6 0x4945ea84af01be2ecc06487a507b21c2c011822914da118c24740df8096037c01f413985e229b2092c10313ea02cc025803f0e5e1e2c95f817d0c5a0bec0c340df8b9e1c9418980c88167012c2e7803f0e5e1c5435680812502407c317852b01660b941d980a503c60c043af80df0eb24ab2081c04b007e004c071c5d70d5a020495140df845a098c237834a8167104c2eb872f0e2a209c28e8b85096e08c41fc40818d5a08149698426809702045f480810fca012c1cc803f0e2a037c05981f70a862f745b28be316421c24337874b0b8a1c841868e871f3e2f2c26f8bb281bf040c0408ba312b215cc5f18b650e961f9401f8bdd02a606c427183d1251d02060068013009600fc07180810c86037c11f86571f3e04941b28733119d0496337807681bf0204071810306de195c06f83650e65037e07f86430e0e226c434836516322c3c58b8b1b20c212bc06f4103924a012a040c0e30026012c1cc803f0a8e26ec4f789eb139e240438e830d0ada1d2c1c5808113c608fc4f6866f0362168c0c8895507a2136c297870e810319c40c89059253e0cc404040e38096004c3408707073200fc38a85390f160a8c7cc89250abe31bc071865706ca1ccc58c8b0f1622072458d40ff8ce219bc5ce40e38e0e27944f789cf1202278c32b89ed0716072203ec67111d5012e025801317d2012c0098f9113ea2f8c1278a6c8097012c5f4804b00fa1a544fa80e30272114c2a18bd50a5a29b41788b6517c62c844ac88df11c62f2c18686390e4205b40928bb30e16137c05681f911364124743810301fe21042d081b5225904e6025807d13ea038c17d869508ce2d945f18bd514da2c845d1874b0c7208f417884af20921c24692817f17b9038e3398a6c80970034071807d0d2a00fc32b81991246190c09c804b06ca233a0ccc0e30ce62b1209cc707113621a41b280771496456c58d40e380fa038c09681250799038e34a807d132619cc252874b0e0e226c45280e3024a04e40c8805b18dd064638e84ff12a904e64e484f5234504960cb803e81c71a5403e8993094a1d2c01f80e30096151c33989bb13ca12d44f540e398de1c1c33984a50e961d5c409889b10d226ec4f789eb0776278c4f6830d0d35012e27187150ba21b9c5c2819d0662012a03ec07d17d200fc3c5872f02fa22cc95282fb13ea29b41788be316ca2c844ac8bcb047a05b46fc407d807e049463780e3095a00348dd874b0e0e22cc34785390d2a01f409c90a481c71e2c2c88fb301c63cfa092c03f0cfa17447d9878b0b223cfc071853f238a073a03ec78b0b221cbc2f6858d05a100fe03e8125073200fc7648ef30f121a8c0de81d3076605ae34380a705ea0b9441082bf08ea1b4a06fc261209103565d98bdd17aa2e8c5e084dd0a62471a01fc07d024a064401f80d517d24afc5ee866f065903560c887e50322049426180d500ee034c5f440d5832201f40928185007e035426180770a5a150c06f857b17ce0dc41e88123068503560c8807d024a061426187e10a5a00fc2a18399161a2dd45c88b7d17121c8c27087090b8e3bd43d48e86807f06443f2803f00fa04943c582a301aa4afc038819102d606940cc874117d218fc51d8913144623b4501416b807e06443a0807d024a1e2c15180d5257e0a540b581990d9a037a0b5c5590d9a49544f089451722236c5be8b6702d62e220d2c9e1172618fc5c4419980fa049495f819117b900fe03e803f0249037e0e68b20807f15d41cc854905d2037c01f851b0332009c0d241cd861a1c245d1895917822f9c5e587230b8e05b4270827082d710e438488b11dea0dc4154887904360f540b5827481ab1e2c151872d0e2a175c34086ad089e2aa412080d50a5620b20c8c12500fa004c0c2c5d70d021ab432e8205031d04e609683650fe903ee940901f040a03ea092c07d024a20d47798ec903a60ecc16f86a323f504960c2807d0e5a04940c8813917d23e4440b86cd04161a545368be703122f740ef86951f22205c536820b0d9a2f9c0c48bdd0b9e0bc40f882fb039a441c3138625040a11c416341f1902e1a3c0e6863f17ba077e1329107068907367c888170d9a1a540398a6d05e21b142d3888a80a7175c39688dd00a60a14958802309d906463238012824b01f4396878b024a18b400982fb02fa27d45f4818794da0bc44ac8b6517ce061c5e541898b8e18fc10b859a830b04e40c2812301ee0e420c3c27302da37ea0c2c1390025051e512890d0fda285a09cc64700f904963c5844f0b2e1cb435682410bae109c1d9862f05ca102c28040cb9406288c5198a3b1252284a042d0cf0dde1ba203ec07d00262c84092807d032202143c480cb00262f5409c8bdd03e22d9209cc12500fa06440428789019606f42af881703ee004c3f28139030a2e345ba8b9117122e045b78b6709ba14c431a87e28197004c36682a317661d0440b8afb0272419c5ee80cb169a2c3449e8b2f168218d40b6880111dd032e0a38ba30196061c5f140cb87ae171c5c68b7516fa08f431a82cd0fc622f4432850f0195061e186870b0b92220c4288bcb10762562042c07d00261b343f28191024a02141058187031201c40e6418980261f94105818703ee004c92a820b0d9a1f940c4870b1765061e0a386cd147628dc4e689e1143a284c51e85c9061a137438582b6810b) (ReplayFast.packedGroup 6 0x3fc31e8123021e00cc1408029010a06f43438581204602e431e827909a2153c0f2809306fa032c1bc85bf016e0554203842c81971a1c3bc877b0b0d02e63c48c730c1a0ef4268854f03ca024c1be87770ef21b4c2df84ab0f6d021607f8123001a006c18883930c7a0a04009803301ce043c01480cb010a02e2065c3e10a0502e66378a3b019628f43488a36806b02e432f400d8036003407f8123006a160407d8eb8806b03fc00d8311072618f401a8acb0c91049650989a31226280c24f8a3300f60f5c6d8403580360c441c980ff0c7a047c087800d0e2a19ec34e8289090a00d4014865b1e8247fc3e586d501260df43bc837882072d3c75140fb86220e4c38a8f97039603ec75f81ff01c70a340dc40358d3a19ec3c49008801b006c188839305f603fc31e92c1040a003401a89f481bf3ae400d403592b22e8c5f18be91642141c536400d8246038c01a800d06ca2c3c58a87451636037c58840ffa07e006a042c01317c602145f440fb86220e4c1c0837b0371038e48089e913ce278c4f789e513e6144c06fc7490f4d02165f38b21010a02ce5d18be708722f2a040c26913e901f610085e080ef1ad435980b680a71ab407d404b942630bc31f8c38807f21ec431870b0db230dc169864c803700fc0258789101601dc00d86870b9a014c00987d902da00840388be317962d9459089f517462f745d986350b8a137c390830d01bd014e01f839b0236006c0258299066d006e03b803f0096202c00d801300a61cb4764814f0b0630ec41a8edd17ba2f2c5b28ba3176629b45f384df08721552029c03f0036004c025880b2362008403b805300e22f745f18bcb16ca2c845d18bb314da2f9c2e284df08721c842ae4053807e0494025401b80ee00fc025880b02361c54029861f003501de01f81bb007e012c1cd8f970afa1c54341910f0f1a202c0298013004246c45f18bcb16ca2c845d18bb314da2f9c2e484df08721c84385855c80a711b4266404b807e046c040857f0096179c01284028097020401f804b0e5a02cc0a780770a5a13a48bd805303f62f744fa8be9030201f45f34081807e012c39680b3029e01dc2d48c3b0102038c4fa80ff17d22f2c5d18bdd17aa2ecc5f384af087218fc1eb845d21a623ba07fc5d70d0203fa071c08100ee00fc025872d0166053c2d4811b1dba15f40c2834307a2038c5f48b6516422f74186863f0cc5038e51e8a031456288c50e88151475020603b803f00961cb4059814f187616a429681810252014c0818bdc80a7012c39687150bae1ab404080e30c5e102c2078052825304a401f414f82360e6c38a878b0af207a47e881a7104a0c5419d82b9092902ce0259107007e012c0e08077016630ec5f489f517aa2ecc38592bf174612bc3388bcb0a5a0604536886311620bc4445884d0d8e1a3c25c830b17ce42d45e040ff8e5a1ab40408aa90a5618ba059c579159e057a025c0770a5a00fc08d80b30afe012c637814f17d22f8c5e58b6516422f745ea85c5061a1c84384866f0ac203fc5d984df0dda1fbc2d1885507a211040c0414f944e00fa025c03f016601dc0fb8be917c627d453686390ce6066c0258be6816701dc296803f016616a46378be317962d945908ba317ba1714390830d0e1203fc5d984df01bd03fe5ee870916422d941868be30e4217145e58c6f0a5a046c76e857d1782163c270834307a21fba059c0770a5a00fc08d82af0896060482e8bbd03820c5454a815317d22f8c5ea89f5174629b45d98639016501de01f839b0236004c03b8337023615fc18a85e70f7101de009803f02360e6c03b872d0bae1ab4040862f0a5612342458aa905ca0ecc3b3847280ef053c01f817d18de03fc03b82bb06ca2c3c22b8b1681ff31bc76e890701fe01dc7338a4304a103fe07f85ff17b505f6009803f0cfa41745de8313062a08c461a414f802600fc08d839b0e2a15e488781e90ca62b3c0d38681029d05b683387f882a715e41cd845f008a4032092c85f0251040e5f48be713ea01f60c48a6c80e7065403e8a30809708fc14887d6807f012c081812500263b242c1803f1de6054c3f283a1176601cc5b28b2112d62f2a0a9c7f10ece1f62081c04b007e0e9c09280130206065c5d98afb05062f742a187e516ca2c84334830d0e162f2c26f90bf17c5040e025803f074e049400985430fca00843c4872f02fa05fc5d985810e1606f434b8817236229b4039854502062f74758803a8207004c5368afb23621f9434191591272054c1398103169a2cbc5a085c9087240c2081cba300f6364c6d3816d020505fe01f853d024640dc3f8876b09c6049438a817f0c1e28241ef87df09d600a41018b8482ff0b3c2fe86e6824b012c3c4803f0e5e19ec2f584b30d3a049416f84c70da505ae4fc8a1f145237f44cd415380262d92092c7890e5e1c5432a85eb09661a741cc816b0379040e11e8c5c81bf0f5c3f740c9921a242c4828239120502ce38584af2445012e025810317d1012e025803f02061f9405980e30d9a03243f08b65164225644fa8be717ba0c34384863f0756150c0c48757116222745368813109a0e6434685cb032e2ecc5e5816d06e6192c7f240c9807e012c05980e302061f944ac89f517ce2f745d1863f0ae60dc41e883d71766138c94740b38096441c08180b312b21b34025803f1746))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc4488806300aa0cdc3b48083153e13b40c78a8b00420bec34a885d04d204b44fa8009015a0f1c0a340ad8082006c18783370ed61cc41ab83af0159020e2e780930c01018e00d830f066e1dac02a8041031e00843988357075e244417d869500d2084438a84a3151602b40419243081e153407b80b70a1a01bc1e8826900c6017c4fa40838dfa176c041850a815b1a6428c4063879a207c759814680ab1c5400d830f008210348158123021e3edc3b483991d1e0e1407e80690e620154123824900c6212c3cc843b0bf2014c36f84db1516008402b83c9079e1adc05b80bf0a5e02b4025c7cf00be012a05fc06f086102b600d8fb70e62018c18780410e2a40ac02a82470246014c1e4810f081a1da41cc85f900423a3c545884b04923a0c17d852f02b2006c7db8399070a40ac087812301fa103418780690876014c1ee84db25821f3c0ee8a7f0103037c10940638082006c7db876b00aa1a64124851880ab1c5400d830f008240ac091810f1f6e1da43b583991d1e0bec1c280fd0e620d5c8f8834915160084495884b04d620644fa80630dc21c6c3e78a04809b1e5477e92a08083006c0208267246e0edc84b87310e2a0c3c0a0800f0fee009c46882090b3e40ac07e8fb7070a1da43b581311e56013402a82fb121e01a48b390e900de4a8477e81dd005d0156425807105f638a47208e3704c20a5c4ce8081133623e44c88997133217bc056404d8a8a010600d8731061e1c54020804d111e07f40039093018a42f405a813b21f6020c796875f0862053419b404d8082006c024cfb70ebe40ac09187310e2a01241a6877f217a14441034049861e1c54062800f0a224372020c01b0e620c3c38a891106b6010408f814d029601240268055044a0e243ee405580361cc408f8123153e3aa4083404d98de006c398830f06b6052c0a6812306ae0ebc19f8fb704a61dac1cc82fb05b220647148e411c5a361406080548093006c398830f06b601040a5814d023e048c4888715009208a404983890861012600d8731061e010408f812312221c547db8769008b200c3c040418036469c81580bf153e31bc024830f066e1da417d873106ae0ebc6c18695042201a4488871509da041c03e8041008a013401a8269086204b4297854f0c0613c428a825e817f1c5400d830f0e6224448158049012640ac118822910060382049c5fd0dbd012600d830f066e1dac8158049012301348cd4049818e31bc00d830f066e1dac81591a70ebe1da417d873106ae0ebc6c18695042201a448881792356041c101814f151600840a980d10efa02fc049859d012207bc24d804881a3006c18780690e620d5c1d7902b234e0cdc063814f02a600845458c6f0ed61da417d8d830d2a084448881790e2a3d6c35d80a9169e127404880498932153428680fb07a2034423381c7009103460108a8b0e0e06ac2fb814712ea169412c80d082a71dac3c8414f803640ac06391ab04061cc48d3830f066e1dac402876906ae0ebc6c1891101ee083a063c01b061e031a09aca151f6d04ae3c48556825312ec219411b85e2389208bc1350fc9044e742828f04761f0c0588302820f1c547bd40ff89a210b207dce411c6e36e46c5829b122d039e54f89a881bf1c6c5d240d78d5a4a0205cc4c70859029631187e48073024c17c8038813f2a7c11b809f00823a72049c0a5240d02064ce89a111f226644cf89a3090e159c0d84049817231d200dc01b06224174006c01b06220e4c07d804901be0034397801b06220e4c38a8205050209f413c80ff01ce048c02980130b1640041e483c309624874049837d0ee63ae415982ad056a1db42c0847901ae0202024c01b07260c4407d800d0e5e006c18883930e2a3ae481f804903fe162c89c8703063a17444da40df801a1cbc00d831107261c547d98591075a037c073854102261b8c0838380822739cc56a8526820f16447d988b30f161cbc140827d020e20cc1e489db0c321ffa083c3630a45037e00d83110726037c07dc63d207d037e00d800d1f660eb418883930f1616441bb8379020e224a061c45b08aa3682042c69d0f121304369407982722fa202dced3034500ce22180b6801b003408d80fe801b03fc00d800d00660e4c3c483110c7a021475c82ad1ce9014e087811f005100ce00d8311072603fc31e8205001a1c5402d80530e5a021423d803304f2037c0248079021e1eb43cc808307921b5431784790186044c25d405380b6006c188839301fe18f4102826f001a1c5463780850d1a00cc14088b500263ae41088079055a27d413480fb02b2136421e838304ee1a4402940fb8af604ac1f48428810b016c00d8311072603fc31e80fb1596021207dc8f70035016e006801b072607dc07f83110c7a3ae40ff805b0c91038e8348fe081871d7434687711eb644147e5847d010605dc25d405384ee032c0614035878a00d2006c71500360c44006872d00a603fc0718393006603ec306863d040a037c1fd87ac81f70c4438a8221022e0752071c7150d1608b42e784c31fd21e0205ccc4718b6319c2c280b88197211c7f040b9981a311c63b8c5b0f66319a029c00d00360c441c980ff0c7a014c48f80de80a7006c0298eb8810b0c441c980e31581014e00d872d06220e4c38a85cf04521c0c0298ac1051a39ca006c01b06220e4c38a800d01ce) (ReplayFast.packedGroup 6 0x45440099205003902ae0f5873c814b170421288bb1c5238dc6dc829f1f7102263c58823008d013e0448119009d012602481d081432f1c4aa809f870a1f044c240998a7a0a9204bd1cb0a6a3b8a00ec1f3003901164f78367156d00fe3988317075243ec1af885702760b9c12a401d802600ec004801d22a2011401f806900fa03a40498985231e2f1c4aa4093872a1f02048c73921e21d1c040898512a9020e7c78aba81031cc41ca83a9026e405201fc03b008a03a48a8918f003a004c0048739247e43c403487470d56093401f898512aa19ac7a94045a2a2004c00e808106da151402240818102005491f86ab01e6222441c807924021ec40858144810300543e0407d94e619c43338b9e80971c1c02588a30e7a1b745434079a47e478a025c83f009500fe3988317075200fa022c0150d1605042c087af0f82011430386ff0baa3a940e8877306b9011600a868b07c20fcc15e87d31e620d741d7892c803b007401d806900764544004801d008a2f1c0748a7700f9011600e91510076118400487390e4e257c074804500f201a44aa40798e8e43c200ed1510076118400980090e721c1c2a2814122ce113403c8a7706da257c5e388e7116e075c04b88611dc646d436481b30a6e00747a94079a45248fc03c407d88c2084a022c03b148a0d9c02240798dfe478a038c367147d01a68da85332395018e37e81151c3501760a0830b08221dec8af405586321f52029c0af06ce0f32026c04d06ce055a028c68b1d1d01360268a470cf22b1a026c6710ce62902025c4f910c5012684b8245019d00fe43e910480771ce40034009a2a20022009d1510025006e33e8e8e800f006c7738006805f09fc12e401980f227d2003c01b0d4a006c0038789007e099c00c8aed0d4600bc02981bc805f012409a4019803600fc0038889076e1aac18780690fee48dc84b90e9004e08248158fb711a2229c00c84cf0156151402640198036001c01f8267076e22243fb92370d560c3c03490e902821cc438a800f20563edc0118179004e234484b8209114e475c3b58f2b247e212c010838501fa136c00c80990c1a012c017812509e62e8c6048071113a21ac01d8a9103b629fa017c52f181201c4425802100120154017805109aa01bc10b81651da61c3475980d9018614dc5ca4055801230244258021019222c443c80550a6e05ac4eb4055932e049c505404b981201c442580210096049427987cf113a30cc3c38a7e8097212c010800909f501164c9866d13e100fe00d8007007e01148d38123009606f4351878900a7087c2c0404b837a1a8c2d88ec8808b001c01f801b008a0126351878d061e28541d2897b066d0116003803f026a006a01fc01b000e1aac18780690e621c5401f91a7073206f43438123021e047c19a822d212608941ad8389029a052c022804900361cc418786ab21260d6c0a5814d02461c542c080b907820f0c03e40498f12006c398830f0e2a0a8c30680fe808b1a740429085069d010e03787e880830e84935403f807e001c00d8731061e1c540208495153e010c022804909da080403e8521013d01260228007007e0104021801b0e620c3c355878900d2048c19b876900721df478780b700de1da40b38ed306fe1b5a022c007007e0104021801b0e620c3c355909306b62a7c24a80690f121c540a683370ed200e43be869d00fa15342764043953e125400d830f0e621c542a781ad0caa01f41dc84ec8083006c00386ab061e01a4398871520563edc02487690ed60d6c0a6814902962bcc01c8f0f1e5a10c400d87310e2a0c3c00380690d563edc3b4803f20561dac024835b029a05240a58af300723c3c7968123078604a41fe403f8036001c01f87310d56424c1188911053900fe003801b2056043c091840d0d06006c398830f0e2a0112003c01b0082001c0a0903b0922104437e8b870ef62e2a003c0550082006c398830f0e2a00fc8d38123021e014c003817100ba10c400d830f0e62015401f91a70246043c02080530492017438a8171000e01a421784bb0036010402a803f00a6089411591a70246043c031839901421d94297884b004203f41168d9f022e10ec26d804b0085017638a805c80c71c5400d830f0e62010402a803f234e048c087805302e2001c116878b0546153c306843080a7006c8d3810f04560894398830f0e2a1e6446a805280af120c47e40439096008402180a5017a0352021cd9f1096008403881170f9e010c458897316de213437540439b3e212c01081170f9e020201fc01b061e015402087310e2a1a5402b82471d060924003804301fa048c087811f06663e1405680a101ae020c04984db1d52008433287670d120f241e7868f0d6e01fc28c806300be27d45f48139007e222c21784ad0d8d018e010869507a614bc3e780908087015402b80070082006c187871500c605bc02180e700ae1c54020801b061e0154003806302de1cc430d86ad0086008426d86b7066e1da4124869500d2180404183d102761ae4062815d0a5e0dfc73689270156212c53b909d0122017c196409194ee1a54196808180420202021c3370ed618c4048804280c71cc418783370ebe43ec3be834d02c605742d9810280af0154020801b0e620c3c38a80630246047c0568ea90782015c1e48628815b0c3c1a0810680c7006c18787150082)) (q (ReplayFast.packedGroup 6 0x3a400085e3004e15dc0058069006901260cf87bc806b017c053805700fe0282005c00b0d1a153c1f480b9006a005402c806b048a424c02440278a9e472c02f87390bc601f400280d7004e46d42ba86cf0c221f4c046c1fd00ed0166814805919023a7203bc73105b20ebc1ab40538e1e320428640158aea1842000c05f00a6000476e804f011e000402f80531dba013c2f180150a8a00b200ac68d002a028c16080910092062c0b9400180a6178c03b80010119024600a902506aa0c640e8408f8d1a03cc35588890f122dec55240019f3e0002046c05300ee3e7c2f1868d002a1514473802d10522d3c448804905860d540e287b080ef017c2f1804f000a14f4016405380be01dc3438053073a0234081804e811b014c42f807680a7017c39c8ee3239614d4074873d1146219c0298077011a43c43a386690e723b8c8e5805f01022614491806c811b1a1c39886ab08d204ac1d88b7a80a71ce403e8053000a19d410880ec80ef1ce477191cb0a6a03a402f85e3011a1a3403b839d011e03fc08e906305b6455c04080ac80ef017c07487391dc6472c29a808d0e7a228c41f88670e12024406691b5017a0384821905f01da0ca410885e916ee191403b8aa08123017c39e88a310ce1ce42f1805721e2171c5bb856d0121033602f80e90e723b8c8e58535006a023205dc911005100d6346854d07d203dc77880b902221c1437c87011d3a09fc037814b006a3ec41ac890f08560ec4408408d8e721cf44518867009e0234017c02f21e20a84862402f8d0215f408e839d235e19441f883df0dfa139c3a680bb005d0236002821106de17fc076400b811a0fb4005402d8282009c200802d0fa6223c0b940018a8a050400a8687000203cc355888911ce02dc3da80cd00de0b0c0b191572295040e04780ff80ce1ce48e58ee3236a1c6c099873c81cf024c033805f0e72472c77191b5130a1c6c39e88a3107e03840739132817b147c1b3832080af015c1b38af8814b02f434687390422017c2f1915723963b8c8da871b014a13742b4873d21e2228c41f80ff073a023c41540ff80be03849488985062e11640bd9020803b1ce402f801d000e013e39c807d1dc608e48da401d803a048c8d3401d8e72084402f85e300fa009c8e58ee3009e1c6c05285350ad64a44878873d0bae228c433801d0bee0a844c240658afa047403240fb8eaa1d443a780aa81db4a4483089d8815702f405540c392aa4a4419480c281c3212c33780e11575039e42580e681d70ea48b140e7930a02f439e88a3107e25543a5855b06522d5c5ad905f16a903864ab8bbf0f922ec206ec57903d23df2045c57f011645e2051c08f073a19fc2bf82db0582096c83181a904f609fc06e80eb060242cc051848081bf2e9c2b08ba8806700cc2648bf481b3226c60c859a80671abc019406780ce0d9c0db40338cfe41c432d8287006502ee340801d201a0acc6188660804f009c44040878e960e1c43140778cfe0e541408489011a021c05d831f0ffa0dec16e80770886197a04fc70910c642642ad821d0ac500363da8084800b1ce40038005001a003e55a836713d900360078385001a3edc04f40d78e3605d204fc00f013e0032007c03b001d012e17190e0801f3d4c025836f0e72001c0258675001a017c39c800f23963b8c03680cf8e9248d2007c04b001a017c39c8ee3047246d4516800e809704fc006804b0a9615d433a805f0e0e1cc43c5892b05b2029c1d78bc7019e43ec1e882eb0592415a053c78b0e620b6405380d48097003439c80070cea017c39c91b50f160f5c025837100d243c447381ed01ab0dd439880770efa43ec2ca89aa81a30f5c27e40cf86e22bdc5ef40c78e6203ba039c7130ca9003674487390019013e027836700e5012e1eb804a809f013c06340c99c52385c6b88db903260852063caef0ce22b0a062c5df0be9030e3a7835281830e742f240558bb6015205fc7130bb102ee2ee844481731394202407581da01d2057c671218102b62bf85e6814b19a405d407d9ea62e8a02ec3191035014634787fa809f19d447a404d8d5a090200ec2230ec21122007c71309c61cdc0a088c10c1e003c20487d28037134c0378728800b0014028800880270c5c8e48340801300146cc800517da004c01d80090e720074026801b21e21d1c902802b16e63a3c1e88767125602b2010c397202900760028b73000a2fb400d8a7700761184009800907a2463c8da801d00d2012a00ec14107c20fcc02e802c8037006c002c005003a0084031860480430fbc002c021000a004c01d871100d21cdc0a08c828043001400e80131dda0084345839d04c6013c02486f71222200a010c03b000a0674776807d003a004c004873921e21d1c902802b004202ac38c80448043004c01d873900120014776819d00fa43c400e920500561d1c56780ae800b02e400e8005073a1a2c009803b07c20fcc0108049014a01a205cc3f307c20074002839d0d160f44009803b00121c4439c8021236a01243e9817301d2472c8878ee30e7a15a493340a58fa605ca010c39d0d1648a491f86f70f9a0744488400587a2007401d800922a2462405283b5000a0084056c739236a1b2477140a5814a00742bc803b1e5601a2052c0ad003a15e48a88183002600240f4854f0e621e2c31680a4815f03a49188954815b) (ReplayFast.packedGroup 6 0x18fc31a826d17d22f8c3558ad71d921a8c77986f521e2074c1d489fb047608d45368b650da209cc8ff809d1af500162a98001157a00442a9800500020054006885f052601f45f9917116ca2ecc3a5806a802b2dfc040400d8aa60014008800d21e23b8c00089590ada4634047400d8d561cc4343846907620054444800c802b1cc423483b10d3a1e243be86870b3a126c09540118aa6000455e8005002a03c400286ab0f121cc42a98015000229b433b8bd1244a00c4878867b0d3a11a43be820d076212843f380b7004200d40a081fb0a5a004407e806f02b900d6355867b0d3a1e24398877d08d20ec401c40219dba047401040318aa600044fa803116c9008635587890e620082018d2c904e62194065880d0d1e01047cd40218cf61a74234877d041a0ec404282e11e8a016a00ac0010aa62f449128ee3000a25642b68ef521e2031c00285531dc600044ac856d17a2489477a90f114da19dc1cf87310f1200542968030802b02fc03940058aa6000455e80710aa6000403f8005002a07ec00a836b0aa63b8c0008021064a2ecc35f80550c16013a010c36b0aa6000403b82191dea015200ac5531dc6000476e806511e20084443801480430dac2a980011dc60e74192901900aa2f2c0b480e2802b154c0008081006a00ec01090f1049209bc77a8301230a084410c825b05a900162a9807f00e2000400a81fb22e22fa433780571dea43c43408b6517661d2c002859b1d6a03f42e283d107ae2f8c03e92cf04f6030202bc21900ae1d2c4f04057a2e22fa433782110432284c043805705b60f5c03e40158aa63b8c038807f002a15ac8bd807c802b154c00091711dc62fa4337808d16ca1d2c00a408d9dba23c408e857d17d219bc3848211043227843a58a23116e21541ce85851e7605a40d381d705b616b4257807c810f1c2450989e1070e021c3ab8057111620241e883d714060bbc195906280ff01c42a980011dc646344ac856d00fe023401a90f1011f07d477a408d8aa600045f4866f0a5a154c000918d03ea00c203fc5531dc600045f48071012600042a98959231a14b42b6866f0aa60004384889d116e21ac42a80770432473c0028eb320c243c407e83d117c61a0455489b9086e23c47348bca80ef154c00089f48063082c018800480e3154c00085e3046a01c457e89b714920bc410b82fb1c4d01c62a980010bc608d45e882fb0032389a035c67507ae015a030c31b24a501668a280d080af1c24759889b065221a4420823280ab2d9401a8be6809f0c9c82f8bc080971d245e5403b8e6203aa01ac31707523fe2019c57b08ee10fa00ec73101de195200ac2a11d65004610e80058e120362000c739000e004400280e50bc600040088015236a1ce477185690a6e017c00e802d0cee4a4435f802a805b01c44c94027a41a037a002c5e30002004400a805f046a013c5678004802b3e7c271853d1dba1c4c0a08737000a10047bd40118076009c00a800100be472c03491b50e3600b4008803300be00048da871b00221cf445188670bc608d439c801d147e269417e85f720c217cc87883d1008a170c33f82ed0a9e06fc17f811b1575004639e88a310ce0d9c07c89930cee00442c984f7018500b68e5871b00be009c034873d114620fc8da80010e723b8c2b4905f006a00b4019c677147d00b602f8001004e01a48da87391dc615a48e5871b0e7a228c41f905f006a44541e88867002a007417e802d252243c439a85d708c200ac33f8459006500d61b38329064e264c33b9290805b418420b838f2521009e00a8001004e00b42a68637098e0fa48f7402d8002009c230801500be1ce42f185f1046a472c38d854d01ee0fa405c802d1d3a1e540aa80c90a6a3b8c3c7875b05d900b600a854d1de21be41f1831901ee048400085e3046a15ec123805523e20d5c172813d097600b2017c0a909921052013d17b002900762f188d6802b00ec00a805f0e72472c03e80d72369005639c8007003a0004013802f000a15d42a586cf002a0c64046402f8aea07a408e81510f8d009e00e800104ae0e7c00285750a961b3c00a81fd062e01da00ec739000e00042f18235004e000400e8005023a15f48d7865107e21e742738e790de20252013c0010bc608d400e8a1501d20e14000805f0e7200141cb809706121cf44518aa3013d007601383850e7200042f184f100be007400291af07a23b8c8e5807d0a6a15ac38d87ea804f009c39c800100be178c11a8005023a15f48d786511dc6472c1e883f10f3a1c04273874d0e3614d44d98095048e031487840278e7200042f184f100be009c1088005235e3b8c8e5804507a214d402540278a9a017c39c801d012e38a200ec0010bc608d2000c03b003a2594000401d803a1a1c3ec8000803b007400080270aee24aa016c3e90c2210d41238052804f00748e5800100be1ce403e80d7236a15d4495401d80be472c38d87391dc614d439e88a11092228c41f80010e6a007401380a5236a039c16d8b6d20bd009e2bd854d1de225a426d83f7048e201c1ff9242803b017c8e5871b0e723b8c29a873d1146219c000804f003a00bc00240018bc600040138541005a2b3c0728004804f0004013868700c20f6c17b86c0804f472c000802703d200d43c5878e806b00042a7839d00be1ce403e80d7236a047404086b0804f))) (q (q (ReplayFast.packedGroup 5 0x154c006805f1dc6003c016801523961c6c29a873d114620fc0028493005e00748da807d01f6445433c83d1015622641da4005801a154c000800f002a3b8c041801f236a15a401680830ce63b8c8e5853500be1c6c39e88a3107e0004007911507a20084018806d005600141da40318002003c3a58ae1154200162e8867d033a001401d402180be1c6c1c680cf092d007e00685531dc600040078015239614d402f871b0e7a2294383801f237e01f423088f3246900562a280310d960022006c553000200345ee85450d9600543538bed00f100562a9800d00022f7400a91a914da00c403e867900421c442a286cb02824894771873700322fa425786bf0a5a22744b2915110621e7c63f90f10d8e181434883d120fe3172002d0d5000900c61f591070d121c4439b81410a8a31fc3658606801b154c0008ee3244a29b45ee8021001a1a9c24991a9176600bc03e8679003a2af445b88450d0623c429883230b5e1c7c1a08be2803b1d1c00e90f0805f1c44263910707d638ac39580f51fba1bf437b880310ba3012010cee30a8615a43c9400d8aa62fa49128ee3004246a45d9800d00fa2af4478853117961d242c280ae801b2ecc8d48a6d17d219cc771802f157a00045ee8689244a23c45e585310b0a0032017cbb314da2fa43398ee3157a256491288f1020a1374298804b0f9d00862a98a6d05f600640008bdd07de46fc2a6801f12b201f449c807b196232cc45c8914803f15348df83ef0d12076407b857b220e02e47ee86cf1e8600cc00f805308ca1a7a00fc54d01ee15ec28283e30242014c164880703fe0d3c01781090d3d00763c487310d3a11a43be901f076244da00ac0990a7a1b2a006c4df0e92402c457842107a2007a005c55300022f72002c1fd187900062a980070aa6000455e80050a9e1e2c1ba855300022f2c00581e90af22b3c8d080dd0f1e16ec49580a711e22fa4256807d0b0643c401f84e105ae1f6c023913c801700143c583750e62003400584d100062aca005c0010aa62fa406980010aa600144ac800d00162ecc082918d1796159c3a480150aee01ac03e401589be00142a787310aa624ac79580a701b643c42c188bd105e01f41e884c50091002e0008553000a153c5e5878b0e6215d429c892b014e0b6406d88f1001643c41d7858309c201f42e3805121f500360008553000a25642a78bcb0ace1cc42f1823517a200341dc80030d5606b45d9851900fa041426f876300b20074878400d8a9e0dd400c82fb001a1a6404d892b016e15dc008c1ed003601bc9608166801b31bc71340058aa600140008abc800b00142a9800113ea154c00085e30432) (ReplayFast.packedGroup 4 0x2e38886fd0ba6002a008c68b0c02182437b822f01750036014813b122243741ac400b8e6e1f4c6158028800b050c00287ab04990026000800f0015001639b8060800700040068003002a003a001c00500264684000800d001e00440048fdd1dee001400987110e620dd43558003077202dc37981ed09da416c3e24013801a472c38d8001001e017c002854f00223d4c0098579237e07a48da80690ade13743d0873d01fa22840b38161109200f409781c3248e145a009c001001a003c00880091ea6001401680830ce60bec8e5871b00be1ce438384611eba006c3c580d5027e48d48788bc712aa22c421c806910f2433c2ba892b00890046002800d00020074007400d800a1a4c5e5800d01122ecc008807d0ade29b433c85791e562f0426e91a9244a1cc42a780a701b602cc0c64011800a289c006c005001a14e42c88fb311660da4253892711cd003600283750e6200340088e910d56000c05b84d70a9e010a008c00506ea003417d801901361a6405b8013073e17ec2a7801080270c5c1d4803b002601340ad4019800a0034349801912b229b417d878b06ea1cc41a8807d00f6153c49c801b01aa43c401f81131b5609cc5b2401d8f161314080868907d60d442fd80f5118e022c44c81a11d5e4362006c005000215445ee40058002)) (q (ReplayFast.packedGroup 3 0x6c0139115231610642c2883d03c2079c89f884d0d5e233487840218d163154304401787de018c3004011801200443c680158012000c2778025002e089c00a4013a3962f02008c0030012089c00180090d161c4400887350b9e154c93e91071d1e43547718013235201f44b28c65035e007409d8019003610643a4913f0d1e3fa48c581d711d2107c02f918c803f46d45d9401ba46a2f2a00cc13b1821004600180090d16004402e91e28023000c00480190036004200ecee300ce00dc5e040118d1618042e9801080371cc412690dd217a02c405a859d0f0900661f083f3002b1cc4006401381062fa2006c7d30019) (q (ReplayFast.packedGroup 2 0x3600486930002002c001873100421c441f783f307c21f4c00680230baa1b7a005c00f17b90026001800900222594002c2270d1600143048601045e002a002c3f307c200143e640118006002434587110022005439a85cf0aa63b8c00982271d1e18041e88017220e1f340d7801f003a01f4086813b0032) (ReplayFast.packedGroup 1 0x7608001000e3b42000c0011d82001a000c0090a9e000c00086930016003c002800c801f1a2c39a90d51d1e173c11383f3035e319409d807502c5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29871 : (runProg 6 (evenMask 217) (s29871,get4 s29871 0) p29871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h69 h76 h84 h96 h100 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s29871 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3563,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R Z5145 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1787 u36 36),Z5733,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2607 u116 116),(R Z7351 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z270,Z3808,Z270,Z270⟩,⟨Z1058,Z5278,Z1058,Z1058⟩,⟨Z1976,Z5954,Z1976,Z1976⟩,(R u126 Z2807 126)⟩,⟨⟨Z450,(R (R (R Z4908 u32 32) u84 84) u96 96),Z450,Z450⟩,⟨(R (R Z1233 u84 84) u96 96),Z5421,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2171,Z6326,Z2171,Z2171⟩,(R u121 Z2963 121)⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z5039,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R Z1498 u125 125),Z5570,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2396 u109 109),(R Z6816 u116 116),(R Z2396 u109 109),(R Z2396 u109 109)⟩,(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3644,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z885,(R (R Z5168 u84 84) u109 109),Z885,Z885⟩,⟨(R u100 Z1853 100),Z5768,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2658,(R Z7510 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z317 7),Z3858,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1087,(R (R Z5327 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u71 Z2018 71),Z6026,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2855⟩,⟨⟨(R u76 Z481 76),(R (R Z4939 u32 32) u96 96),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1288,(R (R Z5441 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2233,Z6398,Z2233,Z2233⟩,(R u57 Z3033 57)⟩,⟨⟨Z692,(R Z5070 u84 84),Z692,Z692⟩,⟨Z1553,(R (R Z5605 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2459,Z6953,Z2459,Z2459⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z940,Z5197,Z940,Z940⟩,⟨Z1898,Z5800,Z1898,Z1898⟩,⟨Z2681,(R Z7728 u116 116),Z2681,Z2681⟩⟩,⟨⟨(R u7 Z340 7),Z4086,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1127,Z5366,Z1127,Z1127⟩,⟨(R u100 Z2062 100),Z6090,(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z2897⟩,⟨⟨(R u76 Z529 76),(R Z4971 u109 109),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u28 Z1344 28),(R Z5486 u109 109),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u76 Z2275 76),Z6582,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R u71 Z733 71),(R Z5093 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),(R (R Z5623 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2506,Z7064,Z2506,Z2506⟩,Z3390⟩⟩,⟨⟨⟨Z141,Z3762,Z141,Z141⟩,⟨(R u28 Z981 28),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1949,(R Z5835 u109 109),Z1949,Z1949⟩,⟨(R Z2770 u125 125),(R Z7848 u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z387,(R (R Z4462 u32 32) u96 96),Z387,Z387⟩,⟨(R u71 Z1165 71),(R Z5393 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2095 57),Z6174,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2940 57)⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5006,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u28 Z1396 28),(R (R Z5517 u32 32) u96 96),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u62 Z2351 62),(R Z6666 u116 116),(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u76 Z785 76),(R Z5113 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u100 Z1741 100),(R (R Z5644 u32 32) u96 96),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2556,(R Z7236 u116 116),Z2556,Z2556⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3570,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R Z5150 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1793 100),Z5739,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2612 u116 116),(R Z7442 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z290,Z3825,Z290,Z290⟩,⟨Z1067,Z5296,Z1067,Z1067⟩,⟨(R u7 Z1986 7),Z5970,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z2815 126)⟩,⟨⟨(R Z461 u12 12),(R (R Z4913 u84 84) u109 109),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1242 57),Z5425,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2186,(R Z6342 u116 116),Z2186,Z2186⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z655,Z5045,Z655,Z655⟩,⟨(R u62 Z1509 62),Z5575,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2405,Z6894,Z2405,Z2405⟩,(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3651,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z899,(R Z5174 u84 84),Z899,Z899⟩,⟨(R u100 Z1862 100),Z5774,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2662 u116 116),(R Z7562 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3862,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1101,Z5336,Z1101,Z1101⟩,⟨(R u71 Z2023 71),Z6042,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u127 Z2859 127)⟩,⟨⟨Z485,Z4945,Z485,Z485⟩,⟨(R u28 Z1302 28),Z5458,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2239,Z6422,Z2239,Z2239⟩,(R u121 Z3047 121)⟩,⟨⟨Z702,(R Z5078 u84 84),Z702,Z702⟩,⟨(R u127 Z1592 127),(R (R Z5610 u32 32) u96 96),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2475 u64 64),Z6960,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z961,Z5206,Z961,Z961⟩,⟨(R (R Z1919 u69 69) u109 109),Z5809,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨Z2729,(R Z7792 u116 116),Z2729,Z2729⟩⟩,⟨⟨(R u7 Z344 7),(R Z4154 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),Z5373,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2069 100),Z6110,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R Z2904 u64 64)⟩,⟨⟨(R u76 Z573 76),(R (R Z4981 u32 32) u96 96),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1379,Z5495,Z1379,Z1379⟩,⟨(R u100 Z2279 100),Z6606,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z742 71),(R Z5097 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),Z7077,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3424⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3778,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u28 Z987 28),(R (R Z5243 u32 32) u96 96),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1954,Z5845,Z1954,Z1954⟩,(R u62 Z2777 62)⟩,⟨⟨(R u65 Z415 65),Z4566,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1172 71),Z5401,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2123 121),(R Z6226 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2946 57)⟩,⟨⟨Z599,Z5014,Z599,Z599⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),Z5542,(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨(R u62 Z2360 62),(R Z6682 u116 116),(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u76 Z797 76),(R (R (R (R Z5119 u32 32) u84 84) u96 96) u109 109),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u100 Z1749 100),(R (R Z5650 u32 32) u96 96),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2570,(R Z7281 u116 116),Z2570,Z2570⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3595,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,(R Z5154 u84 84),Z864,Z864⟩,⟨(R u100 Z1799 100),Z5747,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2623,Z7465,Z2623,Z2623⟩⟩,⟨⟨(R Z294 u69 69),Z3830,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1074 u69 69),Z5305,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1995 7),Z5994,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2826⟩,⟨⟨(R u76 Z470 76),(R Z4918 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1268 121),(R (R Z5433 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2196,Z6366,Z2196,Z2196⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z664,(R Z5059 u84 84),Z664,Z664⟩,⟨(R u62 Z1520 62),Z5582,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u127 Z2433 127),Z6919,(R u127 Z2433 127),(R u127 Z2433 127)⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z910,(R Z5180 u84 84),Z910,Z910⟩,⟨(R (R u100 Z1868 100) u116 116),Z5780,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2667,(R Z7671 u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z330 71),Z3873,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1107,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1107,Z1107⟩,⟨Z2050,Z6057,Z2050,Z2050⟩,Z2864⟩,⟨⟨(R Z514 u12 12),(R (R Z4953 u32 32) u96 96),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1322,Z5466,Z1322,Z1322⟩,⟨Z2243,(R Z6442 u116 116),Z2243,Z2243⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u7 Z707 7),(R Z5083 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1598 127),(R (R Z5614 u32 32) u96 96),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2482,Z7010,Z2482,Z2482⟩,Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3737,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z968 u84 84),Z5218,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1923 u69 69) u109 109),(R Z5818 u109 109),(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨Z2743,(R Z7821 u116 116),Z2743,Z2743⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4262 u32 32) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1143 7),Z5377,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2073 100),Z6134,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R Z2927 u116 116)⟩,⟨⟨(R u76 Z579 76),(R (R Z4985 u32 32) u96 96),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1386,Z5506,Z1386,Z1386⟩,⟨(R u76 Z2287 76),(R Z6622 u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z749 71),(R Z5105 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,(R (R Z5634 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u121 Z2538 121),(R Z7126 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3786,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1030,(R Z5260 u109 109),Z1030,Z1030⟩,⟨Z1959,Z5855,Z1959,Z1959⟩,(R u62 Z2786 62)⟩,⟨⟨(R u65 Z424 65),Z4614,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1195,Z5406,Z1195,Z1195⟩,⟨Z2138,Z6274,Z2138,Z2138⟩,(R u121 Z2951 121)⟩,⟨⟨Z621,Z5018,Z621,Z621⟩,⟨Z1470,Z5552,Z1470,Z1470⟩,⟨(R u62 Z2367 62),(R Z6695 u116 116),(R u62 Z2367 62),(R u62 Z2367 62)⟩,(R u127 Z3246 127)⟩,⟨⟨Z811,(R (R (R Z5123 u32 32) u84 84) u96 96),Z811,Z811⟩,⟨(R u100 Z1753 100),Z5714,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2581,(R Z7292 u116 116),Z2581,Z2581⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z879,(R Z5160 u84 84),Z879,Z879⟩,⟨(R u100 Z1846 100),Z5758,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2651,(R Z7488 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R Z298 u69 69),Z3837,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1078,(R (R Z5314 u32 32) u96 96),Z1078,Z1078⟩,⟨(R u71 Z2010 71),Z6010,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z2850 u63 63)⟩,⟨⟨(R u76 Z477 76),Z4926,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1276 121),(R (R Z5437 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2213,Z6382,Z2213,Z2213⟩,(R u57 Z3020 57)⟩,⟨⟨Z679,(R (R Z5065 u84 84) u109 109),Z679,Z679⟩,⟨(R u126 Z1544 126),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u127 Z2444 127),Z6928,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3691,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z914 u84 84),(R Z5187 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1879,Z5786,Z1879,Z1879⟩,⟨Z2673,(R Z7703 u116 116),Z2673,Z2673⟩⟩,⟨⟨(R u7 Z335 7),Z3877,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1119,(R (R Z5348 u32 32) u96 96),Z1119,Z1119⟩,⟨(R Z2055 u36 36),Z6074,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u127 Z2869 127)⟩,⟨⟨(R u76 Z520 76),Z4959,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1338 u92 92),Z5476,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2269,Z6474,Z2269,Z2269⟩,Z3071⟩,⟨⟨(R u7 Z719 7),(R Z5088 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R (R Z5619 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2502,(R Z7032 u116 116),Z2502,Z2502⟩,Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z975 28),Z5233,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1931,(R Z5825 u109 109),Z1931,Z1931⟩,⟨Z2764,(R Z7832 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z368 71),Z4363,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1149 7),Z5383,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2080,Z6154,Z2080,Z2080⟩,(R u57 Z2935 57)⟩,⟨⟨(R u76 Z587 76),(R (R Z4989 u32 32) u96 96),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1390 u92 92),(R (R (R Z5513 u32 32) u96 96) u109 109),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2318,(R Z6646 u116 116),Z2318,Z2318⟩,(R u126 Z3200 126)⟩,⟨⟨Z773,(R Z5109 u84 84),Z773,Z773⟩,⟨Z1730,(R (R Z5639 u32 32) u96 96),Z1730,Z1730⟩,⟨(R u121 Z2547 121),(R Z7165 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3449⟩⟩,⟨⟨⟨Z247,Z3801,Z247,Z247⟩,⟨Z1051,Z5265,Z1051,Z1051⟩,⟨Z1972,Z5864,Z1972,Z1972⟩,(R u62 Z2792 62)⟩,⟨⟨(R u65 Z431 65),(R Z4904 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5412,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2157,Z6298,Z2157,Z2157⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z646 u69 69),(R Z5032 u109 109),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1490,(R Z5560 u109 109),Z1490,Z1490⟩,⟨(R u126 Z2390 126),Z6793,(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u1 Z821 1),(R Z5141 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1757,Z5723,Z1757,Z1757⟩,⟨Z2592,Z7321,Z2592,Z2592⟩,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3564,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R Z5146 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1788 u36 36),Z5734,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2608 u116 116),(R Z7381 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z287,Z3818,Z287,Z287⟩,⟨Z1060,Z5283,Z1060,Z1060⟩,⟨Z1977,Z5958,Z1977,Z1977⟩,(R u126 Z2809 126)⟩,⟨⟨Z458,(R Z4910 u84 84),Z458,Z458⟩,⟨(R (R Z1234 u84 84) u96 96),Z5422,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2180,Z6330,Z2180,Z2180⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z652,Z5040,Z652,Z652⟩,⟨(R Z1499 u125 125),Z5572,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2401,(R Z6837 u116 116),Z2401,Z2401⟩,(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3645,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z887,(R (R Z5170 u84 84) u109 109),Z887,Z887⟩,⟨(R u100 Z1855 100),Z5769,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2659,Z7517,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z319 71),Z3859,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,Z5330,Z1088,Z1088⟩,⟨(R u71 Z2019 71),Z6030,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u127 Z2856 127)⟩,⟨⟨(R u76 Z482 76),Z4941,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1291 28),Z5454,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2236,Z6402,Z2236,Z2236⟩,(R u57 Z3034 57)⟩,⟨⟨Z699,(R Z5071 u84 84),Z699,Z699⟩,⟨Z1564,(R (R Z5606 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2461,Z6954,Z2461,Z2461⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3712,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z943,Z5198,Z943,Z943⟩,⟨Z1900,Z5802,Z1900,Z1900⟩,⟨Z2684,(R Z7780 u116 116),Z2684,Z2684⟩⟩,⟨⟨(R u7 Z341 7),(R Z4126 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1128,Z5367,Z1128,Z1128⟩,⟨Z2064,(R Z6094 u116 116),Z2064,Z2064⟩,(R Z2899 u64 64)⟩,⟨⟨Z535,Z4972,Z535,Z535⟩,⟨(R u28 Z1347 28),Z5488,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u100 Z2276 100),Z6586,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨(R u71 Z736 71),(R (R Z5094 u84 84) u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),(R (R (R Z5625 u32 32) u96 96) u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,(R Z7066 u116 116),Z2507,Z2507⟩,Z3413⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3763,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u28 Z984 28),(R (R Z5240 u32 32) u96 96),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1950,Z5838,Z1950,Z1950⟩,⟨(R Z2771 u125 125),(R Z7849 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4463 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),(R Z5394 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2112 121),Z6178,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2942 57)⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5008,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 Z1398 28),(R (R Z5518 u32 32) u96 96),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u62 Z2354 62),Z6670,(R u62 Z2354 62),(R u62 Z2354 62)⟩,(R u126 Z3205 126)⟩,⟨⟨Z788,(R (R (R Z5116 u32 32) u84 84) u96 96),Z788,Z788⟩,⟨Z1743,(R (R Z5645 u32 32) u96 96),Z1743,Z1743⟩,⟨Z2560,(R Z7246 u116 116),Z2560,Z2560⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3585,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R Z5151 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1794 100),Z5740,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2613,(R Z7459 u116 116),Z2613,Z2613⟩⟩,⟨⟨Z291,Z3827,Z291,Z291⟩,⟨(R Z1070 u69 69),Z5299,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1987 7),Z5974,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z2816 126)⟩,⟨⟨(R Z464 u12 12),(R Z4914 u84 84),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u57 Z1245 57),Z5428,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2187,Z6346,Z2187,Z2187⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z657,Z5049,Z657,Z657⟩,⟨(R u62 Z1510 62),Z5577,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2408,Z6897,Z2408,Z2408⟩,(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨⟨Z35,Z3663,Z35,Z35⟩,⟨Z907,(R Z5176 u84 84),Z907,Z907⟩,⟨(R (R u100 Z1865 100) u116 116),Z5775,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R Z2663 u116 116),(R Z7586 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),Z3863,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1102,(R (R Z5341 u32 32) u96 96),Z1102,Z1102⟩,⟨Z2024,Z6046,Z2024,Z2024⟩,(R u127 Z2860 127)⟩,⟨⟨Z486,Z4946,Z486,Z486⟩,⟨Z1313,Z5460,Z1313,Z1313⟩,⟨Z2240,Z6426,Z2240,Z2240⟩,(R u121 Z3048 121)⟩,⟨⟨Z703,(R Z5079 u84 84),Z703,Z703⟩,⟨(R u127 Z1594 127),(R (R Z5611 u32 32) u96 96),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2477 u64 64),Z6971,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z964 u84 84),(R (R Z5209 u32 32) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1920 u69 69),Z5811,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2735,(R Z7796 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z361 71),(R Z4162 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),(R Z5374 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2070,Z6114,Z2070,Z2070⟩,Z2914⟩,⟨⟨(R u76 Z574 76),(R (R Z4982 u32 32) u96 96),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1381,Z5496,Z1381,Z1381⟩,⟨(R u76 Z2281 76),Z6610,(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z745 71),(R Z5098 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2521 57),Z7078,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3425⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3780,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u28 Z988 28),(R (R Z5244 u32 32) u96 96),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1955,Z5848,Z1955,Z1955⟩,(R u62 Z2780 62)⟩,⟨⟨(R u65 Z418 65),Z4582,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1174 71),Z5403,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2125 121),Z6234,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2947 57)⟩,⟨⟨Z606,Z5015,Z606,Z606⟩,⟨Z1447,Z5544,Z1447,Z1447⟩,⟨(R u62 Z2362 62),Z6686,(R u62 Z2362 62),(R u62 Z2362 62)⟩,(R u126 Z3209 126)⟩,⟨⟨Z799,(R (R (R Z5120 u32 32) u84 84) u96 96),Z799,Z799⟩,⟨(R u100 Z1750 100),(R Z5709 u109 109),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2572,(R Z7285 u116 116),Z2572,Z2572⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z871,(R Z5155 u84 84),Z871,Z871⟩,⟨Z1805,Z5748,Z1805,Z1805⟩,⟨Z2632,(R Z7472 u116 116),Z2632,Z2632⟩⟩,⟨⟨(R Z295 u69 69),Z3831,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1075 u69 69),Z5307,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u7 Z1996 7),Z5998,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2829⟩,⟨⟨Z472,(R Z4919 u84 84),Z472,Z472⟩,⟨(R u121 Z1270 121),(R (R Z5434 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,Z6370,Z2198,Z2198⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z667,(R (R (R Z5060 u32 32) u84 84) u96 96),Z667,Z667⟩,⟨(R u126 Z1533 126),Z5584,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2434,Z6920,Z2434,Z2434⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3677,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z911 u84 84),(R Z5181 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R (R u100 Z1869 100) u116 116),Z5781,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2668,(R Z7676 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z331 71),Z3874,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1108,(R (R Z5345 u32 32) u96 96),Z1108,Z1108⟩,⟨(R Z2051 u36 36),Z6059,(R Z2051 u36 36),(R Z2051 u36 36)⟩,(R u127 Z2865 127)⟩,⟨⟨(R Z515 u12 12),Z4955,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1331,Z5467,Z1331,Z1331⟩,⟨Z2245,Z6446,Z2245,Z2245⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z710 7),(R Z5084 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1600 u96 96),(R (R Z5615 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2487,(R Z7020 u116 116),Z2487,Z2487⟩,Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3738,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z972 28),Z5220,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1924,(R Z5819 u109 109),Z1924,Z1924⟩,⟨Z2744,(R Z7825 u116 116),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z365 71),Z4278,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1145 7),Z5378,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2074 100),Z6138,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z2928⟩,⟨⟨(R u76 Z581 76),(R (R Z4986 u32 32) u96 96),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1387,(R (R Z5510 u32 32) u96 96),Z1387,Z1387⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6626,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u71 Z751 71),(R Z5106 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1717,(R (R Z5635 u32 32) u96 96),Z1717,Z1717⟩,⟨(R u121 Z2541 121),(R Z7143 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3787,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,Z5261,Z1032,Z1032⟩,⟨Z1963,Z5857,Z1963,Z1963⟩,(R u62 Z2787 62)⟩,⟨⟨(R u65 Z427 65),Z4694,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1206 u32 32),Z5408,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2145,Z6278,Z2145,Z2145⟩,(R u121 Z2952 121)⟩,⟨⟨Z628,Z5019,Z628,Z628⟩,⟨Z1472,Z5555,Z1472,Z1472⟩,⟨(R u62 Z2368 62),Z6698,(R u62 Z2368 62),(R u62 Z2368 62)⟩,(R u127 Z3247 127)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5124 u32 32) u84 84) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1754 100),Z5715,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2582,Z7294,Z2582,Z2582⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z880,(R Z5162 u84 84),Z880,Z880⟩,⟨(R u100 Z1848 100),Z5759,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2652,Z7490,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z304 7),Z3839,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1079,Z5317,Z1079,Z1079⟩,⟨(R u71 Z2012 71),Z6014,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2852⟩,⟨⟨(R u76 Z478 76),(R Z4929 u109 109),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1277 121),(R (R Z5438 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2222,Z6386,Z2222,Z2222⟩,(R u57 Z3021 57)⟩,⟨⟨Z680,(R Z5066 u84 84),Z680,Z680⟩,⟨(R u126 Z1545 126),(R (R Z5601 u32 32) u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u127 Z2446 127),Z6933,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3696,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z916 u84 84),(R Z5188 u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1885,(R Z5794 u109 109),Z1885,Z1885⟩,⟨Z2675,(R Z7716 u116 116),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z336 7),Z3878,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1121,(R (R Z5349 u32 32) u96 96),Z1121,Z1121⟩,⟨(R u100 Z2057 100),Z6078,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z2874⟩,⟨⟨(R u76 Z522 76),Z4960,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1339,Z5479,Z1339,Z1339⟩,⟨(R u100 Z2270 100),Z6478,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u28 Z3091 28)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5089 u32 32) u84 84) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R (R Z5620 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2503,(R Z7051 u116 116),Z2503,Z2503⟩,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3757,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z978 28),(R (R Z5236 u32 32) u96 96),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1937,(R Z5826 u109 109),Z1937,Z1937⟩,⟨(R Z2766 u125 125),(R Z7835 u116 116),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z369 71),Z4413,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1158 71),Z5388,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,Z6158,Z2083,Z2083⟩,(R u57 Z2936 57)⟩,⟨⟨(R u76 Z590 76),Z5002,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1391 u92 92),(R (R Z5514 u32 32) u96 96),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2319,Z6650,Z2319,Z2319⟩,(R u126 Z3201 126)⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5110 u84 84),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R Z1735 u36 36),(R (R Z5640 u32 32) u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2548 121),(R Z7168 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3456⟩⟩,⟨⟨⟨Z267,Z3803,Z267,Z267⟩,⟨Z1053,Z5266,Z1053,Z1053⟩,⟨Z1973,Z5866,Z1973,Z1973⟩,(R u126 Z2800 126)⟩,⟨⟨Z436,(R Z4905 u84 84),Z436,Z436⟩,⟨(R (R Z1230 u84 84) u96 96),Z5413,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2159,Z6302,Z2159,Z2159⟩,(R u121 Z2957 121)⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z5036,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R Z1495 u125 125),(R Z5562 u109 109),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 Z2391 126),Z6794,(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u1 Z823 1),(R Z5142 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,(R Z5725 u109 109),Z1758,Z1758⟩,⟨Z2593,Z7332,Z2593,Z2593⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3566,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z5148 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1790 u36 36),Z5735,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2610 u116 116),(R Z7390 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z288,Z3823,Z288,Z288⟩,⟨Z1062,(R Z5290 u109 109),Z1062,Z1062⟩,⟨(R u7 Z1981 7),Z5962,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z2812 126)⟩,⟨⟨Z459,(R Z4911 u84 84),Z459,Z459⟩,⟨Z1235,(R Z5423 u109 109),Z1235,Z1235⟩,⟨Z2183,Z6334,Z2183,Z2183⟩,Z2965⟩,⟨⟨Z653,Z5042,Z653,Z653⟩,⟨Z1500,Z5573,Z1500,Z1500⟩,⟨Z2402,(R Z6879 u116 116),Z2402,Z2402⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z895,(R Z5172 u84 84),Z895,Z895⟩,⟨(R u100 Z1857 100),Z5771,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2660 u116 116),Z7518,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3860,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1090,(R Z5332 u109 109),Z1090,Z1090⟩,⟨(R u71 Z2021 71),Z6034,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2857⟩,⟨⟨Z483,Z4942,Z483,Z483⟩,⟨(R u28 Z1299 28),(R Z5456 u109 109),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2237,Z6405,Z2237,Z2237⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z700,(R (R (R Z5075 u32 32) u84 84) u96 96),Z700,Z700⟩,⟨(R Z1579 u63 63),(R (R Z5608 u32 32) u96 96),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2463,(R Z6957 u116 116),Z2463,Z2463⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3713,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z954,Z5204,Z954,Z954⟩,⟨Z1903,Z5804,Z1903,Z1903⟩,⟨(R Z2687 u36 36),(R Z7785 u116 116),(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4138 u32 32) u84 84) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1129,Z5369,Z1129,Z1129⟩,⟨(R u100 Z2067 100),Z6098,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R Z2900 u64 64)⟩,⟨⟨Z538,Z4977,Z538,Z538⟩,⟨Z1358,Z5492,Z1358,Z1358⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z6594 u116 116),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R u71 Z739 71),(R Z5095 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2509 57),Z7069,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3417⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3775,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u28 Z985 28),(R (R Z5241 u32 32) u96 96),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1951,Z5840,Z1951,Z1951⟩,⟨Z2772,(R Z7851 u116 116),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z392 1),Z4554,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1169 71),Z5398,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z6202,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2943 57)⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5010,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u28 Z1403 28),(R (R Z5519 u32 32) u96 96),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u62 Z2356 62),Z6674,(R u62 Z2356 62),(R u62 Z2356 62)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u76 Z791 76),(R (R (R Z5117 u32 32) u84 84) u96 96),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1744,(R (R Z5647 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2561,(R Z7263 u116 116),Z2561,Z2561⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R Z5152 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1796 100),Z5741,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2619,Z7463,Z2619,Z2619⟩⟩,⟨⟨Z292,Z3828,Z292,Z292⟩,⟨(R Z1072 u69 69),Z5300,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1990 7),Z5978,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u76 Z467 76),(R Z4915 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1248 57),Z5429,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2188,Z6350,Z2188,Z2188⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z658,Z5054,Z658,Z658⟩,⟨(R u62 Z1518 62),Z5579,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2423,Z6901,Z2423,Z2423⟩,(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3668,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z908,(R Z5178 u84 84),Z908,Z908⟩,⟨(R u100 Z1866 100),Z5776,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2664 u116 116),(R Z7628 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),Z3866,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1103,(R (R Z5342 u32 32) u96 96),Z1103,Z1103⟩,⟨Z2030,Z6050,Z2030,Z2030⟩,(R u127 Z2862 127)⟩,⟨⟨Z491,Z4948,Z491,Z491⟩,⟨Z1319,Z5461,Z1319,Z1319⟩,⟨Z2241,Z6430,Z2241,Z2241⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z704,(R Z5081 u84 84),Z704,Z704⟩,⟨(R u127 Z1595 127),(R (R Z5612 u32 32) u96 96),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2478 u64 64),(R Z6980 u116 116),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z966 u84 84),Z5211,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1921 u69 69) u109 109),Z5812,(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨Z2740,Z7809,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z362 71),(R Z4170 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),Z5375,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2071,Z6118,Z2071,Z2071⟩,(R Z2925 u116 116)⟩,⟨⟨(R u76 Z576 76),(R (R (R Z4983 u32 32) u96 96) u109 109),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1384,Z5501,Z1384,Z1384⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6614,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u71 Z746 71),(R Z5100 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R (R Z5632 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2522 57),Z7079,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3427⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3782,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u28 Z990 28),(R (R Z5245 u32 32) u96 96),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1956,Z5850,Z1956,Z1956⟩,(R u62 Z2781 62)⟩,⟨⟨(R u65 Z421 65),Z4594,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1175 71),Z5404,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2131 u109 109),Z6238,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u57 Z2948 57)⟩,⟨⟨Z609,Z5016,Z609,Z609⟩,⟨Z1461,Z5547,Z1461,Z1461⟩,⟨(R u62 Z2364 62),Z6690,(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨(R u76 Z802 76),(R (R (R Z5121 u32 32) u84 84) u96 96),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u100 Z1751 100),Z5710,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2576,(R Z7288 u116 116),Z2576,Z2576⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3610,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z875,(R Z5158 u84 84),Z875,Z875⟩,⟨Z1817,Z5750,Z1817,Z1817⟩,⟨Z2635,(R Z7481 u116 116),Z2635,Z2635⟩⟩,⟨⟨(R Z296 u69 69),Z3833,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1076,Z5308,Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z6002,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2848⟩,⟨⟨Z473,Z4921,Z473,Z473⟩,⟨(R u121 Z1271 121),(R (R (R Z5435 u32 32) u96 96) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2207,Z6374,Z2207,Z2207⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z675,(R Z5062 u84 84),Z675,Z675⟩,⟨(R u126 Z1535 126),(R (R Z5598 u32 32) u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u127 Z2435 127),Z6923,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z912 u84 84),(R Z5184 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R (R u100 Z1870 100) u116 116),Z5783,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z2670,(R Z7680 u116 116),Z2670,Z2670⟩⟩,⟨⟨(R u71 Z332 71),Z3875,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1109,(R (R Z5346 u32 32) u96 96),Z1109,Z1109⟩,⟨(R Z2052 u36 36),Z6066,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u127 Z2866 127)⟩,⟨⟨(R Z517 u12 12),Z4956,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1336 u92 92),Z5471,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2248,Z6462,Z2248,Z2248⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z713 7),(R Z5085 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1659,Z1659⟩,⟨Z2489,Z7023,Z2489,Z2489⟩,Z3376⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3739,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,(R (R Z5222 u32 32) u96 96),Z973,Z973⟩,⟨Z1925,(R Z5821 u109 109),Z1925,Z1925⟩,⟨Z2758,(R Z7828 u116 116),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4318 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),Z5379,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2075 100),Z6146,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R Z2929 u116 116)⟩,⟨⟨(R u76 Z583 76),(R (R Z4987 u32 32) u96 96),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1388 u92 92),(R (R Z5511 u32 32) u96 96),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2310,Z6634,Z2310,Z2310⟩,(R u62 Z3193 62)⟩,⟨⟨Z754,(R (R Z5107 u84 84) u109 109),Z754,Z754⟩,⟨Z1718,(R (R Z5636 u32 32) u96 96),Z1718,Z1718⟩,⟨(R u121 Z2542 121),(R Z7156 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3789,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,Z5262,Z1044,Z1044⟩,⟨Z1965,Z5858,Z1965,Z1965⟩,(R u62 Z2789 62)⟩,⟨⟨(R u65 Z428 65),Z4702,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1212,Z5409,Z1212,Z1212⟩,⟨Z2151,(R Z6286 u116 116),Z2151,Z2151⟩,(R u121 Z2953 121)⟩,⟨⟨Z631,Z5023,Z631,Z631⟩,⟨Z1484,Z5557,Z1484,Z1484⟩,⟨(R u126 Z2386 126),(R Z6702 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5125 u32 32) u84 84) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1755,Z5718,Z1755,Z1755⟩,⟨Z2585,Z7300,Z2585,Z2585⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,(R Z5163 u84 84),Z882,Z882⟩,⟨(R u100 Z1849 100),(R Z5761 u109 109),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2655,(R Z7499 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z305 7),Z3840,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1081,Z5318,Z1081,Z1081⟩,⟨(R u71 Z2013 71),Z6018,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u127 Z2853 127)⟩,⟨⟨(R u76 Z479 76),Z4931,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1279 121),(R (R Z5439 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2226,Z6390,Z2226,Z2226⟩,(R u57 Z3022 57)⟩,⟨⟨Z683,(R Z5067 u84 84),Z683,Z683⟩,⟨(R u126 Z1546 126),(R (R Z5602 u32 32) u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2449 u109 109),Z6939,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z926,(R Z5190 u84 84),Z926,Z926⟩,⟨Z1888,Z5796,Z1888,Z1888⟩,⟨Z2677,(R Z7721 u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u7 Z338 7),Z3879,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1124,(R (R Z5350 u32 32) u96 96),Z1124,Z1124⟩,⟨Z2059,Z6082,Z2059,Z2059⟩,Z2878⟩,⟨⟨(R u76 Z525 76),Z4964,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1340 u92 92),(R Z5481 u109 109),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u76 Z2272 76),Z6518,(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u7 Z722 7),(R Z5091 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),(R (R Z5621 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2504,Z7055,Z2504,Z2504⟩,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3759,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z979 28),(R (R Z5237 u32 32) u96 96),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1945,(R Z5830 u109 109),Z1945,Z1945⟩,⟨(R Z2767 u125 125),(R Z7838 u116 116),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4451 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1161 71),(R Z5390 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2086 57),Z6166,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2938 57)⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z5004 u109 109),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R Z1392 u92 92),(R (R Z5515 u32 32) u96 96),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2320,Z6654,Z2320,Z2320⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z780 u12 12),(R Z5111 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u100 Z1739 100),(R (R Z5641 u32 32) u96 96),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2550 121),(R Z7186 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3458⟩⟩,⟨⟨⟨Z268,Z3805,Z268,Z268⟩,⟨Z1054,Z5273,Z1054,Z1054⟩,⟨Z1974,Z5869,Z1974,Z1974⟩,(R u126 Z2803 126)⟩,⟨⟨Z440,(R Z4906 u84 84),Z440,Z440⟩,⟨(R Z1231 u84 84),Z5415,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2161,Z6318,Z2161,Z2161⟩,(R u121 Z2961 121)⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z5037,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R Z1496 u125 125),(R Z5564 u109 109),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2393 126),(R Z6804 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u65 Z840 65),(R Z5143 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1763,(R Z5727 u109 109),Z1763,Z1763⟩,⟨Z2596,Z7337,Z2596,Z2596⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3568,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z851 65),(R (R Z5149 u84 84) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1792 100),Z5736,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2611,(R Z7393 u116 116),Z2611,Z2611⟩⟩,⟨⟨Z289,Z3824,Z289,Z289⟩,⟨Z1064,Z5294,Z1064,Z1064⟩,⟨(R u7 Z1984 7),Z5966,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z2813 126)⟩,⟨⟨Z460,(R Z4912 u84 84),Z460,Z460⟩,⟨(R u57 Z1239 57),Z5424,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2185,Z6338,Z2185,Z2185⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z654,Z5044,Z654,Z654⟩,⟨(R u62 Z1507 62),Z5574,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2403,Z6888,Z2403,Z2403⟩,(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3649,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,(R Z5173 u84 84),Z897,Z897⟩,⟨(R u100 Z1859 100),Z5772,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2661 u116 116),(R Z7520 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3861,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1098,Z5334,Z1098,Z1098⟩,⟨(R u71 Z2022 71),Z6038,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2858⟩,⟨⟨Z484,(R Z4944 u109 109),Z484,Z484⟩,⟨(R u28 Z1300 28),Z5457,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2238,Z6418,Z2238,Z2238⟩,(R u121 Z3046 121)⟩,⟨⟨Z701,(R Z5077 u84 84),Z701,Z701⟩,⟨Z1591,(R (R (R Z5609 u32 32) u96 96) u109 109),Z1591,Z1591⟩,⟨Z2472,Z6959,Z2472,Z2472⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z958,Z5205,Z958,Z958⟩,⟨Z1909,Z5805,Z1909,Z1909⟩,⟨Z2719,(R Z7789 u116 116),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z343 7),(R Z4150 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),Z5370,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2068 100),Z6106,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R Z2902 u64 64)⟩,⟨⟨Z545,(R (R Z4980 u32 32) u96 96),Z545,Z545⟩,⟨Z1378,Z5494,Z1378,Z1378⟩,⟨(R u76 Z2278 76),Z6602,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z740 71),(R Z5096 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),(R (R (R Z5628 u32 32) u96 96) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2512 57),Z7075,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3422⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3776,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z986,(R (R Z5242 u32 32) u96 96),Z986,Z986⟩,⟨Z1952,Z5841,Z1952,Z1952⟩,(R u62 Z2774 62)⟩,⟨⟨(R u1 Z398 1),Z4562,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),Z5399,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),Z6214,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2945 57)⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5013 u109 109),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u28 Z1409 28),Z5540,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u62 Z2358 62),Z6678,(R u62 Z2358 62),(R u62 Z2358 62)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u76 Z795 76),(R (R (R Z5118 u32 32) u84 84) u96 96),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1746,(R (R Z5648 u32 32) u96 96),Z1746,Z1746⟩,⟨Z2563,(R Z7276 u116 116),Z2563,Z2563⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3593,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z859,(R Z5153 u84 84),Z859,Z859⟩,⟨(R u100 Z1797 100),Z5745,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2620,Z7464,Z2620,Z2620⟩⟩,⟨⟨Z293,Z3829,Z293,Z293⟩,⟨(R Z1073 u69 69),Z5301,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1993 7),Z5982,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2825⟩,⟨⟨(R u76 Z469 76),(R Z4916 u84 84),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1265 121),(R (R Z5432 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2194,Z6354,Z2194,Z2194⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z663,(R Z5057 u84 84),Z663,Z663⟩,⟨(R u62 Z1519 62),Z5581,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2432,(R Z6915 u116 116),Z2432,Z2432⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z909,(R Z5179 u84 84),Z909,Z909⟩,⟨(R (R u100 Z1867 100) u116 116),Z5777,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2665,(R Z7641 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z329 71),Z3868,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1105,(R (R Z5343 u32 32) u96 96),Z1105,Z1105⟩,⟨Z2044,Z6054,Z2044,Z2044⟩,Z2863⟩,⟨⟨Z493,Z4952,Z493,Z493⟩,⟨Z1320,Z5462,Z1320,Z1320⟩,⟨Z2242,Z6434,Z2242,Z2242⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z705,(R Z5082 u84 84),Z705,Z705⟩,⟨(R u127 Z1597 127),(R (R Z5613 u32 32) u96 96),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2480 u64 64),(R Z6990 u116 116),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3372⟩⟩,⟨⟨⟨Z87,Z3735,Z87,Z87⟩,⟨(R Z967 u84 84),Z5216,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1922 u69 69) u109 109),Z5814,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨Z2741,Z7812,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4261 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),Z5376,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2072,Z6122,Z2072,Z2072⟩,(R Z2926 u116 116)⟩,⟨⟨(R u76 Z577 76),(R (R Z4984 u32 32) u96 96),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1385,Z5504,Z1385,Z1385⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6618,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5102 u32 32) u84 84) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,(R (R Z5633 u32 32) u96 96),Z1706,Z1706⟩,⟨(R u121 Z2535 121),(R Z7116 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3428⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3784,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1023,Z5258,Z1023,Z1023⟩,⟨Z1957,Z5854,Z1957,Z1957⟩,(R u62 Z2783 62)⟩,⟨⟨(R u65 Z422 65),Z4598,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1182,Z5405,Z1182,Z1182⟩,⟨Z2136,Z6262,Z2136,Z2136⟩,(R u121 Z2949 121)⟩,⟨⟨Z620,Z5017,Z620,Z620⟩,⟨Z1469,Z5549,Z1469,Z1469⟩,⟨(R u62 Z2365 62),(R Z6694 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,(R u127 Z3244 127)⟩,⟨⟨(R Z808 u96 96),(R (R (R Z5122 u32 32) u84 84) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1752 100),Z5713,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2579,(R Z7290 u116 116),Z2579,Z2579⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z877,(R Z5159 u84 84),Z877,Z877⟩,⟨(R u100 Z1845 100),Z5755,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2637,(R Z7484 u116 116),Z2637,Z2637⟩⟩,⟨⟨(R Z297 u69 69),Z3835,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1077,Z5310,Z1077,Z1077⟩,⟨(R u71 Z2007 71),Z6006,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z2849 u63 63)⟩,⟨⟨Z476,(R (R Z4924 u32 32) u96 96),Z476,Z476⟩,⟨(R u121 Z1274 121),(R (R Z5436 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2212,Z6378,Z2212,Z2212⟩,Z3018⟩,⟨⟨Z678,(R Z5063 u84 84),Z678,Z678⟩,⟨(R u126 Z1536 126),(R (R Z5599 u32 32) u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u127 Z2437 127),Z6925,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3690,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z913 u84 84),(R Z5185 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1871,Z5784,Z1871,Z1871⟩,⟨Z2671,(R Z7683 u116 116),Z2671,Z2671⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3876,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1114,(R (R Z5347 u32 32) u96 96),Z1114,Z1114⟩,⟨(R Z2053 u36 36),Z6070,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u127 Z2868 127)⟩,⟨⟨(R Z518 u12 12),(R Z4958 u109 109),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1337 u92 92),Z5475,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2254,Z6470,Z2254,Z2254⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z716 7),(R Z5086 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R (R Z5618 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2501,(R Z7029 u116 116),Z2501,Z2501⟩,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3741,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z974,(R Z5227 u109 109),Z974,Z974⟩,⟨Z1928,(R Z5823 u109 109),Z1928,Z1928⟩,⟨Z2761,(R Z7830 u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z367 71),Z4361,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1148 7),Z5380,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2076,Z6150,Z2076,Z2076⟩,(R Z2930 u116 116)⟩,⟨⟨(R u76 Z585 76),(R (R Z4988 u32 32) u96 96),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1389 u92 92),(R (R Z5512 u32 32) u96 96),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2316,Z6638,Z2316,Z2316⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨Z758,(R Z5108 u84 84),Z758,Z758⟩,⟨Z1729,(R (R Z5638 u32 32) u96 96),Z1729,Z1729⟩,⟨(R u121 Z2544 121),Z7164,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3445⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3799,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,Z5264,Z1046,Z1046⟩,⟨Z1971,Z5860,Z1971,Z1971⟩,(R u62 Z2790 62)⟩,⟨⟨(R u65 Z430 65),Z4722,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1224,Z5410,Z1224,Z1224⟩,⟨Z2154,Z6294,Z2154,Z2154⟩,(R u121 Z2955 121)⟩,⟨⟨Z637,Z5027,Z637,Z637⟩,⟨Z1487,(R Z5559 u109 109),Z1487,Z1487⟩,⟨(R u126 Z2388 126),(R Z6710 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u1 Z819 1),(R Z5138 u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1756,Z5720,Z1756,Z1756⟩,⟨Z2586,Z7303,Z2586,Z2586⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,(R (R Z5165 u84 84) u109 109),Z883,Z883⟩,⟨(R u100 Z1851 100),(R Z5766 u109 109),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2657,Z7507,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z306 7),Z3854,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1082,Z5323,Z1082,Z1082⟩,⟨(R u71 Z2016 71),(R Z6022 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2854⟩,⟨⟨(R u76 Z480 76),Z4935,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1280 121),(R (R Z5440 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2228,(R Z6394 u116 116),Z2228,Z2228⟩,(R u57 Z3032 57)⟩,⟨⟨Z689,(R Z5068 u84 84),Z689,Z689⟩,⟨(R Z1547 u96 96),(R (R Z5604 u32 32) u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2454,Z6942,Z2454,Z2454⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z938,(R (R Z5195 u32 32) u96 96),Z938,Z938⟩,⟨Z1894,Z5799,Z1894,Z1894⟩,⟨Z2679,(R Z7725 u116 116),Z2679,Z2679⟩⟩,⟨⟨(R u7 Z339 7),Z3881,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1126,(R Z5365 u109 109),Z1126,Z1126⟩,⟨(R u100 Z2061 100),Z6086,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z2888⟩,⟨⟨(R u76 Z526 76),(R (R Z4966 u32 32) u96 96),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1341,(R Z5482 u109 109),Z1341,Z1341⟩,⟨(R u100 Z2273 100),Z6570,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R Z3118 u116 116)⟩,⟨⟨(R u7 Z723 7),(R Z5092 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R (R Z5622 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2505,Z7061,Z2505,Z2505⟩,Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3760,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z980,(R (R Z5238 u32 32) u96 96),Z980,Z980⟩,⟨Z1948,(R Z5833 u109 109),Z1948,Z1948⟩,⟨(R Z2769 u125 125),(R Z7844 u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z386,(R (R Z4461 u32 32) u96 96),Z386,Z386⟩,⟨(R u71 Z1163 71),(R Z5391 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),Z6170,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u76 Z594 76),Z5005,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1393,(R (R Z5516 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2348,Z6662,Z2348,Z2348⟩,(R u126 Z3203 126)⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5112 u84 84),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u100 Z1740 100),(R (R Z5643 u32 32) u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2551 121),(R Z7200 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3469⟩⟩,⟨⟨⟨Z269,Z3806,Z269,Z269⟩,⟨Z1056,Z5275,Z1056,Z1056⟩,⟨Z1975,Z5879,Z1975,Z1975⟩,(R u126 Z2806 126)⟩,⟨⟨Z447,(R Z4907 u84 84),Z447,Z447⟩,⟨(R Z1232 u96 96),(R (R Z5418 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2162,Z6322,Z2162,Z2162⟩,(R u121 Z2962 121)⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5038,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R Z1497 u125 125),Z5568,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2394 126),Z6807,(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u65 Z843 65),(R Z5144 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,(R Z5730 u109 109),Z1765,Z1765⟩,⟨Z2605,(R Z7341 u116 116),Z2605,Z2605⟩,Z3550⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29871 ok29871)
