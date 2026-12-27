import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s16304 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1130504671874973722) (lf 57349) (lf 57349)) (lf 136901614297269) (lf 61029808136231) (lf 116560447045686)) (node (node (lf 112161729912964) (lf 666607514191822856) (lf 112161729912964) (lf 112161729912964)) (lf 44535120453641) (lf 16712130745) (lf 15033303136)) (node (node (lf 1286173) (lf 666609713483513868) (lf 1286173) (lf 1286173)) (lf 101553310987325458780586000) (lf 3260711) (lf 9371810780636921724982)) (node (node (lf 26941055131661) (lf 891802890870767652) (lf 26941055131661) (lf 26941055131661)) (lf 136903762026697) (lf 3482023) (lf 9150593984532266614870))) (node (node (node (lf 106663500726404) (lf 1130504672546062372) (lf 106663500726404) (lf 106663500726404)) (lf 139650863153334) (lf 137454793089250) (lf 139650460008506)) (node (node (lf 1543675923) (lf 6789140484234552836104) (lf 1543675923) (lf 1543675923)) (lf 14564270217) (lf 1040449) (lf 8634112140179386712092)) (node (node (lf 6375612447) (lf 828739301008523276) (lf 6375612447) (lf 6375612447)) (lf 1531272257522516036) (lf 3424567) (lf 7896107289032050409536)) (node (node (lf 11216124835161333661712) (lf 111055640854566) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 14832853205) (lf 117658213859356) (lf 9372063008604333998182))) (node (node (node (lf 11074117765) (lf 16845094954) (lf 11074117765) (lf 11074117765)) (lf 46734412161093) (lf 13503584177088541573198) (lf 126457259802696)) (node (node (lf 10182981046450943836164) (lf 74770012258312) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 44535388921869) (lf 3211529) (lf 1116998268757737512)) (node (node (lf 124256760660131) (lf 720657306790133780) (lf 124256760660131) (lf 124256760660131)) (lf 103367511432038939215151174) (lf 3227975) (lf 8265096218100487585864)) (node (node (lf 1387139475112869924) (lf 118753564753958) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 105784551419033653416149022) (lf 14362001448) (lf 1130512367248523272))) (node (node (node (lf 13422895236) (lf 138001997742150) (lf 13422895236) (lf 13422895236)) (lf 56630687899719) (lf 8523800663) (lf 128657088397396)) (node (node (lf 84023517546408279781031942) (lf 7305793433487435923464) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 5436465223) (lf 3162391) (lf 9371810775139363586092)) (node (node (lf 31338833174565) (lf 828744798566662166) (lf 31338833174565) (lf 31338833174565)) (lf 53332287348809) (lf 3424599) (lf 1144024264971518024)) (node (node (lf 12416639127) (lf 891813886658396216) (lf 12416639127) (lf 12416639127)) (lf 1925347) (lf 139649520484396) (lf 137998641709076)))) (node (node (node (node (lf 548869) (lf 137999044821018) (lf 548869) (lf 548869)) (lf 136351858475188) (lf 15504007367) (lf 128655075131446)) (node (node (lf 647199) (lf 6051207670890045292552) (lf 647199) (lf 647199)) (lf 48933166948361) (lf 2056427) (lf 15435956326)) (node (node (lf 18143888187405) (lf 666609716033650700) (lf 18143888187405) (lf 18143888187405)) (lf 5839167571) (lf 3162411) (lf 1008906379606097974)) (node (node (lf 15839109260) (lf 972867685371428900) (lf 15839109260) (lf 15839109260)) (lf 1117012018962530504) (lf 3187075) (lf 8634112174264247173210))) (node (node (node (lf 2483101701) (lf 16844718118) (lf 2483101701) (lf 2483101701)) (lf 12953518240) (lf 1941709) (lf 117660629778496)) (node (node (lf 10403094675) (lf 738665111048454152) (lf 10403094675) (lf 10403094675)) (lf 99740291179273090748661770) (lf 925793) (lf 918828887084204072)) (node (node (lf 53330676293661) (lf 76971182997516) (lf 53330676293661) (lf 53330676293661)) (lf 119311307415701) (lf 3359035) (lf 9371954901322555981888)) (node (node (lf 3959873587) (lf 891813885987192870) (lf 3959873587) (lf 3959873587)) (lf 15101305037) (lf 128653330300956) (lf 1144050653250650224))) (node (node (node (lf 13221798021) (lf 138001997414448) (lf 13221798021) (lf 13221798021)) (lf 11953868503918762827780) (lf 1666396739890462770) (lf 139651399532616)) (node (node (lf 117110136348821) (lf 882780298319101960) (lf 117110136348821) (lf 117110136348821)) (lf 130305886871749) (lf 3178765) (lf 119854284357672)) (node (node (lf 12148056227) (lf 81367081992212) (lf 12148056227) (lf 12148056227)) (lf 119311441649815) (lf 3408201) (lf 963880278936961096)) (node (node (lf 99517816152213) (lf 972878680487821360) (lf 99517816152213) (lf 99517816152213)) (lf 53332689952801) (lf 917544) (lf 137997836861448))) (node (node (node (lf 106507) (lf 16845094992) (lf 106507) (lf 106507)) (lf 118210990497987) (lf 7986667575) (lf 119861129461846)) (node (node (lf 117659959222418) (lf 882780300064096264) (lf 117659959222418) (lf 117659959222418)) (lf 6375989323) (lf 3326231) (lf 1035922479812231212)) (node (node (lf 31338833174537) (lf 882787995705966614) (lf 31338833174537) (lf 31338833174537)) (lf 66526963769429) (lf 3318163) (lf 1117004865827897420)) (node (node (lf 1515577) (lf 972878680488017976) (lf 1515577) (lf 1515577)) (lf 15504007331) (lf 112162266251316) (lf 1130488178931875862)))) (node (node (node (node (lf 548899) (lf 137999447048224) (lf 548899) (lf 548899)) (lf 172627285393434) (lf 1892553) (lf 109963645616186)) (node (node (lf 5435957261) (lf 7231799291609604079624) (lf 5435957261) (lf 5435957261)) (lf 13490512069) (lf 2056413) (lf 139653681234026)) (node (node (lf 88521223348365) (lf 7231799293808627335180) (lf 88521223348365) (lf 88521223348365)) (lf 14295916739) (lf 3211569) (lf 9371810782835944980538)) (node (node (lf 62125695672361) (lf 972867685371478052) (lf 62125695672361) (lf 62125695672361)) (lf 52232909840411) (lf 327691) (lf 9371999951612480929882))) (node (node (node (lf 4630618117) (lf 138002265882662) (lf 4630618117) (lf 4630618117)) (lf 5033746499) (lf 69826572574827) (lf 12885819456)) (node (node (lf 12013723795) (lf 74770012225544) (lf 12013723795) (lf 12013723795)) (lf 129207314768067) (lf 3195139) (lf 94565516541992)) (node (node (lf 123708011454621) (lf 7453313345080875483148) (lf 123708011454621) (lf 123708011454621)) (lf 972894631594852500) (lf 3350935) (lf 9150639008433912496192)) (node (node (lf 12148170899) (lf 101161378447398) (lf 12148170899) (lf 12148170899)) (lf 14832738461) (lf 11543085096) (lf 1130488177992351752))) (node (node (node (lf 581639) (lf 16845226032) (lf 581639) (lf 581639)) (lf 14295802051) (lf 2023603) (lf 128656551526476)) (node (node (lf 954862087519248530) (lf 972852292208689160) (lf 954862087519248530) (lf 954862087519248530)) (lf 121509793800333) (lf 3162383) (lf 1144040757645852712)) (node (node (lf 12148056197) (lf 7231952420594004721684) (lf 12148056197) (lf 12148056197)) (lf 1108004270019068054) (lf 3211601) (lf 9150593976835685220424)) (node (node (lf 99517749035156) (lf 972885277557686320) (lf 99517749035156) (lf 99517749035156)) (lf 15101296856) (lf 100067101294636) (lf 1130493675819008012))) (node (node (node (lf 1155085) (lf 6051162634893771505672) (lf 1155085) (lf 1155085)) (lf 1035945575462789314) (lf 16712130743) (lf 14362214486)) (node (node (lf 50031738724379) (lf 909801896888844296) (lf 50031738724379) (lf 50031738724379)) (lf 7449862223) (lf 3244321) (lf 9371999926323713490988)) (node (node (lf 31339370061833) (lf 6051252716781923729434) (lf 31339370061833) (lf 31339370061833)) (lf 12691900407449987498056) (lf 3424615) (lf 9150593983432754987092)) (node (node (lf 35737953542185) (lf 891820483728162884) (lf 35737953542185) (lf 35737953542185)) (lf 1859781) (lf 123157382692916) (lf 1130514567211335702)))) (node (node (node (node (lf 1597573) (lf 137999447605280) (lf 1597573) (lf 1597573)) (lf 17114341563) (lf 1925227) (lf 126456320278586)) (node (node (lf 3288604689) (lf 675614718278418440) (lf 3288604689) (lf 3288604689)) (lf 13490512009) (lf 17114808566) (lf 774704900767809564)) (node (node (lf 990879889489084556) (lf 693631310979350540) (lf 990879889489084556) (lf 990879889489084556)) (lf 14430134419) (lf 3375413) (lf 1035930176393625658)) (node (node (lf 62126769446953) (lf 3221569574) (lf 62126769446953) (lf 62126769446953)) (lf 1126020867820241050) (lf 94568469331996) (lf 9372063005305799114848))) (node (node (node (lf 10000343173) (lf 16844718122) (lf 10000343173) (lf 10000343173)) (lf 15235326147) (lf 61030076833871) (lf 116561655005256)) (node (node (lf 7748434236364146507923) (lf 909801896485896200) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1053962173263995074) (lf 3318163) (lf 1035930175722176552)) (node (node (lf 15033958561) (lf 891789697402585100) (lf 15033958561) (lf 15033958561)) (lf 52232775721031) (lf 3227973) (lf 9372062987713613070400)) (node (node (lf 12550824099) (lf 972885277557686310) (lf 12550824099) (lf 12550824099)) (lf 69825364451415) (lf 12885426216) (lf 137997836435464))) (node (node (node (lf 79791760605864921497911300) (lf 138001058218040) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 13758931077) (lf 1859795) (lf 117661971955796)) (node (node (lf 1237015) (lf 7453313342881852227592) (lf 1237015) (lf 1237015)) (lf 1062962225558880396) (lf 3326223) (lf 139646433361960)) (node (node (lf 10847144904496058220550) (lf 693636808805924886) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1777753) (lf 3424597) (lf 1053952271484534856)) (node (node (lf 11437233557518980268054) (lf 7453367412465659838520) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 123709823844512) (lf 126455380754476) (lf 137998105427980))) (node (node (node (lf 81000834017446539126980612) (lf 7305541231908302716936) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 44535120453701) (lf 16577781975) (lf 136354072559706)) (node (node (lf 119857237680274) (lf 5534689831825006821388) (lf 119857237680274) (lf 119857237680274)) (lf 62127843418185) (lf 3326245) (lf 7896107282434980642868)) (node (node (lf 10994520700901422022666) (lf 972865486348484640) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 123709622509769) (lf 3162479) (lf 9371981933915436531796)) (node (node (lf 11511056563710617616424) (lf 107758448410692) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 1941669) (lf 136351522422836) (lf 1130493676758532122))))) (node (node (node (node (node (lf 90117) (lf 1130512368456482842) (lf 90117) (lf 90117)) (lf 136902151184567) (lf 13208400242012121219142) (lf 117659958689846)) (node (node (lf 918828892453707908) (lf 666607514862911496) (lf 918828892453707908) (lf 918828892453707908)) (lf 48933166964745) (lf 16711884985) (lf 136354475212896)) (node (node (lf 18143888236565) (lf 666609713886167052) (lf 18143888236565) (lf 18143888236565)) (lf 101553901283135817486237712) (lf 3309863) (lf 7896107283534492270646)) (node (node (lf 24741897609229) (lf 909817289648685092) (lf 24741897609229) (lf 24741897609229)) (lf 136904298930377) (lf 3506547) (lf 9371954913417183887446))) (node (node (node (lf 1089541) (lf 1130511269615927332) (lf 1089541) (lf 1089541)) (lf 1581121) (lf 1941739) (lf 109964048269376)) (node (node (lf 1812111379) (lf 7231862342004387381256) (lf 1812111379) (lf 1812111379)) (lf 1663051) (lf 991345) (lf 1053928082228723740)) (node (node (lf 2080595991) (lf 882782497342275596) (lf 2080595991) (lf 2080595991)) (lf 1531272257522515988) (lf 3473719) (lf 8634058116775067467840)) (node (node (lf 11216124835161333628944) (lf 118753161773094) (lf 11216124835161333628944) (lf 11216124835161333628944)) (lf 14832853197) (lf 119857237147676) (lf 1117021358502314090))) (node (node (node (lf 13221601413) (lf 16845226026) (lf 13221601413) (lf 13221601413)) (lf 97926090784102505085681668) (lf 13503584176538450182222) (lf 128656283091016)) (node (node (lf 99516339626131) (lf 828737101985300488) (lf 99516339626131) (lf 99516339626131)) (lf 42336231399437) (lf 3227913) (lf 963880277192015912)) (node (node (lf 1351717) (lf 738671705299648532) (lf 1351717) (lf 1351717)) (lf 119311441748167) (lf 3260743) (lf 8265105225299742343240)) (node (node (lf 1387139475112869908) (lf 101158828245034) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 1843297) (lf 15033172008) (lf 1130514566271811592))) (node (node (node (lf 13422895236) (lf 138002265931850) (lf 13422895236) (lf 13422895236)) (lf 98530627489893313900199942) (lf 8523800631) (lf 14227996756)) (node (node (lf 118209782145171) (lf 7453367386077380771848) (lf 118209782145171) (lf 118209782145171)) (lf 6376005711) (lf 3211543) (lf 9150503889449974857772)) (node (node (lf 22542605918217) (lf 828744802190688278) (lf 22542605918217) (lf 22542605918217)) (lf 66526963769431) (lf 3277145) (lf 9150566957436944203852)) (node (node (lf 12282388631) (lf 7969885253729721565240) (lf 12282388631) (lf 12282388631)) (lf 1859779) (lf 100067638165556) (lf 137998641741844)))) (node (node (node (node (lf 286731) (lf 137999044952090) (lf 286731) (lf 286731)) (lf 136352328261814) (lf 16577781959) (lf 12214730806)) (node (node (lf 9961593097067841011718) (lf 675614713446580232) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 48933703852041) (lf 2056411) (lf 139653412798566)) (node (node (lf 88521223397525) (lf 7969660049559096819724) (lf 88521223397525) (lf 88521223397525)) (lf 6107619411) (lf 3195179) (lf 9371954895824997842998)) (node (node (lf 129753983254668) (lf 828752495148138532) (lf 129753983254668) (lf 129753983254668)) (lf 1117015867454570696) (lf 3219847) (lf 1035947768579670106))) (node (node (node (lf 4630585349) (lf 138001057775654) (lf 4630585349) (lf 4630585349)) (lf 1597507) (lf 1941677) (lf 123158187999296)) (node (node (lf 12013707411) (lf 7969732104954111623176) (lf 12013707411) (lf 12013707411)) (lf 99740291233317385855918090) (lf 925761) (lf 954857684640038952)) (node (node (lf 10625612834976808796176) (lf 972854491231895564) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 121510330671253) (lf 3391803) (lf 8634112159970596012096)) (node (node (lf 12282405043) (lf 909828284765110310) (lf 12282405043) (lf 12282405043)) (lf 15101304989) (lf 10469900316) (lf 1130480481410842632))) (node (node (node (lf 73735) (lf 138002265882672) (lf 73735) (lf 73735)) (lf 117111478853827) (lf 2056439) (lf 117661435084876)) (node (node (lf 117110136283269) (lf 891787497708060680) (lf 117110136283269) (lf 117110136283269)) (lf 112713566560397) (lf 3195149) (lf 1144034160575987752)) (node (node (lf 99517413499013) (lf 828743699055034388) (lf 99517413499013) (lf 99517413499013)) (lf 118211661586583) (lf 3195211) (lf 9150548940839411433544)) (node (node (lf 101716973625493) (lf 101162452189232) (lf 101716973625493) (lf 101716973625493)) (lf 53332287299617) (lf 16643981352) (lf 137997836992520))) (node (node (node (lf 221195) (lf 16845226064) (lf 221195) (lf 221195)) (lf 127008023044291) (lf 17114800375) (lf 123159664394326)) (node (node (lf 14362787991) (lf 882780301137838088) (lf 14362787991) (lf 14362787991)) (lf 7449731147) (lf 3195163) (lf 9371981911925203976236)) (node (node (lf 31339370061861) (lf 891795194960723990) (lf 31339370061861) (lf 31339370061861)) (lf 66526426865737) (lf 3342687) (lf 9372062994310682837068)) (node (node (lf 31339772813353) (lf 972878680890736696) (lf 31339772813353) (lf 31339772813353)) (lf 15772442819) (lf 116560312827956) (lf 1130491477466808342)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1130512368859136032) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12550824091) (lf 16711999689) (lf 112162668904506)) (node (node (lf 2214731785) (lf 7305586267904576503816) (lf 2214731785) (lf 2214731785)) (lf 110514274869385) (lf 1941725) (lf 16643981424)) (node (node (lf 121506840682637) (lf 7453160222693544607756) (lf 121506840682637) (lf 121506840682637)) (lf 14295916691) (lf 3244337) (lf 7896107285733515526202)) (node (node (lf 62126769446957) (lf 7969885242734605287460) (lf 62126769446957) (lf 62126769446957)) (lf 1558297154224275530) (lf 126450682626059) (lf 1144034160576168026))) (node (node (node (lf 4630683653) (lf 16844980262) (lf 4630683653) (lf 4630683653)) (lf 13356277955) (lf 62129856929871) (lf 136352327729216)) (node (node (lf 14161207443) (lf 828737101985267720) (lf 14161207443) (lf 14161207443)) (lf 119860459299010) (lf 3219847) (lf 1116987273641295912)) (node (node (lf 12886220956) (lf 828739302619283468) (lf 12886220956) (lf 12886220956)) (lf 990909030104334484) (lf 3547567) (lf 9371999937318829768768)) (node (node (lf 12550856883) (lf 101162452189222) (lf 12550856883) (lf 12550856883)) (lf 53332690034775) (lf 12080021544) (lf 1130491476527284232))) (node (node (node (lf 1122313) (lf 138001057972280) (lf 1122313) (lf 1122313)) (lf 117111747322053) (lf 2056419) (lf 13691125836)) (node (node (lf 954862087049461892) (lf 74774173057032) (lf 954862087049461892) (lf 954862087049461892)) (lf 130305886822541) (lf 3211535) (lf 128650377510952)) (node (node (lf 810742502000967812) (lf 7305739396888977145876) (lf 810742502000967812) (lf 810742502000967812)) (lf 9076770979996205891734) (lf 3244369) (lf 8634112164368642523208)) (node (node (lf 101167217803412) (lf 972886377069330480) (lf 101167217803412) (lf 101167217803412)) (lf 123709823844512) (lf 109962706092076) (lf 137998104838156))) (node (node (node (lf 42334217805837) (lf 630578717441228808) (lf 42334217805837) (lf 42334217805837)) (lf 126458200129735) (lf 17114783975) (lf 136353804124246)) (node (node (lf 50031738740763) (lf 972852292208951304) (lf 50031738740763) (lf 50031738740763)) (lf 62127843434569) (lf 3277089) (lf 1116987273641852972)) (node (node (lf 10920724719606218145828) (lf 720660605325017114) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 123709622509781) (lf 3457383) (lf 9371954912317672259668)) (node (node (lf 66524816023605) (lf 7969885260326791331908) (lf 66524816023605) (lf 66524816023605)) (lf 1859749) (lf 126455917625396) (lf 137998776385558)))) (node (node (node (node (lf 1335443) (lf 137999715450916) (lf 1335443) (lf 1335443)) (lf 1581239) (lf 61030076604459) (lf 128655343566906)) (node (node (lf 5436088337) (lf 738665108229881864) (lf 5436088337) (lf 5436088337)) (lf 14564270277) (lf 1040505) (lf 1053928081825529884)) (node (node (lf 990878240020267148) (lf 6051252709085342334988) (lf 990878240020267148) (lf 990878240020267148)) (lf 8043744303020015894674) (lf 3473717) (lf 9371981919621785370682)) (node (node (lf 62125695639569) (lf 101158828195878) (lf 62125695639569) (lf 62125695639569)) (lf 9224362949183415074970) (lf 100066027552796) (lf 1053968764158951526))) (node (node (node (lf 11074084997) (lf 138001997414442) (lf 11074084997) (lf 11074084997)) (lf 13624729795) (lf 69826438324303) (lf 117661166649416)) (node (node (lf 1220629) (lf 74772159709192) (lf 1220629) (lf 1220629)) (lf 128657491845314) (lf 3350935) (lf 1053944574500093992)) (node (node (lf 123158188531868) (lf 6051225691885624573972) (lf 123158188531868) (lf 123158188531868)) (lf 52232775720983) (lf 3342661) (lf 7822338331533634011208)) (node (node (lf 12550824083) (lf 108857020432422) (lf 12550824083) (lf 12550824083)) (lf 69825364451359) (lf 13422362664) (lf 137997836484616))) (node (node (node (lf 9740205152083120300038) (lf 1130514570432561222) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 14295801989) (lf 1859763) (lf 119860995244116)) (node (node (lf 47832447049751) (lf 828737103596027912) (lf 47832447049751) (lf 47832447049751)) (lf 1062970472097464460) (lf 3195157) (lf 8486367059599694495788)) (node (node (lf 10847144912192706764806) (lf 738672804811276310) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 53332287348821) (lf 3473749) (lf 9150639012831959007304)) (node (node (lf 11437512781245968695334) (lf 882806687403638840) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 1859683) (lf 128654404042796) (lf 1130485979774369812))) (node (node (node (lf 112711552966797) (lf 7453115184498247565320) (lf 112711552966797) (lf 112711552966797)) (lf 48933166964805) (lf 16577781943) (lf 139652607492186)) (node (node (lf 119859250954395) (lf 5682263784414951669772) (lf 119859250954395) (lf 119859250954395)) (lf 62128917192781) (lf 3162407) (lf 1053941276368257076)) (node (node (lf 10994736873683535806474) (lf 90162772361252) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 136904298930391) (lf 3285391) (lf 1053958868554301524)) (node (node (lf 94300641436780481776877608) (lf 972886377069412422) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (lf 1613989) (lf 139650057355316) (lf 137999044362266))))) (node (node (node (node (node (lf 155653) (lf 1130514567479771162) (lf 155653) (lf 155653)) (lf 136902151184565) (lf 13208400242012121219110) (lf 123157516910646)) (node (node (lf 253969) (lf 6789068426640514777096) (lf 253969) (lf 253969)) (lf 48933703852101) (lf 136905708208312) (lf 139653010145376)) (node (node (lf 18143888236557) (lf 7231790286609372577804) (lf 18143888236557) (lf 18143888236557)) (lf 101553901350691461298487312) (lf 3326247) (lf 918834387058524214)) (node (node (lf 26941055082509) (lf 972867685371396132) (lf 26941055082509) (lf 26941055082509)) (lf 9150593986187843240136) (lf 3252619) (lf 1035945569556414550))) (node (node (node (lf 872488965) (lf 137999716040740) (lf 872488965) (lf 872488965)) (lf 35737953509409) (lf 15906726093) (lf 112163071557696)) (node (node (lf 1812127763) (lf 7305649318299359805448) (lf 1812127763) (lf 1812127763)) (lf 58829979623499) (lf 991329) (lf 9371999917527620468764)) (node (node (lf 6375596059) (lf 76971182964748) (lf 6375596059) (lf 6375596059)) (lf 119311307530389) (lf 3522871) (lf 1008911877164236864)) (node (node (lf 3691421747) (lf 7382368294) (lf 3691421747) (lf 3691421747)) (lf 14832853149) (lf 123155772080156) (lf 1144042956669190250))) (node (node (node (lf 11074183301) (lf 138001057775664) (lf 11074183301) (lf 11074183301)) (lf 11953832472922519257092) (lf 62129856716849) (lf 13422690376)) (node (node (lf 117110136283283) (lf 882780298319052808) (lf 117110136283283) (lf 117110136283283)) (lf 44535388872717) (lf 3260681) (lf 1035947767908483112)) (node (node (lf 29140078370853) (lf 738671705970737172) (lf 29140078370853) (lf 29140078370853)) (lf 119311441748119) (lf 3293511) (lf 8486466154184659615816)) (node (node (lf 101716973740197) (lf 118753161773098) (lf 101716973740197) (lf 101716973740197)) (lf 53332690018385) (lf 15435874344) (lf 137997836746760))) (node (node (node (lf 1638537) (lf 138002266046538) (lf 1638537) (lf 1638537)) (lf 98531217785703672605851654) (lf 7986798679) (lf 136353669906516)) (node (node (lf 12215050386) (lf 882780299124572168) (lf 12215050386) (lf 12215050386)) (lf 7449747535) (lf 3227927) (lf 8634058105779951190060)) (node (node (lf 31339370061863) (lf 7305793441184017317910) (lf 31339370061863) (lf 31339370061863)) (lf 66526426882121) (lf 3440987) (lf 9150593979034708475980)) (node (node (lf 16577388695) (lf 891813888671662136) (lf 16577388695) (lf 16577388695)) (lf 1859747) (lf 105565196386356) (lf 1130514567077117972)))) (node (node (node (node (lf 548875) (lf 1130493677161185312) (lf 548875) (lf 548875)) (lf 136352328261812) (lf 135255434215622) (lf 136351656640566)) (node (node (lf 1140957193) (lf 675614713715015688) (lf 1140957193) (lf 1140957193)) (lf 12101460473106039095364) (lf 2056379) (lf 15704391786)) (node (node (lf 88521223397517) (lf 666609716973174796) (lf 88521223397517) (lf 88521223397517)) (lf 14430150867) (lf 3326251) (lf 1144014369366868022)) (node (node (lf 35737416605737) (lf 891802890870849572) (lf 35737416605737) (lf 35737416605737)) (lf 1117015867454554312) (lf 3416479) (lf 9371981937213971415130))) (node (node (node (lf 1409392645) (lf 138001863180326) (lf 1409392645) (lf 1409392645)) (lf 4765294659) (lf 15906480301) (lf 126456722931776)) (node (node (lf 14161191059) (lf 738665113061720072) (lf 14161191059) (lf 14161191059)) (lf 99740291233317385788735498) (lf 794689) (lf 1035922479140667432)) (node (node (lf 10625756950164884652048) (lf 972854491231944716) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 990910679573217476) (lf 3440955) (lf 1035933474928508992)) (node (node (lf 12550840499) (lf 101160438923302) (lf 12550840499) (lf 12550840499)) (lf 14832804045) (lf 136349911810076) (lf 1130484879457419272))) (node (node (node (lf 188423) (lf 16844980272) (lf 188423) (lf 188423)) (lf 117111747289283) (lf 2023651) (lf 123158993305676)) (node (node (lf 810733704834072708) (lf 909801896485978120) (lf 810733704834072708) (lf 810733704834072708)) (lf 121509793849485) (lf 3244301) (lf 1053968763756265512)) (node (node (lf 12148121765) (lf 972858889278373908) (lf 12148121765) (lf 12148121765)) (lf 1108004270019068102) (lf 3457357) (lf 9371909869724328706120)) (node (node (lf 101167217918116) (lf 891820483057057840) (lf 101167217918116) (lf 101167217918116)) (lf 6510223393) (lf 17046683688) (lf 1130484879725854732))) (node (node (node (lf 352267) (lf 16845226078) (lf 352267) (lf 352267)) (lf 117661167575234) (lf 16712130791) (lf 126458199326806)) (node (node (lf 1269787) (lf 891787498379329544) (lf 1269787) (lf 1269787)) (lf 6375989319) (lf 3277083) (lf 1053936878321745964)) (node (node (lf 26940786647049) (lf 909809593470238742) (lf 26940786647049) (lf 26940786647049)) (lf 66526963769417) (lf 3514795) (lf 8265105231896812109908)) (node (node (lf 35737953558569) (lf 972878681964478520) (lf 35737953558569) (lf 35737953558569)) (lf 15772442787) (lf 117659824472116) (lf 137998775926806)))) (node (node (node (node (lf 1204357) (lf 1130514567882424352) (lf 1204357) (lf 1204357)) (lf 137451504287898) (lf 2040009) (lf 116560715481146)) (node (node (lf 3288473609) (lf 7453160220494521352200) (lf 3288473609) (lf 3288473609)) (lf 14564270279) (lf 16779149532) (lf 17046683760)) (node (node (lf 720662262378037388) (lf 675616915288408076) (lf 720662262378037388) (lf 720662262378037388)) (lf 14698602707) (lf 3260721) (lf 9150503897146556252218)) (node (node (lf 62125695672337) (lf 972867685371740196) (lf 62125695672337) (lf 62125695672337)) (lf 121510733373595) (lf 1008922871206674443) (lf 1117015860944175200))) (node (node (node (lf 4630814725) (lf 16845094950) (lf 4630814725) (lf 4630814725)) (lf 13624713411) (lf 69826572574823) (lf 139650862661696)) (node (node (lf 12013756563) (lf 882780298319020040) (lf 12013756563) (lf 12013756563)) (lf 128656552321218) (lf 3252619) (lf 1144008871808172072)) (node (node (lf 15033704604) (lf 882782498147827724) (lf 15033704604) (lf 15033704604)) (lf 990910679573102740) (lf 3178821) (lf 1116998268758130752)) (node (node (lf 12282388643) (lf 891820483057057830) (lf 12282388643) (lf 12282388643)) (lf 69825498701915) (lf 12214255656) (lf 1130493675550572552))) (node (node (node (lf 9740061023700435124228) (lf 1130522266074546232) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 14295834821) (lf 2056403) (lf 136353133035596)) (node (node (lf 7822230220957683957892) (lf 7231952413996934955016) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1062970472097464516) (lf 3244303) (lf 1144042956669141032)) (node (node (lf 56628540153895) (lf 828743700665794580) (lf 56628540153895) (lf 56628540153895)) (lf 1108004270018969750) (lf 3342673) (lf 1035937872975020104)) (node (node (lf 1499191) (lf 118753162035248) (lf 1499191) (lf 1499191)) (lf 15101296800) (lf 116559775957036) (lf 137998104870924))) (node (node (node (lf 80999653353768227677749252) (lf 630578717843881992) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 126458200121538) (lf 17114783959) (lf 139652339056726)) (node (node (lf 85232590831888008332066826) (lf 74773099577352) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 62128917192783) (lf 3195173) (lf 1144008871808729132)) (node (node (lf 10920724719606218129416) (lf 828746997589917722) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 119311441764553) (lf 3539303) (lf 8634112170965712289876)) (node (node (lf 66524279119913) (lf 7969903274725300846660) (lf 66524279119913) (lf 66524279119913)) (lf 15235326117) (lf 128654940913716) (lf 137998776516630)))) (node (node (node (node (lf 1597587) (lf 137999715483684) (lf 1597587) (lf 1597587)) (lf 17114341559) (lf 1630363545429098538) (lf 12483166266)) (node (node (lf 5436219409) (lf 738665108498317320) (lf 5436219409) (lf 5436219409)) (lf 119310502109321) (lf 1040497) (lf 9150503880653881835548)) (node (node (lf 2214846491) (lf 720652908743622668) (lf 2214846491) (lf 2214846491)) (lf 1744981) (lf 3522869) (lf 1053944574903140410)) (node (node (lf 11215908654132547092496) (lf 101158828245030) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 1126020317460381850) (lf 109961632350236) (lf 9150639029324633423974))) (node (node (node (lf 13221568645) (lf 138002265882666) (lf 13221568645) (lf 13221568645)) (lf 14161600707) (lf 69826438291535) (lf 119860189937736)) (node (node (lf 46732801187861) (lf 972852292208607240) (lf 46732801187861) (lf 46732801187861)) (lf 1679437) (lf 3547567) (lf 1144016568389681192)) (node (node (lf 2617548835) (lf 693635709025861652) (lf 2617548835) (lf 2617548835)) (lf 48934106488855) (lf 3162439) (lf 8265060189303468556360)) (node (node (lf 1482805) (lf 972886377069330470) (lf 1482805) (lf 1482805)) (lf 69825364418591) (lf 13690830888) (lf 1130504670667014152))) (node (node (node (lf 1122436) (lf 138001997496390) (lf 1122436) (lf 1122436)) (lf 7822338331541218279556) (lf 1728691) (lf 123159530176596)) (node (node (lf 10256632915856606773254) (lf 7969822176946659196936) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1062970472097415308) (lf 3227925) (lf 8633941012189639344172)) (node (node (lf 10847144912192639614982) (lf 738672805482364950) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 48934106603593) (lf 3490133) (lf 9371999941716876279880)) (node (node (lf 11437512781245968597014) (lf 7969876246530466807864) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 7181492323) (lf 11543642156) (lf 1130488178797658132))) (node (node (node (lf 94568470126724) (lf 630578719991365640) (lf 94568470126724) (lf 94568470126724)) (lf 40136939708425) (lf 16577650871) (lf 126458870415456)) (node (node (lf 981886983818403986) (lf 6051198665889813790732) (lf 981886983818403986) (lf 981886983818403986)) (lf 62128917192777) (lf 3211559) (lf 9150639001836842729524)) (node (node (lf 1417261) (lf 90163175014436) (lf 1417261) (lf 1417261)) (lf 123709622493385) (lf 3309935) (lf 9371999948313946046548)) (node (node (lf 11511308769138242388008) (lf 118753564754000) (lf 11511308769138242388008) (lf 11511308769138242388008)) (lf 129757540286628) (lf 109963377180726) (lf 137999044395034))))) (node (node (node (node (node (lf 286725) (lf 137999044706330) (lf 286725) (lf 286725)) (lf 105565532897460) (lf 13208400238163494748198) (lf 126456051843126)) (node (node (lf 253963) (lf 7969660047360073564168) (lf 253963) (lf 253963)) (lf 44535120437257) (lf 2089211) (lf 128658296356966)) (node (node (lf 15944730714125) (lf 7305577262904345001996) (lf 15944730714125) (lf 15944730714125)) (lf 101553901350691461298454544) (lf 3457321) (lf 954863184077553718)) (node (node (lf 15839109284) (lf 90167335764004) (lf 15839109284) (lf 15839109284)) (lf 1008925627905638600) (lf 3449251) (lf 1144031961552912470))) (node (node (node (lf 1409359877) (lf 16844668966) (lf 1409359877) (lf 1409359877)) (lf 12953526433) (lf 15906726061) (lf 116561118134336)) (node (node (lf 10134659219) (lf 7453223270889304653832) (lf 10134659219) (lf 10134659219)) (lf 99739700883462732043010058) (lf 991297) (lf 900814488306286632)) (node (node (lf 6375596055) (lf 882782497342308364) (lf 6375596055) (lf 6375596055)) (lf 117112149942421) (lf 3277113) (lf 9150593972437638709312)) (node (node (lf 3959857203) (lf 882806686598234150) (lf 3959857203) (lf 3959857203)) (lf 15101305045) (lf 126454307012636) (lf 9372063010803357253738))) (node (node (node (lf 13221666949) (lf 138001863180336) (lf 13221666949) (lf 13221666949)) (lf 11953868503918561476612) (lf 974899) (lf 136352864600136)) (node (node (lf 99516339626117) (lf 828737101985349640) (lf 99516339626117) (lf 99516339626117)) (lf 1495239061920104516) (lf 3326217) (lf 1053962166686400552)) (node (node (lf 10773132748219717271556) (lf 7969732111551181389844) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 135804250415303) (lf 3342663) (lf 8634040106774604464200)) (node (node (lf 101716973740181) (lf 909828284765110320) (lf 101716973740181) (lf 101716973740181)) (lf 53332690018337) (lf 15704342568) (lf 1130522262853320712))) (node (node (node (lf 13422895236) (lf 138002266177610) (lf 13422895236) (lf 13422895236)) (lf 98531217821735768159698950) (lf 7986798647) (lf 139652204838996)) (node (node (lf 14362534034) (lf 7969876220142187741192) (lf 14362534034) (lf 14362534034)) (lf 5302214727) (lf 3277079) (lf 8634112148975479734316)) (node (node (lf 26940786663433) (lf 7453367393773962166294) (lf 26940786663433) (lf 26940786663433)) (lf 53332287332425) (lf 3162463) (lf 9150639015030982262860)) (node (node (lf 1107986675685277846) (lf 909828285167910968) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 15504007363) (lf 109963242962996) (lf 137998642298900)))) (node (node (node (node (lf 548883) (lf 137999447015456) (lf 548883) (lf 548883)) (lf 172627285393450) (lf 2040039) (lf 139650191573046)) (node (node (lf 3288473613) (lf 675614714117668872) (lf 3288473613) (lf 3288473613)) (lf 119310502125765) (lf 2056429) (lf 136355146301546)) (node (node (lf 86322065875085) (lf 666609718046916620) (lf 86322065875085) (lf 86322065875085)) (lf 14698586323) (lf 3178801) (lf 8486367067296275890234)) (node (node (lf 26941055115281) (lf 90165322580004) (lf 26941055115281) (lf 26941055115281)) (lf 1794139) (lf 3383707) (lf 1053962167089184858))) (node (node (node (lf 2483134469) (lf 138001997414438) (lf 2483134469) (lf 2483134469)) (lf 5033730115) (lf 62129856929895) (lf 128655746220096)) (node (node (lf 10403111059) (lf 74769609572360) (lf 10403111059) (lf 10403111059)) (lf 129206375243971) (lf 3187075) (lf 1053936877918584872)) (node (node (lf 10625756967207516225552) (lf 7231952416195958210572) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 990910679573217428) (lf 3473723) (lf 1053947873438023744)) (node (node (lf 12148170915) (lf 972878680487821350) (lf 12148170915) (lf 12148170915)) (lf 14832803997) (lf 139648446742556) (lf 1130485978969063432))) (node (node (node (lf 319495) (lf 16845094960) (lf 319495) (lf 319495)) (lf 13758931139) (lf 2023635) (lf 126457528238156)) (node (node (lf 954848892909928580) (lf 74772159791112) (lf 954848892909928580) (lf 954848892909928580)) (lf 130305886871693) (lf 3326221) (lf 126451354222632)) (node (node (lf 11611185285) (lf 972858889278455828) (lf 11611185285) (lf 11611185285)) (lf 972895731106496662) (lf 3178833) (lf 8634058121173113978952)) (node (node (lf 101167217918100) (lf 107757508788272) (lf 101167217918100) (lf 101167217918100)) (lf 123709890961569) (lf 98967589650476) (lf 1130491476795719692))) (node (node (node (lf 614411) (lf 5460866824533992112136) (lf 614411) (lf 614411)) (lf 126457260597442) (lf 16712130775) (lf 128657222615126)) (node (node (lf 32437673631771) (lf 7969885227341442498568) (lf 32437673631771) (lf 32437673631771)) (lf 7449731143) (lf 3178785) (lf 9150638997438796218412)) (node (node (lf 31338833158153) (lf 972859988790345750) (lf 31338833158153) (lf 31338833158153)) (lf 12691792317210438565960) (lf 3408231) (lf 1008922872280514644)) (node (node (lf 66524279136297) (lf 101162452500536) (lf 66524279136297) (lf 66524279136297)) (lf 1941731) (lf 119858847760436) (lf 137998775959574)))) (node (node (node (node (lf 1335429) (lf 137999447474208) (lf 1335429) (lf 1335429)) (lf 12953542839) (lf 16644882632) (lf 117660227125306)) (node (node (lf 5435957257) (lf 675614716265152520) (lf 5435957257) (lf 5435957257)) (lf 119310502125705) (lf 2089087) (lf 139654620758136)) (node (node (lf 990879889489084564) (lf 6051225687487578062860) (lf 990879889489084564) (lf 990879889489084564)) (lf 14430134467) (lf 3309873) (lf 8634112156672061128762)) (node (node (lf 35737416572945) (lf 972867685774458916) (lf 35737416572945) (lf 35737416572945)) (lf 1126020867820241098) (lf 10469310492) (lf 1144037459111051360))) (node (node (node (lf 9463472261) (lf 16845226022) (lf 9463472261) (lf 9463472261)) (lf 14161584323) (lf 69826438324327) (lf 112163608428616)) (node (node (lf 14161240211) (lf 891787497707978760) (lf 14161240211) (lf 14161240211)) (lf 128657491853515) (lf 3285391) (lf 981886979388424232)) (node (node (lf 123158188531868) (lf 7969876222341210996748) (lf 123158188531868) (lf 123158188531868)) (lf 1761367) (lf 3195205) (lf 1144019866925006912)) (node (node (lf 12282388627) (lf 107757508788262) (lf 12282388627) (lf 12282388627)) (lf 69825498701911) (lf 12482723880) (lf 137997836402696))) (node (node (node (lf 9740205138888510980100) (lf 138001058086968) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 14295867589) (lf 2056371) (lf 139651667968076)) (node (node (lf 954862087519248516) (lf 7305739390291907379208) (lf 954862087519248516) (lf 954862087519248516)) (lf 990904631520952460) (lf 3293455) (lf 136347495825448)) (node (node (lf 10846928731713944436742) (lf 972858889278717972) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 1108003719927611542) (lf 3391829) (lf 9371981927318366765128)) (node (node (lf 31339772698647) (lf 7305793459875714990136) (lf 31339772698647) (lf 31339772698647)) (lf 15101264032) (lf 117659287601196) (lf 1130514566540247052))) (node (node (node (lf 81000833945388945089052676) (lf 7231754255613330292744) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 1646665) (lf 17114783927) (lf 123159932829786)) (node (node (lf 102265051635858) (lf 972852292611670024) (lf 102265051635858) (lf 102265051635858)) (lf 53331750395977) (lf 3260709) (lf 8633941016587685855284)) (node (node (lf 58827831877675) (lf 828750296124801056) (lf 58827831877675) (lf 58827831877675)) (lf 136903762043093) (lf 3457387) (lf 1035944470044786772)) (node (node (lf 66524816023593) (lf 972885277557784644) (lf 66524816023593) (lf 66524816023593)) (lf 1941701) (lf 12080513076) (lf 1130491477735243802)))) (node (node (node (node (lf 1597603) (lf 137999715532836) (lf 1597603) (lf 1597603)) (lf 2089153) (lf 1126029664987136202) (lf 136351925076026)) (node (node (lf 1204243) (lf 738665108900970504) (lf 1204243) (lf 1204243)) (lf 13490495625) (lf 1040481) (lf 8634058096983858167836)) (node (node (lf 2214846487) (lf 7969732107153134878732) (lf 2214846487) (lf 2214846487)) (lf 48933972254741) (lf 3359031) (lf 9371999934020294885434)) (node (node (lf 11216124826914660876304) (lf 108856349163558) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 15101305051) (lf 116558702215196) (lf 1117019159479058534))) (node (node (node (lf 10000375941) (lf 16844980266) (lf 10000375941) (lf 10000375941)) (lf 15235342531) (lf 13503521126143666995278) (lf 123158724870216)) (node (node (lf 10182836931262867980292) (lf 74774172975112) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 44535388921925) (lf 3178761) (lf 900825483422728232)) (node (node (lf 2886000675) (lf 6051252713483388846100) (lf 2886000675) (lf 2886000675)) (lf 52232641372183) (lf 3211591) (lf 9150503904843137646664)) (node (node (lf 31339638464533) (lf 118753162035238) (lf 31339638464533) (lf 31339638464533)) (lf 105785658228184424664186958) (lf 14227767336) (lf 1130511267736879112))) (node (node (node (lf 13422895236) (lf 138001997611078) (lf 13422895236) (lf 13422895236)) (lf 1630279) (lf 1126035161941164210) (lf 126458065109076)) (node (node (lf 10256777031044682629126) (lf 828737105609293832) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 5436465227) (lf 3277077) (lf 9150449846254446313516)) (node (node (lf 26940786663461) (lf 82466593619990) (lf 26940786663461) (lf 26940786663461)) (lf 66526426882133) (lf 3539285) (lf 1117002666804641864)) (node (node (lf 101717107957911) (lf 882806689416904760) (lf 101717107957911) (lf 101717107957911)) (lf 1892579) (lf 136350985551916) (lf 1130491477332590612))) (node (node (node (lf 112160656171140) (lf 6051198663690790535176) (lf 112160656171140) (lf 112160656171140)) (lf 48933703852103) (lf 2039929) (lf 128657893703776)) (node (node (lf 119859250946194) (lf 666609713215078412) (lf 119859250946194) (lf 119859250946194)) (lf 53331750363153) (lf 3227943) (lf 9371999930721760002100)) (node (node (lf 26941055131685) (lf 828752495148056612) (lf 26941055131685) (lf 26941055131685)) (lf 136904298930389) (lf 3342703) (lf 1144030862041284692)) (node (lf 106115288719541) (lf 1892455) (lf 112162400469046) (lf 137999044444186))))))
set_option maxRecDepth 524288 in
private def p16304 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x40c095443d809e122424384d109f6022c17582ef0d3e059c37a8439087a1b5234fc48b09121f0c51287c08973013c0b38a668883001422081e1149e209c0728a490ff6203c248848b0912007405382bb0fc2045c418810308361a7c1c88834888312e43e987ed0882049c41a44b980da209a220c7ed14e601340028a79091a122c24484870116134426a84d7095e12d425c84ef09ca15f44138a7b101e089c11081d514ee29d44178835144a20c420d8833088a11041dc878e94f729cc026848d0916122424380dd01be07541108223025e20d419f83b3076e20bc3c88a25083620c253cc48b09120bac1778831144a20ba53bc04d0116209407047d3812a023c3db8a550fa529ce04f80a514e529d619f88348a530704294821094e728e43fd485d89161224512885c94e3026404a87b294df01bc2db87fd0116134c25984eb01ea14461c888408997027441f419f947202a43f187d90202013c2468489090e089c3fa82210faa075401680750992132c25784b309f614440ad819f085e10d43784a6d823e048c3fb4a6b82fe1f4242dc8310802216a534c58b09952916522819e94cb122c24487fb100a10045128802944301b4027813f0dea05ec27e88198b16142a28bc51709fd1bb624684890dda1e6a3c6c4310f191c6e07987188dd720c43e186f5012a2882373c489090e1b9c37584310dd11c5e01b807c89b3123424484870e3610c438b411b892200dc01c811a8977022c25d84d88a0713ec28184af097212fc2a2881894c312d452ec4d50115206640c8058949b16142a04a478a0615a42a2486b809e014441746f5827e0562376c1770e311ba624484870dd21bb421b86f490c3289442f4845813e029451c87fc83430684421c2e50f891ac624484870d5e1ad421886b0906f00e402e472f8072017a396c489090e1cdc39784370e59209627285178b0a13520d0c6ad0f8a022c22284d7034212e428b47f3824604943f94819801209923f3c06b00da1ff2356c09d012a1f122dbc7fd02461fba28ac111148513862c484e089db15ec27645138a261eec0b788448a2705b40b587bc8a13123424381770d7a10dc35c42f38912121c35786b5086e1ab2002c0050b6e123c0c3419d809e1234243808b148e135411184b5044213fc0ea815681df088c0ea8220800b0bcc08080ef000a20640bcc227026500162db885114ca1f2c4218837009e144c036817d091a121c52680050442088c430886a81df29943e5883701de2064002851481df216453085b710a229943e58843106e04fc027851305e605f404a81010fb2202c0368133033a088c257850902f203bc52e8a468a2729844288041106e059c41242f38a260754530885114ca1f2c04a804b05e620644218a690266044441b87e702ce292c01384fb095e12fc02a4a698436144a3fac10d0fb106760b88095009612fc287819d044604cc0888a688a2716dc4288a650f96025402582f31032210c0be848d090e0884111822710b220dc0b8813f033a143c28984af096a13ec261815703ae1fd407280a714d31f9c533c02700a90bce1798a650f950bce421883710a201b42468487000a088411182f2800b16dc4288167108604fc027809902fa07540ab800509f61fd425781e10a1e2164112819c94cb2984020805c94c7162427d4a61831216da52fc58b09d50626247818894bb2904436453d8b1214f252dc2e100a2049404584d109aa12bc25a854f0a820c041d98262947f162c26947d9891a122c07d4515891a121c1148220896f029c07242f382ce0264526804f025613bc27884f3095e12d425b84d109861454045805b03460bcc4354005809e055c27d84af097e025452687d9000a0152412c05d0f951f66027816701ba055c273c4e70af614022dbc837147e210c246848910a205fc0c088250fb2010402e87cb02ce16dc0bb85c694b3162c26d4a578972140a52ac03700b9294e0f080e494a3140c04584b909ad2926246848b1491293e246848703c2089c1104a4d891a122c08e811f101629243fa4a4b827e055a524c0af01fd291e0ce8a458116143c2c484d090c3122c244809d033a143c25784d101160b7c1708860948700fc03e4a418916122417682e910c321845128866947f28fc243883710a22904359849b0d6929060b387cb147a017251fca3f147a1f2c41b885102ce16c251fc41510a216c4031883702ce1f2a51ec48f08a600ec01e83fc9477006400f81529473123424580fe946f1154225835104e128c61298525875a0cb225ec4bd0a4914a65188528946b0ddc242434188ca09841a04a338356073a2c7c4710406121228fc58f0a3d28c62c785188ab3161c2ac4a2f82620f62516c35d06120c82515c015003a0972514c2a100c5289e11d82b2944b08ec15d4a23814e0332510c19f09f616242874215891a085250fc48709290006004800500020b8413f833d04c6037c2a18a1d8af6139a50dc26f0812102c22f4a19835a07321a7c47904de0d3a18dc0ad0635285e1d482da889b113422c8350942b0a7402f45678b12159a509c0a7019d28462168494941f11ac2424a0d853e0182505c3010a7a16242a7435586aa113c1a74a098f860e443e44a07862e0c6422e81cd140b05440a4802094070ec424a4a018752125205bc0b701f127fe188831300411d9617c82fd0ec9) (q (ReplayFast.packedGroup 6 0x8242458457091212342cb820302a6146c23180fb0216073c25982010a41080e00d8a38828706fc285848b08ae121c244848d0286080c23180fb0fea042c0e8858d0dfe051437842038936142c0a181bf0412014c2458457090e1224246846301f61fd408581d10a26155c0a2858d0de21bbc25082030db91636247818a8aaf082424384890dfe1bf410184a10ded148625087308a371224243849b0d21118e104851b08c61482295c58d0a551486114851a837f142c3ff81bf0f62059c3fd41bf837e20dc3ee41bf837e146e24384890d22128431744bb89761552077c489091a03bc30d41bf841206fc231c20308c5142628486908a0f17d433080bd0b5106fe10480bb0966142c24488010b6e07d40df868f0ff2163c0cb87b102d21fea259c45703fe073a108c51b0b02141a104c489091a186c24486090b220824244862e8413084428582090452148425987fe8a43115c08d8a390fea073c00d80150312054a104c50b0912148422081550412103c3434521840a118e2c984890a11110622088288423164422b8211039a074405d8463044e046c2ab8a6d01321ffa231c20b0912081431742118422142c24481eb0be908462c984630352142c244849b042214b42c3852103b6055434c849d0f451a66244849d081e1e6a2dbc5930912127437d4593890e12243484591890e1224250869089af135c04545578aae29240f080e5014e1f722abc7e902361f6a294c58d0aad143e0d381c28a1712242e3450989361a3a26dc5150451132e26d858b0981021e00280870d6112d63fe841b1009021e00284530896021c0b2816b02e2206c3db803b00c212d44194087800a021c415815f02ce20843de803b08a6112c0308853096b0a64222840d0dd112ce3fd8165100112be42b816510690eee07983bb1011021e0438440823702a451c40878132021c08d8a390343005402e4179902a047c3f8411b80ba005408d817914a60bca077c1a70a51021e04c848b090e122404386e50d5e1bc40b383bb0f91021e04c8005010e067c0d080ee85e729b43f4811d0fd506860028099010e067c20d8a490342049408e88168343122c229844b09121ec44028167144a1034179419f9022047408f87fd14921fba043c099010e02140028a4f01de16dc3dc8167033d03be027848b08a6112c2438489083603bc0b382f30d6a0ffc2068431144a1baa077c48b09121ebc3e1812305761ec400e8a3881bb05ec0458a3f0a1502660028441009e114c22580dd013203bc26581a100de022c26884af099212cc20684b5004600dc01d803d03121394179815f0fa2208c161807889cb1a6453587d4896b017407744b3947a10f614c8062834303bc0d081a3853201920d0c00509161224229844b081a068415d801900b90686431885b088a1a220cbc03b145103be06e80050882065c4218005088203740cb8099009e1ee4036808b022e134c26a84b3096a142c27f80ef034206440d187c30836122434641a389161224229844b0546289434f840d08021bb20d0c13f00da122c2448453089605ec20d87c30d3e2894200840d0dcd03be09f806d009e1234243817d02f6106c34f8401034203bc0ae419782ce12242438591032e173421d85c6833b122c244883d144a20ea0cbc1670132013c24484870116134426a84af096a12fc27f80550b9a171c003843702b1045e027808b09aa12d427f84d1095e143c2468489090e04fc37a8a4b033a0ffc0ea850904421b54111843503450376220804f000a122c244848708a6112c21e80dd14e21ecc0b38117102a2894206881305de10042c986cd0da210c440885091489045e027806f05d6022c26884d5095e12d428784ff1022013c2468489090e106c52586f50daa075421a82210446068a06ec43d022e12342458489090e089c110813303aa040426580dd031201ec3fa82b709ca1a6c04a87b90f62282420d8723032e1b1a34dc7e70d3513963f388050fe21f0c052809509c9132e17282eb05e20bbc42e886481bb1234243822704420754027848b091203741518a2505761ab400e8a390fce022c26a84b509fe132c0b387b90d3e13ae09f840102b9132e0278a4b02b6100441d40dd891a121c113822103aa013c06e87c3107a02540b3806d0116145c52540dd8202123424382270442075408b804f00de03743fa84cb083613ac34dc69b02ce1ebc3d880a509c913ae2458489012a1ec450486c7031e1b92272c04f01161a6c269816709661ec42758a0901e9132e3f78845099629ba06ec06f009e1f3c04584d309aa12cc25a850b09ca13fc3e987ef108a03723e9c06f009e04fc525841b02ce05ec0c087aa81bb03743f747cf812a023c3d5469b8fce013c04584d5096a13fc52587ef108a29bc41e4699830a060440e443d887a089c099805d0236165e00a8a38887b01742488015006e00ec01c8a3903121f3c08c880d0fbe1fdc083818502be1a6208bc48d090e078452782210446045c04c808f14e229543e7411794921f9c248843d0ffa20440728015014e01743f181170f72040c0b3859689f713c4261c585098510f621e8a49091612240728015003a017415d87b1100a059c20d85c6887b2924248848d091612240728015003a029c02e82bb022e10f425784bf09de13ec3d687e502ce106c35d86c701e21a6a27dc4b90f66) (ReplayFast.packedGroup 6 0x3da03cc09100620b1403c458b8846162a0d0c3ed03411a961d78494847f08fc11e845e8d4706ac0e646a1852e018234fc29104dd1a6e171851a8d33006c066461b804a0a1c162805701f703ec03b45f5819e035c05581cc8b6f0dd41868a308b530f2c18041e5845a098a0f1c1e503c6117a2c5c3e1083d140628085968b130fcc22f4587804a01522c2c2c500ed160e1e5812c8b0308cc12e43038a360c0a2bfc31f018115f611682648a03140429381f88a17130c02d407580ea142c2664113822612522bdc239046e117a28fc4750931146628f85188af30a6401d457187f21252285c4c300a9140e027850a82b7013c0ad405180a2140a1a7c34f06a1045e04b811689970b8c26544eb80a213aa02cc04b00b10156025805480af012c02b405b8096016a0abc04f02ad01e6034807882f701b40bd40f580d603d2132c05104c901d60348074855301bc154426380a2098a133c05104cd0576027815c82b3013c0ac40e1809a038206fc04d01bd0a9e03782a680ef01a403b456d8b0e15c22b0c5870ac113762c284dc8a37162428d45338b1215e228ec5330a3915762b6855c8aef16042bb45738b0215ca2a6c5810a9914c6298857e8ad714c42b545558a62155229dc5310a7515a62b4857c8ac715ec2b145278af6149a279c57b09e514de2c5853689eb162c27a44498b061122095c093009604aa2cbc04f1495164e2378a34884312242104499890e12621ccc48b07310e6e245839a872f122c1cb441f8912107a1cec48b0739014e029869e8b1b08ec136454b807a28522a3c0530f95150602987c88a2f014c3e344e580a61f1226fc0530f85134e02987c089a3014c3df44b980a61ef225ac0530f7512be02987b88883014c3db443b80a61ed221cc0530f6510ce02987ae884b014c3d643eb80a61eaa156c0530f6104ae095805483430fac010419f884a12520cec42d030d054e21682d4828705940b488cc8117122c24384890286022c243848901e2054a045c489091a022a0a9c6a50a8e1a8a0a1c7910b1a10d43c440f3895604ba077c04d009e1fb201dc03b00c103b601d805c811703cc38e40898342039a033c03d00cd014e2458489091a022c0ce80ed0ffa03b43ff87fb02ce1224245808b144a200c151805301120214025800514ca1bd42818281100d022e245848d055a03fc00a801b149203b40778005095e022c3fa8189010e13940a981bd0286106c0c087d68287122c24680ff013e1f64080811b00a602143f18441004e050a0bcc57b09bd022e02980ed01de067c20d817880a7164c029848b09121234045819d81fe007415d408b80a612242458a2501da012c3fd88030ffe059c00282ef0802145a029c593011603b4077804b00a6121c2468005095e0bbc1758a79087210cc21d819d02ce1af40bb86ea8117022c036806f1079022e07680ef055a12bc002804b011613442c484bf0882106c2a08830895f212c41c841b10a11106245848d01fe02a441c87e30972209a156c0ed09690aae29e84be81db164c0768441000a0aac156804b00a6122c229844b090e122424686b70d961b1c21b8177083610c436286eb144a1032155c2ab107d110642682ab8a2203b424580050556111436482ad82e2059c220882a8557165c00284af00d6012c155808b024a213a155c4d30b16152c41c84890916289442580ed00d6106c15682ab0f1e08bc17c884705221d3a2cbc0ed0916114c22584870912097c002840d0b22163441484010f1a1e222c8c4450b1b122c24384890f261e3c21b878a8a230b84288415b82b6022a289c58b0a951446245848905c60b7c28944ff8096022c2688589097e0164003850a8963012c25844af88a6112c2438489105e21242068167088a12ba26cc08b104a037a258c0570012098a079c4870912123438f843501e512be36786d3086e1b621ddc6cd0d9e10c436840f3891a03ca08bc287060103ce26c871881db122c229844b09121234258886d01da289442f84ff022e0eec3f9811d01e6205c527884f095e20d420684010d710eee436883505de01ac025813f08020eec28544ff896221021ddc167109d03b625880ed022f025c43440ed896221b443282eb1082106c41a84b110da210403580ed090e1224246884f02ce1b5408b83bb0d7512c62c9858d0a2200142458489057608d41158a2509620494035804b011613442c484bf0b2213fc2008829088220b4415802b04fa05c402c4593812a025c4264591800a20bc2a088488a8f1224218843509b203c435045118a2216342458489056e0aec15e822b0a8e20fa2c6c39110ce12c4092806b10c6025c41e8831109615060b3811689ff012c1768a610096150427f826504fa20b4423813f02ce056226ac4d501150c0e2a783028aaf05fc043454780d6025c1408a5a89ab135426180588a2314440ce453986520e3225ac0ef096a202a156c41b0559148626185528a37134404545178fce1ff409f850a8a272184432450b94a20562265c3c9060d12c61788a4082b7145c0ad40138026022c51f84b08967161429c4463814e294a101c5310a8d06fe269808a8287132c05f412b89f604aa07dc4c3099903be07781bf08c61fd40c440ef8406050c28580ef104205c440f40ef8286080c23181e908ae06fc245848d01f6042c0e8848901de17d2101c593037e))) (q (q (ReplayFast.packedGroup 6 0x7dc2d94843815602b422f484183e218d241fc3a5072d20f61d584949077199c324835d0ce920e632d835f0cd120d624e8696894320d425584a10d2920d6318849d0c6920c64188660905320a4332483386d61962418c66f06ba190a417c645105b1274324474d8e9212743a648298c8e0d7433943e987d218ca413c96911220a044b24825895a208e1d58a2e80eb061403a4821846609c240fc4a30d19205e251849b0d29129e25184a70c61100e255864487a710bc201405187560dec224805107a5202634b849d0d250fa6255869287cf11e422f83e707d109361268332895b12b440b8809095b086425648098952127c34a44ad895a202240ec3770d99206e1d784fc876b0ed41db866890330f74233842f080b055420248178d0212743424815848227dc4fa82c1126d204e01f80d28ee31dc431c47818f0218fa408c3171409203e05980e88fff0c5c22f478186ba19aa3b8c3610cb1156e0d281450ffd0c861ee8241064115361208a2c858f0b1c2a6855a8edb005c00f825c8deb0f7c37a474386d20dac31f41f383e607d42dc43678d06191c1b386648e8307c42e5435b8e820d6c1b186648e831d043a187808e831db43b883650e811d0e1af836b0e852036324849b0c8d1e063a8835d0f010d8e1b1836d0c75202e31f83650cd51bde03786f6895b12b425486308c9719bc152864a90131a04255862a8f33127424f8798837312340dc83e508bd201e24e8805893e1a020e0c145038115961ef826e89fb0c341bb832c88e711cc27e45618ac21592401c01d00320332400c47908bd1ffe0f581c08ffb11bc22f47a5867e24323cbc3dd086e100a24cc47b03cd11ae23584988a33076c28c81c2856b08ec15a474f8e9e0d5223ac48708ea117a3b9c47908191dbe3b9849d093e1dba3b9c77f09521dca39cc7390f2e12743ccc49b0f291e5e39c879709461e6239cc49f095212943d44727893e12a43d247258e4a12ac25384ad0f291c9639384a509461c92393c73509521c9a394c739094a129c24d87288e731ce425084ad0f311ce639c849f0e4d1fee00e801901a51fe618b80208ef711cc20647758ef610d43ba4755886210dc3aa4777886210dc3bb47f7817a16ba0ddc02103761fc618c845e860702741814779885e1de2201c26108051cde39b84ab095a1fc239bc737093e127439247378e6e12a439447538ea61d623fac259029f053c1fe47f18f2e128439245a5817a16921adc36706d20d6c3a547ef86ce0d6c31d44b1812e12c23cdc0930259186e0b4879a8b0b02442c244cb8122186a1d8c09b09950b761d882dc8a0b02bc28247ed815e03923f5c2b7056a0c3c11a8332800f100400347e982621e223f2c46b06fe12123a7c74f096d1f8e1ba832c827312fc02b4051844e04e2003c00700a11f8602280d48fb70e9c19747578ea61d5c217875c8ea710d4218875280eb009403a47af861e0e6227ec45f0af60fa61f4802080eb023403a44f58f5e059c3ed4157827a055c0a384f509f9056620081588fbf043403f47c5827a1f123eec127067e037a3edc16313191f5e1d786cc8fab116419947d384f2225a2b5c49307a912ee45b88b504f222ea1e0c3c10ad613a2182c4bb06091f4622e845106ad1f3e13e89dc8f97145c24a47c9827e140a3e3c3f709291f160af85028aaf155c25747c391e20b0c43e47c18852280a3dfc41707be0ff23dec3ad0d991eee13e89da85bb10b403d82dc854f08c415341dd82460772132c7b711ad001e008800704c91ee60158057048a14dc26047b785020a1c4eb43a3874612523dac53f00ed1ece21584948f630cf44ad47af930205b44cf47ad82be058c46847ab8a6e090a3cdc16702c6262a2b4c42b029a14c637281cc8a1b0a8403244b1898a150c14084b080a301440ac45058692039a21fc22d04f6098a159c3af065900de01b8060837f006400f819b93fe0cc20cac2350565063e051810701e9038609180a501c105ee037841b027e05ec2818159144214140ca8531087d05ee0c7817b0a1a206429881bf033610fa0c7c191031e15a421f479384b601141fe45d18ba201cc2cd4791891a12523c7c47309311e36186878b88fa117a3c4c3ab07a91d3e23e834c8e6306c406281d08e47010c041471f9166269c13e89a88e3b266c4d5841b13651c6620d89a48abb157448a82bf1221157616082c312d111261bd869e864311242ae8320838706940e146ff874e0dcc36645698ad2135a2bbc93f020a23f21c9c2a5072514be2bb852e8d3f11bc242444780860202105c2330d3d0776052804c8273082c09c837b02660eac1e841d983b2111c0ee46fd804a0b0403b46fb808a034a37bc09705be01322bfc0330afd136644c841b1129013602684d88deb11ec22f46f188e20804242437986e60de412e46ef874e0cb2376c3150731035e05480f681a3035c00a80d08dd70c3c19646e9847609ba373c043059608d412e46e588b60ff236ec3a1061e0cba368c14d03a11b3e18683308d9b0c3419746cb84ae0ff2364c3e507c60082363c30f072d1b1606481d08a8b0dcc1e8400b809e15145268a5714ba002c0ac46bd808601fa29fca690a7d099613282ab00b11aee27084c88d731ae44e9828913991ae613e828313a11ade01b807e8d6b02bc07b46b1807a2832357c315073e0e5a356c0a90216) (ReplayFast.packedGroup 6 0x99e1d3840f0e71056e23f83a70e7103b624980ed0dca07420acc42d0315052e1b4828711dd03b6128825b065619da06dc42b07f902760bb8968812b052c06581d080b300e4350400b81361a6a003c09d10de240c47f816704ce002c47c890101da001c25f8a630b2e036c2e0400b81da002a003c0ed1212001c483809d10de240c47f8167012a016402d890504ee08cc13640ed84ce03b448487a5000e241c47f8903013a21bc1a4890b121a0a2c1e2815b0aa60562133c90112121e940038907120623fc04e886f02ce0254025806d0f9229741ff84c300b22414119826f013a21bc48188ff04ee056a02cc02b050e0162076c0ed11f1001e484890311fe02744378007121d08060d58201039d002e00580e683470b8413c857c82b7059c04a850a82b302544fa830680230f841fe400b82b2241c21f800b121900361e18300801723fc481890f012a004447c812702b2241c19f840111ce002c006826682b3004447c80ed11fe056c43787a502b20ffc4818901012a059c3e4415b8532017a0acc909121a068c00e826f002223e409382e302b20a644374159803a09bc13b8275066e004447c809f01be013450e800310d903b6093890c8023243c48188ff002a00440b388e710de10f44834011812a0db405788fb00d6007448682f1002221bc076890702b20ffc14c826e82b303b448380950f8a15e447e40ed812a10043e280ec80230db402780af11f601ac52e8a4d09ae295c26a8907080205640ad801103aa099c19b80ea89ab0db405788fb00d602cc058801d0f9a135413b8a1a89ab13fc26a83ff005624b24fac445121d024e0498056876312ac1d849718aaa0c020d1c097034524b6105890489cf09e40f24095812a068e04e886e82bb0254496409d8346241c04e890e81c3057427380e086071114181417b85d605ea423c0b1108d1e9648482e3121910fe176890c813b240c35889050f4a0bbc2868065121609dc21f8909149a111404e8553060e0f1448647a5866e1e9404488f880bf005402f4059812e016249fc29300cd1f2603687c891cf057c076c8fd1212001c076886e800f02740b38281000d1d0e149806086db02bc47d812512190da61b488e7050227da1b4c27904fa23ca1b3c36706d21d0c1b6865c8bc307345198045019d0d0e1a3834308bd17562f0849b0bbd03de07b86668b9f11f41a845998baa166405e85ce81ab011c06a493b812e0a2c183852100ad1fde007826281ef1fdc2fd40b5816a03da48ec31f04f618e248dc649093e18fa45fc1eb0b7521d61d3849490e709543f145778aee24ea0c1c91b12e2041c49f4181820e24720bfc873030221c40bf8874830306040c1889e911b0e7c1cd44d989b22232457c8af083622fa439c873113a061446049dd8dd20b6a3eac3ad04ae1f54365414f8856096c0a749d389521a0a2f1c5e313a3180405e859a939b12942e149c98142049c06f47b582021ed24e2c4bd0ae90aae155879a934b17dc24e85fa933f128c2fb45358a7a14d24cdc2e114161e6a3dac0910f360b043da4865812e21921dac5ed0b4202f432c43b3876a0ecc342419f875a067a202c467080905ce10881728fff0a1c4e8472b875a095c196470f8ffe008236dc6db0e5605dc387498b891e061c21d4119892604624c4c48b074212521d5c39f075603e24c0c6ff074e0dcc023832c92d306a4107439386160e4a4b2c0a9015a0e624a0c3af06651f8e18687e2923304240818918800f0bbc003486982aa21a249ec3ad0669041647f893d020a2502496c0291259256e0148056926f029406f492d82da0152495c7d90559247e0128056922b191c251864491e30cf431d48cd8b5a128c2d544cf8a76133a2c1c09b0b0518d605780e68a0708ec13a400d801a004428145af8c6a1a1409485ae8b5309fc2d4442188461082221c2f10885231e05380e8838702f40e148a1819228ca3b8c45d0ee1067e244819e913307fc519489583fe1a8a1d1c48b0745135602584d48bcb03d42f2805691230bb421f479b85ce08c413143c7878e04843cd47af863e090a210c3e1084115261d087ae8a5314a42a4486d898a015a434c1a903b512c617084b08feb10b43fa46cb88521b2a433c39f0dd91bae1d086ea8a8b029c07342d9874e151216bc2d909260b5a432c2870056015a431c0471456033a430c04704b9217e0d881ce90bb038c1a8484581c6079a3ffc63310891dc622883508bcb297c26045b384b61dc20fbc47d0ffd07ce2d985e503e607da405c1511015021e25a808707d5216e128831106651fc623c87f08aaf155c4e2892d030626422abc55702fe06144954557923e06044c4443b896a155c21d4087810e060425745858062161242bc1ad039d214e11a802090a3028406f484f81ce079a408c78b108a2042426c8dd1392059c4d745e583e61792425c38d0a2d077619f81dc8f1706ac3c5480b940a1fbc06181ce8e67009c02b471184661fba30dc71102ee1cca1dcc3b91142186c4bf436386c6202a0b9c14502e521260f388478166117a422c47d0fe11fbe0d781b100411dc612887708c6706d43f743b9877218ca3f7c1b700410da631c83690c7d1dc606486778e6207440d78020877305b40af88b2876b0ed433b83b90cd51d063f78770876719ec1d986748c67267430d88c68b6717e43a0863283ef)) (q (ReplayFast.packedGroup 6 0x194a27fc4ff040a1a4c10289d289ff1d743b0873901ba0e1c24284ff08a211b40e786510eae27b23b0c75d0e7203741c3848509fe114423681cf0ca227b43aa87608ebb0e1c3ae8a0f13a51d7650786928d230bdc3b4468d85120a0c4ef882113c919be3db827911a918be1ee842f0681104e31784130cdd1a1e0e681cf008a284a209c68f0d1a08142098359141e1fe2209c20508261d743468a0f13da1a1c21a86908ebb0e0c3ae868c8cdf18bc3e3866f0d1d1b2e1fd86ca8cdf0d64102869f090a20c422586610cde190c1b0867e8f8f18bc347808b8d1a022c3aec4a90cfd15a62b4814d0ea722440e9408b840a1124045850b10aa283c242845108da073c4f686610ca21d4c3ae4661840a121422783a70f8e1bba328c045019e007413889e30e5e23741fd87ce81171a341bf8661081e022c10284490cde190c328868710b30be442b428d85f20826120828c81170dfc2d48205075210a424a8209011621623fcc49d0d2116a61028899035611c43fc85a890af0904130828c908f1b24319878c870b0e144d747e190b61b5c12d86768fab236446f841b1185167e21487be86bf167c1af85a08d9721ec0e642dd87f60b72360c26b071a0d32327c6c104a2202a0d6c1ad1432215c10a81510fc114be297866287a7153432983d30c9d178636588470fa90c1e398830701b6116c04a4465813611922d9c5b30d350c6e11b831a83130c440c4434188ce0d022d4c1ab0bc1002e090800a88cb0b842d443d388ca0f4a405c80b0dd9224602385f49107231c42f80e88faf03243eb47878c2a0d7c30b472588f2116c36287ee8af7117c2bd832710c10b6616c87248d8b09ac206469b81921b144a081510d351b8630581ef0b910dd611383d683030dd43674105820a24640c0897281af02d406b81ce8c37186c37046ed839a074c06387ee8ba317442ff401b835e006a185c1a906151a6e0a489fe86270ebc064885b0f0e0cbc1898a0483730f7c23c830d06e61a6c3768251037121ee12881af100115f6214857c90df011c067486d874e0e2a434c319106521764ff832c909f1734424c49d0b91135625184d4908f0f8c1f28800906711f442e4829940a0f8c27d4805900a079a408c45f09220cba01cc039066520160d581e101ce029c0e74801819620021f6c48907d9200606280208ff3029c0f346978d2e213a1b6c36d10011f8e18b83e68fc302a406747cd86e61bb23e4c1f10bcd1f0e2fe81ef0b7519ee4b2867a85870b0c3e182c1057e24ba3e1c9d9058a24c221fc43f0f860afc162887a858724cc4f382c313b51f163e2859c8037006c0e847c5817a179a185c17706151ea631f84a90c891e9e17183008f4b02c4529475b89461d6a020c0830e46010426b4129825218fa3d1c84701cd10fe21f88768f4309f44db43d387ba0f4a3cfc22d04851e762148a008daf1b5c0e846c581921b1422e89408f0f0324362845d065d1e0e4cb88f702c627023b5c9491106058c4a2470f82c6257a379c2e104c51b5e22e8332837710ac3524159819206ea03dc07b02b1021604280568d8303244a086b388ba073a2d5c165113d15de23684848ac305b445e41bb875e0cd20dcc48d037206ea081c1030aed054e35b87170752054a0c1c41b138d040e0c181090206245a256c115095a03fa0d1c2c5006209e411681a30a6a09122aec3b313f90666218876a831b06340cc86f28a7f0e9c19a41f783ee1c3a0eec06b03b910f62ae843d12260b144b641938dae1acc0c986c086370c9c18d40d58fc203541fe421385a21af203cc3a30a7e01e205ac213016914be2d580bd0bed0c0e17283028a530d8c32342118ac214ba0bac21102e90a361ae8a2d0a520a323c0c72b08b21b2a3a0c4a90735081e10385928cb708cc13743ed8c6600841f6878c8173038c05c4587811a161a2f7c65b017a17ba376c30d0ddd1ad633285ad017a17e21cdc6310b9207c42fb434f862a1bb435a834e872f0e5c1cd439380560e4a273c39f07a10a9e17382a687470b84273424d885a0e8a0c4c3ad0499021e0c480868dcb023448f46d986722242363c3a10d8d1a86088826684eb042c13a469b861a2602239c48708e5077617681dc8d2f06dc424417b809e05ea1b2c365105115961f1856487830f0442842db8b1a0b6a33dc0cd01a2011c3754369824624da0a5c14b06d20a0c13f827b11c9052e0a5867b05120a14476467b93e20a2c470414b829627ca132c26513c1195e1d3837f07a1165e1d787e28afb0ea450f4579861a0d320a5c14b13f515862b0879f086e1e8a2b0c431086a1e72297c7a10f5210bc3d343658a5e0d94419452f8c720d7c31d40dd8e821e0432e406d80da0372285c20509ff073422884848023108c22e831106262814008832703a113ee0d5881089af108c00844cf8062090c267807689ab126c36c412b900a1a5208fc11f02550e5e1cb80fc887f239416088e2887b15744b3441d8bfa07b4311402f804a00bc01888a2847f08fc136401b802e006c06744058b4e197c05e85f287270a241e384fb01250db605687f8868321a44e2840486171074297820e860f1b240a680da84eb02a407c4267807e01fa0adc15b0d2e099c1d383770f0612a43c34267875a195c1d382670e720e0432442678d220e841d3826706b20cdc33d83b30d160c2c1c985610681) (ReplayFast.packedGroup 6 0x52c3d440118026008c008814d081e12242118495074e09cc0cf804108fe220c11181bd0f52099407e808b00aa075c2e8852c8023004c011802f0356122420b80110de900be0d588990912163c238832507c2117a009c01303a6008c0e6887b004600bc00981cd08ba1bbc1bf8895006a16ec09e83b8806b004c44a802f0452286401181cd08ba1bbc209837f043e17840e986ad0a920adc28a8883037a00d40c183b909a900d601a86e10d2500d601a80ef0b8d00d603985d909ce136427f803502c2075c0ab40738b5216d42518072828f17d44594073828e075c2d686550bbe01cc2a64147887a1a7438a86e30ec605dc0788958827b1f0c32340fd904e11a4120401387f6008c01780130dde0e9c22a857081df18240f7868e8027008c017837f08260e9c1b084db018a032c09e888302920fe43c88495131203f43f382ad09a213941f5843301de110425781a90fe600c40488511014a04fc1158012827b10fc20b402f804607f40e681d310f607f40e6845d004600bc285832d09261efa017c1fd039a008c0d781d30196104c44a81a907160a9423f822b11060c7411181bd0616020c2078273005e174c0bf82bb0b7500be04580550b6214b40b0813d005e051c27b84f90a4e14ec0fd81d7104e225c1628246861707f42f0802284831f4c4494055811615b402a41fd848207f420b4241848207f42428451141e0c2c48d424184820e2a0fec3fb03f90d761ae852883fb15a42098149004607f40658525010607242bb8587029614a41e785ba8b0f021c0d1452593fe14920b4c9eb02d227022b4c40f0715104e0a6842b030d0a96152802283531fbc0d4436385ee0bf432943618d660cca1aec36306c107f635983308307088c1ae841280ab07f429384c5030601542c3856884f722dc13d88b48c2b185445d8289136d18561458285116917d64d482811359176e2c6858a8ad300ac0eb8910804710840114561840a08a22acc5590f5a22ac0b389908ab3268c2b089848a6322ac4ca82811325140626a85ca89771ffc4ea41f9917a26e414389be830705a428081f90a4e13142c38927050e24a20a1c14302ca059c3ea41438286270c0c189ca828705a40a1447b88f622ec13f88b688f70a0c14589ba879f21341e7816502d223421e7c8bd02e2268a1ccc5311179027645e89bd050226fa011c0650045022e2ac84ba80470274111856900460e64285809d0ea6074c2fa801908f6022a1ccc09d07320f3a2b4c1e9103e104a1e7c21f0a110e66011809d040a121422881cf008a033c1fd801d08f6190a045c75b0eb1008e04e8359071211fc102808b079e1d4c0e985f50032008c01f85690c2a09c411181bd073205fc2ed4615881e0e221e7c56902a20fe41c48205079e08a22b4c389040a15a2309c49307a1184606d842b092a084c0c5409d813a087c40b45dd894617222b7c6b902ce14c64dc827d137911ee136814a887f06ac23d8804813b027410f88088347102c11f409d813a07a41db856f081e068a1ccc5dd057705c40b7816912f9068e111809d03d20734285845708ba074c0de80b50ad20e1c2fa879d0032008c023803f04e214c42498399057618440bf81a309fe10fc0b086a88c2316a42eec0550b75068e45288ad10e2226c45488a30802068a2ecc8a7115a106c44e45b1914a22a413c88a28b5305bc0b4898712f6106c4c1456f881e15ba0a1c14311a6106c460456f813a0fec0a683f902a207a411483cf141e09cc0a5882e879f0e1c1e7807d010e12522b6c1690ab315641438281136915663d089ba8a9b24941438922800f009c01280068a5b21dc43e827910f114ae4cc8719134113fe45788b889cf2314475841b11c501560fe8527098a01542c38097127209f449a4469850e09f44b54049808e01240e943d9874e089c1ec4461874e072c1fc833308aa12521aec09d054a0d7221bc72f0076019c36b443189ca134413c84d284cb099433787bb11b50d8634183610ce50d761ae8808876f1cbc01d81d286bb1e3c20b43218e5e00ec03381d108ba0cc2152c205054a0d642858485141e112c228846d0cc20c2c32287570c9218ec31f83b713dd0c2e0e7872f07f609cc0a542a5854a0902163c7570c890a96102837f10aa1982120c205041f04d411441ad895219f20d4c801039d027604e835906ca1bc4285820511061214507845108da20ec0e78045019e0074138872f03521d544b188f113c906a60d4868d11bd06a62188777086e0d743c2409d89fe027432384ff013a06a441a81a909fe02741c484e70afa199433986550cf20be4120854d054a0b1a0d4c4ff0d2602760d4830b105a02720d4c40f013a0c2c19082050b5215a40d6806509721e741e981a9093a19d20d4c1a9041d0f4e24e860e86431274333430b813a16a410c830b081e19042fe85bb0c5e1842185c09d06420f4c10282190b52103c2b4830a87a7081410c85a9081e15a42be820f0352181c42c85fe841f184c42c8618835306a42308177041e0f4c29644618b6218bc2ec43d38ab215b41e9430b8cda175c301861707ba10bc1854321813a08642d486010c2a16fc207862f0cbd027632283210ce216a410286950c1611842b785690a5606b42ee809d0c3911862308797081e1a22190c6450cc619c42d482190612187430581a908d2103c2be86890642)))) (q (q (ReplayFast.packedGroup 6 0x17042f681f10c5105be10d81d102dd074e2e2862d03e217ca05cc1b70171072e0e585be839b07342dd40f7900e03da0e8c49d073507363e48622839717ac0f8862682d707c4312412b825608740b5416f8b9a21042fd412b82561274254868482d71d042e1862b03e217c20b0c161057616ac44d416182d605840b788b0838f06dc42241c588b2117434b40e381c60fb2011c0230f2a1a443af41bd8a6a1e7a0d8c0f7093a14ba05cc319017105760d5815c835f267c0fa85dc8353095c29241a3890e1a920cfc3a10cf61b720ccc4a30a5d03f607e836b058d064e1868833031b096c128884683130f840bc877a830710ac0c5417f88fa07841a94179944e162a0bbc47f02d105c609383c08287050c4044169828620240a1881682a305440c9416387520f420aec6870931056625185ca82af13d445b815f119505460c68735031a064436f4143843e050625383e8827b0c645294073802601ca094c2511001047e374841e820b06643b340cb81962172081c3170ff903f607e87770ee903f63bf87790ef9008e3b2802281af214c20f404983120e8402487eb072d030e34284a90d29020e22d845d10f6020a04cc1290c45012600e83a105620e5a01ac49f0e11006e24e860a8023019402487e901320044024801b1142030c01a8899010e04442b040c38092026444c80c3002220a444a409980921fa400d80490132115c0e782290222021a01ac38d00690266024801b10160f8c0088a0701ae11bc207845f0132087c3e886e90842040c07e8726820719fc07ec0db109d03be17e870481af012400d880b0022281c327841708f21b0205ac6050952182a024c01b0092115c0e6814d0036012422b80fd039d0126077801b0022012423e81ab03ce004444a81ab0d0e1f341fa878c80930124077801b0022112405a81cf02a21c9420b40b5809201140e480ef0036004405a8449082d012600d81cd08a211740e98a1901de004406b84b710ce0d5c024879d09ae289c07780110a3e006c224810301b61402081c01b002203bc224850881fb136c04340ef8036083a076c2af0b15036e0a1852b0e3a05c427f404980921c42063c61503f102fe32684a50ca9026625b885f01c9015602a809905120a2c4e74099919e0a1446440558976234201ac7d706ce145a00dc01b096a089c21c8099005304842a0401b80521f0400d4029803600a401a83f7107900d601483fb0052006c10281ff002216cc515838d006a02fc0e840358b661db451580c7038e1b241b684168053006c3f48205002200a40e280548053006c34d820506ce0e3401a401b803605440a6802900fa021a014c01b0292054400881c5040a00a420b40b5829200a61ef802880ab05440a483f300a9022e0aa85a680ab105c014c7f10fc6008200dc01b0052262c3ce4029844e00a4008801b040a105c0e8845707be184405a851f01161c8c02a85d4819321fc0af888080ab05fc02a8500811715ac1fe4029840a006c014841707be00441b981c710c60ff424783430ee500a6014801103a206c452987708053006c1ec8205082e0f7c431861307f9006e1028011005217841c683670036145c2cf824f04b21fbc01081d1014e11343f8841680530814014808b071a03b43f040bf81ca1dc2045c20501160d9c01ac5590069022e01481d108ba03b41974083865a124c1fe4029840a022c1c68539019600a4183808280530814045838d01961cc4008830d038e00a2045c4630022022c43180bf007e020c22680da817f08141b385590a2e218c00d8463038e004422684d701b6105c23c836d08be006418a82b90aae1aa435588150d4d022e13380cb0e62004418681c7040a00a604383e7082d004603280110fd2004404582050052193c1c3408b802200a41c4838b02620ebc1ea4029802200a4102850b090a283c411844b08a2073c06480dd0f820fe424a83a5005e0ecc2dd816911ed00d64e685ca805300d4008802901160fec12786ec811700d4014804900220c4c12e823307f6208c1ae89150a62004c4f488f302de01062e484a90b8500a6008831306ca145c3e08915002207fc1898035145603a41fb83650a2e20f41fd8101037a010400988f312de26544ab8029014202fc0bc84c502ba2752020c01106260d9428b803507ee12541d28a2b107a105c06381c7063611cc39c4035802205641b28517006a06ac20b81a302960874406403580220564411835b0a2e1f0448a8011006a202c0a5823d02b2208c1ad821f02961634411883f005d00d6008815910460d6c28b87c1122a105c008815910460d6c28b81010446052c20581f9006a12541fc804103a206c40748227002627dc479896f12ae26544bc803302c6047a020c1c7047d00d60ac835b082e0e943c7802e80471d7c39f82fb0ea100460118011040a00d4190886d086d00d601a81490046004401a801f002e19dc0208329065608141fb83d906ba1f2a020c011040a00d43df83ef035e050201ac023008200d2039c6450c6e0bec31f4055919a040c0b181048083096c1fd8251100219da01ac011040a008c01a87bf09261f8406589ff065a0e2c11383d4806b00440e582050046054423089ff07160cc2008c3b7002100be2ae801386c61a0417c864c8023004400981d300461b2c26b401187f6008c00984890022108c43a85db0716) (q (ReplayFast.packedGroup 6 0x26a414080bf12ee26c41e4863e817f02b44d483370962287404b828105c20354023802b017e033c1018111098e1b944904093866e02b44d489af026e22cc14181f1057a03f450e89ad05c2024c04b8977017e29342a981bd060102fe15e80d5015a26a4023802b0f36098c4d580090dce0b24429805712420f9426080bf14d225d403b83690202284c4b0409385c20a0c2328553149a130c049826283e302b44d482830056218411a89ab03e21e6c49085430d421af4279897702020f1c4d84137808e018206ac0ad1352029c054896112ea035419b8369143a03f439788b281fb12c44d640d58056029c4b080ad1352011c06a8387135d035619e815d050607da056c02b105602b443780ab0cb60f7c3f8884308da0d6c1c240ad81aa00ac1f880ad0156011c119825d085220ac421840b04e2047c4d9834708ea11bc4d780fd0421035601580470466202c06940bf8152042c09b801101a900e619d89b0805700ac05f89af135a07cc142828b134e22cc193832b007107ce05f89af135a00ac018c9b1078a18fa015c0bf135e26b401589a70dd607cc4d48165006107ce14c88b310ca131c2aa81bd029a26ac51382bd13660b9408b4031817e00ac4d38277135e26b418e81f313520a64459803110c907ce01589a704ee02fc4d789ad063a0e8c0f98542805700ac13b80bf135e26b418e8253053e0a4445989a904322484350897707960594335421982ca1b94018c1f3098900ae13b80bf135e26b418e8337005626a401885970d620862018c0bf005626a42db833704ee26bc4d6831d04ce248401889a7053e086645984b103e7158c1b781bd878a26c2018c3a300620b140de402b8b6e09dc4d6831d05320a4445989a70dd6165c0158865144e099c26089ab058614dc0f940bf935a0c7419489a7043202fc15e821b044320dc459421b80b200ac43284c10a6e1e7c14a89a88433086415e81fe843326b419489a700b20c7439788b30056219426085370491016613c82871352016445940bf935a07fc1c080bf0652269c16289210d4200fc13389770202043c4ba821900ba22ca10cc11d0136219426284f3079a04b20fec865057e08bc0fe41ff80e626b20fec7ab098107ee325866883f30ecc4d841f780c222ca0f9c22f048507c614182ab0dc9079e35b8a110e2d075e3a188b283a722cc0128047066e20ac11b8239046a08cc3c589ab1352051c3da8a22832f039c4b04185858a133a03cc6b1134e18d419b85050542065c4d4803712fe2674490818500f1074628689ae839b0a7439741cb8a9626ba0e3c2df1355071619b83a28127002404940038096154c2a784c30016000c02b419d84ee26b40a389a904f2019c4d3417d87f625fa0bdc79b02cb0ce44d84053833a114c3fa805300ba151a029c48b091212441fd842b05aa2894151807b08a61fd415e805d0896114c206886b0fb21f9c246892b096a1394029844102ca11142c884010e3500a6014843882cb10c418184e480f70b7403d4129882a0042071c0050c19027618680e30b9d01b63e28638809f04a42ac4017802e1a6200fc47b0139006600c8061003e12e42208547090e122425a8165009e137c257841b0da6127436a404f8a8e110424584530896121c24482a3144a014c20684010775007e00c80610882151c027817b090e123425a801f09be088411382eb002212bc4c5843914e204fc20d8a3b005205f4036401f8916122400c801d003e2894429843082f70064030844102e612e424584530896121c244848d003a151c16383ff081a097c1358053044203fc11380e9096a12bc179817a82e705cc00885e7117e00142fe41738806001420e86be82d70c341bb846f103609440b0c26f069905760ae86f9002205ac390415d82d61c843a6815d043a1c0a0aec74902ba1d14210874707ba05cc3898161085e0d04361417382d61c8410c874c82df06440aa81730ab505ae255874882c31b0c00281eb0e0505763a4840f09461d2a003c00700ad055e307849f0c0905460b083b88207210c37d8a050392040a0a6c2df057e045a0a4c4e10a7a0cfc17687f70fb904a60948149029a057c0ab833d11150536452833d1111052627a816d02ce1ec2094c129067a2574387888e82771274338412b891a121c110408b8116166a094c1571319032e22781c4810f26a417689b0807301843588038800b04ac0e3816f092211f40f481ab08a6073c00286a30292021c065815d0d8a202a065c12906e6032a043c12b000a05bc0f481ab039e1a8c0228411081e017404383671095021e095800502de07a40d581cf0d46011424384110022103c0a6805d114204ec21c85af096a126c0a8400583d204ac0e38a33029a05bc3518045000a017425784b50a8e05ac11284390a2a021a0b5c4870912123430d86db086a1cb2002c6a314660cdc0ea8011106e09dc0b58441095e2814002822b04d2134c1778263148e13aa0b7c1e90256071c0e58a33008a05240b784fa838f086c0e341cb825607a435141c7838e05020a6c14d0d45071e09581e908e206ac40240b98c6600840fb87d9017105be1f1816e804705dc011416f88fa18cc422802082d711f40e3412b825605bc23b821b03d207cc22484850fca07441c1840f03960e6c0e681d304c2075c146816a83af05bc2be812a82d716f40b585e883a3) (ReplayFast.packedGroup 6 0x942ca851a802726bc4d683c511660a2c17180011296009c02b84c70aaa0c0415e84c50ac606541c78013014626a40bb833906e1004e45989af135a0a2c000894b004e015c25f8567078a0b8c49d829113520ce424e83be801f003c1fd801300e9028e322858d05f60cdc0bb837080271ac4007c9ad0002252c0168071134e132c2c288b3099a293426e800f04ee09e414289a9135e02a4051858d01820b5c18e80250025003e4d689a7099622cc000894b005a02ac4d7800f063a02b44d48297015200941c340ad8b0a133425982c5045a0912051c00112960284051896112ea141431a81c51351003e2c284cd09ba02440168185001e0302055c585099a1374048831f0afe003c0c240a9812200044a5802d052e0d244d88961013202842718a6914b2161403b80c1134e0af418e803d0b01029e147858c813300044a58337069227244b04075916625fc4ce815100e9008e14d83370002252c04c8023069226c44b0812710a2287426286e50a9622ca04cc9ad0156024404c89a90002252c01683370962015c27684c114d226c40538975024a041c0c78077071e0af40ca40a7866e26a404c80910002252c016805705c212fc29e8263001e029c4b083450fda20ac1f881e2814f12c4052ca1d013b1f744d84099935209fc0e58146804709dc4d8809900ce008a04cc277046a163404e8a27071e0e544d683370002252c171809912c205c417f83c9012625dc490810d0d79026613b800106920264366803d04b9027613b858d066e0b2c4d6892101220b8c049896100ce0262049c0690002252c05081270099008e45982770b1a0cdc000894b004e25d401182bd059626b404c89210122258408380ad00ed008e374858d144e219c4d6840f0045016609289b0804b0164012405b857a0b0412e804312410166119829104d9011e14b8064804b00944d383c3135a14344598039135600fe14a858c80732194290814c804b00044a5802512c2269c4d7831f00721962012c089134e26b41e1882b116621942638555029a26ac281840b08121e8a000c9ad106e22cc000803f134d00260a489b0800301640128001008e0024109832b073e248402d89a9135a26c41eb809104ea284c4ba81dd12c1016e000800907520cac119829110c100264d68009135201644d7802504fe024c2a984c300b626ac04e89210dca088204ec2cb04cd024e00489a900b226bc13f8001078620dc459809d12421b94262856302ee05941b8405b80b226bc13f8a4d02f5002602381d7135a0024490809304660164012800100b60af416089ab144e0a44105886f04da06e41a7405b80b226bc14586e5098e1554046800107860294180400980b226bc012826705960af44d689ab05be029c4598097051602742a985510986144c02b805b0012036c15440a785261cba049c059135e027c05380a912c225d4091809312420a4401c80df09d2155404e80ab80ce22ca04ec025135a099c02c89af00020f0c04b828b0055024e14880a712c202a44ba8123013e01644d7803901be2874262872f11661b9414589ac80b30094000882b00b2024c04e80cf134e0ca4119886f10c202ac1d4842905b627741ef87f0819f26b441b88b3007f00fc052c2e31361027614a80588127000401282670752290c4158a1080b3000441b88b3078626a402c89ad028e0b8404b803f134e0ca404982bd0602154c261895b02f9024e01f89a7012e009400083c30d7a218449082350dca26ac26382c112e101664d489ad106e22cc1708093007f009400083c3019e2194290811680570af416581c706010096012892102221e24000402580021e2441b88b3004a00fc4d3804702020004085897500b2258405384b70a8a219c4d681d3013200ac15e82c106f226ac15c8a27013a1d3c50380d2813326b4459828b028e0d244d74059814a048c459808d009601a44d6809909c2016406f82e105be0cdc4d489ab0522163204cc9ad1166009404684c9097e1bf403b86e513560af413b828b028e08d44d783790b190166091851a807f040411084cb135900ae372808d01f500064d8802b000225840538059134e011c41584b70a8a034c41486a2800326b404c89af00b2269c01f80d5000222ca06ac099135e0cec06c89ad078a01644d3803f05260d54335400184ee000405fc2911351000604b81270002052409c40038136000a02cc099135e26b44d883c505c601644bb8837116621941c984c702021554067811680b301644d640ad8d760da204cc9ad0132088405689a712ee026c01f827710ca131c2aa80bf019e26c41e487a6819f0af41628267124102fe05689a710ca13142798977013604042658921021e25d408e812d079226c2056c29b007d02664d6803f00b2024e14d89a680b3088409a81010222016201fc02b0126269c056872f116600fc4bb8387066e26b443284bf0a7a13841d189a9069225841b48975021604d2043c4bf0a7a021c0f2403f817e00fc067801101321672067c03f0056034201fc0ad0e5e22cc04989a7020226b401f80598996248201fc059020200fc087897500d604743228061013622cc0258865097e1314279812d05ea146a05fc0ad0126269c02c89ac815b26bc01583670d3e26bc01580dc812702b4015809301ba26ba056c09300560e1a049c093039a07fc45989ad015a))) (q (q (ReplayFast.packedGroup 6 0x1cbc3674037834a1462019c61d0066187c24e846b0c4100ce251861c8063191424e80230c91003e2e48159082a00c42e28041006616f42e4800f0b8216ec17c82610412195c2df4033808221242be85cc801f17240ac80410b9212ac00785b880631724251840f0b9500b60f5816e803b0c3c00e400d8162003200ec01d009100ae0e48082804f06440a28175038100964aa848312ad008e10f846b0281005600286e0802717dc25185f908d62692007c37b06ea1122006c1df01d1002e036840504c20ed2004c2f701dd001e148882080070a2c4c74001800e00240008291134d000600689af000e09dc000894b001622cc013800313560c7c0fe89ac801b001c14a8008800f26b400189ab000e269c117800b1166025c14382bf0f71001e0048233000e0cdc13640078002252c00588b30012000c4d589ad001a001c1a489b112c2028409386f6800f001c4d6800b116626bc1458030801b001c4d6800b1166057414589af071611ac1c380030d8e07e2003c00d0006001c1fb8a16800f00341d4800712ee20ac02182d3022620ac3d9807c801b26b400489b30466000c4d5800104da1abc37f84490a3e016c0bb8179020a1da2005c009127e002414c80011296269c00189ab135a0afc28689af063e0a14005873b006e0b5a005c9a7000626ac4d6850d135e0a1400082bf127a14fc0de873c801306740048101001e24844d6800b012e0032005c0031356002c4d4879b0406131c0048101001e2484000894b0e66003652a88b28013001c4bb8135135a002c00489a9000626ac000894b10560f0c00680131242003c04882c11336041c13b897500f200f2009c6b703ce0b440a9400d935a000c4d589a905ce22cc0a380148017001c4bb800b026a00340058337001220ac07580cb0025005600189ab0002252c01380970072015c4d384c70aaa0c0415e82c10d7a2482009c0010fb626bc00389770006252c09980eb0c6a085c2c7889912ea223435a835f107203c43c3400d80160cdc00389770012000c4d580011296039c31a8015016602c409a8975039e26c41ce805d0722051c31e85a306fa17ba005c3370012000c4d580011296040400588b3004e008c31a8975136226b40a381250722025c2f2400b866e0224004c9a912c2003400580090002252c4b08003135626a4003897700261e6c01284e30a2629a4153838f13620e444ba802b02020434490802d00ee023c4ce402b84ee017c07c402593522584000894b01420272009c001129602840528542801725844d48003135600044a588b3004e004c0a3800b0f35004e4b089a9001b0cfc4d8400992c200244d6400b8a86080c50e84c7010a2142004c2bd000626ac003897705820afc49089a700861af43ef810112ea048c000894b0142000c4d5800909c6297c07a839113610026000894b014202744d44007936204844d6802501360f244908013134e001c15e86bd020204b4278800d135a00944908013134e001c15e86bd008602040048003135620ac11981bb00b5001e01289210012002c0258006801726c44d683c90136000c4d582e9024201bc005830509de03ca006c009004a24844d4800d006e051a006c003135608c42618a4d135a026c000894b0de6003439988b2802700240128921136226b41e48003135600e40034009936226b41e4809b000626ac1748001129609dc00489a90026269c019822f057e00e418088b30aa60a5c25987af135d004e05f800984ee009449089b1135a0f2404d8121000626ac1188013134e0a6c4d783390de6150c52684f30aa600242c14013800626ac11889b1135a0f2404d82e9057e00e418088b30aa6003452686f2801b26c419c81d08013040401586bc800f00dc4594003800e25dc00180251241000e00182cf059a20ac24a4003800e25dc4d6809b0012269c4d8812107920034096812f02021adc459828700060ec2006c009134e13c42618865116614340094007802626b4006803f0012269c00388b310ca130c04b804b001a011c4b0863512ea01ac02c82e114b9011e00680230012269c00388b310ca12fc270809c804700044a5809f0142065a006c009134e003425f8865000e22ca006c3370012269c009853d09c20e8c4d480991361001e0308009134e008c19b8007135226b40078091058a0e8c1708279020229342a9800d0269001e00380470025001e011833700e201a40098001129622cc0468007069226c44b080a1024e013417889b2800f22cc19b8009134e00044d4871f010e001a011c0011296008c4ba8107001d008e009863512c226c4000894b014200244d389ad004600fe01f89a8804709e417087dd067e13a410181e48013004c000894b00ea248401180a7135226b40078091020e25d42a588b3028e001c25f86350012258203ac0130536010c165807f088e08d441581bb04b9018652a8920802701844908a5513620a8c4d688b3012e004a030c061004a25da030c9af0002252c4d6800f0202041c4ba807512c226c404882e30676024a01ec9af0002252c0308015007a039c4d386cf123901d609a80af07560f42012c001129604240074013935e26ac000894b1166009c02589ad05160f141718057097e1314263853d0a66158c2aa8301057a004c4d3831f0db20dbc4d48337056a289c28184190dba0ffc4d98443077a) (ReplayFast.packedGroup 6 0x4a00ac1990d690016007801d002600140f781430252005a002c00501c6128c00a40058046001400d801f0e1a00f400483830069007e0148026803700140118021000a006c0b9800907061274254801e804312ac24e8700803b07d400e401b805a008424b801b134900b613b802980220084002849d007900860028020804f06bc00e80128043008c307401f80461c2a00ec01d000a006c0f4840f003e05cc24381eb0c0e182c01087e5089218043018261051a1e742ff4021800a02d200fc1e90036283c0f58005070602d200dc1eb000a183c0f58005003500760f580e280330dfc004401780461282006c0130a1e00ca005c00d00161e3421583f3030d002e005849110e6005c20b400b892221cc229814f00a6122c00b800d001611f4002830d066e0ffc03184b900320ae411d885b08c60d5a00cc005097207540f084330882006408d82ad01c204fc2574019800a12e426f84b503c210cc03781d5084a1b44050820d044e00a45388a7705d2150200bc30d06ee005c12882550032164c207817f03c228da00cc01706ee064a00bc377001a13f436784910b26005c3c6400d88b606ac0db800d029e006440d8377019a1b3a00cc2d9001a10ac3e6801903461ce200cc00d08b6053c3e681b70356002c18680cd0d9e0ccc3cc821d02b500360db84570319002e00e800d036e109c005801909121a94066401d80320034213845b0f250066006801908b6053a00cc00d036e06d422d8019017200741258180803b003422d81b5036e006437f81b3004203b400e801f03360ddc39c8189082d007e00681b70912063200cc427061a035c4a0401788c61132006c48907c21e32005c00b09120c343c581ab012a03140d0400b80461bfc10088990e510026207800d0032002c0078003066e163c20a80dd001201cc30280170cf90026001800f001600640068415066e037400484a900e61a2400bc155137d00262c784150c0e002c00680030b1e12a432287070e0a002442b400d802e0034159841500060cdc1d780490622007c0184017801a163c001833701d61ac420783f7000e005c352400d801a00b400683fb082a11ac0208031040a067c00c8003066e0ecc0058043005d007e2078036801b01041028003066e003400f8803004e103c20a8031006f09c40a54027882a1cba00fc3350662124c00f400d80821ac4007848100060cdc2c78415001a013c2078820801b203c463800d00a1007e22c83fc80330dd4020400b8082081400981630015005e28b8433067a134a005c415004e006400f8017001e000c19b8041040a163c06e800b081e00dc4a385e3080a05544c24037828a16644a7815f1299002e00183370082081451d840f04e200ec00783fb0015009e20a8027005a093400b83fb00060cdc06e800f006211ac01b80c702ce0152005c0dd006215bc443800b11dd00de19b83b311ed00b620a803a804f10b40138a550315009e126801700060cdc20a80dd08d6003c001833707661e0a00cc0170031007e00b8041040a034400cc003066e007c20a80dc802f01041028019004e005c0d480450f01009e1d682570669007e3e08415009900663e084550e55000e007840f082a006402082050b1e00dc01f80bb000600ec1fd86cf080a01b42f18155018d000e00180bb003e207410986ce803f007c0208003040a163c202806d0bc60364237804114aa07a40aa84670882294c0ec83190162148c22f857307b6101c1f8825f008d007e2378041040a07a42c7804b080a004c4e88155034a119c00f8575097a076a00fc041040a11bc02584050b1e000c52a801313a2055403680270856113429788190a0e047c00f40278082000c05d82050b1e009c202859900262744016852e804f1b3c3de87228007060c020820503d2163c01387ed00ae01640198a53017611bc02d859900da000c009405b8632014436740598162039202bc7a50429009e2378041040a07a4025859900da004c00180330ee211bc2468215089a117c18a80b6800705142ab81a70a5e06440018026807f00dc01f835508de010409e834c807f0064020820500ae019401f4057900609ba01fc03708de010402b834b084a00fc52980b10b11015e01b846f04de0c5c1a84037808208140f4858f0cda004c301846702aa00dc336858f0082180c0aa80190b42081400980bb017a1964032805704e220840df4057803e0572028c3f110210126033872f06690066207801900921a240d6858f00a1012600c840f0cd900662c7841500b6012403d842b0032019441e80588093016c024858f00ad016e20a83ff00820814237816b00ba016c3fd816080b7208c237805f06a2163c3f6805b0229017e113804080bb1054020822707fe010423784550f820c5418c845d08b205ac102805d020615ec40983fd0232209407f405d8b1e0c5418c8823095a016e52a805980b2055405a405980620ffc00f865b018d015e3388603005a175a00cc58f0912122c00c82b900ca07ec26f404d80ca145a025c30d06a1012602082050025010602081290025010e0218289050a23d2021c9f9051623a2020c0410086163c30540438082283c2c783d2808301040214047873209ec14482831369010e2bb8a0f0d1615dc24e86888083003c0aa81eb000100fe3b580c902da059c4a1403d8c1607b431840398d62)) (q (ReplayFast.packedGroup 4 0x8c00c801300120d6400383230abe147400682170002022c0e18156800f05a40108337002a001400c800301a200440048359003601944428007002e009200ec16900420cdc00a80050032000c06880110cbe009c00d8065003a22144a98007800e254400f8954804f000c011876e804305a420a8023004204ec33a402182d200540018023003200241bd80f702d2002400a80050032000c0688359004a006400a800301a200140088065110a007c00b820b12a1004620781688017006400a80030022002a00cc16908d608a40988807045204c40614013802a004a00bc8850042254a00ac12902d1002e2548016800705a4004848300060064107400382d200241c08065000a120c2078015000609cc005401582d20ebc004838107ee1254241800500ca12e2005c0150016235401089d6801700a400f88d6800705a42378377081e000c367820b0af1000e013841508de0ddc001800b061a15e409585650056117a013c3770006081c005c16906ee000c00587cd08d61cda005c16906ee105401c88690016096c12883fb0876211a00ac9db11b6009c4f040118022006c0b44011805a00443f4801508d606c2016c01902d100a613c8030804f09f40184021850200c200fc28700610076130803080070cdc001401b8706002200bc65d0b4a) (ReplayFast.packedGroup 1 0x8c25081690012120c00c801500060004005852e8003003c0b48021003a0c2400a80050022)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16304 : (runProg 6 (evenMask 217) (s16304,get4 s16304 0) p16304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h87 h94 h95 h104 h111 h114 h116 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u88 := (R u95 (R u87 (R u71 Z1163 71) 87) 95)
  have u85 := (R u95 (R u87 (R u71 Z1169 71) 87) 95)
  have u83 := (R u95 (R u87 (R u71 Z1172 71) 87) 95)
  have u119 := (R u95 (R u87 (R u71 Z1175 71) 87) 95)
  have u31 := (R u95 Z1553 95)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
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
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s16304 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6256,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1424,Z2632,(R (R Z4803 u12 12) u76 76)⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z6735 u83 83),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,Z1825,(R u116 Z3106 116),(R (R (R Z4886 u12 12) u76 76) u120 120)⟩,⟨⟨Z652,(R Z6889 u85 85),Z652,Z652⟩,Z2052,Z3503,Z5442⟩,⟨⟨Z1079,(R Z7494 u83 83),Z1079,Z1079⟩,Z2282,Z3830,Z5800⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6364,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u95 (R Z1602 u79 79) 95),(R (R Z2767 u85 85) u119 119),(R (R Z4825 u12 12) u76 76)⟩,⟨⟨(R u1 Z389 1),Z6796,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u116 Z1864 116),(R u64 (R u62 Z3268 62) 64),Z5047⟩,⟨⟨(R u7 Z714 7),(R Z6961 u83 83),(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z2157 u46 46) u58 58),Z3575,Z5589⟩,⟨⟨(R Z1206 u23 23),(R (R Z7582 u83 83) u88 88),(R Z1206 u23 23),(R Z1206 u23 23)⟩,(R u126 Z2380 126),(R (R Z4742 u12 12) u76 76),Z5868⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6484 u85 85) u111 111),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1723,(R Z2849 u23 23),(R (R Z4844 u12 12) u76 76)⟩,⟨⟨(R Z462 u12 12),(R (R Z6818 u85 85) u88 88),(R Z462 u12 12),(R Z462 u12 12)⟩,Z1928,Z3352,(R Z5125 u84 84)⟩,⟨⟨(R (R Z859 u83 83) u85 85),(R Z7069 u83 83),(R (R Z859 u83 83) u85 85),(R (R Z859 u83 83) u85 85)⟩,Z2210,Z3645,Z5665⟩,⟨⟨(R (R Z1310 u30 30) u58 58),(R (R Z7627 u83 83) u111 111),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2423,(R (R (R Z4759 u12 12) u76 76) u84 84),Z6004⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z6652 u119 119),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,Z1773,(R u57 Z3030 57),(R (R Z4864 u12 12) u76 76)⟩,⟨⟨Z519,Z6856,Z519,Z519⟩,(R u7 Z1984 7),Z3422,Z5246⟩,⟨⟨Z972,(R Z7217 u83 83),Z972,Z972⟩,Z2247,Z3719,(R Z5706 u120 120)⟩,⟨⟨(R u95 Z1373 95),(R Z7749 u104 104),(R u95 Z1373 95),(R u95 Z1373 95)⟩,(R u121 (R u114 Z2538 114) 121),(R (R Z4783 u12 12) u76 76),(R Z6120 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z6284 u111 111),(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1444 u76 76) u84 84),(R u116 Z2642 116),(R (R Z4809 u12 12) u76 76)⟩,⟨⟨(R u7 Z315 7),Z6750,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1833,(R u126 (R u121 Z3155 121) 126),(R (R (R Z4895 u12 12) u76 76) u120 120)⟩,⟨⟨Z663,(R Z6896 u104 104),Z663,Z663⟩,(R u57 Z2086 57),Z3517,(R Z5491 u120 120)⟩,⟨⟨(R (R (R Z1126 u85 85) u88 88) u94 94),(R Z7508 u85 85),(R (R (R Z1126 u85 85) u88 88) u94 94),(R (R (R Z1126 u85 85) u88 88) u94 94)⟩,(R Z2292 u76 76),Z3866,Z5828⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z6408 u83 83) u88 88),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z1658 u88 88) u94 94) u128 128),(R u126 (R u114 Z2815 114) 126),(R (R Z4829 u12 12) u76 76)⟩,⟨⟨(R u65 Z418 65),(R Z6801 u104 104),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1894,(R u64 (R u62 Z3278 62) 64),(R Z5062 u84 84)⟩,⟨⟨Z774,(R (R Z6977 u85 85) u104 104),Z774,Z774⟩,Z2177,Z3589,Z5637⟩,⟨⟨(R u57 Z1248 57),(R Z7590 u83 83),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u126 Z2388 126),(R (R Z4747 u12 12) u76 76),(R Z5872 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6508 u88 88),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1738 u50 50),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4848 u12 12) u76 76)⟩,⟨⟨Z485,(R Z6831 u88 88),Z485,Z485⟩,Z1956,Z3372,(R (R Z5169 u84 84) u120 120)⟩,⟨⟨(R u114 Z899 114),(R (R Z7096 u83 83) u88 88),(R u114 Z899 114),(R u114 Z899 114)⟩,Z2224,Z3653,(R Z5677 u120 120)⟩,⟨⟨Z1322,(R Z7693 u88 88),Z1322,Z1322⟩,Z2463,(R (R (R (R Z4765 u12 12) u76 76) u84 84) u120 120),(R Z6020 u111 111)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z6680 u104 104) u111 111),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1793,(R u57 Z3034 57),(R (R Z4868 u12 12) u76 76)⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z6860 u111 111),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,(R u7 Z1992 7),Z3430,(R Z5304 u120 120)⟩,⟨⟨Z978,(R Z7267 u104 104),Z978,Z978⟩,Z2254,Z3756,(R Z5750 u120 120)⟩,⟨⟨Z1394,(R Z7759 u104 104),Z1394,Z1394⟩,(R u121 Z2548 121),(R (R Z4788 u12 12) u76 76),Z6172⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6304 u85 85),(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R (R Z1470 u30 30) u31 31) u61 61),(R u116 (R u114 Z2695 114) 116),(R (R Z4814 u12 12) u76 76)⟩,⟨⟨(R u7 Z338 7),Z6756,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u116 Z1847 116),(R u126 Z3198 126),(R (R Z4900 u12 12) u76 76)⟩,⟨⟨Z689,Z6909,Z689,Z689⟩,(R u121 Z2117 121),Z3546,Z5520⟩,⟨⟨Z1195,(R Z7518 u88 88),Z1195,Z1195⟩,Z2310,(R (R (R Z3979 u12 12) u76 76) u84 84),Z5834⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6428 u83 83),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u1 Z1672 1),Z2827,(R (R (R Z4835 u12 12) u76 76) u120 120)⟩,⟨⟨(R u65 Z427 65),(R (R Z6807 u83 83) u88 88),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1914,Z3319,(R (R Z5070 u84 84) u120 120)⟩,⟨⟨Z800,Z6995,Z800,Z800⟩,(R Z2186 u122 122),Z3613,Z5648⟩,⟨⟨(R u121 Z1271 121),(R (R Z7594 u83 83) u111 111),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u126 Z2394 126),(R (R (R Z4751 u12 12) u76 76) u84 84),Z5968⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z6532 u88 88) u119 119),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u114 Z1746 114),(R u121 Z2957 121),(R (R Z4855 u12 12) u76 76)⟩,⟨⟨(R Z489 u76 76),(R Z6835 u88 88),(R Z489 u76 76),(R Z489 u76 76)⟩,Z1968,Z3382,(R Z5186 u84 84)⟩,⟨⟨(R u114 Z910 114),Z7129,(R u114 Z910 114),(R u114 Z910 114)⟩,(R Z2238 u111 111),Z3690,Z5691⟩,⟨⟨(R (R Z1339 u94 94) u122 122),(R Z7708 u88 88),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R Z4769 u12 12) u76 76),Z6048⟩⟩,⟨⟨⟨Z247,Z6717,Z247,Z247⟩,(R Z1815 u67 67),(R u121 Z3048 121),(R (R (R Z4873 u12 12) u76 76) u120 120)⟩,⟨⟨Z609,(R Z6869 u104 104),Z609,Z609⟩,(R u7 Z1997 7),Z3471,Z5309⟩,⟨⟨Z987,Z7293,Z987,Z987⟩,(R Z2267 u12 12),Z3787,Z5772⟩,⟨⟨Z1405,(R Z7798 u104 104),Z1405,Z1405⟩,(R u116 (R u114 Z2589 114) 116),(R (R Z4792 u12 12) u76 76),Z6212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6348 u119 119),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u95 Z1583 95),Z2719,(R (R Z4821 u12 12) u76 76)⟩,⟨⟨(R u7 Z342 7),(R Z6763 u119 119),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u116 Z1854 116),(R (R (R Z3258 u111 111) u119 119) u128 128),(R Z4904 u84 84)⟩,⟨⟨(R Z702 u94 94),(R Z6919 u83 83),(R Z702 u94 94),(R Z702 u94 94)⟩,(R u121 Z2125 121),Z3563,(R Z5578 u120 120)⟩,⟨⟨Z1200,(R (R (R Z7567 u83 83) u85 85) u88 88),Z1200,Z1200⟩,(R Z2344 u111 111),(R (R Z4734 u12 12) u76 76),Z5852⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6452 u85 85) u88 88),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z1695 65),Z2837,(R (R Z4839 u12 12) u76 76)⟩,⟨⟨Z436,(R Z6812 u83 83),Z436,Z436⟩,(R Z1922 u69 69),Z3326,(R Z5110 u84 84)⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R Z7017 u104 104),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,Z2194,Z3635,Z5652⟩,⟨⟨(R u121 Z1279 121),(R Z7608 u83 83),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2413,(R (R (R Z4755 u12 12) u76 76) u84 84),(R Z5984 u85 85)⟩⟩,⟨⟨⟨Z164,(R Z6568 u119 119),Z164,Z164⟩,(R u114 Z1757 114),(R u121 Z2961 121),(R (R Z4859 u12 12) u76 76)⟩,⟨⟨Z493,Z6842,Z493,Z493⟩,(R Z1973 u104 104),Z3390,(R (R Z5191 u84 84) u120 120)⟩,⟨⟨(R Z940 u23 23),(R Z7176 u85 85),(R Z940 u23 23),(R Z940 u23 23)⟩,Z2242,Z3710,(R Z5702 u120 120)⟩,⟨⟨(R Z1362 u31 31),Z7742,(R Z1362 u31 31),(R Z1362 u31 31)⟩,(R (R Z2506 u104 104) u128 128),(R (R Z4779 u12 12) u76 76),(R Z6100 u119 119)⟩⟩,⟨⟨⟨Z270,Z6724,Z270,Z270⟩,Z1819,(R u121 Z3058 121),(R (R Z4881 u12 12) u76 76)⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z6884,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,Z2042,Z3496,Z5354⟩,⟨⟨(R Z1044 u23 23),(R Z7479 u104 104),(R Z1044 u23 23),(R Z1044 u23 23)⟩,Z2273,Z3818,Z5782⟩,⟨⟨(R Z1415 u12 12),(R (R Z7809 u104 104) u111 111),(R Z1415 u12 12),(R Z1415 u12 12)⟩,(R u116 (R u114 Z2599 114) 116),(R (R Z4797 u12 12) u76 76),Z6240⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6268,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1427,(R Z2634 u52 52),(R (R Z4804 u12 12) u76 76)⟩,⟨⟨(R Z298 u69 69),(R Z6737 u88 88),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1827,(R u116 Z3117 116),(R (R Z4887 u12 12) u76 76)⟩,⟨⟨Z653,(R Z6890 u88 88),Z653,Z653⟩,Z2053,Z3505,Z5445⟩,⟨⟨Z1082,(R Z7495 u83 83),Z1082,Z1082⟩,Z2285,Z3840,Z5801⟩⟩,⟨⟨⟨Z35,Z6372,Z35,Z35⟩,Z1606,(R u126 (R u114 Z2803 114) 126),(R (R Z4826 u12 12) u76 76)⟩,⟨⟨(R u1 Z392 1),Z6798,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1871,(R u64 (R u62 Z3275 62) 64),(R Z5051 u120 120)⟩,⟨⟨(R u7 Z716 7),(R Z6963 u83 83),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z2159 u46 46) u58 58),Z3577,Z5628⟩,⟨⟨(R Z1207 u23 23),(R (R Z7584 u83 83) u88 88),(R Z1207 u23 23),(R Z1207 u23 23)⟩,(R u126 Z2382 126),(R (R Z4743 u12 12) u76 76),(R Z5869 u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6492 u85 85) u119 119),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1734,(R Z2851 u23 23),(R (R Z4845 u12 12) u76 76)⟩,⟨⟨Z472,(R Z6819 u85 85),Z472,Z472⟩,Z1931,Z3353,(R Z5129 u84 84)⟩,⟨⟨Z864,(R Z7082 u83 83),Z864,Z864⟩,Z2217,Z3647,Z5673⟩,⟨⟨(R (R Z1311 u30 30) u58 58),(R (R Z7633 u85 85) u88 88),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2454,(R (R (R Z4761 u12 12) u76 76) u84 84),Z6008⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z6656 u104 104),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,Z1787,(R u57 Z3031 57),(R (R (R Z4865 u12 12) u76 76) u120 120)⟩,⟨⟨Z535,Z6857,Z535,Z535⟩,(R u7 Z1986 7),Z3424,Z5266⟩,⟨⟨Z973,(R Z7256 u119 119),Z973,Z973⟩,Z2248,Z3729,Z5730⟩,⟨⟨(R u95 Z1379 95),Z7750,(R u95 Z1379 95),(R u95 Z1379 95)⟩,(R u121 (R u114 Z2541 114) 121),(R (R Z4784 u12 12) u76 76),(R Z6124 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z6292 u119 119),(R u1 Z13 1),(R u1 Z13 1)⟩,(R (R Z1445 u76 76) u84 84),(R u116 Z2647 116),(R (R (R Z4810 u12 12) u76 76) u120 120)⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z6751 u83 83),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,Z1836,(R u126 (R u121 Z3156 121) 126),(R (R Z4897 u12 12) u76 76)⟩,⟨⟨Z679,Z6897,Z679,Z679⟩,(R u57 Z2095 57),Z3519,Z5493⟩,⟨⟨(R (R Z1128 u88 88) u94 94),(R Z7512 u88 88),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,(R Z2293 u76 76),Z3868,(R Z5829 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6412 u83 83),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1659,(R u126 (R u114 Z2816 114) 126),(R (R Z4831 u12 12) u76 76)⟩,⟨⟨(R u65 Z421 65),Z6802,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1895,(R u64 (R u62 Z3279 62) 64),(R Z5063 u84 84)⟩,⟨⟨(R Z779 u12 12),(R Z6978 u85 85),(R Z779 u12 12),(R Z779 u12 12)⟩,Z2180,Z3591,Z5643⟩,⟨⟨(R u121 Z1265 121),(R Z7591 u83 83),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u126 Z2390 126),(R (R (R Z4748 u12 12) u76 76) u120 120),Z5956⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z6512 u88 88),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1740,(R u121 Z2954 121),(R (R Z4850 u12 12) u76 76)⟩,⟨⟨Z486,(R Z6832 u88 88),Z486,Z486⟩,Z1957,Z3373,(R Z5171 u84 84)⟩,⟨⟨Z907,(R Z7097 u83 83),Z907,Z907⟩,Z2230,Z3663,Z5678⟩,⟨⟨Z1328,(R (R Z7696 u88 88) u119 119),Z1328,Z1328⟩,Z2472,(R (R (R Z4766 u12 12) u76 76) u84 84),(R Z6028 u119 119)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z6688 u104 104) u119 119),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1805,(R u121 Z3045 121),(R (R Z4869 u12 12) u76 76)⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R Z6862 u119 119),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,(R u7 Z1993 7),Z3443,Z5306⟩,⟨⟨Z981,(R Z7273 u104 104),Z981,Z981⟩,Z2256,Z3757,Z5752⟩,⟨⟨Z1396,(R Z7763 u111 111),Z1396,Z1396⟩,(R u121 Z2550 121),(R (R Z4789 u12 12) u76 76),Z6176⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6324,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u95 Z1485 95),(R u116 Z2700 116),(R (R Z4815 u12 12) u76 76)⟩,⟨⟨(R u7 Z339 7),Z6757,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1848,(R u126 Z3207 126),(R (R (R Z4901 u12 12) u76 76) u120 120)⟩,⟨⟨Z693,Z6911,Z693,Z693⟩,(R u121 Z2119 121),Z3547,Z5523⟩,⟨⟨Z1197,Z7548,Z1197,Z1197⟩,(R (R Z2316 u46 46) u61 61),(R Z4171 u84 84),(R Z5836 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6432 u83 83) u104 104),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u65 Z1689 65),Z2828,(R (R Z4836 u12 12) u76 76)⟩,⟨⟨(R u65 Z428 65),(R Z6808 u83 83),(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1919 u69 69) u103 103),Z3320,(R Z5071 u84 84)⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R Z6996 u104 104),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,(R Z2187 u122 122),Z3620,Z5649⟩,⟨⟨(R u121 Z1274 121),(R (R Z7596 u83 83) u119 119),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2402,(R (R (R Z4752 u12 12) u76 76) u84 84),Z5972⟩⟩,⟨⟨⟨Z141,(R Z6552 u104 104),Z141,Z141⟩,Z1749,(R u121 Z2958 121),(R (R (R Z4856 u12 12) u76 76) u120 120)⟩,⟨⟨(R Z490 u76 76),(R (R Z6838 u88 88) u119 119),(R Z490 u76 76),(R Z490 u76 76)⟩,Z1969,Z3384,(R (R Z5187 u84 84) u120 120)⟩,⟨⟨(R Z911 u84 84),Z7130,(R Z911 u84 84),(R Z911 u84 84)⟩,Z2239,Z3691,Z5698⟩,⟨⟨(R (R Z1340 u94 94) u122 122),(R Z7714 u88 88),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R (R Z2503 u111 111) u128 128),(R (R Z4772 u12 12) u76 76),(R Z6052 u83 83)⟩⟩,⟨⟨⟨Z267,(R Z6719 u85 85),Z267,Z267⟩,(R (R Z1816 u67 67) u103 103),(R u121 Z3055 121),(R (R Z4874 u12 12) u76 76)⟩,⟨⟨Z615,(R Z6874 u104 104),Z615,Z615⟩,Z2036,Z3472,(R Z5310 u120 120)⟩,⟨⟨(R Z992 u52 52),(R Z7294 u83 83),(R Z992 u52 52),(R Z992 u52 52)⟩,Z2269,Z3789,Z5773⟩,⟨⟨Z1407,Z7799,Z1407,Z1407⟩,(R u116 (R u114 Z2590 114) 116),(R (R Z4794 u12 12) u76 76),(R Z6224 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6352 u83 83),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u95 (R u87 Z1584 87) 95),Z2735,(R (R Z4822 u12 12) u76 76)⟩,⟨⟨(R u7 Z343 7),(R Z6793 u83 83),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u116 Z1858 116),(R u64 (R u62 Z3265 62) 64),(R Z4917 u84 84)⟩,⟨⟨(R Z703 u94 94),Z6932,(R Z703 u94 94),(R Z703 u94 94)⟩,Z2131,Z3568,Z5580⟩,⟨⟨Z1201,(R (R Z7568 u83 83) u85 85),Z1201,Z1201⟩,Z2346,(R (R Z4736 u12 12) u76 76),(R Z5863 u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6468 u85 85),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z1698 65),Z2839,(R (R Z4840 u12 12) u76 76)⟩,⟨⟨Z440,(R (R Z6813 u83 83) u104 104),Z440,Z440⟩,(R (R Z1923 u69 69) u103 103),Z3328,(R Z5111 u84 84)⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z7054,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,Z2196,Z3641,Z5653⟩,⟨⟨(R u121 Z1280 121),(R (R Z7613 u83 83) u104 104),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2417,(R (R (R Z4756 u12 12) u76 76) u84 84),(R Z5988 u88 88)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z6632,(R Z166 u12 12),(R Z166 u12 12)⟩,(R u114 Z1758 114),(R u121 Z2962 121),(R (R Z4860 u12 12) u76 76)⟩,⟨⟨Z512,(R Z6843 u104 104),Z512,Z512⟩,(R Z1974 u104 104),Z3413,Z5242⟩,⟨⟨(R Z942 u23 23),(R Z7202 u83 83),(R Z942 u23 23),(R Z942 u23 23)⟩,Z2243,Z3712,Z5703⟩,⟨⟨(R Z1363 u31 31),(R Z7743 u104 104),(R Z1363 u31 31),(R Z1363 u31 31)⟩,Z2507,(R (R Z4780 u12 12) u76 76),Z6104⟩⟩,⟨⟨⟨Z293,Z6725,Z293,Z293⟩,Z1820,(R u121 Z3059 121),(R (R Z4882 u12 12) u76 76)⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z6885,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,Z2044,Z3498,(R Z5412 u120 120)⟩,⟨⟨(R Z1046 u23 23),(R (R Z7489 u83 83) u85 85),(R Z1046 u23 23),(R Z1046 u23 23)⟩,Z2274,Z3823,(R Z5783 u120 120)⟩,⟨⟨Z1416,(R Z7823 u104 104),Z1416,Z1416⟩,(R u116 (R u114 Z2602 114) 116),(R (R Z4798 u12 12) u76 76),(R Z6244 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6272,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1433,(R Z2635 u52 52),(R (R Z4806 u12 12) u76 76)⟩,⟨⟨(R u7 Z304 7),Z6738,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1829,(R (R Z3120 u122 122) u128 128),(R (R Z4888 u12 12) u76 76)⟩,⟨⟨Z654,Z6893,Z654,Z654⟩,Z2054,Z3506,(R Z5461 u120 120)⟩,⟨⟨Z1088,(R Z7497 u83 83),Z1088,Z1088⟩,Z2289,Z3854,(R Z5808 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6400 u119 119),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1623,(R u126 Z2806 126),(R (R Z4827 u12 12) u76 76)⟩,⟨⟨(R u1 Z398 1),Z6799,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1879,(R u64 (R u62 Z3276 62) 64),Z5053⟩,⟨⟨(R u7 Z720 7),(R (R Z6966 u83 83) u104 104),(R u7 Z720 7),(R u7 Z720 7)⟩,Z2166,Z3579,(R Z5635 u120 120)⟩,⟨⟨(R u57 Z1239 57),(R (R (R Z7587 u83 83) u88 88) u119 119),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 Z2384 126),(R (R Z4744 u12 12) u76 76),(R Z5870 u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6496 u88 88),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1735 u50 50),Z2888,(R (R (R Z4846 u12 12) u76 76) u120 120)⟩,⟨⟨Z476,(R Z6821 u85 85),Z476,Z476⟩,Z1937,Z3355,(R Z5167 u84 84)⟩,⟨⟨Z875,(R Z7084 u88 88),Z875,Z875⟩,Z2219,Z3649,Z5675⟩,⟨⟨Z1316,(R (R Z7639 u85 85) u88 88),Z1316,Z1316⟩,Z2459,(R (R (R Z4763 u12 12) u76 76) u84 84),(R Z6012 u104 104)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R Z6664 u111 111),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,Z1788,(R u57 Z3032 57),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z6858 u104 104),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,(R u7 Z1987 7),Z3425,Z5288⟩,⟨⟨Z975,Z7265,Z975,Z975⟩,Z2250,Z3737,Z5736⟩,⟨⟨(R u95 Z1386 95),(R Z7753 u119 119),(R u95 Z1386 95),(R u95 Z1386 95)⟩,(R u121 (R u114 Z2542 114) 121),(R (R Z4786 u12 12) u76 76),Z6148⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z6296,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1446 u76 76) u84 84),(R (R Z2665 u83 83) u119 119),(R (R Z4811 u12 12) u76 76)⟩,⟨⟨(R u7 Z335 7),(R Z6752 u85 85),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1839 u52 52),(R u126 (R u121 Z3157 121) 126),(R (R (R Z4898 u12 12) u76 76) u120 120)⟩,⟨⟨Z680,(R Z6898 u111 111),Z680,Z680⟩,(R u121 Z2112 121),Z3525,(R Z5507 u120 120)⟩,⟨⟨Z1193,(R Z7515 u88 88),Z1193,Z1193⟩,(R Z2294 u76 76),Z3875,Z5831⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6420 u83 83),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u1 Z1663 1),(R u126 Z2818 126),(R (R Z4833 u12 12) u76 76)⟩,⟨⟨(R u65 Z422 65),(R Z6805 u119 119),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1897,(R u64 (R u62 Z3280 62) 64),(R Z5068 u84 84)⟩,⟨⟨(R Z780 u12 12),(R Z6988 u88 88),(R Z780 u12 12),(R Z780 u12 12)⟩,(R Z2183 u122 122),Z3593,(R Z5644 u120 120)⟩,⟨⟨(R u121 Z1268 121),(R (R Z7592 u83 83) u104 104),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u126 Z2391 126),(R (R Z4749 u12 12) u76 76),Z5960⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z6516 u88 88) u104 104),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1743,(R u121 Z2955 121),(R (R Z4852 u12 12) u76 76)⟩,⟨⟨(R Z487 u76 76),(R Z6833 u88 88),(R Z487 u76 76),(R Z487 u76 76)⟩,Z1959,Z3375,(R Z5183 u84 84)⟩,⟨⟨(R u114 Z908 114),(R Z7103 u83 83),(R u114 Z908 114),(R u114 Z908 114)⟩,(R Z2236 u111 111),Z3675,Z5679⟩,⟨⟨(R (R Z1336 u94 94) u122 122),(R Z7705 u88 88),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,(R u64 Z2474 64),(R (R (R Z4767 u12 12) u76 76) u84 84),Z6032⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z6708 u111 111) u119 119),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R Z1813 u67 67) u103 103),(R u121 Z3046 121),(R (R Z4871 u12 12) u76 76)⟩,⟨⟨Z599,(R Z6864 u104 104),Z599,Z599⟩,(R u7 Z1995 7),Z3446,(R Z5307 u120 120)⟩,⟨⟨Z982,(R Z7278 u104 104),Z982,Z982⟩,Z2259,Z3763,Z5754⟩,⟨⟨Z1399,(R Z7765 u119 119),Z1399,Z1399⟩,(R u121 Z2551 121),(R (R Z4790 u12 12) u76 76),(R Z6184 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6328,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1498 u85 85) u94 94),(R u116 (R u114 Z2706 114) 116),(R (R Z4816 u12 12) u76 76)⟩,⟨⟨(R u7 Z340 7),Z6758,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u116 Z1852 116),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R (R Z4902 u12 12) u76 76) u120 120)⟩,⟨⟨(R Z699 u94 94),(R Z6912 u104 104),(R Z699 u94 94),(R Z699 u94 94)⟩,(R u121 Z2121 121),Z3548,Z5540⟩,⟨⟨Z1198,(R Z7557 u104 104),Z1198,Z1198⟩,Z2330,Z4563,(R Z5850 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6440 u83 83) u111 111),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z1692 65),Z2830,(R (R Z4837 u12 12) u76 76)⟩,⟨⟨(R u65 Z430 65),(R Z6810 u83 83),(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1920 u69 69) u103 103),Z3322,(R Z5072 u84 84)⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R Z7011 u104 104),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,(R Z2188 u122 122),Z3632,(R Z5650 u120 120)⟩,⟨⟨(R u121 Z1276 121),(R Z7605 u83 83),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2404,(R (R (R Z4753 u12 12) u76 76) u84 84),Z5976⟩⟩,⟨⟨⟨(R Z162 u12 12),Z6556,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u114 Z1752 114),(R u121 Z2959 121),(R (R Z4857 u12 12) u76 76)⟩,⟨⟨Z491,Z6840,Z491,Z491⟩,(R Z1971 u104 104),Z3385,(R Z5189 u84 84)⟩,⟨⟨Z926,(R Z7132 u104 104),Z926,Z926⟩,(R Z2240 u111 111),Z3696,(R Z5699 u120 120)⟩,⟨⟨Z1341,(R (R Z7723 u88 88) u104 104),Z1341,Z1341⟩,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R Z4774 u12 12) u76 76),(R Z6056 u85 85)⟩⟩,⟨⟨⟨Z268,(R Z6720 u88 88),Z268,Z268⟩,(R (R Z1817 u67 67) u103 103),(R u121 Z3056 121),(R (R Z4875 u12 12) u76 76)⟩,⟨⟨Z621,(R (R Z6875 u104 104) u111 111),Z621,Z621⟩,Z2038,Z3489,(R Z5311 u120 120)⟩,⟨⟨(R Z996 u52 52),(R Z7322 u83 83),(R Z996 u52 52),(R Z996 u52 52)⟩,Z2270,Z3792,Z5779⟩,⟨⟨Z1409,Z7804,Z1409,Z1409⟩,(R u114 Z2596 114),(R (R Z4795 u12 12) u76 76),(R Z6232 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6356 u85 85),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u95 Z1586 95),(R (R Z2741 u54 54) u61 61),(R (R (R Z4823 u12 12) u76 76) u120 120)⟩,⟨⟨(R u7 Z344 7),(R Z6794 u85 85),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1859,(R u64 (R u62 Z3266 62) 64),Z5010⟩,⟨⟨(R u7 Z707 7),(R Z6933 u83 83),(R u7 Z707 7),(R u7 Z707 7)⟩,Z2136,Z3570,(R Z5581 u120 120)⟩,⟨⟨(R Z1203 u23 23),(R (R Z7578 u83 83) u88 88),(R Z1203 u23 23),(R Z1203 u23 23)⟩,(R Z2347 u111 111),(R (R Z4739 u12 12) u76 76),Z5864⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6472 u85 85),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z1700 65),Z2842,(R (R Z4841 u12 12) u76 76)⟩,⟨⟨Z459,(R Z6814 u83 83),Z459,Z459⟩,Z1924,Z3339,(R Z5114 u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z7055 u83 83),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2198,Z3642,Z5656⟩,⟨⟨Z1288,(R Z7614 u83 83),Z1288,Z1288⟩,Z2420,(R (R (R Z4757 u12 12) u76 76) u84 84),Z5992⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R Z6636 u104 104),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,Z1760,(R u121 Z2963 121),(R (R Z4861 u12 12) u76 76)⟩,⟨⟨(R Z514 u12 12),Z6844,(R Z514 u12 12),(R Z514 u12 12)⟩,(R Z1976 u104 104),Z3415,Z5243⟩,⟨⟨(R Z943 u23 23),(R Z7204 u88 88),(R Z943 u23 23),(R Z943 u23 23)⟩,Z2244,Z3713,Z5704⟩,⟨⟨(R Z1366 u31 31),Z7744,(R Z1366 u31 31),(R Z1366 u31 31)⟩,(R u57 Z2518 57),(R (R (R Z4781 u12 12) u76 76) u120 120),Z6108⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z6726 u104 104),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,Z1822,(R u121 Z3060 121),(R (R Z4884 u12 12) u76 76)⟩,⟨⟨(R Z650 u69 69),Z6887,(R Z650 u69 69),(R Z650 u69 69)⟩,Z2047,Z3500,Z5413⟩,⟨⟨Z1076,(R (R Z7490 u83 83) u88 88),Z1076,Z1076⟩,Z2279,Z3824,Z5785⟩,⟨⟨(R Z1420 u12 12),(R (R Z7843 u104 104) u111 111),(R Z1420 u12 12),(R Z1420 u12 12)⟩,(R (R u114 Z2611 114) u122 122),(R (R Z4801 u12 12) u76 76),(R Z6248 u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6276 u104 104),(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1441 u76 76) u84 84),(R Z2637 u52 52),(R (R Z4808 u12 12) u76 76)⟩,⟨⟨(R u7 Z308 7),Z6744,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1831,(R u126 (R u121 Z3151 121) 126),(R (R Z4894 u12 12) u76 76)⟩,⟨⟨Z657,Z6894,Z657,Z657⟩,Z2055,Z3512,(R Z5470 u120 120)⟩,⟨⟨(R (R (R Z1124 u85 85) u88 88) u94 94),(R (R Z7500 u83 83) u119 119),(R (R (R Z1124 u85 85) u88 88) u94 94),(R (R (R Z1124 u85 85) u88 88) u94 94)⟩,(R Z2290 u76 76),Z3861,(R Z5815 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z6404 u83 83) u85 85),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u95 Z1638 95),(R u126 Z2807 126),(R (R Z4828 u12 12) u76 76)⟩,⟨⟨(R u65 Z415 65),Z6800,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1893,(R u64 (R u62 Z3277 62) 64),(R Z5061 u84 84)⟩,⟨⟨(R u7 Z723 7),(R Z6974 u85 85),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2171,Z3585,Z5636⟩,⟨⟨(R u57 Z1242 57),(R Z7589 u83 83),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u126 Z2386 126),(R (R Z4746 u12 12) u76 76),Z5871⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6504 u88 88),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1737 u50 50),(R u57 Z2941 57),(R (R Z4847 u12 12) u76 76)⟩,⟨⟨Z483,(R Z6829 u88 88),Z483,Z483⟩,(R (R Z1945 u46 46) u54 54),Z3359,(R Z5168 u84 84)⟩,⟨⟨(R Z888 u50 50),Z7091,(R Z888 u50 50),(R Z888 u50 50)⟩,Z2223,Z3651,Z5676⟩,⟨⟨Z1317,(R Z7691 u88 88),Z1317,Z1317⟩,Z2461,(R (R (R Z4764 u12 12) u76 76) u84 84),Z6016⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z6672 u119 119),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,Z1791,(R u57 Z3033 57),(R (R Z4867 u12 12) u76 76)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),Z6859,(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,(R u7 Z1990 7),Z3427,Z5303⟩,⟨⟨Z976,Z7266,Z976,Z976⟩,Z2253,Z3750,Z5748⟩,⟨⟨(R Z1391 u83 83),(R Z7754 u104 104),(R Z1391 u83 83),(R Z1391 u83 83)⟩,(R u121 Z2547 121),(R (R Z4787 u12 12) u76 76),(R Z6168 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6300 u83 83),(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R (R Z1469 u30 30) u31 31) u61 61),(R u116 (R u114 Z2694 114) 116),(R (R Z4812 u12 12) u76 76)⟩,⟨⟨(R u7 Z337 7),(R Z6753 u88 88),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1846,(R u126 Z3197 126),(R (R Z4899 u12 12) u76 76)⟩,⟨⟨Z683,(R Z6900 u119 119),Z683,Z683⟩,(R u121 Z2115 121),Z3545,Z5516⟩,⟨⟨Z1194,(R (R Z7517 u88 88) u104 104),Z1194,Z1194⟩,Z2295,Z3881,(R Z5832 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6424 u83 83),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u1 Z1666 1),Z2826,(R (R Z4834 u12 12) u76 76)⟩,⟨⟨(R u65 Z424 65),(R (R Z6806 u83 83) u85 85),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1903,Z3318,(R Z5069 u84 84)⟩,⟨⟨(R Z783 u12 12),Z6993,(R Z783 u12 12),(R Z783 u12 12)⟩,(R Z2185 u122 122),Z3594,(R Z5647 u120 120)⟩,⟨⟨(R u121 Z1270 121),(R Z7593 u83 83),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u126 Z2393 126),(R (R Z4750 u12 12) u76 76),Z5964⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z6524 u88 88) u111 111),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u114 Z1744 114),(R u121 Z2956 121),(R (R Z4854 u12 12) u76 76)⟩,⟨⟨(R Z488 u76 76),(R (R Z6834 u88 88) u104 104),(R Z488 u76 76),(R Z488 u76 76)⟩,Z1960,Z3380,(R (R Z5184 u84 84) u120 120)⟩,⟨⟨(R u114 Z909 114),(R Z7124 u88 88),(R u114 Z909 114),(R u114 Z909 114)⟩,(R Z2237 u111 111),Z3689,Z5683⟩,⟨⟨(R (R Z1337 u94 94) u122 122),(R (R Z7707 u88 88) u104 104),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,Z2493,(R (R Z4768 u12 12) u76 76),Z6044⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6713,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R Z1814 u67 67) u103 103),(R u121 Z3047 121),(R (R Z4872 u12 12) u76 76)⟩,⟨⟨Z602,Z6865,Z602,Z602⟩,(R u7 Z1996 7),Z3469,Z5308⟩,⟨⟨Z984,(R Z7283 u104 104),Z984,Z984⟩,(R Z2264 u12 12),Z3786,(R Z5771 u120 120)⟩,⟨⟨Z1403,(R (R Z7767 u111 111) u119 119),Z1403,Z1403⟩,(R u116 (R u114 Z2587 114) 116),(R (R Z4791 u12 12) u76 76),(R Z6188 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6340 u111 111),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u95 Z1580 95),(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R Z4817 u12 12) u76 76)⟩,⟨⟨(R u7 Z341 7),(R Z6759 u104 104),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1853,Z3211,(R (R Z4903 u12 12) u76 76)⟩,⟨⟨(R Z701 u94 94),Z6918,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u121 Z2123 121),Z3550,Z5577⟩,⟨⟨Z1199,(R Z7561 u111 111),Z1199,Z1199⟩,(R Z2342 u111 111),(R (R (R Z4733 u12 12) u76 76) u84 84),(R Z5851 u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6448 u83 83) u119 119),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u65 Z1694 65),Z2836,(R (R Z4838 u12 12) u76 76)⟩,⟨⟨(R u65 Z431 65),(R Z6811 u83 83),(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1921 u69 69) u103 103),Z3324,(R Z5107 u84 84)⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z7012,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,Z2189,Z3633,(R Z5651 u120 120)⟩,⟨⟨(R u121 Z1277 121),(R (R Z7607 u83 83) u104 104),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2407,(R (R (R Z4754 u12 12) u76 76) u84 84),(R Z5980 u83 83)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z6560 u111 111),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u114 Z1755 114),(R u121 Z2960 121),(R (R Z4858 u12 12) u76 76)⟩,⟨⟨(R Z492 u76 76),Z6841,(R Z492 u76 76),(R Z492 u76 76)⟩,(R Z1972 u104 104),Z3388,(R (R Z5190 u84 84) u120 120)⟩,⟨⟨(R Z938 u23 23),(R Z7163 u104 104),(R Z938 u23 23),(R Z938 u23 23)⟩,(R Z2241 u111 111),Z3708,Z5701⟩,⟨⟨Z1349,Z7741,Z1349,Z1349⟩,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R Z4775 u12 12) u76 76),Z6080⟩⟩,⟨⟨⟨Z269,Z6723,Z269,Z269⟩,Z1818,(R u121 Z3057 121),(R (R Z4876 u12 12) u76 76)⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z6878 u111 111),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,Z2041,Z3493,Z5348⟩,⟨⟨Z1032,(R Z7413 u83 83),Z1032,Z1032⟩,Z2271,Z3806,(R Z5780 u120 120)⟩,⟨⟨Z1412,(R Z7808 u104 104),Z1412,Z1412⟩,(R u116 (R u114 Z2598 114) 116),(R (R (R Z4796 u12 12) u76 76) u120 120),Z6236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6360 u88 88),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u95 (R u87 Z1588 87) 95),(R Z2766 u119 119),(R (R Z4824 u12 12) u76 76)⟩,⟨⟨Z387,(R Z6795 u88 88),Z387,Z387⟩,(R u116 Z1860 116),(R u64 (R u62 Z3267 62) 64),Z5032⟩,⟨⟨(R u7 Z710 7),Z6955,(R u7 Z710 7),(R u7 Z710 7)⟩,Z2151,Z3572,Z5583⟩,⟨⟨(R Z1205 u23 23),(R (R Z7581 u83 83) u88 88),(R Z1205 u23 23),(R Z1205 u23 23)⟩,(R u126 Z2377 126),(R (R Z4741 u12 12) u76 76),(R Z5866 u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6476 u85 85) u104 104),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z1701 65),(R Z2848 u23 23),(R (R Z4842 u12 12) u76 76)⟩,⟨⟨(R Z461 u12 12),(R (R Z6817 u83 83) u119 119),(R Z461 u12 12),(R Z461 u12 12)⟩,Z1925,Z3351,(R Z5115 u84 84)⟩,⟨⟨(R u1 Z823 1),Z7068,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2207,Z3644,Z5661⟩,⟨⟨Z1302,(R (R Z7623 u83 83) u104 104),Z1302,Z1302⟩,Z2422,(R (R (R Z4758 u12 12) u76 76) u84 84),Z6000⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z6644 u111 111),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,Z1765,(R (R u121 Z2964 121) u122 122),(R (R Z4863 u12 12) u76 76)⟩,⟨⟨(R Z515 u12 12),(R Z6847 u119 119),(R Z515 u12 12),(R Z515 u12 12)⟩,(R u7 Z1981 7),Z3417,Z5245⟩,⟨⟨Z971,(R (R Z7216 u83 83) u88 88),Z971,Z971⟩,Z2245,Z3715,(R Z5705 u120 120)⟩,⟨⟨Z1370,(R Z7747 u119 119),Z1370,Z1370⟩,(R u121 (R u114 Z2535 114) 121),(R (R Z4782 u12 12) u76 76),Z6112⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z6734,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,Z1823,Z3071,(R (R Z4885 u12 12) u76 76)⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z6888 u83 83),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,Z2048,Z3501,Z5414⟩,⟨⟨Z1077,(R Z7491 u83 83),Z1077,Z1077⟩,Z2280,Z3825,(R Z5787 u120 120)⟩,⟨Z1421,Z2613,(R (R Z4802 u12 12) u76 76),(R Z6252 u88 88)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16304 ok16304)
