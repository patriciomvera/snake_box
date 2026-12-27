import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s36448 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 1071957876316946452) (lf 57349)) (node (lf 2080595991) (lf 1117010364661170262) (lf 2080595991) (lf 2080595991)) (node (lf 1548445) (lf 9150404814656219037748) (lf 1548445) (lf 1548445)) (node (lf 15772442787) (lf 1103473177566429196) (lf 15772442787) (lf 15772442787))) (node (node (lf 9740205138888510980100) (lf 3342703) (lf 7453250307880231714852) (lf 9740205138888510980100)) (node (lf 15369412773) (lf 8043555118842196099096) (lf 15369412773) (lf 15369412773)) (node (lf 13624729795) (lf 1144014369366540342) (lf 13624729795) (lf 13624729795)) (node (lf 15906676909) (lf 6124949611188743929864) (lf 15906676909) (lf 15906676909))) (node (node (lf 1220629) (lf 85771235688476) (lf 1220629) (lf 1220629)) (node (lf 103915460059277) (lf 1143997876692451352) (lf 103915460059277) (lf 103915460059277)) (node (lf 6375989319) (lf 117653516222536) (lf 6375989319) (lf 6375989319)) (node (lf 17114783927) (lf 8191093033839028895752) (lf 17114783927) (lf 17114783927))) (node (node (lf 119307817394327) (lf 100064618414134) (lf 119307817394327) (lf 119307817394327)) (node (lf 169328347742228) (lf 9150638988642703196188) (lf 169328347742228) (lf 169328347742228)) (node (lf 103972048106303450790821912) (lf 8486484176279750525014) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3244301) (lf 6051207673089068548108) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204357) (lf 3227973) (lf 6493992586751244533782) (lf 1204357)) (node (lf 8191210140627843104918) (lf 1035953267949748324) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96114251527134608588390430) (lf 98963563282484) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 56631493189671) (lf 1103490770289606676) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 972878685722574886) (lf 80999653353768227677749252)) (node (lf 15503515811) (lf 819738699897421848) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 8634058111277509328950) (lf 1630279) (lf 1630279)) (node (lf 140203773485287) (lf 828743704423596040) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 810733705035423890) (lf 1116978478823964700) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4228243499) (lf 8486313007608072929308) (lf 4228243499) (lf 4228243499)) (node (lf 981902380672499858) (lf 1035947767908483144) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2105533) (lf 7453250292487068925960) (lf 2105533) (lf 2105533))) (node (node (lf 7969822190145161576596) (lf 1035933476740448320) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101717107957911) (lf 8412535047308448284716) (lf 101717107957911) (lf 101717107957911)) (node (lf 122060489179290) (lf 8634103167064992415834) (lf 122060489179290) (lf 122060489179290)) (node (lf 3227927) (lf 7969732107153134878732) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1409359877) (lf 3473749) (lf 7969885235038023893014) (lf 1409359877)) (node (lf 12953329821) (lf 1117019160485757030) (lf 12953329821) (lf 12953329821)) (node (lf 140200551833759) (lf 9150548929844295155764) (lf 140200551833759) (lf 140200551833759)) (node (lf 8121016421) (lf 1103500666968145956) (lf 8121016421) (lf 8121016421))) (node (node (lf 385031) (lf 810731505138958360) (lf 891820490707484740) (lf 385031)) (node (lf 101166882275492) (lf 83570400493592) (lf 101166882275492) (lf 101166882275492)) (node (lf 4899528773) (lf 963875879145504832) (lf 4899528773) (lf 4899528773)) (node (lf 1666396739890462770) (lf 7305586267904576503816) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 100615985504407) (lf 1053936877918584843) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737416622125) (lf 7896071240443822080028) (lf 35737416622125) (lf 35737416622125)) (node (lf 103367511432038939215151174) (lf 1144042956669141064) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153061708850118878) (lf 7231979435594699227144) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 14698143899) (lf 125353654517832) (lf 14698143899) (lf 14698143899)) (node (lf 12416639157) (lf 1116987273641525292) (lf 12416639157) (lf 12416639157)) (node (lf 17114587355) (lf 9150639028225121796196) (lf 17114587355) (lf 17114587355)) (node (lf 3211553) (lf 5903633724897170210836) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11074183301) (lf 3375461) (lf 828753601639006240) (lf 11074183301)) (node (lf 8338730055520019054755) (lf 6715317487938654404632) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 141300197695665) (lf 1053941276368257076) (lf 141300197695665) (lf 141300197695665)) (node (lf 1630363545428901930) (lf 134706147819630) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1204243) (lf 1053925882802143243) (lf 8781650087062056714310) (lf 1204243)) (node (lf 15772016811) (lf 9150548914451132366872) (lf 15772016811) (lf 15772016811)) (node (lf 15772377291) (lf 8043744292016778559552) (lf 15772377291) (lf 15772377291)) (node (lf 8523817079) (lf 6125039683181291503624) (lf 8523817079) (lf 8523817079))) (node (node (lf 48930482233367) (lf 981883680853491723) (lf 48930482233367) (lf 48930482233367)) (node (lf 3557187619) (lf 85769423847452) (lf 3557187619) (lf 3557187619)) (node (lf 9076798002144061571222) (lf 1144034160575987796) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293443) (lf 8191327221019652587528) (lf 3293443) (lf 3293443))) (node (node (lf 103914386186389) (lf 126450682986507) (lf 103914386186389) (lf 103914386186389)) (node (lf 16711622809) (lf 9371927868729675431980) (lf 16711622809) (lf 16711622809)) (node (lf 1777825) (lf 1103472077786349576) (lf 1777825) (lf 1777825)) (node (lf 3375405) (lf 7305631310497920057364) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548869) (lf 3244351) (lf 7969885233938512265236) (lf 548869)) (node (lf 6375596055) (lf 1026940571136852058) (lf 6375596055) (lf 6375596055)) (node (lf 12685058221) (lf 7896071253637961613364) (lf 12685058221) (lf 12685058221)) (node (lf 125909316706469) (lf 1103489670241091596) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 83572078723204) (lf 3359091) (lf 7969786163542802956324) (lf 83572078723204)) (node (lf 125905692565637) (lf 9150359763266782461976) (lf 125905692565637) (lf 125905692565637)) (node (lf 15235375299) (lf 1035927976699134006) (lf 15235375299) (lf 15235375299)) (node (lf 69826572574827) (lf 7010393326728413020168) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 46732801155093) (lf 963856091224653852) (lf 46732801155093) (lf 46732801155093)) (node (lf 6936768500368374268044) (lf 774704903452196892) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167571) (lf 128649974677576) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 828753600028393480) (lf 2039929) (lf 2039929))) (node (node (lf 88520954912905) (lf 1035927979182309430) (lf 88520954912905) (lf 88520954912905)) (node (lf 9002857885867424759972) (lf 810742495758942252) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136903762043033) (lf 1026938370301657174) (lf 136903762043033) (lf 136903762043033)) (node (lf 3211535) (lf 7969669056758351577100) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204359) (lf 3211591) (lf 6494019608349008805910) (lf 1204359)) (node (lf 35736342700049) (lf 125351842578443) (lf 35736342700049) (lf 35736342700049)) (node (lf 12953575583) (lf 981883680853753908) (lf 12953575583) (lf 12953575583)) (node (lf 127008828350631) (lf 1103489670912180246) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 95118293049477) (lf 3408255) (lf 7969885243834116915238) (lf 95118293049477)) (node (lf 8486322024707295297670) (lf 819738702581776408) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687883331) (lf 8634103147273783115830) (lf 56630687883331) (lf 56630687883331)) (node (lf 139654017663206) (lf 7969660047360073564168) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1237015) (lf 864785695783780396) (lf 1237015) (lf 1237015)) (node (lf 7449600047) (lf 9371756723147742019612) (lf 7449600047) (lf 7449600047)) (node (lf 5973385237) (lf 1144034160575987784) (lf 5973385237) (lf 5973385237)) (node (lf 140753864851644) (lf 7305703361494888349704) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 1269787) (lf 1116998270033264704) (lf 1269787) (lf 1269787)) (node (lf 135802102669463) (lf 864785692092792876) (lf 135802102669463) (lf 135802102669463)) (node (lf 745501) (lf 1035947768579670106) (lf 745501) (lf 745501)) (node (lf 3408153) (lf 828755799320117260) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483134469) (lf 3408215) (lf 828750302701420570) (lf 2483134469)) (node (lf 2617548835) (lf 1144040758518464614) (lf 2617548835) (lf 2617548835)) (node (lf 175926223028272) (lf 981883682330198068) (lf 175926223028272) (lf 175926223028272)) (node (lf 8121016393) (lf 1103478677137915946) (lf 8121016393) (lf 8121016393))) (node (node (lf 1302667) (lf 83567715745803) (lf 999907981276201030) (lf 1302667)) (node (lf 101166882259080) (lf 981868287690965016) (lf 101166882259080) (lf 101166882259080)) (node (lf 4899528713) (lf 1053947873035092032) (lf 4899528713) (lf 4899528713)) (node (lf 2007219) (lf 5903651732698609958920) (lf 2007219) (lf 2007219))) (node (node (lf 118209782145171) (lf 1116987273641295883) (lf 118209782145171) (lf 118209782145171)) (node (lf 62125695672337) (lf 85767544700956) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441748119) (lf 981902372551442516) (lf 119311441748119) (lf 119311441748119)) (node (lf 1148553160883421374) (lf 8191210127429340741640) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 18143888236565) (lf 128651921014856) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416639129) (lf 1026915279752036396) (lf 12416639129) (lf 12416639129)) (node (lf 17114587295) (lf 9150639029324633423974) (lf 17114587295) (lf 17114587295)) (node (lf 3227941) (lf 7305586274501646270484) (lf 3227941) (lf 3227941)))) (node (node (node (lf 73735) (lf 3178857) (lf 7969786161343779700768) (lf 73735)) (node (lf 29140078338053) (lf 7895909108658213191704) (lf 29140078338053) (lf 29140078338053)) (node (lf 9445602264933595480224) (lf 1144013269855240244) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407411962027) (lf 1103492972534120516) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1812127763) (lf 1116976278524854283) (lf 1812127763) (lf 1812127763)) (node (lf 26941055131685) (lf 981868289167409176) (lf 26941055131685) (lf 26941055131685)) (node (lf 1941707) (lf 8412697187890150195264) (lf 1941707) (lf 1941707)) (node (lf 8523800679) (lf 7010483398720960593928) (lf 8523800679) (lf 8523800679))) (node (node (lf 48929945329673) (lf 1035926879402246196) (lf 48929945329673) (lf 48929945329673)) (node (lf 1482931) (lf 8486466129995403804700) (lf 1482931) (lf 1482931)) (node (lf 1777753) (lf 1144039658134208596) (lf 1777753) (lf 1777753)) (node (lf 3482023) (lf 6051198665889813790732) (lf 3482023) (lf 3482023))) (node (node (lf 103914654638221) (lf 7516880907) (lf 103914654638221) (lf 103914654638221)) (node (lf 12684976283) (lf 1053936878321745964) (lf 12684976283) (lf 12684976283)) (node (lf 6913040483) (lf 134702523547656) (lf 6913040483) (lf 6913040483)) (node (lf 3522861) (lf 6272631656766815633428) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 286731) (lf 3375425) (lf 7010456384819777716246) (lf 286731)) (node (lf 12819112095) (lf 119855828041818) (lf 12819112095) (lf 12819112095)) (node (lf 35738356211759) (lf 864790092018352180) (lf 35738356211759) (lf 35738356211759)) (node (lf 9003074083391570215076) (lf 1103469879568367636) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 352267) (lf 3252619) (lf 8191246171619522560036) (lf 352267)) (node (lf 56628540137507) (lf 7896017195049270280216) (lf 56628540137507) (lf 56628540137507)) (node (lf 55531042054213) (lf 1144014369366638646) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826438324327) (lf 7969624018563054534664) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 99516071190675) (lf 1026906483658555403) (lf 99516071190675) (lf 99516071190675)) (node (lf 8707709974640019669132) (lf 774704905331245084) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839151171) (lf 981902372551442504) (lf 5839151171) (lf 5839151171)) (node (lf 141303956054201) (lf 7453232278088559411208) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 119307280490633) (lf 1116992771199516683) (lf 119307280490633) (lf 119307280490633)) (node (lf 9002857885867424645268) (lf 8412526040109193527340) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6376087635) (lf 9150621006130030886998) (lf 6376087635) (lf 6376087635)) (node (lf 3326223) (lf 7305604284502109274124) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335435) (lf 3342663) (lf 882806692101259286) (lf 1335435)) (node (lf 10625612834976808763408) (lf 1117018061242564708) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 140200686117039) (lf 98963563380788) (lf 140200686117039) (lf 140200686117039)) (node (lf 135805189808295) (lf 134702523744288) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 774704907278172292) (lf 3539327) (lf 891813892698193962) (lf 774704907278172292)) (node (lf 12416589991) (lf 8412580072309605793816) (lf 12416589991) (lf 12416589991)) (node (lf 98531217821735768226848774) (lf 1035927977370370102) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1144045712696983726) (lf 5903633718300100444168) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 47832447049751) (lf 94563637493771) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040468655) (lf 7896026204447548293148) (lf 16040468655) (lf 16040468655)) (node (lf 1761367) (lf 1117018059967332424) (lf 1761367) (lf 1761367)) (node (lf 1720444884563640382) (lf 8781442887394336833544) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10404368998033136959498) (lf 9328820296) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 135801968320663) (lf 864785693971841068) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825364451415) (lf 9371999951612480929882) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162395) (lf 7969786150348663422988) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630814725) (lf 3277145) (lf 891813891624452122) (lf 4630814725)) (node (lf 6644097059) (lf 136347495825419) (lf 6644097059) (lf 6644097059)) (node (lf 106115691421873) (lf 8634103146174271488052) (lf 106115691421873) (lf 106115691421873)) (node (lf 8121098313) (lf 1103500667370799146) (lf 8121098313) (lf 8121098313))) (node (node (lf 1433759) (lf 83572212531224) (lf 7969885257028256448574) (lf 1433759)) (node (lf 10994466657705893576714) (lf 83570400591896) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5973286921) (lf 963875879145603136) (lf 5973286921) (lf 5973286921)) (node (lf 1859795) (lf 6493947543058389352456) (lf 1859795) (lf 1859795))) (node (node (lf 7896026202252887867526) (lf 864790093830291508) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11216124835161333678096) (lf 1035913683047874588) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 119311441649815) (lf 117655261069396) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105593) (lf 7969876220142187741192) (lf 2105593) (lf 2105593))) (node (node (lf 2214830101) (lf 9329049672) (lf 2214830101) (lf 2214830101)) (node (lf 106115288703129) (lf 1144008871808499756) (lf 106115288703129) (lf 106115288703129)) (node (lf 140202699579551) (lf 1117021358502314090) (lf 140202699579551) (lf 140202699579551)) (node (lf 3260711) (lf 6272586620770541846548) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122439) (lf 3359083) (lf 1071957877122252832) (lf 1122439)) (node (lf 11611185315) (lf 8633778871607937433624) (lf 11611185315) (lf 11611185315)) (node (lf 4765294659) (lf 8412580088802280210486) (lf 4765294659) (lf 4765294659)) (node (lf 1071986469458690218) (lf 1103503967784779846) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 12013707411) (lf 810733703893778460) (lf 12013707411) (lf 12013707411)) (node (lf 11068262641749675245580) (lf 8634103130781108699160) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1941701) (lf 1026926275673751616) (lf 1941701) (lf 1941701)) (node (lf 7986798647) (lf 7969714090555602108424) (lf 7986798647) (lf 7986798647))) (node (node (lf 10330573015638421454856) (lf 1053941278180196404) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12282388643) (lf 981870488190664732) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882121) (lf 1144040757645852756) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178761) (lf 828743704692031500) (lf 3178761) (lf 3178761))) (node (node (lf 846764701413228684) (lf 136348770959444) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 104466222563498) (lf 1144008871808729132) (lf 104466222563498) (lf 104466222563498)) (node (lf 15504023779) (lf 1103492968507588616) (lf 15504023779) (lf 15504023779)) (node (lf 3260721) (lf 6494019607249497178132) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548899) (lf 3522881) (lf 7231844335302459260950) (lf 548899)) (node (lf 14966579355) (lf 1117012562409111563) (lf 14966579355) (lf 14966579355)) (node (lf 69823350956063) (lf 981883680853655604) (lf 69823350956063) (lf 69823350956063)) (node (lf 7449927751) (lf 1103478675661520916) (lf 7449927751) (lf 7449927751))) (node (node (lf 1400971) (lf 3449251) (lf 855785095410728998) (lf 1400971)) (node (lf 10847144912193109417990) (lf 8633886957998994522136) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 11953940565910847266820) (lf 963870383332311094) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 69826438291503) (lf 5682263782215928414216) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 99516071190661) (lf 85769423388683) (lf 99516071190661) (lf 99516071190661)) (node (lf 3288719399) (lf 810733699665920028) (lf 3288719399) (lf 3288719399)) (node (lf 14430134467) (lf 117655261069384) (lf 14430134467) (lf 14430134467)) (node (lf 1121531563521802424) (lf 6494019600652427411464) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 119309428072601) (lf 105558753935371) (lf 119309428072601) (lf 119309428072601)) (node (lf 11437512784544503578662) (lf 9371756731943835041836) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 1117010363386036310) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277077) (lf 7453205258689818394636) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597603) (lf 3260747) (lf 1071957876451164182) (lf 1597603)) (node (lf 10805829785) (lf 1053968765970890854) (lf 10805829785) (lf 10805829785)) (node (lf 17114325175) (lf 8412679166894570913844) (lf 17114325175) (lf 17114325175)) (node (lf 1108012517094375590) (lf 1103475378200330276) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 647185) (lf 702645106632753163) (lf 7969885249331675054128) (lf 647185)) (node (lf 11879620745) (lf 981868287690866712) (lf 11879620745) (lf 11879620745)) (node (lf 126457193447558) (lf 1116992771199991862) (lf 126457193447558) (lf 126457193447558)) (node (lf 974899) (lf 6493929528659879837704) (lf 974899) (lf 974899))) (node (node (lf 84023517546408279848181766) (lf 1026915279751708683) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12819226791) (lf 819740901605031964) (lf 12819226791) (lf 12819226791)) (node (lf 52232641470535) (lf 1117019159478976584) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204310388959) (lf 909828288926007304) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10537361555) (lf 117657073008712) (lf 10537361555) (lf 10537361555)) (node (lf 9076626847213796245654) (lf 1026915279751938092) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12913148743045081579550) (lf 1035953266137808996) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3293467) (lf 7305793435686459179020) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221568645) (lf 3277151) (lf 7305793443383040573466) (lf 13221568645)) (node (lf 15235063971) (lf 1144050653250650123) (lf 15235063971) (lf 15235063971)) (node (lf 106115557171377) (lf 8634112153373526245428) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925227) (lf 134702926594110) (lf 1925227) (lf 1925227))) (node (node (lf 3288473613) (lf 1026904284635267079) (lf 8191246189211708604484) (lf 3288473613)) (node (lf 11611234467) (lf 8412679151501408124952) (lf 11611234467) (lf 11611234467)) (node (lf 12175328513094792527882) (lf 1053947873035190336) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2040053) (lf 7305604282303086018568) (lf 2040053) (lf 2040053))) (node (node (lf 18143619768341) (lf 98965106884660) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953460909) (lf 963856087936303132) (lf 12953460909) (lf 12953460909)) (node (lf 122609976533143) (lf 1035947767908483156) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195139) (lf 8191246156226359771144) (lf 3195139) (lf 3195139))) (node (node (lf 88521223397525) (lf 117653516222471) (lf 88521223397525) (lf 88521223397525)) (node (lf 136901614280857) (lf 8412697176895033917484) (lf 136901614280857) (lf 136901614280857)) (node (lf 2105567) (lf 1103458883646619656) (lf 2105567) (lf 2105567)) (node (lf 3195179) (lf 6272613642368306118676) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122313) (lf 3539307) (lf 7969885240535582031904) (lf 1122313)) (node (lf 12148121765) (lf 6641602569237720039448) (lf 12148121765) (lf 12148121765)) (node (lf 13356277955) (lf 1026920777310076982) (lf 13356277955) (lf 13356277955)) (node (lf 15906726117) (lf 5534653800828964536328) (lf 15906726117) (lf 15906726117))) (node (node (lf 14161207443) (lf 819740903416971292) (lf 14161207443) (lf 14161207443)) (node (lf 1351106279510409228) (lf 1035911484695953432) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 129755929673868) (lf 1053947873438023744) (lf 129755929673868) (lf 129755929673868)) (node (lf 16712130775) (lf 7010501413119470108680) (lf 16712130775) (lf 16712130775))) (node (node (lf 101715094462613) (lf 1116991672963498036) (lf 101715094462613) (lf 101715094462613)) (node (lf 1482805) (lf 9150611967044938924060) (lf 1482805) (lf 1482805)) (node (lf 48933972287513) (lf 136347495825492) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293449) (lf 7453151215494289850380) (lf 3293449) (lf 3293449))) (node (node (lf 2214846491) (lf 1035945568885194763) (lf 2214846491) (lf 2214846491)) (node (lf 104465551409306) (lf 819754093865517108) (lf 104465551409306) (lf 104465551409306)) (node (lf 15772475619) (lf 1103463281961631756) (lf 15772475619) (lf 15772475619)) (node (lf 3424565) (lf 891813891221798932) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90117) (lf 3408183) (lf 7305766418486741418004) (lf 90117)) (node (lf 4228112411) (lf 1144031961552699403) (lf 4228112411) (lf 4228112411)) (node (lf 12953559221) (lf 9371765743541136310324) (lf 12953559221) (lf 12953559221)) (node (lf 1876069) (lf 1103475376589717516) (lf 1876069) (lf 1876069))) (node (node (lf 9740205143286557491204) (lf 3408241) (lf 7969759141945038684196) (lf 9740205143286557491204)) (node (lf 15369281669) (lf 8412490000317058220056) (lf 15369281669) (lf 15369281669)) (node (lf 14161600707) (lf 963870381587464246) (lf 14161600707) (lf 14161600707)) (node (lf 1941677) (lf 6272523563778688778248) (lf 1941677) (lf 1941677))) (node (node (lf 29139004465171) (lf 85770967351324) (lf 29139004465171) (lf 29139004465171)) (node (lf 97318390243469) (lf 6641602571436743295004) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 119852807913544) (lf 7449731143) (lf 7449731143)) (node (lf 16577781975) (lf 8781388844198808289288) (lf 16577781975) (lf 16577781975))) (node (node (lf 101715094462601) (lf 100060390408203) (lf 101715094462601) (lf 101715094462601)) (node (lf 101716973740181) (lf 1116978477548830748) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691900403601361141784) (lf 981902374027870294) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3260685) (lf 6272568601973985820684) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335429) (lf 3260741) (lf 7969732112650693017622) (lf 1335429)) (node (lf 1318945) (lf 1053967664244621323) (lf 1318945) (lf 1318945)) (node (lf 11732696719070564040734) (lf 1116991671688036404) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 61029808136231) (lf 1103500665894404116) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9887580933094851559428) (lf 3416479) (lf 999900283486847014) (lf 9887580933094851559428)) (node (lf 12282355879) (lf 819738700702728216) (lf 12282355879) (lf 12282355879)) (node (lf 47833655337027) (lf 981884781841825846) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407411994799) (lf 7231790284410349322248) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 810731505810817156) (lf 810742494416699403) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 7449468971) (lf 8633886960198017777692) (lf 7449468971) (lf 7449468971)) (node (lf 5704933445) (lf 1053962166686400584) (lf 5704933445) (lf 5704933445)) (node (lf 2007277) (lf 8191120055436793167880) (lf 2007277) (lf 2007277))) (node (node (lf 7969822186296669536392) (lf 105562445316160) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015777091751) (lf 8633895976193365557292) (lf 105015777091751) (lf 105015777091751)) (node (lf 120410617757850) (lf 1026940569324912730) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277079) (lf 8781388846397831544844) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483101701) (lf 3490133) (lf 8191246163922941165590) (lf 2483101701)) (node (lf 12953329817) (lf 1117019159478976523) (lf 12953329817) (lf 12953329817)) (node (lf 9371810785588483047582) (lf 8412697181293080428596) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6913040457) (lf 1103478676869480486) (lf 6913040457) (lf 6913040457))) (node (node (lf 647199) (lf 819738704125280280) (lf 972885284000301124) (lf 647199)) (node (lf 96768164659336) (lf 1116976278525247512) (lf 96768164659336) (lf 96768164659336)) (node (lf 40136939708425) (lf 981890277923422272) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023669) (lf 7453160220494521352200) (lf 2023669) (lf 2023669))) (node (node (lf 118208171548823) (lf 1053936880133685292) (lf 118208171548823) (lf 118208171548823)) (node (lf 62126769446959) (lf 8043645193033766928412) (lf 62126769446959) (lf 62126769446959)) (node (lf 103367511432038939215151126) (lf 136347495825480) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153061708850118846) (lf 7305766411889671651336) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 14698111123) (lf 126452897726536) (lf 14698111123) (lf 14698111123)) (node (lf 101717107974297) (lf 1144008871808401452) (lf 101717107974297) (lf 101717107974297)) (node (lf 14967070879) (lf 1117018059967430756) (lf 14967070879) (lf 14967070879)) (node (lf 3244321) (lf 6272568606372032331796) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221666949) (lf 3391845) (lf 7305658338692754096160) (lf 13221666949)) (node (lf 1351717) (lf 7084252369413516525592) (lf 1351717) (lf 1351717)) (node (lf 7121298999747529801888) (lf 9150639001836842729524) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1630361895557480490) (lf 1103489673596534846) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1543675923) (lf 83570400100359) (lf 1543675923) (lf 1543675923)) (node (lf 15771984035) (lf 9371909843336049639448) (lf 15771984035) (lf 15771984035)) (node (lf 129207314768067) (lf 8412679173491640680512) (lf 129207314768067) (lf 129207314768067)) (node (lf 8121147495) (lf 6272613635771236352008) (lf 8121147495) (lf 8121147495))) (node (node (lf 48929945346057) (lf 1026919677798285319) (lf 48929945346057) (lf 48929945346057)) (node (lf 3557187603) (lf 1116978477548601372) (lf 3557187603) (lf 3557187603)) (node (lf 9076770979996205891734) (lf 1035953265466703956) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3318163) (lf 5534689831825006821388) (lf 3318163) (lf 3318163))) (node (node (lf 103914386186381) (lf 128649974677515) (lf 103914386186381) (lf 103914386186381)) (node (lf 9150449853405433594008) (lf 1026915280557473836) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 2105505) (lf 1103473177297993736) (lf 2105505) (lf 2105505)) (node (lf 3391789) (lf 7453205263087864905748) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 155655) (lf 3277119) (lf 8191246162823429537812) (lf 155655)) (node (lf 6375858207) (lf 1035947767908483083) (lf 6375858207) (lf 6375858207)) (node (lf 12685058205) (lf 8412580087702768582708) (lf 12685058205) (lf 12685058205)) (node (lf 1099008066820260036) (lf 1103490769752735756) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1138699) (lf 3391859) (lf 8781442902787499622436) (lf 1138699)) (node (lf 8412526040113556504708) (lf 6715425574329711493144) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8338874188302428700867) (lf 1053942375477051446) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69826572574823) (lf 7231754255613330292744) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 46732801187861) (lf 981870486713761799) (lf 46732801187861) (lf 46732801187861)) (node (lf 8707709976289488486564) (lf 8043555121041219354652) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107603027) (lf 7516880968) (lf 6107603027) (lf 6107603027)) (node (lf 8121147481) (lf 7010510420318724866056) (lf 8121147481) (lf 8121147481))) (node (node (lf 101715631349909) (lf 100064618741814) (lf 101715631349909) (lf 101715631349909)) (node (lf 9002857885867424759956) (lf 810742496564248620) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711884953) (lf 9150611998930776129622) (lf 16711884953) (lf 16711884953)) (node (lf 3244303) (lf 6125012663782550487052) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335431) (lf 3227975) (lf 7969786155846221561878) (lf 1335431)) (node (lf 87045020344130017658339344) (lf 125353654616164) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 17114341567) (lf 1026919677798547508) (lf 17114341567) (lf 17114341567)) (node (lf 135805726941383) (lf 1103500666028621846) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10537246853) (lf 3441023) (lf 828759099868315690) (lf 10537246853)) (node (lf 11879637157) (lf 864774696171208728) (lf 11879637157) (lf 11879637157)) (node (lf 98530627489893313900199942) (lf 1026920778115612726) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407344877742) (lf 8191020976244990836744) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 30238247673875) (lf 94562832187399) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702699) (lf 7084369465202851627036) (lf 11879702699) (lf 11879702699)) (node (lf 48933972254741) (lf 1035953265466703944) (lf 48933972254741) (lf 48933972254741)) (node (lf 2089087) (lf 7453277314084833198088) (lf 2089087) (lf 2089087))) (node (node (lf 10404098780955983101962) (lf 1144019866924613639) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015642841255) (lf 7896071249239915102252) (lf 105015642841255) (lf 105015642841255)) (node (lf 696349) (lf 9150621008329054142554) (lf 696349) (lf 696349)) (node (lf 3424537) (lf 7305676342096147333132) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 7305631313796454940698) (lf 4630618117)) (node (lf 2885984291) (lf 1117021358502264843) (lf 2885984291) (lf 2885984291)) (node (lf 175926223028256) (lf 9150566944242804670516) (lf 175926223028256) (lf 175926223028256)) (node (lf 8121098341) (lf 134702523826218) (lf 8121098341) (lf 8121098341))) (node (node (lf 1433739) (lf 83572212432920) (lf 1071965575314260038) (lf 1433739)) (node (lf 1400875) (lf 1026904284635758616) (lf 1400875) (lf 1400875)) (node (lf 5973286981) (lf 105560633049152) (lf 5973286981) (lf 5973286981)) (node (lf 2023651) (lf 6051225685288554807304) (lf 2023651) (lf 2023651))) (node (node (lf 118209782210711) (lf 1116987274916986924) (lf 118209782210711) (lf 118209782210711)) (node (lf 62126769446929) (lf 963856087936204828) (lf 62126769446929) (lf 62126769446929)) (node (lf 122610110881991) (lf 1026938369496236116) (lf 122610110881991) (lf 122610110881991)) (node (lf 17249067257) (lf 8781505937789120135176) (lf 17249067257) (lf 17249067257))) (node (node (lf 18143888236557) (lf 7516782599) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622839) (lf 1053936877918912556) (lf 16711622839) (lf 16711622839)) (node (lf 140202699612375) (lf 1117019159479058534) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162407) (lf 7453160227091591118868) (lf 3162407) (lf 3162407)))) (node (node (node (lf 188423) (lf 3228009) (lf 891813892027105312) (lf 188423)) (node (lf 55528894341157) (lf 8043483061248158040088) (lf 55528894341157) (lf 55528894341157)) (node (lf 9445602264933327044768) (lf 9372062981116543303732) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407411765419) (lf 1103500669115629636) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5570224147) (lf 1116976279800709144) (lf 5570224147) (lf 5570224147)) (node (lf 26941055131661) (lf 9150566928849641881624) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663117) (lf 8634058116775067467840) (lf 1663117) (lf 1663117)) (node (lf 8523800663) (lf 7231844327605877866504) (lf 8523800663) (lf 8523800663))) (node (node (lf 48930482233353) (lf 1035926877187244043) (lf 48930482233353) (lf 48930482233353)) (node (lf 12148170915) (lf 9371909845535072895004) (lf 12148170915) (lf 12148170915)) (node (lf 48934106603593) (lf 1053968763756265556) (lf 48934106603593) (lf 48934106603593)) (node (lf 3514795) (lf 6124985642184786214924) (lf 3514795) (lf 3514795))) (node (node (lf 103914386137229) (lf 9329049684) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819259563) (lf 9150638997438796218412) (lf 12819259563) (lf 12819259563)) (node (lf 7181475939) (lf 1103486371437723656) (lf 7181475939) (lf 7181475939)) (node (lf 3178801) (lf 6493992585651732906004) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548875) (lf 3408193) (lf 8191048005539336503318) (lf 548875)) (node (lf 14966595743) (lf 119854284357643) (lf 14966595743) (lf 14966595743)) (node (lf 35738356211743) (lf 9150449850652492824628) (lf 35738356211743) (lf 35738356211743)) (node (lf 1099008066820014244) (lf 1103472078591655956) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 614411) (lf 3375481) (lf 828755801064947750) (lf 614411)) (node (lf 10846928735012479320070) (lf 8043591147639215128600) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 11953868501719538221060) (lf 8043744286519220420662) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 69826438324303) (lf 8190984947447971807240) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 99516339626131) (lf 1035913685262712860) (lf 99516339626131) (lf 99516339626131)) (node (lf 8707709976289488437388) (lf 9150359765465805717532) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839151123) (lf 1026938369496236104) (lf 5839151123) (lf 5839151123)) (node (lf 1153058410315284696) (lf 7969741112153366380552) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 119309428007061) (lf 1116992772475125814) (lf 119309428007061) (lf 119309428007061)) (node (lf 1499191) (lf 8486313016404165951532) (lf 1499191) (lf 1499191)) (node (lf 6376087627) (lf 9371981935014948159574) (lf 6376087627) (lf 6376087627)) (node (lf 3178773) (lf 6272613637970259607564) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3162443) (lf 891813891356016662) (lf 1597579)) (node (lf 88521357631641) (lf 1144039658738401380) (lf 88521357631641) (lf 88521357631641)) (node (lf 140200686117023) (lf 1116991671688134708) (lf 140200686117023) (lf 140200686117023)) (node (lf 1108016365720846534) (lf 1103489671583268896) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 139271) (lf 85771235328007) (lf 7969885246033140170794) (lf 139271)) (node (lf 11879637129) (lf 864774698855563288) (lf 11879637129) (lf 11879637129)) (node (lf 98531217821735768159698950) (lf 9150620988537844842550) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584210993) (lf 6051207670890045292552) (lf 7584210993) (lf 7584210993))) (node (node (lf 84022336846697872777953286) (lf 963864887586111532) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11745452199) (lf 8043600157037493141532) (lf 11745452199) (lf 11745452199)) (node (lf 52232775721031) (lf 1144039658134208584) (lf 52232775721031) (lf 52232775721031)) (node (lf 1720444884563509310) (lf 855785093397463048) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 87421711769747) (lf 117653516124167) (lf 87421711769747) (lf 87421711769747)) (node (lf 7010591510958326464662) (lf 94563637723180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825364451407) (lf 1117012562409291866) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195163) (lf 8781442889593360089100) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9463472261) (lf 3342681) (lf 909828290133966874) (lf 9463472261)) (node (lf 11208532131) (lf 136348770959472) (lf 11208532131) (lf 11208532131)) (node (lf 106115691389105) (lf 1026919678603984948) (lf 106115691389105) (lf 106115691389105)) (node (lf 1621361844068073572) (lf 1103489672657010736) (lf 1621361844068073572) (lf 1621361844068073572))) (node (node (lf 95668115947654) (lf 963853892201398296) (lf 8781541996272953114686) (lf 95668115947654)) (node (lf 90068884478223274941366282) (lf 1116976278525345816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 981890277923520576) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 828747002958528520) (lf 1859763) (lf 1859763))) (node (node (lf 7896026205551489900678) (lf 98965106786356) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11879702701) (lf 85769423749148) (lf 11879702701) (lf 11879702701)) (node (lf 135804250415255) (lf 1117010363385823316) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249018049) (lf 8191237149027105013768) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214830093) (lf 136348502523976) (lf 2214830093) (lf 2214830093)) (node (lf 136902151184565) (lf 8043744281021662281772) (lf 136902151184565) (lf 136902151184565)) (node (lf 1144036915530088606) (lf 1144042956669190250) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3309863) (lf 828747003763834900) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1237127) (lf 3391851) (lf 7305766425083811184672) (lf 1237127)) (node (lf 12148056227) (lf 702645112269930520) (lf 12148056227) (lf 12148056227)) (node (lf 5033730115) (lf 100061195862070) (lf 5033730115) (lf 5033730115)) (node (lf 1071986469458493610) (lf 1103503968992739416) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14161191059) (lf 810733698323546123) (lf 14161191059) (lf 14161191059)) (node (lf 1351106279510458404) (lf 1026904285441196056) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1613965) (lf 9150611986836148224064) (lf 1613965) (lf 1613965)) (node (lf 7986667575) (lf 8191075019440519381000) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330573015638421438472) (lf 98963563118603) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12282388627) (lf 9150566931048665137180) (lf 12282388627) (lf 12282388627)) (node (lf 48934106505241) (lf 128650377510996) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211529) (lf 7010429357724455305228) (lf 3211529) (lf 3211529))) (node (node (lf 846763051944411276) (lf 981902375571374166) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 104466222563482) (lf 9372062976718496792620) (lf 104466222563482) (lf 104466222563482)) (node (lf 15772459235) (lf 1103500665089097736) (lf 15772459235) (lf 15772459235)) (node (lf 3309873) (lf 7305703368091958116372) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 7305631311597431685142) (lf 77978150488493595035746308)) (node (lf 12819095703) (lf 1117012563684425818) (lf 12819095703) (lf 12819095703)) (node (lf 69823216672815) (lf 1026919677798449204) (lf 69823216672815) (lf 69823216672815)) (node (lf 7449927719) (lf 134702523645972) (lf 7449927719) (lf 7449927719))) (node (node (lf 1663115) (lf 3506553) (lf 882806693175001126) (lf 1663115)) (node (lf 88859811120685952352403462) (lf 810731503327019032) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15369543875) (lf 9150548930943806783542) (lf 15369543875) (lf 15369543875)) (node (lf 110620845065368920025317422) (lf 5903624711100845686792) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 99516339626117) (lf 85771236016156) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228259887) (lf 810733700471226396) (lf 4228259887) (lf 4228259887)) (node (lf 14430134419) (lf 1117010363385823304) (lf 14430134419) (lf 14430134419)) (node (lf 1153058410180837560) (lf 828755799051681800) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 119309428007049) (lf 105562445086784) (lf 119309428007049) (lf 119309428007049)) (node (lf 11437512784544503578646) (lf 819749695013699628) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245001371) (lf 1144031961552912470) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326229) (lf 7969714092754625363980) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7158066364012550996100) (lf 3293515) (lf 8191210135125922136086) (lf 7158066364012550996100)) (node (lf 12953329823) (lf 126452897808486) (lf 12953329823) (lf 12953329823)) (node (lf 17114325167) (lf 8486466143189543338036) (lf 17114325167) (lf 17114325167)) (node (lf 1108016365720617126) (lf 1103478676735262756) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 253963) (lf 702645114081869848) (lf 8781541988576371720240) (lf 253963)) (node (lf 12416491657) (lf 1026904284635660312) (lf 12416491657) (lf 12416491657)) (node (lf 126458200121478) (lf 1144014369366868022) (lf 126458200121478) (lf 126458200121478)) (node (lf 811091) (lf 828744803935240200) (lf 811091) (lf 811091))) (node (node (lf 84023517546408279781031942) (lf 1026915282369413164) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040452263) (lf 9371765730346996776988) (lf 16040452263) (lf 16040452263)) (node (lf 52232641470487) (lf 1144040757645852744) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204310388927) (lf 972878683709308936) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 120407060603027) (lf 119855827861576) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651826838) (lf 1035922479140896812) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12913288357382577569822) (lf 9150621013826612281444) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326235) (lf 7969885229540465754124) (lf 3326235) (lf 3326235)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 7969885237237047148570) (lf 10000375941)) (node (lf 11476983971) (lf 1144050654123114616) (lf 11476983971) (lf 11476983971)) (node (lf 106115557171361) (lf 1035926877858742324) (lf 106115557171361) (lf 106115557171361)) (node (lf 61030076604459) (lf 134703329247300) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731785) (lf 1026904286984699928) (lf 7969903275824812474438) (lf 2214731785)) (node (lf 129204227498147) (lf 8486466127796380549144) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291233317385788735498) (lf 105560633147456) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007269) (lf 7453178234893030866952) (lf 2007269) (lf 2007269))) (node (node (lf 13745439023113) (lf 98961684070411) (lf 13745439023113) (lf 13745439023113)) (node (lf 105564995961004) (lf 981870486714220572) (lf 105564995961004) (lf 105564995961004)) (node (lf 135804116066455) (lf 1053962166686400596) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227907) (lf 8781541966586139164680) (lf 3227907) (lf 3227907))) (node (node (lf 88521223397517) (lf 117656804573268) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526425) (lf 8634058105779951190060) (lf 12953526425) (lf 12953526425)) (node (lf 1826977) (lf 1103463281693196296) (lf 1826977) (lf 1826977)) (node (lf 3244331) (lf 6493974571253223391252) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40133852274697) (lf 3244399) (lf 8191246169420499304480) (lf 40133852274697)) (node (lf 11611185285) (lf 774702703623634968) (lf 11611185285) (lf 11611185285)) (node (lf 13624713411) (lf 1035927976699035702) (lf 13624713411) (lf 13624713411)) (node (lf 1941739) (lf 5682227753418909384712) (lf 1941739) (lf 1941739))) (node (node (lf 12013756563) (lf 864776894657298443) (lf 12013756563) (lf 12013756563)) (node (lf 103915728511147) (lf 1053925883205468184) (lf 103915728511147) (lf 103915728511147)) (node (lf 5302214727) (lf 9150639008433912496192) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 7305649318299359805448) (lf 16712130743) (lf 16712130743))) (node (node (lf 119307280507029) (lf 1144013269854748683) (lf 119307280507029) (lf 119307280507029)) (node (lf 169328347856932) (lf 9371972895929856196636) (lf 169328347856932) (lf 169328347856932)) (node (lf 66526426865689) (lf 139646433362004) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326217) (lf 7969660049559096819724) (lf 3326217) (lf 3326217))) (node (node (lf 2214846487) (lf 117656804786262) (lf 2214846487) (lf 2214846487)) (node (lf 1581245) (lf 8412535051706494795828) (lf 1581245) (lf 1581245)) (node (lf 15504007363) (lf 1103466580496564236) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 909828289731313684) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 7305793440084505690132) (lf 155653)) (node (lf 6375596059) (lf 1026940570868416602) (lf 6375596059) (lf 6375596059)) (node (lf 12953559213) (lf 864790089333997620) (lf 12953559213) (lf 12953559213)) (node (lf 6778560549) (lf 1103478675124649996) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740205143287027277830) (lf 3457393) (lf 828759099465662500) (lf 9740205143287027277830)) (node (lf 99517413499013) (lf 8633850929201975492632) (lf 99517413499013) (lf 99517413499013)) (node (lf 15235342531) (lf 981884780365381686) (lf 15235342531) (lf 15235342531)) (node (lf 1957999) (lf 6493884492663606050824) (lf 1957999) (lf 1957999))) (node (node (lf 29139004497941) (lf 85767544340491) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915728511117) (lf 6715389547731715719196) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449862223) (lf 125351037141064) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 6272640657369000624136) (lf 16577781943) (lf 16577781943))) (node (node (lf 119307280507017) (lf 100064886849590) (lf 119307280507017) (lf 119307280507017)) (node (lf 103916265447573) (lf 1144000075715706908) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711885015) (lf 9150566962934502342742) (lf 16711885015) (lf 16711885015)) (node (lf 3293453) (lf 6493929530858903093260) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597573) (lf 3342661) (lf 828753600967917590) (lf 1597573)) (node (lf 35736342749209) (lf 125351842578439) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575607) (lf 1144013269854912564) (lf 12953575607) (lf 12953575607)) (node (lf 131407143526599) (lf 1103478675795738646) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9887652990688889487364) (lf 3359103) (lf 1071957877524906022) (lf 9887652990688889487364)) (node (lf 15503581351) (lf 8043600154838469885976) (lf 15503581351) (lf 15503581351)) (node (lf 47834058006599) (lf 9150566945342316298294) (lf 47834058006599) (lf 47834058006599)) (node (lf 140203773485231) (lf 7305577260705321746440) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 810733704834072708) (lf 819749699509993516) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4228243495) (lf 810733702350274588) (lf 4228243495) (lf 4228243495)) (node (lf 5704933397) (lf 119854284357704) (lf 5704933397) (lf 5704933397)) (node (lf 2007229) (lf 8781415865796572561416) (lf 2007229) (lf 2007229))) (node (node (lf 7969822190145161576584) (lf 1116998269764829248) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015777091735) (lf 9371765739143089799212) (lf 105015777091735) (lf 105015777091735)) (node (lf 999919527894007962) (lf 9150612001129799385178) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293463) (lf 828753600296828940) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630585349) (lf 3539285) (lf 8781541974282720559126) (lf 4630585349)) (node (lf 864779649745649816) (lf 1117019160754192486) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1581121) (lf 8486484157588052852788) (lf 1581121) (lf 1581121)) (node (lf 8121098343) (lf 134702523793446) (lf 8121098343) (lf 8121098343))) (node (node (lf 647215) (lf 83567715745799) (lf 1071964475802632260) (lf 647215)) (node (lf 101166211170440) (lf 1143997876692123672) (lf 101166211170440) (lf 101166211170440)) (node (lf 5973286983) (lf 1026926274868215872) (lf 5973286983) (lf 5973286983)) (node (lf 2007267) (lf 7969669054559328321544) (lf 2007267) (lf 2007267))) (node (node (lf 118209782161559) (lf 94565516541963) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737416605713) (lf 8412580074508629049372) (lf 35737416605713) (lf 35737416605713)) (node (lf 103367511405016791359471638) (lf 139646433361992) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1153061708849987774) (lf 7453340364479616499720) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 8043492070650799079562) (lf 126450682888203) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526455) (lf 963864884029325356) (lf 12953526455) (lf 12953526455)) (node (lf 17114587351) (lf 1144039658134306916) (lf 17114587351) (lf 17114587351)) (node (lf 3277089) (lf 6493929535256949604372) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221798021) (lf 3457381) (lf 7305676353091263610912) (lf 13221798021)) (node (lf 29140078338083) (lf 702645109585575960) (lf 29140078338083) (lf 29140078338083)) (node (lf 9445602264933595545776) (lf 9371999930721760002100) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 130307900137643) (lf 1103500668712976446) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1812111379) (lf 83571944325144) (lf 1812111379) (lf 1812111379)) (node (lf 8633859947400709554314) (lf 8412697165899917639704) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1053962173196812426) (lf 8486466149786613104704) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8121147479) (lf 6493974564656153624584) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619751945) (lf 1026919677798285323) (lf 18143619751945) (lf 18143619751945)) (node (lf 3691405347) (lf 1144000075715477532) (lf 3691405347) (lf 3691405347)) (node (lf 9076798002144061472918) (lf 125351842578516) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326211) (lf 5682263784414951669772) (lf 3326211) (lf 3326211))) (node (node (lf 88521223348365) (lf 7516880903) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819341483) (lf 9150611975841031946284) (lf 12819341483) (lf 12819341483)) (node (lf 140752388292768) (lf 1103475376321282056) (lf 140752388292768) (lf 140752388292768)) (node (lf 3440941) (lf 7969714097152671875092) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 286727) (lf 3309887) (lf 5903651740395191353366) (lf 286727)) (node (lf 10805829787) (lf 1035947770391609434) (lf 10805829787) (lf 10805829787)) (node (lf 12684992669) (lf 8486367063997741006900) (lf 12684992669) (lf 12684992669)) (node (lf 1099008066820260004) (lf 1103500665357533196) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 106507) (lf 3424627) (lf 1071957877390688292) (lf 106507)) (node (lf 1368103) (lf 810731500642664472) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 100063075008566) (lf 1613893) (lf 1613893)) (node (lf 69826572574799) (lf 7305541231908302716936) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 83418980732527781374738436) (lf 981870486713761803) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8707655931444491223180) (lf 8412490002516081475612) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5704933443) (lf 136347495596104) (lf 5704933443) (lf 5704933443)) (node (lf 206716307161176) (lf 7231871349203642138632) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 119307817394325) (lf 100063074762763) (lf 119307817394325) (lf 119307817394325)) (node (lf 9002839869819446395028) (lf 7896017206044386557996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136354006220952) (lf 9371972927815693402198) (lf 136354006220952) (lf 136354006220952)) (node (lf 3260687) (lf 6272586616372495335436) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597575) (lf 3260743) (lf 8781442895090918227990) (lf 1597575)) (node (lf 10625473221738958618640) (lf 1117018060974129252) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 106115691372703) (lf 1035926877187506228) (lf 106115691372703) (lf 106115691372703)) (node (lf 135805726941351) (lf 1103469879971020826) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 11610988677) (lf 3473791) (lf 7969786166841337839658) (lf 11610988677)) (node (lf 12416508069) (lf 864774696976515096) (lf 12416508069) (lf 12416508069)) (node (lf 98531217785703672605851654) (lf 9150611981338590085174) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139654017663150) (lf 8781316786604770230280) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 30238650343447) (lf 94567060275244) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702695) (lf 819740898920677404) (lf 11879702695) (lf 11879702695)) (node (lf 5704818709) (lf 1053967664244621384) (lf 5704818709) (lf 5704818709)) (node (lf 69826438225983) (lf 7969786148149640167432) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85232590831888008332066826) (lf 5637734407) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015642841239) (lf 8043645201829859950636) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826911) (lf 1053962167089184858) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 7969759128750899150860) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3490135) (lf 828753601236353050) (lf 2483200005)) (node (lf 2886000675) (lf 1117021359777448042) (lf 2886000675) (lf 2886000675)) (node (lf 175926222913568) (lf 9371927873127721943092) (lf 175926222913568) (lf 175926222913568)) (node (lf 7584129097) (lf 1103489672254357546) (lf 7584129097) (lf 7584129097))) (node (node (lf 1302663) (lf 83571944095768) (lf 999917876880851032) (lf 1302663)) (node (lf 58827026571307) (lf 1035911484024717336) (lf 58827026571307) (lf 58827026571307)) (node (lf 48933166948361) (lf 1116998268757803072) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023635) (lf 6125012661583527231496) (lf 2023635) (lf 2023635))) (node (node (lf 6715326495144419672198) (lf 1144008871808172043) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11215908654132681342992) (lf 981870486714122268) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610110881943) (lf 1035945568885194836) (lf 122610110881943) (lf 122610110881943)) (node (lf 2105599) (lf 7305793433487435923464) (lf 2105599) (lf 2105599))) (node (node (lf 15944730714125) (lf 9060614216) (lf 15944730714125) (lf 15944730714125)) (node (lf 136901614297241) (lf 94565516869676) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245099679) (lf 1144040757645934694) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211559) (lf 7969669061156398088212) (lf 3211559) (lf 3211559)))) (node (node (node (lf 319495) (lf 3309929) (lf 972878685319921696) (lf 319495)) (node (lf 55528894275589) (lf 8412417942723020161048) (lf 55528894275589) (lf 55528894275589)) (node (lf 9445602263833815416992) (lf 864791188845625398) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 129207851638955) (lf 1103503967650562116) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10134659219) (lf 1143997877296545816) (lf 10134659219) (lf 10134659219)) (node (lf 24741897609229) (lf 9371927857734559154200) (lf 24741897609229) (lf 24741897609229)) (node (lf 13624713357) (lf 981890279399964736) (lf 13624713357) (lf 13624713357)) (node (lf 8523800631) (lf 7305631303900850290696) (lf 8523800631) (lf 8523800631))) (node (node (lf 10330573015638421454868) (lf 1035926879670681652) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12148170899) (lf 8412697168098940895260) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882133) (lf 126451354222676) (lf 66526426882133) (lf 66526426882133)) (node (lf 3547567) (lf 6272559594774731063308) (lf 3547567) (lf 3547567))) (node (node (lf 720662262378037388) (lf 136348502523988) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12819259547) (lf 9371999926323713490988) (lf 12819259547) (lf 12819259547)) (node (lf 6778806307) (lf 1103489669972656136) (lf 6778806307) (lf 6778806307)) (node (lf 3211569) (lf 828753600833699860) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286739) (lf 3440961) (lf 6493974572352735019030) (lf 286739)) (node (lf 10671579287) (lf 119856096477274) (lf 10671579287) (lf 10671579287)) (node (lf 69823350956087) (lf 98961684234292) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892455) (lf 1103473178103300116) (lf 1892455) (lf 1892455))) (node (node (lf 1155211) (lf 3408249) (lf 828759099599880230) (lf 1155211)) (node (lf 10847144907794593103878) (lf 8412526029114077249560) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11953940559313576148996) (lf 8412679167994082541622) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 69826438324271) (lf 8781280757807751200776) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 86321931657349) (lf 1035913683047514123) (lf 86321931657349) (lf 86321931657349)) (node (lf 1433647) (lf 6715425576528734748700) (lf 1433647) (lf 1433647)) (node (lf 6107586627) (lf 1035945568885194824) (lf 6107586627) (lf 6107586627)) (node (lf 1153058410315284664) (lf 8191102041038283653128) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101715631349897) (lf 105562176553024) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638307581975) (lf 8633886968994110799916) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107586635) (lf 1053959968065929302) (lf 6107586635) (lf 6107586635)) (node (lf 3195157) (lf 828750301761896460) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3195211) (lf 972878684648833046) (lf 1335443)) (node (lf 106113677910173) (lf 1144039658134208523) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819292335) (lf 1144013269855010868) (lf 12819292335) (lf 12819292335)) (node (lf 1108016365720846502) (lf 1103490771094913056) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 253969) (lf 126452897726475) (lf 891813893100847152) (lf 253969)) (node (lf 12416508041) (lf 83568521445400) (lf 12416508041) (lf 12416508041)) (node (lf 127008023044291) (lf 1053942375879884854) (lf 127008023044291) (lf 127008023044291)) (node (lf 202317723713584) (lf 6124994647185017716744) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 84023517438318590189256710) (lf 981879282806915079) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819226795) (lf 8412535038512355262492) (lf 12819226795) (lf 12819226795)) (node (lf 52232775720983) (lf 1053968763756265544) (lf 52232775720983) (lf 52232775720983)) (node (lf 141304358887647) (lf 882806691161735176) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10671595675) (lf 117656804573256) (lf 10671595675) (lf 10671595675)) (node (lf 9076653869361651925158) (lf 963864884029227052) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825364418639) (lf 1144034160576168026) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244315) (lf 891813890684928012) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000343173) (lf 3211615) (lf 8191210137324945391642) (lf 10000343173)) (node (lf 11476967587) (lf 139647037456496) (lf 11476967587) (lf 11476967587)) (node (lf 106115691389089) (lf 9150611980239078457396) (lf 106115691389089) (lf 106115691389089)) (node (lf 1621357445350457416) (lf 1103490772168654896) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 1140957193) (lf 981868290710913048) (lf 8781560010671462629438) (lf 1140957193)) (node (lf 10994736874783047434250) (lf 1143997876692221976) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 58829979639883) (lf 1026926274868314176) (lf 58829979639883) (lf 58829979639883)) (node (lf 1728691) (lf 7010456377123196321800) (lf 1728691) (lf 1728691))) (node (node (lf 7896026205551422750854) (lf 98960878764043) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106114751783085) (lf 1116978477548503068) (lf 106114751783085) (lf 106114751783085)) (node (lf 118211661586583) (lf 1144031961552699476) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105537) (lf 7453376393276635529224) (lf 2105537) (lf 2105537))) (node (node (lf 1946329101) (lf 136348770959432) (lf 1946329101) (lf 1946329101)) (node (lf 12416622745) (lf 8634040091381441675308) (lf 12416622745) (lf 12416622745)) (node (lf 1827033) (lf 9372063010803357253738) (lf 1827033) (lf 1827033)) (node (lf 3326247) (lf 7305604288900155785236) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1368199) (lf 3441003) (lf 7305793446681575456800) (lf 1368199)) (node (lf 15369281699) (lf 9150287705672744402968) (lf 15369281699) (lf 15369281699)) (node (lf 5033746499) (lf 963870381587365942) (lf 5033746499) (lf 5033746499)) (node (lf 1062978719843958954) (lf 1103512765085892696) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10403111059) (lf 810733704162213916) (lf 10403111059) (lf 10403111059)) (node (lf 1351106279510458380) (lf 9150611964845915668504) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1941645) (lf 1035933474928508992) (lf 1941645) (lf 1941645)) (node (lf 17114800375) (lf 6272631650169745866760) (lf 17114800375) (lf 17114800375))) (node (node (lf 88520954929301) (lf 98965375549492) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466531) (lf 8486529180390187106332) (lf 1466531) (lf 1466531)) (node (lf 66526426882073) (lf 1117021358502264916) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227913) (lf 7231790286609372577804) (lf 3227913) (lf 3227913))) (node (node (lf 846764701413179532) (lf 1026938371845161046) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 104466222497946) (lf 7084369478396991160372) (lf 104466222497946) (lf 104466222497946)) (node (lf 15369789635) (lf 1103503963624030216) (lf 15369789635) (lf 15369789635)) (node (lf 3375413) (lf 855785094202769428) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 7969714098252183502870) (lf 1106053)) (node (lf 14966579351) (lf 1035953267681312868) (lf 14966579351) (lf 14966579351)) (node (lf 69823216672799) (lf 1035926877187407924) (lf 69823216672799) (lf 69823216672799)) (node (lf 6912794663) (lf 1103486372243030036) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155085) (lf 3539321) (lf 891813892429758502) (lf 1155085)) (node (lf 11745419427) (lf 9150395792063801491480) (lf 11745419427) (lf 11745419427)) (node (lf 15369543813) (lf 9371909859828724056118) (lf 15369543813) (lf 15369543813)) (node (lf 110621361578709332299202606) (lf 6124985639985762959368) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 6641530511650192507012) (lf 1116978478555529244) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449485359) (lf 8043591149838238384156) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 1144031961552699464) (lf 14698569923) (lf 14698569923)) (node (lf 2105589) (lf 7010528434717234380808) (lf 2105589) (lf 2105589))) (node (node (lf 6789122479188201341064) (lf 1026926274868150283) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11437512780695877238806) (lf 819749695819005996) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122060489244874) (lf 9372062999808240975958) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162391) (lf 828752500785184780) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1089541) (lf 3342667) (lf 7305793441184017317910) (lf 1089541)) (node (lf 106113677893785) (lf 126451354222603) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325151) (lf 8634040095779488186420) (lf 17114325151) (lf 17114325151)) (node (lf 9076870067985174806694) (lf 1103489671851704356) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385035) (lf 774702708119928856) (lf 8781560002974881234992) (lf 385035)) (node (lf 12416589961) (lf 1035911484024619032) (lf 12416589961) (lf 12416589961)) (node (lf 1035945575395639430) (lf 9372062982216054931510) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 811059) (lf 7010438362724686807048) (lf 811059) (lf 811059))) (node (node (lf 100615582834835) (lf 1035922479140667403) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040583343) (lf 864776895194464284) (lf 16040583343) (lf 16040583343)) (node (lf 65427317907527) (lf 128650377510984) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204310257855) (lf 999900281473581064) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14698127515) (lf 119856096297032) (lf 14698127515) (lf 14698127515)) (node (lf 9076653868811560468630) (lf 1053936877918814252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12913288357382309134366) (lf 9371981942711529554020) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3440925) (lf 8191246158425383026700) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074117765) (lf 3342687) (lf 7305649331493499338784) (lf 11074117765)) (node (lf 12013887651) (lf 6346382606463792283672) (lf 12013887651) (lf 12013887651)) (node (lf 106115557105825) (lf 9150620987438333214772) (lf 106115557105825) (lf 106115557105825)) (node (lf 1630363545429098570) (lf 134703463465030) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 3288473609) (lf 1026904284635267083) (lf 8191327255104513048646) (lf 3288473609)) (node (lf 15772000427) (lf 8634040080386325397528) (lf 15772000427) (lf 15772000427)) (node (lf 14698504387) (lf 1116998268757901376) (lf 14698504387) (lf 14698504387)) (node (lf 2007221) (lf 7969687068957837836296) (lf 2007221) (lf 2007221))) (node (node (lf 48929945346069) (lf 98965375320116) (lf 48929945346069) (lf 48929945346069)) (node (lf 1466419) (lf 1026906483659014172) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 119854284357716) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3252619) (lf 7969903241739952013320) (lf 3252619) (lf 3252619))) (node (node (lf 103914654638235) (lf 125351037141003) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711688377) (lf 981879284283686956) (lf 16711688377) (lf 16711688377)) (node (lf 17248805025) (lf 1103464381204840456) (lf 17248805025) (lf 17248805025)) (node (lf 3260715) (lf 828750302298767380) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9739988966106397196292) (lf 3285391) (lf 828753601907441700) (lf 9739988966106397196292)) (node (lf 15369347237) (lf 774702704428941336) (lf 15369347237) (lf 15369347237)) (node (lf 14161584323) (lf 100063074910262) (lf 14161584323) (lf 14161584323)) (node (lf 15906726061) (lf 5903588682303826657288) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161240211) (lf 85766739034119) (lf 14161240211) (lf 14161240211)) (node (lf 97318390292621) (lf 9150638986443679940632) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 1116998268758130752) (lf 6375989323) (lf 6375989323)) (node (lf 17114783975) (lf 7453223270889304653832) (lf 17114783975) (lf 17114783975))) (node (node (lf 88520954929289) (lf 864791188308672523) (lf 88520954929289) (lf 88520954929289)) (node (lf 169328347856916) (lf 1035913683719208988) (lf 169328347856916) (lf 169328347856916)) (node (lf 66526426767385) (lf 1144050653250650196) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178765) (lf 8191020978444014092300) (lf 3178765) (lf 3178765))) (node (node (lf 4228128799) (lf 117657073221718) (lf 4228128799) (lf 4228128799)) (node (lf 1548469) (lf 8633895980591412068404) (lf 1548469) (lf 1548469)) (node (lf 15504007331) (lf 1103469879031496716) (lf 15504007331) (lf 15504007331)) (node (lf 3506485) (lf 972878684514615316) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 286725) (lf 3522871) (lf 7453376399873705295892) (lf 286725)) (node (lf 4228112407) (lf 1026940568519524363) (lf 4228112407) (lf 4228112407)) (node (lf 12953559197) (lf 864790090139303988) (lf 12953559197) (lf 12953559197)) (node (lf 1603336999258325028) (lf 134702523580428) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 10268778629) (lf 3482023) (lf 7453277329477995986980) (lf 10268778629)) (node (lf 125906229502117) (lf 774702706307989528) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161633475) (lf 1026920777310175286) (lf 14161633475) (lf 14161633475)) (node (lf 62129856929895) (lf 828739306377019400) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 46731190542357) (lf 85771235786780) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915460010125) (lf 774704902646890524) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 126450682986568) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 6494001586253917896712) (lf 16577650871) (lf 16577650871))) (node (node (lf 119309428007063) (lf 1035927978913873974) (lf 119309428007063) (lf 119309428007063)) (node (lf 101716973625493) (lf 6715425585324827770924) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384921) (lf 9371927891819419615318) (lf 14564384921) (lf 14564384921)) (node (lf 3162383) (lf 7305586270103599759372) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1138823) (lf 3162439) (lf 7305658333195195957270) (lf 1138823)) (node (lf 35736342732825) (lf 125353386180708) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575599) (lf 963869282075836468) (lf 12953575599) (lf 12953575599)) (node (lf 131407143526567) (lf 134702523662358) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 9887652997285959254020) (lf 3383707) (lf 8781505954281794551846) (lf 9887652997285959254020)) (node (lf 15503646887) (lf 8412535036313332006936) (lf 15503646887) (lf 15503646887)) (node (lf 56630687899719) (lf 9371927874227233570870) (lf 56630687899719) (lf 56630687899719)) (node (lf 140203773452463) (lf 7453151213295266594824) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 810733705035423876) (lf 864785690750451723) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 7449468967) (lf 9150395794262824747036) (lf 7449468967) (lf 7449468967)) (node (lf 5973385285) (lf 1117012562409111624) (lf 5973385285) (lf 5973385285)) (node (lf 1941693) (lf 7231916385199915925512) (lf 1941693) (lf 1941693))) (node (node (lf 7969822190145161560200) (lf 1116998268757737483) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101717107859607) (lf 864785691287486508) (lf 101717107859607) (lf 101717107859607)) (node (lf 745557) (lf 9371972930014716657754) (lf 745557) (lf 745557)) (node (lf 3326231) (lf 7305658327697637818380) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 6272613645666841002010) (lf 1409392645)) (node (lf 1335331) (lf 1144040757645852683) (lf 1335331) (lf 1335331)) (node (lf 35738356162593) (lf 8634058110177997701172) (lf 35738356162593) (lf 35738356162593)) (node (lf 7584145481) (lf 1103489671985922086) (lf 7584145481) (lf 7584145481))) (node (node (lf 81605370723245044590002182) (lf 83571943997464) (lf 972886383511928902) (lf 81605370723245044590002182)) (node (lf 101166882275464) (lf 963853888913047576) (lf 101166882275464) (lf 101166882275464)) (node (lf 48933166964745) (lf 1035933474257174592) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007251) (lf 8191029983444245594120) (lf 2007251) (lf 2007251))) (node (node (lf 100615985488019) (lf 1116987274648551468) (lf 100615985488019) (lf 100615985488019)) (node (lf 62126769446957) (lf 864776897878818844) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441748167) (lf 1144050653250650184) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153061708313116862) (lf 7969849198544423469064) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1286173) (lf 126453166161992) (lf 1286173) (lf 1286173)) (node (lf 136902151184567) (lf 981879282807242796) (lf 136902151184567) (lf 136902151184567)) (node (lf 14967038111) (lf 9372063007504822370404) (lf 14967038111) (lf 14967038111)) (node (lf 3195173) (lf 828744804740546580) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 3539301) (lf 7305703374689027883040) (lf 1105927)) (node (lf 55528894275619) (lf 702645110390882328) (lf 55528894275619) (lf 55528894275619)) (node (lf 9445602264933595545760) (lf 1116991671688364084) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407411962059) (lf 1103490773510832196) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5570207763) (lf 1116976279532273688) (lf 5570207763) (lf 5570207763)) (node (lf 1417261) (lf 8634058094784834912280) (lf 1417261) (lf 1417261)) (node (lf 1663173) (lf 9150548936441364922432) (lf 1663173) (lf 1663173)) (node (lf 8121147447) (lf 828750301493461000) (lf 8121147447) (lf 8121147447))) (node (node (lf 48930482233365) (lf 1026919680415924276) (lf 48930482233365) (lf 48930482233365)) (node (lf 12282405043) (lf 8043744272225569259548) (lf 12282405043) (lf 12282405043)) (node (lf 9076798001593970114710) (lf 1117018059967332436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3449251) (lf 5903624713299868942348) (lf 3449251) (lf 3449251))) (node (node (lf 103914654638229) (lf 9060614228) (lf 103914654638229) (lf 103914654638229)) (node (lf 12819341467) (lf 9150620983040286703660) (lf 12819341467) (lf 12819341467)) (node (lf 1859683) (lf 1103478674856214536) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 8781370836397368541204) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 828747003898052630) (lf 155659)) (node (lf 10805829783) (lf 119854284357639) (lf 10805829783) (lf 10805829783)) (node (lf 1564735) (lf 8633941016587685855284) (lf 1564735) (lf 1564735)) (node (lf 1099004218327990436) (lf 1103464382010146836) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 221195) (lf 3539315) (lf 7969885242734605287460) (lf 221195)) (node (lf 30239724199971) (lf 810731501447970840) (lf 30239724199971) (lf 30239724199971)) (node (lf 46734143692867) (lf 1116992771199762486) (lf 46734143692867) (lf 46734143692867)) (node (lf 69826572574767) (lf 7453115184498247565320) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 86321931657363) (lf 981870490002604060) (lf 86321931657363) (lf 86321931657363)) (node (lf 8707709976289488486540) (lf 8486276978811053899804) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107619411) (lf 139646433132616) (lf 6107619411) (lf 6107619411)) (node (lf 136905775325369) (lf 7305658325498614562824) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 101715094446217) (lf 1116992772206690358) (lf 101715094446217) (lf 101715094446217)) (node (lf 9002857884217955877012) (lf 8043591158634331406380) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1794139) (lf 1035945569556414550) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 828747003226963980) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204363) (lf 3293511) (lf 855785094336987158) (lf 1204363)) (node (lf 10625612834976808796176) (lf 1117018059967332363) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 140200686117047) (lf 1053941275965423668) (lf 140200686117047) (lf 140200686117047)) (node (lf 131407143297191) (lf 1103490770692259866) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11611119757) (lf 3506559) (lf 8781442906086034505770) (lf 11611119757)) (node (lf 11208532105) (lf 7896071238244798824472) (lf 11208532105) (lf 11208532105)) (node (lf 98531217821732469624815622) (lf 9371972910223507357750) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139654017630382) (lf 5682272789415183171592) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 47832447000599) (lf 94562832187403) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819243183) (lf 819740899725983772) (lf 12819243183) (lf 12819243183)) (node (lf 12544182333624451366932) (lf 125351842578504) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1720444884563640414) (lf 8191147077034557440008) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10404368998033204142090) (lf 9060384840) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 105015642742935) (lf 8633941012189639344172) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909938767) (lf 9150639022727563657306) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522841) (lf 828759097855049740) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630683653) (lf 3539287) (lf 8781442897289941483546) (lf 4630683653)) (node (lf 3422871587) (lf 136348502524016) (lf 3422871587) (lf 3422871587)) (node (lf 106115691421881) (lf 8486529193584326639668) (lf 106115691421881) (lf 106115691421881)) (node (lf 8121000009) (lf 1103490771766001706) (lf 8121000009) (lf 8121000009))) (node (node (lf 1433735) (lf 83568521052171) (lf 1071975470918910040) (lf 1433735)) (node (lf 58826892337187) (lf 1053925882802634776) (lf 58826892337187) (lf 58826892337187)) (node (lf 4899512329) (lf 1144019866924679232) (lf 4899512329) (lf 4899512329)) (node (lf 2023603) (lf 6272586614173472079880) (lf 2023603) (lf 2023603))) (node (node (lf 7895918115861830975622) (lf 864790088797028363) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11216124826914795126800) (lf 1026906483658915868) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 135804250415303) (lf 1053959967663112276) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249067201) (lf 7453367386077380771848) (lf 17249067201) (lf 17249067201))) (node (node (lf 18143888187405) (lf 7516782603) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526453) (lf 1116987273641623596) (lf 12953526453) (lf 12953526453)) (node (lf 140202699612319) (lf 9372063008604333998182) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227943) (lf 5903651739295679725588) (lf 3227943) (lf 3227943)))) (node (node (node (lf 581639) (lf 3342697) (lf 999900283084193824) (lf 581639)) (node (lf 10773348923200854310916) (lf 8486204919017992585240) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1597507) (lf 864791189650931766) (lf 1597507) (lf 1597507)) (node (lf 1071986469458690250) (lf 1103500669249847366) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10403094675) (lf 774704900767711243) (lf 10403094675) (lf 10403094675)) (node (lf 26941055082509) (lf 8486529178191163850776) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906463885) (lf 9150566950839874437184) (lf 15906463885) (lf 15906463885)) (node (lf 7986798679) (lf 7453205256490795139080) (lf 7986798679) (lf 7986798679))) (node (node (lf 10330573011789929414664) (lf 1053941277911760948) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1499315) (lf 8486484144393913319452) (lf 1499315) (lf 1499315)) (node (lf 48934106603545) (lf 1117019159478976596) (lf 48934106603545) (lf 48934106603545)) (node (lf 3383707) (lf 6493920523659648335884) (lf 3383707) (lf 3383707))) (node (node (lf 846764701413228692) (lf 136347495596043) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12819194011) (lf 1116987273641852972) (lf 12819194011) (lf 12819194011)) (node (lf 7181492323) (lf 1103490769484300296) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 7305658332095684329492) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548883) (lf 3473729) (lf 828750302432985110) (lf 548883)) (node (lf 12819095707) (lf 1117012563415990362) (lf 12819095707) (lf 12819095707)) (node (lf 69823350956079) (lf 963869282075738164) (lf 69823350956079) (lf 69823350956079)) (node (lf 6913024039) (lf 1103475377126588436) (lf 6913024039) (lf 6913024039))) (node (node (lf 1269899) (lf 3424633) (lf 8781442903887011250214) (lf 1269899)) (node (lf 10847144912192639614982) (lf 8486313005409049673752) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115941660810297348) (lf 8486466144289054965814) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 69826438291535) (lf 5534689829625983565832) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 99516339658901) (lf 1053928081825431563) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719403) (lf 7084360458003596869660) (lf 3288719403) (lf 3288719403)) (node (lf 14698602707) (lf 1053959967663112264) (lf 14698602707) (lf 14698602707)) (node (lf 9445854497302812229816) (lf 8781397851398063046664) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 119307817394313) (lf 105562444988480) (lf 119307817394313) (lf 119307817394313)) (node (lf 11437260579116744491030) (lf 9150395803058917769260) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6107521051) (lf 9150639020528540401750) (lf 6107521051) (lf 6107521051)) (node (lf 3227925) (lf 7305631306099873546252) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597587) (lf 3244363) (lf 999900282413105174) (lf 1597587)) (node (lf 10805829789) (lf 1053968763756265483) (lf 10805829789) (lf 10805829789)) (node (lf 12819292319) (lf 8043744285419708792884) (lf 12819292319) (lf 12819292319)) (node (lf 1071983720075411622) (lf 1103500666699710496) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 385041) (lf 702645113813434392) (lf 1071957878195994672) (lf 385041)) (node (lf 12416589989) (lf 963853888912949272) (lf 12416589989) (lf 12416589989)) (node (lf 117661100425350) (lf 9150639002936354357302) (lf 117661100425350) (lf 117661100425350)) (node (lf 974931) (lf 6272568599774962565128) (lf 974931) (lf 974931))) (node (node (lf 84023517546404981246148614) (lf 981879282806915083) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16040452267) (lf 8486322014807327686684) (lf 16040452267) (lf 16040452267)) (node (lf 48934106488855) (lf 126451354222664) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304358887615) (lf 891813890416492552) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 120407194837147) (lf 117653516124171) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361651925142) (lf 981879282807144492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364418591) (lf 9372063002007264231514) (lf 69825364418591) (lf 69825364418591)) (node (lf 3277083) (lf 7305766414088694906892) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074084997) (lf 3244383) (lf 8781505947684724785178) (lf 11074084997)) (node (lf 12013838499) (lf 139646433361931) (lf 12013838499) (lf 12013838499)) (node (lf 141300197744817) (lf 9371972909123995729972) (lf 141300197744817) (lf 141300197744817)) (node (lf 1621361843396968520) (lf 1103500667773452336) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 2214731789) (lf 981868290979348504) (lf 7969885260326791331908) (lf 2214731789)) (node (lf 11745468587) (lf 8043744270026546003992) (lf 11745468587) (lf 11745468587)) (node (lf 12175256455500754599946) (lf 1035933474257272896) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1108019663920054450) (lf 7231817306008113594376) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1253401) (lf 98965375221812) (lf 1253401) (lf 1253401)) (node (lf 12953460911) (lf 1144000075715379228) (lf 12953460911) (lf 12953460911)) (node (lf 135804653068487) (lf 1026940568519524436) (lf 135804653068487) (lf 135804653068487)) (node (lf 3187075) (lf 7969885227341442498568) (lf 3187075) (lf 3187075))) (node (node (lf 10477894764999764770828) (lf 139647037456456) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 16711622837) (lf 9150548925446248644652) (lf 16711622837) (lf 16711622837)) (node (lf 14967054497) (lf 1144050653250650224) (lf 14967054497) (lf 14967054497)) (node (lf 3162411) (lf 6125039689778361270292) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1630343) (lf 3457387) (lf 8191237162221244547104) (lf 1630343)) (node (lf 125905692565667) (lf 9371648634557661675544) (lf 125905692565667) (lf 125905692565667)) (node (lf 5570650179) (lf 981884780365283382) (lf 5570650179) (lf 5570650179)) (node (lf 1071985919098699946) (lf 5460866824533992112136) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 12013723795) (lf 819740897712504843) (lf 12013723795) (lf 12013723795)) (node (lf 1351104630041640972) (lf 9371972893730832941080) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15906414733) (lf 9150620994035402981440) (lf 15906414733) (lf 15906414733)) (node (lf 16712130791) (lf 6493992579054663139336) (lf 16712130791) (lf 16712130791))) (node (node (lf 84122774184073) (lf 1116991671687872523) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466515) (lf 1026906484464451612) (lf 1466515) (lf 1466515)) (node (lf 66526426865737) (lf 1144042956669141076) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260681) (lf 7305577262904345001996) (lf 3260681) (lf 3260681))) (node (node (lf 1302559) (lf 1035945568885194759) (lf 1302559) (lf 1302559)) (node (lf 103366039781530) (lf 819754093060210740) (lf 103366039781530) (lf 103366039781530)) (node (lf 15369789603) (lf 1103512759717183496) (lf 15369789603) (lf 15369789603)) (node (lf 3391797) (lf 882806691967041556) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 6272631657866327261206) (lf 1138821)) (node (lf 14966841503) (lf 1035953265466703883) (lf 14966841503) (lf 14966841503)) (node (lf 11732417495893667069982) (lf 1053941275965325364) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 61029808365607) (lf 1103489670777962516) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 24740957921293) (lf 3187075) (lf 909828290939273254) (lf 24740957921293)) (node (lf 12282290339) (lf 9371756720948718764056) (lf 12282290339) (lf 12282290339)) (node (lf 125357547602052) (lf 8412697182392592056374) (lf 125357547602052) (lf 125357547602052)) (node (lf 110621361574202983892762670) (lf 6493920521460625080328) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 702645114753925252) (lf 1116978477548142603) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3154468903) (lf 8412526031313100505116) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 1026940568519524424) (lf 14698569875) (lf 14698569875)) (node (lf 2105581) (lf 7305676339897124077576) (lf 2105581) (lf 2105581))) (node (node (lf 7969714099905612644488) (lf 1035933474257109003) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11437512784544503480342) (lf 8043600165833586163756) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122060489244826) (lf 8486529214475047567450) (lf 122060489244826) (lf 122060489244826)) (node (lf 3211543) (lf 7453223273088327909388) (lf 3211543) (lf 3211543)))) (node (node (node (lf 872488965) (lf 3391829) (lf 8191237156723686408214) (lf 872488965)) (node (lf 10805813401) (lf 126453166243942) (lf 10805813401) (lf 10805813401)) (node (lf 140200551833775) (lf 963869283820683316) (lf 140200551833775) (lf 140200551833775)) (node (lf 7584145509) (lf 1103490771363348516) (lf 7584145509) (lf 7584145509))) (node (node (lf 647179) (lf 810731504870522904) (lf 891817192172601406) (lf 647179)) (node (lf 828759099600830600) (lf 1053925882802536472) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933166964805) (lf 105558754000960) (lf 48933166964805) (lf 48933166964805)) (node (lf 679987) (lf 7231799291609604079624) (lf 679987) (lf 679987))) (node (node (lf 118207768879251) (lf 1035922481624170540) (lf 118207768879251) (lf 118207768879251)) (node (lf 1450033) (lf 864776895999770652) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 1117021358502264904) (lf 52232641372183) (lf 52232641372183)) (node (lf 140203773386943) (lf 1071957875511640072) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10671579283) (lf 125353386082376) (lf 10671579283) (lf 10671579283)) (node (lf 106115288719541) (lf 94565516771372) (lf 106115288719541) (lf 106115288719541)) (node (lf 14967070935) (lf 1053967664647323748) (lf 14967070935) (lf 14967070935)) (node (lf 3178785) (lf 5682272796012252938260) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 7969732118148251156512) (lf 13221601413)) (node (lf 15235113123) (lf 6641530511643681980440) (lf 15235113123) (lf 15235113123)) (node (lf 106115288670369) (lf 9371981916323250487348) (lf 106115288670369) (lf 106115288670369)) (node (lf 1630363545429098538) (lf 134704671424600) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 3288604689) (lf 1035911486239457304) (lf 8781623065464292442182) (lf 3288604689)) (node (lf 11745452195) (lf 963853890657894424) (lf 11745452195) (lf 11745452195)) (node (lf 15772246211) (lf 1144019866924777536) (lf 15772246211) (lf 15772246211)) (node (lf 2023543) (lf 8191047997842755108872) (lf 2023543) (lf 2023543))) (node (node (lf 18143619768329) (lf 963869285364187188) (lf 18143619768329) (lf 18143619768329)) (node (lf 3691421747) (lf 1035913683047972892) (lf 3691421747) (lf 3691421747)) (node (lf 8191327264458147414166) (lf 1117012562409111636) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260675) (lf 8191264170624869285896) (lf 3260675) (lf 3260675))) (node (node (lf 86322065875085) (lf 126452897726548) (lf 86322065875085) (lf 86322065875085)) (node (lf 136902151184537) (lf 9150566939844758159404) (lf 136902151184537) (lf 136902151184537)) (node (lf 2105561) (lf 1103469878763061256) (lf 2105561) (lf 2105561)) (node (lf 3309867) (lf 7231844334202947633172) (lf 3309867) (lf 3309867)))) (node (node (node (lf 79791760533807327459983364) (lf 3309935) (lf 828755800930730020) (lf 79791760533807327459983364)) (node (lf 12148056197) (lf 7895981166252251250712) (lf 12148056197) (lf 12148056197)) (node (lf 15235326147) (lf 1116992771199664182) (lf 15235326147) (lf 15235326147)) (node (lf 1941733) (lf 6051162634893771505672) (lf 1941733) (lf 1941733))) (node (node (lf 7748434236364146507923) (lf 85770967253020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 95119232770189) (lf 1116976278525575192) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 9372062987713613070400) (lf 7449731147) (lf 7449731147)) (node (lf 17114783959) (lf 7969732104954111623176) (lf 17114783959) (lf 17114783959))) (node (node (lf 101715631349911) (lf 864791193341919286) (lf 101715631349911) (lf 101715631349911)) (node (lf 1387137825643986964) (lf 9150620974244193681436) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12691760790363645214744) (lf 8412697199984778100822) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3195149) (lf 8781316788803793485836) (lf 3195149) (lf 3195149))) (node (node (lf 6375612447) (lf 1117010364392734806) (lf 6375612447) (lf 6375612447)) (node (lf 1548461) (lf 819754095744565300) (lf 1548461) (lf 1548461)) (node (lf 15772442819) (lf 1103472078054785036) (lf 15772442819) (lf 15772442819)) (node (lf 3522869) (lf 999900282278887444) (lf 3522869) (lf 3522869)))))))
set_option maxRecDepth 524288 in
private def p36448 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b48ac517581d201ac8ba520b870e01840c5811ca3f707e48fd5137813244da899c099226544c636c91308e371b6438d510d8db24432887c6d9221d183636d860c871b1b741c6438f8dba0e3a87ac07521e90aa603a82a885cb026417244b980ee12e20a6c0730299054e039815282ab01cc0aa40b1812a02c20a8c07302a1053e039814e8c171b6c30546138db6184a307c6db0c1d184636d861087171b741c543918dba0e421c4c6dd07111c5636c87148e331b6438c47178db21c5a07ec09701f9071604b81c4897701dc25d51178dba445a904c4812229481e02c8564a1cb01d4872520589ea1ca2901c74d0e51480619e80d2a3ff19fc39451fd82d608b28d6d1ad00f945a6107807302ea45a28fdc08f01ca07240d551f98bfe00ea8fbc2f723eb1fec3f3c8870fcd465e06e9196a3e713d488551f180e6083c0be814ca3df1024341830aa3db47b40e581c91ef147b67cc81cd1fc547ae18d80df088e0d323f6c0f707f11f663f687d8a353080c0368395235147a601b8124897b01dc25e48098f422022406c3ff07e91f4e28b85a28f73216c406446b8f721f4a231c46b0e42118a41ec80f10791ec644f87b08ec3006c3b087d2a3cf038c0ac8132a3cb083c06951e388f2127a3c6c05921fd0a560368294811301c404440c78f1a031a044c587011145e606b9178961f2c3c05251e186ae034a3ccc87d0f31477e223822aa3bb02448ce51db904e1dc28ecc7b31051136e23a84daa2fb45f40635159863e45628ebc829106b228441a51d581320cac069478780d2031c3c3889f0ee20204003915aa2ff031c8bf8134a3a701d419680d2a3a3111c59e51cf8a6246728e6c39522cd472e01f80a48fb71dd43ed51c981ba13ec3ae47918f22031a8e3c72d084547160638787113e1dc404051c380d2057c09a44db8cb6136a3aec4c900d21d728e0c787018d456e8ad82949117228c44586c0a37b01a48de51bf8eea1fba042c069010946f6021807ca377057c06d831922cd46e60349176a36f01a402284cf00fd46d62238350a2cf01a48c3885b0fa60a4c00a800722cd461e03487790f4a461a8bed17d0531202e43e880aa3671e843da516f8036031c8b787588fbf216c3ef51b180e608742a6814e904322444104831901e20c23dcc85b0f712c3e58780c68f131e240635171818e45c40d551afa34e11328d6d19f045546ae3ba8780a35303a409942d181220b423c2c7df10b61e128d3c89710291d8642d8760912f226444b478f8f1e031a8d2c84d10be22ba41fc8a3107d468e0ac837ca29f453c1bd48a5914e22948a947d7913e1f5a8d0c5d50ac51f3e44887cea33f1f0c3bac8910ee9465e0369196a33b01ac063917f0275466e04682ef014946663ec87ed069d447602a911ca32f010403e477f91421dfa8abd157069d465645087d8a2fb45f43e75193848211b28c5c06d231545e60fc81cb018e028c587c787113e1df2415c0d905de0d3a3e5c09500a602c23b1cb0f164209ac5ba47578f961f4c3ab87630ee220bc8bc478b8f16031a3aec0c70f0e1e2c3ab875d0ee220ac8bcd1790101464606384ad0f16463e448882aa31b1f4c42d882ea317093414a518988ea14fc259518780fa0014099518581420d348c1c77f0fdb22843f651818136034a8bdd17b018d1e8644887a0a2ff1e848bec8910f1545ee3c6911902651fce3b187f2a2f30024256479d913e1e728bbc07d110b031c44287708f6f21f43db5163a2c61f2a8bac201026545ce44f87ca8f6722843d94827913e209a8b8c7b322df22843c4516d8f6e21f441c516b8f7e08b28b4c0ed02991e8e3d1887d0fa1459e099807d22cb1e748b1c89f0ee145863e0879591421e52272c09b09c9457e3b187d2a2bb22a4439c8a310e5456e3e980c70ec61e3a8acc24d0525455e06387eb110b227c3c347698ed22212403cbcf0b4e2f7a3b6c76d100d1dbe3b788a4a2ab05141dc51538dc21cca8a8c70d06fa453e44a87f791461fda8a5c6dd22951dbe3b788930e1945362058728a2970d9c1c551498dc21c328a3c25700754516376873287b3100408b83d8900320443fcc8a710010f6636c836907b20e2a3b3c7f908961d9c40a5143914a229c3fa514186be0df289fc12f0735223644686c08f5b1bd43a1476b8ed61eb2389c6d90e2544f63b388050735211e4538846a2770fcc1fa837505c944e644c87f8a26f097c19b82e4a26b04bc2a1434b869608a4226513386660b92898c74b0e2944be3768415073144b61f983f70132095419a82e4a25710ac1f951298136120427251278dba0f3c2018388a24b05d4076811c8e371d4438d5123869e1f2c44f87eaa2430ffc1fb511f880a1ca225bc07709721c0c25b511d80e20624044511b905a446643e87a2a22f0ff41b4838884b302641fb425784ae096436b511580ee12da889c0f30a41444636586d10ac1443e3a9871aa21b1bdc38c456580e2065c044445d88ba0d6a2afc5650d9a157a885c5e30e5144262ec8728a20f1b741408612a20b1d54394510380ee11e425c510180e212e287fc071011143f634186c721f7103439450f9880e1ca2431c8a310c543de36386830e5143d631790e4a1e71cc4878c89321df229c45250ed8dca15d438640fd81fa0712875c6e70e1943a638690e78d720dea872c25b06660aa2871c34705e5) (ReplayFast.packedGroup 6 0x9de4fc8a47012602443aa899f147a198451b9307127a22d4045808f011a024413b82dd122a49042d492cca60f023404892daa5e327e45238093012219e49788a3ca60b02bc0de81f2a5cb1b842f984e10b3a4b9433753038e0e159a980c707076d4b9634285ad0e5d27861af84150735271697289c50aee278297fc4030e514bf61b3838ca5f7100c1c552f990e21f8297bc1bd25eb13842d152f385ba4482978ca370cc31a2433052ef8be619ba976c24108cd4bae270859ca5d313742ce52e78bee00ea972c9f92292291a96cc8950e194b4e36d91fe84ef17cc05787210e3e0b7433a83111f1a137c1448277037200ea505c5f70bea00ea4fcc74d25b2282c2e089f925b2282c2e092d2a5c70ffc39452e1837a167a96fc5ab13c1469e8d3844aa5bb08dc06952db868e0bd2969c4e10b424b4c2ce52d98b4e27824fcca3713f21d143a092d5867a1aaa4fcc6cd0d861b7c37f86f513f2290c4f085a70ada282c386859f112a21cc96a52d78fd20bda969c6cd0e8a1b1c33d92d2a5ab024c0488661258a1a1450f87470cfe4b4e1f38728a5a3103c22552cf85ba19c2966c4e114154b2e16e83f0a593095417252c78cf619fc51b8a1f258b024c04892c0a5870d64232473d8e7a0fca960c5eb0cc54156036882f231e457c3c58011052940ee04984ff1065404e23c9114a0234044100903aa023404c808820920a9404e10382030416404a81dc205040640ea95fc77f10514af623a84c9257712b495cd1db01014ade10980d2a23701ac29f888d223604ea95ac79d0ef94ace0e780a0883f0c6c223841ea563011406e84cf01014abe2fc866ea55b0c6c223878f0f72107a955c045098612b48ed807e9f334aac77780d51f314aae06d80d71d1d4aa619886aaa54f025c2e080d300520712952c68309f14a8e2fc86aca54308540bc814ca53f081c1ca8132a53b145c2df859ca53711e494cc5592229490633c924085a70ba412582d2a52f14d409d528d8aa205449469114a52b02bc0f8523d8d5e48f435651f98c0247e2949c6250c561b5a929c20524a54a46197835aa51f0844122528d87420ea4945c48509061b5a8b8c091064245c2944c40b07114a1e8b18294a3530e548d487a305254a161ca80e322b21e8c099526983ca49a2941c0ed02ee047a940c6cb0e2949fe1b38388a4fb11e493dc551222949e6039821b01a549de22c8728a4eb1bfc3a685c50e8949ce0bf8244a4e30cc41ad526f8cf619d2400c801089149b62f9860aa4c3110c2009260a4d71df4051526982ea09128f2c07323c948de01f9236a4cf035401f807ca4cb163c0d8526381d206aa930c36f07ed497e21480d2a4bb0cbc10f80d2a4b7087c90052598d5e1ab492bc5f90ce9495623884aaa4a7140444f525181da0552927c21b00e64802926c14f006e4452925c22d2493028c3bf87c0a48f11fc24f52458632186c359869aa487156425d52418be619d291fc7970f0148f62fc8638a4771e8c14c519fa33e08b291cc73f2451472e17691caa3931dd43cb87a1239201fa91bd18500f948d61bd87f710261122919c13522321d7a918c4d10109448e18c861b0d66448c14a522f826a48b63ce8792a45714fc09d516b906645aa914c33d0d5d489e01a828aa44b044c139803aa44714ac08652218a9a054a90fc10d0f321d7a90ec4790979486e2eb8712a4331b7436c83e2a42f1d943fa52158cfa0c2a909c21b233303b40a6430d880207ca184c30d0e4e0c22169c31723320b4a908c67b0e51483e39f833d0885483601a80f707160a2a8f4c77500f91f6e3ed807ca3cf19f418751cb8092092c050878505a54726086856b0269470e40c844a88ff11fc23e86d6a38301f48b291748e6f0cf439b8442a3771d3437f85c50e8146d63fc87f49147036402482ef11450eee1dd814ea31b0e1c8c4c061024546163b9877f014545f63c080a2a2b7057c8ba43bb8e0e0ed21d9c3b30d9e0eea587c299231a12b2453c02523d1228e046918491430234587489f80da456a44cc06d22f9224604991c88eaf01bc3ab488f863646d226dc09309b5223627e918884b3025c12c488983f6479a443c07701a522060fd91c290ff07ec8dd487d811a472a040c069010101f6034807c810701a4041407f80d201fa0d5c08f03550a4e0368292814b023405240a7811a029a169c09105a506b604781ac8363023c0d844af80de12ba256c06f0959028604680a089b3024c26c44ab80de12aa259c06f096512c603784b0835f023c0d7429780da0a5a14dc06d05350a660368298827701ac09d413580d604d209bc06b026d04e60358138826701ac09944d78126135a051c08d01450b5604882d490d72264446484b9132212a402c89910091eae44c87aa8fc7228c3f1475b91221d6a42fc89110d51f2644887c88f2f22443cb4833913e470240dc89f1065206640d88188fff206c3ff47e990361fa23d7c81b0f5d213642f884c9087217c4214877910e21da432c88710c91d96453876490e3229c438480f901e2202437c80f10dd2176407885c90a7203c4294825901e209242dc85b10fd21b642d886c90b321f442c485190fa21423e2c87d0f891d664508758903f228440f47c791421f1a360c88f0d811d9644486c080371d9400d475f8ebe006a3adc75b00351d663ac801aa35b036c03491aca2b3)) (q (ReplayFast.packedGroup 6 0x4514a01c4492803206445853ff803a00ac33f868305154bc620692f0a7fb10040de81eea7f71fdc1be53f98c3a3f229fbc40103e94fd69f7849e91e3237c9f788da917f23c445f53f380ee01cc03890331e6e057c83553f191be231c25388d2a2631bd41f09130a7df01dc03a93ed8be218e29f5c6f52261107e0fe841ea7d30c6444f47578eae0a529f3c3ff07e54f9610a8551030a053a9f1c471097e12aa9f0c24927bf0c9c14a53dd80a643fa9edc0e5039a06b29ecc7010e854f5e05893d588021ca29e9c5990361471e1058329238d1e1618b8784a7a30804074813aa79f01ac104878ea79b122436b417582ea053a9e5c31f05354f2619682fd04b60b924fec207027510fe21f927523761b9c21c85c527922ce49a189fca79310fc373927508724f1e2d58c8c93fb0cf44fe85a7191a27ac4f393c893fb0cf46518a11142a4f2221fc74d0dca1b9c36f8c9913f627f49e38d830b821d1421f93c98882034a9e3c6e50b4e3542983c3c508cd25661fd93069207240c4ac8a6d02122d724acc10502162b2a481ca95163e041c61548bf916e233408588be91e32564478810912052566083810512b14f161fd8728a7871bf43a0511f8e0e1b5a420c755223d1af637d83cb0e2d181e24886bd0a5e1aec35f8607272e0df235ec841108a21943ff86bca7830f0c98a53bf8a2e16749868566a77b084499853bb8cba457439753b987ba4e929dbc4e109f14ed62f8860a861f103434180af061d4ece20a844aa4af026c04c9256a7633c2484d84c321394ebe849909f0cb64292984c6f72749219e9848866a75b09e41c85287a50e02029d5c8d10b5224827d4c2ef1f514be697c82f2a753026c04b85a0a74f1bdc38a53a58ea61c529bbc58526ed4e8e121846ca733026c04c9241012a00cc00f867b27314e863a791fea6fb025404b937c8cef1abc33b539f850218327e9cfdd1fa6072c7b8539d8af64e6e0849150a733127c27c539790ca1fea9cac27d06114e4e1af810506f93f4604a809703e523462038095012e23427c9c4ff0d3a216c3c7495d8136025c2e085a0920f02647e88907039607347ec49079fa2025404c8f6d03923e4a468c24103e12306483895d1182042c468495d820e04144ae4907917623d408489069f833efc7b181cb1f8144fe379913ea72324842d589f0a71f1a0c187538d8612252a9c5c921271316a450d504782520e6a7e8c0950132025c7c69047039e3f429c3c03f257b13ec95e53858dce4e1289ed13d11554e0e9c1839aa70b0e6c38693838eda227297fc6dd25fd4e062d38906a6ff026c04b87d2a6fb101c11e81f0a6f71b748a65379812a025c0f853778df21c5a9bac86b1155290e2028a42a6e717142f245898df216243a98716a6e3097412f86d6a6df1b5c12f83f6a6db024418b878ea6d713fc23a862309654da6074917ea6cf049c2725365812613f44195363864a082c3c5536181b2037c73e535f82320e429a8c6e90e614d3e10880d2a1d3112c40988150fee225c874405780ae43fa99ed0450422091499e85db269e1bfc98f534f8422176c9a183e306d2102c22180cb019e0ce419a83f703b206e41c7827f04e60a0401d9351269d4d7698e8d74a69f4d3c9add35726b236e43288d2aa6b3193c3258d36a6af191432486411a5d4d3e9a79352a6ab4d346be53539b56169c6b753518e0617ec31a534fa69e34c431f8d42a69f191c3218dc2914b2294449534d8b4e36da9a5c5a71a4d4d262d38d1ea68f191455e53459a0e191468546b980e61ae29a1c51725c14cf6108904507c60da499e8244a68317ac303533d84220cf422186ff08161b7439b8729241e19ec99e933fa662034c04b83f6a67b01cc03a80770ace1aac3688638a63b169c6d751a7a34e43aa822c6f92639409e7bd81631ec51ae603b855e873f411430d9026872f0e5c35c839ea6770ba416853398b32135a3c2c2eb01421e1416853378c5e0aa299ac7830145498e1009262a63b161498e51838092460a999c67f0c15488e0279222a663026419a80d2a65f19ec338532d8bba1ca22bfc52b0afd4cae07180e91ec94ca61bb803aa64f1d643b951b38b7e44a28bfc06b22fd06ae07181cd040206ac8d98134a64b0bac12682d0a647019401d532184960bb4168531f8e9a1d0298ec7510e254c6e2fd87050dad1f6618b834d0fb20b4298cc5030c3212b28c1c2ef014a460c1a75317842a03d40aa531586ce102c1c553138cbe4c4620782cb07e14c3e89c8814a60f10941b783f0a5e302bc0fa52c7a4ba11b2887c58b0e35291e2c585e494870d642364a3d87ba443a51bc1170715287e13c838893f31d4c39441278a2e167a090c1270042048245ac6890e6109de13b88b4927b0f4c207846684ef09dc52186d9080224f44cfc7510e5125ae19a8442927b28f420089f9148e0234048871f12d6287c34092f10cf224f443c8877146e1fa4456868905ea27e4523827714860cfc1a3899f07ba119438a840f0dbe1cc24b5c683127a4b1c38f8a3d080209dc521808d012221e43f482f705ea4c1c135833f133e25ac12083d308d94c3624084b88d7b0dfc35e8606a61721e43f490e2a6131ffc1bd52df84461792966c3e10e2d2716270929c922b0da41fb4277947a09dc3258a1e84ef271444a87e310e64bc436d82770e52100445ad2df1229) (q (ReplayFast.packedGroup 6 0x20fc2974e7185f639c40529007099214fc1048501019e01d403880671d3a50fc27384f30bc218747538e771d36223423a80d7105220b48c7883510b21e2c26c85bd064e196439586ad1d59401e03880731d2f132474b446188c249da801c24905251c468378193093e41ec0918711070e16343068ff380ee01cc36886cb0acd3fbe345841526a139c681f80a505f6177c738819320f539c603b940f09e2177c39485e11fc201c403b8ea500e63f2410484e709e6401c7bb809309fa39c47ea807100ee3a9406d80731f9201d47f780cf00ce0fec1ff83e706b6400c7f98395255939c60af8e70a083057c7f0503fa81e029403b84f109e640fc7fc90411f69211642287ff0701410603880771e6e03542f085df27e641ac39490b5246e414281fc4e709e201c4a0780a505f616b403984c91d423aec79c853f0bbe1ca483d90b50b0e3b4c4f9c5a10b3227ca804c6e50e1939c606d9236814b39c42648e7100ee01d405284d121510296738807700e602940c5c4d1208102960528e7100ee062c79ac4d12171062e17d8e711e6a16b403b903f02c6057c8048e6f20f2062c847910aa07f0c6473880dd05f6082479a85ad22ce47341c984d100ee402473790d1031640fc394908f89e2402a81fc0cf019a1d543a684429e6b50d4738c07700e239c417d807700e240fc7ab8df30b5a3cd40c584c11ea213c43948751211d40fe17d85ad1e6a062c35c945309e21314a29940f00ee01cc0388ec10e5214d43a8903e83171c840c54f3580ee01c4848445b8eaa1ca422d85e4814b01dc03880a51e6a424675284c51d513cd605284c900ee134480440a585f6029403b8f3528661c842d6818a9e6b1c842d68f350317062c2f24f3580ee01c4738cf37098a3cea052c2fb0b5a1ae403b807300e20294a1a8f371d763cec6f484bf1e6a13c488581a5287a3b9a052c2fb1ce2118406782b706b61d442f182e7014a1324847c2fb0b5a1ae40398071098a3b1429f903e814b16b435c807700e601c40528f571d8214d481fc9fb0ca227fa052c07700e6402c27984d1211e41e48208fbb01b6057c02191bd23560292805c4cf09a2435a738c0771ce2503ca2784c91cde13347334e718b5a1794394845f819e117c341835a85f74dec26482fa8bb300a400e8409081a047222cc24d113d113e18f932085f7402c81f937b1ce21764066807700ea01cc2ed9091218e410485490791cde036c0af81fb099e435c278872905f642e418c887f239a0e4c868844f241e18dc86f861b0d6628ea17dc07708b20adc847804300ee01d485480cf00fa1dc43b991730f8e0bec1ad50b38c364f8217dc24905ce0bec13790b30c86462e18f918aa12313449bd49a5949e0d1c4d24e718bb201dc86e90c91ce2133486c85e5031642422ecc0770992176426890dc8317062c014801d070a079c08e537ba07e4dec03b807300e217642ed94491e6e3aec79d8ee7034a5044a1e937711ce15dc4665449a07e01dc038944928aa5116a228f56a47f007491f5455a892514e03b807128a313142658f4ca89f01dc0388df31bde12fc6f6544d9be613146f7544b805200740925449a01640fc9bd8029003a13c4a079109070a1004092540f805a007436d849ea6f701dc0388f61098a3d62848c4f10e5140fe805807700e200b400e903f0baa177c79e8f59032613048488f52a0f741bc9bd5077a81e1ca2821c1bd06de0fca81fd00b207e130c03b80730baa17842ef90c9208641ec738819302be503c4668729092241da81fd00b0baa40fa83bc67f11b541be016801d0cfe127a81fc02d003a40fc2ef907720de4246848849ea0df064c0c6906ea0ef178483b50918cfe4dea81fd03f00ee01cc014801d01b613248649043032607ec091811f070e071c848919f237940fe0168029003a055c81f849f0246047c36d867f0bbe453281fc0730baa178481f815f20ed511e2608f34a88b13047a85443912a1fdc8a048d58b4e2352a20c56b1199402ea20807100ee3a9480584d10baa4022a20c4c9288148de0e59236a88301c475584c500e21754754543f811a024c73b84ed1d4d093e128824f0ec950f60b0853711a5287650e8a40a87717c43064a1d8c92193c50e54398da21b2c2b1537b80520074091937b023d45e60479178a86f0c948e6463b8fee0e0231bc63b0d9618daa1ac0772867134426490c6a863004c259523f83d602c285ac029003a07841fe8124a16342c417590b4a097073c91f4f919f22412c0e68f969f23073c0e48f90a85f01dc039901b02b63f82a16c6e10e5d50ae270866ea85309249f451d7a3ae135aa13c47509ad4da61009368a84b033c066844f0885508e1ca917a9d93508c73e81cd1d91508e0e781c91cf5006e00d8831096548fe051923f021950861e59406a577006400392baa82701cc0389412a83f1bec1e393a4a83b1a04394523586be48d2955c4712555417e90b837aa047103c1de4effa0463bfc0af905ea8331bd4a0c541b903e124a951c639254618eaa0cc74b0e255046a08807300e2505e79d81611d75504ea0694131d4201cc038941582b23aeaa09c073281a50460388ee6a81f00a400e811f0816048aa06d40d02be05947e3540d9fba056c80b496985361e8c09d491392d24534489540b82be41baa04c3d70245501e03a80730df60dbc1dc5405882a) (ReplayFast.packedGroup 6 0x22fc0fd830d0a621e043d0813493ff11740c580a5020201cc03885e10bb63cec0d186b91e7a14cc46948bf80e201cc22e8ebb03160294080819d1dce50f44698f3b0a7e175479e445d8992062a0f4c209035714fc09a418b93fe06ac03b943303d206ac03b845d13fe3cd44ff88bf03d202940d5818b09ce13440ad80dd00ee01d403390a921b60c648cb87710bb643741049364831701dc039818a93ff17840f448bf83d206ac03b85e120151e4e1a3844c88bf090c12083cf117d117622f879308b91f6e15b860c88bb033c88583ff08b91e4e03b940f050d07a60d580a500ee07a483589ff20ce28b403b80411f2e03543ed917d00ee3e5c06a8101285e1e4a3edc0771f2e0354039901b00ea418c080942f00823e443ed90731477081ca1b47db80ee0fbc83287db05da0adc82e47db80ea01dc831824d063e03543ed82d093ff029403b807303d2406c071807520c604040d5942f232e0c643b887d70f3a4a7c83989ff14763e5c7c883ef264a419251dc1ab03d228b603b84cf09e641d24ffc077020250bc03a9063232e1dcc3bf80dd008227fc267907493ff01dc27980a31f2d263e0e49262931707ec06d903e91b700740f1898a83d307a40fd81ab014a01cc03b816501b60104267903d00fa13cc3b98f870efe0c323c9c04123d10a1e2678e6683d306ac052816501b601040f491e90f8507a60d580a502ca036c03b807500e608b40e781e91f4e3e447c3828707ce0fa47db92851f550a1e03b80a5035607a40e7816502020a1c27884cf1f710a1e03980771f0e382c03891090e523ef42ef819f1f761ae43c941e98392071c0b2807700e204040668073005213cc27584f5131e07a40e2929d050e399c81e9109114243640cf90d70f2714d4469428789d601dc26682870d8e39bc388c5d50b390a1e00e84f509d602c4080807300e24424450859d033e1b5445f88cd071e124414388da83d301dc71790591142133482d41ab80ee01c405280cf00e637bc79b8ec101c61c440d58f5703d23bb40ac81fb026a1e843e1879301ae037c7468f29114213d4230830506b51e4e038807700e63b040fd81591bde08b451681cf11423a32186c1cf0619108e048824d0eb10c3606b80a283d301dc03881ab0bc23d5a0d5c07100ee01cc760856902ba07a429585771e9a0c340d5807100ee01cc760815d0ad204040668029033e3fcc4698ed90abe16fc0e241aba0de01c403b8def03561ca42ee87510d7227fa0d5c07100ee01cc76080e300ea3c3c0678a3b026a1e7c3d291950f72457c0d58ed907ce0fa47a18f1f064a0e54211824d05aa0a6c39586910cb218543588f5a835701c403b80731d8206ac2798e8c861b07a403b80710a563d3483780731d82057408084f31d461e4c1864ea380e201dc74681011dda07d406b8a2c8f2715a403880771bde077439487930b5a1ae411f88d28f2701dc03885dd1eb107a6038807700e63b040ae8569020203340148ea50f263a340f48ed9038a076c75141e980e201dc0398ec102ba3a943c98e8d0ad237bc00e81e901623fcc4ed868300ee01cc2af83ff26593fce038807700e63b040ae856902023bb40cf81c9116d07a6038807700e63b040ae80e3040204d43cf87950f661e4c74685690202071c08681ad009e3d342768f550b323d640f48ea3833e23320f4c4f700e201dc6f781e926591e4e038807700e63b0407187931db208049178a4e8f27011c038807700e63b0407180751e1e033401481c5038e04343c987970f3a1e0494f81351e8602d41f780a11d463c7a752c56900ee01cc4ed85bf0abd293e02381cd021929063cb87b4947701c403b80731d82081c1008f4307ce3b62516c07100ee01cc76081fb01c601d47878a2d045a1f0c3e087a10f664a7c7a183e723f63b62516c07700e2073c746898f803a071c4c5c3ff016123c60e7924a8e2301c403b80731d823cdc05281010e223bb40ac8ea50bbe23c42c5807700e201d478780731d82263c32786490ca2289c51d83c927de4b4c7f9898a931f01dc03880751e1e01cc7608def149e191c3268a41145a0f2433f93ef131e1ca47f9c6fd072a50947a148f180e201dc79b8ead11ce1c3c47286470c9a23c2752c71100e201dc0398f57033e510250ec04701ae412a388c07100ee01cc76085db0bc23d6429a8f5685f7187418c80df20aa12cc009801927d102968028711014a01dc03882fb143a17847764a1d80e2176626085e11dd50bee802871100ee01c417d94471e6d0bee83d90050e22029417d807700e2424450e8f4d0bb23a92450c5df240917660c9807700e2177c4508e8d09ea1ca42ec923e9143177c0c981ff01ae012c83b80cf00ee01c4033802b0d0619ec27482e51eaa3c7c27e831f11423a8e17582ed1e520adc77d4a1d8e2240140388a1d09823a8a50ed07b0e22029417d85ad005200740c98123070e18741eb858d1fe6183c50e90b580ee01d43818638a12301c4014801d0dba376c0c98122a11f01cc03884c11d7d41ee802871100ee01d40388f0f09823c32802c4cf200941e61ca887ea07f057c8cf807ca00f1dc403e500580ee1c4426490c1014a40140c98073207a00a400e85e120ea057c756940911cd3ab632888e49ce316e442e87a68e2340fc05282fb0b5a00b4014801d0e2239c2753c07300e207fc1048eb09d37)))) (q (q (ReplayFast.packedGroup 6 0xfda7abc33701a53d462a590129e9b1b3c1f84f4784d60bda7a1c66114693d0638a87130c6a18cc2a59013055a183a79ad2c504d64b5c43c497386de0ed24aac95512e619fc326896492c325842d3895a9e4f0f749f547e990f21fa417a4f1387fa0fc2776c3f307f20ffc89b4ee9804200dc24f4ee38da618e2770c5f30cf2183276ec15f286d3b2636a83b89d5b115499e4ea786d20ff41f94ea588e212ba751c15324a2069a745c2e923d53a1e19b866b0d551d5e95d87569cfb09349e54e2f8b96049a6fac74d0e891bbe37786e50dd6373a69ccac90b52299a516c64d0c8e19446dd49ff93ea34ec3438d4093eb1a2c3448d3493e74d1c56149df983634140858b4e931f18fc326864b1a71257e69893571a55244e038920091db1e8c09c48e7830a4f7246dc249064a0a4a461c055250522fe36b847f0bb317f401d453d88860fec1fb453984b644ca251c20f24d1118633d85ff09be19ba1d8c36702450bee31b863307621c0c0aa425384a60aa2128c2dd0615067e04780e9040245ba0c5c8410489029631193de80cf062c0cf8067099201cc03884c51d89019e0c584c90baa17840398071033e062c0528ddd1d623b1c75384a31212094446180671cf10946280807300e213cc46d8ebf09d63abc2388ec301ca07242cc84d722da06b2033c07300e2067c6ee818b094624242f085d51d8e3a9c75880a501ae073c1ff8071033e01cc03a8eb5031618742808ddd117e033c0338eb328523ae4230835a80cf01c40cf807300ea3ad40c5861d0a0222fc03382b71d720bec18c93e90a7a14e4063889906ca094436087c50eda08bc223839a894713c4847428f8f021f24137419f83161324251819f014a062c038828f02b2176246ac6c70d86159a3b7c1db03890a3e251828f033e062c038876f11ce161446985d50a7e13047a9476f851e3ab2251c28f033e22fc0c580a509461dbc0ad88d491bf167c27248d5a81e00b400e849f20de177c46a85f127de42d4387858c91ab01d403888d50c3a178477048d593be042408389128edf22fc0cf88d50e1e0a3c0c5802d003a1dba46ac28f005a0074473849f11be4fbc46a48df851e239c0cf858d0e06235632488de894702940ac828f033e22fc0c5802d003a128c387876f8b0a4fd49f844a3814a056414781fb033e038c0c5802d003a239c24f858d119a14c409a87a710ba1dbc25185010b4e16e23b7c6df0dc64fbc46f44a3851e067c052815911ce1634466802d003a127c2b4818b00ee01d4386889321de128c476872f0d0a18dc30c88de894701cc37f85c527de4efc46a445d8ede1cba22dc04711e10f9e3e68294851f062c05288bf033e11741f384a312be503c0cc815708b6011c03a8071051e3b84252c1fb01ae23c2147c09d00e2019c1478ee51dde4d8418c84fb08ea129410485d51de51296033828f008e027404680e300e245ec25283950efe108c77480a31dc60fbc764428f808e023407181fb01ae0a3c186495f8332055c071807500e213cc7478e7d1d02024c27d895f1d0a0c64516853f0baa3a4a4afd40f08b5128e27383e6851f1e043bf87a1094a04d406284a3051d117e2cd81c487cf11740cf88bf014a062c22f898f02ae06644af83e701c617544f98471009e07ec03884eb13ea02e428088f11d2527d603a807100ce27d4783828f1d0927d60fd80e300ea01c406f88f11d0227d474949f383f601d40388f0d1e4e3d4c18c80df0a7e14048bf498f8316067c22e895f08be22fc0cc8157014a038c03a807100ce263c4f984fb09823c347758f271e820c640fd80df284527ce03889f2931f062c0cf845d12be117c45f819902ae0294071807500e2019c4ff8eef1e223d3c79581fb08e2013c06f8319094a1ecc2118f2107de263c76d49ff93fe37d439287210e4e00741ff93d69beb1c9c27c4a2d83f6037c8bf49ff831622fc0cf845d12be117c0cc8157014a27fc0cc815708ea13ec260807500e2019c7868eeb051e3a2a4ffc4fb01c601d403885d5114237d46ef8de31bce27d6104853f01be0c648bf495f92be024c03884eb13e713047a7495f811a01c42608e8a9213177c39448c3811e02340488071118639ec1f48e829187023c049807111b613ac76d44a58f3e12943c448b785a21f7c9b644a5894a04d222fc45d033e22fc0c58071116e116e22f85df0d06116a45bc4c11bd9117e06783db06b5116e06784610e520ffc1ad43e780e21304775419f88ba067c262818a833f116c03880a5020201cc22f819f1de201d478988bf0316230c1ca8f4709823d442798e91039e22dc0fa83e703d9230e46188e507961944473445f88b6062c05280e3019a01c401485db0d723d8410485010a7e07a446987a7047e217448485b90b1e071476e81cd0b323a442758f5c88b701c46f988bf03160294066815702b23bc422d8f5108be09142f185db0d723d8429f89db021212444af89f50cfe453222dc18b00e2029445f815702b23bc40388df3019a139c2788f5d0bb6442c35c8f6108b614fc12281dd13e63b7245fc0a500e222fc4ff8a2d02b6057479d4a2d93fe062c03980711d76131c81a49ff917e029408085e1282522fe038845d031622fca23428f808e023407181fb061a035c3c0877d0f421d6c419828f026522fe052807108ba13cc743804700e63aec07189ff1dce) (ReplayFast.packedGroup 6 0x548e1e5871892d70fdc4b583f2aa431ba468a551f868a0d04063551d86560fc2a8dc6890dda1cbaa68c42b29a15466221913aaa2f145ca5d55158596197aa89c3c922a954462f8860eaa1f16b43a2550d86be0e6aa85c0590585172e2e59342aa13019c4dd5507a3ee0deaa6bc67f004a02ac24e94d6aa0b0d7c3738398aa070324a5c550180ce231aa7fc097004e5382a7ed32907e153ee015826105be034aa7cd1150c6d53de04b8031292953d654985a7151d53ce9fa8425036a053c1d954f1837244b2a77c5f70c1553b62f786870cbd53ae31c8633054a1ab2a74c467056e11a2a73c21103dd53963288c1ca9c731843288c1ea9c30fcc1fa80992651537e04b809907e953760dc9494a6530dd499454d187ea0fcc04c86cf29a1536e2158466a9b337441a38beaa9af139427c54d5868e1122a69c32b05c953463a7842b22760fd4a67c3370e8519a61f886690dad45860869161045953363a7842b0e89532e36a86cd299310e41db54c78dc24542a62c6db06ea17dc36b54c3855a1c52989c5ef0d224c4c9a854c18e0a0a9c2f88634a97f527c2079403a8061cc2a5ec40f293d52ee88a8638a973034410f913aa6e732141a3937328ad52de36d867f27a952d695984152805527e37d836f08020fc41f98539036a06e4a4f5277a4ee1f92a59c40f27e152c63f38817089152be080822303dd52b61b7843907e552ae1b7843907e11136409844ca87f2564212943ea8c71fdc424542f8e9650ba6dfcdbf0c9619446964dbf9b7e193c69e512b87f644ac3a79462a95336b46758bdb1b423284a53c34704d648d2a52c1d90389528e02d80b0a9432274875549f877a25cc1e6814ea51b0414113928ca93b2f7ca118ca4a937329467784151b6d526638285fd0dad525e29c83f0a92b0fdc1f9833505c9524e1af9150a9231b4c1f8548f82024502a46c5f704ea1832a45c7030dad4e5e9cb9340a913037ca1448bf8e0a22faa43c5a918514576348940f22ba4d42a42c6d906de1bec36b5483a2724f32a40c6cf0c7151fe22183f0a8fb0dbc1fc547b84d651e620a9234a87b0cfca1e54778b4e33baa3ac5ab168951ce2d58b78a8e3216c417546f80ca127aa36c6910dd21cbaa35c35f25b3222c96c53f1854e4fc2873d13921cd51a617283f0953f041c54f54678d861b1431954658a7e3df2a31c42b1e9951862bc8606a8bf0b2c4ac43c786de256421286fb078e14e41da545d886e4cc2a2dc1c1087a167c3668744a5a3088c968545986be1bc43b252e78c26183424e92e6a72f4e5c1c0485f90be1e2aa2bd403256551561b794538e0a0ee2a27c6f90e254f2e2f8870527955126068824490cb17ac1af86ed279a1fec3fa88650eca148c9a0544782122992a21c26b229f453c87554418e1a225443187f7268214b41c05409880206f4a04530fa61e0e02a1fc53912e550f6111844ca86b15dc87554338df60f2c38a542f8dea1d02a12c6852565508e13593cd86be0dea7c3c4011f0d121e24393cca8230fec4fc540f8bde1a4432e54098b3e1b1c39453f587f60dbc21283f2a7e31c144b953e5847e048a9efd39706fd4f2e1538638a51b105494653c38a3e070c2cf53c188721c043a2537b86de4c6a8e1d1c311614dde13e830a9e9b3d343a25373990a10546b0536d8a1614246bf514f86be453a9b1c6ff0dad4d8637b863ca33f10148cf463b8c761c329acc64b0c9e30829abc64b0c9e2d4a99ec64b0c9a34fa99bc3c507654cb620289f8a64b1d2c88d530580ce274a4cac06713294bbe20a91a6a5cb050c2af52d7806e009409152c58d22367a4cfc6d9133d4aee28c803aa35f46bc38652b38dda105439852a78e9a4f0a244c48908f6182a950c5f10c654a7e1db9297842a03d40e2528d8ece4502895c42b22554a162f89282a1c316c48704d6b9ad635ca941c6f70c65438625390e09ad71a2c6b55277a2720e02934cc05082a2fda928c6890d2234da91fc6890d2235b291bc10b021229da917c6890d22316a31dc63b1129489601d8377241f146c36b520d8a36052498151fd8216042453151e9a2824c3c2264ea39d460692895c74f225527e636c89f8a3531a1c6b848a5914a1c328cfc359062527d64fa8d3ca337510c87551978cc21a248bec877115a1cc2144c49d05121842800cff520021cb47ff517b8d164d428b8c06712a545b65aa864b16a5453613e860ca26f019c47f513380ce26ba895c7470e8a1bf4743511b8dea1d1286fc3370d59436e33d92e4a1b309fc91250d7830e4a32868c20322e14306076920c88b7035c22d478581b21e1285cc06d26c542a606d91fca123082488d508f84324a9a83dc32523513bb63698eec9227025448950778cfa0942527c0e5149d41d6024919a884701b4211500b8992402a839c20527a541be1049296948f08fc52350678c824d62832c32f269d418e3a69372a0bb011c959505b88024c1282cc32105a1223e06f888e89b713ec26d488d80de2232825c21908bd28de2058a36861b011c1864175841e05d281fc0f527c940f606e9360a0370cec99b5005882a45127f9c21f241d3ef607a92a0911301ac444487d81aa21f27ddc3fb22553c4e1b48f129f7319e49774fb78ea24dda7d5c117278116261ef85888cd319a489b47ad8e961eb27d3c6230ead3e5e0de85a09f0f06f47aec59f0daa)) (q (ReplayFast.packedGroup 6 0x5542457cd850dd62f7c67794dd080222b4207949b07e60fc47d581b50a72053c1e083b2915b1a241a3940284bf0f6420081bd07e652541fb840f059614e419a825f27be170c21b86ad25c23e5c36684d322ba4b0443b88ad10c61cc434486351b95218e37586ed193521366a98bcf19ba35e4375834707a6527c6af43d987b235f23f4c401037a50241f983f70b864cc21eccbf319fe375c1a3934d07a710040de83f307ee0b2c19a93df0b8608dc7cb81f109a602743f492c0878f10043a883d904820f1ca7d956b036a567c1e988631a46169c6a78c8b159e1bac2d8850f025e150c424884d0fee22bcab39145127a30ba431cdb10b4e35da1e9d59f0bd6218c1e985a7206235446468ad10dd616c4287812f0a862124426888b115e0d7ca958c310dee4e92818c5a70c9a31cc6808ab50dda16c4287812f234a546a1e9d5af07a63494321956287a709043a884010c9a31dc6888bb70dda0f4c60c826b2af10f4e34483d308ce11b4207833f2b09218ead585a720610f661ec85a710c635cc32685a71a11218e2d384012062557466d8bcd1aa21bac2d8850f1a1652f4431826304d654fc61854bd9aa21bac8028733297a3232aaec64d0b4e32fc6808bb3297f1baca4fc5b12b3140c66bd864d1a1d0f66200899f2b4a0f64691cdad0c9a348a1ecd5ad0802267cad294f70bd656bca5f8d8314223494284849107b2527c21a843701a50f662008d8317ba267c651921718920f64aae8ae9025e13c41eb9030a97f1a243268cc31a222edc3758347296a52fc63b55b1882a470c95955af9aba193468155ad8802267cad295ab9b6a193469455a5880206f411983f32b4710d421b93deab3f1d442e98a46aad70904200899f09ea07c2a9fc3d707114f7e20094f7037a4f7ca4a4233a9ba10040de9553046625ac11b953c942f542450b802d8b4e19a401686fd0a4335bc31f8d78805b27b4ad3959b0e9a537420094f72b4a30cc36e953f005a148421d959e942f566c50b86fd1b6618fc6d54a17ab36357c6c285091b5e17ac50b95a70e9a537420094f72ad6527462586dd2a7e00b4290843b01a55426acd94dd080253dc36c86f52a7e00b4ad195090b4e44caad1c4010e9a1b6437a85210876568aad4c5eb242d569e200843d036a0fcaad2cd53179e27b46ba956b0bd6485c647556b8e9a1004a7b94ab08723d5c9ec549d994a55aca4e55a3836a1004a7b80d2ab4310ec1f883370e8d567e0da80d28cd3142c2878d528a4319a43a1402d836a1d3420086cd0a4200b4acec0d3299f10eca6783f0ab371d3420094f7037a17041f9949528b610ec9efc02b01a52f6e650944317b54d0613593df26812e665cc8bd0a5b3142c96c558f8e061b5c2ecc5fb0bb1218e45488ab10c6212cac79340ab331a241a387690e5d565e1358526a933526401d5595908e43bc28785b10a861ccc0949022ab2706f41f945cd8b9a562a99fc6e1080206f41f983f7081e0b2c99f55918dd604bc80291a5a34a150a452c6e1114952be1e2842510c14cfe3869153912a224c43990ef2582454c26985ad0b41173620081bd26860fcca4a85cd086a00ac99f50e9a1d252bc31d558b880206f4ac5934290cf219c9a0521784d60d7c90b54fb880253dc0de912d292a0fdc29c94faab1f13042a0558d88721c04430550786be541aac5c5cd12d52e96139827f00752e665f0850b17324e5c5d2558988860cf419c8636ab0f0d7c376886aa9f710040de83f704be0fcc21494faaa271c1ca8955858ed21cc2ac1c7e3102553ce1b4953329ba1004a7955818a324c6aa79c959084a0efc29c88610e0e53caabfc401037a44b4893557d84d6508c1af86ed2aaa1fd43b285ad0a0e4b823bec81b0ef955ee2d38bdaa8d7192c64654418c962b4245bc317116d4e5e373946a8a4f51042938529272d55e61af837eaaeb32dc5f594d906be09ac91a957506f555dea568c8f246a4f34abac40f0ff60fd43f382cb05e555ce3258cdaaae30d7c2f5956f8a12485aa2bc4150d12515aa31c37d28c6150aa4bc0c710b216e2a30c10928c121861b7949712e50dfe2f585090eca21843fa93410a5a0dfaa6ec401006a53723b4c8ad0ed21ad2aadc6eb0a1e16c4aad556d84d60d7c28792178de6485c9e6556b8de60d7c90b5569815607d208ac1bd0802137408a9328aacf322ca118bcaaacb0d7c084837caac755646d4548384d6520aab0c35f0de621aaaadc35f2ab5557e37c93a587a64e92aaed31702a200d41bb9494aab74dd4a8d522780c2489aaacc3dd2611555e354908c992b1bac3768c94aaab40148a193ccaa0f09aca83517da2fa55462f5865ea9730d1ca02527784d649dc17b536fa6de52521e6c6d50d9a1c7c11983cd0e2d045608a80ab03e508ce0de840129ee25ac11994b92aa1554e0de840106d23a9ca7b896b29720844aa8c5a12a9f13bc0f8554d9b46169c6b2554b87ba119aaa4c7f70f51551e01180350245551621d87ad066e3c4aaa1c3d727d554fea4a83f7006a54faaa0d28b097954fe01c852126e154f60f781f12a77016c09150f3a1e61c327a0c5f11e8154e607c8150aa6f1bf43a153638a324d8aa9ac3d5146d54ce1e88a36aa630a04307552f8a321b5aa96c795105154ae6bd946d1ad954a62d6840f2649549e1f08714a6e735745e38cd30d124dcaa92c6892565) (q (ReplayFast.packedGroup 6 0x35742878d509ba7142c2848d829b5f00ac17249e784be279ca7d81151b5a2fa48a994fb1b5a2fa4508c5a71422510c6d74dad8eaa09042008425260d279e6d6825f13ce0452508c64b1945279e4f385a70c9623443aa8241080228446e949e791a21d5412084010c96279c6e9d127225a53a40da842701a536b6abf825e98d7169c617425f9b5a097c1b78369022a31ac6e985a71b5d374e6e991538b4e43a63258bdc9ba709ac8a7864b0b4e328a6d7c64b189131ae12f86d5293e31aa6d6c25f022a0da41b78be98c962f345f4826b229e51aa5f4c64b18612f6e2d38bdb188d2e8e6178bcb2886322a12fc11504be2fa46d790e91746374c6d6852797e209ac2d385270dc236d289ad3112aa136be5f4825f022a43a421f8ba31ba636bc6d6c5a71b59374e2d38bdc9b5f565c5f8c5a718912fa612f8115080206f4acd88af07e60fdc9b9840f059602746d790e917e2452444a91530fc631847a38be897e331a45f88dd31b3609ac3728526a1d3192c08a4dafaae6192c6bd8bcd186209ac37090e884bf045412f8daea0bf2e941c45031882a11226d8c5a70c9636b26d7cbaf0b4e192c3278d2497db142c2848ce0975f192c5d1c64f1a152a1628791349283192c5e6468da40a07c212fc115080206f489683f3071e045c08083f7066a0b2ca4a8247081e566c45793df03ee170c11b843725c23e5c0f8850709a6027412f8c99112a224c44e883f10e643bc3fc88190a5e4b046d78bed17d22ebc5ea894117462a14959917b0d1e1a34225812f0452227c1cb4daf8fc6181417b4c998e1a1b94373864b1931097e12f83ed8c9635ca12fd59b267e337c6bd8bd1068e0f4a08ac25f07da0dbc1b48115115e36bc9d28a179b6222bc50b4db19aea30cc6478d791abe35f42f586ed0d1236c42ca8591277536c6344958710ea22ac32e85932a3536be08a88af06de0da41bf866910c630062d38cef17be32946d9949b294d218e1b48377080249d421d843d10c6161c11f906290c713bc98280d28cd3169c625437f979e35d46198c8f1af233746af826b0bd60d1c97c92351afa103c93a411586de0da4364835d0daa100460082410eaa1ca467581150cd22fcc98e935510c6169c5ef8d8504d60dfa5f9c401037a553c2d14669a93e4c742f585a717be3614652826b2add0456468824106de0da41ae86d51aa62f3c4f68d75191e09ac2f586f31b5e35f408a8d5f0cd216c45f9411586d20ddc36a8401037a168c08a953c9b5f527c6af866920bd33ae633864d184530061b7836906ba1b546758c01188231ac5f085eb17d6365c6d78cb71ba233ec6ea85b1297131ae1b7836906ee1b5420081bd25c2168c2e1809b2a32033c08a85db2a7931065e78d75191e33745d68d7d0bd655f2600cc131866318c6338c41180231ac2f586890a121bac9ba4ceba93e219c5d6931d10ce2eb42f58be18b4e3614284949c975b354c5e78d75191e357c28795a890cf312c2d38c3289df007c0918fd087db1d44367903107d90f1e3a885c5078e49d21f6c75108020fb44338bad06de0da490d8be109de32862d38ceb1b62328420a94a897c30dbc1b486d512e2303c61e8c6512de2ff45f08509037a4b842d185ad022a564454c521b99b235cc6bb8bcb185e322c691c34728f52eb636a949f175a169c6914be18b4e311a5d6cd730c9a3422433c7510802219c1f6c2412ad60fb4aa5486786de0da41ae921b268213bc2d385eb2962219c5e98b9f175a2f745f0850928ed219e1358867297b09ac694886518ed4d061b7836906ba1b54a4f85a726822f743268bb6a68352c413594190b164d04ab894bd1b054d0663b8aa5092204249a054bdaae2193468854b19892193460c549f8b824b8290dc36f06d213bc90d5477aac21a2445592b2a6eb4dd4959521ba4362f343268bb2a43756bc2f593e528be193490d545f8bd63404ab68c72a7cb30c43268c14a4373544ab68c8c89df1d44200899f0d9e1b540de92e10b4613bc90d81f0a74b10ac93a48af8b7e4d0a12fc25f208a22ba303c1090c0d24f650b934c915f22bc9a694fb142d22be457934d0b9b169c2e6893ca6e75374200949503e207cc01193e4915b51dc2d38db7293632946d986ed11594d366bc864d1a194c2e376841511594be613586ed284655541af87ff0b221b025d6c5a7175940c62c287129d5b4dcc6b04c9b87ae3eda457c40129ee1714ad3874d2b4249d49e083c7193622ba67fc5a717be312c6528d2704d60d7c433c49110cd326e3a685c524ea4f041e385cb142f169c49ecdb30c9a349a457c9ed01a50f1e2c28fb7148e3ab42f2425f942e0f1c12f43d9880206d4a81425f84be53ec9ae825f29f64d54457866907b216c449e85a717e71bac2f58d7918661a2439788a9115621ccab0955128be323a49ec5b12a6653cc2d38d7915a6323c344812f109922bea7d8755048210046af8bdf1b0a36cc3758689115e312c135837f06be32944ac8425059611a4aa8833f25f122bea7d8d5f1b0a14243aa82412a6653cc5758ca5025e21342d6858d0bc9213637591a50e5d097e12f8d7519f6169c6d794d917d610040de83f3292a0fdc20782df05964f7c11b81f1013a52c417a43d98b4e354a12fc3d9109a097c2d38769880233bc5ef8d851b660d1c3758689115e312c13587690e62103c1f882cb2616) (ReplayFast.packedGroup 6 0x2ac4688755048210042158be908d21b3c36991d30e860cc435583ed910e18e21bfc1150ad200b43aa82410bca0dfc2e288af07da285c1ee8fb687db0454016837f115e557c49e437f8ad21d5412085e507b210041bf80ab8ba606f4a7d81f10d9202ac27a93d686ff1d5412085e507b22344200842b08d2119c1ee8be9260a1b3c06983310e85097e89a88b4805b00b41bf87e9150a097a1bfc02d022a097c1bf89410aee192c5df437f86fe1fa45d783ed0c96149a1f6c57b0fd23eac346425f87da0454016825f0e0e0dfc1b786b90b991af63448d468d7315a4a9143ed822a00b412f87070ad2548c9a6425f822a00b43f4825f0d724d741f6856d0c96365212fc115005a1fa412f86bd0b4e15b43258d828d7b192c1e9cd510ae2342a12fc115005a0dfc3f4836f07a61af412f85a7179d1af62b486bc87a700b435c83d28fd30dbc20081bd07ee52541f9802b28b90f4e1bf836f0fd20f4c2d3825e87a70dbc20081bd07a60fdc1f989a528b9219e2ba8ad08fd333746bc87e9068e0f4c12f47e99afa33746bc94bf1aa51ae608a85690d7a00b21e6d2d915c215e42b78d1a86ff10041b794f70e9a52ac21c93d92b4e0cdc5ed402d805a04541bf83cd22a625021e6c8af115a08fc1e6437f8fd200b408a837f0d7208fc4568867243615dc6508c1e90cf0dfc35c823f115a219c3258577128f169c69248678bd63ab44339358915b10040de81f109ea13ac6e98f9710c71b1c88446b986fe0f3445786b910c63ab44568a8f0afa3052456c5eb10cf193c65f8c7325f2343a35cc6b92435218e2f5857b10c6192c5748a9b15524be455948638af6169c57647e986d254d43f4802d022a25042bd864b150d1fa61b4802d022a0dfca9a87e910c615dc2bd8abe90c734242be8ace8fd31fa42bb857b26811fa6983857d0c9a2b4235cc57b0c962bea346c64b0b4e2ba2334c5770afa2b1a1bfc37f0ad2100433485c524ea418c35c843d087608fc069802f09dd19a63a68569079a08fc2f283c70cd2170411985a70c9e517c60a43cd8d1a0f343258d508d1b15b42bd864b15bd0f362ba944086ff10042b4836929ee569c1e6959b06fd19a633485770ada2ed2334cbc50ae22eca1e6c74d15d50dfe1bf8232878f0f1c2bb856d1a2d0f1e68485711a9d0dfe1b485a706fe15c42be9535158d0dfe68085752a6a2ad2119c2330aee15b468842339a9215c4681402d805a0f1c11983cd115e0dfc6008668879b10041e6868d0e3e1c74884910b26e61b54970468d879a1004982868d0daa1b246e9871789d21ca2346d5a50fd10f365f585eb10ce2f846204233878e0f34016811504662f2c34688af2af51a361e68115005a0f1c1198bcb17aa15ac5de42338ea215a4a2785eb0ea208cc3468a7f148e0f64acf468d97162f445e68bc5173a556c5e342338ea210044cf856904661b543678bf30e2e08fc5d643cd8ea204542b4944f0ea210044cf83c7005a04542b488630d1a2b74523823f07b2567c1e68bf28d1b1d442b488ad10c61d44200899f0db21a34ad281b52b3e251c2d394bd0ad615e456b49478b4e30642b58c3690c71d442b48863115b1b3c3894863a4361d44200899f0db21a34ad281b51d5a4f94acf85eb28be4c442878573242e2a8a1e3c115115a0f1c4a589470e9a15a42008c9b10c6171483195a125b9326e5e78bd70ad62f021e3c8ad0e9a04542b486f5078e1c5c64d8bad94fe2eb264dc74d0dea4b325d6cbb3178a15cc1f08a7c915b00b420088ad175a326c6318cfb2aea06f498e4c9b975a326c36a949f19fd326e5d6959b19fd2eb62008c3319ba35e4647826b068e48d4abb840f037a49d45d64adda6aa2b742b58abe915b04542b49418805b04540168d85193622b45f7864d178122b601681151b0a326c9a688af263a00b408a8d8519364d3445788ac9b631c0c31a4d8586d215a46d8933f2a6a36129b9c401037a08cc0f8910909d63e5a99fc3690dba10044cf87512aa61a342f281b50ba536c61b48401047e36c41c583d71b0b361496c8ae1267e4d5253fd37314fe15ac53d53738af215bc5da53558af215bc68b534195822b14550930b15554cfe2bc856f1982346463a930b1a394c463268d50a60f32fc6858c732616343a016c40106d253dc08a85690e9a569c0168aeb8b8a568435c80d2805b1b74200874d0e520da4acd8115005a13d40fa81172a122bac2d392d99aa62b4c2b98d0c95c32b0c2b58ae0805b08fc0164d85979e2f5c2b78a88805b04541b4959b0ad250640168aeb9abe36142b78aeaa40b130c0b74d9b8dc21b946cd4cbb8dc21b9c65d50e98c82192c62d492d80ce24b26e9c1bd0b4536c62008d91846e07644b546bd8ea21af264cc6e91b212fae65b8cfb1baa10545f58c63196e3744a538cfa857f098c15f468d880225ac11b868c97b736bc0694ba38bd619725ccc2c700ae0b024f3c6431b951da6375959484bf1da46db411584be36b44f3825f0eaa090408a840117322e8c64c86d50d921ca45f98bda99332e8ca7d8bda97d31d542008241085611a4a6881b507e20cac172802b11a2034a5ccc9e704be04541b494fb150b36c41f64a118b622a124f3c25f0eaa10044f386c90e520dbc1b4835d0daa17ac120811517e632645f48a11173243a437092d8993317ac9d28c99112a192c21f888b1ba6))))) (q (q (q (ReplayFast.packedGroup 6 0x38c0fd9160a0971a2432f50498cfa0b741fa83f10da603ec82586749f2b55d48248f94aafb19fc309557b81de03cc2cf5579878249faabbc0991ead55d60e78f949f17073c0e48f8aaae742fc30e9098aae30c9414c4b0f8c3a0c94587556f8cd60b927d3c5031f4d38b606a808088631d3c218874490972014425839b0d7e15126fed401276537ee6fe8e2d039e37ea6fec1cd039237f27eacf771fc2072c7ea4f959f2a07247c75049839a4122ab6ca31129609ac4bc541793a2271c32289d4851f0124177828f20e91fc619e86ac845f08bc3e287f0a057505c0b5815f20693cb6796816b02be40aa796ceb902c23cb2ab5c0e9026906b607481acaacf101c0f84f3d8b323cf27accf590b323d528d6c445235946fe8df834caac718743ab511f807e01fa7e2c6e70dca31d27dfc21d02a53a7e7e2911f1d3d3a667df815f1d313e36048808f1f1955863d987c08fb3092c17487d887cf0c7c1f3555f82b23dc26c2c0f51b09557602a8122aab70544aa9c02121fd553e24084bc8cab186c9f087d510de1952aa5d055095a54fe0098019113d51c6a38869aa93b19e4a4e552f80d601b41ce43e788460f9a3adc7a10eb6144467d552b8b82167aa91c0ed02a1546610d8152a7f704249fd4a85a9f22b84542528180ca0a2a1c4c3d70502545c1c487270e424a0430655178d9e1b4c38a871f0c19543e15280d2aa130db401d81110715540e1fe838ea9ff0a042f8838929f71c9c30654f98bf612d431c54f78daa1b3c2b04fad8dba3eb242ac5b9035a1ecc42a49f98cf627e2a79c4e30b3953a61df914aa9bb019467f4ef185960bb477854db8dda2faaa6cc599209944f6376913d228944ee20083f30d920fd404c93d50cf61a0c89d54d1841a025c069475f88e601443af401b818a030405e801aa38b01a48e250ad808203940e480db035a42b403f54bf8a024f8aa5ec0990666034aa5cc4fb08ea12aaa58c0e503f206b2854c1ff215152ae07a904aa56b080409a522b841248aa444c30d256a2222a54c66b21bd3f160b2815f1f8952762f98670857f0cfc15f549b881e543aa3dc28b058551de06e8080a8d7103c9db545f8bf24b3a39ec6cf0d9a06f497084010e79502e81b940b1e7951760de944f88020fcaa22c0671369510620788a4a82b042c8a053e58d0a11729ecc3db03494f5e0ac844aa77701d403986d30d960ee2993d32701014ede03b807500e61c1484186d307794b2e1ff92ca928317c403b807512814b3e33e92ce8ec309243b088daa6eb05649ba53118e9e4c429cfc0af25490a2634182889227087c489507787fe41da83ac0d920e94e1e33d93b6948f1d44523505d81ae417288dc74b223534461fe8d1082eb03b40ba51c982ba47227c9c0931f254ab60fe92ac9e831bdc7a05383800e006427d84c9257212aa9bac1fb19f54dce3e8877700fa001c14a5369811e4da21aac35501a5446e37a8741067a446a9aec05521fd287e2048a1ea6ab102439453418d064b8a99fc10522a14c76232931b86624ada218c4330862034a988c3fb29b54c1e2f8939ea5b33ff479d815b20694b3606886aca4c3025404d84f8a4bf025c04d85a2a437402ca2250dd82920ee27b0d0dd09923d8290bc3b7055a0ef25d7cae1175d483e09e83b8a36b1b3436780fea313100404b80990192032c93094fea2ab17c48a9c705054e52ea8a6cd9d1a8e15ac6be513581aa4e1a88fc16502b23ae2879c29f04c142b63d9877298831b84620462d8c5a1b5a855c407048207d2844c5ad0bc9421e0c98191058d420e3828638a10307d40f880ef231141fe0318122a03b08440f64fbd807606e4a704fb186de2a123f4c7072a5d1bbe37787e89f5b0d9c98d41dd8b7e3ea40ee85e49f5316fc0934fa1a81a3b9ca0a8ea09f3f1c0c9074ef19f3e421c17590809d8b42ac7d4907e99ff026c67f4ead843e0fca754cea9215a3ec417690889d533aa417482ef1f593aa67d082eb210536be36695169b5b18dc6d89208908306ec4204d959b6253e26c2c215029d354e032860a9a230da41c54d09842a03d40a64cff88f600ea650cca11fca3aa40af8fcc99f7038c09a4ca199423b140b2901c994305640ad8ef099370ee41da8c998436053a3b3c76706f531063778c98986f0cf435849e18dda2782600c53f26d12fce1b3911e87770eec1d94beba79a46d44f04be9836e167a5f0c6e1270645225edc70515c21b5a5eac32d0c692f4618b889097970ee45e2c0f90dad2ebe383920e975b183436985f50bee0e3c575c11300750db61b5836d00752b861b88ae095c708740d24ae186e600ea56ec6e121e51176370845c95af1c1c28d83730dad2a16383915494ff05141d94a17900a22aa4d2c0f101e61b5a4a0c6f70c7124f61b983b4831b07c40c681f2915b17cc33e914c9083147c2cf47e98dc6364a39dc67d05ba103405786b984fa0c42346c73b0dad1736213925e8a4f19f442040ab8a4e02ac2bc856b15c5149e6aa8ad50ae6343a1bfc52706fe15e42b58aae8a4f334465f857315590dfe555856f198102ae68e856f158900b60168dad022a15a4016837f0156193c2b48755048217941ec88d10802149c23484670b9a1b5436486cf27aa13d40f881f51f7a158c1ab88868b9b11a41f8832b1b5e4752293c42701a6192c4e640ab8eaa09042f283d90802) (ReplayFast.packedGroup 6 0x25c76780e9117924ce30a888d231e1404103806f0196022c04b832112661e2c06c8ed105624a8a5f5c6150136025c7a28ed512ce3af44998f48938303240178099012e05341fa81870e421c4a4b3c6f70ea21754389493388ea13ec2cc91d71119249637b8033004e007c04b87150f0b1c84a7046b58dee0f2c49943a38132025ca3e83a30036296c22789930dda026c04a808b0132025c44189a9082a3a247a28ed51e3a13ec35a897907c60d7c0ab878504c61d9c91a955517d6035c18b8c008f0b1ad477c880d2ad91ad604b8ea68747006c52d83a30e0a24ca1d1c9930746220c4d443a3882a3cca00dc099012e006c1d186b50f0a249249dc405258524961bc892492670a9c31c86d30769249648a880d8132025c40649159352294c065801f00620d6c4a5828b2ada0d1c77b48838132025c3c2c3fb07e91ad6a0c85d526490e8e1d193eb07ae259c4ba864d12ad0e8e04b8ea712f1006e39a801b27d6293404d80991e363ce41d1865b1e7d0e8e00d809b1e72025c76993eb0e7e4ea479e8a1a8093026404b83fd1229006e22786b508561e1436c87350dfa1cac30a806f019202540178099012e0e8c00d83cb00920ab415883e106120534441873f25061b44369936f080209144998ecf1e323c94abf831d124924ce1258ecb1e063bdcabf8323124b1acc7c94883802a025c45e824b1d963c044418eb2917b026404b8ecf1d6e3c8c441c88d23b241ca1d1d41900920ac4112c095044a3a142f0903c844b036406b85e11dc9012637e888280371e1423a84fb00de032404a802f0132025c1128ecf1d060e8c00d873f0c6e3c941568ef507c20ac4024814d1e323adc18e819e803702643c28225012e3b3c1d180951d0611d427d86fd0c2a01bc064802f1e46220c1568ef507c201240a68eb701d214fc00d819e874718541c983a3074a18dc75b873f01d2424479142258f0a11d427d94190ad21cd437e8615044a220e31c86d30196007c04c8031012e0f5c890835b28f5089603780c9012a00bc04c809707460ab41f082b1029a0c241128ed11d0a3bdc75c804905da03a40cf88bd124a04bc00d4225812a089417582e91cfd0896064802f029a22f44948925127622dc08a8225025a09147584785a83215a439a80c90136025404c8e8f1e42220c49982ad1dfa55641f082b10092092c17683091e5622f4494893b0f0a089c08a82451ddd24ce04c809b1e42025c76d861501163c4431b831f049a1cfc9298f5e9107026c04a85e11f311ad639a8615089e026c04a808b0132025c5188a4d0bd624cc342873f14a619344e08edb1d1e3c8432e8f5f10e6081428088831d2a3c4418f824d113e036435a4e958136025404c82ad05623bc49c649c18e6a2934499873f2752286c30a809509f611d42568829105e1dfc8af89c123163a542cc8e931e2a0ab41588f0120ea3cba74ac095012e3b3473d82ad05623b2c83a8ed09383026c04c80971d9e3c8c2cc8f5a9267025404c8637055a0ac4184894b1266270432d8a2b9d063bd41778f1893833a5479882ef1e0524ce04d809501323a3c7788f208e6b1bf42fc95a0889f27042278f371bde032c7ac89330dfa28ac39a873f29be294c39393c525c626a41ad894b068e3ca2499cf592bd2497c06485d30e06025404c89330da60da431c82ad05623bec184956c926737bc04c80970dae0fdc2fc872712662932af4c0cb0192026404b86cd0da21b5451586392bd61cfcaf455eb812e02641fc55e9874614f27acc0971db2026c7ac4f5b8b42286a515c0991e3e026c7aa8f5b0c66196c2fc8a4c9267026478f809b1eaa196c7ad80cb24b1113e37b95e70dee026478f809507c20f5c22782b1055a24cc79483091df60ba445e444f8c2a025c04c8f1f003e00c4787863923161b4c3e69195089e3bec890828a889f026478f8095089e3a32499c0c9005e0f2c1f0814d1d82026478f809505620ab479483091df60ba4492812f208a24ca4e0c9c71456270431f89d09457190c3238a2a9eb316847ac8a1aabcf1d4438a55e59eb6186c78749c79442271c3268a3ea5cf19fc97355e387fe0bf419783f7042e034aaf0c03b038653821b1c09901364902081c36302060df28d5c2fd0f9521f68d5887c95172a2c551810b14c143a68748c4f0c8a314aaefc0e3041204d2aeed1d30c69576e1248296abb306f49fa55d7810657568ed94b8aba709042f255d186320a52ae7c77f061957360ff845aab9717a4a2c4b798db61b6436e8c5502162de2ae4c20719f508e638e82392b8f171c2f255c59a0e570e2d58b50ab8301648f155bf8db6478aadcd5b90a524d3636d86d9269956e636d85292b7256f632786511ac956ee2bd8ac10c962aeaadcc6db2b6f34143258d0aa69b4d346b355b5878a0ed2ad9c6c30d8e084c1078560ab5f2d8c0848b268a4314846b355ad9aca19046b64a918d921c9412c4a69952229a40858ac6ab571c141de531d88564c943d683fb0e9e4c7498855a98a964822ad2c6a10bf21bf431a55a18d4218caacfc27d2b371a043064f418e963d04a174baf975e00eaaccc4e11f2d565637f85d10e893ab610c8eacab0b01a4ac2436186c20df2ac3c323063e0c5c84b558580d601bc760557f840207e475848a3888e0c6c45155758e4e07c28dfd1bf23792dd63258b74a34b1bac8d28732a2c3)) (q (ReplayFast.packedGroup 6 0x113c1548027081e006c04a809900921eb4215897f12a226841af86f107460b0c494826306f61fd43fc83990c3a3c7c74682eb1e511eb622780270196032404c8097088614f404fc09f0d9e4ee4522444f804e006c1b180cb0192026404b85f1089e22f41d1888d0f5a245629e86cf29d51eb621589a912524fac15687ac917b032c0648099012e4fb439c86fd0a7922362f883630132025c15782b50c1a1c9c1fb86cf2a2e53ac21589a8889f006c2f880270196032422284430dfa18e422782af107719fc306444f8036009c06580c9088a110c2f886fd0c660e8c39b8049081e113c33f888c8f5b025404c86b194561ac473f82e91d091ac617582ed1ded113e04a8099132625e4529894b068e3c6474282ed2469009e0138099012e0fe41fa86d5089d009e00d802711060d8c06586b11076268404f86ab0f5920ee04c8097117a1d2c446872707e91ac600d80270d621bd49f589150be218e4156883a922b1eb41b180cb0d551ac600d802706c622f448a809f8196006c1b186b100620aa404f95e4922b032c3588a3f1492262451c8689082a3d2a45ec36301961ab4942409f8c3a027a446c5f10dee18e4a61943a9077032c01882c30fbf0aa43c2c67f2875009e3c280268d3f007c34f47858132025c1fc83f50d9e1b4c39387210e2a0aec306469f87c243fa013c0cb004e00cc00f8031012e1a7c15482af28761c9ca70469f86c6264c3c2869f14891e1604c80970f0a0fe41fa86d329f51e161b18a4d0bde026404b8263050225e49e687f528b2141c1fa844f8802497c9c543a3812a02649ca41cda12e187485d401b8036113c1d181cc8e7f497c50d47398d9e3b8a34fc6370132025c1fc8eed29010e8e00f83a328321a7c9f546b585d23dba2c4cf690c0a3dd21d1c0c90b12032c04b80990d9e0e8a2c4d5e70b12007c34fc19b21fd162606580c92772110c0138033003e025c3c28712889f113c2aec7512865113e0d78a3114a618fc5228705054e20ea1d5ca1b0b4e27c20d7c099012e10e4a3e41798e9650ca00dc01b0132025c024895906de09648908721003650cc48a401b8036113c06580c90aba05e404f861d144229144c48a49035e162451c85eb07561b5434f93b908851a7e024896d101a220c49f89a124be4be45064589813602642c441af8196032404c8097035d027e06580c90132025c04f81af8d6206bc36983a2813f032c01882a901363c4404c809f1e2e186451c85898cf619ca0bcc0cb00620aa404d80990e5605e42c48f051e22027c78b84fb08ea1864191869f144221ec8c78a3f0c9a12b20bcc1790b1318744e34179819600c415480971d9a032401787391d6a05342c480e51d3a05e47844589819600c415480971d9a026c78886b50e7e3c542cc82050b111ad606580310552025c7668f0b04061ad239cc0cb00620aa404b8ecd040203a435ac5890066007c33b84c1093e3c3233bc5a71361162604d8f1108ea13ec04b8ecd03621eec41e84d68abb032c01882a9019200bc2ae86f50dfe29140aa8a010c3a186475a8f170a7e1ce478a455d8d9e0eae06580c90132025c1d1c53d07f106be065809b013219da04fcf050cb63c5a00dc0cb0192026404b801b013e06bc36787050a7906be04f801b0196032404c8097107606bc31986d30ab906be00d883b0b120e8c0d78129013e113c06580c90136007c04c803124b21fc433e86b50daa0eac2b387df2b111ad606580c901321ad241dc0cb25451f7e02495592ada0a2c500853f1e011ad604b855c8b13006c04f80cb0192026c04c80970b461b3436886d50c721576153853c835f027c00d809b012e06bc1d185a30d9a1b4431993990fe10e8e00d888d039b073451842fb839608b20e6ca530c9a27520d7c09f0036026c04c8097035e3b3c7908eb71e46166417d41af835e006c04f80cb019200bc04c8097039a0e8c29e814d02aa1b5436785870ab90e8e04d83a51e710bee06580c9013600bc04c809705f6562429e814d02aa162436a85a514350bee0658705075e4a8a0e6c44f08ea13ec04f801b0c2a032401781cd05f6135c41b918f0f9e12cc2568531098205541c983af1cfa3c3217dc47509f61854064802f012e1ad441b84d90cb20bec0aa83a30faa20c425684c11dae16647a942fb88ea13ec30a80cb019200bc04c80970a6212cc417915f074614f436986ad05f51ad623a84fb019200bc04b918f0f9e12cc298815507470e4c1d78e7d1d9a166478a41cd8066007c24f41af8c2a113c04d8033003e025c7578ec71d861664280847509ae20dc8c784ad0982127c75f409f8036113c037809b012a022c04c809707461bdc35a892513822fac4b39011039a3abc73c8eb71d8e3b0c2cc850108ea135c1908599107620e441e87df0f6e1e4483981af013e005482c488d819241142e941cd8dee1ad449289c117d6081c30a806f01360254045802f0132025c4468f5f1d263b7c79184fb064222f4414918f232a1ecc3c5932124c6035c78081c7039a3bcc9058eaa917b026c7af847509f600cc00f84ad0982127c7a9488d840e1bdc30a809b0066007c04c85010a7e22347908321117a12cc238849f1e9d22f604d80991e420254747850100de022c414918f232a1e2c99080d91dfa0adc795488d8c2a025404b888d10521ecc45e89331cf603a483948bd8132) (q (ReplayFast.packedGroup 6 0x7c04c80970746067c09295750756168c3688675012e026c2d186d10d9a1f4c00d8709019600cc4ae91150d5a18cca0b86490ca228fa0cfc3a3005e007c092823f033d0e8e1d183ab012e026c2ed85a08757006c50a865113790e8e04a809703da0e8c48d85ab13d50e8e00d8651012a025c0f683a2863f026c04c809707f21b542d1419f8092067c18f42d18cfe4c1a0cfc379033e006c168865107460254017801f012e1f721d1c9010b5626c2168c19f06f20254017801f012e048c4f581ed0b56246a0cfc19f05a2067c00d86510cee26f218fc01b12ea19444ab42d1942a0b362d389ea833f032404d8097059a09142d186d5033d0b36019801f048225748c442259bfa4012095c2ed05d63faa00dc01b006604ac8229114833f0fec12c412b813204ac4ac819f025506be34190fa82571354095867b24ad04ae09581af2756286a0d7c0cb0192026404b895d24be1b5429e88828257293452980cb0192026404b81af14b61ab422186890256286c92f86d507f106be4ae83aa8257296c4c980cb0192026c04b89a90886105486a859720ad047601f91db1c59006e024801a804f1b3c36986328037006c0138099023a04ac4ac89a8833f00cc00f81af23124e42095c445023a006c013806900f2032c04d80950132025c529812b12960d6c1a38225148a18fc5188363149a1aac34390bd217642bc8278fb3039a13ec23a82cd059e035401f819f205a0ebca3e4225803e00c438282a727da51ea095c01b004e294c222811d025628c431f8a45054e194c841412b8d0209f41d1943b0449047600d80270136026404b811d124210041fb86d51ba60eaa08ec01b004e04744d48a5312f2264c03c809501320b44095831f068e252c1ff938e8257026404b812a863f25e44c980cb012a0264018923504c60c2416187df2ad90b464d480cb012a026419f835b101a0ffc207923504c61a0c188412b881e0fe436a925f2711047608e801b004e4df49c8411d8036009c4bc899306be01a403c80c901360254045802f003e23ac0a684ef1242047408291410fea1fe435c888305a211540958fc71ff23dc47fd80e9063d0b46207809b012a025ca06885f05a2241c7e087ad08a647b4100815f17a23f6a35cc01f005e0474064814d07c609147d0469f82b63fd2095c069013602540458097201e414c7c7905102560c7e097847501aa00fc2649383264d009e35c831f004e1a7c1f084ef019200bc0a68095003e025c08e824510be22ec16884c91195217e03c885f02b60594806485f9d323f3a34fc6b927d61a7a18fc6b9063e44c41f0869f8196032404c80970d3e110c1fc83f50d9e1c8438a431f89de0c7a3eec12303d91cfe287945889df00bc20084ee863f1ae40648245063d1ae606580c90132025ca0f93b911061b3c37a853c863f230400f802f023a026c04a8097063e0b448f684c911961cfc26489970196025401882271ece3f7406a803f07964af430a861d05523f5a18fc01f005e047447a831f004f009ca19431f917603240178099012e053447c86b906be0df43fa87f9063e103c1fc86d524be4e04487431f80f2026c3d687dd01b6057c1cb8fcb1f923a5c18f84fb0ead1f7604d80951fc23d9c89a8fe28f5b1bc41cc839b0c3a410239fc0c9005e507c1ee814d28191ae604c89071fb23f0c0af88ba8d3f1bec38a80278e42027a00dc0270aba006a04fc36f04b1006e00d869f0746252c35c89a90e7e027c522801b06c6293434f80270132025ca3e81af186e296c34881cd068e294a39fc6b91352006c34f83a31296027c5228363149a032c04a80990d56294c3438347215e3ecc79882ed055e422a35cc027012e4fd234fc027012e4fd400d8027013e0892329c6d124be0eaa112c22509ab2914529864713a908960658095013250cc38f87210d720d6a04fc0272796006a013c01b004e027c2f8959f044a113e065835a844b17c41b180cb0192026404b88830856245204fc0cb089e009c1ad801b004e089404c809711061144215809f07ed113e00d8099012e113a112c099012e0894227d59f0da64482112c2b901960d6c04c8097110611441fb86d31075009e00d83630196032404c8097004e103c227822509aa10ac29e86d506ba1b3c9dc8a531326293452d8a4522f61bc42f7915d1152222c2ca873e89ab0e8c024840f0196032422184d50d3e4faa26ac0cb00620aa404a8099132625e44a58a450de20d7c26a826305764f343fa87f9073218748588fb489ab025400f8099012e0b044ea90ff0336063c0ca8ea903da131449082d19f223f52112c01b004e113c4468049019600c4154840f06c60e8c1618263044a264c4bc894b148a1bc41af93cd0fba1fd41a287f9208e1352112c01b0746113c3d6888d019600c415483630192026c045802f0132025ca0c9131029a089426a893f116e0b447948f2b1e323b447838eb909f60c7c1268201113d0b46ac2801b06c6180c04d808b0132025c1a082eb068e0b447678f211d6e194c10084fb10bd22de04d80950116026404b8e831d1e3a3473d8e851d0239e412684fb04024fa226ac0950fba1354746861d1d011f76794861d1e0d135606582d10c3218743558f1685a3561404d8099012e3d5478f8ed91e1e3b0418f824d05d60804074894305a222dc3ee84d50f6e06c2446c0cb0062) (ReplayFast.packedGroup 6 0x1e745f58f71074e3d8c8e0841f12963d925f5c2110436085c7b38beb1ec539e610e821f04263d8c20f8f6694f33dec813816b041e3d9a510ca210a0a37f47be821d204d288653c8f6b14423d8c8138b0f82be2c0e2f08f6694430c9c0fb820f1ece036c0b5878714423dea53cc06900f207dc34e8a7916063d8c7b98215041e3d947b3808f01b620cc7b887eb161d37f6281850509fe3ddc7be95a91ef1288626484cf1eee49f47ba44b18a7e12c234ec69d04223d9c5108c3782be1ad632a8e768d3b195473b869d011e3d941068f6702be107a34ece771ee60ca40fb86b502be3dc47b382b1055a084c7b78f691efa037435980430a0a1cb49e791c510b61324267869d1eee3dd430a91028d6b39dc7b98329083e3d9c10682131eca3df42828c3700863da415586b501ba3dba61bc2131efa1414194806b03ee45dc06e8c0197a23dba510c655043e3df428282171eca023c0fb8e7701b629e4510441f97a2107a5f5d15b1ec9107e5f58f7f1cee036c7b981f701a23dbc6008393230e1ee420f4c019cee3dcc223831b01b6246c7b48043237e0b9c1748f6d04b643d487282e51eee185433592bd1ef12fae73b80db1ee62f447b786b3111e1fbc48d8775237a3da25e8c2b11ee12c3e1588f6f088e0d4635983508d6b023c0fb86b523712c0e0fb82110436085c10f8f671ec63d947be80db02be023c510cc0114423dda53cc0d1019a39dc05b832306520c747b68f731ede096c9de821b042e087c7b38f631eca4cac7be815f05563da4021807d23821dc41c9879d055222040f482b10a623ddc0ce862920263dd43078589099e2aea510c08f26d246e4298804512f3404c7ba496980d20c9c30d889f1066001c803492980ee006c0699331062a0ce41978f6d1ed63dbc1268969052a03743ea880f248a196c4948f7892eb00c401589790c5e25d24bcc531007200c401584bd12eb25e47bb46b58086288214bc2970cab0ad47b842979ed619544ba8f7b032e481c14b8f771606159402b8f6d004a00f47b48589049a1ad214bc9751ef6175c7be92071eea19547b5801b0c3a13042388501095a20bc8af918b1eda0cdc14b91e51ec50a5e7b5861d12ea3dec9038f75098211c42eb8f7d0a0212b4417915f23163db441691190caa0a5c1ca8f73042229e214bc297002a48aa4bac6551ed6006c0388bd11eea132c4ba8f7708e22fac7b693bd066e3dcc95b91e51efa3d8c2808395161d2fae7b589751eee18745e88f750996462c3ea88311d4a14cc2ed8f7c92eb3dac32a8b031eda09345e8897500ae43fc7b48589004a00f435ac4b90c2a462c3e687c71ee209bc15e86b48cab19545e8c9750f1919567b58f7f1eea2f442f08f7b0996249432a4bd18d6625b232acf690b1219525e2d23b02712d7e2678b21897211e47ba4b0380e202649de83371ee6034c8f28325042608347b18f7d1eca0e549958b030f4a457c8018a0096074f4483785311ef6159454fc025222929e6038957692d3006c30d92011efd0a6e103806b072a25a43c5919d0f9e005414d4969801e00444b44a6f812209349f44a5b862a0cb41978f6b1ee609341ca8a5385361e8c9e84a4d9efe140c28284ff1eee3df47bc91b30bf24cba524ca2b0461291607b8bc4947f458c0404a3988a63fca515c15702be05347b1497f8a6214fc4bf4a219ee20ab47b44a0d8a620c9c480861b1419240603887cd0fa2465488c8139026a0e549958f711ee6025c15d821726623da40698f6d065e2402506d3e1140324947b449f1802e006409a87a30529241e9b5890713d70fac7bc49c7905a20bc88c915f026a005414a49c180e2034a1d0c09106421e2a0a0c3a1028226860bf8f708743061c7b84141828a0504039815707263dec6fc890f1cee069c1d383a907423dac4d08f7713534a2c88a49a18172031426384fb0a063de47bf809b01a60cdc7b6824d0526458c042499788fe4c8a4c4c21d029d25fe0aa8f6292f3496ca324975832a3dc24b6cf6f12cf0af47b849578c3a0a524a8c2e9069d252e1068f6688b3024422c49438c46140c8c787cf095a0064052493f83363dc2499c0710036496a1f5c4e71ee90f96359861b07ca02440478f6d07de3d921f2c31900da227c3c79157048e093442d82e71eda1a6c1f283ef0cb20faca4a47878c36000c3c3492980ee186c9988f6d049a462c891917305d21dc47b484e71eea4ac473b892585763dc2001c00300224a1a490cf63204e473248dc2ad1ee124560c181871cee131c7bd490192023dba487c1831ee1241e31184710a0612ca480c24b267508be8f5844703fa08ba47acf951fa523ae2d38a6a8a9f153c2a386d69197094c16448c1a0da3b9c0b19016917b43ac65746b987fe1ae245dc8bb05da0ba47c248bb9f020bac81048b78ca62b522adc55b0dad050e0a181a2911b223445b8b0902122c0a45bc105020e2e2a446ca7d14ba042c53c485f88e24c62406c05b02491f7e03181248f0f0c9c3c347dd84021f1411647d380be56fa3d6c01709551ae6890821707e119de5378b5f02122c82329d237153e2ca22cbd1a3089514f62fc936089df1424ac844d58a5612fc55a44558c0a34121d7cbb30b562c1a1d5c6eb2a410b3668385a71a41067e08291e88037006c166819e8037067c00d86510ced0e8e1e192fc833f012404d8095005e)))) (q (q (ReplayFast.packedGroup 6 0x3d47b2808f0cda1e2c01b801525323ddc31189431132131c1c98f711ef6245491043e5869a0f92101c7c701ea3d943368029005e02d4061820503f2080c7be8f671ee6496c14b83391efe39dc7b588ed1eee13247d348ed802a24a23dbcf7909fa031c3db90728b5f080c33680e1006e093422c918b036213ec3e6858f1ef24654272865905a9156e25e85af0ab5236e2ac84bc8c634f9c17246298c5218c436b47c7805200bc31647b1a45604cc09d8f7d0a6e3dec2eb8c371ecd1de6014802f01a51ad633d92ae8cdb00bc18a80290c5b005406946278c4e18b2312d3e70a720fe22d7c66726cd1626193853f0c46294a2a3c33101a5121606d816b00fd04e609c83a78baa3dea09cc1391eee0a5c7b38071002a006c26280d312ce3dbc06f83a712660cec19b8f731ed63db40fe84470c3a462c3e887c504610e9e7bb8f7f0c323dbc03880150036034c18a83a7297a0abc1528f6d06123da41748bba874f3ddc7bf86190a060a5c7b38f6f01be3dac31b89252a962af416081fb03063d8a09cc139004a43fc1d3890f1ec50e9e09c84791eea00542ea8f7b099601c401980d3062a009487f8485052e3d9c09481a105760af41ed83e10b12183c7b78cc51a6234142238f730ada24cc7bf82971ece07ec15a82bb1ed63da448090b2827301c400a84b902723dac00d950e84a70e54476957082730a5c7b391150ab23d8c0fd853109721854038801504a63dfc4998f7300360e540698139066e1e947b68299a2be39f2129c2971ece3d8c0fd8a0c8357009487f401583563dbc00a89671ced06ae00a8e7704a63dac14c81ab0d663dfc1d385471ee63dc415d81831ed23d8c1ca88da8a8f094c7b58319043e3dc414b82531ed6034415d819b1ed21794124874d052a185435743a782ae0a5c7b380df04a63dac18c81f70fa21f1449f82311ef6111c7b88f730306087c7b18f7d0a6a240214cc2531ed60c6400a8e7701a21e3487f80570b1255f40118025007a3da41248299052a1f343e3826f05ce0ba47b682e50cf613e4335866d1efe36543598db88533185430e91011eed06ae1298f6b002a39dc4928f6904920cfc16082971ece037c18c806d03ee055c0cd81831ef63d8c0d587ef111e3dcc10b821f1eca3df404785350f16240414c84fd052a3ddc7bc8615261906ae1298f6b06321e843e78293052a0e5430a861d1ee63ddc10b84bb1eca4cac29892b4802b094c7b5801501b63d9c107820d04223d8c7b28f73072a06ac4a5907b0f4a4464003915f0eee2fac30a95708357005406d8f670bc229e200ac3a704a63dac0fb80151eee1874264954b064a3dcc31281ab083f4594042401584a63dac2d78f7d074e07dc6fc841f1ef2024c2a38a790c4a3dcc85c87cf002a3d8c2a89115006e435c7b84015864a0e5444c82930c2a00548e784ba8c4b084410d8f6702be3d8a2a3c41f1ef2024c1298f6b0b5e3df41d381f7019a03246fc89691efe1ad47bd8779236e01f47ba803d202611e488187030a8e189499486d68ef3024c1298f6b03ee1dc43ba87b121723dcc10d82171ec63d9499593d28d6b094c7b585af1efa134404287710eea1e7485c8f730436085c7b18f650a6a4cac95a469d864e1e1a20fc48104a63dac2d7930d241212dc30a84e71eea011426780810ee245cc8c58f6d083e44a40e09366883f17e43358634874f02e42d78f7d09fa3de41d384cf07d50e9e20f8f7f017216bc7be85011eee0e9c3b884fd1ef2020402283ea8b5f094c7b581f7043a087c1098f630b5e3dca20fc0b9018a094c7b581f70a0a37f47be821d043e24847b94299818a094c7b5861d0a020a647be821d043e3d8c1ca8f72874f45cc3d8879d018a094c7b583a70c2a462c14a82991eda005420f8f63072a3dcc108821f1ece3df444084fd0a6248247bc441f83ee085410e8f651efa13f47bc84810cd6499427243a78f3a02e41298f6b03ee107c7b983a71efa08741098f630b5f3b747b3441f8422086c10b821f1ece3d8c9958f7d110213f4298954f1ef10e9e27e930d1ef1094e0fb8253074e3d9c14b820d0426084473b8f651efa3dcc510808f1efe3dc415882ad1ede3da406e831b0086107c8e2850109fa3ddc7bc862f2619107e26784c91eea3ddc3179102874f1ad412981f702be288453c80db1ec63dfc7b8821b042a087415682b11ee63d947be8f691ede0c6c0478043074e3ddc264850123890e9e31785510975094e6008253069b037c06e8f67052e39da129ce7b03ee03447b882b5055a39dc7b4806904a639e43bc8f7d0fe625d47b9831b26ca3de41a68f63041e3d9c2238e8b23d60d447b682e71efe096cab7434d9ee20ad44ba8f73063639dc12987790fe639e47be877500d20e9c1568f691cf61ec43ce869d083e3dfc7b3820d0b5e4cac1a681e905d23ddc87a8f6c92eb39ec3ce83a703ee086c10b81ab1ec64cac7bb869d026a3dfc4ba901a8b5f07dc107820d0422252c7b18f6526563dcc2088135011e06c42d7878a835707dc10d8217043e3d8c99581ab1ef939ee3b882530d690d4618e835084a730041d380d101ba4ac404291bd1eea13442648f691ef63ddc129862f20263dfc2a8869d1ec50e9e48d83a697d7020c26784c91eea440c7bb43a79ed20e9c600494b841e08347b191751ec90e9e32a8e7700860e4c06e807d0ee2) (ReplayFast.packedGroup 6 0x462c3ea8831120d004e0d880271ed6004c7be81371eee080c7b180e1016a0d347b785af06620cac09d8f7f1eda1e943118298874f06c40138f6b04063d8c33680e1067a0cdc7b98f6d040e0e548ee41b180263df409b8f7704063d8c29b83a6804f004c7be87c706663db419d8f7f012219b41968f6f069a080c7b1806b06723dcc1038791107a009c41987bf0f1e1ee43c587a101c200540d88f67088e10848bf88812abe0ad473b4421840e14c42e9872b046204bc2104027804e3d9409b8f770b1e166c26d8f788363080c7b180131efa04dc7bb81b10a6e175c7bd41b1852e39dc3e3832d1ede0d341018f6306723dcc10383331eda02440098f7d0cda03848bf85d7204d004e0d88f6b0d3a06c47b58013069a3dbc19687c680273dcc2c481371eee03841018f6308d648ac3d388310f4206c47b582090a7e009c7b280fb00d619b401a919d0742004c7b684b30666185428d82a91efe0edc98087010e5a280a2c4c46b026e3ddc07082031ec648ac3d3883103623dac104853f0cda0ac42c48f6f09560d34009919c88d706c47b582031ec6082409b8f770a7e19b41c98bd11ede3dc41a682b5055a162473b8f69008602043bd846b238a20c430a94308b130ad42648e76836306c47bf85891ede04dc7bb82031ec603843e3832f1ee60e548e388092455146e0138f65006e02440498f6d0a363de20d8c58903623dba16ac62305a916261a682031ec6082409b8f770a7e19b42a5c61d05a9146e33581c309c90b5682a953f0965009e01385891efe06c6014802f035300542a340279ede1f1c1a685891efe009c7b58203035246d47b18201026e3ddc33680e1006e005419e83371ee63db41ca82d50a9606c428084fb0b1e3df47bc84e50d4a174c28d91a08b13009c7b582031ec6080409b8f770cda188c28187c70b123dbc1a6875d072a236c7b945898f8e04dc7bb80271ed6188c1018f6306560cbc7b68f73049a296c1ca85890a6e1de61d38f7c8ebb04dc7bb850304063d8c100866d011e009c7b586231131009e0178015004e0d348e98f6e804f1de41018f630402023c09b8f770cda009c7bf8f71056a39dc30c875c804f023c1018f63040219b403580270ef2031c88c81371eee038401a833b05520e4c3d84779826e3ddc014802f002a140c7bf833b01a51a7619c87c68a9704dc7bb82031ec6023c10080e10cda467429b8f7b0a7e3df403592ad0bae3d9a013c203026e06a4013833b0f8d009e8da80270c661b4407f41378d3a04dc7b582a50f8d04de3bc8e770d3a185409b82031ec600dc1ca87ed1ee602d41048201025a3df47b283ef1eda462c8b98771010a44542a5890e8fdb00bc1018f63026e0e547b9866d0d3a18543f688db002a221a46dc32f066a3dbc7b6834d08b11de609b82031ec6240400a869d0fda080c7b182971ece07ec3bc8615065e0a9419a8f6f1ed63db41a68a6e8fdb1fb473b813704063d8c46d89019ee60e5432ac6551ed5236e34e8037005200bc00a80d326620cf452691148fdb04dc1c982031ec600a40178035002a1fb48138dfd1efe406c7b5839524023dca3f6c7ed0172030c34e861504063d8c33680e1006e021488a8531026a44649b98f6b0c5e3dfc6fe890e8fdb00dc07080c304063d8c3b8879d026a1ede29891148b5f080c7b18029005e00542d7469d806e12e2314d1190eee020a2d7d25d1ee6474c1ca8f6a883f107c09a446b8cda43947b68091238904de1018f630cda00dc0108015222a12e42988615026e39dc14b87791ece43fc0fd82a502ae2f147b5413788d63dbc01b91150a3614c425c82031ec6038409b854b1efa082409d9119161e0d3430a82031ec619b46fc93731ed618a431780fb1efe3d942829368826f11ac7b7834d006e445428d84b704063dec2b09027026e44643bb92308ab74ac47ba4293a8ee001c149413784063d8c07085310a96409c09b400380062262235c2031ec6038401b87c7065a0cbc1958f6b1ee63db488a84b90a6218544fe87a31cf90f965e88f6a85ab1ed43e7824d072a0a4a101c66d01c200dc6fc80f501ee03e47b2808f0f8e080c1f28f7f06620cec7b78f6b069a01b423582d51eee236c7be855b0f6d0b563e383e51efe0cec7b583371eda093433689570f8e0f947bf833b1ed601b407a8f65066e3db412683311ede0d34101808f0cda038401b87cd0f9e46543d9878b05aa06c427d86590d3911ae3e383e51efe0cec7b583371eda09341988f6f069a0cf47b980f51eca03e407b866d1bf218549498f770b5e11ac14a43e58f8e0f947b780f5065e0cac3f6469d8b1e13947bc43e58d3a3ddc1f28f6b0f8e00dc15284b88d3b0f947b5869d1cee01a407a8f650f8e0ce47b983331eda0d34101808f0cda038400a85030f1e43443f981c7120211142238f6724e63dc2480c34d06a11a763e383e51ed60ce41998f6d1ee60a5c7b38447069a1f641578f6887cb0d3410180f51eca023c1f28f7d0a0a1a7473b861b069a50a4500469d840601b407a8f65011e19b43c5918f0f1e457c00a869d1eee188c05288990032001c1c984b322ee14c40ab81528d3b080c00a89010d3a49342a8890f89a23dea480c037027e44521f2c03707ca140c94c8f7687cb01b41a6820301ea3d94047866d0f1e1fcc1f28f73120239dc14b8f670d66223a480c20300da)) (q (ReplayFast.packedGroup 6 0x37c14b4085839e228a01ec0e3072a1d82013c40708d1006633f899e802b085c80e4013880653a2004c95f20ce263c6a1400786d2540a001c009000e3ddc03b800300323dac18c80a51cee0d3403480150026006c06983371eda0244013878b08b21dd430a92b11641009e00980071eee01dc00a801b01a60cf4013401380263de40498f7f000e3ddc004800300323dac18c80a51cee0d3403480150d66186c4948f73004e3e4c81d8899082a1fac1a840279ee6082c0fe8f7d0bb63d9a009c0071eee4c3430a8019000e3ddc0018f7f00263dcc0048f6b0632029473b834d241214c414d8f630aa215647bd8f7d041613443c34013800e3ddc00480a511da39da004c0071eee01dc00180191ed60c640528e77069a0054004802704a6409c7b993311eda004c01e8f7f22063dd4022807d0ee245cc30d918a807b00540038f7700ee004c7bf84ff1ef2000c00c8f6b06320d340528e770012009c1298f73266229349044013807a004c7be403d800600647b58319069a029473b8009004e094c7b980071eee01dc00a850509fa3dfc7bc833d2301009e0048f63000e3ddc03b8003014a39dc00a8dfd1efe00f47be84fd1ef246040138b02807b37f47bf801380123d8c05280848013001c7bb8077014a39dc00180191ed6004c00a8df9001205340a783930aaa15442ac8f7b1efa141427e8f7f1ef2006c240918109a20cdc7b6915922e61dc4a3b92b1007a3dd457088bf2205002606180071eee029473b800300323dac1a68013002a055c0a081550aa215647bd8f7d0a0a3dfc00d84d1249e0a4c7b987c31ee205fc09c8f66800f004c00a80b90186001c0048531029e05040aa40b980323dac30e80a51cee000c18c834d084102060c0814e8013001c039808109f600247bc4081800600647b58319069a152a004c0a51cee00548c0800909860faa004c00300323dac18c80a51cee0d347d38f7f066e18747b6918b0faa45cc4188771095e0024a3b4007800600647b58319014a39dc1a68f63000e18540408f7f084214047be80858bb604da040c0a51cee000c00c8f6b1ec60c641a68fa70a060b54263853f0ef1001e7b1800300323dac18c80a51cee0d3403480811efe188c28182d504ee227c44c8833000e04bc8034081800600647b58319014a39dc30e88911ef23a1c7b6918b22e61dc4042401981020ccc7b6833b1efe000c1a680a51cee1acc48d8f6905a6006432d87ef1ef21dd4042c4e70ab5020603a829880330c5c4a840039ede0f94001801b002a186c30e8f7f1eee0cc44434003814a39dc001807300ea01dc7b180b91ed63ddc26480850266261c1ca8f731ee20adc7b48249008602043b8882722e6006414a8f7f018a28e42588f7c8267000c0528e7700ee3ddc26480751ed601cc05c839302663da415b8f70810b029473b800300ee3ddc26480751ed601cc05c8739010a0e4c38283b9056e3da4099d5db008628fa042cf710006021403b80750c6e029473b8f77099201cc7b180cf0026005451c84531efa110c28084b112fe0824395882d10b216f2042c0a51cee01d47b5807301723d8c00980151ee64edc1928253040e50dc5158b02800706a47bf801b014a39dc00a846b17a23dac31b832723aa034c7b68133065e02448c58f730fa21f3c8b9880b0ee212b40428157074e3d8c8138207072a37f400144ad814a39dc26784d11eea3dec7a88dfd21723df2235c3e503523dfc00d80a51cee005419391d501a63db4099918b22e61dc42358f770a061082235c0a51cee2d7c0528e7701020114590442189921d5a0d4c01b03510a5e18e878a814b25b449280a51efe006c038801501a63da432a86b3062a0d3414b8f670c36092414a91230f9e0ba43f78f6d111e0cd47b940a5803601c400a80d3069a0a5c7b38337067a3db47b98447124a1f647b44019a2e6209c052801926310a4e18c834d002600543ba87cf010a0a4c0ab902707260532129cf63040e24820d8c5f30c2102e600d801500f204cc4438f7701b63d9c7b18253017214dc7bd81991ee102e60d88f630036005403c8133110e3ddc26480b9016a02dc06980751ed618744f889c70959094e0d88f630036005403c8133110e3ddc26480db1ece176c2f08f7d0abe14fc55b41b181b6094c7b341339cee0d347b78331065a0cac7bf8f6b1eda186c8c587d5106204cc7bb81b108ea11c44f541339cee0d347b7832d1ed60cc47bf861b06563db48c587d110160cbc7b980db1ece04cc4d083a7802600540a7814d0ab20e4c8e38f7c8267036c7b38f630266094e2f0902682670d347b7832d1ed60cbc7b9839506623dfc30d832b1eda462c8b987710fa2446405a8253026614c40028083099e25e214cc0150407006c06941b189924c6209dc1ff26c904e62238230826f3d9c73b815f0172030c062813700ea04e47b58f6f1ee204ec7b98a390726459a09dc0b9018601d4a1b8f6a826f006c00a8547026d04e60af80b90186004c00a80751ed621fc83c806707263dcc0428ff30eee11143e28a48826f3dbc7b38e770c5a009e19d833d1ed641e47b94013802a00bc01482031ec604dc7bb80130a0614047bf8f7d0bb63d9c2ea80d31ef60cec198833d02c23dac7b78f73027241e473b40138f8e06c40138f6b026e3ddc1018f630cda004c1d38f7f0c460a6c7b983351eda) (q (ReplayFast.packedGroup 6 0x4cf46e84e7d8d8e1b2407f4e7b85d23e7273cd34b1a1939de1ff83f0975f1c1c2b194390daa1fa254cc6e515311fa63f48bae892f20a440f84968a0701bc28191909ce3143c6694e2d8a56013c24b4dfd8dae37e628f851d007505fe0bf85609bab1d346fa80c50bc936be2d58d7a9b43064c09046018cfa180416d8670883f058c20f469f8d3e3cca6cec3ff05ba479a204c4092759219e2b6886699d7070c64ec51f01fd324e8888db098d714d44ba4c6587f60fc2631d0eb21e24aca630c5170ac131666a3856b1b3931461d38a7302162a6a095c12b0005311e6e78dd70c7e371a620d32912d501f602080db02ca01f248ac91b122930f63a7842b004d30de16e949c985f0f0498a4c1fa38645ea607c2db0c0243ca600c5a918912ff635092ae97e7343c45bc5ab16ad194e32988b716ca041461a4a5f951e16ac52f4beb8b4e2dca0c5c40d0e4a1c9c0c54be9897250e20bfc5e502fe083c5d644218b4e10825e8c5a919a52f165e287c29797023c2cc84fd292d09ee138827b00752f163d08974872b0e54564810b15252eb612285e4972b088c8444b5f8b52357a5a6cb1d0b4e2c6a53aca752b5e041c0828c3294eb2b4c53a810b15392d0e9ac8cea9647038c50e4321864a0c848494b219ad216ac5bd4b0fa6ae2dda581c50f0b62150254cc6e70dc2327217dc1f905f51f560fc87d494f30ffc82449fd8da227f208ac603022929be27d942692db1b144b64a5b8eaa574a040c20f010108e62c3823894a7035488f4a4d807e38b2524c70329f128fe29994be94730724a584a2d8e5631024d0c03313411bbe38486ee8ab707642ad4a2b8cf249b2510c08d1f1928462058bac941b038c8e44a0588023ef2501c3731795280606c918293fb14746d741dd8e4207724f5c6eb1421279e2e5958a938f008486049a1803e46224c7c6dd17e51bbe37086ee879b19a41e645cf8b9e516a4c3ce7119f519d63378f570ce9232e46582c692ff4f6c5208a4e92f301848a342fb81ae0bea4bac2012ad5115e10b933088a3114422b872890bf130442f49718d9a3b224b6c6cb0da655024a5c40f227d24a61ed93108f630f143d844ef8dee50ec15693ec85e3538c63182f1208a30f2178c2f1125225b4a718c630ea20bc42d6894b286655643898bfd181e15a42c58c2f09de2a624a5cc1f129631824b6cc1f29c6318c63086f7129525a63aa8407258e0cca4a8c701295a0dbc21c929e925324a463242f185e21d444b4402d8c0600b24a1c2a7266d0bc64b482f10ad230bc36c85ab16464f54a5b8683022a3142499c6f70be250eca6194ba85e30bc460795d312650bc64b68a9912a2319463092df05e2318c38986fb0dee2ff462c868b2b610bc663086e105e2192c6288133172a0d1c4a191ae92df1bdc389496d92ce25a6a718c6292cf162c4afc3e10e35255e36d941c92a325bc4b894e318c64c9488d843d01a5252e3238c58928715ec617493f86760b1a499cb230b5630ba494c5c118d6311a492c681080a0d649bb4921867243941f8491b9236372c3488dd092371a243458dc8922b373c6eb86871ba9243e838903902be3cfa1ddc3bb0299241e33a866f066e1aba480c75525fd19a648085710cd1240648085750af63402480cab50ada2ada45dc063093d1e1e3c388bb1f0523b61e483c10241236e097839c918304bc2a548bf851a44ba451c2e304c1226620081bd2929224637d95e6911f4184812815f1e110ce619c82a887cf085c221424d849a0f9a440c67b27a91ec63d894cc836319e40d84137826e18d243fc54d1b09202e682857b15752026326864b1a8d1fb60af81611d211fae0fd822c8fb3059c91147d582ca42b23e8c54d1f7d1f1e0828109167d1ee62f981a90cfe06c49c3805d05fe02c23d8c74f08ce119498d87428f4b018c96b849e8f0f027445d901f05de40a23bcc09d05d63b123b0c023006a047a3aec03500724b9c24f47578236044c2ec473980c6491a33bc6770e72041c0858a968e732b340828c2c8d3b1d549e2466d8d12554232ac6fd0e8918b627e93388c4707c402d81ee8b7b03cc95d44db8792136a2d7c3671f5a52622c4c0ef0389156e077820d0389152e082816d2a92450226dc2a71f6100260048a2d09b6193c3248db889b728b426d8dc28a37170c5f444ff8cf650aa26dc603145a279a258c19126b9116633e82dd07fe0c421e1cda7258a3682142c11b05090e369e69143256504661b383c302320e32101c459040646ec37286e719261b7c3a684390e8512be306872724fd080e1018458895b0ffc18544598dc211646da446b8aee358222cc6e10ca234a214cc683053110fe20482792af10a161428006884316ac5a14203887e1b8c3288d210dbe192c21086510dce080c2e48df5088231da210d3ef1409080e353820287d7340c1f2c5ab16990e9e1d3810702122c921d3cb61020a30c21cac39516b604146144395820e042458e435187f6119a1a6d2d9069a3f1c0b48eba869b058c0ae8ea086671d5420392ec85e331643228c6085ab40ac46042d386be4cfa14dc2f123ea0dea14cc6dd26a90a5e06f915685270e6c29a914484a70d7c9fd889521d9081e33e82dd0ce906a6270926e82831c7c05884f88273083468880ef294904de36986cb076904ce340827d2875031619e934e8173055c0908fa0814b) (ReplayFast.packedGroup 6 0x4baa513c01d13da1d3420089fb0d921b0c12c95a72b3927ee9a08881005927b64e4874d0802169c68f85c10b9e1cf40de949f2b323d743a086d521fa0cdc9ef463da41218f24edc4e10b41275e2d58b3c874b0e94a8c44098e0210224e9c01d0dfa10c24e6c803227d27262d58b4e93872d242d48d02928f16ac5a947b18d064cb21f2c5a707c910be32589468813007421787b088070f3c201835904f210224dfcc7d0c9631fa4ddcccb0c963332204c40905924474236498f9baa46ea4c0c49d14550fd61ff83f492e30b74a48820692a73204a218bc2923b1b546e948ff91fe0fbc97a48ff8cf613840d486730bf248e2469d2eb0da2233627081a907de1682463c01d1bf253cc01d46678b821b44365859d0cce033a332cf97281219947c34857963209ac5a7453d8dae0efe00e91f8871300742e0895d1baa033a1a6c11101990a16350945e819f170498f4073850a01ca066c01d20bd01de00e8273174a17fc6fe4075a99a1b34895859c80e700747c392e105b237e2038c20d03b20912033c01d02362baa015c0ed029d00a6522814e803b033400e83dd005200747db94448053033400e802900ce4c244e18389139a18fc4df40298052019c2988077118d00a6466801d8056540447f930512a60334120802b00e601c4014801d28260b5408081230ad216341df853100ce4fcc899898121d6169c44a889b137620fc3b585bf069a033a015c0cd07b601d403882c500560a0436d853d0eaa4ffc87c453d819a0f6c03a8071058a00ac140944b12e100ae29e898f019a0d641ed807500e20b1400e802b051603341ed88d3123914f6066853d13920f4442b49c99392263c066807500e20074015835907b60a2c16249c98a7a2724066807300e200a400e83db27b23a1c11e81249393033403a807107a23a4a4dac3d1080626be3aa824308cd14f64d780cd07a2445c140853d139a193c1408a26935f26bc2f089b4935f263c066807500e200740158407135e0d64162828b27fe1b6c48449b5935e01cc038944b033926be1ed80cc920319ec480499584824ff21dfd3bb077d263e982898f12a70334033913307b60f141e795011302254c2bd86e704a6169c16989b5137622bc89b498f819a250447fc067135e16ac47f4971819a01cc0388243033925063aa840723250efe066807500e60efc4b8898e91cb057c0ac8dda869b04b481b81ff02d9033e066807300e200a400e80cf1ffe0d34a0540cf8a02033a469c0cd00e601c411e89da919b162c42bc0cd00e601c412181a48a1b04bc1af9462869b090408f407782ae44cc03389b500ee01cc0388029003a048c8b889ed069a04242eb8940857f098c770418d8802410a067c5a70b72215c8c792550956143429740cd831a019c06789c3019a0f5c4e9864513990336067818d00ce270c06682bf13920f8c03991330b1a169c38389bb0b7e4efa15fd171139254040338029003a50844c0913302460d7cab281090fea1fe415f812f208a26d215fc6f100ee01cc9fc839c819f063403b8075019e18dc342930528421bdc1eb863922e21b448998067130226544e49501057e275c2d585a711fe527c4dd42bf86be1bb420a92b3115222acad887f7100a468c1cd40cd857e0334067c0cf0dfa4fbc74b853d80ce3a7215fc0cd019e506498240cf80ce3a444e989c9031a3a44067807700ea18dc91e870507c61c0c35682bf14aa23944fd85750a790afe38189c91466233415f88d2919b27242ba856d119928ce29e864b14663aa61408ee0819b033403389c28a7b01d403b86370d0a019c4ca8c6315ba51ac4c040cd9d52019c4ca80cf019a4c14a0c942113ae26042218415139a275c30a80cf00ee01d429e86af214e18748694ea98c8a3a5a4e4c18d0792063403389c907c2274a4e4c067139a272474ec64b137d272603389cd1302265403b80750c8a270c2f893ed216a18dc37e89c90d0a318c4eb4e99881a02bc3418312816b02d403f4e958e9a54da749c2810589276e08b819c92833f1c7fc853f1ffd24b61b49592857f15ec2ba89da831b250415f818d226627b4033807300e200a400e892d2a02047c16a858d0b4e22bc4dd492d9d2627b20c6c2bf13da04044a0930500ce033c03a807300e200a400e802b22e244cc0918125034a15a42d389bb0b0e26d4372915106ba0d7c20081bd130206341fb8971015e4bd417242bf92824c144ca80cd1d2a5404122822300ce44cc2bd8e99130243ac15f889d22e2206474e892d0f26273274ec40b0dba1a0c8854e9980ea01cc1d993bb081e019c03b80750896205444b90830e1a1b8c4e14e93822e3a4a74ad133047e3a4e2d5913693db01cc038819d1f42540215fc6e70e1a22543fb807500e20d7c1bd82bf235d24764f685ab123927264e485770ae2276a4e4c9b50ada26ba4a0d407128114f603b80750d0a1a2c34489c30a7a27224a0c0cf019a4fac221899500ce3a4c9f5807700ea26044eb89bf082a250474a4e939d263a5e03389cc9d2b55cc4e14e93a7d63a44033863f13853a46067807700ea1bdc9514e8f89fe1b449754e8d8aea4522745c6d51bf23a2617183f687eb19f416e92f307ea1b24369836f043e1ca439b92ce9d0f01c403981a29d0b08a48d780dd02e53a0e9048fb89d031b6ca6292249cff00dc0148c2f21b255e26dfcdbf1b82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ca432889e68e8317143a04f29885a19445a795b70b4e22bc68f4b038b621b948778847285a1864581442d9e5210b4796cb770b563592795c42506a13ca6216865113853c962d585a716d904de382832f066204da74ec373241d10b6384842d00111d063a68740885b3c94216954d0e9a3a72792c42d054e37146c487051e4a2bcc2ba90ed11263ca46d189fd25c206342d694409e4b10b41538d890e0a0f2469785712012224c7948f251b453ca66e2836f0ed13c96153801b1e3f0634a2a843524f110b63288075085a1944682442d8e1210b40ab8f1f078a16344b44f1f8ca233142bd8157054e1c1400d8f251932103c78f4c9986de3264a274f258b4e369c791c18d086f10dc21a80d2885b006c79183c506662504197842d01a53c8e3288cc5054e1c147918af715b21b842b6870d1e3e224c207836f031a1da45724f238ca21c241e488091a2615b4a598f1e993b0dbc20094ad087232666c283bc985f06ec64e49d78e0a3eac2058367003630bc73f83c12af20a9c4eb83b50772292464c4f21881e06324e3c3c1138d3c7e8a4889d10322b74777c6b30891254621283c527e101de380843900ee254276ac51d25d1271e88b827f087e0ff436e836f00361c1415383b9138e03342ec928b210526fe5018c9a823309fc08c490195c21fa21e8c9bf07a2045c4808b430c963b545df94430ad2192cadb8eef0b560f6c4b48b529dab045c1ac83d11202192c685864b0b562d4c4a083db1daa3c762d388af1a4916f61e78d1106d2449c139827f1e1a1b742de8f1b1d961d5c2fc81111e29240678689010c9656dc01689469e3716f4a454f198a323b2a78bcc150b4e306278ac36907f6449c1e7827f225a3444788c0ef023d0f464e1811710120f448a485691dde26561ed896887a322543fb8c791a0a0f444ca948f18353c3e1ed8ef09e1b0da41e78a1e9d171d5444049958b4e265468f43d186d234142d585a7169e347ca99824107a222bc9fe858d2a463a2a08bc117138645b44f3c5ab2b6d26ee5a9842f8b56342a08bc11713ce20244df8075085e56dc32589bb1e1a45242b688af1a313c3644990ef112a21cc3fb81bd1342100480285ad25c23e1c7cb86d50596134cac9896b258208441698623020200748a082f09e1705648b0411793ce01d44d0840106d2045c4f3842f885e56da696ccc30b4e32fa4f3c809137e331468284151a5e169c68f88af1a2615b463188a50d1216b4acc8d2c822f06f4496807313ce25ac08b821f2b320452039c1bd08020da44968073043e25aa782cee316a93c0e2df8c609e0316ac65f4efd965a16ac6394efb83fe141434a8ef98452169ca4b4ef7881a4a5277ac3591de71d5412080269de31d549d141178816045c1e649c39392341208bc117047e07ba1e8c56912d2296c1e885bf079925a612088d112d2296a1f2c3e513853bbeadd95b6937f26fc63c480980ea34cc4048d449ddb343c6858cbf17660d1c8184ee798e6169c63b4ee38b563432769ced316913b7e35180d28c7b18f4957454b844e152a76ec6ab0e8537563a685cf0b822eb23a0cdd50e8101de03b88609db70d4c0694ed9867643fc1614ecd841e054a4f6d3cd2282098c08089ec987b3cb4834450d8de614324f6d2f1287a3a6249fd0ff058924a6198893e875f085c10884f52ae90b4e10b94e680eb0ebc215888300ea0f7476641399d26511a03ac3af274a0ebc49489ed1a020f344f68ab51a1a1b941d780751a1a10ac44183fb027230f42048c1516920b4c639438f8ec20e3a76bc8831d793b565a1864b1a3231f41298ac09da72d542b68b4a9da3533c0694c3da74a10ac4418241066630f41ed83570b1a296c2e480d29253090c49440758b8201d209cc42b1d4e0f3c09c93109d17344c63c8abb025e0f3c81a48c1844e230200ec01d1d153b3e00e9576975f00745d74dfd803a37f26fcc01d1bf1375600e8dd48fd300743f44e81803a3a024bcc01d12f109ee00e827a988300746204675803a19d2766c01d2639115e00e845692d300744b4475d803a1d722dec01d0b79176600e85d89d970074ac74757803a1d5a542c01d150916be00e85ae9d9300748c04997803a265a763c01d29b9151e00e8546818b00740624ec3803a578a5edc01d17b53b0600e95e0941700745054ebf803a489275ec01d23c110c600e84309d770074a7e4355803a0d5275cc01d29a13ade00e9508940b00745024a11803a284267fc01d19fd173600e85cc86db00741b64ae1803a2b825d2c01d17493ad600e93289d670074a704eb1803a4b9a757c01d26613aae00e90649d23007496e49d7803a43624d8c01d24b5215e00e925c81a70074069403b803a00ea1d7c3af1a16341465f8e9113ae215c8988ab490af1b645a4874d1a16089c42b8c15020a4d045d9826b261e1e4a42bc01d1362551442b80d29d3b17049e04e91875e3a747488d049d3b0ebc6858d0513af192c68643af875e33144f68e9113ad3a5e34192029d231d2c513c6d913f5215e1b483fd087a3ab499243af944e251c51389ed0e961b6474893410b560f941d78b190b82215c1a393252782103c91a8b2c9d27042c0838a8c9d23550c4f6498f803a1bd42e28585131d3a1e2ff93628ccb17043324d038daa4f7a575cd85076d29561b483d5143d27b64f68a27148b16ac8b64a338b82) (ReplayFast.packedGroup 6 0x4621d1ca2b0cf217cc36d8705054e4fb4501847913010d8621682431dc20a040878b0318b619241b04243885a043c7ab8f630c8a194408ccabd183a04641e4801b0502090a1b0c01b18422b041e082810232090e1d184af0222282a087c3a9085a090c3228651021e0d84770826309521bbc6928d06895310b44a88361821e090c328864507523d5c683815709521bbc386889321de169c37789ff1a76348439885ab081e06345a8410f821e090c3288645075210b41b08d070be624045154361821e090c3228f570ca2341a087c243021e2c0c2168ee1050619e4a4686510c8a006c2d385ab1a422d442708df91ba5043e1218f570c8a1944216801b157a169c2d58d2116a219fc1b0948d093a126c570810f00750d86216801b2afa4ccc14186d30b4e16ac5058d2116a2043e09e810f185d090e1d4842d0db6006c6cd83610be619e4770948d04c60a0c1218d251af635442ba8e8d11260dbc7b38705054e37f43b48d5c9a4b04242bd863a84870d845818f670752090c67ac56d0aee3462121c361075233d4324842d1dc2098c6cd8ac10486332c2d5870d0c762d4c44e81010b4e20647978d2499eb0d84581842d1dc2098c1d48d9b15f2363c12185ab201218ec5be889d0202206467a85a71e5e36a2121c3c90eaa090c7954b03885a254651585f30752240638282a727da11e48a94361920225443548f6306f20ea46b68d7b13ca27a46b9923f1aa243b4324857511262b7422e8b03081e16b46ae8f6519b60d840c68b609ecb055c1e2833302420e9c800490192a23d8c1d4842d0af624043248f651a8924062bd81091b3637346c78e8d0a1218ec480889492a33d8c0ab83a9085a1b6c2f882a712a253027b1cf5707523d8c7b3cd6d0c92342a7b1cf631b9a19246a24f639ec619247b3856d1a313d9e7b18f658c9234f492885a70b5634945a98f2115b93d8e57c842d0cfe52342d385ab1b522df411f8f6304fa4bc40878f4a9ec70dbc44c4f5f8eaa43e27aecdf90b393d5e1d4842d0b271b6c00d85f1054e530496680d30662164c4a8c36f1ead164e38282a727da17c400d83c91d3a0b04542847926650ea621683a90b2625447adc6510c8a10b474d8c1c9eb30a04abc4951885a164c4a88c311d370f045d7c281222d254621685930752254432485ab18422d4c1e0836705024a224a8cd6d18b60f041b3828125122542371c3591281164e21683a90b26191432886e3175e15ec6834baf8dc6164c3288645085a0ea4683842d075234ec08486e12292531c31d88950d7e2406131883f1eb51b8e21683a90b26194448093468b2710b448083a91d3619242c98f591581164e21683a9175e240474d86e30b26098c1bc8f5f0e1a18ec44a889302120e9c3fb887321de35ec6b9837b06ba3d727afcad10b4e16ac57488af14e53d7620093128b2710b45d7890107523a6c3248ac10b263d662bd8d0a8b271b8c3868895112621cc8778f5d1af635cca07946d09a6164c7ac4f5d8e1a225441f810922a21afc7adc52f091a55f274dcd6d1d3616ac4578b7c9eb34a746ae4e9b9d3635b25d7c7070db6006c33c8ee114563d54a468a7f86de265a480c42d14fe09d4141814507521b6c00d858717d22ebc9998479120129fe216867f028a10b430683a90b0e2fa21d4c6db003617c415394c114922b5c1d48981150a19e453f86ac950b0a0c13a803a94ff0cc4a888b6b1db1260600d87f1a8765234141803a87531c1c15394c100360f2453f8a8513021fc20a3c2431de2119c42b85e480530ea40a380289eaf1c1496687f1005256aa7aac6db0be62b5a7a9ca650b562ad27a7c5ad27c93d2e00d861309363ac25f4c5f517d13a1638084410b921d1244dc5a719d11506a3a8cd4895312a46a68575159912a62bd856d15b510662d58b6886c3089c876889d1032112c20c841711361dac4498847112a1fdc2ba86e3020a4cfc08181731d0a18ec1b086bf00864c9c8e284a90b6a1502797cf2f03193d269a18c429e8b37e42d24f399aae16a45ae4f339b0a3a9a5b5c0652a152d0e6aa85ab16d5291660a864f1855275e612864f18ad271e687864f1ad11b9657b864f1589136e3f7834e885b1c2400487090dca10b432784db0c9620245608d0b0dc2193c384857b138e2d0c4eb8a449e3f16ac5924e9b8b4e36a264ecb7d193316ac6b646e58e121b940044b0f8b5236a24a8c5ab16f91b9621686e50c9e192c21746e592a210b4325864f0dca34624f3c22323861cc24e3c10910cf1c3431d9151112a181435f8e9a8dcb10b43258b0f0dca219c4e38b2490cf192c53985751e3e2d82372c2a7085a192c4eb8867153643b444990ef153615d4372870506de327464c8c69081e1da439888a518921a142d686350da24b82433c42d0c96219c4eb82a70c96279c5598cdb1e3f142408486e52012225441f8f1e93cf1c14804889d10323ccc4f3844a9e67192c3828f332012224c1118f391af60dbc2008c990ed2103c6ae88a5037a16b479ec8412a793ce63828c9c9e67402444e8819112a20fc372864b0a12169c78f810102122ba464c8f2fa5a24ff278fcf2f0c752c3e78f842d0c962c3a78fc3c9054e10b4327864b003656dc2d38f1f1a493cc62d58c309e5f181429749e7881e3262216c9e7085a3cb2794c149204510b64f3842d1aca169c4578da293cf)) (q (ReplayFast.packedGroup 6 0x44401486510e86254c08849899202453a4a9c5f1003619fc257943b150a10040dc837722591d0e78f85770e8524b609080028e871d0c480c2630f09219e36d8866916f13cc85548678cfe3d7a405c7031d0120263c281108e87453c34ac5ab1671100e3fa87f9225d044600d811100ea193c3288d650dfa169c6d1874d019e1704353874504a710f40694111822200a438483d11b7e193c32886e51b8a36246b28cab145228943a182e704a633c420a8c630d2a2292129ccab080a0d643aa840318a6094c7878af28e8700a438483d10c9e19446e28cab1aca0444372874319e2105445285ab0b4e16b45bb8da31f0e4b8429c89fc8e8700a438483d10c9e19446558d65022236243728a990e861634579825318a60f3c4b48f148e8700a438483d10ca2193c655874318a6524c2d581010b4e2ddc6d1823d27f91d0e00d85cd13691b9632785710aee352a2e5ca9f21fd0d3e3a682988223044403a86510c9e35942d585a716ee172c6d1411182220d3c37280290e1226241e88a5512a11b96372880b0c96193c6a246e580521c241e88989069e044417380290e1219446df8cab14522894875889321de3c346788c63200a1a5634a829686c3193c3a14297a1d6227440c8c630a0a4bbc81881ff052d0d3e1a78361138e275c372880900521e8c65748098052193c64087a38dce0d7c9ce4361869e1bbc370834f00521c244c483d10ca20d82304d14113c20564977434f8e120d3c4e389d70c1215dc4044609901600a43278d41190217ac37388670b7b14949cb434f80521c243d1815702220b9c29880290e12262412185bd22922254449889d0fee43bc3fc8819022e1944678900518c61414977903103fe037c18e834f0fde1e84304896512c6455a304d14119f627822dec029085b31e43288caa84870ffc1ed83591de104460888243138e1b9421685ab120110b62bd864f022a22da121c1110dde0444121853100521c2400d89890b7a10b42078609022e36fc3288cf1145228946b2892d15e510b600d85bd131214c40148709085a045c6df865119e228a45128d6515e61054496cc6325de3bec452442d87fa321c2d585a7166a24b464f41118486006c1ea86dd06d2445c688827304fe04442ec8f1a8487090c4e389d7085a1c2c2bb8d331a82565c5e149018b4e2dec4578da6885b275c216880b9a661d0e3288dc4885b00a432789528487090c21686ef93122544405442d885a185453f89012292227440c840f15ba229428285310dde1d0c52282f112ca258c6058695089607fc77c4a7f80361732480c64f1201090e01487090f4610b4014870904860f423a1c40f00521d0c52288a50b56169c2d68f49163d1d0e3a18608848719444c48c530ca226240ab840f0dc214c401487091b7e32ac6b2835f0485280e64389f38b562cd24c4c0290e12193c1e8442d80521c2421683d0920300a48a488950fee04544808a45130316ac58c49019dfa508c5d99415160d10b6216864f12a22402377c0290dc218241af91510dde1d0c977841502b24e124a8c57d0aee2b2a480c0290c9e1944370836198a632ac6b2836115e510b60148709085a1e8e3d183d0917f1c241e8489b86be09aca11838d2aaa536c3fa86850b5a04a43fc88bf19251e8e32787698ca215dc6b2442d80521c241e881570a621854014864f0ca2452444a8893113a1fdc8778819085a18243a18a4505e225944b18c0b25de4acc802903103fe169c349869501be525a3a1d14911261fe487788950fee14c41af914f06fa1bbc959900513c244bc1048cfb0f464f82377d149112a1fdc66a9415168a22bc44d4609990e16ac59a88af0953169c64f442d87b6314c6558d65282a0ccc5bb436186be4e6a121d151270a2b7445282090b4e1a4c4c3411981da2622043c5f5095d00a60148701085a1b6c00d80870be619e47708a2b291a04641b986d701f2090a08cc6db14fd021e014843900521c0408c808709520d843a687431dba0cdc1b7947d0b27361490b4575881a255a1b0c42d0052021c254811908721d343808df50e863b7419882a31db200845b5898906c104f64f98ac0810f10b4014808705060f2438086db003615d4304849b15c22a1436b813d299515d633f83c90e02006c30586d3141604f4a644087885a00a43a684a90e0220ec04382a308723b72257c49b2665021e1e4801b1d3a0b140438a0a895300a42168701054e04641d6842d0be24cca1dec9a5023d017602e806103e90eb62f893ed08f252ea1d4c21d07790d8630786130da61c7c38083bd05463b7208cc42d023200a438086db00360d8493a85c5220648341d48275150a265c28c83ad26050ea690683a38cfe3d2a1b0c3610cfe10b21b0c42d0c26182c36985f500362a1401487010292090e21c9216823310b436d85f115ae0a9c524867f1301043e121864529c900a621683a9021e04640ab83611dc20a041d18c31186a309c3228575005230b21d1c10f07463d6c1d18651023215ec21683611dc20a040ab810f075200a461243a3823215ec21683611dc20a040ab810f075231a41218029885a3b841418a2b0cf217cc36d801b0e0a0a9ca6083a327da1a1423c8add13022b8420780292b550d861b0810f1eae3d6a1b0c42d1d3610b41d4810f0b26090e62d8649184104661218b0306c21944322842d021e) (q (ReplayFast.packedGroup 6 0x3e7c25c4eed8ca2193c5794edd81a20d6a76cc1c512d53b2e684921307e53b0ea398d669d4f16a45ee4dbda9a614e41634ae195c219143258dbc9d0317fc4eb4d398b562e0a475cd390b5623aa4ebc4df24dd1a1e34389d696ff36942d38d66936b2dfc2d58d6e8723015c87f805507210f3e4da83cf06661b747af83af136a0f3c4a08333065e2344069469f8d3e40ba4dac9b5079e34424dac0491d02173403089b5023e03bc7534ec197ca19345f74ebb89be490233ac5f30cf219d275bd21b20165142758c5f91d39153e38185f90a9e18e274ecf9f1e3200ea3f6cf890fda3e6a74dc4c521913a4e6c283b296c72bfc3268af493eb2d8c4fa436d8136137c1b64163a142058c8124e8d917e2b0a742ce850c3618748654e85a13a18648524e81879e445a73fc6af0ce1365e1d28f329aeb41f47d282ed21250f1e1e38d971aea15ac69f4e71806e009408f4dcd8dba01241b48dfc96c727fc5b14465858e0ce4232423181b608c26e2c2ad2975369e6d3864d1b1636942d88dc69b4f36646d985b11bad363e6c790c298f731ec31f8c7897d7191c5774b63a4a235125afcb5f0b562faa5afcb5f16c5366e865861d2149363e79d84c3218d350603188bb006e047a4fac9f51a81362637b83d70e292d866ae85a916c12f467488622969b2d342d59486967f2f4459f4d739e4a3ce26a7c07518492cee64885ab167534f62d58b308623026404a83109803142ca2c4bed87fa202a169ca0505a600ea209cc01164904c6209813107352ebe1ea8bae96072fb45814d378b824a9a620c5ab14f9159e94985668f8f47f43e38aac85a706e41698c4098a31b346fa43a798a20e9c5684d3387fe1a0436d92028ba317440694b19892214ba42ecd330a8904e6749813916310cb603a8d0e85530cb415445bb90ba169c2dd4d33a40a14ba692c415227d2fa60e88792869b0da41a641bf805e06fa3a1c31f0e851d062f88be8826f0cb409b46ff8dfe1d02683c40b1cfd1d76018875c99d7021c758497187fe25c2663c0751a6532c63a68e8485271bac149475b81d61d6a01ec06d007916be36e85ae993b0254761484b8de6212a42ac20510a928360208a0c99271324ab14779867e1de23aec0230eb908be06f822e98e70c7c760475f81261d7a632d4df1d752ece1ff8bb2985f089c9d9448b89161b3431c4261854209825d9c6b928fd15c62fd93628adb15c468e856d1a1d0ee69bf85171d9505261b3870507820a9c1dc86dd029256045d245718ae215dc6aa4b7b96b216a46a443898b1a0e225bacb750b56169c5994b75990a16a4597473986d21b74923873904fe001a5a0cb4119a12dae6a7812f159d2d062d58b40960b16ac5824b039ce233421b6c3d506da2c0a5a3c1bd27fa54f401a80f1292928461508a10968b285c45a4b039d6e00d40664ae19b8a19046e64ad7825e278254fc5a919452a660a99519041e119a53fcb470b56336a1a6c3d507fa0d346884a459e622c924fec9fd0c8a2dd2508c2d904c126562d5899487131bf41c449fd96fa19045bb49e5a4ea4b548dd49d78d1236f24e3caf7154e10545584995805232343258c868e6f085c39b4947837200ea404c5a7186907060e08f44837f0ffc01b80211d763acc16b81bf01a512a62548c868b7b0ddc67543e78b7a09fc13983e68e87100475a95928b7b102c944839102360db21f3c40b00ce0db41c5438f954616ac530436b86d20ff488b813d07ce44b209ec36907fa445c96483f082230dac1c7410f8222043c384800905020f4409e85bc8e1716ac683413d8222043c3848009050204f41e8c01b0cfe55f424e8a10827b1944324811116fa19443248c98821f04440148709021e27941e88809268a1b6c340827d0b56275c2068e99067e0d6409e86451a7a332c9018d4524a252d209ec11100521c241e886810b56275c20688090dce1b6c69b8d35198e1d0c9018d3a821f251c087870b0ad22794088870910124d142b6857b027a08fc4ca89c70c8a3c7468c49c79a6e34d45dd8d15198e418c1a387431a75251e4f285bd8222251c9a2410f8222043c4f2811110124d144e389fd0c8a16f469e49fd90121c248cd85a70202042469093fd047e04f22dec5ef0b7a466a4f2c1110ca219244f285771ad92796088810f0c9219440888029196235b4373835f13ca169c8a88da9020204249fe823f15f1279632886491939275e5a8864516a5271e0888947ab8619144a34809805231ec3228c7c8d27103c63244af8dc21cc2088c1110266044416884af0d26342c5d9802918e6044460a880904c64f343fd87f70fce204c4e38cbf1dda0d1c3c982f903a62d24200880a938f04444c4c6db12a719fc34e469382220b4425786511ae62f340148c8d13d22794088801b1862262466d880904c609d414193cd229e254c3fb85690ae215f44098d510e061d046bd94792aaa0e349d98345068207fc349916a931312bc3288c310052323408889890f0a098c8a785690afa25a41ed8ad0931312bc3288c31005232340888b610f0a098c13a828312a717c48a785690ae215f42d48d5115a23574381929d1e064ccc09f8cfe90171b6c33f9202895f12bc088828110111d0e20a9031280222d2257c1110e86254c3848029131217c400d85ab07ca3b4c99984af093a145c4054989930216ac4c48b2c8e87) (ReplayFast.packedGroup 6 0x44449080cd07aa0ff403982810222001c1b48391079e1b74a9891070da21b2c340936f1e2201540e0440b821e26d21dcc3cf019a0e4408783d705a233dc3238ccc85a30b4403943919d5201ca1c2c27906d20f3c5d9835323dd0e0e2d686851d1d0b4e2fe8a1083830b0ca69929107e1046e28d80d2822f0fc4221811387e2085c1fb4073819a0f5c00480cd00e60aec00380cd07aa4d74039c11304f2001c089827900e6045c20586dd117600cc74c8683015e0d4c885871103e1044e089811705a601cc089811708161b7433d84f30381044e08980cd022e1b7408d8383070e01cc45d847d23c60f3c23086270c6d070688581f480e7070413c8007022e0f3c06681c10722043c08d838304f20f541eb86dd009201cc3ab8a111e36163473c8eb722524e7a0e0c117070a0704169c40b1fa20f3c08780cd07ae0f5436e8369000e09cc13f912d11320b4c0dc8f19079a04545bf41c1870a044e08b8113023603341c18387079e043c20583d507ae1b740248ecb1b220ee43ab854f058607041508e8d1e360f3428c454fa52254741ad41c1821e25ac0e08519822a30f46e18cf3068e2f921dcc10f0ad2163408a83b916fd0e1608b80cd07ae0f3c2a7862b079e03341eb81170a9e0f5436e83830a3216341c28eb7090612042e9451987060e1c2fc83cf0dba1c0c36b85190bb20a849cc80668bb30b0c9388db08a9f22fc6a18ccd1a8e31fc5e08d0d068e169ca028d270b5a5662272c4151b8d0f0e3c3815b0d610e461b480490bf24b3c16e86b91dbd07062bc8d670c9a35e208bc117019a0f541eb83cf0dba01241fe83690382001c139827904fe0f0c8968d091e0a25ac1c8858d079a3284a248eb887233a741c885d8878703340e08007055a09fc139836907fa01241eb83d5022e1b742a78eb1079a365c33d910b19422eba1c8c5bd16bd07061b483fd00920f3c06683d707aa045c78286dd1ce235041c2870303820e441e1847b8bbe4d021e1c7031d961d847388f0309ca1a0c952910900b6444478d43919e0a39c46a083850ec252540778391121213a494e8ed901a2085ca3443919d960e420e0c0cd07ae0f5408b8f051ce235041c283690dba07021c2c58d222a3ada0e0c5f90e060f0a08bc10f022e19ec9cc83850bf203341eb83d50dba0ff41b480070e7209cc13f82ad0e06127c2a786691b2e11ec4eb80d32212442c0e08ca111d5045e1c283cf021e03341eb81170c5703341ea83d70dba01241b4800704e609fc1568eb10a9e3adc90489a90c561ad231bc2c324e218da2e9d2930d690e1636e83cf021e17e406683d51ce235041eb811707060e143438eb7096e0ef400f83870d7a0ac408790771d96045c6a087611ce23adc88a8eb100b619ec885896b0ca2193c2be85d317c51af60248383070e0f541eb83cf0dba0b0c35e83310a9e3adc443927105ba1ae22a7c54f0b191af62fc8d948443175411046878bbe4842110c5e10442034a1e1c3c30dad174e3f68eff05de30f21e1c51716bd0e467818b5e819b0ff406642d58b4e16ac5b3414195c63a8a066c2d506d2445c1398d11019a28dc76583cf1b220a0450f86dd028244b444c81b5072200247db87510976174c4fd83c30d522b6455d8ae515e22bcc57b8aef0d0e43821e1c6a90786243a0a0c369019a01241f38a3708c2050416ac0cd079e1af43728369222e344450f8a3729fe548c6c88b3f021e0f342c68057022a0b5457a4b3f879e1af437280cd06d228dca7f8d111b222cfca91858d175e0e4416a4baf95fe2bd43268e8c967f033402483e708c2445c1b494ff019a28dc02483e70dca1af41e786dd167e120c9494b3f89160f34342858d022e24a47f980571ec23bc477d492987e20b841f98711836a034a372c7511b111af606686dd00920da488b8d1107ce09fc0898f18891706f428e84e30b4505061c88140878f35dc91f8d6a87870f0c2d38d631ad21a2c6b2436b8bf6122a0a0c9290d5d03361e786dd019a2d8c024836914aa0d345d780371b1e1b9423c848302824844087836b01a23b6494e859d0baa369c25d8d890d7a0f1c3888b3f18b21a246cc856b1a851c463888ee31da51c4626590c48d7b433c6df8b3f0e221af46a147119a721a243268dc68dcb363c02480cd069a00dc1b483cf0dca3b6428e859d0e22034c6d3871b1d3535de6bd91a91aed3a6e5d78009054a18da6d3cff31d9e0fc2388cd8f009203341a683cf006e0da43728ed90a3a1c42372c3cf019a0da4024834d006e363c7768039175e29545b186dd01a23ab40e0836b0cf61184908899f0d0a177c37290cd1d360f92372c3cf1df63be41f286e51b4d3bee77d88bf1a8d3bee1b08da69df30f94778cda70ca2193c6558c6319e13bb62c3929d1dda3b624ebc2e113ad3bb675692e49b1f0124066834d006e29541b48b63079e0db426e836b01a23b6259fcd790d1235f2210c421167d311ead68d7896c709fc9af42a985920aa41624ae195c2311a066c391019925ae7768b62819b0da41e78d11222e09fc066811f01de25ac50f80d10ea2362477840cd86d23444765911704fe0a0402483cf1df2047c73888bb01de25ac1f98ead0422033416a9115079a363c7464ef986d2344488b827f04e6287c02483cf0dba047c2c680ef225a25ac75880d11de33b7446540cd8dba53dc888855f019a)))) (q (q (ReplayFast.packedGroup 6 0x9c22fec5a71b5517ee36886d5137d17b6904901309f110e61b78439259509c61388c0e8bd319ec13945df854e514a2ecc06105151716a2980ed193516be91782f085b70b6c285413d803e00cc09e4571884a25ca2b3c49f117655a2285c841071511b6327846c890f085c10f81f109da168223ec0ef20fd118610f82171e790d5612080af2ace08644688355061e3bcc19a80d2848702bc3418241080e090c840919e847b101c1ed823c803b06f497086230039102e1bb953c828f1d540a34281800e180c3258641021e0a041c8840b050a16ba205c40b0ae2043c14083910c96121cad2828d08c22c442d58bcc88c3508c3fa87f908275414207836a8817043c140839108250a0630184610c96190400d810f0e1232ec2b38281081611f41af850b07fe0b7426f8e8104c64f343fa87f92a5e1714570827b06ee0f5a2e2c2e706be1054a3c94db071a55543b381fb0d0a0c7428280df28be09dc8ab450b8c96121c2e2850b17091716320864b0b8a3a9c20a835f2846510c3fa85690b520f5444d8d828b8b10541af891916e22c44a11826b25f21fd4a3c94db071a55543b385ed0ff20d140fd850527d20e622d7cb0f13f911f614084138c96104a205c2810c96102a140c5670c96043c270843f0ae2291423e864b0b5e1ad434292b3071a22a413587f7050116be320864b0c0632644fe45718c06192c4ca8b388acf192c2308a7e8a1716a46da44df87fe0b7483b84591d0202540568eb5193a31921c1d2b30706401208bc2dd022d121e3258641090d11b630188be88c311b4230810e890f36a42d48b7c88db192c236847d9b5e2e12236c10f0c96110c33d869d0d8a1b1c4e292eb09fe0f4c7a744618eaa0fec90886c30d923eeca67908f29990b5e16b80d2887f138410389710da20e221f3c5cd25950f5e16e945f0d46045a1ead0ef0ff20a4a1e0c5f917b50ede6159141190d0ece1b18674872b01ac3ad4205840a2f2a01ec04d00790e2e9d488c6871323fc4694385838e0e521b6c2dd14f23d321b5c6a11d29046e468811a86cf19f416e92cf0d723b7c73f434f8bd230021a6ccff1eb90a7e14f88a285a70e54535423d847a11b2151c70708f90a3e1fd94ae85032f34a0a8b1084ff21f493342798e063afa139c4e1120d09868a08b748383092414741498412261a03bc36300ed04462fc863c80ef1a9406940738ba210c2033c06716b2143c5ad40678a1614245b340499456043a003c36700ee01241fe8369000e0f0438282a728a6452cabc80ed04e609fc0a48c9b0b5e3eac0bd85fd221a2d7a003c0732a8601cc0888369009201dc36e82a30ae20a0431581c104f20b4c033800683831b7403b836900e60444151857100920a0431595a70382001c3ab806704c20b7c06941c180920f9c1b483fd00ee2e940e094f0850301cc08882a31c5e01cc08882a30dba0da428b80771a121bf48dd85c50acd044603b86fd06d20ff402486dd07aa29541a6953516c6344401c85fb0502373408842a380e60a8c1b480770dfa569c1fe80490e9a3b42151c07305460e2403b42a386d20ff4151876100ee1b7403986fd1ce2444c36b85f9069e0442151c07700e61bf41b483fd00921b7468880071b2e09cc13c81c1055a44b4151862b03722e944cb928b090e0daa151c00704fe09cc02480771b9a17ec2ec407780ee0a8c1eb8890854701dc1eb93eb00e504f624f926080ef0ff41c2957904fe09cc1e08f59087e0da402483670dba01dca9a8d0707ce118409e802d11322dfa09ec67b077e137c4834077870a012421b838507820ff48a5843f2af201dc139813d1e260a8c1d988c31b7901de1c2807706ce0ff4abc827f0782452c024867b07160d341b685ff120d0e2e08f8f1101e64bd45af407787fa55e413f83c1087e0da43808439295a01dc07a83b6870b0e1403983fd0dba0b444f2438580e60ff436e8e9706d20e2c03995a70c6e0d9c1c283fd005a1d346b385a71b4a1cf4a6793de871701cc1fe86dd1d2e0e14039836907fa01242ef83d5069a0e2c01c81110b823b522efc073079e0e141b483fd0cbe177c2c68dd48cbf0d9c0398d111b2e2d7c003827f04e601242ec8df90b824ba231bcbed00e518ae1b38b5e8c4f446c35545fd809237e22efc7610221176600385bd1749174e1d28fbf0e89164e74f8fdb1dca056c80a454f9dc2043a28dc12b1fd1146602d811e88fb3a4c1f943d399ea0f4a230c7012b1a52b421c8e870b250f4676f932e86cf00a41e84077a22e0ff402483670dba01da221cb610b56169c5b843b9877216ac2d48bc688172a7c59c43d1870a043a1dccb090b4e2c2a1c8c5c10cce28cc4668c50870b1b7403983fd05a319ec90142818bfe1bf4350928b0c65070615695a4822705842254111a92a1624066c0d105ca044a039c2d100e60a04003836907fa03341eb83cf0722043c0888cfd1bae32e41ea8aff1ba21aa448a8dcb256617bc4548873038254541c241c1a56622c440c88a910e610546e88bef0cbe56c41658449044e0fdc17482eb1706077c7d1411180e6044414083d0822303341eb8391021e04441688d470c8e373a088c3b900e60a04003836907fa0e4406683d507ae0b440888063021e3c441f983f7081e0b2c205917b115222c4439881929da32dc57e8c2f1701044606682d106d20ff4039828107aa) (ReplayFast.packedGroup 6 0xfe61fc8c2c82572a4c0958b8e883f1b4441d43f99862191c60a43e78c9a190c62d43c3800e0ab42a790e882570f0c095851a87a73174633864718450f0625083c105663a121e0c6191e7d0eae32c84d88733166442a437386e62e5a1bdc75512b20fec1e282e127ea109475c8466854710941fd836f054615c21b6c4070db64e82144c21f1d5d09460bc8d43005222fc0878ee104c61b6c33c8c7d085e2d4c4e789d113963d7c6658d0b04a215a41e9857b0dfe351420a800704fa30845df835f071a5554a3c87670a0a0c740ff834522d509460bc8d43005222fc0878ee104c631f4373870d112a1fdc9e6825081fb17cc14486db07fe10fc16e92cf1d76319475a922925e60f9c35c83d701fa0f020bcc9bb0ea205e45138d2e86a34a740ee87168687162c38c417982f22b041a1910e82f309443a88d0b06863edc08881791a8a0d44a198c7c86a315bc084835f025e4fec3d4880302da44fc4f08223081e0d44665434387960d0c1a4d04502210d0e1a181791a8a31f40038c2107c22b0409783dd19962784a6d876d04c622c477089f525650d0e3c29045000e308463e8263279a1fd43fc835f02f2351408883e12ab22b046928cca85e717c437b8dc482f30944685817918fa0d7c37a874b283215a48988ac12aca04243fa90450ff2044489f850929361432128c00718410446088841e833f1cec1b6411185e604440cf8cc10ea60d0ca5b8d128223346468d81110c8a34520cfc2511a3a0d0c68981111a2a34641a48bb5068e191468d874b286644c463a8ab7033e52dc5a5419f844e067a1a4c3431a261a041a482511a3a1b6c0878d1b0e964b8a1a4cd19022234541a486451a350d2668c83431a260d241a3837a86930d0c6898349059649041288d1d0e961bd433c85f30db650cc7708a2b0e2a52348988c7507563b1c3ed82bb156e174c9e689a50fee3a7c22643498686344c1a4837b915a2ed21aec439022d0d261288d1d0dea0d0c68985f3068e0d24224840f0756438c3f29139279a0dec63a835d07310eae1a182bf1a250d2640987e3057e438a128c1111a2a09443458d1884a304441d5872b0686344c128838d18ea34640148d1b0692103ca018347176a22b41e5827d2aad0d26128838d18ea00a468d86fb06de0d0c68983490be60e66a4286db13723b845159217050609d423f80f900750d26128838d18ea00a468d86fb0e560d0c68981110d5250cc1e5872110c209f4846425182220eac1a18d1304c60d241cc8731280622a44398d19067e044468a834729da2ed468b868107fe09421ccc41518ea044468a8d190c8a0e621a4c11107560d0c68982cb0692500c207841518ea0dbc1f8840105e50d261658263067e0ba45da868109590d0e0888d150c7e3462088c3f902225564660411187f21eb468c834900ea347468981110d0a18544db89b30686107e0038c1686874acc45888191156201445487f7082a0e341af914113c21124225826704da44bc8d181fb26ea038c1a1879f13e21d621fcc3491a32344c3258d1a8733157468d43498c560d2430186150cae04cc5da8d190692346caac8cc118ea17c430a883b10de1dec4349173068e001c60b8263279a51e43fd8d1d0fce4fac87182f905760ab415b918b149a3c1a1a4cc750db6044434280070f0a305c131810f0d4219e468e838d0d3a3302179cb4b0b563402088cd1907f2346c088864b1a250446a608007182e31d41af8111112a1fdc480837a8223108ca4e85f907f2346c0888007182e2ed47dc8c7524124a8437e8d1d05c60d7c7e282cb2292153c5158dad04c60ab41578ec7051a0dec07087fb0fea1f9c3fc82f307320e741a486b3083a107c79f4111884619f409983f91a36108c45f8705054e044236bd20925050fe621183f91a261b5c68e86f70bf2001c60b9559250618d46609209054e4abc63a867d1a32348c5da44238846043c68d44239a2e001c60b86152ab2330436b8d1d0f0e344c2f58d190d121fb4136855d18ea0d7c37684152a4a1d848be88a923161fdc439888b0f9a45045d1847701ce108a3f6c6d71a3a55646608007182e0e343d6c55d18e91e1e36b8d1d2ab2330437b8d17000e305c2f894c10c6a31d4146835f082a34643b0c6ed168a0e6236bcf4100e90fe67419284803f007c87f42579d6a0fe207dc6d704ae03ec763475b80de024c27d878a8eaf4fec4e6473d83ea07c4077955c8e7315440a8402b843600aa388c02908d9090e7868242840f4bcc36982068ccb1d3433246e5880219ec97b88632b311a362009202822f0ffc36d843f0be630dc16e82891d02319475a833d25e61ae408b80fd0d191af637c87188d6b15b48a646b18f3a209c29f85010f5a07a2352c6fb0e311a8e35186a510ce0482352d41f078a16341e68ffd0052507c2c683c512d229d22fdc6cd0bf51a8e2128755078a3cac1e2823b0d461c141538943127a053a351d41f00111a1e84e8501214519d61d386530d1619da313c627285d0dc638383708cd31b643a581ae8cbf1d54969463d8cf23d7a31bc5f31cfd18ae2f8808722a513fe2f984fe8bff2fac55d45c58c16183403287e888b30dbc57583f2886b1c142e24373979e042c589436780ea333a095c00302560bbc7f8427b86de4b2c21c92f3086a0d9c2ff81b9077e09ec054845886e30dcc86e427186e2)) (q (ReplayFast.packedGroup 6 0x427423c82a30f6e04da002c04b213605a481281c700e2048c88e90610fd61f043bf87c30f4207ec1b490a10a6e04d400280a28247035c830823f0f19012e02580d501ae3c2488e90608097048c850853d204a012c0e380710bc212b229ec1232142012c0e3807101da05ec8d890a30bc241840ff924a8247071c29e90250aa6048c7844553809601c426684aa8a7b14f429a90a30096071c03880a30f061f143f5854d8bb6418229ec04b038e4cd40e3807122321f144ba87eb209a076483044ada0c249243f544ab94a603548c244a381da001c40644979e1201c40414017904e1e7425580170269048e076805502ee048a201c35f080645021b4c19106d103d6784807109e63e94273909f099203d221ac9f50d5242921dec0070fbd0a8e03191e3012e03bc23c867f0fe212e208cc5330a6e428c08c902483cf506c3b9416b88e6124a0b4c1770f19058e26380f4826f25d482640f5abaa294a038c00701ea41841de81371e12058c85081691fda45a40ab820f01da0a8c0f38e45038e01c42ed90a30bc641340b58fa5007e035483f909b02560ed638b909e85470ed41224071854601c21dec0f50777178483043b5879e04821d8c0070d46054a09bc0f520c2178409b90a101ea41840ab935d21fe3fb4010800702ba108c812857d041e053c7db8a74826f03d483090a102ae1e3484d823707623fb40ae9025003e43fc0108025029e05347db83b522023a4409b8b98876b4284295909d097e00a468643b182ae4d7212ec337212505ae07a906104ba3c242f090a102c605a40b58fec84bb055c9ee416b80b6079425183cf2249047675582c681eb047478480f5204a05840ac90a109623fb207ac15704ba36142988d09042a025c08e8f09005203d481f836910fe427484d8687098249544178057173221b483e85470c0a3a1432b40f582ae097407a811d1e1242840b3816b1fd9097608e8f0902ae09747f68167214204e6aa991b121463fb41b4909b009e41340e4822300ae4f7487f80071f4a07b401280d70256427c83e91b121363914302813902a248242fd909d11be13040d88b4e8273013c2988551213a1a1c23884c124aa04e424b436980b224fc15c8b9884bb0474784815701da05ae003955c823b088c0ab807902ca05ac4478fed214203b412e811d0aa21ce421a84ba823b097403c822302d642842a681651fda223c0ab8369076204741d0c00702410476003821b038e034406490a303fe03b406d907f023a05441da86fb0b19047603c93b1213642648268687213a03b40348e450a6215242a9811d1f4a016c1d0853d26e218c21d8c079044605ac850854d0d0e42740b28fed111e03b406d8157029e14c4003907f21364ec402292b924a90da603c822304ba05947f6888f01da055c10a8d090776025c21b425d86de09747d28079044605ac850854d02ca3fb444780ed02ae548c39c8531213a1a1c2b883688247001c0914369823a0da484d411d88e20474255425d8da61b3c03c822302d642842a690a303fe05947f6888f01da036c03481571c8a016c256821b042a41341d895230e720ef4343909d0a62023c84c805b012a071c1d0825d007611bc34084ab231e1e2c18d8329212a429417e833324e10e8684e909321a20e8400b918f09561a0627993b08763016c07683b0895b016c44780ed02ae0ec42564665a12a418484c846323a1117e0e7845e8c7b1f54826436980c60da40914637800e049222fc45f1fd917f62c4904c8a9b41842a68f088ba70614812457b9e12132484e445f838e072c82680ef08bd15c69d8800720fd15360ab888f02ca153408c8fec8a37139c84f44ada0c23c24447816523323fb223fc6f1082a1a2ca0143d3837a0b741e942db800e30aa0ddc1bb0a3e4bd2054c67d081a0c4c90a80a905b50c3e3448e99061e098c165866d22fa439c43a438ba7861ee42f981a905c612741c5444d84c6153a21cc34728f110be0438a8519d5109e37b87030b19108e09c8ab51692041460a40ffa8923ae48f280fe883f0ffc4ab40778d5e01dc35543f5881a0fd494a809725e203bc13e8cea87eb103434086db22150f9e0fe883281fb1cec07e428f851e26d21e9c3f51f0d0b6616c82e300590a3e1e99353081e0a3c67b945d031a1b54659949f082a373a1e9c28f19ee372c1f38be7068e112440890ef07a6373c6b785a71b561b944578dc9145a22d21e9c74d07a619949a943e788020f9c3a690f71ade527c2fe43e79b9e4d4c200828f19ee1b940de88af12364a5451689e6851f26d41478ef507cd0a3e6e583e7051e32cc20784270856373c376841f1b76108c6e488b5115221cc21782cb2096179cacf442f924a0f9a211c68105ba18da20fc60300110f9e1f389b487f30fec96943e787ce1d541e943f18db618f2147c3c5084a0a3c383800707f626bc351428f851e10941e2875512750a3e1bd828e87cf35bc37285fc87a752dc0168dba8787240c2368a74874749a4612412b88e618b43be80a280bf0f0c00383d3000e017c095817982f2307431f8c1a82f319343238c4e8257314c1f3817880bf0ab4abe8751055a0f841e5841f0eba0ce400390e50db20ac415a883b0da61b2c3898e770da61d7419c8ee121ca18941f884011a123684369801b0256017c50580b101fe078c8ff412b87f2169c09585bd0745) (q (ReplayFast.packedGroup 6 0x1fa0bac1751e120ae484a8177214a05ee359825082ef05d478482b9212a03640028fed008e49ac0ba8f0905721e3400d882702ee05ec13e909501b200147f680470312034c75c8215042e41842318665204a426422381b71e16169c6614189866e0cf4849909905d62c1c117823f20c105ee3c680651c8a478c27884e7213a05ec84f94b90e4200ac88490a282f739140038065093e00e49a0928082ef00147f681751e120ae484a80d9008e028c0028fed209a01c43c08797149e1e0c3e280d9024a14a48504175800a3fb40238071095505a60028fed00e214c42a895df204904962f0812520c1053e04680051fda01c4071820922fe33ec18a879f1d721dfc1869060828300147f68071204a07ec22d4137800a3fb49ba95cf0f3d04a60028fed09d603c47d287810f061dfc04680d70f421f1409b904d025240fc90490250a624dd209bc07105f504a62ea812882574dd48124129a13a01bc0028fed00e2428c34381ff00c21e2467d8315204a0854764412580e2175411681ff2145048e002807d1fd903ce0028fed0392039403890a1244603a2078c0051fda13ac077c30d1f4903b60028fed0f6a47ea074c4e72135031606f91de80c728fca96922280c314c429f802b1b0a409202ac0991362428c0028fed00e20314830845701be07fc82681c90b3208b4ab08a38807f16649ed402b8a6614fc2e990a0802f00147f68071043a084c10c902520c241340e487ea800b018c84e8017204a03b40028e45007e445425b85551186006c015403f800a03a2015c9790589005e031909d002e426c0388055006e03bc826806100563c2402284970ee21e743db8974805700ac02a80f3000a01840788037004200bc01a812900c642747229115220212dc01f8fb71d624a4c2b08fa509d6043c69f93af0b8e0b5ca514061802e426c015805b8996428202ac017213600ac850800500b6133402a405b8252001402d904d00c2048c02ac0551e11048e8308017213600ac850800500e201e408c81a50eee1f1417d85191f490186030811f8bb6428a030c05b209a00ac850800500e231ac88c877700c23c240c483a080c300140388a531f4a178ca5182991019016e035802b2142048c8518535041204ac002855b023e0624784858f00e239142f18eb9062a016c09283fd23e63e9452980d50ee24d941da405b862a01c402d80611f4a41f40468a5301aa1dc4a4b87d70a0a4c8412e90a4825700ac094800500aa069408f4123825200ac002811f0bb6069402ac0550c6d047e090811f00c2445a08cc0450909018e00280631f4a04642519024823300ac8508017213612fc29b8111005604a400280631f4a528c34184a11c8a157c1ff910880c700ac8508017213612fc250800500e2018c81285370222157c2df85c70bb6162483081192099018e00b809d0056428484d84bf000a01c446180631e12427c27c80d509f619fc33d92ab00ea185421a4119978a0bea031c02b2142005c84d84bf000a01c44618f0914a61dc44138a3f2146176c10e906108be154a00bc02b214201c4031909d00de13cc7d2808d09ce427c27d8123002e3c2452980d502c61dc43bb85310a6614dc08c87c5214640942ed821d20c2050417d904d012e034c21b831507ce426200bc12300c64274273909f09f600142798fa5005642840388169223a4094830853701ae005c08881cb253a157c2e385fc8247018c84e802b01eb131485040e9800e229a031c005077a012c23c803f81da4094077904d0402038401590a100e21edc09a87a122321f0c3bb82fb20c2447478484d114a500ae0028e45005603d401f909b00c611e41de91e301e219fc2f684b90be23e7a01fc123000a03a478480f51f4a00fc06a80710bc2175483090a303fe04dc84f84fd08e604ac8268175046205dc0a7883682ef111484f800509ae163c2c482172132111c76e909482eb01c43e1814f8eea499a095c1cb025504de01580052412161c1d041239c8a11ea07ac00501d23c240388e4529461a0c07a907d008617842ea84eb12124184851909f060a0c0406d81ff09fa024c84a9093062e46e207ac00529461a0c7228307121100ae84e800501d21754851802b2136048c0bd90250a7e03d2091c00509e63e9403185d52146178483080711e22047c273904d2af6427c0e5859914d500ae2f090610baa428c0ff800501d23c2406d8687213a01bc03884c3008a01fc3b887770eea209c35887c524aa4094118853101da05eca91814f0056232465890990f16105c56240e983220e82002c123213600147d281e520c2077c82681f903d6071c0388e4501d23c2402280db045a1f0c3ba807f099a228485040e9800a3e940ef904d03d6016c0e384b1214243fc0bb902501d2391427584f5213e442485185990a6a13f442a4123800a012e2798fa4800b04dc82681e1024641840028f090096426c7228175214213c44844175838e00fc06a8e4509e2028c884878321461f148544137824641840028f09007e03540e3807124920bea091c0051e12012c84d81c703b24134091902502ea14c47d4823f01aa01a403885db09ce428c84f82050b320c5446b8e90824701c410085db0bc2428c8508c6b0f3e1ecc0d685990a35005e0fd87eb0a6e005c3df40058096426c09181c700e205a488e902520c21fac3e187a1000a) (ReplayFast.packedGroup 6 0x442031cf092136088c0028fed00e242840d3852b099a2ad2029c055204a00147f6806301ca413410a805280c70154812809b212a0ae483e80c1016e005c84d800b03fe015c84f80051fda01c4031909306420c8c1259099214a1d7c92787c5012e02547c5822c80c70154812809b212a0c5400b909b001600147f680710132028485283292132086c443909d018a018c85088e71f4a0c3495f885e818b00147f681c7039e46ac7d240a180ae427c00584fd000a3fb42a38215209a07241cc409b86360c5c18e90992126429404c924e80ab030418a8057213e005c84d8473000a3fb4027800b09fa07fc049807101c64dd4919879f106a026c78481371f4a028402a90948143091c02b909f057241f4125909305fa0eac172405580ae427c18d8317063a426484980552149026e88c87770245014e04b831501a5012e26884c9214249f484e4017802e002c0ff807100a608b406b804a80a71f043bf84f3000a03bc7f64017800a3fb40e7804a8017088c02b909f000a3fb4851809b2142002c27d909d00a6005c7848041090a1dc43ce80a121364a6c23c90250f6e4dd2050c2232146026c02b909f001613ec84e8053214200147f680171e1201042428773103e14ac0b540178446428c04d8057213e002c27d909d00a642840028fed002e426c295805b043a15649219115221a00dc686802902a9016e0028fed214214ac1118071204a068407193dd143a3e92029d0a1000a134478480170996426a00bc0e90f19002e04d90a10016134478490a30446001400b81192135005e04d90a10996002e00590a5014242640fe809b2142428c02b909f012600147f680531e12010406d848501e61ddc19087c5002e3b3a029c00b214a028484c809b2142428c1118057213e00147f6805b018a014c18d8321212a3b3c15c8219043a41f482681a101ca07243c6909b0c0a11cc3ec8e2d104a1e6a062c09b214601bc84e806b204a42840028fed2536426c29589ac80b7428c04d90a1044600147f6807101ae037c7d29095012a151c27a821d05720684279907d0c26426c302852b1595014e851800b214a028484c81fd00ae427c04980051fda1e243c788330efe1fcc3df805b1f4a025402980c5038e0724058904d05ce0864069833123d64252062c1fd00ae427c049807122d5016e0fe80051fda01c40e7905d018a08ac1739095088a49c2005c0a1213207f404d90a12146088c02b909f012600147f680710d0a0ca4005909b00b63e9402380d7039e04a40798f090f1a068494d909d00de11d4281903b07821efc062909481e701a40794129800a3fb402d8fa5039e035c005909b0142426419481fd013642848518057213e024c0948f0900d2131c3c5909d141a4a6c8124129800a002c84d809b2142428c111811980b243fc0d0929b098a4272079c8850909016e00584f32135002e04d90a1000a3fb429580f300d6002c812805b00ae427c23980051fda013c0388493103a208c40d879909ae04342c781c703924a5c826405b8136016a079c09b2142132c02b909f0126026c85080a1213207f419480ed1e1200147f6852b091a03cc06b80df1f4a425427a82b920fa184c22a40f380ae427c04981fd065211cc0028fed0a56013c3c58821092503b603484cd01b6221408c40a18136428402b909f000a3fb4050909b009e14ac23980ed1e1213340f3811881db00147f6809b2142028484d852b214601c407690a5122626c47d28097143a039482640ed800a3fb4050909b009e428c10f8eaf2126026c111832301da215c04b8095209a07b447a8fa5116645e2076d0952142426c265817a8143428c10f8eaf2126026c850822300ae427c00280a11e121e340d0929b213a11d400d84c51362215c85293af2b0e3a1484a93190d6651c2050c09b2142134406d80051fda0104851821f1d5e026c85084850ee61dfc2798fa5039e02840ba8d7481d34a6c0d0409b8baa428a02bc05701d2026cad490a281d313ac7d280e920c200147f681cf09ce426c027805700e204a40768f0881133c24029808881e304e481240eda76212aa074c5e100ad030e0f4853f0f4e20c42609254813703c402bc05709d63e9202bd0a1000a3fb4038809d00ae41840db90a301364134273909b0a56030c591902481874fdca55409b80ae4184076879701e5015e02b84d30311015e85080051fda01c4061848109ce426c2959115220206b402b8531204a026c8268a4f245a25d204dd1290bf2026c1068eb905c20f42061c0e9213a42840c59025097e030a0c5d0a1000a3fb4038817d21fe016426a909a8187427423880051fda14ac038853703164f8c75280c319f61e7c3d3881f10a638b43208580831714ac023941b1051015e107817d214200147f680711c8a4c3487f805700b241f40039511213614ac5478acb04d613a453e818b221506de0028fed008e01c406b81ff11e106b60028fed21423914273909b0a5613a424084b72412134c03881ad214631840938189036e573483041b7842a442c2f1817d03ba0fec5d641899e1203540c441ad8b1e00147f680710ab2166c812904d040225fa078d20902d21e7c3bf80f1077506260c4909e834b00147f6820f042a18f48304189a14200147f68f09008201c4273909b099a14ac03f82510ee61ddc40f88510932192c2c14177abaa))))) (q (q (q (ReplayFast.packedGroup 6 0x18e0de86890cda2e8c16584d3123a0fda030c49d093610040de8eb50e8608fc1fb84871d5d016e0038bfe80af29d44964055820e04145fc4053a7ba1cf2025cc3117e200fe0878391021e271461f804b2012224c877803f09fe1a14634942d0dca16b41c5404b986215dc128403f8e22314a01cc5f10c16404c277403380720094145402f96721a2c59b402b882a500a00bc5c1019e0cf46fa4013a8461bb41af87f50eca1fe497c838d28f2536caaa912f064e0d14104853b0a0a525a005c3312bb9001600b8f090056426c2678055214600bc0028fed002e3c24020801300e2002c3148168801700bc038800500563fb484d90a10a562ad400b81a3027e050c02b909f00aa428c27e84731e120104005906109262074412881b0ef6135c3168a530b1e41343b78fa4805f002c8308033005e047a019c02b2136005c2678f08805f00147f680171e12010403880830222015c84f84fd0026445401b802b213611cc0028fed002e3c24020800b20c201c43b887731036207c24a84d70c5a180c2c785b1209a01d410681c5047e2b12015c013005614c4809402b802e3c240098057213e00147f69013005640942798fa501aa00bc26890a10baa428c27e820902d2053c3cf904d0f6600fa017c0051fda038c00d80171e1201c452987710f3a04d4ae482092132428c42b82c68057004c8819013003611e40028fed002e3c24020800b20c2015c84f809300e2083c94d927d0096479485186bd062a13f40159099041600bc2a3909501ba46e2017d0992146004c25b90a51b2a1d2439685f9021e351a015c01b002e002c08e9060802f002c83085e10026002c8308e45002e404c88180590f1a05f48f184f10e82523400d8e9d0bb653da00bc017000a3fb4850909b0a561c6c26580071a1a043c0148a2b0502277a00bc0051fda428484d852b00ae427c239804f0016418403881c7002e05f481280e3021a1e6c41284cb0925005e0028fed2142426c295807109962ad2009c00b20c2015c84f80051fda01c484e84fb002e00ac00981c7005e05f43c6909b0bc2428429593e3158e20a435e879515a6488c01480e123e100be84e8f09099200147f680410056015c84f909d00e2575a009c02b002e4274005906100ae427c0028fed00e217842ed90a12146004c017817d1e12058c2638fa5297213cc416909b10a215fa017c00b20c2083c02b909f000a3fb4038824502a60534684929d01ee413497d859905a5004e0059061002e083c0178245000a004c2f086a51fda00a453a402f801641842f090a10056005c84e817d028a3c2426381108057427401590a10a660154851402b805614c40059061002e083c0028081030200bc07c80f7076203fa015c00b20c2178485085310016418400b820f047e054c35283cc802f42740059061204a005c29f802a802f005c0028fed204a038c02b909f213a11d427d806f0016418404980332972014c3cf88350efe29bc26c858f0cb201548518599209a016c0e381db1f4a011c05180d9014e1d6484a82e7048e0b3ca69909280b7002c830820d038a00842b280f480ab002c2a6405380ae427c84e9025006611d427d84b3000a3fb4071807103d225d4ae490a3209a426404b89b11d0900ce0028fed01c6015c84f847509f601c4414882d106a446426c81e912ea5724851904d2132025c4d883ef275d005e812909d00ae427c0028fed00e23c2402080330af6005ca5c4033a04a427429f85372146428400585d720c100ae85185370bae428200bc82d106244643bd80b519f5002e00581ff000a3fb4038801708b63e9200bc06100a600cc00b800b03fe015c84f80051fda018c84e80550eb600ac3d0805b2761018e03080530066015c84f800b09fa07fc0498e4500c615440b49025223201ac06380db011100ae01980051fda005c84d804f001607fc02b909f00e201543ad918f0eea01fca5c802b1e11018e88a802509ea242439081e325c602c2030c057213e005c84d8473001600147f6904d0b3228e43dd883d0c59016e47380610255015602980172136015c84f800b09fa00147f6807101ae036c7d28f0911ce409407180c280a700cc02b909f002e426c00584fd03fe024c0028fed214214ac0768f0900a6413402d821500aa132c02b807102222ad47d88fb71a1a043c1d988be80ab39142988533262e427488a84bb09064dea029c0e5039216643ec8a41147100ce00b909b001616b402b909f000a3fb418a80530a620154784802b213a445425d80330906034c03190a100b644342958215209a16942cc82331abd018e02a8f0900a614c4015909d222a009487f83150066034c722818500c641340a082171f4a426418d8321212a46ac20088a080c70154784800b00a614c4015909d222a009487f8185204a02dc02b909f002e426c23980051fda01c40e487dd107218b2015c00b000a14cc030853f005603c48504055802e426c267801700f2018c0298531016e0c540028fed2136013c005822300e201fc3bb87c500ee427488a803301a601540ce8125038e001c211407780e200147f6804f016e01fc3b8831500ae427c27e84a125561ac430a902500aa3a14357807700e9015602b909f042a53640d24053816e00147f680172136013c02b909f00e2015481280531e12018c04c909d276205da04cc551099e) (ReplayFast.packedGroup 6 0xd1c23f4169811a02440b44175800e253a00cc6d90ea206bc0a784010ea21b64049808d0122006490889fb144624e44ee899d1452169c96d8a070fc2005c4388f4282d34b6cac18792829f1d540a786d902d205dc0be89310b4e27ec0ba417d8db206ba0bbc14f02ee05a43d8817b8b5623ba0bbc14f02d21ec44984169947a0f3c2c5808d012205dc4ad88cf02d224140829277131227720b4c3cf02ee256c3aa8407133e19ec96989e302d227720bbc3cf0db216ac0bb89551ebe23ca0bbca3d0b1616ac3aa81771172101c4cf867b25a623840b488dc82ef16ac173808d0122042493b85a702ea26244884175947a0f3c2c584070482267c4338a070cf62d1a0b5c1070101053e0a7891f0b5627ba0b1c5ab123d053e0b1814f1496149c36389ef0b4e28641aa92ea829f053c2078093012210ac2128a5913221bb48cb8a5082c725240b18a4b029e1d540468091000e25dc0b587e10fea0bd419f8941047a0f1447489912aca27ba0b5ca51012602444388661085629620b4c08d01223cd20b1c949011a02441f88a2f000e0dec4bb95071321053e0a78ef306b225240b18a5906663bcc19f8093011a02441e2899114a20d7c14d82f504d61f84517887107e219845254163802e056e50c81558b4e27ba0a7c00712ed02a616e867d12e2081c39b867280bb1034054805d0a15053609083c3028105164b58012828708d401341419c361ca209fcecd1f7e179202aca8b00aa2cbc0848b1482730c6450041378c7e190c1284131800e309a095c2d516f5028e0518c470a4211b43228d6282534064775815b1fbd04960dc8e8111020efc33d8c650e6e19c2091c00707c5047689c844d2799030606081198db21d449a040fd802e23aa060c7510db229f42d589fb14b902de07e80c1016d004e0098abf156a169c2d58ab90dca299207cc5e71075004e07c801302322b143a594b71ea502d62f880b48233001c04081191556004c30188c9118a1cac06c841506be0944344952528ae1d841c688a9068e092413187f714f6566c8a085e7009a047a08cc0f9000e020432c93b907ba5564a0f86cf0dea1be455e8aa1158a0d7c12886a9023212ec7424119851a43943498760802703e40628119018a17ac03a8ac5000e020407c88c9118a2aac08e826d04ce094408f8aa10796004c3758fb70221004e7a980f9118a2324003808100ea2b1406285eb15560474136826704a2047c55083cb0df6004c2068123081e3edc22c4123800e020403a8ac5018a2aac12886890026500c19f830e823f1a2420a952506be1bb445488b10fee21cc44588192282197423b80e7089614940e8921e823b094403a8ac51556001c04080f90d120e3408f4013818a17ac03a8ac5000e020407c88c9118a29ec135811d1556004c08fc55d1541047606280f90233556455e863f04a103e607c8ac2822f04bc7e640c18e9e0302086c6e72a1903fe372810e81f3196408740f78096319a07ad3a9069903ce379813081e30f7c2c5896881df10044fd92d3018903b63f1949d0596438a070c44d28f1036606a80c50aba038406c80291e09036606c849d09360dbc1fa80e904ea1d72074c40104b2251ca4a40e1818a0354070867f29de184c2f880d90d5227d42fa86cb0aba0dbc36d827d050603a407690b7003600a4155803b051e0dc44b68d9a81db0f1415b82ad003600a401d8d47199a0a3c37481cd28063ca4aa040e984a203b41e280e881db50fc074c02901cb33341a38bc081c34ccc06240d98aba00a451586790be6126c24e8d0d01b218ac2d382731a4d03661b185f306de1b6c7aa87e9150a0a7a06ac0c5019f033c77e8c7f021e261421781bb1dcd033e77e80c78ea252da062cd05269234140638c79018a3314aec89c8818f033c68280c70b5a0e4c45f8d31018a33141e78c1b06be16ac5a78a4714b62aec2c287570221033e6828393117e34c40628cc5081e16ac0678b4e818f270c0628cc5072622fc69880c7081e033e1ee8332818f34140628cc504820f3c60d8cc7228a22a43fb948f27fa4d22062c9c31a0a031c6638c79082a09440038c1b018a34ac8bd847f115222c41a387f7103227b45dc40c5818e31e41af88bf1a62331c20a86f70189031e06389c30ea21b64682840106de169c68f818d242206bcad140c7805234c2062d04502221d4463c8713000e162c60d87571575030e39d811681831014215819e816f0fd41ae40398cf200e205ac6f7075a183a041c08304d60d1c17c80b503aa0e0205ac7f71026074c3c9408384d61f943f39139102e2fa41c04017802e34dc353808312ba034a041c74d0b9d005e00b85c10c4e257488d932501a6085c4ed4017816e005c0688082802f170405a80170d9a03042ce401792ba005c06940b58d96199c05a40c189ce4ccc00440b78b821d343a380cf0d9a54ac10b895d0876034a05ac0170d56033a053ca89172e04245e740a380521482050c8450a5d02663e38b1681131914324825081070e4435540819536020404480831529022604c8a8d01122a5c3238a9a8133026436c8a8f14be169c2c2875106a22a4a04dc401133d026654d808181022a72044c0870cfe50ec3a882f3274d020e0418a9d0ea21b644fd8a5e810753d4325803e81031944546407f884619dc2538a6880ef001c61140719aa61832037c2ad0759)) (q (ReplayFast.packedGroup 6 0x7f64b380fe823703fc1ee8d4d02361b8c20c411b81fe001c51e858b1a9a0f742d58b690b4e101c1208941066636041ab89f90236118468140ff81fe0a3a0fcc9f71b02005c6c99005082a4ecc95985050892037c0ff831d03a907aeab28d4c81ff35342d385ab1b0203fc5b441e98b4e35320f2c1e303ca157466e41e787fe267a0f1ccdb197e078c3238cd683c7078c66e81e599b6194465f41e399b632fc0f1864d19a9078e0f18751208a07920f1ccdb02662ea46378007180e0d7c30a8cd903c6337c3768689208a33444b38aad06fe04bc0f3872f109a22a445586bb0a22144c3fb8873100a412c9e6839d04d209320f3c1e319be4114668899b0b5a16c466993c3085d078e0998007180e1bdc8989419208a15a45568c6f19a2078c00b87c71606047a0f2c039274d078e3a58aad19a2001c603835f1752005c581837f03be1fd4a1194b719a9078615a80b483bf1bcc09787f9108e44fca948542823f0d7c8a0850d0fea16b43fc894b1be9003e007811e83bb003c91941db801e0a5a0ecc00f22d5075e0079488814b003c052403d801e00f20eac00f292d074e0078394839b003c8b741cb801e547a0e4c00f2851071600793ce8377003c8bf41b7801e1e420d6c00f0f1506ae007889e834f003c8ab4135826a397a0cfc72b033d06965b785ab1ab1068e1138b66833f05d40478007033e312450a8d5d0886263c3348d8317ba15ac135860722622ba20cfc64d011d06767938174811f023c128418b8b56355a0c0cd570b562db2047c175011e34cc03a8174811f05d40c08d2702ea062c0478bb6830f2004a82408f830e26f403a8cc30db60d1c014810f0112153c63b86790be634841318275050648d437e86a117fa1cd420787490912023c904418b82ea0fac1b6807483132c742d58c28830f001c60c418180ea19fc4cf840107c905d60ba8d2882fb139c483417582fa36dc4b3817482fb19446da417582ea36dc0038aed189a35843d18029194d05d657690451b0e001c6268d61021214240ba855d194e0d7c379817b825e55949fd87fd0f522124421885c82eb05d4576857d0ae636dc8228d8682eb15a4235895f1b6d05a63a889fa82b71524a9c415582aa0bb41778e4882ab38e41758e3a829f3b143bc82ed210904d6adc8e1a818710c491e40bf8e3a1c942349218806f061c2a8927b006e435c36c858c817b46341c392268177061c68440b794ea00a41e140938d7e4692048c0910126507c984875312760d649ee8b990672096c157830881271d4c5218a3d032e0246a0f93090ea610141ac88cb08ca0a74163408f8aae3afa046c1ab0971022e0688429036a44ea024cf21280500fe09080af2101006639384f72aea11f40fa400f803200a40ad8019001e19143288277011600fc142892e807f00fc046808b02b622b44a6403f8032024c024803f011a153c131808b001e22a40ad841525661a143598c37246a023a046c08b001e00640498049007e191413b864b1152056c49c828528be509451a408b801e00640498049007e191413b864b1026056c1a390310892103c045836b1469022e00c8093007e204c024800f068e11242079031011a024496d87e50c8a09dc0ad811d06d60602024c00f003219444c1400f931a00fc454815b0032024c045841525664014342800f016e004602484e71f71003e01f88950126006487588131006056c32c8011001e02fc05d80bd0d3621ec3d087cf052a0e5c29a8113026902de00c803f1006190430d9505029d022e00c808b04ee19040ad80071452012c4568ee1128a098c061408b803200fc401815b14ae001cad2804b051a104a01fc15b011600fc0aa8169016e27720b4c7110031055601f80190b4e05a40aa8711140d05a601f85a707ea05542d5890c82ab10fc0ad403f807e05540b4817b011a024c3f1809125b609d414185a702b6022c50984e11bf216ac6e9891882d31f8c049808d012224c496d89e8807f1f8c046809102ea05a40ba87e301260064046809102f63d1c96d8007007e25820bdc5a7126e056c2d586e511dd05d63f18093011a024449c92db145105a64988f470311056e087801882ab153c00c414f800e2592061c08d01220672049c0190186024c23683fb02aa053c51441558032024c0aa8651117d055606183fb029f006436d91050cf2043a061c019005205d44be8019011a02440618927029e267408e87e5089a0bda061c019021e022c0aa80c3133905562368018812700a400cc01902f9023e00389228033023c0ad801902f624c2047c09302aa023c2d58967119d053e04680912a0d023e0a7809302aa023c0468227020a05a40eb87bd22724e4c2ae898c829f001c04985ab12b5024e00c809311ee15740aa40938032053c47d815b11de062c049419da3ee4f320c5c3471231024e00c815b11de001c479835f120a0554049808d01220a6c131826b12223b8448b82f50fca1f8489c88712aca198c45c85e70bde0f8430682770e3e4e9a0bec019029e05f20c4c00712b50606003897a82fb23ec2d5899882c71b5c337415b87fe0554341899e82ab27bc0b180198032056c0aa87e110e200640498091002e296452886610dca292a0aac01902aa25240a789a7011a024496d8a5082ab00640be8155143105f6057808b037a3bdc510823705ad055600c815482ef) (q (ReplayFast.packedGroup 6 0x2b600582bd015a4d7403a93dd215502b600d806e80eb1b6c392871d0db21c8c36e814c80e71b0c039400b80160184009cedd089e1b14361854717aa0d6a005c00b0db61c9438e86d90e461b740098a911db6084410b821b015a048c7188e27028a056477b8074815b2a4411c8eda802702b403086c50d921c7415882b71b62004c76d959525964b32056c35300c21c74056865500361742056c06100160d4c0568e590d921c9405b83f3019e032c36d86d909ca33ca067c6d919ba10546be40cb8db61c9438e86d90e461b7400784911cb63ba406587df026a05042c38a7481971c943648259036a3b6a05bc6c9019502b636480ad016e032e965810e816f1b643648725197232f41eb8cb70d121ab473040ad8e3a1b64013865513261742005c00b02960344064839300c21b6c36286c90e3a1b6436e82a70bbe544cad581c9057a3aac10b8a491b6249c43568ef704e223b473e803b015a032c06a80cf016e384206ac6db0db21b7405b8e0e819f1b6c36c815f0289032e6ec8ddf1bba22246ed400b80c21b1436180cf0196002a067c061054e1b6c391813d0d8a1b0c1f640918e3a56ccae3407582420502037c7250b0e051a030c6db0db20022024cddd11ca377a009c7250e460c44227400f800e012400786d900263d7c03095c50122004e007804900de004c04d8b3c802701240678013069201bc03a816300921d44088810901aa23f4072943316590446007804901362d22062c10901c901be03785ab03c901be0248751286601d408880490dee058c3a8800f0db201bc06292e302f24a34092801282f32e6c04182508223018400780490222026c5a8411180c21c2a072c41506be0df43fb8813089616ac06c407582c603940248751001e05e437b9559208a1c4ca9381110ad2004c037807506ce0cb464081090a1204bc28685a70a9616b4047940916ad01be02486f70ea21c54822800f287601bc9da417980c234ec00b82cc82c73054007804901362602092c3e1068503be2fc816281b310544018813115244bc89f80f308924014959832701be16d40ec406181b2018406a8bf281b307f400b83e480c30364030800701de2e2206cc0d906be0184007804901de50445d38251082a3fbc60f88a90fee0df40e8809b160d03be00781e70091036606c825080c3094403080d98e5618fc06c40e58aba0122030c6e904a21a2c0308347005501860308f01167a0356024800f0135033e4b3804880c30124a08800f84a2001c092800f01aa033c0078bf700c2003c60286031a9e515c1a386831711035633d82f0801f033c341860300ea003c5e1806106ce1c7c02486d904a2020c0778b56801f018438f800f01ca035463640e580c2003c128867b19921a242f58683174e0d7c37694230ff61fd443b90ef0eca1974a8d85070b2a134c2d6859d1985003e128868301ca24ac33d8bbd0bd61a240928b9b06be003a092c71f01a9039638f80490db209ac041843901aa03bc59640d5a8660122007d525082a0e3406a88a9116209b413387f71032165c00740d5aa4a285c4f040618e4e0944024955900c219fc06289f90c7e34d2067c67f01890246aac804880c3196403083cf0e4e0124aac83dd27724fac12886cf0dbe27fc048867f018a31ec0bc81371a762eeca4181ea80c3507c024c04900c2043a031d3dd26ba07d2030c061018a0124236802900910186024802900c2094403183470092001c06786e70cf217cc1b186db004e153c044807104c609d4072870d01aa22c40929235184a0e0c78b41258092009c20a8d3b1a1e1ad42d585a70e062d5c092808e81ab111440c87ff01a903962228895113a1fdc40c80d5a79a0e8ca6a40638092001c03080cf04a2009c031854e80ef3fbc08d406384c609f45c48bc3071a1acca3c40618092001c03188950fee180c06a836300ee30149e68263036207943d194150b4e004c59e8061198501de33c86db0d39018e2f980490cf201c4301800701aa1b9c386948d00c60474455807707ca0fc46964077804e0d8c4e28df921b615b2031c6790db61a74602404980ee3b8c5aa840103c6333412881fd1a8e012406280e51cf206f41e9905b1dee34fc080822300c621d443c9139103245042258f2118fd039602480c51dc62d5401686e51cf101267718b5503fa351c0f18ccd04a20fd40728e79115e1b940888d3f0dd6515c344804918fd07f6200880b00e907ae43a88ab04bd078e78281e313aa17320f4cebd1e1d078e779875506ae44ec0de8e78837313d40fa414f86ea3a22092c48b1d6a37f2051c09703720efc20086db0cf21844092849b05c60fbc5024027829e009c3a6810f050a15d49ad4027829e009c00b872b011e043c328864f03d2368a013c10f029e07a42d38029021e009c00381e30e22321c5e48d6518560d1c38480a32b4a0dac146840f030d07a636d86790d19053e00b8443002e19441f241439d8a053c73d8fae804f009c3a783f8804f07a446884070e9e009c21981430b92274c218874725521b0c168402783d209043a7842b004d07a61fd842b1106102400b846d1ae5009e76b802681eb4f0c07a41c98e0211041d4874482374acc8028505082a0d7c40c87ff0eda112422593cd225e037c0ff81c881ff03fc0fe8adb023633940038c3b0aba325c0f587f50fee43bc40981e903f1) (ReplayFast.packedGroup 6 0x4c00587250dba4f7415d8053008a38640018e13056a38543288138808b004c36e818f0241010e01380330026002c392871d0e461b742f2819b09620aec15a93dd00c61e3418984f9295201244468e191c3e384c70a80030c0a070201fc0130db65702019c6db0e46004c09e800f0d8a1b0c392871d0db200240198e5b008601643c695bf02ae397431c84c50676397c06984b10bc207dc0a0845b1c6100ce36c86db00121854009800f00161c9438e87230dba13042658e5d1cbe18bc258800505822e640a08587030a013c88a85ed1c4e11bc01982ff01c6093472540258db61b645bc8d6680371b6c36c86dd004a33ca009c01b0026002c36d86c50db21c8c0078009058600fc0ab806900a2139c27980450cde18bc0648065289901a626584cf1be501466f684d11cd50116391800b0e4a0c4c36d86d9021e14e4037403f8026002c36c86db0586002415382c92432003c4b586dd007e18bc06587a500d222dc1e1403f8db61b64004800f0036004c00586c50d861c94391863300a24d3401f8579062637cc3e9804480a31b14391857d021e37cc33784e7008900fe007801b0026002c36d86d9269a3b042bc8e411be6395c177804509e6383200dc01b0026002c36d86d9001e00242f082c905860a9c01f80cb00e6014405f407383260182037c0491d81018636d86d9001218bc15282a10bc2006c36287230d8e018427580d30cde1754087859d00de4bc45af406f8d921c9406640618e46161c2f6403f8026002c36c86db0586002415382c90bc2003c36287250e461b1c27384f30626018405f8157032601bc3178f510cde16740878539009200fa037c00b019201a40328de71bd637840428dde80cb002c264827f1caa0bbc71f40618db613cc2f0801300161b6416482c300120a94007801b00c2055c0c980650192034c0fb806908b6377c2648e3480d338842648dda80cb161c80940618db61b6400482a7003601462e692188093002c0aa8e051bfe0ba4701403f8db2201a01bc6d90b1a175446a402584d6304a009c6c50d86004c01280652b7e0ab403a4025801e032c0128013001e002c36d86d9099e002426582ad0c2a37cc6f180371bba00fc84381991bb6377c07181fb009e055c36d86dd0b0e44542378033049a116c6f282ff1bb100fe00780130db61c9436c86dd12d61784024803f01790096009800f0db61b646f684d100c239ac012803707b6014471440618db61b1436186d900120ab431a4025801e1b6c36c84d1001239ac1568615006e38a4012805192d617840af8e32804b002c7298e470632003c2688e6b00d203740ab83c9210e066451d93731c3e38cc731911900fa4dd47f987710a6239b4904813b1cd1004e0098de91cb60194adf80b6802737a4267800e80171b6c39186dd0016018404e911500de17b400982c5060600ca009c6d90016004c037800f013a00948098ded099637cc2c687230bda01846f1911508de12ec30a82b703260f6c01b8de11bb649c46ee805105fa038c1268de480df002c012809d06622a443648723138201cc03785ec813b02b4030c01305660ac46f4402580c21b14361863528ce1c8c362800b241219bc00982b3055637dc6f085ed021e004c00592091be21b6c36c87d3279237b46f286050cb63702009c01300161c8c2f6802515223b6c364806f85fa1ae2012c01300161c8c2f69115013a1b6c36e80330049010e72d84f31c0d004e00780430026003c00586d909a21324737858d09e6055c13f8e0a808701e40654013801e002c36d86c50d861b74173801300660ae4a3782ab297612f4065401385ce002c03780c3019e404c25d80251bda003c00586d9099637cc2c6801307b637a2012c00b019e445401284bb2026003c02184cf001e134402285e10baa03540ab8e091c6639b405881ff038e46b400940d5801e002c36c83cd0b1a01162678e6a808701140218e3c819f030c00780c909e6032e06582871bdd032e26084c91bd9032670584c91bb1030e1598073015b1b0c36280758c720182039c2bd05662a4400586c50d861c9488a84bb004a18d487f92710b9a26ba037c06f013a0b9c056800f0db61b1436186d9018601cc73384cf00ea37ba061c00b0e4617b2056c00f0992003c26284c10942027436d86c50d861c9436e80731bda38f473582b30962178431c8e471c3e07d4719861d039e1d8a039c32b15221b1436186c90e4a1c74391875d09ce0b94337854724e2173411d8ead08ce0ac4061406f813a003c00586db0d8a1b0c36c87230bda01bc264807300eb0acc31c800880e737941768de080df38fc1768e4e8017002c36186c900de01ccada806f084a002a039c06f054e0182037c00b00c21b6c39280ad00e60ac46f4801b23a6032425a800f047601bc26780750ace396a064c073056202b46f480b79cba0246264800e80e7002c364872500e6096475e40738016032403983db00dd01ce030800b06ae032403986c51b621b6c36c814514921b0c31c80ad0dba08ec0488551016e114c15b8221019604841e180d51bb6057c70840cba59a196436d86d9028a003c39287230dba071c2b381b3009254ec27c94a9019e01ec2678e3d1cc6382472680cb1c8d033e6f08de31bb2377c6f58de501ae032e19291ca8093032c2678048819704a46f681651c3d02de38e808b00e9)))) (q (q (ReplayFast.packedGroup 6 0x9c0ba40618726012433c85f300e2010c1fa800700ae071c20a8061141e31245ee811d01c22054455834508964acc802822303fe1a1428281cb1f721f14200806504c606c405184ed03e10196a6d914f02c21faa030c41500921b9c02183f5000e191403080e1171e3114a6a802b0f0a204c342826301d90186024804307ea001c1a38b8f023a22ac35992b280af012408780031d16010a028d4b7008501266d98a1b008601646d283f50cfe0124a6b805109363ad4a4680e880a3012402180591b4a535c1fa80510da617d42fb80e880a301649998da4809301646d285f300860fd45ef867f00a2286c024861104c601846778063194a10e402b406388020dbc21b892880c3010c20080590cbe3692024c00300b2369424d849d001e17cc02183f517be014450d8049057e018c004800704ea312c13c9155194a10e4030406380b23b846d240618eaa33ba02cc64d001d015e0038c4a80a305d43a680498006010c4fd94b71b49010e021804916bd013e20a87f50fee43bc4099005172a112a024c967009e23aa022c491001d010e014804508420124021802702ea2dd422180e1068e19141dc81330349013e0078007169a01445af864f0afa055c0278007070a080c31d82630a9e062a027c051000e2c745b982030afa1c3444a883f00ae013c5ad863b22a2098c35f852f09221e145b6405796de01443248b7280a3014402b8b6f0c8e2dc202bc0570ea225ba028c5ab02ae001c0908051020a015c02281e5044e41146a485731ffa3f941e58ecd022e321202bc58500ae0164028804f0ad20184113890b00ce2d6c2ae8b3306be03948a0817503be1fd2030c0450841016602281a319c1015e2c2812b02ae001c0908051009e015c2b483cb00b21ea40b6812f16e9016602787f704c1015e2f08fdc80a3001c0c44045808a01440148b5e80a7000c9a04051a83e0112027c10502122d6a022c04f008a2d7a027c00312a601261408180808b28f42c580070242161400785690ea6010c022898900922d6c6428ac9070a04bc1ee83fb15323f1a024cb7511d6042428495650ffa3c944218b18808b28f42c2812a8087001c5a6403787260a0401b8540807f001c6054037806e0e4c1408027164100f60038c56806f0e4c14080070112105408786e7006e501401590311026205440887f7112e201487790eb007e1a3c021810d041200f2021cb1f0b520e0c621403d882a1b9c1af947922825414086952f07aa09240ae804d01c600f201fc3930502001c01b9031102a225c875880510261fdc40886e700561a14a028089082a043c3848b77144a36e407b945f06be4a34a3c81032a0a04345f183d504d209941938209007b27c40ee403787260a0400384150dce00dc01e80130d660d1c2578b0d172222c48a0881903a2112a01ec39305023cb201bc0030726043c33e833f25c6367427580a88067203c42d81b7038a01b41cb4025800e2fea010c4df021d006e328800e80271fd43fb90ef10263bbc398400b81be07fc0d340098c8e194414740038016000c00986db0d8a1b0c36c8009056a18d2005c00f0016006c2628e5c8037003c005803f0996396a005c00b0006004c36d86d9003606142c6855128ce002200dc00300261b6c36286c30db2006a005c00300261b6c36286c30db2002c00dc0090c6a0ad472f400b8baa000c00986c50db2006c010800b006e163415a8db10119002e01080130d861b1c71585611ce6172c0018e751cde519c005402180361c74009819b032a179200dc0250042004c00d81a100061b6c36286c30db2002431980610c690096391871d00261b6c39286d91cbe389c25885e1028a05040ac8e308043004c0c88e5e8037065c72f400b8a7e186407f4003808600cc009801b0e46002c39280030616066c01e86c90e3a17947568ece80370aec0094003801e008436d86d91d8200f400980330086063c39280030f9607bc1ed8021001600947098e191c22006c17484471c2e0fbc70e4025807a004c0198043031e1c9400187cb03de0f6c0cd802100a2006cadc800b1cae013c17483ef1ca1000e00980330086063c0c1819b007a008439281f5008a0124001802500a356e472040258e4a004c0198043031e00f40fa8021004a066c0c180450db21b7413583db164e304c6fd83ef2b72013a001c00b1c2638641778002808b003c00986db0d861b6436e86c717ca2f3c1b984911c46387c2b5805923c6158c5eb4043807a003c01080330026002c36d87250db21c8c36e82bb27ba014c1898a75008a015c7098e1905de3b0201ec0210066004c00587250db21c8c36e81950576447487f93dd00460164189803d014e012419b82e50cd613e201ec72300161c9418986db0db2384c70c8e1f000618141778be4804300cc0098043044606540108027002601e436d86dd00521c440318d6915ee315c657810902e61ebca5040218d0a00cc0328add0026010c15d8195001e447487f93dd0042016415a802923e219443248051007a1784720403d801601a47298e251c32390c247803c80d30c6c0348a011c0101a612495d10f9e1fbc4158e090a5a000a032c0330026010c0ca80638db61bba027c00b1cca395c2238e368087013c02185ad004e1a1436d800f2b7211741b0404f8066004c007804f0336063c711857700a31b6cade404f801e) (q (ReplayFast.packedGroup 6 0x7628b8012802f01ac0ee4009882a204c06c844a8007027c00180590021000e05180170cfe027c00485f1287600749998087291a01c40019153004201cc07a85c32b1253ac18f86cf085e070c312825721be365204fc0290b56027a00ec5f10cfe4ccca1d9013000716fc00140098012003a001c517024e1c0c001859c8023004400e40a780220a3a051c01116bd027e0088b82813b004461940758022323a025c011179d00de0088d7c805300446bc4027802200b4a5b801c804b167c009401b81be0c7403a4011821e009c01286790be601c400885a70026006c010c0370e42008200dc5f30f0a17a2008c0270022006c6bd4011804a00444c481e48023043c0128011001e00a43288c8c8023012c08e88ab25661a14008402580520092025c0070036012a04bc40700f9018e200809f00c502562de8012811723441998941075e0cbc069401d96fe3b0c457801d002e371a00ecd8b011633cc375801d081e10540c68cac803b10040de8a31012a16b47c392e10daa0fcc19a80971d22007204bcf9709a63e1c1658dc1232e370a04aca31080206f40458cf3000e315439988a911621fdc40c844b044607bc08091411e4632b2045c4070eaa01f400387550116101c51881e9048609042038b4716fd007e14483f6802b0054a0c858b000e04842ea911b0dea37d42f0843d08024de406940158dea50642ea801f223637d42f08015012a094a00ac1ed002a025c069401f82321bd4a0c85d51bea50bc05185e10b0a162c00b93eb074a007c053809d0b264ee422183470841027604e9418814f046400b83b8803f50642c586f50baa37d488d801f04a5028e2159270813b162c07e408f81822a0a021c04312ce2abc0218751001e001c604808f19c60794a30826b168201745d5408f9682031c021cb410086339a001c00301f5023600185c48113000c7af4085800627ea03ec003242101e6001888080ef000c228407380061a72037c0032405019e0018ebe80bb000c0d7405780064dba028c003221501360018728807f1bcc46d4037800617cc1b191ff03520fa412a8df925e900962368057001e0094003803f006e280a01fc03f00870794026810e80574ff4015403f838e055c013803f12c62fec62b8c2b082a15dca1a91a7114a2b7444e81ff0a0a206481880df063a076201fc157004e043c3b480431126227487787f9085a009c01f8d69009b1b94015403fa336453c026835f0dce54bc40c92ef18c610544528be1023640c48978505063a07fc30f829101be06b40e99396804b009c02b800f12a2014401e8057001e2544028802500ae003c4a88051004e1c24021889d1032017401f9031000e2e441a380f6807f015c007895100a200fa02ec057001e2544028803f00ae00dc007895100a2009c021889d1032224c877810f20624acc9779005067e1a1411185ad0c02017400985a705b50146013804311261fe444a87f7021e0de4028806700e60b9c03b806f190e18240f240778086227440c88930ff243bc55388d9138e2ac480280772a0a40c418c81da80e7009c0338379008622543fb8051038e227440c889321de01cc55388d9138e2a0c558900508922b748d381ff068a0d0403ac50503b101ce0138043113a206444987f9112a1fdc087806f03ca321c4f093b302b24502037c027008622543fb95650dca12a2033c027195e2bdc3d18d6880cb4ff4009405780061d549e2867b021d014648183b7228227ca021d149117900ae2d38012804317cc33c807106c6021ca468c731bf20e22009c01300ae000c010802b19d2004c0b480428043000c0098a3d008603c42c28569079e1d4c010800f033a27eca5b8c43193e355c6bf8ae5192a0d7c9b6810902f500ae0038051002600ac6218057818e010a015c02b0086015c016405180a2259c00940618c8e003a028c0130ea201cc030805100dd018603a80130ea20184039806700ca105403c81092aca100c3fb804f00da204c2c280e508920d1c6c1407980261d446ab8d5d274e0d1ca2b90450072356a03ac02100ce019403a8d5d1ab205dc642407580e6004c021875100ea52dc037407580261d44030810900ca559420187f50fee013c03690ef1026161407292b303f21a2c6c1407380261d44033826b00ca018400794611aba10e4a198c8480df008464f406986be10543b3406780ca00ac0108b9f126a01840099045178e03145e94065802601940098175033e008464f801302ea067c50480610dea023c6ab898f021215e46bf936d023d0196032817480c3004c021806102ea067c3a594b715c901963a5805080c301840158a8100422a949858ae880c32b9c02bc013008619ec04d404981be0752015c119002500862ae80138092043c02b8049000e01840098ced1b46283c624802117ba09ac014864f1946023ca219479071a536caaa8341068a082429a850503a900860098a15008609ec00980611b4611b402440138092018400380570052192c328864519d2327c621808f1b3e1b9c1af84150bf2004c5ec834729aa061c015881510220a343428897100a43bc6d8870d052635fa009c0490042098c03080070092009c0ba806500921b84014864b193e310c20a801327990196024806100ae192c674406180ae0124030801b19d90186024806100ca00a4651406580360122030c04900c2) (ReplayFast.packedGroup 6 0x55945ae8591002101ae00086e90d321a2c34b800b00be44e49e6826900da187c148800d13c20d7c43580eb0a0e45041a2806b044a16b4104853b0b2206ec008928d16ed01ae0fd91a303a6029202fc6e90d321a5c000806d0c3e0a4400689e1082a2054455844b089240141a281ff06be017c8a087f50eca14ec2c881d480bf05640e881d8801b10541af88030eda20143fb888b116220549e6914101ce4014225844904d207fc1a281cb039a216428885150b71002e1af912f10061fdc0138af32aca3592000c6910d16000405b80a3115a022a000c35f0d161a643748415001601ac000800d016654bca6d880504de20543e484db0891002e345841506be1a5c34c86e90016186c897400b8eda201445888150e66112c005844880af0d7c45488ab11621fdc402881906fa4f5c4f0400581060012029c07b0009012e02b8004808f017c002404181aa001201cc67f006b021c077402780ee001200ec0d700a5006e034955529b60e34a3c81ff00d6006a002c0390009006600e8b64800b038c06e80e301c2035c002815302a2023406780d12a32006446581bf01d9006602580e3000a0614aad4005806a012c25d80e301c2001c00c8091002a194c047804b000a011c04c808100fe3cdc85f804101e241ac4c5810b004d026600380e301c2006409080b901e21a7a023c0050122023c00c80e3009603840039033205e01fc07880b8800b038c07080070032024433b808f0132001430e801901c60384023903281334f7400390e5055e0acc0a183091119011e9ee90bf1f6a011c078906b02b21292048c00701c6038400c812100960242047c00701c6006407081210096005404880218ca6015420a80e9004a05ac06240198042038c2f080e301c2001c00c809a804300d4071808f01c2035c0038099011a1b2c064933300423e84aa385d90551008607180e10041032606b805c81331784071408f81c603849ee80070802178439e403581c6012c07080c88063035c2f24023806a00c401183bf05c619c2012c0250131000e0478002819700940654015802a000a04dc09b000503c6012928e81df24cc00140c18182000a076c0251db903a601287c681c71c6c00140e18b16000a06ec58500050366389800281af1d4400140d58e1e000a069c6f90005033e37b8002818f00945954043804a010a062c02503c902ee01289a2816f009467840b5804a2ac2058c02514c502b60128ab28157009460640a9804a3042053c0251815028e0128cf8813b00945fa4097804a31c2046c7150005022e0128bb0811300944d5408380060aec0f0407b80060ac415b80b4804f071c013407787c2000a03ac01d165d01ce00e8a6680df41140014063804a079420a8bf880af000c1e583e101761f440454051803a2c6a026c0ef0005012e7db80028073224400140379726107c627401d805200740138003002a001c61a8c9112ce009429881e515aa02ac46040278006259c0128007003a1bac0f28029004e00dc5fc8081082a04bc11380bf01264ecc60f85b50b6e205440887ab100a43bc0b8839b072e4acc03d8365064e06aa01bc025000600a4003802703ca1d4400e8531006e2a8c0258acd0dee1c54026808326162b2c01c8ace809b000c53e813301822b2a025c02500061d440f2847f068e014c53e4037804a00a40038027003a0794113928d017e041401b804b00c23222025c007024214c401d8003004a079402c8c87026600e45ce8c8b068e1a247ed92711fcd00ee00187510dee178438940378006001c09087510a623f747fe8ecd0bae3f1c7ff853f1ff2031c25d4027804a07940138c3080531574001401d800616a43a8801d2866009400180151aaa07946418029251a04c2014c00312ce2b1a00ec003004a3edc2c286f90ea20074051817e804f2b449468c8c804b000c067807680430084579813715f1008602c85fe803f027ca2740138a121bac3b24011813e0092001c003003e004c2d38010803f1c7c028867b004d00460378051009600dc003809d005202240f2801f002209ac21c807500a20044031802c803f0084053808903ca00a4003809d00de00dc028804b003e17c4a1d826304ea10e403a836f011a18aa010c0610051004e04f806f0026007e04489a080271004009814f00e6007c36a802107e60fdc01d833517a1007e05880b68027014420080130da21b4c3658056802710040268013016e1b5400f83f2809b10040268051012e00941ec85dd0c4602b41fb80a91d6902b620080a91d5e3aca04bc05108021b541fb912d292a0b7c16c8e91002207c4276861080e701cc05680b680df1004037405180a2027c2d383f500220164014405188021a0c0284013813e004a028c0511ded022e0ad802480ef0f7404b89410666022c03b4097947a1614aac83dd000e025c0908091818a3fdc90e8ff901221e3475040c5818a12ec7fc4097812e034caac80cf000e19dc03083a681a7025c0014093812644f2067c58b1479025e04480cf0eaa090c04b8026819f0f7404540cd909622aa065c007181903262c68751018f16342138714801f130c007407b80f6003a062c4c1001d030e2bc800e817f15cc00740bd894e003a009c5a1002502de2d180128163138400940ad89c6004a054c4dd0025028e2df8012813f06f400940738a3a004a010c51f0025))) (q (ReplayFast.packedGroup 6 0x7cc2258af9013e0d3c408400d95e602b4543826b0035002e20a914108061fd43fb90ef0ff2204c959900513c21124225800b0a0a0c7410480df03ae00cc432869a800b000400285ab00e500160008007010200540588a7714e629b40148a61082a529c0604001800e00a4000801502ae00343298005021210040808d7b013606e401d80611ae10036002800102120314006800f191a004456b806f1aa1004600080050212031402b92b3001635b401d811b109e055c1d38101100a2054225816700de35444f58064801f00340028001021203140088159001e015c95989e1100a205477740118002001408480c5001a01bc06b815708962054408880521de004402c801300d2278456b826316d63b846a54013991600646434011818a22d4a9286eb1905003600280010212031420a800e800b001400a800102ae035c006802900420214a5b8bfa801b00540098c69005a00541c98157000a0004010800d02020042009c015000a0e4c0ab8001004200340808013082a01840658011807600aa002c15700220054000810100de008c00f802f025e00141d38c69012616c4032400580de008c00f80150002001440481570ca604040324005802200bc097806f0046007c0ab83930002040404985b1002e018403280510cee041c012800500b2240a002c10102ae001409980530b260d1c446402f80de008c00f815700220e4c0008101187e309c030802f0b4e005a017c0ff0086016461c80050266014c2c983471719008e06180bf184d007e03780110076005400f8023005b018462f4023802a0044037803b003e035c0ab8001004619d403c85ae804700ec11180612b62032a00fcc6918b630fc00580bd025e03349a84011802a00040ab806f003e00a45c38bff1806027402a8bf9068e169c008401f8002055c06b805d00520152000c01d0001004e02d8415015100360318c348003004c0068001000e30c462980d70b5602145924013801a001c0148001002a016401e80a717f62e44376841526160d1ca0182f108fe1a14627806f0cf60132006c0070002005406b800d186a16aca5b8b28801b00040068029002601bc06b801905e2007c5fc930b1715007e30185ab004600e400f4023a96e2c5200fd30b00c200da00cc015145619e42f9803502f9004e000800d01ae01bc03080390155003600080d7000e30c42d594b716490006014800d000201bc02180c50ade004c2d580c70802035c03e92d3022a025a009c0c50b560324063400d803a004c0378001001a00a400c856f1a7900660ab837902422c142d58b3111f2169c284801700322cd404a842e803309ac02280a0802f035c025813e801b00a4006801700320d1c00985a7003a01bc000837902ae004606b8401013e01e401694b7195232543449403081e004400f4019803a035c000802900f200b4a5b8ba0802f004c0008029002e032434a40178b562ce406b8079005a52dc6554013800200a400740118daa1b3c1bb801101b2175ca9e400f80ea035c04d867f010a321a006c0150002035c0148b3b010a52dc6574001802a0d7c00080c5001a02240378043025e1bcc284856f27f61ea4401884902da05bc89f803f0a8615140ff80db064a14042dd81b6801b0004062800d0fea5592006c6ed000203141af87f9108e00340378043002604bc89f803f0a124fec2a1841d0836093c2a287a90b6a18840b6816f01b606aa006c001018a15bc00640018002030c000856922821fdc40987f50ff20d7c00a801701ae01bc00c80d9001e033c367913f007e35c4207801f0c2e1cfa00bc9e1082a044a000c00122821ff43b587f50ff20d7c1bc8157002a01bc007812f227e27842a5816d081e2d941118401002e143c04f840b003d005e8a087fd0ed604bc0b6822906be1fd43fc913f082203cc01f86f3108e1ffc12786c10a1a151428086210355003e8a087f710261fd43fc90ef1aaa35444ec89e108061bb480292b3082a0d2c8bd800f025a16cc2c88327049e06aa000d1410ffa210c3fa87f906be00542d380d700de000429786b70a1254bc0078b43010a008a007d1410fee204c3fa87f921de27842019005256610540968505064e1124024844a800301bc8a087f521de1ffc1af8015091a148c00b8041008a003c01784030dda4acc14686c10d0a00042f3863501fd00be03780d7002a2d0c011d4b71b19003e3fe876b0fea211c09786f30a8a003c0b7401781ae45043fe876b0fea211c3fc835f009e036406786cb0dbe005c097850d227e00fc2a2816d02de104428082291925005e03780ff2666572c6c6400b80520004345800b026e32aa005c02900021a443458cb50cf218549e3809b005d0006003800b00021a2c054400b80de000400380270102105434586150d0a30fc09780bf017a024c42585ad0b62205422582230062012c25d8047073d000609b800b00021a2c05b400d80de010a005c0010d161a4405186850cf2002c3fa80230ff217cc7dc80bb06be12240388027015a003402180d300cd003630d803e80170afc9e640018d221a2c30a872b0002009c005835f0fea44e43fc805f225d002e9e682631dc22becab283c6800300041af86970d161a64374800b00da187c148800d13c2017c89c886b279a4504134806b280a01dc29d820901d6005c28a814880ef50142d68507251a) (q (ReplayFast.packedGroup 3 0x4621c8c410035003e008801b038e003a008caa30b5652dc530400d8052000400180050012002c770800d071e003e03985ab14ba4c2c538400d81ae52da005c00301ae107a004c00115a201bc56f8509002a2c0437588e3000e0204002800300522aa41af80e50216006c004826301f2222a002c001018a000c2d580d7296e02c2001c005002a000406b800b0006021457b400b81ae021405a40038002001c04080050016000c06b8085000200a4553400381ae105400e8003294e01e4541930b15e1002e00280150002001c0408b01001600a4554400b95e602b456881c7082a002c080800d081a4bc405782230076) (ReplayFast.packedGroup 1 0x4e000400a8003000a2b5406b85ab296e29da002c00901ae00140018001000e02040058029001a098c007867900222a8c2d5809b14c1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36448 : (runProg 6 (evenMask 217) (s36448,get4 s36448 0) p36448).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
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
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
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
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h84 h93 h102 h104 h106 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u100 := (R u112 (R u104 (R u102 Z2067 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s36448 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R Z7136 u28 28),(R u1 Z3 1)⟩,⟨(R u7 Z716 7),Z4616,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5325,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u121 Z2551 121),Z6050,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R Z164 u20 20),Z3825,Z7506,(R Z164 u20 20)⟩,⟨(R u84 Z905 84),Z4776,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1698 65),(R Z5453 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2816 126),Z6718,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z440,(R Z4076 u100 100),Z440,Z440⟩,⟨Z1110,(R Z4902 u120 120),Z1110,Z1110⟩,⟨(R u7 Z1995 7),(R (R Z5663 u100 100) u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3057 121),Z6803,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z579,(R Z4322 u100 100),Z579,Z579⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5052,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2266,Z5791,Z2266,Z2266⟩,⟨Z3375,Z6903,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3635,Z7204,(R u65 Z21 65)⟩,⟨Z754,Z4676,Z754,Z754⟩,⟨Z1578,(R (R Z5360 u100 100) u120 120),Z1578,Z1578⟩,⟨Z2629,Z6142,Z2629,Z2629⟩⟩,⟨⟨Z268,Z3868,(R Z7593 u28 28),Z268⟩,⟨(R u84 Z947 84),(R Z4801 u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1765,Z5484,Z1765,Z1765⟩,⟨Z2862,(R Z6738 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R Z489 u106 106),Z4116,(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R u7 Z1143 7),Z4947,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2131 u106 106),(R Z5682 u100 100),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 Z3203 126),Z6823,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z595,Z4452,Z595,Z595⟩,⟨Z1370,Z5216,Z1370,Z1370⟩,⟨(R (R Z2345 u110 110) u125 125),Z5824,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3425,Z6955,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3712,Z7274,(R u1 Z37 1)⟩,⟨(R u112 Z800 112),Z4702,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1598,Z5388,Z1598,Z1598⟩,⟨(R u52 Z2668 52),Z6386,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 Z312 7),Z3988,(R Z7741 u28 28),(R u7 Z312 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z4846 u100 100) u120 120),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u52 Z1821 52),(R Z5589 u100 100),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6757,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z525,Z4239,Z525,Z525⟩,⟨Z1184,Z4982,Z1184,Z1184⟩,⟨Z2210,(R Z5704 u100 100),Z2210,Z2210⟩,⟨(R Z3258 u125 125),Z6848,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4492 u100 100),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u84 Z1422 84),(R Z5256 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u112 Z2430 112),Z5858,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3470,Z7038,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3775,(R Z7413 u28 28),(R u65 Z69 65)⟩,⟨Z859,Z4736,Z859,Z859⟩,⟨Z1650,(R Z5412 u120 120),Z1650,Z1650⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6566 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z387,Z4035,Z7831,Z387⟩,⟨(R u93 Z1064 93),Z4874,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u102 Z1905 102),Z5617,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u57 Z3019 57),Z6780,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z553,Z4283,Z553,Z553⟩,⟨(R u57 Z1244 57),(R (R Z5018 u106 106) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2238,(R Z5767 u106 106),Z2238,Z2238⟩,⟨Z3325,Z6878,Z3325,Z3325⟩⟩,⟨⟨Z684,(R Z4571 u106 106),Z684,Z684⟩,⟨(R u84 Z1440 84),Z5291,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u112 (R u104 Z2498 104) 112),Z5974,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨Z3527,Z7075,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3609,Z7154,(R u1 Z7 1)⟩,⟨(R u7 Z723 7),Z4628,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1544 126),Z5343,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2596,Z6070,Z2596,Z2596⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3833,Z7518,(R (R Z189 u72 72) u100 100)⟩,⟨Z909,Z4782,Z909,Z909⟩,⟨(R u65 Z1704 65),(R Z5468 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2827,Z6722,Z2827,Z2827⟩⟩,⟨⟨Z456,Z4086,Z456,Z456⟩,⟨Z1123,(R Z4927 u106 106),Z1123,Z1123⟩,⟨(R u57 Z2086 57),(R (R Z5668 u100 100) u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3071,(R Z6808 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z583,Z4352,Z583,Z583⟩,⟨Z1336,(R Z5196 u100 100),Z1336,Z1336⟩,⟨Z2278,(R Z5804 u120 120),Z2278,Z2278⟩,⟨Z3384,Z6913,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3644,Z7227,(R u65 Z25 65)⟩,⟨Z775,(R Z4683 u120 120),Z775,Z775⟩,⟨(R u93 Z1582 93),(R Z5374 u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2655,Z6202,Z2655,Z2655⟩⟩,⟨⟨Z290,Z3882,Z7614,Z290⟩,⟨Z969,(R Z4810 u120 120),Z969,Z969⟩,⟨Z1779,Z5495,Z1779,Z1779⟩,⟨(R (R Z2872 u103 103) u120 120),Z6744,(R (R Z2872 u103 103) u120 120),(R (R Z2872 u103 103) u120 120)⟩⟩,⟨⟨Z493,Z4204,Z493,Z493⟩,⟨(R u7 Z1149 7),Z4951,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u46 Z2149 46),(R Z5686 u100 100),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z6832,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z599,Z4464,Z599,Z599⟩,⟨Z1377,(R Z5237 u106 106),Z1377,Z1377⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5829 u120 120),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3433,(R Z6972 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,(R Z7297 u28 28),(R u1 Z41 1)⟩,⟨(R u1 Z814 1),Z4708,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5394 u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2674 52),Z6450,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4003 u100 100),(R Z7751 u28 28),(R u71 Z324 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4860 u106 106),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u52 Z1828 52),(R Z5594 u100 100),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u121 Z2953 121),Z6764,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z535,Z4247,Z535,Z535⟩,⟨Z1198,(R (R Z4992 u100 100) u106 106),Z1198,Z1198⟩,⟨Z2219,(R Z5753 u106 106),Z2219,Z2219⟩,⟨(R Z3263 u125 125),Z6853,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z653,(R Z4498 u100 100),Z653,Z653⟩,⟨(R u84 Z1428 84),(R Z5271 u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u112 Z2437 112),Z5864,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3491,Z7046,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3793,Z7440,(R u7 (R u1 Z89 1) 7)⟩,⟨Z881,Z4742,Z881,Z881⟩,⟨Z1656,(R Z5416 u120 120),Z1656,Z1656⟩,⟨Z2758,Z6606,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z398 1),Z4043,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1077,(R Z4880 u120 120),Z1077,Z1077⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5626,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u57 Z3029 57),Z6784,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z561,Z4294,Z561,Z561⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5024,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2242,(R Z5778 u106 106),Z2242,Z2242⟩,⟨Z3335,Z6887,Z3335,Z3335⟩⟩,⟨⟨Z692,(R (R Z4579 u106 106) u120 120),Z692,Z692⟩,⟨(R u93 Z1481 93),(R Z5307 u120 120),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u57 Z2509 57),(R Z5990 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3534,Z7083,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3614,Z7179,(R u1 Z13 1)⟩,⟨(R u71 Z739 71),(R Z4638 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1558,(R Z5349 u120 120),Z1558,Z1558⟩,⟨Z2611,Z6110,Z2611,Z2611⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3854,Z7549,(R u7 (R u1 Z206 1) 7)⟩,⟨Z932,Z4790,Z932,Z932⟩,⟨Z1726,(R Z5472 u106 106),Z1726,Z1726⟩,⟨Z2836,Z6727,Z2836,Z2836⟩⟩,⟨⟨Z469,Z4099,Z469,Z469⟩,⟨Z1127,(R Z4934 u120 120),Z1127,Z1127⟩,⟨(R u57 Z2097 57),(R Z5672 u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3116,Z6812,Z3116,Z3116⟩⟩,⟨⟨Z587,Z4363,Z587,Z587⟩,⟨Z1340,Z5202,Z1340,Z1340⟩,⟨(R u46 Z2296 46),Z5809,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3390,Z6925,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,(R Z7249 u28 28),(R u65 Z29 65)⟩,⟨(R Z783 u48 48),Z4688,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1588,(R (R Z5379 u106 106) u120 120),Z1588,Z1588⟩,⟨Z2659,(R Z6310 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R Z294 u72 72),Z3886,(R Z7645 u28 28),(R Z294 u72 72)⟩,⟨(R u84 Z1001 84),Z4832,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1790,(R Z5500 u120 120),Z1790,Z1790⟩,⟨(R Z2877 u103 103),Z6749,(R Z2877 u103 103),(R Z2877 u103 103)⟩⟩,⟨⟨Z512,(R Z4215 u106 106),Z512,Z512⟩,⟨(R u71 Z1165 71),Z4957,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2189,(R Z5696 u100 100),Z2189,Z2189⟩,⟨(R (R Z3233 u61 61) u64 64),Z6838,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4476 u100 100) u106 106),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1387,(R Z5244 u120 120),Z1387,Z1387⟩,⟨Z2413,Z5834,Z2413,Z2413⟩,⟨Z3441,Z6988,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3729,(R Z7355 u28 28),(R u1 Z45 1)⟩,⟨(R u1 Z827 1),(R Z4723 u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1634,Z5404,Z1634,Z1634⟩,⟨(R u52 Z2683 52),Z6478,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4012 u106 106),Z7778,(R u71 Z330 71)⟩,⟨(R Z1044 u29 29),(R (R Z4865 u106 106) u120 120),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u52 Z1838 52),(R Z5608 u106 106),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u121 Z2961 121),Z6768,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z543,Z4264,Z543,Z543⟩,⟨(R Z1207 u20 20),(R Z4997 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2224,(R (R Z5758 u106 106) u120 120),Z2224,Z2224⟩,⟨(R u126 (R u112 Z3302 112) 126),Z6859,(R u126 (R u112 Z3302 112) 126),(R u126 (R u112 Z3302 112) 126)⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4504 u100 100) u120 120),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1432,(R Z5276 u106 106),Z1432,Z1432⟩,⟨Z2446,(R Z5869 u120 120),Z2446,Z2446⟩,⟨Z3503,Z7056,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3801,(R Z7452 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z891 84),Z4747,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1663 1),Z5437,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2767 u125 125),Z6642,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z4058,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1097 u30 30),Z4890,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5640 u120 120),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u57 Z3033 57),Z6789,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z571 u28 28),Z4300,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u121 Z1276 121),(R Z5033 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2250,(R Z5782 u106 106),Z2250,Z2250⟩,⟨Z3351,(R Z6891 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z702 u110 110),(R Z4584 u106 106),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5311 u120 120),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u121 Z2535 121),Z6006,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3548,Z7107,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3619,Z7194,(R u1 Z17 1)⟩,⟨(R u71 Z746 71),Z4643,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1563,(R Z5355 u100 100),Z1563,Z1563⟩,⟨(R u52 Z2619 52),Z6126,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3861,(R Z7588 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z942 u20 20),Z4795,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1738 u38 38),(R Z5478 u120 120),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2843,Z6732,Z2843,Z2843⟩⟩,⟨⟨Z480,(R Z4111 u120 120),Z480,Z480⟩,⟨(R u7 Z1135 7),(R Z4940 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2123 121),(R (R Z5677 u100 100) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3121 u116 116),Z6818,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z591,(R Z4431 u106 106),Z591,Z591⟩,⟨(R Z1363 u28 28),Z5207,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,(R Z5814 u120 120),Z2310,Z2310⟩,⟨Z3417,Z6940,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3666,(R Z7256 u28 28),(R u65 Z33 65)⟩,⟨(R u112 Z791 112),Z4696,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u93 Z1592 93),Z5384,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2663 u116 116),Z6354,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3975,Z7714,(R u7 Z306 7)⟩,⟨(R u84 Z1008 84),(R Z4841 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5506 u120 120),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u57 Z2941 57),Z6753,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z518,Z4231,Z518,Z518⟩,⟨(R u71 Z1172 71),(R Z4963 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2200,(R Z5700 u100 100),Z2200,Z2200⟩,⟨Z3254,(R Z6842 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u93 Z631 93),(R Z4480 u100 100),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1391,(R Z5252 u100 100),Z1391,Z1391⟩,⟨(R Z2423 u48 48),(R Z5854 u120 120),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3447,Z7009,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3754,Z7370,(R u65 Z65 65)⟩,⟨(R u65 Z847 65),Z4731,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1643,Z5408,Z1643,Z1643⟩,⟨Z2719,(R Z6534 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z337 7),Z4025,Z7800,(R u7 Z337 7)⟩,⟨(R u93 Z1054 93),Z4870,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z1894 u38 38),(R Z5613 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6772,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z547,(R Z4274 u106 106),Z547,Z547⟩,⟨(R u84 Z1219 84),(R Z5012 u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2233,(R Z5763 u106 106),Z2233,Z2233⟩,⟨Z3319,Z6866,Z3319,Z3319⟩⟩,⟨⟨Z679,(R Z4553 u106 106),Z679,Z679⟩,⟨Z1436,Z5286,Z1436,Z1436⟩,⟨(R u112 (R u104 Z2488 104) 112),Z5954,(R u112 (R u104 Z2488 104) 112),(R u112 (R u104 Z2488 104) 112)⟩,⟨Z3519,Z7070,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z141,Z3809,Z7470,Z141⟩,⟨(R u84 Z901 84),Z4768,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1689 65),(R Z5448 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2803 126),Z6714,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4064,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4895 u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5647 u120 120),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u121 Z3047 121),Z6797,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z575,Z4308,Z575,Z575⟩,⟨Z1288,Z5045,Z1288,Z1288⟩,⟨Z2257,(R (R Z5786 u106 106) u120 120),Z2257,Z2257⟩,⟨Z3357,Z6895,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z707 7),Z4603,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5317 u106 106),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u121 Z2544 121),Z6030,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3566,(R Z7130 u28 28),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,Z7138,(R u1 Z4 1)⟩,⟨(R u7 Z719 7),Z4619,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1539 126),Z5326,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2560,Z6054,Z2560,Z2560⟩⟩,⟨⟨(R Z165 u20 20),Z3827,Z7508,(R Z165 u20 20)⟩,⟨(R u84 Z906 84),Z4778,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1700 65),(R Z5464 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6719,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z446,(R Z4082 u106 106),Z446,Z446⟩,⟨Z1114,Z4921,Z1114,Z1114⟩,⟨(R u7 Z1996 7),(R (R Z5664 u100 100) u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3058 121),Z6805,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z580,(R Z4323 u100 100),Z580,Z580⟩,⟨Z1317,(R Z5054 u120 120),Z1317,Z1317⟩,⟨(R Z2268 u48 48),(R Z5793 u120 120),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3376,Z6905,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3637,Z7211,(R u65 Z22 65)⟩,⟨Z758,Z4679,Z758,Z758⟩,⟨(R Z1579 u29 29),(R Z5361 u100 100),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2632,Z6154,Z2632,Z2632⟩⟩,⟨⟨(R Z269 u38 38),Z3875,(R Z7594 u28 28),(R Z269 u38 38)⟩,⟨(R u84 Z948 84),(R Z4803 u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1767,(R Z5485 u120 120),Z1767,Z1767⟩,⟨Z2864,Z6740,Z2864,Z2864⟩⟩,⟨⟨(R Z490 u106 106),Z4191,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u7 Z1145 7),Z4948,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 Z2141 46),(R Z5683 u100 100),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u126 Z3204 126),Z6826,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z596,(R Z4460 u120 120),Z596,Z596⟩,⟨Z1372,Z5218,Z1372,Z1372⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5825 u120 120),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3427,Z6958,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3713,Z7275,(R u1 Z38 1)⟩,⟨(R u112 Z803 112),Z4703,(R u112 Z803 112),(R u112 Z803 112)⟩,⟨Z1604,Z5391,Z1604,Z1604⟩,⟨(R u52 Z2669 52),Z6406,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u7 Z315 7),Z3990,(R Z7744 u28 28),(R u7 Z315 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4847 u100 100),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1822,(R Z5590 u100 100),Z1822,Z1822⟩,⟨(R u121 Z2949 121),Z6758,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z526,Z4240,Z526,Z526⟩,⟨Z1191,Z4983,Z1191,Z1191⟩,⟨Z2212,(R (R Z5705 u100 100) u120 120),Z2212,Z2212⟩,⟨(R Z3259 u125 125),Z6849,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4494 u100 100),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1423,(R Z5257 u100 100),Z1423,Z1423⟩,⟨(R u112 Z2431 112),(R Z5860 u120 120),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3471,Z7041,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3776,Z7416,(R u65 Z70 65)⟩,⟨Z864,Z4738,Z864,Z864⟩,⟨Z1653,Z5413,Z1653,Z1653⟩,⟨(R (R Z2744 u54 54) u61 61),Z6570,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4037 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u93 Z1067 93),Z4875,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1914,Z5619,Z1914,Z1914⟩,⟨(R u57 Z3020 57),Z6781,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z555,Z4289,Z555,Z555⟩,⟨(R u57 Z1245 57),(R Z5019 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2239,(R Z5774 u106 106),Z2239,Z2239⟩,⟨Z3326,Z6884,Z3326,Z3326⟩⟩,⟨⟨Z686,(R Z4575 u106 106),Z686,Z686⟩,⟨Z1443,(R Z5300 u120 120),Z1443,Z1443⟩,⟨(R u112 (R u104 Z2500 104) 112),Z5978,(R u112 (R u104 Z2500 104) 112),(R u112 (R u104 Z2500 104) 112)⟩,⟨Z3528,Z7076,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3610,Z7155,(R u1 Z9 1)⟩,⟨(R u7 Z725 7),Z4631,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1545 126),Z5346,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2607 u116 116),Z6074,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z194,Z3835,Z7521,Z194⟩,⟨Z915,Z4784,Z915,Z915⟩,⟨Z1706,(R Z5469 u106 106),Z1706,Z1706⟩,⟨Z2830,Z6723,Z2830,Z2830⟩⟩,⟨⟨Z459,Z4089,Z459,Z459⟩,⟨Z1124,Z4929,Z1124,Z1124⟩,⟨(R u57 Z2089 57),(R (R (R Z5669 u100 100) u106 106) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u52 Z3079 52),Z6809,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨Z584,(R Z4358 u120 120),Z584,Z584⟩,⟨Z1337,(R Z5198 u106 106),Z1337,Z1337⟩,⟨(R u112 Z2287 112),Z5805,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3385,Z6919,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3645,Z7244,(R u65 Z26 65)⟩,⟨Z779,(R Z4684 u120 120),Z779,Z779⟩,⟨(R u93 Z1583 93),(R Z5376 u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2656,Z6218,Z2656,Z2656⟩⟩,⟨⟨(R u102 Z291 102),Z3883,(R Z7633 u28 28),(R u102 Z291 102)⟩,⟨(R u84 Z997 84),(R Z4826 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1787,(R Z5496 u120 120),Z1787,Z1787⟩,⟨(R (R Z2874 u103 103) u120 120),Z6745,(R (R Z2874 u103 103) u120 120),(R (R Z2874 u103 103) u120 120)⟩⟩,⟨⟨Z496,(R Z4205 u100 100),Z496,Z496⟩,⟨(R u71 Z1158 71),Z4953,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2151,(R Z5693 u100 100),Z2151,Z2151⟩,⟨Z3211,Z6833,Z3211,Z3211⟩⟩,⟨⟨(R Z620 u29 29),Z4465,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1378,Z5238,Z1378,Z1378⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5830,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3434,Z6975,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,Z7300,(R u1 Z42 1)⟩,⟨(R u1 Z817 1),Z4715,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5395,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2677 52),(R Z6454 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4004 u100 100),(R Z7753 u28 28),(R u71 Z325 71)⟩,⟨Z1023,(R Z4862 u106 106),Z1023,Z1023⟩,⟨(R u52 Z1832 52),(R (R Z5595 u100 100) u120 120),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u121 Z2955 121),Z6765,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z538,Z4248,Z538,Z538⟩,⟨Z1202,(R Z4993 u100 100),Z1202,Z1202⟩,⟨Z2220,(R Z5755 u106 106),Z2220,Z2220⟩,⟨(R u126 Z3291 126),Z6855,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z654,(R (R Z4501 u100 100) u120 120),Z654,Z654⟩,⟨(R u84 Z1429 84),(R Z5273 u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2439,(R Z5866 u120 120),Z2439,Z2439⟩,⟨Z3498,Z7047,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3795,(R Z7446 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,Z4743,Z882,Z882⟩,⟨Z1657,Z5417,Z1657,Z1657⟩,⟨Z2761,Z6614,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z402 1),Z4044,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1079,Z4881,Z1079,Z1079⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5628,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u57 Z3030 57),Z6785,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z564,Z4295,Z564,Z564⟩,⟨(R u121 Z1270 121),Z5028,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2244,(R Z5779 u106 106),Z2244,Z2244⟩,⟨Z3337,Z6888,Z3337,Z3337⟩⟩,⟨⟨Z695,(R (R Z4580 u106 106) u120 120),Z695,Z695⟩,⟨(R u93 Z1484 93),Z5308,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u57 Z2512 57),Z5994,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3545,Z7084,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3615,Z7185,(R u1 Z14 1)⟩,⟨(R u71 Z740 71),(R Z4639 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1559,Z5350,Z1559,Z1559⟩,⟨(R Z2612 u116 116),Z6114,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3858,(R Z7568 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z938 u20 20),Z4791,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1734 u38 38),Z5473,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2839,Z6728,Z2839,Z2839⟩⟩,⟨⟨Z472,Z4102,Z472,Z472⟩,⟨Z1128,Z4935,Z1128,Z1128⟩,⟨(R u57 Z2099 57),(R Z5674 u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3118 u116 116),Z6814,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z588,Z4364,Z588,Z588⟩,⟨Z1341,Z5203,Z1341,Z1341⟩,⟨(R u46 Z2297 46),Z5810,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3412,Z6934,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,(R Z7250 u28 28),(R u65 Z30 65)⟩,⟨Z785,Z4690,Z785,Z785⟩,⟨Z1589,(R Z5380 u106 106),Z1589,Z1589⟩,⟨(R Z2660 u116 116),Z6318,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z303 7),Z3898,Z7669,(R u7 Z303 7)⟩,⟨(R u84 Z1002 84),(R Z4835 u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1791,Z5501,Z1791,Z1791⟩,⟨(R u52 Z2885 52),Z6750,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z514,Z4220,Z514,Z514⟩,⟨(R u71 Z1167 71),Z4958,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2194,(R Z5697 u100 100),Z2194,Z2194⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6839 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z626,(R Z4477 u100 100),Z626,Z626⟩,⟨Z1388,(R (R Z5248 u100 100) u106 106),Z1388,Z1388⟩,⟨Z2415,(R Z5835 u120 120),Z2415,Z2415⟩,⟨Z3443,Z6991,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3732,(R Z7356 u28 28),(R u65 Z62 65)⟩,⟨(R u65 Z840 65),(R Z4724 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1637,(R Z5405 u120 120),Z1637,Z1637⟩,⟨(R u52 (R Z2688 u20 20) 52),Z6502,(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),Z4014,Z7781,(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨Z1046,(R Z4866 u106 106),Z1046,Z1046⟩,⟨Z1871,(R Z5609 u106 106),Z1871,Z1871⟩,⟨(R u121 Z2962 121),(R Z6769 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z544,(R Z4266 u100 100),Z544,Z544⟩,⟨(R u84 Z1209 84),(R (R Z4999 u100 100) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2225,(R Z5759 u106 106),Z2225,Z2225⟩,⟨(R u126 Z3303 126),Z6860,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4506 u100 100),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1433,Z5277,Z1433,Z1433⟩,⟨(R Z2453 u103 103),(R Z5870 u120 120),(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3505,(R Z7058 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3803,Z7454,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z892 84),(R Z4748 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1666 1),(R (R Z5444 u100 100) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2769 u125 125),Z6690,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u65 Z422 65),Z4059,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4891 u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5641,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u57 Z3034 57),Z6790,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4303 u120 120),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u121 Z1277 121),Z5034,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2251,(R (R Z5783 u106 106) u120 120),Z2251,Z2251⟩,⟨Z3352,Z6892,Z3352,Z3352⟩⟩,⟨⟨(R Z703 u110 110),Z4590,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5312,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u121 Z2538 121),Z6014,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3550,Z7121,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,Z7195,(R u1 Z18 1)⟩,⟨(R u71 Z748 71),Z4644,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1571,(R Z5357 u100 100),Z1571,Z1571⟩,⟨(R u52 Z2620 52),(R Z6130 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3863,(R Z7589 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z943,(R Z4796 u120 120),Z943,Z943⟩,⟨(R u102 Z1744 102),Z5479,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2848,Z6733,Z2848,Z2848⟩⟩,⟨⟨Z483,(R Z4112 u120 120),Z483,Z483⟩,⟨(R u7 Z1137 7),(R Z4942 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2125 121),(R Z5678 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3123 u116 116),(R Z6819 u28 28),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z592,(R Z4432 u106 106),Z592,Z592⟩,⟨(R Z1364 u28 28),(R Z5210 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2336,(R Z5815 u120 120),Z2336,Z2336⟩,⟨Z3420,Z6942,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3668,Z7262,(R u65 Z34 65)⟩,⟨(R u112 Z794 112),(R Z4698 u120 120),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R u93 Z1594 93),Z5385,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2664 u116 116),Z6358,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z308 7),Z3976,Z7717,(R u7 Z308 7)⟩,⟨(R u84 Z1010 84),(R Z4843 u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5507 u120 120),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u57 Z2945 57),(R Z6754 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z519,Z4232,Z519,Z519⟩,⟨(R u71 Z1174 71),Z4965,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2202,(R Z5701 u100 100),Z2202,Z2202⟩,⟨Z3255,(R Z6844 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z632,(R Z4482 u100 100),Z632,Z632⟩,⟨Z1392,(R Z5253 u100 100),Z1392,Z1392⟩,⟨(R Z2425 u48 48),Z5855,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3449,Z7018,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,Z7379,(R u65 Z66 65)⟩,⟨(R u65 Z849 65),Z4732,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1644,(R Z5409 u120 120),Z1644,Z1644⟩,⟨Z2735,(R Z6538 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z339 7),Z4026,Z7819,(R u7 Z339 7)⟩,⟨Z1056,Z4871,Z1056,Z1056⟩,⟨Z1897,(R (R Z5614 u106 106) u120 120),Z1897,Z1897⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6773,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z548,(R Z4275 u106 106),Z548,Z548⟩,⟨(R (R Z1232 u72 72) u120 120),(R Z5013 u106 106),(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨Z2235,(R Z5764 u106 106),Z2235,Z2235⟩,⟨Z3321,Z6868,Z3321,Z3321⟩⟩,⟨⟨Z680,(R Z4554 u106 106),Z680,Z680⟩,⟨(R u84 Z1437 84),Z5288,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u112 (R u104 Z2489 104) 112),Z5958,(R u112 (R u104 Z2489 104) 112),(R u112 (R u104 Z2489 104) 112)⟩,⟨Z3521,Z7071,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z159,Z3821,Z7471,Z159⟩,⟨(R u84 Z902 84),(R Z4772 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1692 65),(R Z5449 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6715,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4071,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1104,(R Z4898 u120 120),Z1104,Z1104⟩,⟨(R u7 Z1990 7),Z5648,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),Z6799,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z576,Z4311,Z576,Z576⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5046,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2258,(R (R Z5787 u106 106) u120 120),Z2258,Z2258⟩,⟨Z3359,Z6897,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z710 7),(R Z4610 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5321,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u121 Z2547 121),Z6038,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,(R Z7131 u28 28),Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,Z7145,(R u1 Z5 1)⟩,⟨(R u7 Z720 7),Z4626,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1541 126),(R Z5340 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u52 Z2576 52),Z6058,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R Z166 u20 20),Z3829,(R Z7512 u28 28),(R Z166 u20 20)⟩,⟨Z907,Z4780,Z907,Z907⟩,⟨(R u65 Z1701 65),(R Z5465 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2825,Z6720,Z2825,Z2825⟩⟩,⟨⟨Z452,(R Z4083 u106 106),Z452,Z452⟩,⟨Z1116,Z4922,Z1116,Z1116⟩,⟨(R u7 Z1997 7),(R (R Z5666 u100 100) u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),Z6806,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z581,(R Z4324 u100 100),Z581,Z581⟩,⟨Z1326,(R Z5055 u120 120),Z1326,Z1326⟩,⟨(R u112 Z2274 112),Z5794,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3378,Z6906,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3641,(R Z7217 u28 28),(R u65 Z23 65)⟩,⟨Z764,(R Z4681 u120 120),Z764,Z764⟩,⟨(R u93 Z1580 93),(R Z5362 u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2651,Z6190,Z2651,Z2651⟩⟩,⟨⟨(R Z270 u38 38),Z3880,(R Z7596 u28 28),(R Z270 u38 38)⟩,⟨(R u84 Z950 84),Z4805,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1770,Z5486,Z1770,Z1770⟩,⟨Z2866,Z6741,Z2866,Z2866⟩⟩,⟨⟨(R Z491 u106 106),Z4196,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u7 Z1146 7),(R Z4949 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u46 Z2143 46),(R (R Z5684 u100 100) u120 120),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u126 Z3206 126),Z6828,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z597,Z4462,Z597,Z597⟩,⟨Z1373,Z5221,Z1373,Z1373⟩,⟨(R Z2347 u125 125),Z5826,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3428,(R Z6961 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,Z7277,(R u1 Z39 1)⟩,⟨(R Z805 u72 72),Z4704,(R Z805 u72 72),(R Z805 u72 72)⟩,⟨Z1606,Z5392,Z1606,Z1606⟩,⟨(R u52 Z2671 52),(R Z6410 u28 28),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4001 u100 100),(R Z7747 u28 28),(R u7 Z316 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4848 u100 100),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u52 Z1826 52),(R Z5592 u100 100),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u121 Z2951 121),Z6760,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z529,(R Z4243 u120 120),Z529,Z529⟩,⟨Z1196,Z4985,Z1196,Z1196⟩,⟨Z2213,(R (R Z5706 u100 100) u120 120),Z2213,Z2213⟩,⟨(R Z3260 u125 125),Z6850,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z647,(R Z4495 u100 100),Z647,Z647⟩,⟨(R u84 Z1425 84),(R Z5268 u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u112 Z2433 112),(R Z5861 u120 120),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3472,Z7042,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3780,Z7427,(R u65 Z71 65)⟩,⟨Z869,(R Z4739 u100 100),Z869,Z869⟩,⟨Z1654,Z5414,Z1654,Z1654⟩,⟨Z2755,Z6586,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z392 1),(R Z4038 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1072,Z4877,Z1072,Z1072⟩,⟨(R Z1923 u103 103),Z5620,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u57 Z3021 57),Z6782,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z557,Z4291,Z557,Z557⟩,⟨(R u57 Z1250 57),(R Z5020 u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2240,(R (R Z5776 u106 106) u120 120),Z2240,Z2240⟩,⟨Z3327,Z6885,Z3327,Z3327⟩⟩,⟨⟨Z689,(R (R Z4577 u106 106) u120 120),Z689,Z689⟩,⟨(R u93 Z1475 93),Z5301,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u112 (R Z2503 u110 110) 112),Z5982,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨Z3530,Z7078,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3611,Z7173,(R u1 Z10 1)⟩,⟨(R u71 Z733 71),Z4632,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1546 126),Z5347,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2608 u116 116),Z6086,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3837,(R Z7530 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z917,(R Z4787 u100 100),Z917,Z917⟩,⟨Z1712,(R (R Z5470 u106 106) u120 120),Z1712,Z1712⟩,⟨Z2833,Z6724,Z2833,Z2833⟩⟩,⟨⟨Z462,Z4091,Z462,Z462⟩,⟨Z1125,Z4931,Z1125,Z1125⟩,⟨(R u57 Z2091 57),(R (R Z5670 u100 100) u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6810,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z585,(R Z4359 u120 120),Z585,Z585⟩,⟨Z1338,Z5199,Z1338,Z1338⟩,⟨(R (R Z2292 u100 100) u106 106),Z5806,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨Z3386,Z6920,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3647,Z7247,(R u65 Z27 65)⟩,⟨(R Z780 u48 48),Z4686,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1585,(R Z5377 u106 106),Z1585,Z1585⟩,⟨Z2657,Z6234,Z2657,Z2657⟩⟩,⟨⟨(R u102 Z292 102),Z3884,Z7639,(R u102 Z292 102)⟩,⟨(R u84 Z998 84),(R Z4828 u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1788,Z5497,Z1788,Z1788⟩,⟨(R (R Z2875 u103 103) u120 120),Z6747,(R (R Z2875 u103 103) u120 120),(R (R Z2875 u103 103) u120 120)⟩⟩,⟨⟨Z499,(R Z4206 u100 100),Z499,Z499⟩,⟨(R u71 Z1161 71),(R Z4954 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u46 Z2154 46),(R Z5694 u100 100),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3231,Z6835,Z3231,Z3231⟩⟩,⟨⟨Z621,(R (R Z4473 u100 100) u106 106),Z621,Z621⟩,⟨Z1379,Z5239,Z1379,Z1379⟩,⟨Z2401,(R Z5832 u120 120),Z2401,Z2401⟩,⟨Z3437,Z6978,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R Z7322 u28 28),(R u1 Z43 1)⟩,⟨(R u1 Z823 1),Z4716,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5396,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2678 52),Z6462,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4010 u106 106),(R Z7763 u28 28),(R u71 Z327 71)⟩,⟨Z1027,(R Z4863 u106 106),Z1027,Z1027⟩,⟨Z1833,(R Z5596 u100 100),Z1833,Z1833⟩,⟨(R u121 Z2956 121),Z6766,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z540,Z4251,Z540,Z540⟩,⟨(R Z1203 u20 20),(R Z4994 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2222,(R Z5756 u106 106),Z2222,Z2222⟩,⟨(R u126 (R u112 Z3293 112) 126),Z6856,(R u126 (R u112 Z3293 112) 126),(R u126 (R u112 Z3293 112) 126)⟩⟩,⟨⟨Z657,(R (R Z4502 u100 100) u120 120),Z657,Z657⟩,⟨Z1430,(R (R Z5274 u106 106) u120 120),Z1430,Z1430⟩,⟨Z2440,(R Z5867 u120 120),Z2440,Z2440⟩,⟨Z3500,Z7049,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3799,(R Z7449 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z884,Z4745,Z884,Z884⟩,⟨Z1658,(R Z5431 u100 100),Z1658,Z1658⟩,⟨Z2764,Z6618,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z415 65),Z4046,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1082,Z4882,Z1082,Z1082⟩,⟨(R u102 Z1957 102),(R Z5629 u120 120),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z3031 57),Z6786,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z569 u28 28),Z4296,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u121 Z1271 121),Z5030,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2245,(R (R Z5780 u106 106) u120 120),Z2245,Z2245⟩,⟨Z3339,Z6889,Z3339,Z3339⟩⟩,⟨⟨(R Z700 u110 110),(R Z4582 u106 106),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u93 Z1485 93),Z5309,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u57 Z2516 57),Z5998,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3546,(R Z7097 u28 28),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3616,Z7191,(R u1 Z15 1)⟩,⟨(R u71 Z742 71),(R Z4640 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1560,(R (R Z5353 u100 100) u106 106),Z1560,Z1560⟩,⟨Z2613,Z6118,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3859,(R Z7578 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z940 u20 20),Z4793,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1735 u38 38),Z5475,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2840,Z6730,Z2840,Z2840⟩⟩,⟨⟨Z477,Z4103,Z477,Z477⟩,⟨Z1129,Z4937,Z1129,Z1129⟩,⟨(R u57 Z2100 57),(R Z5675 u100 100),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3119 u116 116),Z6815,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z589,(R Z4422 u100 100),Z589,Z589⟩,⟨Z1358,Z5204,Z1358,Z1358⟩,⟨(R u46 Z2300 46),(R Z5811 u120 120),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3413,(R Z6936 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,(R Z7253 u28 28),(R u65 Z31 65)⟩,⟨Z787,Z4691,Z787,Z787⟩,⟨(R u93 Z1590 93),(R Z5381 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2661 u116 116),Z6322,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3955,(R Z7690 u28 28),(R u7 Z304 7)⟩,⟨(R u84 Z1004 84),(R (R Z4839 u100 100) u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1805,(R Z5503 u120 120),Z1805,Z1805⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z6751,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z515,Z4221,Z515,Z515⟩,⟨(R u71 Z1169 71),Z4960,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2196,(R Z5698 u100 100),Z2196,Z2196⟩,⟨Z3245,(R Z6840 u28 28),Z3245,Z3245⟩⟩,⟨⟨(R u93 Z628 93),(R Z4478 u100 100),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1389,(R Z5249 u100 100),Z1389,Z1389⟩,⟨Z2418,(R Z5836 u120 120),Z2418,Z2418⟩,⟨Z3445,(R Z6994 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3752,Z7367,(R u65 Z63 65)⟩,⟨(R u65 Z843 65),(R Z4726 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1638,Z5406,Z1638,Z1638⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6506,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u7 Z335 7),Z4018,Z7786,(R u7 Z335 7)⟩,⟨(R Z1049 u29 29),(R Z4867 u106 106),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1885,(R Z5611 u106 106),Z1885,Z1885⟩,⟨(R u121 Z2963 121),Z6770,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z545,(R Z4267 u100 100),Z545,Z545⟩,⟨Z1210,(R Z5000 u100 100),Z1210,Z1210⟩,⟨Z2230,(R Z5760 u106 106),Z2230,Z2230⟩,⟨(R u126 (R u112 Z3306 112) 126),Z6863,(R u126 (R u112 Z3306 112) 126),(R u126 (R u112 Z3306 112) 126)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4508 u100 100),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u84 Z1434 84),Z5281,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u112 (R u104 Z2485 104) 112),Z5871,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,⟨Z3506,Z7061,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3805,Z7461,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z894 84),Z4749,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u1 Z1672 1),(R Z5445 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2770 u125 125),Z6698,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4060,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4892,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5644 u120 120),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u121 Z3045 121),Z6794,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z573,(R Z4304 u120 120),Z573,Z573⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5042,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2252,(R Z5784 u106 106),Z2252,Z2252⟩,⟨Z3353,Z6893,Z3353,Z3353⟩⟩,⟨⟨(R Z704 u110 110),Z4598,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5314,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u121 Z2541 121),Z6018,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3563,(R Z7128 u28 28),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,Z7198,(R u65 Z19 65)⟩,⟨(R u71 Z749 71),Z4674,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1572,(R Z5358 u100 100),Z1572,Z1572⟩,⟨(R u52 Z2623 52),Z6134,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z247,Z3864,(R Z7590 u28 28),Z247⟩,⟨(R u84 Z944 84),Z4797,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u102 Z1757 102),Z5480,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2850,Z6735,Z2850,Z2850⟩⟩,⟨⟨Z487,Z4114,Z487,Z487⟩,⟨(R u7 Z1139 7),Z4944,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),(R Z5679 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3200 126),Z6820,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z593,Z4447,Z593,Z593⟩,⟨(R Z1365 u28 28),(R Z5212 u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5816,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3422,(R Z6949 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z35,Z3670,Z7265,Z35⟩,⟨Z796,(R Z4699 u120 120),Z796,Z796⟩,⟨(R u93 Z1595 93),Z5386,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2665,Z6370,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z309 7),Z3984,Z7722,(R u7 Z309 7)⟩,⟨(R u84 Z1013 84),(R Z4844 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1817 u103 103),Z5508,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 Z2946 57),Z6755,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z522,Z4235,Z522,Z522⟩,⟨(R u71 Z1175 71),(R Z4979 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2206,(R (R Z5702 u100 100) u120 120),Z2206,Z2206⟩,⟨Z3256,(R Z6845 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u93 Z635 93),(R Z4484 u100 100),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1393,(R Z5254 u100 100),Z1393,Z1393⟩,⟨(R Z2426 u48 48),Z5856,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3454,Z7019,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3757,Z7404,(R u65 Z67 65)⟩,⟨(R u65 Z854 65),Z4734,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1646,Z5410,Z1646,Z1646⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6542 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z4027,Z7827,(R u7 Z340 7)⟩,⟨(R u93 Z1058 93),Z4872,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u102 Z1902 102),(R Z5615 u106 106),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6775,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z550,(R Z4276 u106 106),Z550,Z550⟩,⟨Z1235,(R Z5015 u106 106),Z1235,Z1235⟩,⟨Z2236,(R (R Z5765 u106 106) u120 120),Z2236,Z2236⟩,⟨Z3322,Z6870,Z3322,Z3322⟩⟩,⟨⟨Z681,(R Z4567 u106 106),Z681,Z681⟩,⟨(R u84 Z1438 84),(R Z5289 u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u112 Z2490 112),Z5962,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3522,(R Z7072 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3823,(R Z7491 u28 28),(R Z162 u20 20)⟩,⟨(R u84 Z903 84),(R Z4774 u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1694 65),(R (R Z5451 u100 100) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2807 126),Z6716,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4073 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1105,Z4899,Z1105,Z1105⟩,⟨(R u7 Z1992 7),(R Z5650 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3055 121),Z6800,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z577,Z4319,Z577,Z577⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5048 u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2262,(R Z5788 u106 106),Z2262,Z2262⟩,⟨Z3372,Z6898,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z713 7),(R Z4612 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5323,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u121 Z2548 121),Z6042,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3569,(R Z7133 u28 28),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3579,Z7152,(R u1 Z6 1)⟩,⟨(R u7 Z722 7),Z4627,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1542 126),(R Z5342 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6062 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u84 Z181 84),Z3830,Z7516,(R u84 Z181 84)⟩,⟨Z908,(R Z4781 u120 120),Z908,Z908⟩,⟨(R u65 Z1703 65),(R Z5467 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2826,(R Z6721 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z453,(R Z4084 u106 106),Z453,Z453⟩,⟨Z1119,(R Z4925 u100 100),Z1119,Z1119⟩,⟨Z2083,(R (R Z5667 u100 100) u106 106),Z2083,Z2083⟩,⟨(R u121 Z3060 121),Z6807,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z582,Z4350,Z582,Z582⟩,⟨Z1328,Z5193,Z1328,Z1328⟩,⟨(R u112 Z2275 112),Z5795,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3382,Z6910,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3642,Z7220,(R u65 Z24 65)⟩,⟨Z770,(R Z4682 u120 120),Z770,Z770⟩,⟨(R u93 Z1581 93),(R Z5373 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2652,(R Z6194 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R Z272 u38 38),Z3881,Z7604,(R Z272 u38 38)⟩,⟨(R u84 Z952 84),Z4807,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1773,Z5487,Z1773,Z1773⟩,⟨Z2869,Z6742,Z2869,Z2869⟩⟩,⟨⟨(R Z492 u106 106),Z4203,(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u7 Z1148 7),Z4950,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 Z2147 46),(R Z5685 u100 100),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u126 Z3208 126),Z6831,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z598,Z4463,Z598,Z598⟩,⟨Z1375,(R Z5235 u100 100),Z1375,Z1375⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5827,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3430,Z6964,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,Z7295,(R u1 Z40 1)⟩,⟨Z811,Z4707,Z811,Z811⟩,⟨Z1614,Z5393,Z1614,Z1614⟩,⟨(R u52 Z2672 52),Z6418,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4002 u100 100),(R Z7750 u28 28),(R u7 Z317 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4859 u106 106),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1827,(R Z5593 u100 100),Z1827,Z1827⟩,⟨(R u121 Z2952 121),Z6761,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z531,Z4246,Z531,Z531⟩,⟨Z1197,(R Z4988 u120 120),Z1197,Z1197⟩,⟨Z2217,(R Z5707 u100 100),Z2217,Z2217⟩,⟨(R Z3261 u125 125),Z6852,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z652,(R Z4496 u100 100),Z652,Z652⟩,⟨Z1427,(R Z5269 u106 106),Z1427,Z1427⟩,⟨(R u112 Z2434 112),Z5862,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3489,(R Z7043 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,Z3783,Z7437,Z88⟩,⟨Z873,(R Z4741 u106 106),Z873,Z873⟩,⟨Z1655,(R Z5415 u120 120),Z1655,Z1655⟩,⟨Z2757,Z6602,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z396 1),Z4042,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1076,Z4879,Z1076,Z1076⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5623,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u57 Z3022 57),(R Z6783 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z559,Z4292,Z559,Z559⟩,⟨(R u121 Z1265 121),Z5021,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2241,(R Z5777 u106 106),Z2241,Z2241⟩,⟨Z3333,Z6886,Z3333,Z3333⟩⟩,⟨⟨Z690,(R (R Z4578 u106 106) u120 120),Z690,Z690⟩,⟨(R u93 Z1476 93),Z5305,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2507,Z5986,Z2507,Z2507⟩,⟨Z3531,Z7081,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R Z7178 u28 28),(R u1 Z12 1)⟩,⟨(R u71 Z736 71),(R Z4637 u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1553,Z5348,Z1553,Z1553⟩,⟨(R Z2610 u116 116),Z6102,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3841,Z7548,(R u7 (R u1 Z205 1) 7)⟩,⟨Z928,(R Z4789 u106 106),Z928,Z928⟩,⟨Z1714,(R Z5471 u106 106),Z1714,Z1714⟩,⟨Z2834,Z6725,Z2834,Z2834⟩⟩,⟨⟨Z467,Z4092,Z467,Z467⟩,⟨Z1126,Z4932,Z1126,Z1126⟩,⟨(R u57 Z2095 57),(R (R Z5671 u100 100) u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3107,Z6811,Z3107,Z3107⟩⟩,⟨⟨Z586,Z4362,Z586,Z586⟩,⟨Z1339,Z5200,Z1339,Z1339⟩,⟨Z2295,(R Z5808 u120 120),Z2295,Z2295⟩,⟨Z3388,(R Z6922 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,(R Z7248 u28 28),(R u65 Z28 65)⟩,⟨(R Z782 u48 48),Z4687,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1586,(R Z5378 u106 106),Z1586,Z1586⟩,⟨Z2658,Z6266,Z2658,Z2658⟩⟩,⟨⟨(R u102 Z293 102),Z3885,Z7642,(R u102 Z293 102)⟩,⟨(R u84 Z999 84),Z4829,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1789,Z5498,Z1789,Z1789⟩,⟨(R (R Z2876 u103 103) u120 120),Z6748,(R (R Z2876 u103 103) u120 120),(R (R Z2876 u103 103) u120 120)⟩⟩,⟨⟨Z503,(R Z4207 u100 100),Z503,Z503⟩,⟨(R u71 Z1163 71),(R Z4956 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2160 u58 58),(R (R Z5695 u100 100) u120 120),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6836,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z623 u29 29),(R (R Z4474 u100 100) u106 106),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1384,Z5243,Z1384,Z1384⟩,⟨Z2412,Z5833,Z2412,Z2412⟩,⟨Z3439,(R Z6982 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3724,Z7352,(R u1 Z44 1)⟩,⟨(R u1 Z825 1),(R Z4722 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1633,Z5403,Z1633,Z1633⟩,⟨(R u52 Z2680 52),Z6466,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4011 u106 106),(R Z7765 u28 28),(R u71 Z328 71)⟩,⟨Z1030,(R Z4864 u106 106),Z1030,Z1030⟩,⟨(R u52 Z1834 52),(R Z5597 u100 100),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u121 Z2957 121),Z6767,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z541,Z4263,Z541,Z541⟩,⟨(R Z1205 u20 20),(R Z4996 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2223,(R Z5757 u106 106),Z2223,Z2223⟩,⟨(R u126 Z3294 126),Z6857,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z663,(R (R Z4503 u100 100) u120 120),Z663,Z663⟩,⟨(R u84 Z1431 84),(R Z5275 u106 106),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2443,Z5868,Z2443,Z2443⟩,⟨Z3501,Z7053,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3800,(R Z7450 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z887 u20 20),Z4746,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1659,(R Z5433 u106 106),Z1659,Z1659⟩,⟨(R Z2766 u125 125),Z6638,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4055,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1088,Z4889,Z1088,Z1088⟩,⟨(R u102 Z1960 102),Z5630,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u57 Z3032 57),Z6787,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z570 u28 28),Z4298,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5031,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2246,(R Z5781 u106 106),Z2246,Z2246⟩,⟨Z3341,Z6890,Z3341,Z3341⟩⟩,⟨⟨(R Z701 u110 110),(R Z4583 u106 106),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u93 Z1487 93),(R Z5310 u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u57 Z2518 57),Z6002,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,Z7100,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3617,(R Z7192 u28 28),(R u1 Z16 1)⟩,⟨(R u71 Z745 71),Z4642,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1562,(R Z5354 u100 100),Z1562,Z1562⟩,⟨(R u52 Z2617 52),Z6122,(R u52 Z2617 52),(R u52 Z2617 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3860,Z7587,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z941 u20 20),Z4794,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1736,Z5476,Z1736,Z1736⟩,⟨Z2842,Z6731,Z2842,Z2842⟩⟩,⟨⟨Z478,Z4107,Z478,Z478⟩,⟨(R u7 Z1132 7),Z4939,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2121 121),(R Z5676 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3120,Z6817,Z3120,Z3120⟩⟩,⟨⟨Z590,(R Z4424 u100 100),Z590,Z590⟩,⟨(R Z1362 u28 28),Z5206,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u46 Z2304 46),Z5812,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3415,Z6939,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,(R Z7254 u28 28),(R u65 Z32 65)⟩,⟨(R u112 Z788 112),Z4695,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R u93 Z1591 93),Z5382,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2662 u116 116),Z6334,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),Z3974,(R Z7696 u28 28),(R u7 Z305 7)⟩,⟨(R u84 Z1007 84),(R Z4840 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5504,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u57 Z2940 57),Z6752,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z517,Z4223,Z517,Z517⟩,⟨(R u71 Z1171 71),Z4961,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2198,(R (R Z5699 u100 100) u120 120),Z2198,Z2198⟩,⟨Z3246,(R Z6841 u28 28),Z3246,Z3246⟩⟩,⟨⟨Z629,(R Z4479 u100 100),Z629,Z629⟩,⟨Z1390,(R Z5250 u100 100),Z1390,Z1390⟩,⟨Z2420,Z5837,Z2420,Z2420⟩,⟨Z3446,Z7002,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3753,Z7369,(R u65 Z64 65)⟩,⟨(R u65 Z845 65),(R Z4727 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1641,Z5407,Z1641,Z1641⟩,⟨(R u52 (R Z2690 u20 20) 52),Z6518,(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩⟩,⟨⟨(R u7 Z336 7),Z4020,Z7799,(R u7 Z336 7)⟩,⟨(R u93 Z1051 93),Z4868,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z1893 u38 38),(R Z5612 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6771,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z546,(R Z4268 u100 100),Z546,Z546⟩,⟨(R u84 Z1213 84),(R Z5001 u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2232,(R Z5762 u106 106),Z2232,Z2232⟩,⟨Z3318,Z6865,Z3318,Z3318⟩⟩,⟨⟨(R Z673 u30 30),(R Z4510 u100 100),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u84 Z1435 84),Z5283,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u112 Z2487 112),(R Z5872 u120 120),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3517,Z7069,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3806,Z7465,(R u71 (R u65 Z127 65) 71)⟩,⟨Z897,Z4750,Z897,Z897⟩,⟨(R u1 Z1677 1),(R Z5446 u100 100),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2771 u125 125),Z6713,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z4063,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4893,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z1969 102),Z5645,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u121 Z3046 121),Z6795,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z574,Z4307,Z574,Z574⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5044 u120 120),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2256,(R Z5785 u106 106),Z2256,Z2256⟩,⟨Z3355,Z6894,Z3355,Z3355⟩⟩,⟨⟨Z705,Z4601,Z705,Z705⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5315 u100 100),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u121 Z2542 121),Z6026,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3564,(R Z7129 u28 28),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,Z7203,(R u65 Z20 65)⟩,⟨(R u71 Z751 71),Z4675,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1574 u29 29),(R Z5359 u100 100),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2626,Z6138,Z2626,Z2626⟩⟩,⟨⟨Z261,Z3866,(R Z7591 u28 28),Z261⟩,⟨(R u84 Z945 84),Z4798,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5482,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2851,Z6737,Z2851,Z2851⟩⟩,⟨⟨(R Z488 u106 106),Z4115,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u7 Z1141 7),Z4946,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),(R Z5681 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3201 126),Z6822,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z594,Z4451,Z594,Z594⟩,⟨(R Z1366 u28 28),Z5214,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5823,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3424,Z6953,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,Z7269,(R u1 Z36 1)⟩,⟨(R u112 Z797 112),(R Z4700 u120 120),(R u112 Z797 112),(R u112 Z797 112)⟩,⟨Z1597,(R Z5387 u120 120),Z1597,Z1597⟩,⟨(R u52 Z2667 52),Z6374,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u7 Z310 7),Z3986,(R Z7734 u28 28),(R u7 Z310 7)⟩,⟨(R u84 Z1017 84),(R Z4845 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1820,(R (R Z5588 u100 100) u106 106),Z1820,Z1820⟩,⟨(R u57 Z2947 57),Z6756,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z523,Z4236,Z523,Z523⟩,⟨Z1182,(R Z4981 u106 106),Z1182,Z1182⟩,⟨Z2207,(R Z5703 u100 100),Z2207,Z2207⟩,⟨Z3257,(R Z6847 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u93 Z637 93),(R Z4490 u100 100),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1421,(R (R Z5255 u100 100) u120 120),Z1421,Z1421⟩,⟨(R u112 Z2428 112),(R Z5857 u120 120),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3469,Z7037,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,Z7407,(R u65 Z68 65)⟩,⟨(R u65 Z856 65),Z4735,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1649,Z5411,Z1649,Z1649⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6554 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),Z4030,Z7829,(R u7 Z342 7)⟩,⟨(R u93 Z1060 93),(R Z4873 u120 120),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u102 Z1903 102),(R Z5616 u106 106),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z3018,Z6776,Z3018,Z3018⟩⟩,⟨⟨Z551,Z4278,Z551,Z551⟩,⟨(R u57 Z1239 57),(R Z5016 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2237,(R Z5766 u106 106),Z2237,Z2237⟩,⟨Z3323,Z6871,Z3323,Z3323⟩⟩,⟨⟨Z683,(R Z4570 u106 106),Z683,Z683⟩,⟨Z1439,Z5290,Z1439,Z1439⟩,⟨(R u112 (R u104 Z2497 104) 112),Z5970,(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,⟨Z3524,Z7074,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z163,Z3824,(R Z7502 u28 28),Z163⟩,⟨(R u84 Z904 84),Z4775,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1695 65),(R Z5452 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6717,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨Z436,(R Z4074 u100 100),Z436,Z436⟩,⟨Z1108,(R Z4901 u120 120),Z1108,Z1108⟩,⟨(R u7 Z1993 7),Z5652,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3056 121),Z6802,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z578,Z4320,Z578,Z578⟩,⟨(R (R Z1312 u28 28) u58 58),Z5049,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2264 u48 48),Z5790,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3373,Z6900,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z714 7),Z4614,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5324 u120 120),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u121 Z2550 121),Z6046,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3570,(R Z7134 u28 28),Z3570,Z3570⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36448 ok36448)
