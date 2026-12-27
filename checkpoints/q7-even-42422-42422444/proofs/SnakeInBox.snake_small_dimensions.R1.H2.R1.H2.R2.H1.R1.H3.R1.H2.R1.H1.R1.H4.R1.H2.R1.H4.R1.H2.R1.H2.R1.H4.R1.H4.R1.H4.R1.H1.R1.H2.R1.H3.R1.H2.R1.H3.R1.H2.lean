import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s20622 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 102264782405656) (lf 155653) (lf 155653)) (node (lf 1026919682161262724) (lf 139653278580836) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 16040714443) (lf 8781541974282720559126) (lf 16040714443) (lf 16040714443)) (lf 69826438225983)) (node (node (lf 81000834017446539126980612) (lf 1144014369366392872) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 999876090942701580) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769369) (lf 8781587015776552484896) (lf 66526963769369) (lf 66526963769369)) (lf 3375405)) (node (node (lf 46732801187861) (lf 136350985551916) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107989974220161174) (lf 7453277314084833198088) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1892581) (lf 7969930293024530235454) (lf 1892581) (lf 1892581)) (lf 3375461)) (node (node (lf 2214846491) (lf 8412679167994082541622) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 7969849205141493235732) (lf 15235375299) (lf 15235375299)) (lf 1657386792662171728) (lf 12214255627))) (node (node (node (lf 1335435) (lf 8855473066865280729112) (lf 1335435) (lf 1335435)) (node (lf 3288670247) (lf 136347495694412) (lf 3288670247) (lf 3288670247)) (node (lf 1728595) (lf 7969741122048971030554) (lf 1728595) (lf 1728595)) (lf 3514795)) (node (node (lf 1695883) (lf 15435874344) (lf 1695883) (lf 1695883)) (node (lf 11216124826914795126800) (lf 999910175803162698) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 69825498701911) (lf 7674638259462424887334) (lf 69825498701911) (lf 69825498701911)) (lf 3244351)) (node (node (lf 118207768879251) (lf 9150638997438796218412) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638710399019) (lf 6125012663782550487052) (lf 34638710399019) (lf 34638710399019)) (node (lf 131407411765419) (lf 8781587036667273412678) (lf 131407411765419) (lf 131407411765419)) (lf 3441009)) (node (node (lf 14966579355) (lf 131953878499386) (lf 14966579355) (lf 14966579355)) (node (lf 14430036163) (lf 6493974572352735019030) (lf 14430036163) (lf 14430036163)) (lf 811091) (lf 1138784))) (node (node (node (lf 11074117765) (lf 1116994970222805020) (lf 11074117765) (lf 11074117765)) (node (lf 129205167022243) (lf 1144042956669141076) (lf 129205167022243) (lf 129205167022243)) (node (lf 1761367) (lf 8781541976481743814682) (lf 1761367) (lf 1761367)) (lf 3293455)) (node (node (lf 3288604689) (lf 139646433132584) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 6493929528659879837704) (lf 12148170915) (lf 12148170915)) (node (lf 1859683) (lf 7674638261661448142890) (lf 1859683) (lf 1859683)) (lf 3195211)) (node (node (lf 1677910025) (lf 131953475846196) (lf 1677910025) (lf 1677910025)) (node (lf 4094074925) (lf 6494001588452941152268) (lf 4094074925) (lf 4094074925)) (lf 1957999) (lf 3219847)) (node (node (lf 10805772432) (lf 14362001484) (lf 10805772432) (lf 10805772432)) (node (lf 972891882010476680) (lf 7453232285785140805654) (lf 972891882010476680) (lf 972891882010476680)) (lf 8523817079) (lf 17046757502))) (node (node (node (lf 9740061023700435124228) (lf 1080958476085461032) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 95119232770189) (lf 1144040757645852768) (lf 95119232770189) (lf 95119232770189)) (node (lf 9076798002144061571270) (lf 8781442900588476366880) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178785)) (node (node (lf 1812127763) (lf 98967589650476) (lf 1812127763) (lf 1812127763)) (node (lf 12148048020) (lf 6125057697579801018376) (lf 12148048020) (lf 12148048020)) (node (lf 13134604257418382426148) (lf 8781532981377116962864) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3473749)) (node (node (lf 119307280490633) (lf 12214599734) (lf 119307280490633) (lf 119307280490633)) (node (lf 1144019321196298414) (lf 6493929535256949604372) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 140203907735759) (lf 10200743947)) (node (node (lf 29140078370853) (lf 125358687682646) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436465227) (lf 8781442895090918227990) (lf 5436465227) (lf 5436465227)) (lf 17114783927) (lf 1143997876691861528)))) (node (node (node (node (lf 286731) (lf 117657945423896) (lf 286731) (lf 286731)) (node (lf 56628540153895) (lf 139653412798566) (lf 56628540153895) (lf 56628540153895)) (node (lf 1712209) (lf 8781587010278994346006) (lf 1712209) (lf 1712209)) (lf 140204310388927)) (node (node (lf 139275) (lf 963872580610506792) (lf 139275) (lf 139275)) (node (lf 12819243183) (lf 999887086058979360) (lf 12819243183) (lf 12819243183)) (node (lf 16711884953) (lf 7674593222366639472676) (lf 16711884953) (lf 16711884953)) (lf 3211569)) (node (node (lf 83572884127876) (lf 1053936877918847020) (lf 83572884127876) (lf 83572884127876)) (node (lf 3691421721) (lf 7969849198544423469064) (lf 3691421721) (lf 3691421721)) (node (lf 16712081637) (lf 7674737355146901635140) (lf 16712081637) (lf 16712081637)) (lf 3506533)) (node (node (lf 2080595991) (lf 8486529194683838267446) (lf 2080595991) (lf 2080595991)) (node (lf 11953868503918561476612) (lf 8781587009179482718228) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 16175194289) (lf 12483387450))) (node (node (node (lf 1597603) (lf 136347495235612) (lf 1597603) (lf 1597603)) (node (lf 26940786647049) (lf 1053968763756265548) (lf 26940786647049) (lf 26940786647049)) (node (lf 1761491) (lf 8191120065332397817882) (lf 1761491) (lf 1761491)) (lf 3227913)) (node (node (lf 1433759) (lf 17046683688) (lf 1433759) (lf 1433759)) (node (lf 97318457409680) (lf 1071975466422616152) (lf 97318457409680) (lf 97318457409680)) (node (lf 105785658228184424395685918) (lf 7305766428382346068006) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3547567)) (node (node (lf 118209782145171) (lf 8486322028001467220020) (lf 118209782145171) (lf 118209782145171)) (node (lf 94905178124558541550665770) (lf 7453178237092054122508) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 129207784521898) (lf 8191291228506517274698) (lf 129207784521898) (lf 129207784521898)) (lf 3359091)) (node (node (lf 1318945) (lf 1026922976333365306) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 7453205264187376533526) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2023651) (lf 15436144742))) (node (node (node (lf 13221798021) (lf 15301640220) (lf 13221798021) (lf 13221798021)) (node (lf 8633913991695749628042) (lf 9150611998930776129622) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 52232775720983) (lf 8781587012478017601562) (lf 52232775720983) (lf 52232775720983)) (lf 3211543)) (node (node (lf 10805715085) (lf 1144031961552699432) (lf 10805715085) (lf 10805715085)) (node (lf 12282388627) (lf 7453160220494521352200) (lf 12282388627) (lf 12282388627)) (node (lf 15504023779) (lf 7305793452179133595690) (lf 15504023779) (lf 15504023779)) (lf 3391821)) (node (node (lf 5972893717) (lf 1035926877187506228) (lf 5972893717) (lf 5972893717)) (node (lf 69823216705591) (lf 7969759128750899150860) (lf 69823216705591) (lf 69823216705591)) (lf 62129856897071) (lf 3441021)) (node (node (lf 87650737709102135901454371) (lf 16107044940) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15772246211) (lf 8781397859094644441110) (lf 15772246211) (lf 15772246211)) (lf 8523800679) (lf 128652189450324))) (node (node (node (lf 1138699) (lf 98962489376808) (lf 1138699) (lf 1138699)) (node (lf 96768634470540) (lf 9150639028225121796196) (lf 96768634470540) (lf 96768634470540)) (node (lf 9076798002144061472918) (lf 7453367399271520305184) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326241)) (node (node (lf 10134659219) (lf 102266124582956) (lf 10134659219) (lf 10134659219)) (node (lf 4228309015) (lf 6272640657369000624136) (lf 4228309015) (lf 4228309015)) (node (lf 15369789605) (lf 8781541988576371720240) (lf 15369789605) (lf 15369789605)) (lf 3408215)) (node (node (lf 972865490711134344) (lf 131953610063926) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1597507) (lf 7674521155976508391444) (lf 1597507) (lf 1597507)) (lf 131407411994799) (lf 327687)) (node (node (lf 88253503491431971867082756) (lf 136353804124246) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5302214727) (lf 7674701301061115166742) (lf 5302214727) (lf 5302214727)) (lf 9372063017957162926262) (lf 774702705234247704)))) (node (node (node (node (lf 548899) (lf 131951596797976) (lf 548899) (lf 548899)) (node (lf 127005875364007) (lf 136355548954736) (lf 127005875364007) (lf 127005875364007)) (node (lf 62128917192721) (lf 6051252716781923729434) (lf 62128917192721) (lf 62128917192721)) (lf 140204243140798)) (node (node (lf 81605370723245044590002182) (lf 1080966172666970152) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 972868787232243750) (lf 16040452267) (lf 16040452267)) (node (lf 1728667) (lf 7969849213937586257956) (lf 1728667) (lf 1728667)) (lf 3424567)) (node (node (lf 1237015) (lf 1080958476085788716) (lf 1237015) (lf 1237015)) (node (lf 8120623129) (lf 6051198665889813790732) (lf 8120623129) (lf 8120623129)) (node (lf 136355549855972) (lf 8191291225207982391364) (lf 136355549855972) (lf 136355549855972)) (lf 3457383)) (node (node (lf 6375596055) (lf 9150620988537844842550) (lf 6375596055) (lf 6375596055)) (node (lf 15369543813) (lf 6493947550754970746902) (lf 15369543813) (lf 15369543813)) (lf 958563) (lf 1106004))) (node (node (node (lf 4630585349) (lf 1116987273641295900) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 1117024657037197388) (lf 1400875) (lf 1400875)) (node (lf 1728659) (lf 7969786158045244817434) (lf 1728659) (lf 1728659)) (lf 3195149)) (node (node (lf 1187857) (lf 126450682921000) (lf 1187857) (lf 1187857)) (node (lf 131953275011216) (lf 7010429355525432049672) (lf 131953275011216) (lf 131953275011216)) (node (lf 53332690018385) (lf 7674728331454972461094) (lf 53332690018385) (lf 53332690018385)) (lf 3293509)) (node (node (lf 7896026205551489900678) (lf 102266661453876) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015911211163) (lf 6125039685380314759180) (lf 105015911211163) (lf 105015911211163)) (node (lf 7315742797) (lf 8781623070961850581072) (lf 7315742797) (lf 7315742797)) (lf 3252619)) (node (node (lf 53328528777233) (lf 1116994970223018042) (lf 53328528777233) (lf 53328528777233)) (node (lf 1777863) (lf 8781370837496880168982) (lf 1777863) (lf 1777863)) (lf 1859763) (lf 16107044871))) (node (node (node (lf 581639) (lf 16643981340) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 8855491115348650704982) (lf 26941055131661) (lf 26941055131661)) (node (lf 103367511432038939215151126) (lf 7010510433512864399392) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326231)) (node (node (lf 11879456905) (lf 1053968763756265512) (lf 11879456905) (lf 11879456905)) (node (lf 3557187621) (lf 8781325793804024987656) (lf 3557187621) (lf 3557187621)) (node (lf 15772475619) (lf 8781541985277836836906) (lf 15772475619) (lf 15772475619)) (lf 3178833)) (node (node (lf 5972893705) (lf 837769591349788726) (lf 5972893705) (lf 5972893705)) (node (lf 11732412989545260630046) (lf 7674737324360576057356) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 69826438324303) (lf 3359103)) (node (node (lf 15235063971) (lf 786516) (lf 15235063971) (lf 15235063971)) (node (lf 42336231399437) (lf 7674611229068567592982) (lf 42336231399437) (lf 42336231399437)) (lf 7986798647) (lf 1035911484024258584))) (node (node (node (lf 614411) (lf 12214255656) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 9150666050922397696102) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882133) (lf 7674737335355692335136) (lf 66526426882133) (lf 66526426882133)) (lf 3162407)) (node (node (lf 10403111059) (lf 11543347244) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730988573316399126) (lf 7453232278088559411208) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 61029808136231) (lf 8781623053369664536624) (lf 61029808136231) (lf 61029808136231)) (lf 3293535)) (node (node (lf 12550627475) (lf 963870381587398710) (lf 12550627475) (lf 12550627475)) (node (lf 6644359235) (lf 6125012668180596998164) (lf 6644359235) (lf 6644359235)) (lf 9372026984762366017710) (lf 5100601355)) (node (node (lf 125906229436579) (lf 15704342624) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449731143) (lf 7305793441184017317910) (lf 7449731143) (lf 7449731143)) (lf 16712130777) (lf 98966247473176)))) (node (node (node (node (lf 1335429) (lf 1080947480969445400) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652230) (lf 136347495596108) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12396716473473078771728) (lf 7305631313796454940698) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3260675)) (node (node (lf 1433745) (lf 688168) (lf 1433745) (lf 1433745)) (node (lf 62125695688745) (lf 936853183950094398) (lf 62125695688745) (lf 62125695688745)) (node (lf 14966939803) (lf 7674611237864660615206) (lf 14966939803) (lf 14966939803)) (lf 3359035)) (node (node (lf 84023517546404981246148614) (lf 9150548925446248644652) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8120508441) (lf 7453160222693544607756) (lf 8120508441) (lf 8120508441)) (node (lf 109412288176133265261609002) (lf 8191264204709729747014) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3457387)) (node (node (lf 12819112095) (lf 12483035194) (lf 12819112095) (lf 12819112095)) (node (lf 12027736546106338197510) (lf 7674539171474529533974) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 974931) (lf 14362001419))) (node (node (node (lf 9463472261) (lf 100061195714588) (lf 9463472261) (lf 9463472261)) (node (lf 129204361732267) (lf 1117018059967332436) (lf 129204361732267) (lf 129204361732267)) (node (lf 12544308436063486623812) (lf 8781532969282489057306) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3162383)) (node (node (lf 5435957261) (lf 125351037141032) (lf 5435957261) (lf 5435957261)) (node (lf 3959840803) (lf 5903633718300100444168) (lf 3959840803) (lf 3959840803)) (node (lf 1585320401457315920) (lf 7969903258232626429990) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3260743)) (node (node (lf 1677910037) (lf 12080382004) (lf 1677910037) (lf 1677910037)) (node (lf 855786745484361882) (lf 7674566187574735667212) (lf 855786745484361882) (lf 855786745484361882)) (lf 7584194605) (lf 3449251)) (node (node (lf 88521290481808) (lf 9150639005135377612858) (lf 88521290481808) (lf 88521290481808)) (node (lf 1613961) (lf 6494001593950499291158) (lf 1613961) (lf 1613961)) (lf 958565) (lf 16643981319))) (node (node (node (lf 1630343) (lf 1144050653250650140) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307651596) (lf 9372026971011221946454) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 118211661586583) (lf 7231916398394055458848) (lf 118211661586583) (lf 118211661586583)) (lf 3440925)) (node (node (lf 14027202705) (lf 1117021358502264872) (lf 14027202705) (lf 14027202705)) (node (lf 99517816152213) (lf 7010483398720960593928) (lf 99517816152213) (lf 99517816152213)) (node (lf 15772442787) (lf 7305766433879904206896) (lf 15772442787) (lf 15772442787)) (lf 3342673)) (node (node (lf 119307280507029) (lf 9150422830154240180278) (lf 119307280507029) (lf 119307280507029)) (node (lf 140200551866527) (lf 8781587004781436207116) (lf 140200551866527) (lf 140200551866527)) (lf 140203907735787) (lf 3473791)) (node (node (lf 12013887651) (lf 16107044948) (lf 12013887651) (lf 12013887651)) (node (lf 12249124497688531386380) (lf 7305703369191469744150) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16712130775) (lf 1035911484024356888))) (node (node (node (lf 1663115) (lf 100062001020968) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 9372063014101892137072) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882073) (lf 7969903254934091546656) (lf 66526426882073) (lf 66526426882073)) (lf 3195179)) (node (node (lf 1220629) (lf 125355869110316) (lf 1220629) (lf 1220629)) (node (lf 135802505322663) (lf 6494019600652427411464) (lf 135802505322663) (lf 135802505322663)) (node (lf 15504007335) (lf 7969885257028256448574) (lf 15504007335) (lf 15504007335)) (lf 3473761)) (node (node (lf 15944730714125) (lf 1116992771199696950) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 7010483405318030360596) (lf 13624729795) (lf 13624729795)) (lf 9372022478413690945710) (lf 12080734260)) (node (node (lf 125906229436549) (lf 126459138850916) (lf 125906229436549) (lf 125906229436549)) (node (lf 14966989007) (lf 8781532967083465801750) (lf 14966989007) (lf 14966989007)) (lf 1007675) (lf 7896026202248525037592))))) (node (node (node (node (node (lf 286725) (lf 8633913979596758794264) (lf 286725) (lf 286725)) (node (lf 1026919682631049348) (lf 128658296356966) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14966972615) (lf 7674755344256643710998) (lf 14966972615) (lf 14966972615)) (lf 14093884496544902529118)) (node (node (lf 774698310208405636) (lf 12482723880) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449600047) (lf 936831193717538838) (lf 7449600047) (lf 7449600047)) (node (lf 16711885015) (lf 8781623044573571514400) (lf 16711885015) (lf 16711885015)) (lf 3457325)) (node (node (lf 99516071190675) (lf 139649520484396) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107986125593821334) (lf 7674638242969750470664) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16712081639) (lf 8191291221909447508030) (lf 16712081639) (lf 16712081639)) (lf 3391845)) (node (node (lf 2214846487) (lf 8486466144289054965814) (lf 2214846487) (lf 2214846487)) (node (lf 8338874188302428700867) (lf 8781505944386189901844) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1657386792662171696) (lf 12214951990))) (node (node (node (lf 1597579) (lf 327708) (lf 1597579) (lf 1597579)) (node (lf 26940786663433) (lf 1035953265466703948) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839167571) (lf 7305676349792728727578) (lf 5839167571) (lf 5839167571)) (lf 3383707)) (node (node (lf 1302663) (lf 15704342568) (lf 1302663) (lf 1302663)) (node (lf 11216124826914795094032) (lf 972891876976427088) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332690001951) (lf 7969786164642314584102) (lf 53332690001951) (lf 53332690001951)) (lf 3277119)) (node (node (lf 100615985504407) (lf 9150666019036560490540) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638576115755) (lf 6272586616372495335436) (lf 34638576115755) (lf 34638576115755)) (node (lf 130857656139978) (lf 8781623065464292442182) (lf 130857656139978) (lf 130857656139978)) (lf 3457393)) (node (node (lf 12819095703) (lf 136351925076026) (lf 12819095703) (lf 12819095703)) (node (lf 15503777987) (lf 7010483406417541988374) (lf 15503777987) (lf 15503777987)) (lf 811059) (lf 15301927012))) (node (node (node (lf 13221601413) (lf 622620) (lf 13221601413) (lf 13221601413)) (node (lf 6862972516324592599178) (lf 1117024657037197396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 52232775721043) (lf 7674755346455666966554) (lf 52232775721043) (lf 52232775721043)) (lf 3326223)) (node (node (lf 5436088337) (lf 1026938369496236072) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 7010438362724686807048) (lf 12148170899) (lf 12148170899)) (node (lf 6913040483) (lf 7969786166841337839658) (lf 6913040483) (lf 6913040483)) (lf 3244363)) (node (node (lf 5972893719) (lf 136351522422836) (lf 5972893719) (lf 5972893719)) (node (lf 4094074909) (lf 7969741114352389636108) (lf 4094074909) (lf 4094074909)) (lf 62129856929895) (lf 3375485)) (node (node (lf 2617548835) (lf 15301640268) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 7674593214670058078230) (lf 1663051) (lf 1663051)) (lf 8121147495) (lf 17046683659))) (node (node (node (lf 9740061028098951421958) (lf 1116987273641295912) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 97318390243469) (lf 1117021358502264928) (lf 97318390243469) (lf 97318390243469)) (node (lf 8191327264458147414166) (lf 7674701306558673305632) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244321)) (node (node (lf 3422740499) (lf 100067101294636) (lf 3422740499) (lf 3422740499)) (node (lf 1499191) (lf 6493992579054663139336) (lf 1499191) (lf 1499191)) (node (lf 107598678076771388835266596) (lf 7674737344151785357360) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490133)) (node (node (lf 720660063086346376) (lf 125356540198966) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1144019321196298398) (lf 7010438369321756573716) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 140203907735727) (lf 229387)) (node (node (lf 55528357437477) (lf 126458199326806) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436465223) (lf 7231979443291280621590) (lf 5436465223) (lf 5436465223)) (lf 16577781975) (lf 94568200896536)))) (node (node (node (node (lf 548875) (lf 10201333784) (lf 548875) (lf 548875)) (node (lf 88858040197222780681601030) (lf 131957099724906) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 62128917192783) (lf 8191327228716233981974) (lf 62128917192783) (lf 62128917192783)) (lf 140203773386943)) (node (node (lf 253969) (lf 102261024309288) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 792723702625468452) (lf 16040468655) (lf 16040468655)) (node (lf 136354006220952) (lf 7969741127546529169444) (lf 136354006220952) (lf 136354006220952)) (lf 3309873)) (node (node (lf 98966248267922) (lf 1080958476085723180) (lf 98966248267922) (lf 98966248267922)) (node (lf 8120623157) (lf 7674737322161552801800) (lf 8120623157) (lf 8120623157)) (node (lf 1974501) (lf 8781541999571487998020) (lf 1974501) (lf 1974501)) (lf 3359079)) (node (node (lf 4228112411) (lf 8855464076158700388406) (lf 4228112411) (lf 4228112411)) (node (lf 11953940561512599404548) (lf 8781623037976501747732) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16174948529) (lf 1105996))) (node (node (node (lf 7158066364012550996100) (lf 11543085084) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751766537) (lf 1080990361923141708) (lf 2751766537) (lf 2751766537)) (node (lf 14430134467) (lf 8781415875692177211418) (lf 14430134467) (lf 14430134467)) (lf 3260681)) (node (node (lf 1695903) (lf 5637767208) (lf 1695903) (lf 1695903)) (node (lf 131953275027628) (lf 1071978764957499486) (lf 131953275027628) (lf 131953275027628)) (node (lf 17114587351) (lf 7969849215037097885734) (lf 17114587351) (lf 17114587351)) (lf 3178821)) (node (node (lf 6715326495144419672198) (lf 8855256909476329340980) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 94905178124558541550665754) (lf 7674539165976971395084) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1071985919098699946) (lf 8781587038866296668234) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3391859)) (node (node (lf 53328528793629) (lf 963872580610719802) (lf 53328528793629) (lf 53328528793629)) (node (lf 1630405) (lf 7674566193072293806102) (lf 1630405) (lf 1630405)) (lf 2023635) (lf 15435874315))) (node (node (node (lf 73735) (lf 15435874332) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 8855473100950141190230) (lf 1417261) (lf 1417261)) (node (lf 48934106488855) (lf 8191327230915257237530) (lf 48934106488855) (lf 48934106488855)) (lf 3227927)) (node (node (lf 11879456909) (lf 136347495694376) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 7674521149379438624776) (lf 12550824099) (lf 12550824099)) (node (lf 15772459235) (lf 8781532978078582079530) (lf 15772459235) (lf 15772459235)) (lf 3440973)) (node (node (lf 2214797321) (lf 1116991671688134708) (lf 2214797321) (lf 2214797321)) (node (lf 69823216705583) (lf 7305703363693911605260) (lf 69823216705583) (lf 69823216705583)) (lf 69826572574799) (lf 3473789)) (node (node (lf 11208532131) (lf 16643981388) (lf 11208532131) (lf 11208532131)) (node (lf 1053955576127045770) (lf 6494019608349008805910) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 8523800663) (lf 1053959969877868630))) (node (node (node (lf 106507) (lf 1080962874132037672) (lf 106507) (lf 106507)) (node (lf 95119165653132) (lf 9150666049822886068324) (lf 95119165653132) (lf 95119165653132)) (node (lf 9076798001593970114710) (lf 7674728328156437577760) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3457315)) (node (node (lf 10403094675) (lf 8412553061706957799468) (lf 10403094675) (lf 10403094675)) (node (lf 3691307031) (lf 6494001586253917896712) (lf 3691307031) (lf 3691307031)) (node (lf 15369543845) (lf 7969930285327948841008) (lf 15369543845) (lf 15369543845)) (lf 3424599)) (node (node (lf 972865490711117960) (lf 136351656640566) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4765294659) (lf 7969669061156398088212) (lf 4765294659) (lf 4765294659)) (lf 140203773485263) (lf 1105960)) (node (node (lf 88255274414891845003001860) (lf 139652339056726) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6375989323) (lf 7969849206241004863510) (lf 6375989323) (lf 6375989323)) (lf 2039929) (lf 8855211858086892765208)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136349643374616) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 139654083887216) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12396716473473078771788) (lf 6125039693076896153626) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 1148553160883421374)) (node (node (lf 1187979) (lf 1116994970222805032) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 972874284790382640) (lf 12819226791) (lf 12819226791)) (node (lf 1663131) (lf 7969930278730879074340) (lf 1663131) (lf 1663131)) (lf 3178809)) (node (node (lf 47832447000599) (lf 1116987273641623596) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557105689) (lf 6124985642184786214924) (lf 3557105689) (lf 3557105689)) (node (lf 1925227) (lf 8781587035567761784900) (lf 1925227) (lf 1925227)) (lf 3359083)) (node (node (lf 6375858207) (lf 12482871354) (lf 6375858207) (lf 6375858207)) (node (lf 125357547602052) (lf 7010456384819777716246) (lf 125357547602052) (lf 125357547602052)) (lf 958515) (lf 688139))) (node (node (node (lf 1409392645) (lf 12080021532) (lf 1409392645) (lf 1409392645)) (node (lf 58827831877675) (lf 1080981565829988436) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933972369477) (lf 7969849208440028119066) (lf 48933972369477) (lf 48933972369477)) (lf 3244301)) (node (node (lf 1140957193) (lf 131948912148520) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 7674512142180183867400) (lf 1466419) (lf 1466419)) (node (lf 53332690018337) (lf 7969876236634862157862) (lf 53332690018337) (lf 53332690018337)) (lf 3162439)) (node (node (lf 7896026205551422750854) (lf 12080218164) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 104466155454634) (lf 7010483400919983849484) (lf 104466155454634) (lf 104466155454634)) (node (lf 7315742765) (lf 8781650092559614853200) (lf 7315742765) (lf 7315742765)) (lf 3375481)) (node (node (lf 10625473221738958618640) (lf 963872581281824826) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1630345) (lf 6125057705276382412822) (lf 1630345) (lf 1630345)) (lf 1728691) (lf 16107233392))) (node (node (node (lf 1122439) (lf 17046683676) (lf 1122439) (lf 1122439)) (node (lf 24741897609229) (lf 9150639020528540401750) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038389123694614) (lf 7674593220167616217120) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3408153)) (node (node (lf 14026940553) (lf 1080990361923141672) (lf 14026940553) (lf 14026940553)) (node (lf 4094074917) (lf 5903651732698609958920) (lf 4094074917) (lf 4094074917)) (node (lf 15504007363) (lf 7969930282029413957674) (lf 15504007363) (lf 15504007363)) (lf 3211601)) (node (node (lf 84628054144109948558278664) (lf 837769591886659638) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11732696719070564040734) (lf 8781541968785162420236) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 69826438291535) (lf 3383707)) (node (node (lf 11476983971) (lf 15301640276) (lf 11476983971) (lf 11476983971)) (node (lf 59928551710733) (lf 8781415873493153955862) (lf 59928551710733) (lf 59928551710733)) (lf 7986667575) (lf 819738698689347608))) (node (node (node (lf 1155211) (lf 100060658843688) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 9372063008604333998182) (lf 3288719399) (lf 3288719399)) (node (lf 48934106603545) (lf 7969885240535582031904) (lf 48934106603545) (lf 48934106603545)) (lf 3227943)) (node (node (lf 12013723795) (lf 11543412780) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841255) (lf 7674593206973476683784) (lf 105015642841255) (lf 105015642841255)) (node (lf 65427854647335) (lf 7969876249829001691198) (lf 65427854647335) (lf 65427854647335)) (lf 3318163)) (node (node (lf 837756402512576650) (lf 100062001201206) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13624713411) (lf 7010456383720266088468) (lf 13624713411) (lf 13624713411)) (lf 8855513644349823500462) (lf 11543085067)) (node (node (lf 99517413499013) (lf 16107044960) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449862223) (lf 7453367393773962166294) (lf 7449862223) (lf 7449862223)) (lf 16712122584) (lf 8486313005409049673752)))) (node (node (node (node (lf 1597573) (lf 1035911484024717336) (lf 1597573) (lf 1597573)) (node (lf 26940786663461) (lf 1053959967663112268) (lf 26940786663461) (lf 26940786663461)) (node (lf 16174948559) (lf 7674566195271317061658) (lf 16174948559) (lf 16174948559)) (lf 3318163)) (node (node (lf 1695889) (lf 14362001448) (lf 1695889) (lf 1695889)) (node (lf 62125695672361) (lf 936857581996605510) (lf 62125695672361) (lf 62125695672361)) (node (lf 14161633435) (lf 7010555472807673069606) (lf 14161633435) (lf 14161633435)) (lf 3391803)) (node (node (lf 84023517546408279848181766) (lf 8855464070661142249516) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1405189058061565976) (lf 7674521151578461880332) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 109412288176133265261412394) (lf 8781560015069509140550) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3285391)) (node (node (lf 14966595743) (lf 125356808634426) (lf 14966595743) (lf 14966595743)) (node (lf 12027736550504384708614) (lf 8781343815899115896854) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1007715) (lf 786439))) (node (node (node (lf 10000343173) (lf 12482723868) (lf 10000343173) (lf 10000343173)) (node (lf 102815948431523) (lf 1117019159478976596) (lf 102815948431523) (lf 102815948431523)) (node (lf 12544308436063486623764) (lf 7453376403172240179226) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3211535)) (node (node (lf 2214731785) (lf 126450682986536) (lf 2214731785) (lf 2214731785)) (node (lf 3959840787) (lf 6051207670890045292552) (lf 3959840787) (lf 3959840787)) (node (lf 1585320401457315872) (lf 7969930279830390702118) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3293511)) (node (node (lf 18143619768329) (lf 125356405981236) (lf 18143619768329) (lf 18143619768329)) (node (lf 4094124085) (lf 7969714092754625363980) (lf 4094124085) (lf 4094124085)) (lf 7315693645) (lf 3473785)) (node (node (lf 10805821592) (lf 9371999934020294885434) (lf 10805821592) (lf 10805821592)) (node (lf 1777873) (lf 7010510428015306260502) (lf 1777873) (lf 1777873)) (lf 958549) (lf 16644104312))) (node (node (node (lf 1122313) (lf 11543085096) (lf 1122313) (lf 1122313)) (node (lf 90673421238057828838834188) (lf 9372062999808240975958) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 122609976533143) (lf 7305703374689027883040) (lf 122609976533143) (lf 122609976533143)) (lf 3473693)) (node (node (lf 7674638256168252833928) (lf 1144042956669141032) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12148162724) (lf 7674566185375712411656) (lf 12148162724) (lf 12148162724)) (node (lf 8634112179769926238370) (lf 7674701315354766327856) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3375445)) (node (node (lf 88520954929289) (lf 12214435894) (lf 88520954929289) (lf 88520954929289)) (node (lf 140200551833775) (lf 8781623033578455236620) (lf 140200551833775) (lf 140200551833775)) (lf 132507192090831) (lf 3506559)) (node (node (lf 15235113123) (lf 16643981396) (lf 15235113123) (lf 15235113123)) (node (lf 12249124496039062568972) (lf 7674638250666331865110) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 16712130743) (lf 1053925882802274328))) (node (node (node (lf 42333143932933) (lf 1035927976698888232) (lf 42333143932933) (lf 42333143932933)) (node (lf 4228243499) (lf 972852294557827080) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769429) (lf 8781559994178788212768) (lf 66526963769429) (lf 66526963769429)) (lf 3244331)) (node (node (lf 29139004497941) (lf 126455380754476) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968320663) (lf 7969759126551875895304) (lf 135801968320663) (lf 135801968320663)) (node (lf 16040911015) (lf 8191246185913173721150) (lf 16040911015) (lf 16040911015)) (lf 3490145)) (node (node (lf 18143888187405) (lf 100062001266742) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 7010510426915794632724) (lf 14161600707) (lf 14161600707)) (lf 1974385) (lf 837769590141796363)) (node (node (lf 810742502000967812) (lf 128658162139236) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 16040730831) (lf 7674737329858134196246) (lf 16040730831) (lf 16040730831)) (lf 892989) (lf 819738701508034584))))) (node (node (node (node (node (lf 548869) (lf 10201169944) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 131956831289446) (lf 1368103) (lf 1368103)) (node (lf 16040845519) (lf 7969930271034297679894) (lf 16040845519) (lf 16040845519)) (lf 14093884496544902529086)) (node (node (lf 79174300680324) (lf 102259682132008) (lf 79174300680324) (lf 79174300680324)) (node (lf 11879702699) (lf 936833392740794394) (lf 11879702699) (lf 11879702699)) (node (lf 14564384921) (lf 8781650066171335786528) (lf 14564384921) (lf 14564384921)) (lf 3522861)) (node (node (lf 99516071190661) (lf 94563637755948) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989974220062870) (lf 7969786148149640167432) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1974503) (lf 8191327250706466537534) (lf 1974503) (lf 1974503)) (lf 3424613)) (node (node (lf 4228128799) (lf 9150548930943806783542) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 8781541973183208931348) (lf 1613893) (lf 1613893)) (lf 1657386792661942320) (lf 1144014369366392843))) (node (node (node (lf 1335443) (lf 5637472284) (lf 1335443) (lf 1335443)) (node (lf 2751782921) (lf 1080989262411497548) (lf 2751782921) (lf 2751782921)) (node (lf 5704933395) (lf 7674611231267590848538) (lf 5704933395) (lf 5704933395)) (lf 3178761)) (node (node (lf 1433735) (lf 16107044904) (lf 1433735) (lf 1433735)) (node (lf 132503030849709) (lf 999913474338046032) (lf 132503030849709) (lf 132503030849709)) (node (lf 69825498701903) (lf 8781442903887011250214) (lf 69825498701903) (lf 69825498701903)) (lf 3309887)) (node (node (lf 118208171548823) (lf 100067638165556) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638576115739) (lf 7010456379322219577356) (lf 34638576115739) (lf 34638576115739)) (node (lf 130857656139946) (lf 8781650087062056714310) (lf 130857656139946) (lf 130857656139946)) (lf 3482023)) (node (node (lf 14966579351) (lf 139650460008506) (lf 14966579351) (lf 14966579351)) (node (lf 15503909063) (lf 7231844335302459260950) (lf 15503909063) (lf 15503909063)) (lf 679987) (lf 15301640203))) (node (node (node (lf 11074183301) (lf 688156) (lf 11074183301) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 1080981565830070358) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48934106587207) (lf 7969930273233320935450) (lf 48934106587207) (lf 48934106587207)) (lf 3424531)) (node (node (lf 5436219409) (lf 1035945568885194792) (lf 5436219409) (lf 5436219409)) (node (lf 12550856883) (lf 7231799291609604079624) (lf 12550856883) (lf 12550856883)) (node (lf 7181475939) (lf 7969849217236121141290) (lf 7181475939) (lf 7181475939)) (lf 3342667)) (node (node (lf 2214797333) (lf 139650057355316) (lf 2214797333) (lf 2214797333)) (node (lf 4094009373) (lf 7305676342096147333132) (lf 4094009373) (lf 4094009373)) (lf 69826572574827) (lf 3391869)) (node (node (lf 2886000675) (lf 15435874380) (lf 2886000675) (lf 2886000675)) (node (lf 99740291179273090748661770) (lf 7969741119849947774998) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8121147479) (lf 17046790270))) (node (node (node (lf 10268844169) (lf 12080021544) (lf 10268844169) (lf 10268844169)) (node (lf 792728653582860428) (lf 1144042956669141088) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9076798002144061571222) (lf 7969849211738563002400) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3277089)) (node (node (lf 5570224147) (lf 819749695282135084) (lf 5570224147) (lf 5570224147)) (node (lf 3691405335) (lf 7674584199774221926408) (lf 3691405335) (lf 3691405335)) (node (lf 13134604257418382180388) (lf 7969885249331675054128) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3539285)) (node (node (lf 972865490711134356) (lf 126456051843126) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1144019321196232862) (lf 7231799298206673846292) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 140203773485287) (lf 1138716)) (node (node (lf 55528894308389) (lf 128657222615126) (lf 55528894308389) (lf 55528894308389)) (node (lf 6376005711) (lf 7305766419586253045782) (lf 6376005711) (lf 6376005711)) (lf 16577781943) (lf 774702704428941336)))) (node (node (node (node (lf 286739) (lf 125354526933016) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 136355146301546) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62128917192781) (lf 8781623039076013375510) (lf 62128917192781) (lf 62128917192781)) (lf 140204243271902)) (node (node (lf 385055) (lf 1026922976333217832) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 792724801734443046) (lf 11745452199) (lf 11745452199)) (node (lf 1827019) (lf 7969759141945038684196) (lf 1827019) (lf 1827019)) (lf 3424565)) (node (node (lf 98966046916740) (lf 1116987273641558060) (lf 98966046916740) (lf 98966046916740)) (node (lf 3691323417) (lf 8191291192222633558024) (lf 3691323417) (lf 3691323417)) (node (lf 2040037) (lf 7969903274725300846660) (lf 2040037) (lf 2040037)) (lf 3408231)) (node (node (lf 6375596059) (lf 9150611981338590085174) (lf 6375596059) (lf 6375596059)) (node (lf 11953940565910645915652) (lf 5903651740395191353366) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 132507124760752) (lf 622603))) (node (node (node (lf 872488965) (lf 1026915279751708700) (lf 872488965) (lf 872488965)) (node (lf 3288670217) (lf 1080992560946430028) (lf 3288670217) (lf 3288670217)) (node (lf 14430134419) (lf 7305703371390492999706) (lf 14430134419) (lf 14430134419)) (lf 3293449)) (node (node (lf 1695919) (lf 117653516156968) (lf 1695919) (lf 1695919)) (node (lf 1080961229026328720) (lf 5534689829625983565832) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 17114587343) (lf 8191210143922015158310) (lf 17114587343) (lf 17114587343)) (lf 3195205)) (node (node (lf 7895918115861830975622) (lf 9150404814656219037748) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94905178115550791936065562) (lf 8781343810401557757964) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 7584194667) (lf 8781623067663315697738) (lf 7584194667) (lf 7584194667)) (lf 3473779)) (node (node (lf 53328528793625) (lf 102261024522298) (lf 53328528793625) (lf 53328528793625)) (node (lf 1712327) (lf 7969714098252183502870) (lf 1712327) (lf 1712327)) (lf 2023603) (lf 15436177510))) (node (node (node (lf 188423) (lf 15704342556) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 9150621006130030886998) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232641372183) (lf 8781623041275036631066) (lf 52232641372183) (lf 52232641372183)) (lf 3277079)) (node (node (lf 14026940557) (lf 1080989262411497512) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 7969669054559328321544) (lf 12550824083) (lf 12550824083)) (node (lf 15369789635) (lf 7674737340853250474026) (lf 15369789635) (lf 15369789635)) (lf 3457357)) (node (node (lf 48930482233353) (lf 8855473082258443518004) (lf 48930482233353) (lf 48930482233353)) (node (lf 69823216705567) (lf 7969786150348663422988) (lf 69823216705567) (lf 69823216705567)) (lf 69826572574767) (lf 3506557)) (node (node (lf 11476967587) (lf 17046683724) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 7010528442413815775254) (lf 44535388921925) (lf 44535388921925)) (lf 8523800631) (lf 1144042957541720170))) (node (node (node (lf 221195) (lf 1144013269854748712) (lf 221195) (lf 221195)) (node (lf 96768634421388) (lf 8855491124144743727206) (lf 96768634421388) (lf 96768634421388)) (node (lf 1777753) (lf 7969876233336327274528) (lf 1777753) (lf 1777753)) (lf 3195173)) (node (node (lf 12013707411) (lf 8633913990591875072044) (lf 12013707411) (lf 12013707411)) (node (lf 7986405415) (lf 7010510420318724866056) (lf 7986405415) (lf 7986405415)) (node (lf 125909249589412) (lf 8781587024572645507120) (lf 125909249589412) (lf 125909249589412)) (lf 3490135)) (node (node (lf 1269787) (lf 139650191573046) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 8781325800401094754324) (lf 5033730115) (lf 5033730115)) (lf 140203773485231) (lf 327691)) (node (node (lf 99517413499043) (lf 15301640288) (lf 99517413499043) (lf 99517413499043)) (node (lf 7449731147) (lf 8191210135125922136086) (lf 7449731147) (lf 7449731147)) (lf 8121147481) (lf 9150359763266782461976)))) (node (node (node (node (lf 1106053) (lf 139648178307096) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 139654620758136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12396644407632502292496) (lf 6493974574551758274586) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3187075)) (node (node (lf 1187975) (lf 1144016568389681192) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 999895882152001584) (lf 16040452263) (lf 16040452263)) (node (lf 14967005387) (lf 8781623046772594769956) (lf 14967005387) (lf 14967005387)) (lf 3227961)) (node (node (lf 84022336846697872777953286) (lf 8486466138791496826924) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8120606761) (lf 7010429357724455305228) (lf 8120606761) (lf 8120606761)) (node (lf 61030076604459) (lf 8781623064364780814404) (lf 61030076604459) (lf 61030076604459)) (lf 3391851)) (node (node (lf 10805829787) (lf 12482936890) (lf 10805829787) (lf 10805829787)) (node (lf 56630687883331) (lf 7231817313704694988822) (lf 56630687883331) (lf 56630687883331)) (lf 1007735) (lf 1138772))) (node (node (node (lf 4630618117) (lf 1035926877187244060) (lf 4630618117) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 131948912312404) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 46734814781461) (lf 7305793443383040573466) (lf 46734814781461) (lf 46734814781461)) (lf 3260685)) (node (node (lf 2214731789) (lf 136347495530536) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 7969660047360073564168) (lf 3959857203) (lf 3959857203)) (node (lf 53332689952801) (lf 7674737338654227218470) (lf 53332689952801) (lf 53332689952801)) (lf 3211591)) (node (node (lf 1253401) (lf 12080283700) (lf 1253401) (lf 1253401)) (node (lf 104466155454618) (lf 7231844329804901122060) (lf 104466155454618) (lf 104466155454618)) (node (lf 7584194661) (lf 8781650096957661364312) (lf 7584194661) (lf 7584194661)) (lf 3408249)) (node (node (lf 87046200935750735069642768) (lf 1026922976333529146) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1712325) (lf 7010501420816051503126) (lf 1712325) (lf 1712325)) (lf 135255098540210) (lf 16107044875))) (node (node (node (lf 1237127) (lf 126450682986524) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 9371999949413457674326) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610110881991) (lf 7969741125347505913888) (lf 122610110881991) (lf 122610110881991)) (lf 3522841)) (node (node (lf 11879587985) (lf 1144040757645852712) (lf 11879587985) (lf 11879587985)) (node (lf 3557072917) (lf 7969687068957837836296) (lf 3557072917) (lf 3557072917)) (node (lf 15504007331) (lf 8781623050071129653290) (lf 15504007331) (lf 15504007331)) (lf 3244369)) (node (node (lf 88520954929301) (lf 837769592691966006) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015911309471) (lf 7969930265536739541004) (lf 105015911309471) (lf 105015911309471)) (lf 69826438291503) (lf 3408255)) (node (node (lf 12013854883) (lf 15435874388) (lf 12013854883) (lf 12013854883)) (node (lf 44535388872717) (lf 7010555464011580047382) (lf 44535388872717) (lf 44535388872717)) (lf 17114800375) (lf 10200875032))) (node (node (node (lf 1269899) (lf 100061195714600) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 9150666053121420951658) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769431) (lf 8781541979780278698016) (lf 66526963769431) (lf 66526963769431)) (lf 3309863)) (node (node (lf 14161207443) (lf 117659287601196) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 7969741112153366380552) (lf 100617327796375) (lf 100617327796375)) (node (lf 13208400242012121219142) (lf 8781532989073698357310) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408225)) (node (node (lf 18143888236565) (lf 1026920777310109750) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161584323) (lf 6051252713483388846100) (lf 14161584323) (lf 14161584323)) (lf 9372026984762365821102) (lf 12080701492)) (node (node (lf 125906229502117) (lf 16643981408) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027448523) (lf 7674728322658879438870) (lf 14027448523) (lf 14027448523)) (lf 1040507) (lf 100065759117336)))) (node (node (node (node (lf 1335431) (lf 1080947480969510936) (lf 1335431) (lf 1335431)) (node (lf 2751782949) (lf 1080981565829988428) (lf 2751782949) (lf 2751782949)) (node (lf 16174948497) (lf 8191075029336124031002) (lf 16174948497) (lf 16174948497)) (lf 3449251)) (node (node (lf 1302667) (lf 786472) (lf 1302667) (lf 1302667)) (node (lf 62125695639569) (lf 999907976779907142) (lf 62125695639569) (lf 62125695639569)) (node (lf 122059885199514) (lf 7231916401692590342182) (lf 122059885199514) (lf 122059885199514)) (lf 3506491)) (node (node (lf 84023517546408279781031942) (lf 9150611975841031946284) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11511308763640348606488) (lf 8781325796003048243212) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 109412288167125515646877738) (lf 7969930297422576746566) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3375473)) (node (node (lf 10671579287) (lf 126456320278586) (lf 10671579287) (lf 10671579287)) (node (lf 12027736550504854511622) (lf 6125039690877872898070) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1007699) (lf 1106016))) (node (node (node (lf 11074084997) (lf 1026922976333217820) (lf 11074084997) (lf 11074084997)) (node (lf 129204227498147) (lf 1144040757645852756) (lf 129204227498147) (lf 129204227498147)) (node (lf 12544308434414017740820) (lf 7674737332057157451802) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3244303)) (node (node (lf 3288473609) (lf 131948912214056) (lf 3288473609) (lf 3288473609)) (node (lf 12282405043) (lf 6124994647185017716744) (lf 12282405043) (lf 12282405043)) (node (lf 1585320401457250336) (lf 8191327237512327004198) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3342663)) (node (node (lf 2214797335) (lf 126455917625396) (lf 2214797335) (lf 2214797335)) (node (lf 4094124077) (lf 8781370831999322030092) (lf 4094124077) (lf 4094124077)) (lf 7315693613) (lf 3506553)) (node (node (lf 10805821584) (lf 9372062984415078187066) (lf 10805821584) (lf 10805821584)) (node (lf 1712265) (lf 7231871356900223533078) (lf 1712265) (lf 1712265)) (lf 958517) (lf 16643981323))) (node (node (node (lf 79790579942186610048679940) (lf 94563100622888) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90673421238059478307602444) (lf 1117018059967332448) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 135804653068439) (lf 7969786161343779700768) (lf 135804653068439) (lf 135804653068439)) (lf 3490077)) (node (node (lf 1204243) (lf 1144046255204073512) (lf 1204243) (lf 1204243)) (node (lf 12148162708) (lf 7969714090555602108424) (lf 12148162708) (lf 12148162708)) (node (lf 1876069) (lf 7969849220534656024624) (lf 1876069) (lf 1876069)) (lf 3391829)) (node (node (lf 88520954912905) (lf 12214501430) (lf 88520954912905) (lf 88520954912905)) (node (lf 140200551833759) (lf 5903633724897170210836) (lf 140200551833759) (lf 140200551833759)) (lf 132507192090799) (lf 3539327)) (node (node (lf 8338730055520019054755) (lf 17046683732) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124497688531337228) (lf 7969786155846221561878) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 17114783975) (lf 1080947480969150488))) (node (node (node (lf 42334217805837) (lf 1053942375476805672) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468971) (lf 999873891919446024) (lf 7449468971) (lf 7449468971)) (node (lf 53332287332377) (lf 7969930276531855818784) (lf 53332287332377) (lf 53332287332377)) (lf 3260715)) (node (node (lf 46731190542357) (lf 128654404042796) (lf 46731190542357) (lf 46731190542357)) (node (lf 855784546461073558) (lf 7010555456314998652936) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16577781927) (lf 8781541996272953114686) (lf 16577781927) (lf 16577781927)) (lf 3514795)) (node (node (lf 10478020867438799962124) (lf 1035927976699134006) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 15235342531) (lf 7010555462912068419604) (lf 15235342531) (lf 15235342531)) (lf 62129856946257) (lf 12214255623)) (node (node (lf 1026919682631049378) (lf 131956697071716) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13893198023) (lf 7969885235038023893014) (lf 13893198023) (lf 13893198023)) (lf 1711434936395595836) (lf 8486322012608304431128))))) (node (node (node (node (node (lf 155659) (lf 10201235480) (lf 155659) (lf 155659)) (node (lf 56627600613411) (lf 136354877866086) (lf 56627600613411) (lf 56627600613411)) (node (lf 8781650092566125297862) (lf 8191291199919214952470) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 14093884496544902398014)) (node (node (lf 94567463469188) (lf 102260219002920) (lf 94567463469188) (lf 94567463469188)) (node (lf 11879702695) (lf 936836691275677728) (lf 11879702695) (lf 11879702695)) (node (lf 136903762043033) (lf 6494001601647080685604) (lf 136903762043033) (lf 136903762043033)) (lf 3178801)) (node (node (lf 810731505810817156) (lf 1026915279751970860) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3691421737) (lf 8781442887394336833544) (lf 3691421737) (lf 3691421737)) (node (lf 2040039) (lf 8781623061066245931070) (lf 2040039) (lf 2040039)) (lf 3457381)) (node (node (lf 6375612447) (lf 1026920777310273590) (lf 6375612447) (lf 6375612447)) (node (lf 55531042086981) (lf 7969930269934786052116) (lf 55531042086981) (lf 55531042086981)) (lf 1657386792527724592) (lf 12482723851))) (node (node (node (lf 1597587) (lf 117653515862044) (lf 1597587) (lf 1597587)) (node (lf 3288670245) (lf 1117018059967332428) (lf 3288670245) (lf 3288670245)) (node (lf 5839151123) (lf 7969759136447480545306) (lf 5839151123) (lf 5839151123)) (lf 3211529)) (node (node (lf 1695879) (lf 16643981352) (lf 1695879) (lf 1695879)) (node (lf 132503030833297) (lf 1071971068376105040) (lf 132503030833297) (lf 132503030833297)) (node (lf 12913153249393488019486) (lf 7231979452087373643814) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3350935)) (node (node (lf 118209782161559) (lf 8412535051706494795828) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638576050203) (lf 7305604284502109274124) (lf 34638576050203) (lf 34638576050203)) (node (lf 130857655943338) (lf 7969930299621600002122) (lf 130857655943338) (lf 130857655943338)) (lf 3506545)) (node (node (lf 14966841503) (lf 102260219150394) (lf 14966841503) (lf 14966841503)) (node (lf 127008023044291) (lf 7305631311597431685142) (lf 127008023044291) (lf 127008023044291)) (lf 111830139851395718072385586) (lf 15301959780))) (node (node (node (lf 13221666949) (lf 14362001436) (lf 13221666949) (lf 13221666949)) (node (lf 8633913991695816810634) (lf 8634103164865969160278) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 52232775721031) (lf 8191291202118238208026) (lf 52232775721031) (lf 52232775721031)) (lf 3162391)) (node (node (lf 9731940489) (lf 1117010363385823272) (lf 9731940489) (lf 9731940489)) (node (lf 12282388643) (lf 7305586267904576503816) (lf 12282388643) (lf 12282388643)) (node (lf 7181492323) (lf 8781505956480817807402) (lf 7181492323) (lf 7181492323)) (lf 3375437)) (node (node (lf 1677893641) (lf 1080962874132234292) (lf 1677893641) (lf 1677893641)) (node (lf 1564735) (lf 7453250294686092181516) (lf 1564735) (lf 1564735)) (lf 69826572574823) (lf 3416479)) (node (node (lf 3422904355) (lf 15704342604) (lf 3422904355) (lf 3422904355)) (node (lf 12175328513094792527882) (lf 8191102048734865047574) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 8121147447) (lf 136347495530507))) (node (node (node (lf 684626317392527492) (lf 98961147199528) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 96768634470564) (lf 1117024657037197408) (lf 96768634470564) (lf 96768634470564)) (node (lf 9076770979996205891734) (lf 8191210140623480274976) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293473)) (node (node (lf 82814444134824463330082835) (lf 9150404810258172526636) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228309031) (lf 7969732104954111623176) (lf 4228309031) (lf 4228309031)) (node (lf 15369789637) (lf 8191246178216592326704) (lf 15369789637) (lf 15369789637)) (lf 3359063)) (node (node (lf 972861642219094152) (lf 128655075131446) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1144019320927797406) (lf 7305586274501646270484) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 131407411994831) (lf 94567328481320)) (node (node (lf 55528894341157) (lf 131955757547606) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449747535) (lf 7453340372176197894166) (lf 7449747535) (lf 7449747535)) (lf 16577650871) (lf 7895981166252251250712)))) (node (node (node (node (lf 548883) (lf 126454038577176) (lf 548883) (lf 548883)) (node (lf 127005875298467) (lf 139653681234026) (lf 127005875298467) (lf 127005875298467)) (node (lf 62127843418129) (lf 8781650060673777647638) (lf 62127843418129) (lf 62127843418129)) (lf 140204243271870)) (node (node (lf 647215) (lf 1053944574500093992) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 882796794684669990) (lf 12819226795) (lf 12819226795)) (node (lf 1826971) (lf 7969786163542802956324) (lf 1826971) (lf 1826971)) (lf 3522869)) (node (node (lf 98966248267908) (lf 963864884029325356) (lf 98966248267908) (lf 98966248267908)) (node (lf 8120623145) (lf 8781623031379431981064) (lf 8120623145) (lf 8120623145)) (node (lf 2040049) (lf 7969930296323065118788) (lf 2040049) (lf 2040049)) (lf 3424615)) (node (node (lf 4228112407) (lf 8855473083357955145782) (lf 4228112407) (lf 4228112407)) (node (lf 15369543875) (lf 6125012669280108625942) (lf 15369543875) (lf 15369543875)) (lf 974965) (lf 1138764))) (node (node (node (lf 2483101701) (lf 1053936877918584860) (lf 2483101701) (lf 2483101701)) (node (lf 10920688686960707141640) (lf 1144042956669141068) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1728707) (lf 7674638252865355120666) (lf 1728707) (lf 1728707)) (lf 3178765)) (node (node (lf 7600842271574581133446) (lf 125351037075496) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 131953275027600) (lf 5903624711100845686792) (lf 131953275027600) (lf 131953275027600)) (node (lf 1144036915261587614) (lf 8781505954281794551846) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3227973)) (node (node (lf 7896026202252887867526) (lf 9371765743541136310324) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015911276699) (lf 6051252709085342334988) (lf 105015911276699) (lf 105015911276699)) (node (lf 7315742821) (lf 8191327260602071187536) (lf 7315742821) (lf 7315742821)) (lf 3506547)) (node (node (lf 53328528777241) (lf 1053944574500307002) (lf 53328528777241) (lf 53328528777241)) (node (lf 14027382921) (lf 8191075027137100775446) (lf 14027382921) (lf 14027382921)) (lf 1859795) (lf 15704342539))) (node (node (node (lf 319495) (lf 16107044892) (lf 319495) (lf 319495)) (node (lf 33538393350187) (lf 9371981935014948159574) (lf 33538393350187) (lf 33538393350187)) (node (lf 103367511432038939215151174) (lf 7969732118148251156512) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293463)) (node (node (lf 10805715081) (lf 1117018059967332392) (lf 10805715081) (lf 10805715081)) (node (lf 1482805) (lf 8191029983444245594120) (lf 1482805) (lf 1482805)) (node (lf 15369789603) (lf 7969885246033140170794) (lf 15369789603) (lf 15369789603)) (lf 3490125)) (node (node (lf 5972959257) (lf 102266795671606) (lf 5972959257) (lf 5972959257)) (node (lf 69823216672815) (lf 7969849200743446724620) (lf 69823216672815) (lf 69823216672815)) (lf 69826438324327) (lf 3539325)) (node (node (lf 12013838499) (lf 14362001492) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921869) (lf 7305676347593705472022) (lf 44535388921869) (lf 44535388921869)) (lf 7986798679) (lf 10200776728))) (node (node (node (lf 352267) (lf 837769590141796392) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 9150639029324633423974) (lf 1433647) (lf 1433647)) (node (lf 53332287348821) (lf 8781532972581023940640) (lf 53332287348821) (lf 53332287348821)) (lf 3309861)) (node (node (lf 14161191059) (lf 9150422824656682041388) (lf 14161191059) (lf 14161191059)) (node (lf 7986405399) (lf 7231871349203642138632) (lf 7986405399) (lf 7986405399)) (node (lf 1892455) (lf 8191327243009885143088) (lf 1892455) (lf 1892455)) (lf 3277151)) (node (node (lf 12550660251) (lf 100061195894838) (lf 12550660251) (lf 12550660251)) (node (lf 5033746499) (lf 6051225691885624573972) (lf 5033746499) (lf 5033746499)) (lf 9372026984762366017742) (lf 1138728)) (node (node (lf 125905692565667) (lf 15435874400) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989319) (lf 8781505945485701529622) (lf 6375989319) (lf 6375989319)) (lf 1693419988264583256) (lf 9371720692151699734552)))) (node (node (node (node (lf 1204357) (lf 1053925882802569240) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 131948912214092) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12396716465226540220432) (lf 7010483408616565243930) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3195139)) (node (node (lf 1302673) (lf 622632) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 1071953476190060592) (lf 16040583343) (lf 16040583343)) (node (lf 14967005339) (lf 6494019617145101828134) (lf 14967005339) (lf 14967005339)) (lf 3277113)) (node (node (lf 84023517438318590189256710) (lf 8855401020266358947884) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8120606745) (lf 7231799293808627335180) (lf 8120606745) (lf 8120606745)) (node (lf 109412288176133265261609034) (lf 7674755370644922777670) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3441003)) (node (node (lf 10805829783) (lf 117660227125306) (lf 10805829783) (lf 10805829783)) (node (lf 12027664488512300269574) (lf 7305604289999667413014) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 974947) (lf 14362402902))) (node (node (node (lf 4630683653) (lf 12214255644) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 1053967664244621396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933972254741) (lf 7674728324857902694426) (lf 48933972254741) (lf 48933972254741)) (lf 3293453)) (node (node (lf 3288473613) (lf 117653516222504) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 5682272789415183171592) (lf 3959873587) (lf 3959873587)) (node (lf 53332287299617) (lf 7969885243834116915238) (lf 53332287299617) (lf 53332287299617)) (lf 3227975)) (node (node (lf 18143619768341) (lf 117659824472116) (lf 18143619768341) (lf 18143619768341)) (node (lf 102816283967642) (lf 7453205258689818394636) (lf 102816283967642) (lf 102816283967642)) (lf 7584194637) (lf 3424633)) (node (node (lf 10625756950164884619280) (lf 8634103149472806371386) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1777861) (lf 6272640665065582018582) (lf 1777861) (lf 1777861)) (lf 991349) (lf 16107266160))) (node (node (node (lf 1368199) (lf 1117024657037197340) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 9150666042126304673878) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122610110881943) (lf 7674611234566125731872) (lf 122610110881943) (lf 122610110881943)) (lf 3375389)) (node (node (lf 14027071633) (lf 1080992560946429992) (lf 14027071633) (lf 14027071633)) (node (lf 93091568025196665124454420) (lf 8191047997842755108872) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15772442819) (lf 7231979457584931782704) (lf 15772442819) (lf 15772442819)) (lf 3293521)) (node (node (lf 84122774184073) (lf 8412553067204515938358) (lf 84122774184073) (lf 84122774184073)) (node (lf 140200551866551) (lf 8191291194421656813580) (lf 140200551866551) (lf 140200551866551)) (lf 132507192090855) (lf 3441023)) (node (node (lf 15235080355) (lf 15704342612) (lf 15235080355) (lf 15235080355)) (node (lf 12249124497688531386436) (lf 7231916392896497319958) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 16712130791) (lf 1026904284635398168))) (node (node (node (lf 1400971) (lf 963870381587218472) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 9372063010803357253738) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348761) (lf 7674755349754201849888) (lf 53332287348761) (lf 53332287348761)) (lf 3457321)) (node (node (lf 12013756563) (lf 11543511084) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 8781397851398063046664) (lf 105015642742935) (lf 105015642742935)) (node (lf 13208400242012121219110) (lf 7674737351848366751806) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3440993)) (node (node (lf 18143888236557) (lf 1035927976699068470) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 6125039689778361270292) (lf 15235326147) (lf 15235326147)) (lf 9372026984762097385646) (lf 12080021515)) (node (node (lf 125905692565637) (lf 17046683744) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027448519) (lf 7969876227838769135638) (lf 14027448519) (lf 14027448519)) (lf 1007723) (lf 819738700165857304)))) (node (node (node (node (lf 1204363) (lf 8855464059666025971736) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 1117010363385823308) (lf 22542605918217) (lf 22542605918217)) (node (lf 131955422773392) (lf 8781370839695903424538) (lf 131955422773392) (lf 131955422773392)) (lf 3482023)) (node (node (lf 1433739) (lf 15301640232) (lf 1433739) (lf 1433739)) (node (lf 11215841098488869093392) (lf 936859781019861066) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1826911) (lf 7453277330577507614758) (lf 1826911) (lf 1826911)) (lf 3522875)) (node (node (lf 100615582834835) (lf 8855491092258906521644) (lf 100615582834835) (lf 100615582834835)) (node (lf 1531963) (lf 6051225687487578062860) (lf 1531963) (lf 1531963)) (node (lf 131407411962027) (lf 8191291226307494019142) (lf 131407411962027) (lf 131407411962027)) (lf 3408241)) (node (node (lf 12819095707) (lf 128655343566906) (lf 12819095707) (lf 12819095707)) (node (lf 13893165251) (lf 6272613643467817746454) (lf 13893165251) (lf 13893165251)) (lf 1007667) (lf 786443))) (node (node (node (lf 10000375941) (lf 1053944574500093980) (lf 10000375941) (lf 10000375941)) (node (lf 129205167038635) (lf 1117021358502264916) (lf 129205167038635) (lf 129205167038635)) (node (lf 12544308436063486509076) (lf 8191246166121964421146) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3260687)) (node (node (lf 5435957257) (lf 136347495596072) (lf 5435957257) (lf 5435957257)) (node (lf 12550840499) (lf 6272568599774962565128) (lf 12550840499) (lf 12550840499)) (node (lf 1585320401054597152) (lf 8781623047872106397734) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3162443)) (node (node (lf 48930482233367) (lf 128654940913716) (lf 48930482233367) (lf 48930482233367)) (node (lf 4094124061) (lf 7969732107153134878732) (lf 4094124061) (lf 4094124061)) (lf 7315497005) (lf 3187075)) (node (node (lf 88521290481808) (lf 688204) (lf 88521290481808) (lf 88521290481808)) (node (lf 1777801) (lf 7305658333195195957270) (lf 1777801) (lf 1777801)) (lf 2023543) (lf 16644137080))) (node (node (node (lf 9739988966106397196292) (lf 94564442800168) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390292645) (lf 1117019159478976608) (lf 97318390292645) (lf 97318390292645)) (node (lf 135804116066455) (lf 8191147090228696973344) (lf 135804116066455) (lf 135804116066455)) (lf 3522845)) (node (node (lf 1543675923) (lf 1144050653250650152) (lf 1543675923) (lf 1543675923)) (node (lf 99517749035156) (lf 8191075019440519381000) (lf 99517749035156) (lf 99517749035156)) (node (lf 13134604257418382426180) (lf 7969876242132420296752) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3424597)) (node (node (lf 119307817394325) (lf 117659958689846) (lf 119307817394325) (lf 119307817394325)) (node (lf 860289795624386718) (lf 6124994653782087483412) (lf 860289795624386718) (lf 860289795624386718)) (lf 140203907735783) (lf 10201653272)) (node (node (lf 1351717) (lf 14362083414) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 8191147084731138834454) (lf 1695823) (lf 1695823)) (lf 17114783959) (lf 1116976278524985368))) (node (node (node (lf 80999653353768227677749252) (lf 1116992771199516712) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 792710508485935116) (lf 4228243495) (lf 4228243495)) (node (lf 66526426865689) (lf 8191291205416773091360) (lf 66526426865689) (lf 66526426865689)) (lf 3309867)) (node (node (lf 46732801155093) (lf 131952938975276) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989974220161190) (lf 7231916385199915925512) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076870067985174806694) (lf 7969903271426765963326) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539297)) (node (node (lf 10478020865789331144716) (lf 1116992771199762486) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14161633475) (lf 7969786154746709934100) (lf 14161633475) (lf 14161633475)) (lf 62129856716849) (lf 12214919222)) (node (node (lf 1026915284114751620) (lf 136354743648356) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966972619) (lf 8191246163922941165590) (lf 14966972619) (lf 14966972619)) (lf 2089087) (lf 8855256894083166552088))))))
set_option maxRecDepth 524288 in
private def p20622 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x47208bc04d022d046602681188237013408d4115809a04521ebc40d07ad0b5e2de82d6887f16ec21f443d8b7610f221dc5bb08750f1e03883c68c0717d430143298bf20ca2196c5f9065910e62dd84388c0b17d430244df8b72137a270c5b909c1019e02a806681cf1ce4073470f8e721c3a375c7390dd51a4639c86908e0b1ce438246fd8e8e1cba364c7470d911a5639886948d7f1cfc39546a98e7e1afa34fc6a90d3d1a3e354868e8d0b1aa4342465f8d52197a32ac6a90ca91bee37e86fa8ddb1bf437646e38dfa1b8a367c6fd0d9d197637e865c83931c940e447118e4a1c62385c7250e211b3639286cc8e0f1c9438346198ea61862379c7530e251b663a9870a8d4f1a9c36c466f8de619ba377c71b0ddd1a5e38d86968ccb1c6c33246ad8e821ab2336c7410cd917f63a785fc8e871d342fe472f8e8a17f2396c7430bf91ca63a585fc8cd71d242fe45a78e5e169a322c72d0b4d186639485a6839319ac0e440e78c8a039a009c6190025377e193818b04f60d426c5c04f1b153676070804d1b39370e02b8dc28c0f17d43034db780a636da6b1c0771ac5021e03980868427015c10943cb80f20f2a10bc057042d085602b82148433015c10c424980ee0922121c0770485091603b8244848f01dc1234d4580ee3512095c055025504c602a813082670154099408580e60212041c073010504be02a812e825b0154096417380ea05ca6cac19700aa05546ca4ddd89ae00aa341c7250d051a2606481b88cf301540cb815b02550ea6344867880b301641d44ddb8c961a82352c6f30d492c061108b008003062417580009603089458046c58d4e1b12033c03b00cd3766175822110e1375e1df8164826f037c09b81149bab015c14a84fb0431374e0cb80ae9ba3072c0ff4dcf874a119a31fc0d1050e0aba048c63f0121373618789a28c37186c040406782ae019a6e5c28b1b9537162bf84169b4b1acc3124d939b8a06da6c5c2791b15237635a86c18e821b02153c2a7015d235e0488da5022d234e46988d70a9e237231cc0910c721cfc36884168c87190c0484d4b896a352a395c6390121018e02580628ceb024431c873f0c4a0182101c2030419193e3a3872b0b4d017e025805e8417012c018805e8003012c00086f30cea082c00680031b250006025862d0c9e00026ccc60106a51a8e38d86a28c7702446cc81b68c2f004c048863b0c2d19fe379867e8d5f1cc435746bd8d4e1af26e5c589055d186e30d80909a97024420c8d4b0c7137260e581fa9b8f025c15446338c5218ca6c1c0571b0508d603782348d371d1c34d4dc58c96198a31bc67f0de618da317c10113ad098e03980cb04c618ba6e1c287042537062fe87350e8e1d1233bc7250ced36ae04b80a31b5536fe2a084fe9b7b0e9423546218c421b8a6c1c2871b051cde39c87368c8319040484dbb8dda1bf43ad46dd8e8e1b72303c5cb0942181a195c2b706920caa6dcc0c91b0d36de067815b00cd185606386149b6b08dc048863b0cf119ce39886728c531cc431446998ea61a62318c7410c61351e2d385fd1a8e1ca26d9c7510c0d35e62db8d790ea317f46a387509b2328d438046718b4e3644380462f8082020a30dc6390e7e18ba30ac0730072020a002c6710cea185430d86250d76001231ec63d0121001600280609b6302441cc863d0d6f1cc435b4daf81c2368a000c05d000204526d0cda101211a263a086889b5b06641b24dab8076019a6d4cda50121368e6d180908c971cc43254da79426282c2a78a049b4b192c398863c9b4718fc32681149b431904150868b8c361a2a002c0050731361e0398d868c8f1cfc3234d89812236243124d9f851e0d926cec1890229366e02980669aff025c6bf46b38e7e1aca31dc7410c7536666c486609b2f0a4c1b24d9581d204aa6c9c11500ba191c39f86249b231d4c3944d8f8c3619d26c6c7550e2b1d1c38a42038cea024430d864083fb07f400c82029b1707141054d898e7e18e26c3c03f0105361602b82931b07072c1094d8180ae0a4c0e582148e47160c30fc61f0e4535fe04c8364948b17043028623948a17ba30ec01b005207ea1b1c7510eae188c30e871d0e1e160c11084f686c30d8c054836083af157c30741d583aa075c2da46218c421cf26bec1af097535ee09383029af317046aa4d6d857a0b7225ec5fd097a35b43a24d77839e00aa6bac4bb0b76108c37b86df087535ce02081fe9ae317343034d6f857e0b726b6c7470de935562fa86068d1b17f46aa868c8dbf1ce436f4d6b8baa183a6b4c0d505511b9e3a986e69acf1ce43464d658ba611dc08984509ac70a3c1214d618bea180c2c087510ea61c726afc4b90e6e1ce437b4d5d866a0cdc03b81cd051e09126adc6b90c9b1c6c3264d59857e0b6a053c0a1014e00aa272c5b909ca355e2fe87051aab1ce43a441cf839e07442da4d53804e0dd41bb810d05b216d20e0c0e9021106ee0e08097037535462ea85f29a9f0abc6a6c0a90379352e39f86d088d3040c0f6802a88c711a42d584629a9307e40f8802a9a8f1d4c3a14d4583a6090a6a1c7350e071d1c3814d4184ae34fe2fe86830e4a1d2a522c733146b1d4c3a84a33946628d42388a44946711d423d8a329a7b213c19f89a087af14dc1eb4d3b9a6e0c3c69cc95f08ea258269bc89b08ea22722f7c5b70bdd) (ReplayFast.packedGroup 6 0x422765c1cd03fd18ce26a802a8c471704311860280bb02cc319805c9d93052c05d805c9d8f03540dc457183460d9a2b7c56f015a15c2762c23f04cd38ce2618e510a8e38ca5b5c28704292ad655a814116d53b0e29d84de836705ec05a81b29d83064422681169cd739ac27a40078d721adc326863d000e045a75fc4c50a5e138275ec5af0b52119a75dc183182537c62e08602800700440018df09d7306a40b14eb78c4a1acc1cb4eb5884610e2759c5db1d5131a61b58c689d63086c10f8b049d5f176421484669d5b050c55c4eab827a2ab2557cab902722aba5aec14b028e05045ae475f89121d7a154c25f0551387e0fa8e1f05b53aa602b8055057a0c0a753c75f0ed60c4c3ba4def80ae37bc116822b190d37be02b805315d6089c570420d830a37ba002c00504193a962f0860e84e309dc05b863c80ff09c403f4381870216d2751c1550259116607a845902653a8602b8215004202ba2afc55f0bba183274fc5c30bdd3a762f385b49d37131426f4e998332391274bc5c10bdd3a5636787088473132c11c85248e731ce41eb45178a86131c28b4e938296054425f4e91871e0e440154e8f8086021a746c7050e413a2e039807703ea09aa744c51519493a1e5f782e717913a1607e8b2483af17740eb4d47898616e46a34e83891217ca740ce8116360f3458b4e81879e0f445fa4cad97da0bac656461786de185a73fc40d0e7d391e72384ba9cfb120c70d45a78b4e39ee37184389cf31b8c2d34e778a821812588cb7502ee2c4273ac5fd0cbe05fa599c4c509c12c96211847308751b962fc8e1c8d1f1a3c3724795805a01721e9c3d3003e027409581330eca1efa3c7c7290c3e16023c4c7230e511d962438e1a8ea31ca438384de87a70f4c3c487510f060d243e24751813a007c22b81328e4b1d44302445780f201d421484ab09390f4e3b2809d013e0d7c3c4801f026601e40398075067e10a424e849f08ae12ac3ca878f0f8a2d3c67f83d30e492c565928b1516f205e45994b25964a305a3d0cc3318ca05dc5a747958f4211ec3ca46218c4210ea739c61f0e5137f66fe866a9ce3387421c4b738b6e17bc39a859b8e061bf42cd84e0964b2dcc0bd8b24962b05d40bb8b149cdf0a340e982149cdb0a1c7334e6b8b2e16842274e698d320ca20ecc1d903b616d2733c1cb042939962578097083d237646e83c69cc7036420f41e9843e070c0f44e61820a0b8272fc45906f60162198c19f066205ca72ec5c90c09396e142825f1cb307341214e57804e042272ac0cf1ca700f46cd4e518a6a38da727c4c509c5393672280af00ea0cda725c5830c6f187c39d407f84a201fc31b82349c9314541e246338c6601fa723c6fb0e85391603b828f015d235e02688d69c8709440e282349c83134c1d4c5e50b690a7e138829f075208d271fc19d01e204ca6d4c1831b52046a71ec51905630d1c118833285570ac404c82aa9c7708cc2a28cc69aeb11bc6ba4e3985d22f1271bc4c309c138d6211846f087538ce27b86d90e0138a62118e289c631d54261870309c138be25086071c5b12ec715c6fb0eb538a6237860708761b7c3ab410f81d605ca085c10f002e042a713c5450c09389614783669c47033420f4e218e52187c2c34e1f8b6213b270ec6e30e85386e2ec85f29c330afc19b4e178dba1c0c26f85a10871146e296851a9c2b07d416f4e1383ea0b82708c5e708d5383e15e8e089c1b179c1804e0b857a0b7a704c5e7024e0c02703c1f51ab1381611f83368a37151428d4e038996148a700c6f30d8d37fe2f38127090a11926fec6df08750f66206853707b137ee26784cd00550a9e15282a69bf304040bf4df7847e14926e0cdc10bdd363e11f8332856b0ad419646bb80e201ac35d47178e6e1c5a35dc40d07b1002602786bb0d6e363c31e80090419191627b870b0c8937d602180849be718c435a4df1873236966d280609bdf09d41a84ded84ea190435283508c3702dc1e880350c3531a601883991b4a017a59bcb3707aa31a201cc039010937ae0ce80f102e537a617481149bcf03ac0ca81729bbb07f40ff82c105b9020605c803507aa0202694c4d91bb9346668c83e507de345a68ccd2907c6346226dc4db0b690df61be837b0b6915862b0860c9bcb0af416d468d8d1a0b5a6f1c055034602ba6f0c0171b35374e2ac85269b6701546e94d8b816600b402f463584fa18f20d9c07f0c6a19940d94d7986d60e5a6b8c55b015d354e0748132948b10145224d4f899614a2522c60b0e9d004e08b864d00251d4e0e781fe8e9f0a5c2bb467b8e9e0d7a339c6730cf51d3e14b860c8e9b0dac1cc474b8bbe18323a4c1a30e8f03a409543778a6a1bf21bac37706ea16d23a2c18d0d7d1d06067815d0076366a39fc7430df612e239cc6cf0e8519ce3398d8a860b04b42f382fe85fb0bf42d683048cfb19f435183508c3701ac30d4203809e080a398c5f51b651cbe0238d52800b01440024469820a11a2395c27505451c962fa8d788e3703546a74137830604da195c5f906551c662fa8a448e2717d46b840618096018202ec04b00b9146e2fb851a8a3b17dc28e45198bee146228bc5f70a2d138e2dc84e2810301ac040423780de08da1cdc05107350e66028839880ff01ac03f43c580e20f121cbc051072d0e76028839c841b013c106411d809a)) (q (ReplayFast.packedGroup 6 0x3d5449c490f921e3fb279ecf3d128910b62f3842d059216d2802c12705f9400e2d982fe9fc725847f1880aa003250c453831310253ffe4b588a7061a204a7fec995069225727fdc6910ead3fe67cd88649fef03b407785b49feb0c4c40a4ff392b60d244c94ff1861e1dfa7d1c3171f453fbe18a88a49eab3d544fa40a380aa028c1b282fc9f4f14dc6e04fa58b86293a7a8c9191f4e250a48ccfa51ea1243e48c8471123211fc404447988f211c423f87e688f3243c23c87e49233273c23c88069227150c50447ed9226246423987ec9fdb276c4f484731025218e04c809706cd079e0f381e510c53fae2d685f29c9b0d547264fe98bea17dc5204e4b8a8a392c74b4fe783c61392301c5cb1b76180a6b9c1cd1ae53f962f185b50c67134c3194f8d9f1a00aa6ddcdbb08a13ed63538668966714bc5994f779eee1c026bdc5e71af53e1621584d31f0936362158e40924314f429789209a8715147da8d8d0a312cce2f78d4316653f7e38186dd16663f7c21d4aad9e622ab27f1c30d113938b67168d548c9f130c3274fe18a1e27f27efc0f903be0b7a7eec50712c93f6e26285189fb30d0447c4e9b8bee355c74d4fd7891235427eac4c70ba2150c7e9c20909ed3f461be80589e9716e47a5407f838a01fa7e7c09b095d3f362a0849f1d293f2e2158d489f930c644024fc7861e1fd27e2c72709713f0e055841e9f830a6c44c4f4588563d127dfc47f10153ef614d85829f7710ac2da471d8e3a16027dcc0f905b93ede2508f248e4f1bec3934e25866e389419a4fb58a8a17343014fb38dfa1d543014fb18bea17dc53b46379f2e18dc74f4faf8e761c2c27b4fad8a02281a7d5c1cd048939c62cc8e70875313241d44f8f9f1e250a4bec5c70b8625f27d4cfa51f4f25ac18388a69f4b0c5418588709f470c543ea4fa1862a2262165c2cb06653e7e26385430a31340e7cf8d03096e319a7cfc4b30962318a7cecc651a0212d468242cb85960b340154f9b9f360c2418988709f371fd418387d4848b0a141224df18a8a37c2484c9090a6214cc296890a9b5f01346d74e3d898e153c71e8e5c945b28b4299852d12453e66298853311e13e5e2a385809f2b27d418589609f27128423a86229f230b141ab83349afb0b141ab8332945b29d429c8920923f12846be4909921228b429f891e921314dc29c89089f1f0d044804f8d8bca13542da4f8b807e032c0414f41815a3d026e0c5b71b813e2618a876a9f0f273403e89029f0b178c2da4f798a5e3de27c1c2c50bb616d26afcd5f1d2d0ce616283389cf714f437e47099cf61c227c0c1e703ca216a7b1cf6310653dc61a18f7091fb14f447e4f7f8a760e1c7384f3d9e7a28527bec54f0b92180a7bdc3871c2d3de629988f89acf17642da44e18e5219ac3838d6705ae168c2704f77884618627a9cf530e113dd625086029ee71794181449b893616d2738c5bb1ce13dae2dd8f6b0e853dc61a0882a9edf179c09384649edb0c4c3f14f6b8dc63ba27b4c315113d3a562ea860c89c70f6c74a84e29ecf0104043438186fe0e027b2c3871d853d8e1a288e09ec319ac3828ec29ebf34fc12d4f5d80fa1d0c36783da9eb701040424f3993b63ce449a4f5983ca229a7abc52f13853d5618a889c9e073c0c49f4f538dc610fa7a8c925061e21927a7c315112d38761ab85e10c21297670e843e949329742378a489e9b0b147204e478942391a1fec37907fa0f2a7a5c5f7098a14bc7a4cd5709c13d1e0ef84e09e8b177c2da4f059e0a145a7a1ce2b09713d0605583669e033c0449f4f3f850a092279ec31511513cee18b88069e730c2c4ae4f37862e204279ac42b00553bee0938ee69def3bdc77d4f33843a13da798c6e30e113ca679489429e5f10b40154f2d8a8e1c62795c38509d93ca61a188509e4f130c29a87509e4b17242a38602843739442c1821b09ed036606c82ae9e47282c2a38a029e430d0c4274f1f914a0c1c4b44f1d8686214a4a6c5450a9e253278dc42d0b693c6607483028c73031431c4f17861e228a78ac8831e270c3c4a74f11800a05a20dfc0a9037d3c3e0808e349e1b11c421d873d8dc61cf474b4f0b8a8a1c624a5c5b70b76252a784c5471cb936a60268da89e0f17d437e87351d2d3c1638b8e9e9e07283418a88a29e030d0c4264eff8a8634c277ec7350bdd3bee498833f106539960e9828d04910eb61d68e649df317543084ef786760d0c41d4e758b760d0c0808e749ccb13fc28840b7852215d2000c225000101fe05b807e9bff10a46ff427180d609c21fcc3f91cc92ab62978aac83d300bc0f44ef5833612ba6f4c18f1bd11aee29b86ba8e5703043954ea3832e3a8a28bc52d0a2d04de0268136856b0cec15a4ef3857e0cca6a2c28d1a89000e2788002856b01b403782b49de3103425c4eef8bea1ca2776c1e704b53bae16282fe9dd303fc5924ee7890a118a772c1e30a7a38da771c28704313b8621481d49dbf072c10b4edd8a6a137a76dc5b30605372601e8dc89db30afc19a439b86d60e6a002c1311aa605aa001c00300093b5e19d87f09dab01140864ed3932a0cfc4224e4f867e211a556c3871c9d20762e785c50b9629ca0a4c1491559206640f8819070e2072768c0d1055d3b3e19b825f1ab90176016805c9d1b3a342c140c7896e106201cc0c700713b3601d80e902ae) (q (ReplayFast.packedGroup 6 0xf8c3a65081899613b2254c4b3095141fe202860b1de9047608e8d5b048d147e304851f0b69061e0c38d4a872f0fc42788398829b02ec0a6805e800f001c1cb507d8896235a5b9c4b7027e2dca377c6510d7a0e72254c44720aa12a437786b8855b097c15643c587c20db41e2507b8896050c08d46398afe18e26a5c3e51a9541e622389dea0ef061413a86be84f701bc13d863c817f06647634061817e018283ac2db1ada41ce0228108a0e3258c1a4899aa0df2eac2588bae9d5b3ab456e814117593ab60a88eac9fdb3fb450a506d93b621440808942a09323cc47b847b1201405604282649daf3b5c4004d0388de276a656c1830896046a063c3e3018d1b4e06f8da28d0301bc3404417879a105c28a86d30d820f12608c0470219105e1e6841682df05bc76c48d791ae001c42ac00f072d20d68248cac8fa31f4442a80ff10692dd63ea889d035e208a07bc0f702e52d764328f81113d2abe5ae8d03155d2dbe20684be9663108c238843a8d0309ec6d1425784ae08cc80a8680965f01cc03b826896232c445b74179965e30440bc8b748c2f0fa430b4af782f22cc2574cae90a2a2bda0dac1770369386603b80751c3141ae2fb85310df90b3611f82cd02e20cda834c07700f2353a762c23f1d8a419e13580cb819602123a5c4ab0e9541966ac8d6f008a417a808c3450df919c680889e88233037c08c44df8ce2137a3a8c4c30ea1082e05f820a9d3714bc74d50638b9a17d41a4833f0e4936467138d911d7d41862688524a0bf08fc12081fe9fa717447e9505d9fee00aa12bc33d04ad40ae70b8efca0070b0416d4f1b9e3600aa129c1a104a53ebe0c48181031a2eba7cbc04b1f2d3e7648188fb1e1223fa7cbc04d00a22b1a786c18903022ae2755c3e307ce33a2165c0290042007400c82ca9b77179c09384669aab172c6dd8d549c97108c2e58607094211bc6dd432986920adc194449b89360cda590c17b02ea2c826dbc5ab20052dde504899d06922592001c3f100052dc60c280c30c8515ce2b78573080a1842589cb1316e205dc5bb4acd852e15d2121c13d0296053c566413b8486053409d8bdc84872b0409f8b0483b30764121463b84ea18ea5c9c185172536ae1b783e90731364e0d281309a0705140d48b5d1d552c8e037806d164532a61f383f116a12dce0c18d9302292d261758ca88fdb0c1c49c46799a063e72146c679002e36da0e9c1d3051a084a378c0e91b5604aa101d057007a02646cd401181e240aa004c0090732002c00882028cfb03a40974645852a086228cc1a30261145e4ad830b12650e962f183a509fd13d60938168882f0f8420b44a7a01a00ac08182dc88f3108c7864443857a2d2481043eb8a6a0d8e2dc8b730b2e16547a4432388f21fb2190c347040a0bfa14cc70b0eb108d67848d911ca1081e19f86fc838f131c2a285c10bee16dc18783631c96389c6f88193038e160c38f87210e2a1c3c28b851909ea13dc13d8447040e08d4119835105321a8211ac27b03261bf4190823485331adc12341c78b82151426383631c4e37c40c98e4b061e17dc2db829b0532088427b870d0e1e1c5439085170a323e5c1f584b1038e191422184a70de21a941a883210df9071e19181c7046b19f411a4e4b898e15142e08e4b0bde08847d740498092095282dc8a920b32514183896c9b8b03146e24675809619d23b3c07700e609943b350578396084a82ac3ef1af1414e1f1844b1af1148603b828d015d091e1f4836f072d076e123824303b6148a05bc521016d41462658524a09f1564292504d89a237da825c6b90c9a045a39cc5370e71039607280df087532a61748ca8a0930ba41738bc69ec3130c29d8f60a08f015c02a85b10b520c0a822c2b30c31410e21186218c4217ba820c52f0e061c5471b8f7103be08c4133503f8dba3ad281ec5e51d5140ee11f8ef28437130c29a87550eae1d64381870f0c3e086a7edcd6d04013c7678e89449c6717247194d19893e34627b8c52f1fb53d8e7b88f62937717d44dd4ea381d23a8a6d1c04d1b4537b60c28dec800f01340034e7b8b7239ea81cc4b91c5635522cdc5b90b3540de1e68c7ca06b02a40558574a06714946a284fe9e37402c78d5031823e0c0a7b7c1271ede16cc7064f959f2a24e2817c5b10b520c02813c1a706c906fe04c81be9f7710ac1c14fa58bce3eea40ec81d1f4940067d190008e7f128439f43119f8e21c418887d49f8f0c647e34f4f9db206647124c8d9e9e24ca5a6c1fb1693072c6bd4b3f857a390212bc23304ad26ee2fc85f71375095603c902684a7069c19a424d849a330c5a68253191d093659f824d04aa2d2259fcb3f04a2323274ec4291d3940b6142828b0a4940ae0ce812c9b8f02a46e34ab5956a051c09c8acca0530674078812aa04f0dcc0154d1987d63462812c5b305b9408e18182ff034604b27e5d01d1e363f2a4a5c5bd129540860938d7b1c1a407e14982149f473e8c3f8831910c915e614b8578a03b0af474e501b867a0caa80cc3c91c0500060a08000860b0c1417e50178bca402c2da50158de61462804d00910e1404e49b9011862a226a7d0cfa11269403e66e8c91049a331278dc5e71e35403616082c30055365e0d38d96a0170b1c80540a380ae0294051500b859200aa804c3491105401e14a82149fdb268c1a4896a9eab) (ReplayFast.packedGroup 6 0x12a624f84a9096641ba254c4a918093a3686d81cb007a140410084fd057a13e402990e300e6435a58cc07916323a32871c21121b5438673282688423072c01e8501040213f415e82111ba213e428280531da209a403b90d6a1b700f428081cb040213e427e80530426027c86d90df85b2435a254c4b51759064e0c98bab181230145fd8bf507e6180425450dd97ba18042bf8a12a1b7072c7d790db042602a403283bf037a059286bc5b5086310c486b4f2f9b9e10ac79750db839600f42808dd11f5e055c7ed81d31b06436601c82689b9b0cfc4a78dcd110543564b189ff1d030c3c44f4b3f904620dc187885096330dfc59f47f39d021fcc86a8b18a1af10bc0154faf840600f46cd80991cce072c28082011ada395c7d750d587aa300a7d7c203007a366c04c8e670bca024c0e584f920b92e4e08881831f5e064460e4b4b972604520dacce518b630b45a584b70369434e01e8741219d0f861f183e707c2346a868ccad19d1433e0e582dd04013fee7fd82f09e1b0c3c4b44ec990e2220c1a488a89d770f9c2bf8418982f0fc43774681831e1a025c9c44b0ddd2b4e1158ec894cf3b5460884ec94af132c85549bd8bea17e44de4a439466299c52b846f14852ade55b818103122e7255bcebb171d13667868ad303062ada11ec4d9047a14925c6ccad1861062e0c581890306063c60b418b971a06040c58ba2971b2e4c5c64b9ba19e2ec40c08b9aa19f06240c18c1ea19b050409c8ab0a1972d8c0a38ac29f3f388c6f9cdf301011d160368744865f14441d88d5081ef067c19780f68e2f3a7c38b8f9ea0bb014c01d905c94e7135c1e4852a8c730f9c31c4a7194e229ca7a9c3871ea63d92534c44708922f92490c921123a14cc53450c98a7a14ec4784e9b8b723a6a863c9630a76256a862c5311291251e2968531128d430e013801b0219430629a85371351425e2f39096a17f25b418788a8a12f119c41dd097052616aa3cac83b10a60d2441b40b381661e5285eca351cb942ee45088a91efa228a85ccc8d139522be4578535116542de842853520a94216452894106262042838c9fd0a5e282a347c5ad08cd0b5e34782d6a0ab24ec4068313113d3dee8388a008e9715643a541b5830206d27bac53b1ef536660c98d989a7f172469f4dcf8bc6373a721c2731c8532b60619084827f04fc65640c78186031a75bc5cb1ee937161f38dc49bf30d046fc43c5879a0f12711c3e31af135ce17b8eb684c309846b946f182ae1bc2200c3f51c4502de20080b69f4f111c82a452180ae148240ec5eb10392c8e0358b229e0f170c7d345a78b76169a6a1c52d1a85138e29d84e29ddb16dc7834ded818237b26fcc53d1dd937d61a18df8903b170440e40c9819237d285ac0c9010935de0228d76a167060c09e81b6836b02d40da4edb842e0854171826f1b451906026818f0c8136661418d988b5716ac76d50b185260862815c38708f640aa738ce71214142be6da832ca15b130c7358f311ec9158625083490e6112b6256856096e32dc435e874ca13714dc84d41dd841e077210dc54704363c926fec5bb1bf929662dd8a5894f303f43104a778bae17ca53ac101087d29c653b8a710a9e29d253bc5450a8e29ba539ca7314f2150c53b48fd8a5e23f2746c4a7020a35b269fc4c70a9e13da12ec34500fa34fc12e44d585363a32124c4d109aa0922855c5290a460a442bb4db580de36d284ac5471e120a6427b41d586020c0c14981d4a0933fac16d4fcb89863d927cec2bd1f953e361a488ee969b23cc7c690488c3b049c30e8d7b20162d326ffc4ab1bfd3e36283846f11ea23ec23e8f8d0fc512c63aa84b11e493e36236857b0a1a23e442d85350986354448185c90a8e086c7ce8f25068e127c2588f6f0b02238c390870f1fa539de6b68de5020a3742346c4c10b2e39dc29240ff8b7a11f407f8f8d0b7a03fc3464f8d8b4a37f2735c46f21293926694852881b70eec06d4bf38b8a1882373c5cf0dce1b64735482b90560cf441d4a5d868a0cfc47749498b76297240dc3ed1c911fce7408bf28fa30064012810881f71f4407d80fd02021fca07dc81b01f62522103c5f9040d19ee33d86109d6f068c149835e9b4b01841f18eb6848f3694123461780e2185a119c2331f3d3cd60778f3498ef0af459f8f8c967331dc1e88b38a1530324853c03f01094296218842f1a91428e80685b49b9f12146e750a188f6370284fc025002e07fa746c5390a8e3a34772509d847e09aa84dc40d0b0142662ac860e9ae3155c826455d8aba35c2782c2bd020a0b7a706c2bd05b638340f98129005535fe2cc85951bf935ee022803d02cd2ace15e8d7a94b735646bf4a5981fa37f252aca5516d2051c5654a55827205045594a4f94aa293c52c8f0514b52b7e84c8baf02822b7a84cc14b027a2b3a84bc5ab0b660c02756c0a90429090e1218eac9ebb0d1429f8f5c9ebf0d1429f807d1ebd3e7e2968f9ea12b108c1c38438a127069c2574ab5847e14a212bc5390a86131c12b4149956a050c0a88148a10f030484350918fea20541a48800a11f0b9c1a94e4986da3922846c2bf05bd422e23a847b139d42260188060850b0a1415742ad850a0ab2154c285055119be337862c83ab075410a508784ee18f2842c3e3030604fc22590850016235a842c13f0306420e22580068e9b)))) (q (q (ReplayFast.packedGroup 6 0x310a08ac4ef039604541cdc07521ad04561cd86af03120452357cc45184a30f461b844b07e216d41ce84950d6a1abc6214115809a01b407086d7199a342463885b5092a345c1f6881b0d861b143258643022a03041718d8319c51b5e1f881170896343c66985b506d612541cc8d270d6a1abe360881a822f1bbc08b439b9a3e34bc6888c471726112c1cd80e12095071e2a083bd03962dac2c681c68d0301bc0368c28838f00f40e5818702223b7c80f83530a823a940e343538bb60d4a0e3c3bf01be3b7c0c381110766072c10a9097015a02a480f8e6f16d60ef43a081c70a2119de02683f1089635e48438c6a878b338c6758cc1185e336c2258327132d0d966168b8d1829071e2a0905114e2013425781c70cf2063c1b283c50c7215fc3da43c599ce33bc6568c5e86cb422c69742a18d7a3e9a117c5c50b8227aa101c09d1c320d9208ec50109f2437c1004119809a338c5a88d1718e209dc1f681830c35037e1df81cb04063b7c80f90071d4a037c117811d04063b7c01e81cb1fb614342858d6d0396401c7378edf1fb641445388f031e7a3e842a7854508e2292a06fc11d0396080c8038e6f1dbe00f410a80991b363f6c82884dd026a09bc05682e3203e2dac0c383b9077a0ecc08c8d2119d22e1467e8cd11a16031406f818f0d0204541f086490d5a0a841b483ca8233112c08c83c519ea33846658d13031e031403783e311ad046608c811b031e2e0a1e2c36b0c92194435686bd0542414c5c4422f8396080c76f803d042a027c0c3811100a608ba14ec515078904760e58203042a027c76f8187022200f4029811d045f179c1d984671d7a16cc31d411d8396080c8038e6f1dbe00f410a80991b363f6c82884dd026a0b8c80f8b6b030e0ee40ef820500b60ef41d9850d0a16047424f829d045e369a14ed007203e39bc6988cf11a0e2e2c66a8d2307c603140c780df00de3b6a117d01f1cde29c440e85ef0e6628d4117867707e2063c3578b8719d6334c06f806f1db60a7485d46af87e239bc2bf8cc316fe337c03780df006e0dac76d8115081e1aae32486ad071519de680857f19b908be68e857f19c904763558a71103a17bc39d8677045e369c357857f170e34746808d2f01be063c226811c8d63356c83d46af8d5629c440e85ef0e7619dc117857f1a3a34046978601089a293a117cce519ba33bc1178601089a2322355cd3119e2341c5c58cd51a6a031406f83e50d011a9e2dc85bb14711a96037806b00e22d1a05cc0b901862cea334c3491341199e66e844b19b119861b582f48c773e9478d4419a1a23182101c1cb007a140410090cf08320af41014419807a140486785b3039613ec0c3811103be141c7ed81d320c2373c20c44b7896e11342248cf8896f33ec2258d0488330acc86a84190953257c4f4830f113510662dc841905de12a450689db0bee13147bb8ebe89530c3c44c88a308e22cca20cc96712ba25ac23884158b8a2cca209c44b1f3d0e362a188da85eb01441f88db08327179417d418783960ef41df8e8d1dbe085405480ad030e064c1c685ad0bc2179c25782f50a16434c2548baf180e12dc60542f583963a3410a80ad030e02a476f838d0bc2179c2ed8193200e407c7378b6b077e0ef425782f4871b064c0e58e8d203e39bc76f8b6b007a0bec86c81fa85f70af418042f585f60bd21a9c50d06020af410042fb8a2241448458a7113d228542508c0e85eb30146068beb21ba302a0c9c1cb1d1a085404f8edf1f5e00f4029815705f60bd408f8fdb1bf6435a0c3c1cb1d1a085404f8edf007a014c0c38fdb09d2064c17d82f521ad071e4f989ef113a27d44f889f70a5a071a150c437006e0e320c9ce8d1dbe00f40e581871fb6142c8038e6f20a2407c5b583bd05422fa45ea819317dd0a860e58e8d200e39bc7d78edf007a061c7ed84dd042a09bc1718b6b077e0ecc1de83b902ca0a845ed8bd917ba2d845e58bd717c23aac01b836b086e0e3435886ab0d5e1a9435986d51b32377c3a68bdf1722106420a84130116151c1a942a19d1a3b7c01e81cb030e3f6c28590071cde41441d983bd05422fec0c98c0085433ebc1df8e8d1dbe072c0c38165200e39bc01e8fdb09ba0b8c1de83b9054230246028bf517a22da41b58437006e0e3435886ab0d4a1aa46cc8ddf180e2e6420c881b0932300a20cd0b509321fca150c1871f5e0efc0b28e8d1dbe00f40e58fdb0a16401c737905109ba0ee41f180c503262db46068bf9006e0dac21b838d0d5e1b5420a83d5216a2c720c9c0c503960854137901f1dbe15fc75d86d70d160a841258dc9057a0c045058a050bc2153c509418783963a3410a826f1dbe0b8c803901f1cde2dac7d783bf07660ef409a83b90e82055c84b81870326014420c8bab17422ec45d78b9f174a0f8c062857f00de0dac75d84170da22ea433086be8833014420c8c0917b62f445f483f1018201bc0c2863a8833030c1f1805108322f545f78be3179a2fb42bf8ebb06d601bc36884170d7e2f9c330c499031510660618185036e199c33086690d4a1afc353835300de1eac20c854717a5064e5fd8c01174e2f945ec80c3030a3aec7da81b6830f2eb40c9907918022e9c5ec8bcf0afe030c037879b030d064e0c98be8975b30145d68c0d17fa2fac5ee80c3030a01443cf857f1a95277e4ef847113a1) (q (ReplayFast.packedGroup 6 0x2c04580811a4634545ad8df3018d020608a80e11b3a2d2c3248d0b16a618c40404115988230e42098b2c8117023c046827d04ee045408b81190896022a08ccc2d055a308a08bc0e11b3a2d2c324864b0c62198c0da82ad168a02046644115822a3674328864b0d7a198c06381b5055a333a08acc31055a309a063c74d1b563432045cc170235022617184ef011e02340e5839b018e09f413b808b055a338c6758089185d031e6248d3101123482045ccd3184a3334044c0e11695002e7d7800704de399c82b81cb007a140410080531631001e0e58007203e141431f800a801f2d4468b83d11a11002e0078faf01be072c01e8007203e14041008dd109f2361417982f9077a1d0400583b3030e0efc1dc805306fe0e6c045846906d200e40e58501040213ec27c85050a0e13bc171849f02223b9c0c881350d4a031c1ce808906620bd42078a430171031e68c85011ba2092c2778191026a01341f4861b023203842268116811701cc134400f81be072c01e8007203e14046e884fb09f214146c282f305f20a4c005849f07660ef47d7806500a60984156837f0422101c7264007830e04440e5803d000e39bc0e9850103260802003c0df030e044401e81cb00a6001c27e850109f2080416c819306d9001e7d783b3030e0444005849f1dce06441de80df026a0efc3a083b9039600f40298b6b1dbe085480382e306a6027c05481150672003c1f28089089a001c08d80c50186194462e82a118b1022604480c506a902261f28191009a0f7c62083651832308c2bf806f1a95003e0c88135023a0f141f9800f18e2333467b80c1038d003e1f98191089a001c08d8089018219443258c7d0d7a19da005c3b3077a037c7d78135077e1d040c38111077200f40e58053027e003c5b58edf1cde085480f809f0152425c045800b022a0ce41e280c118fa315c6318c1b064e265c2258c708017031c171818b07320fc400583df022a31121ccc2e31a3e33346718cf7038e0fb468b8499187a377c6ed8d9c838f01bc02683df1bda30f418f810e80170fc4225800791ae002c003418b98fa31ac63883f106d6420a063c183031e318a045c111212e20ec05680a9013e15043a0803d018e022c0c1818f03160f8424c8c66818f0b8c3a080c7018a030c62e8c5b18b21ac482940c78e82044484b80ad0152027c09a83e705c60f7c088804d007a014c01c811516460d9435f8da30afe1b4406e80c7095e178417d8ed4818f307462580c7187d0456075810f00563bcc861400f81be00f40e5805309fa140427c820105b20e6c08a813f007a0ee40c380df0e820efc7d78135077a0ecc27784fd09f2072c280820105b200e40e383e7079a060c1ea80c300a6003c171836c801f01341ef84170c86368c35e800f073230ec1e78b26882f01ac0388b2887bf01b46d743d581be072c01e850104020b6427c84fd06fd0f361e68b3706ff01e42da837f20b90f361e783cd1669071e0e38c6b18fe16d424a8b38838f060c0e38b5119522d5c5aa844b022e16d407084971655071e0c1806b016a071c6878d0907e241f20e3c06b07a2198468f8d17092a16d209fc11507660ef41df80df0e82061c1dc803d039604fc27e850109f213ec10082d90072071c6998d1316b216d41e884951a55071e0e383df195a34541ea8b5a87bf342c1ea8b52838f31bc1ea8b3c827f04541d983bd01be3ebc1df8741030e04441dc803d03962dac76f8e6f042a407c80382e3013e02a4056883b212e0d4c08e83df082e34541ea803916b504766988d21190233b4225813f018227a432586630a4104561d983bd01be3ebc1df8741030e04441dc81cb007a014c08a81c7023a10641f48215200e425c6988d2108962702290d08b21650fa609a81cb0a0213ec1008d311a4232046768d131632112c0c180c106d634ac1f48006823b037c01e81cb00a6084c76f809f09fa047220cc115038e0ecc06f8faf026a0efc3a08187022201341dc803d0396014c171839d1cde085480f9007013e02a4056883b212e0f7c06284171a0e320c6918cd5031e0f8c0378da31bda0374070831f02e6313220bc0c505c604d41f08417093232146568d24882f0314088818b082e10641f18c4118ea03845b94419809a368c31e80e10c96310409f8c1e882f01bc0368c2a87c3044481782e3026a014c1c183e120ba00ac2f080dd01d6062c6d184af0d010e7617181350222072c27784fd0a0213e427d820105b22c641cd83e117360f7c062839d1a5a346c6568c7a87bf1064678439d80e201343218da30d7a03846d58c408423148c87041c79cda0a1c2828ed0822b0ecc06f8faf077e1d040c383b9007a072c02981c709fa140428284f904020454108863f05b2072c198836d8426027c86b433187ce13bc09a82e316320e6c198836d073a36ac3a6844b1a190db61ef8c3b186a0db41f38365184630ec61a857f018a105a1efc3e7009a01b40c480e10c72368c1aac0c318b5084628081d304c20842198c6b90d6e193436a8d9d1b8a0d9208ac0df039600f40e3850104020b647d781031ba2092c27c850509fa13bc2a083b3077a019409a83bf0e82061c08883b900a6045403b82ad03a6098482e82e303262c642918369066239941aa852107be04641cc86b90c9a3674622813f1835046608c8d088c3730dc6178b2b0c36) (ReplayFast.packedGroup 6 0x294439d870b0e6a1b742f589ad0951045e35e85eb095217bc39987350bee17ac2db90d5022e22624d6ce8b03ea26b470a85b1058629824d6c0f9166226b2536c5f70dfa41ac7ab4a6185820e6c27649ad8a16276444c85011faa2752136c3c505b509ae1358f3f04d9269e4d3840d135929462fb85b71046294442d4a599b0a074c77949df9f022d740f188e08fe7356433d410f8d021fcc08789de91cb14cc29888e494a314cc80847758b7a1dd2179c47b05e5086e2e4821a949f00bc5694a4b8bee24fa353c5b70d4d290e23d8e708c2f014430b458f8b1e35fa51ec2bd20e9091e01882469457030483b48ed84fe423a001c281000520fe15e9020905f20bc1a2833d107d20be476833f105d20de41b834511c5131647a8345108d045e26281169453253c19f883693cb393c4cb49d793e2275c71a89e4822f108c8228116943b23cc1a288449087210c1a288f093bf214c1a28902936f26ac1718ed29357264c19f8842933f267c19f884c87270dd4023c0470725251e7fe89dc9007134c7a24203813e080a2d3c947100d16562fc85950b3a17dc41f89af0b4e200a448c86b06762242475c8650682216a1fdc0ad07f520f67ec893a905b20b441e834511d520b619e833f105926264cd833f1091260e2a28eb692fb177400a494788f63efa47ecf11034605a2474cf0d1149209e75a882691b7040459848d7927a0d0c42548a3943a14c4528457582d603a40b443fb87f615d2447c1a30c2122364f5847113b9188615f86211add21be09282531dcd20ee5898b2115ee304a3d9c7b310dd20c62fc85f7111d16662cc85c70b8625f44bb8f7f13111ea62e187a8905717dc7f4847b14c9206e51e847b14c11fce425834511f5043e15f8e3c81ef03dc0cf810f05b91f0647e8f7913f51eee16d82dd213e41ca3d9c30f11051ea62e285c713051ae635c82668f471704302479d8b3a10e23cdc34510b50b5e1a182d686170c2c49d4797808a35ba3c8cff702111e2e19d88828eff251c49f47098b6207522b1c70914da14c4515435b86b6158c7524775868641aa3b5ca0b0a6227223afc2c51c791c26296853714511bce71388d30c091bbe0758d5c815b0264056841e8daf3cec49a442d899610b236ac9bf0a7e23ca368ce6f200e1492362c12903a908e610a90070471021604c80848d8726ac23a89ac8d7b422c4ef46b99eb609a2358c31910451abe1b684cd078d1a9604d80ab03791a3e21184a11aaa38a471680f902223ae2346c53d20211a06415833f068a23a200dc029003607fa008c01105f918ce2fc863283b7076c2934677812e3f3a20ec35d06b6106e20d841d015d19ce81f87548ca3006c72b4365858a0d9419a464d9bc605a22cbc5f90b2d097629f825c8c93108c52c463f859240c231dc36f05e918e62fa87248c6717dc4db42d78846040416b843a8c630af46b6862186fe0b6a30ec42b07d9186e07581088c1f0d1c34645ab87922ad22d3c47f14f1165e19e8e7a8ae70f24291432b82ea0caa2b3c5670ad202ba2aec5730c1d148638086f31ee113f62ee83f30b6913ee04c8d4c896f065c09844a798da40dc63c413b8276317200ac01521ad10c600a843088d3005431d4465802a3cba20cc0151aed105e00a861c88270054724440f802a4292203c0151c190ff600a8f3487e7005431943ed802a3f921f4c01521450f8600a8c7687ab00542ae4049802a01221e8c015202d0f3e00a8dfa879b00542534255802a09521e3c0151f390f1600a900c873b0054805439b802a3a421ccc0151d310e2600a8e44854f0054153437f802a11a21b6c0151a9102be00a80ae80570054015436580220c021aac26f1bed0d4e1fe849c86730e1c17185970b321c2476e4331845a2bba17cc3870a6a385c37a871f1de23f3484d42f3870e015c2cb85990e123b0a171cf751df90ace1598fb8855b16b42d882c12132358c82742a1898e39e2148c4d120650a1623d8f0684fb021c7478041210109de2da826f802a34a2114c4f105e90846393909a83b31b141e341c7895611920dcc4d10aca14920cac195037106d63398e4283270354142419181d204b20c5c225173905e61b58388827f16542ce86208233108c6fe40a58b661a3a02ac22d00a9028e26184230b4d025625b8bec80af14ec815405584422bca00ec22115c5005600e80150f5204643d9805700aa1dac04a87bb061e1dfc17e85ab208e3aa480e83470bc21e5c3e0813f1e5902560528119012a0abc3b5801d002a1ea43d98eb30a1a1dfc3d182091bde077c71987c11aa20c343af401d803a1dfc3ba83070ed5007600e87bb00ae01542d590471f06028c6a884891d4d00767c48774802b005400e85070a021eec3b58179040240f47f84187a0be3bca08cc1190a0a1ea20bcc179062a1dd20bccd591fe23aa42f080a282331e2c3c8850b0f4614ec08c85c320561e7209fc4750f3904765a48be505ce2efa08cc50f0f75045e2978fde822b08a457a40e1896e2faa06fce690e01031e19e833f1061023e291852905220762046c30f1119022e1878884811339bc775408186ae4262029cb1102f205ec0ba8b1e80173bb479e40078072014c01e81cb01be3ebc1d9800704de399c82b84fd09f213ec280820105b2061c1cd83bf026a01941de85050112374412582e309de023c04687410772))) (q (ReplayFast.packedGroup 6 0x22ba12bc257130a173c4c842578ba2174c526408f811e095c02b88ca84af1a04047859d055a23c2047c08f03be0a84285805704ae229a150c08f0b3a0b0c2d89069111e0f241b6408f8b3a023c17080f90541023e16182c10b6216b42d990810722023a4acca5314c611bc51f48bd8bf217dc09f89ae8b3b167445e88cb8d4e27fc45389a313b617e446548bd8d021af445e90d5061e43244a885f90b3122f644f86e59132227417988968b3b0b74285859c8543015c4dc89f512d6281c4f489a313b60a845064233846628322cec0f90b3a1a0448689f513d2268c4ed85bb0dca38d22cec7a90d02167435e8dc10bf204fc4ca48b3966a218429f88b2887322ac45e8537087108ce14d85430b061c7c39087150e1e08cc7ea89589197232c48048f1932e2c1a12bca111202281c4d182571419233e59c88508b3b23a429c853711e110e62f78dc10e6a17e42ce86dd0872221a465c96b140e27a44d182b70ba2130c7bb8ee4916b34dc46588c708de22fa449c8cf118e224c45a88bf084617e47bf4b3b80ae229a59cc9db1202268c4e58a110b760a6c2fc825c943f11bc50f4b378536082403e8b40963f08245a14ae9a13e2ba2486cb1f121a14dc49142578536095a108c21116dd2cd629c853710b90d6602b8ffe82df0d640b7472790a20cfc4d1458589721c9c2c24b2d8bf2268a595c9670986281a594c5bb13a52c9e52e89ca96470e0c0154b0793fe281c4e589e913ea42b44ed4a5f949a28ec2378a5e911f14a4291856d1cb109563538b071421067e2ef84ab0852223c33d861108d6067c12a49b98bf217dc4dc4b0793fe2c1c4ed4b219b26184258fc53f0a7228c258ecec5007e427207bc0f709390046008833496330f542924843943a3dd4421438388620e0a2b9c22300ee09bc2b9802a864312343064235846a0c8471949998b4e370227bc4c309ed264e2fc89991326266c1798994962738dc4ea49b39a8a06e2361c6c308e211ec4d9488f8956177c0e3888f0cf5265e48587a90b6e265c2fc86fd0e6a1af42f74997933a26544cb8993133642b44cc4b11934a0cfc4294af19efa153c820875493572bc44804813902626ac4284517870e145c7b24b07940e272c1c38f2684a7094c2478e2482a3054469e4ad999ae10dc5be491d86660d9c199819f066d054676981511311210642089230a6a2472558cad91562052c5bc4ad9828e051456c4b019602051409e8b6296032de409c8ba295f3035c6d940a786fa029c7e84af797460bac6284a6ba19a432a1d0c3a108c514562158d6688ab145422a8a6a90df026404d857690b329444b547ef8bea3eca1c1c3c907051fa61d0886e873f0de41cf90aa8fcf3b4c23889e488ab14d429d8a3084cf419c133435380fa216212ac45506a5023e8408255011d1f963f787e50fd238a43f34af1868a214252ec38713b526ae0d789f48a2b14dc29a8a26867333fc66285151a0d054619c89aa8287050c5f581411611050e0a1815115852896512814b027a2b0a512cba302822b624b3c5b91e91246e8148749066920ae2fa882a9217242c483c5390a6e14d4483490b9216246c29f8a24921714ec29e890a908314e429e8a6a818f031c52e884092ab259c4aa45578aae3702572c5c7214120be417822b044a3222416c82d08d520be572821d15e520b60ac84608aaf20bc599882c8523155c148464383c609720ecc1d90c852bbe0e98dd520a12ba676582228a4f19bc0f442238a4a149c03c826e822b04547588ae70446323a08acca3022a322a569c6090bd125ce02281cf0b6a106426681fe92cf0884112897292ab2554116896694db29b41108225160929b657a822d1945294652882eb05ce2faa528ce391955290e278866093a309e4140827f198d26de12f8faa935b36e4126497b845a08ac1128c8692e72c04583851515f1259e64b8e89193d25565748af0880b40d420284ae92a73f142c342a19c6a108c2dd85d3056e0a82472c0d7083d070616d82dd008a070240dc4c31ea50f4672083f307a11e2e2e185c11035169e2e185c513c5163e2c78dc08903171423a8dc088ff169c240847f13a114c63c5886480af015c4b3805712aa015c4a989ad0bee14c44728dc10b86015c28089648a63015c4a989ad123217dc0fa8e1f05c20e1407c853112f643144b945319c3e0e1402b85f712b625742988a42935b254c02b8919106e381c514495592c211ec4ae495380ae254a2ccc5991b81254e4b0895b12c60bcc4ae495192a625544ab82f312a125f61a48f0880e701dc0398093013e0abc13441c78852177c0e345178b4210f202bc0571e2d131e263854f1fa510fe187889686172cfc6ac8dcc821f3c844a04057821e015c23d8a50822f3f544f7410f861e227202bc1170bee171c188805706163e6448c8dc11f32171c3408a1d0bde1cd439986dd0e2a28d421f8681057e38640fc8d5d085205c41b683cf07da3d14087430b80ae24642e385b70bde26b439a40578b8e25f402b85eb21aa171c59981df1ab226da02bc5c70bd63e541858f3900ae145a4bec5b70bde29b439a443f9c32423407c8105020610fc1e78f2a899313244be4a7980fa2d0a530c1f51d16387c16d838f07220f12528c30f113126b636e81f51c3e3564170838501f210fc769906b137d045e48c85c7061e045c35e85ef0e6a) (q (ReplayFast.packedGroup 6 0x73e35382330f821a041b181ce81b30194043823b0bc20d6c72c80d8846726e449086810e521c1c4ff8f4b1c6e29ba0e7c6330b4e155a0dcc50b010f019409482bd0466021c40181b908ae18c20dcc1290466021c0328ab3024e083c150823b03fe12146bd408784660194094823b010e01ce6b681ed03e6040c0398254810f01942f08129046608ec0ef82bd0542021c07c81051ba20a947658f73084206e40ac815705561a040e788a714da036e06d85d2839f1af445e82fb039e27944c48415133d073e6fe81cf1b810bee83885350a5a291c5f98a36856714046e842a5857a0ea43a942a18a0208ca12ac43107c108ce0328129046607562f082bd024e10a40ea42338a2208cc03282bd0252178411d8d811cce07e417d809f023e0db41e7842f0b69084645a824d10c2217c108885c8467144403285e1057a04a4181808702ae0564082863f047607c405381f100ca178415e84e909d600541e080930142107a094c25500ca04a4119823b03e6021c2f0828589f21e42119c23b0466427c51e806484671404094c23300ca178415e82550476072c7338d81013e04a43dd80870ca2101a094c2bd0d5e04a4180425580ca178415e81c1060508ce04380650bc20af4119823b008a1e440e084f91ee508ee6f280648467019404387d10bc20af41198215203e02a40c883008467021c03285e1057a08cc07780e903a908ce03285e1057a408a0e7c5c5139d05be3f3872681b315641908dd2811702b406c40879ada019603285df01160afc70c8087085212ac0b7833702e2073c6b7882d06fa18820e7c2bf1c3240a46ac8d6f08d60df420c416f811601942ef84ab0852021c15f8e19047605bc6b7882d06fa0d7a0b7c23f057e35646b781f5123611ac1be8dbd039d021e03285df01160afc70c8087066e10a40b8825512e63562043c0650bbe022c15f8e191ab235bc02281cd07fa3b2c2da897309961bba032c08b1ade019404382a11c3205bc0f981ed08620afc11984fd02060d620b7c065010e015c4d58a0d0bee0aca06dcf4b12b1021e032808b057e036c702817102c207cc0434161963a423206dc08b00ca0a8484f8797010d02be2ac841b0b19021e04582bf1c32417c13783330a52088c24d856515a50196285806500ae0a840fa81f9010e022c15f8e1903e2132452c82ab0549019604582a103f207c403283711ade040c0cf406581160a840fc81f11c320afc20784cb0b6a07d404383ad099229640b782ab00ca0a146b78d531ffe040c2b980af0a3e21640b0815f01b50a1615582851169019615081f5011607e40f88e19057e103c26585b5075a29640b782551aa60fac08183cd0ae60e6c057851f070601941d88d3b05562944536887087d703e42df890f09523f1c8218898875b0ccc304905086e315642b9425784ae28421afc103020a00aa156c5211d7d0a9614288a685433564045428590a2272c5038a1112d62cdc48042559ade022a0e7c1cf09b508ce02b8b06815f15b42b580ae843f0dc417a41d783ae285c29f891083af14e429b8904834f0a840eb88cc833f0c447ff408b8116177c0d384ab0e96184433d81a3033d069e04581a704aa087c1198727141a27fc4e58a5d1d35095e14d890084ab14040d34233834e022c02b821f89a215941d2856503a641820d3c1a7043e268c2fc872704a9087e4748233034e264c10f830f1451087e10f85b70cd61c14187896312b625844b28e37081a0eb20d3ca61034d08ce4388883104617e419f88970a6e054210fc5370a6a270a0ebc537115d069e0d380571422069c02b8a2d114e281c1198900834f069c50881a7114e075c15586811346281c4fa890112d6272c2fc82090536103471085b9151a2bbc4ff41d78a7224020d3c8e90d02069c0eb85f91e25075e187895b12ba25941428960834f216c34082570a7221c40a8c89915ca2272045c08b055a05442af81d7034e0d7c04c82a5051e1ae20a8c1510e4e087a1d6c2271c41087e0a8821f134617e4159c9db13fe27d44e589e9084611bc7bf421f8a02022a0a8c0570d7a022c2ee856509a214940e984ff07620ecc28083ad02a223a4159821f0b8a12a210fc53507d637042fc8a91154629ec4d3821f05c62212159c2b3130e255c4c089750bf214dc24042b38b6e171c2f78737056617e46e0853713850ace86089b5135219ac2068aa2855b022c282808b055a140434082b3120243540f188ce856722d444942ad8556177402b84d10aca26cc27f82ad07660ec435e8a6c855b1a0445a88b3095217146e082578bf21eca047c1e312cd023610b8edf2005022e047850b0d4e022c39389a30bf202344c6897f13220b044bc408d8bf2095c35382b721aa276c04682b3070e14ec52f84c3055a137a159ca1f144102362fc808d13b50ab621184a8811b272c1c3853b1efe1d442118a4c8117023c28587a90116023469c8963055a17e43d485b70bde0b8c39a873312ee25c436e84c308462cc41598618855b25bc29d82ac811b167415b87a91d02023418785f90b6e0b8c2f788ad11621cd4211864e811b0c3c2fc882511560cfc29d85988117023c41c808d0a16254436187a905c6022a41cc08f0a1625441878886811b142c04689508ba7292451c408f811e2984288459d861e34da160c3871ec10ab62fc82e31b820cfc41c42a18a76) (ReplayFast.packedGroup 6 0x2ccc39a86dd01ee15cc4eb40f78bd60bcc043881d1ada1af42f78733146a0af416d81df166618c408181ed008a01cc2c4900701ee0bf40ac8ecd14da1b9207bc5410bd6021c0f684dd068e1e8c0ea855b08260f24218909301ed10b600f8a3c80e701cc26e85eb0a2210b4217cd6d01df0af42f281c1147a3dcc07784f90b6910b67d1807380ca13742f580730a21107676989e508f22c42039c07305e717ac17990b888370d5c775439f87460e7a023c047078107560ea8a2e85a30b446a3408f8a7a023a20ac2211c650f5e1eb83ea847f08fc826856912390f5e2f58919010e01940ef8057167e10541eb8dcd03e60afc6c78e05047e35bc075891d052e088a20ac5eb010e42fc2fa853b09ca0e1c0944413857e35bc83280450826124c19b440f857e363c11f860e87d710fc4ad43d78bd62cfc41b830f0f35008e0138022854f38dc85e8700815f0a9c05743ab913e0c644064065801601942f583ab1bca43521d5c00b00ca0c2e7b4893a80cb0f5c032830b1c1603e42f5808707560f864e089cd08f226fa1d5c3d700ca0c2c1d583df9f92225a1ebc30b19190b461688966861701946f2830a875735642f580870527383c55982931b5a409c2428efb076613d2185c5eb05e73d541798fa084b31ac43e74151870e10f2040c5e1010101962f5806506162462032c00b0b6e019448c830f1ab2431c4ad894f0bf21d0c39486e30e0e0b8407c85170251019644b89191ab217ac03290bf201217d418885b70a76096439685410d3217ac6ac805710e21dbc4418151065208f411882e114e60d7a1d4c4c30e0a1c3c7998e36872702a41478b1885f70a6c321418783ea061a163ce190c410a962e5868e84fb14dc73f42118b961582011c0230c3908162398648831306241ef41dd853609720eaca6505e62902005c501001504564508315127903ee3bc83150edd002e0ee8171022a03ec285800b06b2043e0ea85a7021e3bdc108410f83aa169c6be823104223c0446b8717021d073e7f78940811317841ab80891af9002e0b881150a16075407d85a703ba0d642f787350e661c5451a827d001503ee0b88fa101f617ac0b8847b1ea903ee0b881150bd607740e7850b03aa081477b82a50b2a03ec36b42a583ba37fc0e74205858a0d5c7049000839f04540b881dd0b6e073c77b89bb0a16075437e800b08da17b410241cf82e23e840b881dd022a142c0e785ed08da0a9418a85eb1e06208c44b877504090a960b881dd022a142c0e7847b127108163aa870d0bd6081480041d58ed614dc29689c6839f0b140e7800b0b6e158c74f87350e6628d40ea8e09068e0bec505906b139107563bf82a51e6d073e78088d7021e3c7438b82b11e1504560b881cf06b205c47d08171039e169c08a80430a163bdc84083850b6e17bc39a86dd03aa3ad416341d58dba07520e7c1cf03b90c5e29685371435010e0219080858f279c29b89c084fb17ec7808f1d1dee1d7c46b41cf885a132c8409069058e3a7207dcdc10b1e170c07d4115822a05c47d14115822a05c47b181cf0a1624242d386bd042337042f785f70e6a24fc36e884d0c5e275a0e7c1cf1bfe07720e7c11502e23d8c0ee85b70a1624240e7846d0f1620ac394872d0e1628d435e8171040b17ac79e8f03040a0d1c3798605062a2532102d0051ede081424f8d3f1be228120e7c1150a1624240b88f63001717ac005411582e217ac80084cb210241a40ee817104220c5c2f083570a160c841d58391071e0edc1ce85b504fa3bec1c9802514ce1af408a8d7302cd04561559081070a05c408a81cf0b8a404a1c9c4cb20d2005213eca45092a148a108c27d0996420483481dd062e178484c8391071e0e742da8393075215046db8e6f0d7a0aac1db81710bd6093412b81a904220eb618a88e08753148c24a8612872741a41ce837189963a7218bd06921020e440ee838f073a132c0b88e9d062e0d667d0847120250c5e840838502e217ac7d090131e7a1cf475a42a58efe0c5c152433b8b5e1c22190c3b909d90b1e163839a85f7158c29685371e1228ba152c52d0a6e205a150c12702c909662db85c10e49073e2f787350dba09640e7843914ea209a12cc1cf11220cec12c41cf90d6219c0e7886884b3222c44281cf8e76187c39a86c9039d095e1dc83b702d615d4608423b8bf22252021cec500864272119c16b02ce065c09941dd82e224620eac79d0df9073e1eb909b07861504701417194c205c2091c20f03ba3dcc6db81231b3d05c66f28170837317ac04388a90bd6021c18c881482e335642f5815182e2021c34090bf0bea054486a830f12ba256c86488e3070e3f9a0a8c087217e435434090c910e217d40a8417182e217d42db868100ae42041c28f1503722cfc187895b11c601f429f8f5d0bfa0f0c3428d4f04623d7c11382588373015c34085c10bea16dc804850b116623a42fe87250a8e1a7c2a090510a0208c4194887a82e3021c85f415788ee247a094c899061e257206dc0971f85036627485b4814f095c453408780ca178409480871c320d5c7c88d591ade35f477581710396041412a8e6e810f021c282812900ca0754043850500ca021c1ad82bd0252178406c8d6d0206041416d81f51cce07b417f8303014e05640ab8393078210742c58b2e81b308ec0dc80d903be1a040e786bd01b5))))) (q (q (q (ReplayFast.packedGroup 6 0x128425c8e2b1e4902060e586d080e71434032905480a7014c10e883a80cb020403980650f7d026e3ef8829118e081445f408180e6020404380ff1ada37940f981ed01360ff40578631024e383c5598443074e3d346cb8e10815f03bc282808101fe070404dc09b0a0a03ba04dc08101fe37940ef8d6d01f201cc04382bd00ca026c31880af024628347a58a07055a2852091c4d70b5502be0ef80ae813703fc0328073010235b407c88a7121e122c6f282bd03e6077c0dd861b0ca2048c70283371d9e39bc53683bd1b360ee404d83cb1396204c253412380ca01cc0408087015f26f439380af0a76272a07fc08109ba03fc17980ef0a0a01cc04080650246077c4d58087027635bc07c89010a7a0c14057413b935604ea091c073010203fc0438d59052601cc04080ff00ca382c08180f9010e35644de8f05135603bc15e88a7120214f40f180af1e96179409183d1141a0d7c1bd8290827726f4480853d165503fe07f808081df020426e813b01de049c17986311bca10ac6e7844281df04ec04081911ada03bc0e04191810213740c8909f147906460398081032204ec10781e700e6019404082ab057a3dcc766801d114d079e15e84f91d3904ee040813b1ada37940f981ed03ce0a140818254850b079c2178080827701cc0408087057a019426e89ab108204ec0ef801b213e079c2f2820f008a3b2c20c828509220cda142c9bd164e1392107cd6d010104ee155806500e6029c0408087057a356470581e7041e04ec0818f050246095209dce0b010e296c6c3834701f2356415e81bb05a2351417b82850076122c487813b049a1f92168c5e505f90a162f28284841f17940408e0b00e6019415e82ff0602083c07482d11e0a0952168c2bd0bca0c04751848b121e204c62e41e780e6064626e8510815f16e44b3866b0b42130c36f8a3b14be10ea040c07300ca1efc0398065128601cc1688081032202bc78180651e520b6a057c5e121320d741ad84ad015d064603280731e523cf42fa8f59032214ec85c408180e60194040894283b71414503408180ca01cc48081e71f1e0b447a58f0303b60b4c0408f3c85a714f42fa819083b70b44039806503ce3e3c7a58f0305a617841ad85590c1a12340ed42d380ca01cc480853d03ce3e3c4de819085a301cc032894305a201cc0328a111e520b541698f3d06ae3c0c16dcf591e950b4e29a8f290bea0b4a16ac07300ca284429a8b2d00e6019479482d39eb20642168c07300ca250c039806509ba21040fe81e70556029c5088a8b00ca01cc7c78f550b72388420690b8832341b416d412d857a04b46b6819103da379211ac46f118101ce2ed8e8300e5079629a823480e7176c0f280731ada37940f682bd0a0e39f40c8422f915238a444d41e589ba143c20e90b7210a0794117893505a210c46a8846d05f224ca168c2350a0e106a11ac5c90a8e0ea43908583044e1052117c86503cb143c26e90b7045e0c4c40381e51cfa141c4048303101e108c76b88010b9e17e416841e58bb6143c84284dd216e10c428385f506260794407823509860b1476b8966845f226420e85db0a1e421426e90b70be639f42368507113608bc211808905f214c41698f6b05aa130c3ec42d38bf2221211ac1e5062608d4407422fa10a137485b841d0b7210e443282d3045d10e621885f50dfa1d5444d8fb7114110c64548ff51289106e4078313127908be454889b113a22944508e311f6d01ce2ed8e83045e143c07f8072825b0af420d82df213e408c6c08e67060202a409640ff857a13743dd40738a0e4214155841d09ba07f40398d5101fe10e42188313053624d423e8c8e80e7120c236908509ba42dc15581fd1ec60efc21e843105362a2c57180730626051c49a8119126d01ce2dc8d5700e510f643288990faa228444d8e511e623ba221cc7d50fc6203c26a881481ff23ac42d88a90faa219444c853d0bea03fa218cf6d11c1107644e89390626202a11dc5f5047508be0ef8de5045d106e3e881918322407c78c902283230c0417f8ead03210076158897b003a2b82158c227043a08ac57542ad8a9e17ec15382b1055905465568150882716e429a8364880f17d439f43ad8ce63ada168c4c305a10d962e7854706c90b564b382d51bf90d9625087ee86c7178420d4357858a0d5c6c743058bea285216dc5b909c101ce3f187d51dca203a032c06505b606e42fa807304b20c1439a847f1d2d0c162dc830506321a3442d43058b721a343f143038bc20d5c1b242fd9ee603a4811406589ba01cc16d806505e739dc55942db80e63e842f58f5508f63d8c11782db05c70eb442d412387a20fcc09142db8a7a0d8a117c4dd13bd088e42288f3137e3f0412e406580e60bcc0ea86bd219201942f781df06c6210c39a41d58bd6021c11740f78bd6021c446407380e6141417982bd05b603dc0ea85eb010e070400f82228383179c15e82db03da35b432881c1080e36041814223813a027c1018e6706090756039850505e60af416d81df01ee17ac48781b91d2e1cd438185c107be14ec1718b1281ef0bcc15e82db00e603dc282844281ef0bcc6b68103057a0b6c0ef804501f217ac043807301ee01dc70c8b2f083a16247a582230f9a1f2423c87ca81ef01cc28282f31ada17ac043881d02060af416d81ed03be011407c86bd0bde) (ReplayFast.packedGroup 6 0x1514468414d809636240a6423b809602ec6c4823a82171cac51586868213042c08480451ab108ee018814c821b0db4086423985b23b52111c5b90a6a1cb2087c10f102108562fa85b905f5083e00890d481c30afc48e4081857e0202049c09301c108162508f431d6d07f63fd87f7081a1ffa0f3c06f0c69078634882f083ab151c2e68a350db23c2417384f6839f326c1128afc838314e47de41b9890e0a820cfc1f502e106562a7852f054d053e0088918827f00447a8413b9f1a239a031c0bb00c504de0088131810e3d4208fc11f026a049e008819e823f06a409a8011029e05140938d9b00762c0408f8b80824f04f40088131026a025c0688127023e2ed45ea822716e904c609a803d1b36025c1df8127826a004409e814f028a2fac3a38b80823f120c08ac131025e025c6f0410f909e06bc4f940fb8b7a0d0c39440f7868a03ba01bc4230b9212842378eb7075a180c3aa87570eb61b7437586fb1c6a113c25d8037026e0e5435540c98b761ca2057c45b1c7d02b632386b3089a0fbc42a8ec080bf00c402f820b0176314a04dc09b0fc502860cc819b1df1022e054808a813b06547a7409b8536204204ac66717a9024e53480948117025c1574081923a0a2477940799d8e02a403ac0d5055d01ce85886451ad501964388113113500460088073010201943b28e0f010e080a032c073010201947eb808680cb004403280750a021e9a03ac0110142027425780810406027c049807900ea3a846db849c8103004403287a70a1a03ec3df4073802210b41024011813614040088073057a026c6c6808b0101026e039809b00220704056804503e207f41e340ad857a0b7c0f881f903fa11a204dc01100e6020441f8029011718c4179408180ca02bc73e80118022140400880730116043c07c80810229022e28380868103141c008c0ad0a1602b403981c103e2043c08f80c903be07e4040801102060e6c1e7835f010e20742db80f9011603dc2fa8d3707c228cc111847111ea0774423408b839e17bc09f87350dba2cc40eb808b024d004604385b701f20af430d83df04b206e42fa809b041e004419b834704623d7c19181cf08f2245c7968914810302b42858073015a047c06480a70556021c48689ab03823d9c08781f903e2077c0ea813b02060d7c1e781d70ade29c47d88a970f1202020ebc39f164504ee08f80a70556021c48689ab057a186c480813b13b6272c19b85bb046235042fa835314fd07560f880a7055624344d580f9070a0e3c1af890f0916276c5498948839f287436a8eed13b9049e0e78127166213120e7ca1d03ae049a0e0cde500e5026e2fa890f07be1a044cc809b0a6e14fc18c87ea827724044de80a71396276c2dd825d10a104b646985451e45026e340823b1166266404d412783aa370208fc1f51bc9032628680ad80e602b40438065021e03e40648065015a27fa08ac065019227fa087cd6d00e5032650089e108f2274a056c073015a176c74140ad80ca02b4057c3ab13fd02b62ed812c81170c5c4514089838a09e46da40738276142c039813b0112133c0f781e70a02143419083b51eaa40040e790b904ae103438d80c904ca39bc143408982761404102813b0112179c0939021090a0cec2d982c91b760ecc53381668113081409d850d022a073c7aa8073129602bc08f810f0bc2022477b90b90a6e10340e0863f042a022c05683bd1dee252c53681e10996299c0b581670d4a2be20f0cf031062078210ac40d0a6e2a8c65d8f071c42088445341c19eaa073c85c840d022a08e410a90071e0602b477f411f9eaa0d6468189e8821f04ec286811e815f081409d850d039e3d5423680af03821784142863f077e073c85c840d00e6022477b846d129604541dd83b1050e07dc27482911646043a148c40d0a6e2c8c78189b903c10a1e005882f114d0a160398e6f042a026414386b8838304ec286846d023f045479e90b9039e3d5429b840d0c6e252c7aa89e91e520702057c50d022a0e3c1c8811f2172178429b840d1e7a18dc05789e8822b045450341cf839e284212ad08104d5083e737901f0665047e1ce811e840b4004286813a83fb16bc26681fc82c7375c0b1411f8056047c31f901f060107f62f3839d0d8a00aa0f3c4cf03de13b209dc065061604ea0f1c5f509023e4c23a857d1abd04ee09d80650bb63a0c82a41e18a861e3a0e3c5c9212903fe37386da8103248c42b825d146101ce03280ff0616142c07f80732002019418581c71f420b8c0e785391eaa404c23a85c50bde1cd436e81e11d6a0e140f180811ec61202040c065061617e4525893109964204040836283c711d42e285ef0e6a1b7418a88db1045078617181cf0a723d5480984751e7a3d8c77641c7890a105c00540ff80e601944ff850b00e60784800806513fe252c48090b90a7e12140938f8f1eaa029c508840d038e03fc71040818a0202020f0c07300ca27fc285807314223d544ed89010a723e3c42889430ce20404211846f1bfa229c2cf81e105ad07061b28a108323191c09b413b80ca27fa07fc9bd1f620b141b8407380e63f5c032813b01fe14347f0413b80ca14344f640ff8a1a01cc48381fd0af60aac09d8065091203fa09dc065113d03fe41e893b140223e42de81e10bea0a6c28386fd1c42323c25889f881df14e47398fbc815f)) (q (ReplayFast.packedGroup 6 0xd8400c8d591ade0afc019804114da1bc4054803f0a0a14041de90d507ae019c11080a7197608fc5668a110afe0122033cca317ba0bac4b5403f8152019c098886306c200646ac8007006601045368d6f00fe040c02281df04063d04041850b21aa0f5c50380c1007e15e414b905f01c103062a0854f141a0d54574408386c23d043a78049010602741878a108153019c0988361003235bc00388631ab200cc0208a6d0de201fc0ae8103008a077c1018f410a0e143c3a78049010602743d8884f140a1ed4104854f0aa6155462a8ca3178a3c8c060818306aa36846c38a79139102762fa85470a8a212c4ea8a030b760d5447d81dd1389020e4b4854712c9019e03f813106c200646b7800710c6356401980410206011410190bf142a141c2878a6d06c2218c7a080670e9e0d546c3896d10a628247c38b1e80cf3d0456680491426244c5074041826222a400c813106c235bc03f810310c6356402282030082019c2b881a302aa00140418e1b167609bc1c9408382620d8400c82bf040635bc03f810310c601040338155034600146ac804508520fb42b882970066020c0958cf0810704c40208571052e0a3c1b080191ade218c03385f5063e0d1c0038083155232fc66a8b0f038a02f443888a5053e173412785390e49020e098836100320afc1018d6f00fe040c431804100ce05540d180051ab2011421483ed0255010600c813106c20afc03f8007013a247414b80a901060b1c091805710e201040968507114d020e04180a902620d8400c82bf013a247414b8d6f10c63564019831f000e361c083814921aa0f5c053887f19460bac5ee41498a0e04ae0a488a4820f32fc66a8cf1008206d45ad4083815204c41b08019057e027448e829710c63564019905100ae229c283812d0105027604e80a98a1e142c86a83d7114d02760988361003202740548b3b0a024192054c09d0262218c1b080191ab201fc7a082bf0712080c6b78045039a0f343f480330e9e17a40418381025a295c832409d8262218c1b080191ab23d0401985070e9e020c096850d20c9020e0038cbf181a3764678407f8262218c1b080191ab200cc6b78045057e3d041a380071b36049c04e8749048629b43f087d300fe020c28387dd0fc21d3c3ec85470081020e0ef85030fb214243eb905f032a1f6a03fc01902620d846ac8d6f008a218c6cd8749057e02741218007006629b43e987e1024e080c48e8297008201fc3ee85030be61f642d4854f07261f6a03fc5470a0e1f62020ccbf05d63032019c2a90101006609f850f003204c482d813f1e82001c01986f10a0e1d3c02080830092151c054830712c90106098905b000e01fc4508547197e303417588708067010400c813120b604fc1b0831f000e04ac0838ff900fe05942b8828f0512141c01981498a8e2282083c13f003204ac0038107009104ae0988f410a0e1d3a083c0830262416c09f854701520c1c7ee40a98262416c0418547027e141c49e40839e3e2502019ccbf1906335467880330182071430a824b053d01fe78f886a806732fc6418b8b16b63354678817b006601fa024c03f05123b42020c131033213ec1b3403f997e08846784019827e001c020828f051229b400c8ff9009200fc0418017013f386c119408380820a24041828f003204fc024809f0a1a080204fd0b504c9020e0988041051e0a240038a6d0032218c0fd885b0106093201fc03f013e07ec4d6885a813f42a41344049800e01041448a6d1ff202a409f8e1b1e2100fe022803f04ca072a00cc041015200640128049026a04ac08381488093001c020828914da1f5402484fb11f9012670d813e808304c41b38571033205a412e4007800e010428390b08083001c02090490082001c148821903a604c482d8049201e216c2f985d71baa085c683823d04ae143c4694049843204c4764809f0091072e126885a813f074c1654049800e141c10b4041850e001e10c81d302623d4409382791de604d4764822720ae072c76f8d83000e027c14a84ef19ba2c2468380bd008207cc83083cd00ae236401388df06721544024837919e631a467c4041826208640e98f5104f23bcc76482271b06337476f8cc510b609445a780410565089e7a881310432074c13c8ef31d920a8480782270426026442d8265214e0b82113c76700320a1210cc2191ea2089c153cd830543400c6e14285805209b2113c1d3026208647a882791de60a1476f82a70456089c150428583a604c410c8f5104f23bcc14282a1044e0ab4153cf51026232441538fed02e24352156c1d3026208647a882791de6415c003829516123fb48308056854f32441eb8fec8543074c0988f5104f23bcc5828cdd000e3fb40b8829387ae4352142c1d3026208647a882791de608b46618cdd1baa13e47f68cf1217e0c3c02b8601129e14ac6778327093230c210cc291050a0862148ca771dc5086614885070526089c6ea8cf1026242c466e850f0a1a08644b6896312d22594300821a84330a4c11390b119ba08640548217004a0ba45ee81330bb23b82149c00703a604c46478dd5192a141c8588c91077a143c649857f1e3e25a4509894106923bcc4d04291960a089c1438ae6850b08b41158285191e0a1e2838ede850b141c771427986c236146ac41319aa204c212ec24304b33e6c3f842578a8e) (q (ReplayFast.packedGroup 6 0xae19f811b005600dc7d6402b867e046c3e385f50af6289c22a85b90232084437a81570056286208dc4a103c500de19f85471f6e104c3aa87570eb61a6c36e87370df6046c01b8a19067e104c28689c2806f0cfc250846f084600dc21d832b0975046e2e584750bdd04662dc8376802741a4009410b802204c2083c0111ff10176008805c81ff00441f540ed83e6061a072c011095103460088b3e818b004482c40c18022416a05ec0ed047102e600890be816b00447cd40b380223ea2058c5b9058102be01483828153227400887ed12c1025e2de8341008714e43a140138026010a041c8d3025a0e32033cf9b1ff20c3449240638c4a017a02dcf7d053234fa027c01112d501261118699065100fe28c8b20807700444ae40358022256a015c5cb0942108c23785f50b76391c08c84070e861fbc398818501861bb41f382830da61142011c01104b100661f381e68027132c55a81ef03ee0b341e4802a800f0d1c81d8f7a8003004c00c8131006a3b2400380231b2a050c00040238262004c01a8ec90032001c5848c6502960002003c131002600d476480190e82319408f8001803204c400980351d92000401f8b08800300640038131002600d47648cab009e008c66e8273017a0004632887111521db452882ed1bd630cc0c080630c4a18ac31686bf0cca1a2c0db82a3094a102c81c4023806a006400380231b2a00ea011c05b0032001c0988013006a3b2465582cf18ca012401185eb06222cfc0b48deb0f4101762f58292804700d409880131d9200641678007195631940248b4f016618ac34b802314a20c72011c1311d9200645a78deb0f42008c02e8e1b0496371c6a9404984c63e2c648824b0a4e293a000c0bd04e636546f38beb000230ca01fc019000e1bc401dca5110e100d600c8007007629b401a803f1b2a29440248103020a019c38d407f83ea099a033c7830a1e25ac02b83d704de4354816819f1ad1012601d800714da00d401f8127037e143c03a4035800e006401d8035002604c40d48a6d0f2a012457a822b0296322c848826302d22d0c6f581771841012610e82e7044a253c5738e5b15f60c9c56a8deb048605a43fa403b81f2004c1678019000e04c43a086f1007629443be896d0f0201240688d9b026a257403f8cab18ca2fac10e81831922396c13183b3077a372c5a78cf91a02274405a806680ff01240688019000e1bc45288781026225b4009894f0e820d2c1a6807f18aa08741d983b9077a372c6278c7318da31f4641826306d602e4114407f800e012403f8083016a030c1de8cbb16aa08741318c928107004c00c80070de229444a7813112da0d341a5803b01a2366c4ae81350f021df407c82cf00ce03441dc83bd1b96343c65d8a431a61019e1f186bf0c7a019c34986b706360ee423c8e2317ed01fe3788083018601fc1d98bfc81070ecc1de8d1c80ff004c00c80070de229444a7813112da0d341a5803b009203446cd895d020604d43c0877d01f20b3c033807f0106152c2a989690a0a2dda041c019000e29444ae813112da1e0c07c82cf01060c6c2f583d70c4611e486a849f095205c41d0810c81071a4c34a86470cc6046c10281b680ff04d41f383e50c460c6c4b586930a0e191c4b28de9023603fc07240498032001c3788a510f0204c44b6877d0026253c3a080f9059e0ef4024834b069a01fc6518cbb18aa2f14062895d00ce0f8c1d98cb680ff1e043be80f9059e088462e8bdd19d6030c4ae806707c60ecc6724067827a36a435f84790d260c6a024ccab0442337201fcc55044a2b7201accab044a2c22011c01902622cfc7f687a0802700647798d591ade011400989b704be417c28582aa80270064003801319ba328c17388710032004c66e8007194609fc1738d6f01f20c7c167813114da1d043788c5d17ba25b40c2813d06a21a84325869512ba046c23c831a802735bc18f82cf0032001c0988013006a008c5368221019e1bc40698c5514a22f1465d820d027a25b43c0877d0d4237b434a83e707ca188c18d40238162025c6b78d59008a006476c80eb1c323bcc0e6802b057e001c0988769115221c43b682e714a21bc46ca8d5315ea315422083fd004600fc057849908ba32dc65c872f048e32ca01fccbd0082180422f8cbf196e21bc1f7857b021500d609880070032004c05880971ade35640228ed901d6386477981cd00560afc65582211bb222a45f586f11aa62c241fe8023114200fc02085d908be00d467c84f10e3101061be8460807f1104057849908ba33e467f872f048e33ca009c013044235bc6ac804500323b640758e191de6073401582bf000e04c4454887105ce29440ce8d530046228401f8e1b114d00fe02b8f2d20be23a41ea9018802735bc6ac804500323b6418f82cf000e32ac13a80130bd600fc00c8007195629445e28871031e29b41a88d9b0d4204d434a831a807f067470d8d52802735bc00c8007026200d400990be806b229c4b58a6d0de22942009ce191ade356400c8ef3039a011476c80f9024e0afc01f83fd088204d4075802b06d2077c118800700ae04a474b818704de417c13b87350e76361c27586dd168632cc21d806b006a16842d284250392004c22f8b22802732ac5288bc50efa063c009403f8032001c71f84a914a225ac23c895c8033001c0988f4110c6) (ReplayFast.packedGroup 6 0xd614580c30056021c1978f970baa089410e8ac7159e2aec1f1860b005e2b0c2ae8035157d00ee5e4822515a1006606181a90056021c1978f970a823a5401d8bbd157a08ac0a58bb3041600bc3128629176e1aa400c829d156e12645e0403b818606a4112821d05022b145638abb06d613c401783970f562afc35a86610d82136414e8499159100d615581850a26092c0444031805601e2017ce5b20ca26da004c04d00f6004402880870056015400183b700e611b4004880703fa0bac17782e5010e39f4404802b100a103440c881f10422a3c0514009861a00ec09c830d0056002471a86e10e0e00bc206898b1f96263a017c30d006900b619e85f90085002618680871cfa257a001c0871cfa1f54032846d010e01cc2ea802b1cfa00fc1db832f077e3e5c3ea8003157a2b14563800901f235bc55780a1005a127c33d402d828a11b425d86f70dd600b443d88c5117610d46b2402d959e03e4557846d09e213cc568907f14d60b9c43b8875086a1142004c02b010e0cbc2ea8e7d007e2b1c0398abd114a102c20887d51f2e17fc01681a9035a12d456f802f0eda0022017c28104fe00bc56840098012024427886a315a223b4017ca45158500b604385d5005639f401f88a50faa054c55c86530caa028438186dd0dfe037425d81df093e1fca001c02b114a102c208840d0faa052c0a3814100fa000c5ce8bbd16be4224018836b00c618943138da5171e1acc356874d02f20e2c2e78b250dc21c2c6ba84f70a921d12001c7d5005622940438e7d00061c0c36e80dd005e0184337805e800700ac452840b0822021c37a84bb093e3be40018ba516ca028405f8bd704e6018c5ca806d031a19d40168689162d000e37a84bb0e3e1044001840b081a4224018836b0c4e369435684a3071614d42c182730ee219d203ec02b114a102c20887d5010e0cbc73e8bbf17e22d9c5d3908900621894313866d00be1bd425d849f1df202fc5ec82730e8a2e5c031c0eb0212379a02fc2cf0e061b7406e81df038607a46ac81eb0b2e02ea02ac087009a00ac02883bf07760edc00885d51cfa00fc197807300f611b402f849f1df23a542a08055114a1f5452a80f900c612fc749813d1595018e37a86f90dba187c07185811c6a14d4461405580aa01f405f80cd01a62bcc65a8cb11786052c056806281a708945658b0b05d604f422687f880bf021c026802b00a20efc1dd80110baa39f401f832f00e601ec236805f00aa22943ea8a55097203e437a86f90dba187c06980e390ea22ec45c88b7022614d4071858081bb037459288bb1ca222e2071cbc309e22fea06ec8c51ca2230a069ce35118a22b440d88c28177221c71a888880bf021c026802b00a20efc1dd83b70022175473e803f065e01cc03d846d00fa034c02f88a5034e254a02fc0870a8235ac05f8073019a20bc06e805f044a2b2c58582eb027a13c43fe405f9f2e2bcc65a8cb11786326405d814b07e2060c0f3862900bd0376015825f0555034e026807b08da161401588a5010e004403985d51cfa00fc02683bb077e01f403c810f019b2b6c1128c5280fb2c0c6508bdb044a05043ea407b80223f8a028c50d010d01366a88086809727c44b08117113900de2dc8b288057143c043400f801e2bfc1128c9c801f0884198400d867e12842e585ff0bea11042bd802b0a6e103401b81190a8e152c2a6804b04fa1cc4103872d0e86084425e8477069a1ba434c865d0d9e06c435d800f001a05b419281770312034c1ec842107861272006c4a1005614dc20684410b960cfc01b81190a9615342fa804b04fa1cc410884bd08ee0d3439686990e861b3c0d886bb0bfe15ec2a3865d001e013410386e9063e00341ec83dd02fe0f0c11d86610da6114c06e84211bd61272006c4a1005614dc20684410b960cfc01b81190a9615342fa804b04fa1cc410884bd08ee0d3439686990e861b3c0d886bb0bfe15ec2a3865d001e013410386e90cd60c7c03d807d036605340068051019a034c22280dd1bd62b5c1d78c3e81bb2ffc1d78ace81a7114c10f8618819b17d4250854d0a8e172c2d282b908a6198430b873880a3109c15d80e6809b0cfc18f804d00fa05dc6238deb180e00363208da30cfe00340718237065901361ee8b57047600e4586400f863e11041fc8677009a12bc1ff840300a205dc1ee83850476198400780391615014602880cd1bd6310c31d8c3c819b300c31d8bfa80a3112c6d18c3d01ba05ca026c33f034206940288b99009a1b4c6d1817f001a038c03e90ae80a305d40bb818916d2429c58d404b867e00ac29b840d023215342a584410b96128401b857b0bfe012c1fc80cd035e06c40d58051212612bc54c81a1034a0d245428189150501461ff8403153e2a6c038805106de0762066c4410bfe012c015857b07f20cfc29b840d0232152c2a385cb094200dc5438ef507fe100c54f80cd1535012e19f802b0a6e103408c854d0a96151c22085cb094200dc2bd8aa500962a2447283f707ea2a7455080cd86de23746d5404b835e06c40d5804b07ee0fd454e8aa106de01c417a404b883e398c06980cd152a29f4540804b1b1618a413841198942172c6b040378af617fc28985450fde00dc1fc8405154d00de55583fb154900ae08d803700560cfc18f85f500223fcc30387550232141c511411b8a1a)))) (q (q (ReplayFast.packedGroup 6 0xd448580170046018c2838059008e284c502884f13fa17d40184047853601ac2cd871f0b0e1024023406b9ef627e41048c9a80cf00b450189fb14160794507405980ce016409985d907d10166055812500b1019e72f80ab08b100f60068017007a1224008809e80c723dc5a688fe807b005400f82e1007a3772012c01105ce20ec3ca40158a1a003600f8111004600b401a830f001a00942888a0714c208242e887bf1422285415580a70a8e018465289a30ade35647798d6f057e132c12080450029009601a830f005a0094508405381ee418c4774039820a0dfc13640258046007c00b8035061e28540128035061e27d44ed85bb0bea1efc0938011020a056400083f310a211bc4f48501074a27fc2a0853501ee418c48089a3057e3e141634025803e0b742d882e1006a0c3c6b789a30046276c2dd8a150f7e0034428802503ea07cc4ff83c50a6a0e8c6df9062804b00d41878851003e35bc6f5802300223fb402e828d0c2a2c52006c01f004a178c01a830f005a008c0088e3f1db228444288a151346039400689f4804b00d4187802d142200d41878023142a007c0168511006a0c3c503820914c2004401185e90b7e005c08885f50a8e018401280391362031c09d85bb01dd00e622f85a91ab23bcc6b78e1909d6011408681cd1f7602bc05b8245014e3292012c5471cba071c3ab85a303c1007e011802d006a0c3c02f89431282251428685071276079449e4017802e03a4079806705be03c4016805f00220aac419801d051a18540294017806a017c07480f300ce0b7c0788111004600b419a801700c604fa00bc0f101e60cd401a830d00be03a403382df0fe2005c00f8025005a00e400a826700d21344124808504d501a6741851080730cd400a84e704aa00e4065801c80cf03a407880f501e6005c0128111006a0c3402f833505ba1fc4100812101b200d402f8023005a004403185010bd1018e2df85d7128224f44a28931041201864be82b706923fea02ec02d0556008c01a830f00223fb405381ce809f250c0408fec805b013c2878035061e142c4ff812710a201744d181db057e21440018a150bea00c448082c702462834297802c80bb013c2878035061e276c0018a150bea142c4ff833f0a0a281c05889ca80b7000c008836110c63d0402688fd09f60382027c035061e017c2878942806b00d4285805b00ba013a01ac03500b6034201ac05b009e16dc01a8003002202e44b4805d0bea002c0cf81df11c6077407f405b802200d4001805a805f35640178ef2806b017c00880350fe2053c49685070912042c494850f125e24ac0f2850d124d017e059805f1aa2122405a405f860e004402dc96d0a0e2594008850f0a1a25a40f2896280ab151429684a11306016c3ac82210e4501465568e6a809b0a3c03b83990c99008e0018035026e354424480228087274c4ee821b13a900c61a28030805b131c386870b0e2a1d6471e4013802600443c0830f0ed9004e3c9876d005a1d843b180130ee60d143de806d00d603f40bf86590dbe3a143cc81bb0f3e06bc23e850f09061ed4155829b18b900b60218777005a019c3c04043805a1e043b180130ee60d14036806b00de000c3e180430cb6195c341869920361e1c6ac81df04b614fc3c640438f3e000c3e187bd005a1e043b180130ee60d14036806b00de05f40bf81a901f235bc1b0878700be0ca434f875d0c0e1c4c3cc849f096612d42ec8429090e118468083af02d500b63b180130ee60d143de806d00d61e7c016817d02fe06a407c81b90f32010c0018d6f0eda1f0c3c385f5001a1ed428185090f5600c43d2402d8f7a1e7c3b186590dbe00b43e180030eee1d943c98f0f0f3100b632d87110cb21b7c32f876300261dcc1a285f500c21ebc0288777009a1ef43c985bb0cb61a0c32e876300261dcc1a2806b00de35bc705878703be00b412d87b50a7a01ca028c65b0d06197400987730f7a01ac0378062809b03e43cf8069057a0414081879304de38d474e8798808701b40358763009a1dda009c0130086000c3bb40438f7a01b4035876300861e7c18487610f2637d408086590dbe38d43b287988027004c3e140438026015402880430f023e442478e1c80a3004c036806b0ec61f0c0018777056a1a7432e804d9bea1e4a009c0510f6a1e7c3b1804d0bea1e3435d85370d961b1c3668705146a1a6407d877700e21e1c009840f02c23d1c3d2407180da01bc19f832d0b263bba028c7630bea1ef43c9878d00a21e1c19f807100e714243d2407180e201ac29d838701921b341ed4051809a1e343c987630bea01b4038806b002635c43d287ab0a760e1c2618e7509c61ddc0ef8160809b1ef43d7878d00a201343cf4067860e1db2031cdf90f4a142404b87b480c301c403785330a3a16442fe405f86921e1a02ac0110f09014628787b4809b01c4035806f07b2380428d404380221dea01fc01107ad00ee0ea871c806b004409a80668063130c04740198bf21ca2001c0871fae021c28380028013204418689688007021c008807b009a175403980511cfa00fc1db83bf00aa000c004802b006200640c58ab8803300ac25a8018805700ac1108225158100ae55e822d17710066061802b065e3e5c00c803b006a2efc5de8abd178e0f8c115814b0c162ecc1058bbb005e18a40c2827b176d) (q (ReplayFast.packedGroup 6 0x41840ef8ef31fda2854508800f141a07d46c889fe801b00d41878009002e00540168127000e0a5404c8011003e02340e982791de60034170810520c240540074017803e001c00890572006084a00ac0070022007c009c5070119003e5088a151fda268c4808e3b1419003600f800700220a9a004c035061e0c3402f80030fe2042c2448942800f003400f80070022000c1b08d6f04063d040168035061e1d3c00481030026003a004c01f0006001c0088f41005a1d3c43183611ab200cc01a830d0012205400b880f03ea08242a3809b1949004e00f8003002617c4286802d00d2005a009c50d003e000c00380111e8200b43a7801306c235646b7804510c600cc15f8203002e040c026805b066e176421482770832010424c801a8027007c003801100060d846ac8d6f008a077c43182031e820d1c0168035061e394c081800d0e9e003c286803d0026284c50289fd0bea06540188a0b06aa23fa009c01f000600b4003801106c2218c6ac8e53077e35bc01a830f0406040c0068f410e9e003c00086f10766004c4ee89f708de3abc4f54013803e001c008800306c2218c6ac8e53077e35bc01a830f005a080c081800d1e821d3c007850d00021bc41d9804503be0d1c2e6809d0c0a1d5c3ac870f0c3e0704031801506aa007400c8067009627e402a89e0801f35646b7804503be000c5088a1513b62144288809d0bea16ec53080f71201003600f80070022000c1b08d5903be0afc1a3802d006a0c3c28385011422285442889ff0b9a3644506823f139608544804007806a0c3c02f80071286141c011803500be001c4a2802d12820c3c4a1893d03ca143449d40078046008400980071ade003401a802514a2008c00881670772003c17382e9128e2d7c21b8bbc801f003401a8007004a059c1d9811d0042409416e85ad08ce141c1dc8a510046003c5dd8b7b194e112c21b89ce801f00d410482eb141227544f78e4b13c5001e003802d0e821c6c0074025805a001c1df800f00ea008424481be8043001c0118035061e00440938a1513b60084236815f077e12146b789f501ca3fb41524021806a0c3c0168a11004227fc29a85110046276c2dd8a150b9a001c02f8011004a003c0c9802f01aa372c02790610e4e28342a28638804b003401a8a51005a0084288830f13fe008c50889db142a17343df8127000e0044067874107720ecc6b78fed0052005416e82e109a616b405281df09fe03946c88093141a066c2b34021806a0c3c011802d13b6049c003800d0022008452880250e820ee46b78e1f1fda00a615580a715b10096003800d005a003c0b382ab0326041403f4021824e001c0af83bf1ade384c02e40078046001c09380138a1a141c00b4007804600b401a830f000e1434280813f142228544288a0714c217d41048547055624040538a8d01ed001e006816301f200d4187800713b600840b48a510766004a010c035061e008c50a813f00220efc24289f5001e03940178fed1c51004e01a830f000e21440068163027e04143df8103005a14441f989ff0b72008c50a85f5142214d4236816907720ef4009846508c6373c1d28029092e150400a8ed900a5004e236800d006a047418789ff0b7200b45088023142a07942e685350f7204fc072844b088e004c11082e7012a1cc4017816e8027004c5e18bbb177a2e741f1834f16e1001e0068023005a00d402f80110a0e122401e816914a20ecc08e8021127627f44fc8a010f4e08242a385f5006e03dc47c8015003227842258bbb1d0e001c2b74021801a00d42448169076629440118507007a00b402f80211282284c50287b70bea276401289e70032005401888fe804b11bc4f94021801a00d42448169076629442838023004203143e28a09041227740128015003227ac23789f6804b0034011802d006a0aac481829b17720ba464d4021801a00d42448169076629440118507007a079400e88fb042a271200ec1e500be24f44ea87ad0912005400c89e308de27ba00cc5d90856119a00bc02d006a0c340088009002e2052007c00d006a00ac17582e900b100360068023005a00d41868011001e002440a850d0a0e005e40681e5101d003e0068017005a0044244800f0116386c0994015802a09b40f683cc802b07cc730400f804208c40068507003e00545308023007a003c6b7802502b60062007c02100ee08c400685070912007c00a8a61004600b401a801101f21bc4082800100720074158802905b200640768ed900ce38fc2ec851507fa01041ba84c1093e003c0218a13140a2bc44fe40439a86010c50089cd0866054200cc2b1004600f401a8037022200b400880491ef62ddc0308535008e39444d28b110e0e0062030c669142501261588023005a00d40248a0504120166576822d1935012601e80350092266c4fc8a01041217440304049806a14d402389a514122c4415b80df1c6d011e01a85f503ca267419f8048804b007c01180351ade0b846f58261004a2c5201ec02d109e214c42481e51095008600f800d002a122400b80231de63fac00883d30a0e298401682dd0de2041401c802104de149443786b88043141c244802d0ade019c4aa837306f20f042008268803725540334015803e00f401682ab00221bc400e800d017a00540828ecb06661a040ff81d10042006c15881590002) (ReplayFast.packedGroup 4 0x22942bb89e30a8e3a1a005c025000e00743ea800f00060b3c0d4800b003e005e236816501f2005c44e401f8056006a00bc01f001238a400b400b800e21dc43c8881001621d434981911c510096003800f000600a4012801b005200ae003801d0faa12245284029800e003c0138af70036001c01382eb001e000c35284fb1dea20d422488c90a1e141c452857713c6151c657402790ee21e42378874804b21e443b8e2f110100760038065026a003c00e811f17461d0472a82e0803b003c09a81bb1449003e0088003001e006c1a38ed91ade03ac00e84890211007600d850d00360d1c7798ed920ca143c70d8e3f057e000c1298a7703a600945288835000e000c2b78347003a005c2248e86804b0d1c77990651ab2077c003887910fa005c44f887300a221d200fc00311510076001801d003e2352011c023022a12dc558402394d639545804021825e19f416182de8017001c005401f89de020a00ec5ff0259006e003801a8017002c18e401b914e002e2f5813f002217ac093803f041e015c834800b03f207c400d80270799006e0f881f90006132c834850b0736075c1b64019859e030200bc00711350056003889c801f001c764400d800e041a004c899000f00d41878009002e005450a85cd0022001c0e9801f04f200b414a808d001a))) (q (ReplayFast.packedGroup 3 0x39f4001800106c235bc07c8007001e005411780088003006c003800f0002002c2448005002606940cb86791139004e00081331aa60b0c16e4005877a0014000819701ae06f2002c01b0016143c244800101b60012005c001000e003c3ea867d00460082000c01b0026006c003801d0faa003c0058027000206a4003801d0faa003c00b40018036003c00e80070faa002c000801f116e0094013c48917d500960078b6308da10dc0b383b917c5007e001800f0016005400f8e4b0011007e00388a880030054005800f1746001c00e87d50006057c35284fb00023bd40138bed003e08d4464401f8036000c250850f0a0e) (q (ReplayFast.packedGroup 1 0xe00d80050912006c6a88009000e00442838003114221c4452850d0a8e227c29a803a8013143c00d400580020032001c001003221b2000c0110036) (ReplayFast.packedGroup 0 0x12000c0008007015222942068007112d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20622 : (runProg 6 (evenMask 217) (s20622,get4 s20622 0) p20622).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h84 h94 h96 h100 h109 h110 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u112 := (R u126 (R u110 (R u109 Z2377 109) 110) 126)
  have u106 := (R u126 (R u110 (R u109 Z2380 109) 110) 126)
  have u102 := (R u126 (R u110 (R u109 Z2382 109) 110) 126)
  have u78 := (R u126 (R u110 (R u109 Z2384 109) 110) 126)
  have good : Claims4 f s20622 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4813 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z914 u84 84),(R (R Z5642 u32 32) u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u71 Z2019 71),Z7277,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3231⟩,⟨⟨Z270,(R Z5101 u84 84),Z270,Z270⟩,⟨(R u7 Z1148 7),Z6089,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2261,Z7482,Z2261,Z2261⟩,Z3527⟩,⟨⟨Z459,(R (R Z5245 u32 32) u96 96),Z459,Z459⟩,⟨(R Z1390 u92 92),Z6833,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z7787,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,Z3775⟩,⟨⟨(R u7 Z707 7),Z5475,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),Z7141,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2899 u52 52) u64 64),(R (R Z4319 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4895,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z975 28),(R (R Z5736 u102 102) u112 112),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2083,Z7328,Z2083,Z2083⟩,Z3337⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5122 u32 32) u84 84) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1206 u32 32),Z6661,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2407,Z7583,Z2407,Z2407⟩,Z3609⟩,⟨⟨Z523,Z5308,Z523,Z523⟩,⟨Z1449,Z6919,Z1449,Z1449⟩,⟨Z2761,Z7826,Z2761,Z2761⟩,Z3828⟩,⟨⟨(R u71 Z746 71),(R (R Z5518 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1793 100),Z7191,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u57 Z2945 57),(R (R (R Z4444 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4977 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1067,(R Z5785 u106 106),Z1067,Z1067⟩,⟨Z2189,Z7382,Z2189,Z2189⟩,Z3388⟩,⟨⟨(R u7 Z342 7),(R (R Z5156 u84 84) u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1270 121),Z6753,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2507,Z7638,Z2507,Z2507⟩,Z3663⟩,⟨⟨(R u28 Z554 28),(R (R Z5349 u32 32) u96 96),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u62 Z1518 62),Z6960,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2825,Z3868⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z5599 u32 32) u96 96) u102 102),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u100 Z1866 100),Z7221,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u57 Z3019 57),(R (R Z4466 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5070 u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1108,(R Z5846 u112 112),Z1108,Z1108⟩,⟨Z2236,Z7443,Z2236,Z2236⟩,Z3469⟩,⟨⟨(R u1 Z398 1),(R (R Z5195 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z6793,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R Z2582 u52 52),Z7711,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3712⟩,⟨⟨Z587,(R (R (R Z5436 u32 32) u96 96) u112 112),Z587,Z587⟩,⟨(R Z1601 u96 96),Z7042,(R Z1601 u96 96),(R Z1601 u96 96)⟩,Z2859,(R (R Z3999 u32 32) u96 96)⟩,⟨⟨Z875,(R (R Z5619 u32 32) u96 96),Z875,Z875⟩,⟨(R u7 Z1981 7),Z7247,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3057 121),(R Z4767 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4829 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z926,(R (R Z5646 u32 32) u96 96),Z926,Z926⟩,⟨Z2030,Z7286,Z2030,Z2030⟩,Z3255⟩,⟨⟨(R u7 Z302 7),(R Z5106 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1163 71),Z6337,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2288 100),Z7496,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3546⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5264 u102 102),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u28 Z1397 28),Z6852,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u116 Z2703 116),Z7798,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3782⟩,⟨⟨(R u7 Z716 7),Z5494,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1734 u36 36),Z7166,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u116 Z2911 116),(R (R Z4372 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4919 u78 78) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z982,(R Z5743 u102 102),Z982,Z982⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7340,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,Z3353⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5126 u32 32) u84 84) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z6697,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2426,Z7598,Z2426,Z2426⟩,Z3620⟩,⟨⟨Z535,Z5322,Z535,Z535⟩,⟨Z1469,Z6926,Z1469,Z1469⟩,⟨(R (R Z2770 u118 118) u125 125),Z7834,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3833⟩,⟨⟨Z758,(R Z5536 u102 102),Z758,Z758⟩,⟨Z1817,Z7196,Z1817,Z1817⟩,(R u121 Z2955 121),(R (R Z4450 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4985 u32 32) u78 78) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1075,Z5805,Z1075,Z1075⟩,⟨Z2196,Z7391,Z2196,Z2196⟩,Z3424⟩,⟨⟨(R u71 Z362 71),(R Z5164 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1277 121),Z6758,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2535 121),Z7660,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3672⟩,⟨⟨(R u28 Z562 28),(R Z5377 u106 106),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1566,Z6978,Z1566,Z1566⟩,Z2832,Z3876⟩,⟨⟨Z833,(R (R (R Z5605 u32 32) u96 96) u102 102),Z833,Z833⟩,⟨(R u109 Z1914 109),Z7226,(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R u57 Z3029 57),(R Z4576 u106 106)⟩⟩,⟨⟨⟨Z194,(R (R Z5081 u84 84) u112 112),Z194,Z194⟩,⟨(R (R Z1126 u94 94) u118 118),Z5858,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2240,Z7462,Z2240,Z2240⟩,Z3475⟩,⟨⟨(R u65 Z415 65),(R (R Z5222 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1347 28),Z6806,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u116 Z2590 116),Z7717,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3718⟩,⟨⟨(R Z597 u92 92),(R (R Z5440 u32 32) u96 96),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1659,Z7048,Z1659,Z1659⟩,Z2864,(R (R (R Z4137 u32 32) u84 84) u96 96)⟩,⟨⟨Z885,(R (R Z5623 u32 32) u96 96),Z885,Z885⟩,⟨(R u7 Z1990 7),Z7260,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3069,(R Z4777 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4835 u32 32) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z961,(R (R Z5650 u32 32) u96 96),Z961,Z961⟩,⟨Z2050,Z7293,Z2050,Z2050⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u7 Z317 7),(R Z5112 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),Z6435,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u110 (R u109 Z2328 109) 110),Z7535,(R u110 (R u109 Z2328 109) 110),(R u110 (R u109 Z2328 109) 110)⟩,Z3575⟩,⟨⟨Z493,(R Z5274 u106 106),Z493,Z493⟩,⟨(R u28 Z1404 28),Z6887,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z7809,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3789⟩,⟨⟨(R u7 Z723 7),Z5501,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1754 100),Z7177,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u57 Z2935 57),(R (R (R Z4430 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4935 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R Z5750 u102 102),Z1023,Z1023⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7349,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3373⟩,⟨⟨Z334,(R (R Z5143 u84 84) u102 102),Z334,Z334⟩,⟨(R (R Z1234 u84 84) u96 96),Z6739,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2459,Z7607,Z2459,Z2459⟩,Z3639⟩,⟨⟨Z544,(R (R Z5327 u32 32) u96 96),Z544,Z544⟩,⟨Z1487,Z6933,Z1487,Z1487⟩,⟨(R u62 Z2780 62),Z7845,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3854⟩,⟨⟨Z773,(R Z5549 u106 106),Z773,Z773⟩,⟨(R u116 (R u100 Z1852 100) 116),Z7201,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,(R u121 Z2962 121),(R (R Z4457 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4989 u32 32) u78 78) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,Z5811,Z1079,Z1079⟩,⟨Z2212,Z7414,Z2212,Z2212⟩,Z3430⟩,⟨⟨(R u71 Z366 71),(R Z5183 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1290 28),Z6763,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u121 Z2544 121),Z7672,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3689⟩,⟨⟨(R u28 Z566 28),(R Z5420 u102 102),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1574 u32 32),Z7017,(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2839,Z3880⟩,⟨⟨(R u65 Z847 65),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1931,Z7233,Z1931,Z1931⟩,(R u57 Z3033 57),(R Z4746 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5089 u32 32) u84 84) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),Z5866,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2245,Z7469,Z2245,Z2245⟩,Z3498⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5236 u32 32) u96 96) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1367,Z6812,Z1367,Z1367⟩,⟨Z2632,Z7729,Z2632,Z2632⟩,Z3755⟩,⟨⟨(R u109 Z644 109),(R Z5455 u102 102),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u1 Z1675 1),Z7055,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2873,(R (R Z4147 u84 84) u102 102)⟩,⟨⟨Z899,(R (R (R Z5634 u32 32) u96 96) u112 112),Z899,Z899⟩,⟨(R u7 Z1996 7),Z7265,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u116 Z3105 116),(R (R Z4786 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4856 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z968 u84 84),(R (R Z5715 u102 102) u106 106),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z2055 u36 36),Z7300,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3323⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z5117 u32 32) u84 84) u96 96) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1189,Z6581,Z1189,Z1189⟩,⟨(R u109 Z2336 109),Z7573,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3589⟩,⟨⟨Z517,Z5283,Z517,Z517⟩,⟨(R u28 Z1414 28),Z6911,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2741,Z7820,Z2741,Z2741⟩,Z3806⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1788 u36 36),Z7183,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u57 Z2940 57),(R (R Z4435 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4956 u78 78) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1053,(R Z5777 u106 106),Z1053,Z1053⟩,⟨(R Z2157 u46 46),Z7376,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3382⟩,⟨⟨(R u7 Z338 7),(R (R Z5151 u84 84) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1253 57),Z6749,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7619,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3647⟩,⟨⟨(R u28 Z549 28),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1499 u125 125),Z6941,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u62 Z2787 62),Z3861⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z5582,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z7216,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4461 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5056 u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1100,Z5815,Z1100,Z1100⟩,⟨Z2230,Z7436,Z2230,Z2230⟩,Z3454⟩,⟨⟨(R u71 Z370 71),(R Z5188 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1322,Z6784,Z1322,Z1322⟩,⟨(R u121 Z2551 121),Z7698,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3696⟩,⟨⟨Z576,Z5429,Z576,Z576⟩,⟨Z1595,Z7030,Z1595,Z1595⟩,Z2853,Z3884⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1948 u46 46),Z7241,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 Z3047 121),(R Z4763 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5095 u84 84) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),Z5872,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2252,Z7475,Z2252,Z2252⟩,Z3519⟩,⟨⟨Z440,(R (R Z5241 u32 32) u96 96),Z440,Z440⟩,⟨Z1385,Z6818,Z1385,Z1385⟩,⟨(R u116 Z2643 116),Z7778,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3761⟩,⟨⟨Z657,(R Z5462 u102 102),Z657,Z657⟩,⟨(R u65 Z1698 65),Z7073,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2877,(R (R Z4264 u32 32) u96 96)⟩,⟨⟨Z910,(R (R Z5638 u32 32) u96 96),Z910,Z910⟩,⟨(R u71 Z2012 71),Z7271,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u62 (R u57 Z3131 57) 62),Z4804⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4822,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z916 u84 84),(R (R Z5643 u32 32) u96 96),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u71 Z2021 71),Z7278,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z294 u78 78),(R (R (R Z5102 u32 32) u84 84) u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1149 7),Z6213,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2276 100),Z7485,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3531⟩,⟨⟨Z469,(R (R Z5246 u32 32) u96 96),Z469,Z469⟩,⟨(R Z1391 u92 92),Z6834,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u116 Z2697 116),Z7788,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3776⟩,⟨⟨(R u7 Z710 7),Z5476,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1706,Z7144,Z1706,Z1706⟩,(R (R Z2900 u52 52) u64 64),(R (R Z4320 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z4908 u32 32) u78 78) u84 84) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z976,(R Z5738 u102 102),Z976,Z976⟩,⟨(R u57 Z2086 57),Z7336,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3341⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5123 u32 32) u84 84) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1207 u32 32),Z6675,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2408,Z7584,Z2408,Z2408⟩,Z3610⟩,⟨⟨Z525,Z5310,Z525,Z525⟩,⟨Z1458,Z6920,Z1458,Z1458⟩,⟨(R (R Z2766 u118 118) u125 125),Z7829,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3829⟩,⟨⟨(R u71 Z748 71),(R (R Z5519 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1794 100),Z7193,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u57 Z2946 57),(R (R Z4446 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z4980 u32 32) u78 78) u96 96) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1070,(R Z5786 u106 106),Z1070,Z1070⟩,⟨Z2190,Z7383,Z2190,Z2190⟩,Z3390⟩,⟨⟨(R u7 Z343 7),(R Z5159 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1271 121),Z6755,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2509 57),Z7639,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3665⟩,⟨⟨(R u28 Z556 28),(R (R Z5350 u32 32) u96 96),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u62 Z1519 62),Z6967,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2826,Z3873⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5602 u32 32) u96 96) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,Z7222,Z1871,Z1871⟩,(R u57 Z3020 57),(R (R Z4467 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z5071 u84 84),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1114,(R Z5848 u112 112),Z1114,Z1114⟩,⟨Z2237,Z7456,Z2237,Z2237⟩,Z3471⟩,⟨⟨(R u1 Z401 1),(R (R Z5209 u32 32) u96 96),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1341,Z6795,Z1341,Z1341⟩,⟨Z2585,Z7713,Z2585,Z2585⟩,Z3713⟩,⟨⟨(R Z593 u92 92),(R (R Z5437 u32 32) u96 96),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1602 u96 96),Z7044,(R Z1602 u96 96),(R Z1602 u96 96)⟩,Z2860,(R (R (R Z4071 u32 32) u78 78) u96 96)⟩,⟨⟨Z877,(R (R Z5620 u32 32) u96 96),Z877,Z877⟩,⟨(R u7 Z1984 7),Z7257,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3058 121),(R (R Z4771 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4831 u32 32) u96 96) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z938,(R (R Z5647 u32 32) u96 96),Z938,Z938⟩,⟨Z2038,Z7287,Z2038,Z2038⟩,Z3257⟩,⟨⟨(R u7 Z304 7),(R (R Z5108 u84 84) u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),Z6359,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2291 u106 106) u112 112),Z7497,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,Z3550⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R Z5265 u102 102),(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨(R u28 Z1398 28),Z6864,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u116 (R u100 Z2704 100) 116),Z7802,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,Z3784⟩,⟨⟨(R u7 Z719 7),Z5496,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1735 u36 36),Z7169,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u116 Z2923 116),(R (R (R Z4426 u32 32) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4924 u32 32) u78 78) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 Z984 28),(R Z5744 u102 102),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u121 Z2123 121),Z7342,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3355⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5138 u84 84) u102 102) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1230 u84 84) u96 96),Z6705,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u109 Z2439 109),Z7601,(R u109 Z2439 109),(R u109 Z2439 109)⟩,Z3632⟩,⟨⟨Z540,Z5324,Z540,Z540⟩,⟨Z1470,Z6927,Z1470,Z1470⟩,⟨(R Z2771 u125 125),Z7836,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3835⟩,⟨⟨Z762,(R Z5542 u106 106),Z762,Z762⟩,⟨(R u116 (R u100 Z1847 100) 116),Z7197,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R u121 Z2956 121),(R (R Z4451 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4986 u32 32) u78 78) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,Z5808,Z1076,Z1076⟩,⟨Z2198,Z7392,Z2198,Z2198⟩,Z3425⟩,⟨⟨(R u71 Z363 71),(R (R Z5176 u84 84) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),Z6759,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2538 121),Z7666,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3674⟩,⟨⟨(R u28 Z563 28),(R Z5380 u106 106),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1568,Z6985,Z1568,Z1568⟩,Z2833,Z3877⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5606 u32 32) u96 96) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1920 u102 102),Z7227,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u57 Z3030 57),Z4608⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5085 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5860,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2241,Z7463,Z2241,Z2241⟩,Z3483⟩,⟨⟨(R u65 Z418 65),Z5229,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1349 28),Z6807,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u116 Z2602 116),Z7723,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3719⟩,⟨⟨(R Z598 u92 92),(R (R Z5441 u32 32) u96 96),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u1 Z1663 1),Z7049,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2865,(R (R (R Z4138 u32 32) u84 84) u96 96)⟩,⟨⟨Z888,(R (R Z5624 u32 32) u96 96),Z888,Z888⟩,⟨(R u7 Z1992 7),Z7261,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3071,Z4781⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4836 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z964 u84 84),(R (R Z5651 u32 32) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2051 u36 36),Z7294,(R Z2051 u36 36),(R Z2051 u36 36)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u71 Z318 71),(R Z5113 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),Z6519,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u110 (R u109 Z2330 109) 110),Z7557,(R u110 (R u109 Z2330 109) 110),(R u110 (R u109 Z2330 109) 110)⟩,Z3581⟩,⟨⟨Z503,(R Z5275 u106 106),Z503,Z503⟩,⟨(R u28 Z1408 28),Z6888,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2719,Z7811,Z2719,Z2719⟩,Z3801⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5510 u32 32) u96 96) u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1763 u102 102) u106 106),Z7179,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u57 Z2937 57),(R (R (R Z4431 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4939 u32 32) u78 78) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1032,(R Z5758 u106 106),Z1032,Z1032⟩,⟨Z2138,Z7366,Z2138,Z2138⟩,Z3375⟩,⟨⟨(R u7 Z335 7),(R (R Z5145 u84 84) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,Z6743,Z1235,Z1235⟩,⟨Z2461,Z7608,Z2461,Z2461⟩,Z3642⟩,⟨⟨Z545,(R (R (R Z5341 u32 32) u96 96) u102 102),Z545,Z545⟩,⟨(R (R Z1495 u94 94) u125 125),Z6937,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u62 Z2781 62),Z7847,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3858⟩,⟨⟨(R Z779 u32 32),(R Z5552 u112 112),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z7202,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R u121 Z2963 121),(R (R Z4458 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4990 u32 32) u78 78) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,Z5812,Z1082,Z1082⟩,⟨Z2215,Z7418,Z2215,Z2215⟩,Z3433⟩,⟨⟨(R u71 Z367 71),(R Z5184 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1299 28),Z6764,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u121 Z2547 121),Z7678,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3690⟩,⟨⟨Z568,(R Z5421 u106 106),Z568,Z568⟩,⟨(R Z1578 u32 32),Z7021,(R Z1578 u32 32),(R Z1578 u32 32)⟩,Z2842,Z3881⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1934,Z7237,Z1934,Z1934⟩,(R u57 Z3034 57),(R Z4753 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5091 u84 84) u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),Z5868,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2246,Z7470,Z2246,Z2246⟩,Z3501⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1378,Z6813,Z1378,Z1378⟩,⟨Z2633,Z7772,Z2633,Z2633⟩,Z3756⟩,⟨⟨(R Z646 u78 78),(R (R Z5457 u102 102) u112 112),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1692 65),Z7059,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2874,(R (R Z4203 u32 32) u96 96)⟩,⟨⟨Z907,(R (R (R Z5635 u32 32) u96 96) u112 112),Z907,Z907⟩,⟨(R u7 Z1997 7),Z7266,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128),Z4794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4863 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z971,(R Z5721 u102 102),Z971,Z971⟩,⟨(R u100 Z2062 100),Z7302,(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z3326⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5118 u32 32) u84 84) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1195,Z6633,Z1195,Z1195⟩,⟨(R u109 Z2339 109),Z7579,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3591⟩,⟨⟨Z518,Z5300,Z518,Z518⟩,⟨(R (R u28 Z1417 28) u32 32),Z6912,(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,⟨Z2743,Z7822,Z2743,Z2743⟩,Z3823⟩,⟨⟨(R u71 Z740 71),(R (R Z5515 u32 32) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1789 u36 36),Z7187,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u57 Z2942 57),(R (R (R Z4441 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4966 u32 32) u78 78) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1054,(R Z5781 u106 106),Z1054,Z1054⟩,⟨(R Z2159 u46 46),Z7377,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3384⟩,⟨⟨(R u7 Z339 7),(R (R Z5152 u84 84) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1254 57),Z6750,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7623,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3649⟩,⟨⟨Z551,(R (R Z5346 u32 32) u96 96),Z551,Z551⟩,⟨(R u62 Z1507 62),Z6942,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u62 Z2789 62),Z3862⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),Z5583,(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z7218,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4462 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5060 u32 32) u84 84) u96 96),Z141,Z141⟩,⟨Z1101,Z5816,Z1101,Z1101⟩,⟨Z2233,Z7437,Z2233,Z2233⟩,Z3455⟩,⟨⟨Z386,(R Z5189 u84 84),Z386,Z386⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z6788,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2556,Z7700,Z2556,Z2556⟩,Z3707⟩,⟨⟨Z577,(R (R (R Z5432 u32 32) u96 96) u102 102),Z577,Z577⟩,⟨Z1597,Z7033,Z1597,Z1597⟩,Z2854,Z3885⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1949 u46 46),Z7243,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u121 Z3048 121),(R Z4764 u84 84)⟩⟩,⟨⟨⟨Z265,(R Z5097 u84 84),Z265,Z265⟩,⟨(R u7 Z1143 7),Z6015,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2254,Z7478,Z2254,Z2254⟩,Z3521⟩,⟨⟨Z452,(R (R Z5242 u32 32) u96 96),Z452,Z452⟩,⟨Z1387,Z6825,Z1387,Z1387⟩,⟨(R u116 Z2646 116),Z7779,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3762⟩,⟨⟨Z663,(R (R Z5466 u106 106) u112 112),Z663,Z663⟩,⟨(R u65 Z1700 65),Z7098,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2878,Z4315⟩,⟨⟨(R Z911 u84 84),(R (R Z5639 u32 32) u96 96),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u71 Z2013 71),Z7273,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 Z3192 62),(R Z4806 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4827 u32 32) u96 96) u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,(R (R Z5644 u32 32) u96 96),Z917,Z917⟩,⟨(R u71 Z2023 71),Z7283,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z5104 u84 84) u102 102),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u71 Z1158 71),Z6273,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u100 Z2277 100),Z7487,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3534⟩,⟨⟨Z480,(R (R Z5258 u102 102) u106 106),Z480,Z480⟩,⟨(R Z1392 u92 92),Z6835,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z7791,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,Z3778⟩,⟨⟨(R u7 Z713 7),Z5479,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,Z7157,Z1712,Z1712⟩,(R (R Z2903 u52 52) u64 64),Z4367⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4911 u78 78) u84 84) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z978 28),(R Z5740 u102 102),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u57 Z2093 57),Z7338,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3351⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5124 u32 32) u84 84) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1212,Z6677,Z1212,Z1212⟩,⟨Z2409,Z7587,Z2409,Z2409⟩,Z3611⟩,⟨⟨Z526,(R (R Z5314 u32 32) u96 96),Z526,Z526⟩,⟨Z1459,Z6923,Z1459,Z1459⟩,⟨(R (R Z2767 u118 118) u125 125),Z7831,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3830⟩,⟨⟨(R u71 Z749 71),(R (R Z5520 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1799 100),Z7194,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u57 Z2947 57),(R (R Z4447 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z4981 u32 32) u78 78) u96 96) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1072,(R Z5799 u112 112),Z1072,Z1072⟩,⟨Z2191,Z7388,Z2191,Z2191⟩,Z3405⟩,⟨⟨(R u7 Z344 7),(R Z5160 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1274 121),Z6756,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2512 57),Z7656,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3670⟩,⟨⟨(R u28 Z558 28),(R (R Z5351 u32 32) u96 96),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u62 Z1520 62),Z6975,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2827,Z3874⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5603 u32 32) u96 96) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1894,Z7223,Z1894,Z1894⟩,(R u57 Z3021 57),(R (R Z4468 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R (R Z5075 u32 32) u84 84) u96 96),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1123 u94 94),(R Z5849 u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2238,Z7457,Z2238,Z2238⟩,Z3472⟩,⟨⟨(R u1 Z402 1),(R Z5211 u102 102),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u28 Z1344 28),Z6801,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R Z2586 u52 52),Z7714,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3715⟩,⟨⟨(R Z595 u92 92),(R (R Z5438 u32 32) u96 96),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1603 u96 96),Z7045,(R Z1603 u96 96),(R Z1603 u96 96)⟩,Z2862,(R (R (R Z4072 u32 32) u78 78) u96 96)⟩,⟨⟨Z879,(R (R Z5621 u32 32) u96 96),Z879,Z879⟩,⟨(R u7 Z1986 7),Z7258,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3059 121),(R Z4774 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4832 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z940,(R (R Z5648 u32 32) u96 96),Z940,Z940⟩,⟨Z2044,Z7289,Z2044,Z2044⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u7 Z314 7),(R Z5109 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),Z6405,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u110 (R u109 Z2323 109) 110),Z7508,(R u110 (R u109 Z2323 109) 110),(R u110 (R u109 Z2323 109) 110)⟩,Z3566⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5266 u102 102),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u28 Z1402 28),Z6875,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u116 (R u100 Z2706 100) 116),Z7804,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,Z3786⟩,⟨⟨(R u7 Z720 7),Z5497,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1736 u36 36),Z7173,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R (R Z2928 u118 118) u128 128),(R (R (R Z4427 u32 32) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4931 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z987 28),(R Z5747 u102 102),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u121 Z2125 121),Z7346,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3357⟩,⟨⟨(R u71 Z332 71),(R (R Z5139 u84 84) u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1231 u84 84),Z6731,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u109 Z2441 109),Z7602,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3633⟩,⟨⟨Z541,Z5325,Z541,Z541⟩,⟨Z1472,Z6931,Z1472,Z1472⟩,⟨(R u62 Z2774 62),Z7839,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3839⟩,⟨⟨Z765,(R (R Z5544 u106 106) u112 112),Z765,Z765⟩,⟨(R u116 (R u100 Z1850 100) 116),Z7198,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,(R u121 Z2957 121),(R (R Z4452 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4987 u32 32) u78 78) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,Z5809,Z1077,Z1077⟩,⟨Z2207,Z7394,Z2207,Z2207⟩,Z3427⟩,⟨⟨(R u71 Z364 71),(R Z5180 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1280 121),Z6760,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2541 121),Z7668,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3675⟩,⟨⟨Z564,Z5409,Z564,Z564⟩,⟨Z1569,Z6988,Z1569,Z1569⟩,Z2834,Z3878⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5607 u32 32) u96 96) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,Z7229,Z1925,Z1925⟩,(R u57 Z3031 57),Z4720⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5087 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5863,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2242,Z7464,Z2242,Z2242⟩,Z3489⟩,⟨⟨(R u65 Z421 65),Z5231,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1350 28),Z6809,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7726,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3722⟩,⟨⟨Z599,(R (R Z5442 u32 32) u96 96),Z599,Z599⟩,⟨(R u1 Z1666 1),Z7052,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2866,(R (R (R Z4139 u32 32) u84 84) u96 96)⟩,⟨⟨Z895,(R (R (R Z5632 u32 32) u96 96) u112 112),Z895,Z895⟩,⟨(R u7 Z1993 7),Z7262,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u28 Z3081 28),Z4782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4837 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R (R Z5652 u32 32) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2052 u36 36),Z7296,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3318⟩,⟨⟨(R u71 Z319 71),(R Z5114 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),Z6521,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u109 Z2332 109),Z7563,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3583⟩,⟨⟨Z514,Z5280,Z514,Z514⟩,⟨(R u28 Z1409 28),Z6892,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2735,Z7814,Z2735,Z2735⟩,Z3803⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1779,Z7180,Z1779,Z1779⟩,(R u57 Z2938 57),(R (R (R Z4432 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4947 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1044,(R (R Z5771 u106 106) u112 112),Z1044,Z1044⟩,⟨Z2145,Z7370,Z2145,Z2145⟩,Z3376⟩,⟨⟨(R u7 Z336 7),(R (R Z5146 u84 84) u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1242 57),Z6744,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2463,Z7613,Z2463,Z2463⟩,Z3644⟩,⟨⟨Z546,(R (R (R Z5342 u32 32) u96 96) u106 106),Z546,Z546⟩,⟨(R (R Z1496 u94 94) u125 125),Z6938,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u62 Z2783 62),Z7850,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3859⟩,⟨⟨Z780,(R Z5566 u112 112),Z780,Z780⟩,⟨(R u116 (R u100 Z1856 100) 116),Z7206,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4459 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5016 u78 78) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,Z5813,Z1088,Z1088⟩,⟨Z2220,Z7419,Z2220,Z2220⟩,Z3439⟩,⟨⟨(R u71 Z368 71),(R Z5186 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z1302 28),Z6775,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u121 Z2548 121),Z7684,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3691⟩,⟨⟨Z573,(R Z5424 u112 112),Z573,Z573⟩,⟨Z1591,Z7027,Z1591,Z1591⟩,Z2843,Z3882⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1937,Z7239,Z1937,Z1937⟩,(R u121 Z3045 121),(R (R (R Z4755 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5092 u84 84) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),Z5869,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2248,Z7473,Z2248,Z2248⟩,Z3505⟩,⟨⟨(R u65 Z428 65),(R (R Z5238 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1381,Z6814,Z1381,Z1381⟩,⟨(R Z2634 u52 52),Z7775,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3759⟩,⟨⟨Z653,(R Z5458 u102 102),Z653,Z653⟩,⟨(R u65 Z1694 65),Z7068,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2875,(R (R Z4262 u32 32) u96 96)⟩,⟨⟨Z908,(R (R (R Z5636 u32 32) u96 96) u112 112),Z908,Z908⟩,⟨(R u71 Z2007 71),Z7267,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4800 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4865 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 Z972 28),(R Z5722 u102 102),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u100 Z2075 100),Z7304,(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z3333⟩,⟨⟨(R u71 Z324 71),(R (R (R (R Z5120 u32 32) u84 84) u96 96) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1201,Z6641,Z1201,Z1201⟩,⟨(R (R u109 Z2347 109) u125 125),Z7580,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3595⟩,⟨⟨Z519,Z5301,Z519,Z519⟩,⟨(R u28 Z1418 28),Z6916,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2744,Z7823,Z2744,Z2744⟩,Z3826⟩,⟨⟨(R u71 Z742 71),(R (R Z5516 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1790 u36 36),Z7189,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u57 Z2943 57),(R (R (R Z4442 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4973 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1056,(R Z5782 u106 106),Z1056,Z1056⟩,⟨(R Z2161 u46 46),Z7378,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3385⟩,⟨⟨(R u7 Z340 7),(R (R Z5154 u84 84) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1265 121),Z6751,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7627,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3651⟩,⟨⟨(R u28 Z552 28),(R (R Z5347 u32 32) u96 96),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u62 Z1509 62),Z6945,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u62 Z2790 62),Z3863⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z5586,(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z7219,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4463 u32 32) u96 96)⟩⟩,⟨⟨⟨Z162,(R (R Z5062 u84 84) u102 102),Z162,Z162⟩,⟨Z1102,(R Z5841 u112 112),Z1102,Z1102⟩,⟨Z2234,Z7440,Z2234,Z2234⟩,Z3456⟩,⟨⟨Z387,(R Z5191 u84 84),Z387,Z387⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6789,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2560,Z7701,Z2560,Z2560⟩,Z3708⟩,⟨⟨Z583,(R (R (R Z5433 u32 32) u96 96) u106 106),Z583,Z583⟩,⟨Z1598,Z7038,Z1598,Z1598⟩,Z2855,Z3886⟩,⟨⟨Z859,(R (R (R Z5616 u32 32) u96 96) u106 106),Z859,Z859⟩,⟨(R Z1950 u46 46),Z7244,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u121 Z3055 121),(R Z4765 u84 84)⟩⟩,⟨⟨⟨Z267,(R Z5098 u84 84),Z267,Z267⟩,⟨(R u7 Z1145 7),Z6017,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2255,Z7479,Z2255,Z2255⟩,Z3522⟩,⟨⟨Z453,(R (R Z5243 u32 32) u96 96),Z453,Z453⟩,⟨(R Z1388 u92 92),Z6830,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u116 Z2648 116),Z7781,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3763⟩,⟨⟨(R Z676 u46 46),(R Z5468 u106 106),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u65 Z1701 65),Z7119,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2881,(R (R Z4317 u32 32) u96 96)⟩,⟨⟨(R Z912 u84 84),(R (R Z5640 u32 32) u96 96),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u71 Z2016 71),Z7274,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R u62 (R Z3194 u46 46) 62) u64 64),Z4808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4828 u32 32) u96 96) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z921,(R (R Z5645 u32 32) u96 96),Z921,Z921⟩,⟨Z2024,Z7284,Z2024,Z2024⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z5105 u84 84) u106 106),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u71 Z1161 71),Z6329,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2278,Z7490,Z2278,Z2278⟩,Z3545⟩,⟨⟨(R Z487 u78 78),(R Z5262 u102 102),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u28 Z1396 28),Z6838,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z7793,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,Z3780⟩,⟨⟨(R u7 Z714 7),(R Z5488 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1729,Z7163,Z1729,Z1729⟩,(R (R Z2904 u52 52) u64 64),(R (R Z4371 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4912 u78 78) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z981 28),(R Z5741 u102 102),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u57 Z2099 57),Z7339,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3352⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5125 u32 32) u84 84) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1224,Z6685,Z1224,Z1224⟩,⟨(R Z2423 u45 45),Z7597,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3613⟩,⟨⟨Z529,Z5321,Z529,Z529⟩,⟨Z1461,Z6925,Z1461,Z1461⟩,⟨(R (R Z2769 u118 118) u125 125),Z7833,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3831⟩,⟨⟨(R u71 Z751 71),(R (R Z5532 u102 102) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1805,Z7195,Z1805,Z1805⟩,(R u57 Z2948 57),(R (R Z4448 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4982 u32 32) u78 78) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1073,Z5803,Z1073,Z1073⟩,⟨Z2194,Z7389,Z2194,Z2194⟩,Z3422⟩,⟨⟨(R u71 Z361 71),(R Z5163 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),Z6757,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2518 57),Z7659,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3671⟩,⟨⟨(R u28 Z560 28),(R Z5370 u102 102),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1553,Z6976,Z1553,Z1553⟩,Z2830,Z3875⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5604 u32 32) u96 96) u102 102),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1897 u45 45),Z7224,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u57 Z3022 57),(R Z4547 u102 102)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5077 u84 84) u102 102),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5850 u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2239,Z7458,Z2239,Z2239⟩,Z3473⟩,⟨⟨Z410,Z5220,Z410,Z410⟩,⟨(R u28 Z1346 28),Z6802,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u116 Z2589 116),Z7715,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3716⟩,⟨⟨(R Z596 u92 92),(R (R Z5439 u32 32) u96 96),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1604 u96 96),Z7046,(R Z1604 u96 96),(R Z1604 u96 96)⟩,Z2863,(R Z4124 u84 84)⟩,⟨⟨Z882,(R (R Z5622 u32 32) u96 96),Z882,Z882⟩,⟨(R u7 Z1987 7),Z7259,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3060 121),Z4775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4833 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z958,(R (R Z5649 u32 32) u96 96),Z958,Z958⟩,⟨Z2046,Z7291,Z2046,Z2046⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u7 Z316 7),(R Z5111 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),Z6419,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u110 (R u109 Z2325 109) 110),Z7518,(R u110 (R u109 Z2325 109) 110),(R u110 (R u109 Z2325 109) 110)⟩,Z3570⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z5268 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u28 Z1403 28),Z6880,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u116 (R u100 Z2709 100) 116),Z7808,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,Z3787⟩,⟨⟨(R u7 Z722 7),Z5500,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1741 100),Z7175,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u57 Z2933 57),(R (R (R Z4428 u32 32) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4933 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z993 u52 52),(R Z5749 u102 102),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7348,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3372⟩,⟨⟨(R u71 Z333 71),(R (R Z5142 u84 84) u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1233 u84 84) u96 96),Z6733,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R Z2452 u112 112),Z7604,(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3635⟩,⟨⟨Z543,Z5326,Z543,Z543⟩,⟨Z1485,Z6932,Z1485,Z1485⟩,⟨(R u62 Z2777 62),Z7843,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3840⟩,⟨⟨Z771,(R Z5547 u106 106),Z771,Z771⟩,⟨(R u100 Z1851 100),Z7199,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u121 Z2961 121),(R (R Z4455 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4988 u32 32) u78 78) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1078,Z5810,Z1078,Z1078⟩,⟨Z2210,Z7407,Z2210,Z2210⟩,Z3428⟩,⟨⟨(R u71 Z365 71),(R Z5181 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1288,Z6761,Z1288,Z1288⟩,⟨(R u121 Z2542 121),Z7669,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3677⟩,⟨⟨(R u28 Z565 28),(R (R Z5418 u32 32) u96 96),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1571,Z7005,Z1571,Z1571⟩,Z2836,Z3879⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1928,Z7231,Z1928,Z1928⟩,(R u57 Z3032 57),(R (R (R Z4738 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5088 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,Z5864,Z1129,Z1129⟩,⟨Z2243,Z7467,Z2243,Z2243⟩,Z3495⟩,⟨⟨(R u65 Z422 65),Z5233,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1351 28),Z6810,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2613,Z7727,Z2613,Z2613⟩,Z3754⟩,⟨⟨(R u109 Z641 109),(R (R Z5454 u102 102) u106 106),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u1 Z1672 1),Z7054,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2872,(R (R (R Z4140 u32 32) u84 84) u96 96)⟩,⟨⟨Z897,(R (R (R Z5633 u32 32) u96 96) u112 112),Z897,Z897⟩,⟨(R u7 Z1995 7),Z7264,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3092 u52 52) u64 64),Z4783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4855 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u84 84),(R (R Z5714 u102 102) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2053 u36 36),Z7298,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3319⟩,⟨⟨(R u71 Z320 71),(R (R (R (R Z5116 u32 32) u84 84) u96 96) u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),Z6529,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u109 Z2334 109),Z7567,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3585⟩,⟨⟨Z515,Z5282,Z515,Z515⟩,⟨(R u28 Z1410 28),Z6909,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2740,Z7818,Z2740,Z2740⟩,Z3805⟩,⟨⟨(R u71 Z736 71),(R (R Z5512 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1787 u36 36),Z7181,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u57 Z2939 57),(R (R Z4434 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4953 u32 32) u78 78) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1046,(R Z5775 u106 106),Z1046,Z1046⟩,⟨Z2151,Z7372,Z2151,Z2151⟩,Z3378⟩,⟨⟨(R u7 Z337 7),(R (R Z5148 u84 84) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),Z6748,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2472,Z7614,Z2472,Z2472⟩,Z3645⟩,⟨⟨Z547,(R (R Z5343 u32 32) u96 96),Z547,Z547⟩,⟨(R (R Z1498 u94 94) u125 125),Z6940,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u62 Z2786 62),Z3860⟩,⟨⟨(R Z783 u32 32),Z5573,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z7215,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4460 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5054 u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1098,Z5814,Z1098,Z1098⟩,⟨Z2222,Z7429,Z2222,Z2222⟩,Z3451⟩,⟨⟨(R u71 Z369 71),(R Z5187 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1313,Z6776,Z1313,Z1313⟩,⟨(R u121 Z2550 121),Z7697,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3694⟩,⟨⟨Z574,Z5425,Z574,Z574⟩,⟨Z1592,Z7028,Z1592,Z1592⟩,Z2852,Z3883⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1945 u46 46),Z7240,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u121 Z3046 121),(R Z4762 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5093 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),Z5871,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2249,Z7474,Z2249,Z2249⟩,Z3512⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1384,Z6817,Z1384,Z1384⟩,⟨(R Z2635 u52 52),Z7777,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3760⟩,⟨⟨Z654,(R Z5459 u102 102),Z654,Z654⟩,⟨(R u65 Z1695 65),Z7069,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2876,(R (R Z4263 u32 32) u96 96)⟩,⟨⟨Z909,(R (R (R Z5637 u32 32) u96 96) u112 112),Z909,Z909⟩,⟨(R u71 Z2010 71),Z7268,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 (R u57 Z3129 57) 62),(R Z4802 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4891,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z973,(R Z5723 u102 102),Z973,Z973⟩,⟨(R (R Z2080 u102 102) u112 112),Z7306,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,Z3335⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5121 u32 32) u84 84) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1203 u32 32),Z6653,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2401,Z7582,Z2401,Z2401⟩,Z3596⟩,⟨⟨Z522,Z5307,Z522,Z522⟩,⟨Z1447,Z6918,Z1447,Z1447⟩,⟨Z2758,Z7824,Z2758,Z2758⟩,Z3827⟩,⟨⟨(R u71 Z745 71),(R (R Z5517 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1792 100),Z7190,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u57 Z2944 57),(R (R (R Z4443 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4975 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1058,(R Z5784 u106 106),Z1058,Z1058⟩,⟨(R Z2162 u46 46),Z7380,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3386⟩,⟨⟨(R u7 Z341 7),(R (R Z5155 u84 84) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1268 121),Z6752,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7629,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3661⟩,⟨⟨Z553,(R (R Z5348 u32 32) u96 96),Z553,Z553⟩,⟨(R u62 Z1510 62),Z6955,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u62 Z2792 62),Z3866⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R (R (R Z5598 u32 32) u96 96) u102 102) u106 106),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z7220,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,Z3018,(R (R Z4464 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5066 u84 84) u112 112),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1103,(R Z5845 u112 112),Z1103,Z1103⟩,⟨Z2235,Z7441,Z2235,Z2235⟩,Z3458⟩,⟨⟨(R u1 Z389 1),(R Z5192 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6790,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R Z2581 u52 52),Z7708,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3710⟩,⟨⟨Z585,(R (R Z5434 u32 32) u96 96),Z585,Z585⟩,⟨(R Z1600 u96 96),Z7040,(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2856,(R (R Z3998 u32 32) u96 96)⟩,⟨⟨Z864,(R (R (R Z5618 u32 32) u96 96) u112 112),Z864,Z864⟩,⟨Z1977,Z7245,Z1977,Z1977⟩,(R u121 Z3056 121),(R Z4766 u84 84)⟩⟩,⟨⟨⟨Z268,(R Z5100 u84 84),Z268,Z268⟩,⟨(R u7 Z1146 7),Z6059,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2258,Z7480,Z2258,Z2258⟩,Z3524⟩,⟨⟨Z456,(R (R Z5244 u32 32) u96 96),Z456,Z456⟩,⟨(R Z1389 u92 92),Z6831,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2665,Z7783,Z2665,Z2665⟩,Z3764⟩,⟨⟨(R Z677 u46 46),(R Z5471 u106 106),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u65 Z1703 65),Z7124,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2888,(R (R Z4318 u32 32) u96 96)⟩,⟨⟨(R Z913 u84 84),(R (R Z5641 u32 32) u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2018 71),Z7275,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3211,Z4810⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20622 ok20622)
