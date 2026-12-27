import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s22969 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 954857684640038952) (lf 155653) (lf 155653)) (node (lf 1062946280693858444) (lf 8486511185782886891584) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430150867) (lf 7453205263087864905748) (lf 14430150867) (lf 14430150867)) (lf 7986667575)) (node (node (lf 385035) (lf 1008926169741606952) (lf 385035) (lf 385035)) (node (lf 8120639543) (lf 8265105231896812109908) (lf 8120639543) (lf 8120639543)) (node (lf 66526963769429) (lf 7453313356075991760928) (lf 66526963769429) (lf 66526963769429)) (lf 3195173)) (node (node (lf 981886983818403986) (lf 9150638997438796218412) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 46734412161093) (lf 5903624711100845686792) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338081) (lf 8781623053369664536624) (lf 6510338081) (lf 6510338081)) (lf 3490133)) (node (node (lf 10773348921001831055364) (lf 7896107285733515526202) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14564270217) (lf 5534689831825006821388) (lf 14564270217) (lf 14564270217)) (lf 2040037) (lf 918820090991149084))) (node (node (node (lf 1089541) (lf 1116992771199516712) (lf 1089541) (lf 1089541)) (node (lf 12953460909) (lf 9150503904843137646664) (lf 12953460909) (lf 12953460909)) (node (lf 119311307530437) (lf 7969714098252183502870) (lf 119311307530437) (lf 119311307530437)) (lf 1933532)) (node (node (lf 10403094675) (lf 8043600165833586163756) (lf 10403094675) (lf 10403094675)) (node (lf 1414164371814563866) (lf 8634112170965712289876) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 136904298930377) (lf 7674593222366639472676) (lf 136904298930377) (lf 136904298930377)) (lf 3522861)) (node (node (lf 121506572181645) (lf 8486367065097252634678) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907571875973) (lf 6051252706886319079432) (lf 125907571875973) (lf 125907571875973)) (lf 1859683) (lf 3424613)) (node (node (lf 15436406946) (lf 8265105217603160948794) (lf 15436406946) (lf 15436406946)) (node (lf 128657491845314) (lf 5682272791614206427148) (lf 128657491845314) (lf 128657491845314)) (lf 1941739) (lf 8633895967397272535068))) (node (node (node (lf 13221798021) (lf 1008911876090232872) (lf 13221798021) (lf 13221798021)) (node (lf 12416606357) (lf 8634058121173113978952) (lf 12416606357) (lf 12416606357)) (node (lf 52232775720983) (lf 7453313350578433622038) (lf 52232775720983) (lf 52232775720983)) (lf 3318163)) (node (node (lf 10256777044238822162438) (lf 8633941012189639344172) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1581247) (lf 8412724223781565628506) (lf 1581247) (lf 1581247)) (node (lf 999920078253867162) (lf 6789194543922755797030) (lf 999920078253867162) (lf 999920078253867162)) (lf 3277119)) (node (node (lf 999903581619568790) (lf 7896161326730020814902) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 98531217821735768226848774) (lf 6494001586253917896712) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1876069) (lf 3309935)) (node (node (lf 10920724719606218129416) (lf 7822320312737077985344) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 121510062301325) (lf 7969687071156861091852) (lf 121510062301325) (lf 121510062301325)) (lf 1958119) (lf 8265042150715703230492))) (node (node (node (lf 1638537) (lf 1008918473160097832) (lf 1638537) (lf 1638537)) (node (lf 93696104703966975552176150) (lf 9150539935839179931724) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8191327264458147414166) (lf 7969714100451206758426) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326223)) (node (node (lf 3825377289) (lf 8265096202707324796972) (lf 3825377289) (lf 3825377289)) (node (lf 4765294659) (lf 9150639028225121796196) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034775) (lf 7969903258232626429990) (lf 53332690034775) (lf 53332690034775)) (lf 3457353)) (node (node (lf 6644129827) (lf 8634085132875273601078) (lf 6644129827) (lf 6644129827)) (node (lf 48933166948361) (lf 7969822176946659196936) (lf 48933166948361) (lf 48933166948361)) (lf 16040911075) (lf 3187075)) (node (node (lf 26941055131661) (lf 8265096213702441074752) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 7453313345080875483148) (lf 6375989319) (lf 6375989319)) (lf 811059) (lf 9150566931048665137180)))) (node (node (node (node (lf 286731) (lf 1035922479140667432) (lf 286731) (lf 286731)) (node (lf 7449485359) (lf 8634103152771341254720) (lf 7449485359) (lf 7449485359)) (node (lf 14698602707) (lf 6494001592850987663380) (lf 14698602707) (lf 14698602707)) (lf 2023655)) (node (node (lf 5435957261) (lf 1035951066443415592) (lf 5435957261) (lf 5435957261)) (node (lf 8120639529) (lf 9150548947436481200212) (lf 8120639529) (lf 8120639529)) (node (lf 8120901717) (lf 7969876233336327274528) (lf 8120901717) (lf 8120901717)) (lf 3211559)) (node (node (lf 15944730714125) (lf 7822257256844736544822) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926090784102505085681668) (lf 7969660047360073564168) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025212121) (lf 7969876246530466807864) (lf 123710025212121) (lf 123710025212121)) (lf 3424599)) (node (node (lf 11611185285) (lf 8486403096093294919738) (lf 11611185285) (lf 11611185285)) (node (lf 50032947060803) (lf 6124985642184786214924) (lf 50032947060803) (lf 50032947060803)) (lf 1925227) (lf 1026906483658653724))) (node (node (node (lf 2483134469) (lf 954865381221548072) (lf 2483134469) (lf 2483134469)) (node (lf 3691405347) (lf 8412670170690432434248) (lf 3691405347) (lf 3691405347)) (node (lf 117112149942421) (lf 6789140491931134230550) (lf 117112149942421) (lf 117112149942421)) (lf 16040845503)) (node (node (lf 1220629) (lf 7379535393577343860780) (lf 1220629) (lf 1220629)) (node (lf 104466155454618) (lf 8412697199984778100822) (lf 104466155454618) (lf 104466155454618)) (node (lf 1117012018962530504) (lf 6789194542823244169252) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3359031)) (node (node (lf 990878240020267148) (lf 7822320307239519846454) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182341) (lf 7231844327605877866504) (lf 125908377182341) (lf 125908377182341)) (lf 6913024067) (lf 3359079)) (node (node (lf 31338833174565) (lf 8412697184591615311930) (lf 31338833174565) (lf 31338833174565)) (node (lf 42336231399437) (lf 6272568601973985820684) (lf 42336231399437) (lf 42336231399437)) (lf 1941733) (lf 9150422815860589019164))) (node (node (node (lf 581639) (lf 918844280247222312) (lf 581639) (lf 581639)) (node (lf 12349489300) (lf 8634085142770878251080) (lf 12349489300) (lf 12349489300)) (node (lf 52232641372183) (lf 7453367393773962166294) (lf 52232641372183) (lf 52232641372183)) (lf 3383707)) (node (node (lf 1543675913) (lf 7896107278036934131756) (lf 1543675913) (lf 1543675913)) (node (lf 1581121) (lf 8486529214475047567450) (lf 1581121) (lf 1581121)) (node (lf 15101305051) (lf 7231952430489609371686) (lf 15101305051) (lf 15101305051)) (lf 3547567)) (node (node (lf 6509830173) (lf 8634031089679745056822) (lf 6509830173) (lf 6509830173)) (node (lf 1035945575462789314) (lf 7674593206973476683784) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1603336999258325028) (lf 3391859)) (node (node (lf 58827831877675) (lf 8412616123096857378880) (lf 58827831877675) (lf 58827831877675)) (node (lf 8117504253868195217548) (lf 7305631306099873546252) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16040960177) (lf 8043699236229295472668))) (node (node (node (lf 614411) (lf 963886874261880872) (lf 614411) (lf 614411)) (node (lf 101717107859607) (lf 8265123241897275113548) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 7969759136447480545306) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490073)) (node (node (lf 5972959241) (lf 8265105209906579554348) (lf 5972959241) (lf 5972959241)) (node (lf 13356277955) (lf 5903588682303826657288) (lf 13356277955) (lf 13356277955)) (node (lf 15101321435) (lf 7453313361573549899818) (lf 15101321435) (lf 15101321435)) (lf 3244363)) (node (node (lf 12013838499) (lf 9150611981338590085174) (lf 12013838499) (lf 12013838499)) (node (lf 119310502125765) (lf 7674728314962298044424) (lf 119310502125765) (lf 119310502125765)) (lf 16040911015) (lf 1053942375476805639)) (node (node (lf 1351106279510458380) (lf 9150539929242110165056) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 53331750395977) (lf 5903633724897170210836) (lf 53331750395977) (lf 53331750395977)) (lf 2023635) (lf 9150593952646429409308)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864791188308672552) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449468967) (lf 9150639008433912496192) (lf 7449468967) (lf 7449468967)) (node (lf 8043744303020015894674) (lf 7674674278363839266836) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16577781943)) (node (node (lf 3288604689) (lf 1053967664244621352) (lf 3288604689) (lf 3288604689)) (node (lf 136902151184567) (lf 9150566961834990714964) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120901705) (lf 7969930276531855818784) (lf 8120901705) (lf 8120901705)) (lf 3326247)) (node (node (lf 1279038238836817932) (lf 8633913996089433210934) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111478853827) (lf 6493929528659879837704) (lf 117111478853827) (lf 117111478853827)) (node (lf 123709890961569) (lf 7674737355146901635140) (lf 123709890961569) (lf 123709890961569)) (lf 3473755)) (node (node (lf 1026915284114751620) (lf 8633995063081749282874) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 7010429357724455305228) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1630361895557480490) (lf 7822194192156302082076))) (node (node (node (lf 10000343173) (lf 1026922976333217832) (lf 10000343173) (lf 10000343173)) (node (lf 1499315) (lf 8043744296414825070664) (lf 1499315) (lf 1499315)) (node (lf 121510330671253) (lf 6789149499130388987926) (lf 121510330671253) (lf 121510330671253)) (lf 15973728446)) (node (node (lf 14295408787) (lf 9150422824656682041388) (lf 14295408787) (lf 14295408787)) (node (lf 1564735) (lf 8634085150467459645526) (lf 1564735) (lf 1564735)) (node (lf 52232909840411) (lf 7969822192339821985828) (lf 52232909840411) (lf 52232909840411)) (lf 3522871)) (node (node (lf 1564833) (lf 8412616117599299239990) (lf 1564833) (lf 1564833)) (node (lf 8412670170696942895236) (lf 6125057697579801018376) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15369789635) (lf 3539303)) (node (node (lf 31338833174537) (lf 8634085135074296856634) (lf 31338833174537) (lf 31338833174537)) (node (lf 1495237412451287052) (lf 7453160222693544607756) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 15906676909) (lf 8412580074508629049372))) (node (node (node (lf 2751602697) (lf 1008916274136809512) (lf 2751602697) (lf 2751602697)) (node (lf 1499191) (lf 9150611991234194735176) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 7674755344256643710998) (lf 119311441748167) (lf 119311441748167)) (lf 3195149)) (node (node (lf 3825475607) (lf 8633977040986658373676) (lf 3825475607) (lf 3825475607)) (node (lf 106115691389089) (lf 9150639022727563657306) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101305045) (lf 7969822193439333613606) (lf 15101305045) (lf 15101305045)) (lf 3293509)) (node (node (lf 12953329821) (lf 8486466144289054965814) (lf 12953329821) (lf 12953329821)) (node (lf 44535120453701) (lf 6789194527430081380360) (lf 44535120453701) (lf 44535120453701)) (lf 15906676933) (lf 3539315)) (node (node (lf 129205167022243) (lf 7822338327135587500096) (lf 129205167022243) (lf 129205167022243)) (node (lf 8707854109071898083468) (lf 6272640659568023879692) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1941713) (lf 7896161312436369653788))) (node (node (node (lf 80999653353768227677749252) (lf 1035944469373550632) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9076626847213796245654) (lf 8634085144969901506636) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882133) (lf 7969732118148251156512) (lf 66526426882133) (lf 66526426882133)) (lf 3391773)) (node (node (lf 10330573028833030750216) (lf 9150566939844758159404) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 13624729795) (lf 6789032397843495747592) (lf 13624729795) (lf 13624729795)) (node (lf 14967070935) (lf 7969876238833885413418) (lf 14967070935) (lf 14967070935)) (lf 3178833)) (node (node (lf 15235080355) (lf 7379562422871689527354) (lf 15235080355) (lf 15235080355)) (node (lf 119310502125705) (lf 7969885227341442498568) (lf 119310502125705) (lf 119310502125705)) (lf 131407143526599) (lf 900825483422728199)) (node (node (lf 130303739125925) (lf 8486466149786613104704) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027432137) (lf 7969669061156398088212) (lf 14027432137) (lf 14027432137)) (lf 1728691) (lf 8634112140179386712092)))) (node (node (node (node (lf 1335443) (lf 963870381587218472) (lf 1335443) (lf 1335443)) (node (lf 35737416605737) (lf 8265060189303468556360) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531272257522515988) (lf 7674755343157132083220) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 16712130745)) (node (node (lf 1543675923) (lf 1117021358502264872) (lf 1543675923) (lf 1543675923)) (node (lf 34638576050203) (lf 9150593983432754987092) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622509769) (lf 6494001601647080685604) (lf 123709622509769) (lf 123709622509769)) (lf 3522857)) (node (node (lf 121506572230805) (lf 7822284278442500816950) (lf 121506572230805) (lf 121506572230805)) (node (lf 125908377182403) (lf 7674521149379438624776) (lf 125908377182403) (lf 125908377182403)) (node (lf 1013431976714764448) (lf 8781560015069509140550) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3342687)) (node (node (lf 88858040197222780681601030) (lf 8412670162993851039802) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119860459299010) (lf 7674512144379207122956) (lf 119860459299010) (lf 119860459299010)) (lf 1071986469458690250) (lf 7379517370382741323804))) (node (node (node (lf 11074117765) (lf 918839882200645672) (lf 11074117765) (lf 11074117765)) (node (lf 12550856883) (lf 9150548940839411433544) (lf 12550856883) (lf 12550856883)) (node (lf 990909030104334484) (lf 7969759134248457289750) (lf 990909030104334484) (lf 990909030104334484)) (lf 794689)) (node (node (lf 954848892909928580) (lf 8043645201829859950636) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1432179320012849198) (lf 9150611998930776129622) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1558297154224209946) (lf 7969930278730879074340) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3440955)) (node (node (lf 1826971) (lf 8265060179407863906358) (lf 1826971) (lf 1826971)) (node (lf 43435608825923) (lf 7231862342004387381256) (lf 43435608825923) (lf 43435608825923)) (lf 15504007331) (lf 3457387)) (node (node (lf 31339370061833) (lf 9150611983537613340730) (lf 31339370061833) (lf 31339370061833)) (node (lf 121509793849541) (lf 7231817308207136849932) (lf 121509793849541) (lf 121509793849541)) (lf 1648378493358686254) (lf 7527172387765978988572))) (node (node (node (lf 1122436) (lf 1117002666804314152) (lf 1122436) (lf 1122436)) (node (lf 34638307581975) (lf 8043735291414593568844) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415303) (lf 6789122479731647971354) (lf 135804250415303) (lf 135804250415303)) (lf 3211535)) (node (node (lf 5973155863) (lf 8633995055385167888428) (lf 5973155863) (lf 5973155863)) (node (lf 106115624272032) (lf 8634112177562782056544) (lf 106115624272032) (lf 106115624272032)) (node (lf 14832803997) (lf 7674728331454972461094) (lf 14832803997) (lf 14832803997)) (lf 3227975)) (node (node (lf 123158188531868) (lf 8412697182392592056374) (lf 123158188531868) (lf 123158188531868)) (node (lf 44535120453641) (lf 7969786148149640167432) (lf 44535120453641) (lf 44535120453641)) (lf 61029808136231) (lf 3424633)) (node (node (lf 1053944578930204834) (lf 8633995066380284166208) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7449747535) (lf 6789167508031340363788) (lf 7449747535) (lf 7449747535)) (lf 130857723101360) (lf 8043744272225569259548))) (node (node (node (lf 112160656171140) (lf 1008923970718318632) (lf 112160656171140) (lf 112160656171140)) (node (lf 4362543159) (lf 8634112166567665778764) (lf 4362543159) (lf 4362543159)) (node (lf 66526426882121) (lf 7969741125347505913888) (lf 66526426882121) (lf 66526426882121)) (lf 3522845)) (node (node (lf 12550643867) (lf 9150593961442522431532) (lf 12550643867) (lf 12550643867)) (node (lf 15235375299) (lf 7674476113383164837896) (lf 15235375299) (lf 15235375299)) (node (lf 1843297) (lf 7674728336952530599984) (lf 1843297) (lf 1843297)) (lf 3375445)) (node (node (lf 1351717) (lf 8633941019886220738618) (lf 1351717) (lf 1351717)) (node (lf 119310502109321) (lf 7969930263337716285448) (lf 119310502109321) (lf 119310502109321)) (lf 9076870067985174806694) (lf 819740897712603164)) (node (node (lf 792728653582860428) (lf 8412697187890150195264) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 7969687075554907602964) (lf 1728595) (lf 1728595)) (lf 8121147479) (lf 837764092583575592))))) (node (node (node (node (node (lf 286725) (lf 963864884028997672) (lf 286725) (lf 286725)) (node (lf 3288719403) (lf 8634085138372831739968) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 7674566191972782178324) (lf 14698586323) (lf 14698586323)) (lf 2040055)) (node (node (lf 9961593105863934033926) (lf 1026940568519524392) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 4362543145) (lf 8412679184486756958292) (lf 4362543145) (lf 4362543145)) (node (lf 6510288981) (lf 7674674284960909033504) (lf 6510288981) (lf 6510288981)) (lf 3260709)) (node (node (lf 1286173) (lf 7084387493895012302902) (lf 1286173) (lf 1286173)) (node (lf 55530505183301) (lf 6124985639985762959368) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510288977) (lf 7305793459875714990136) (lf 6510288977) (lf 6510288977)) (lf 3539285)) (node (node (lf 11611185315) (lf 8043681238323460374586) (lf 11611185315) (lf 11611185315)) (node (lf 7969930299079227113608) (lf 5682263784414951669772) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1876169) (lf 954848888546983964))) (node (node (node (lf 872488965) (lf 864793387331960872) (lf 872488965) (lf 872488965)) (node (lf 12886352044) (lf 7896161336625625464904) (lf 12886352044) (lf 12886352044)) (node (lf 119311307530389) (lf 6125057705276382412822) (lf 119311307530389) (lf 119311307530389)) (lf 16577847519)) (node (node (lf 12013707411) (lf 8264961094718503436332) (lf 12013707411) (lf 12013707411)) (node (lf 1414162721943142426) (lf 9150621005030519259220) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9150593986187843240136) (lf 7969741127546529169444) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3178801)) (node (node (lf 720662262378037388) (lf 8633941017687197483062) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125908377247941) (lf 6125039683181291503624) (lf 125908377247941) (lf 125908377247941)) (lf 6913040483) (lf 3457381)) (node (node (lf 126456052375714) (lf 8412679170193105797178) (lf 126456052375714) (lf 126456052375714)) (node (lf 1679437) (lf 5903633720499123699724) (lf 1679437) (lf 1679437)) (lf 15906726117) (lf 9150404801462079504412))) (node (node (node (lf 73735) (lf 1026926274868150312) (lf 73735) (lf 73735)) (node (lf 12013838485) (lf 9150566955237920948296) (lf 12013838485) (lf 12013838485)) (node (lf 48934106488855) (lf 7674674279463350894614) (lf 48934106488855) (lf 48934106488855)) (lf 3326211)) (node (node (lf 14429905047) (lf 9150449846254446313516) (lf 14429905047) (lf 14429905047)) (node (lf 12819325111) (lf 8486511200076538052698) (lf 12819325111) (lf 12819325111)) (node (lf 999920078253801626) (lf 7305703377987562766374) (lf 999920078253801626) (lf 999920078253801626)) (lf 3309887)) (node (node (lf 1318945) (lf 8043735279319965663286) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 6789149491433807593480) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 195719848542276) (lf 3342703)) (node (node (lf 1400875) (lf 7896107289032050409536) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 6272613637970259607564) (lf 121509793800333) (lf 121509793800333)) (lf 16040943847) (lf 8412616103305648078876))) (node (node (node (lf 106507) (lf 1026932871938015272) (lf 106507) (lf 106507)) (node (lf 93696104730989123407757334) (lf 8043744298613848326220) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571222) (lf 6789149501329412243482) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227927)) (node (node (lf 5972860937) (lf 8412670155297269645356) (lf 5972860937) (lf 5972860937)) (node (lf 5033730115) (lf 9150639029324633423974) (lf 5033730115) (lf 5033730115)) (node (lf 1576312652513886286) (lf 7969930279830390702118) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 3490121)) (node (node (lf 87650737709102135901454371) (lf 9150593966940080570422) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 48933703852041) (lf 7969849198544423469064) (lf 48933703852041) (lf 48933703852041)) (lf 15504007367) (lf 3219847)) (node (node (lf 24741897609229) (lf 8412670166292385923136) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 7674674273965792755724) (lf 7449731143) (lf 7449731143)) (lf 679987) (lf 8412724189696705167388)))) (node (node (node (node (lf 286739) (lf 1053936877918584872) (lf 286739) (lf 286739)) (node (lf 3154468903) (lf 9150611986836148224064) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 6789149498030877360148) (lf 14430134467) (lf 14430134467)) (lf 2023639)) (node (node (lf 2214731785) (lf 1053965465221333032) (lf 2214731785) (lf 2214731785)) (node (lf 11511308769138242404392) (lf 8265123246295321624660) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 66526963769417) (lf 7674737335355692335136) (lf 66526963769417) (lf 66526963769417)) (lf 3227943)) (node (node (lf 18143888187405) (lf 7896044233139708969014) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926681079912863791333380) (lf 5903633718300100444168) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025212113) (lf 7674737348549831868472) (lf 123710025212113) (lf 123710025212113)) (lf 3359067)) (node (node (lf 15369347237) (lf 8633977048683239768122) (lf 15369347237) (lf 15369347237)) (node (lf 58829979623499) (lf 6272559594774731063308) (lf 58829979623499) (lf 58829979623499)) (lf 61030076604459) (lf 1116978477548240924))) (node (node (node (lf 4630618117) (lf 963872580610506792) (lf 4630618117) (lf 4630618117)) (node (lf 3691405331) (lf 8486457146985404858440) (lf 3691405331) (lf 3691405331)) (node (lf 121510599237829) (lf 7010501420816051503126) (lf 121510599237829) (lf 121510599237829)) (lf 16510730462)) (node (node (lf 46731190509587) (lf 7527109346167288709164) (lf 46731190509587) (lf 46731190509587)) (node (lf 104466155389082) (lf 9150566962934502342742) (lf 104466155389082) (lf 104466155389082)) (node (lf 1117015867454570696) (lf 7305703376888051138596) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3408183)) (node (node (lf 990879889489035404) (lf 7896107283534492270646) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8412670172896167502018) (lf 7305631303900850290696) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 6913024035) (lf 3408231)) (node (node (lf 22542605918217) (lf 9150566947541339553850) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 6493929530858903093260) (lf 44535388872717) (lf 44535388872717)) (lf 1941709) (lf 7379562406379015110684))) (node (node (node (lf 1122313) (lf 954873077803057192) (lf 1122313) (lf 1122313)) (node (lf 101167016476820) (lf 9150593976835685220424) (lf 101167016476820) (lf 101167016476820)) (node (lf 103367511432038939215151174) (lf 7674728322658879438870) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3178761)) (node (node (lf 3825393685) (lf 8043681230626878980140) (lf 3825393685) (lf 3825393685)) (node (lf 35738356162593) (lf 9150612001129799385178) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832853205) (lf 7305739406784581795878) (lf 14832853205) (lf 14832853205)) (lf 3178821)) (node (node (lf 53330676293661) (lf 9150539923744552026166) (lf 53330676293661) (lf 53330676293661)) (node (lf 126458200129735) (lf 7969741112153366380552) (lf 126458200129735) (lf 126458200129735)) (lf 195719848296484) (lf 3424627)) (node (node (lf 90067113590792198824411146) (lf 8486403099391829803072) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707800064226900869260) (lf 7674566187574735667212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1958097) (lf 8412634117704157593628))) (node (node (node (lf 1155085) (lf 981901273039798312) (lf 1155085) (lf 1155085)) (node (lf 105015642841255) (lf 9150566957436944203852) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 7969822186842263846938) (lf 1777753) (lf 1777753)) (lf 3522841)) (node (node (lf 5973155873) (lf 9150548925446248644652) (lf 5973155873) (lf 5973155873)) (node (lf 13624713411) (lf 6051162634893771505672) (lf 13624713411) (lf 13624713411)) (node (lf 15101321435) (lf 7969822195638356869162) (lf 15101321435) (lf 15101321435)) (lf 3391821)) (node (node (lf 15235063971) (lf 8634112154473037873206) (lf 15235063971) (lf 15235063971)) (node (lf 13490512069) (lf 7969876220142187741192) (lf 13490512069) (lf 13490512069)) (lf 16577781959) (lf 1053942375476805643)) (node (node (lf 1351104630041640972) (lf 8043744292016778559552) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 101553310987325458780586000) (lf 6124994653782087483412) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2023603) (lf 8486529180390187106332)))) (node (node (node (node (lf 1204357) (lf 900819985864507432) (lf 1204357) (lf 1204357)) (node (lf 7449600047) (lf 7822338331533634011208) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 7969822183543728963604) (lf 1744981) (lf 1744981)) (lf 2039929)) (node (node (lf 5436088337) (lf 1117018059967332392) (lf 5436088337) (lf 5436088337)) (node (lf 16711688377) (lf 8412724220483030745172) (lf 16711688377) (lf 16711688377)) (node (lf 123709622509781) (lf 8191291205416773091360) (lf 123709622509781) (lf 123709622509781)) (lf 3375401)) (node (node (lf 1279039888305586188) (lf 9150422830154240180278) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125907571876035) (lf 6789077433839769534472) (lf 125907571876035) (lf 125907571876035)) (node (lf 123709890896033) (lf 7969885260326791331908) (lf 123709890896033) (lf 123709890896033)) (lf 3490139)) (node (node (lf 1368103) (lf 9150503897146556252218) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 7231790286609372577804) (lf 120410282221763) (lf 120410282221763)) (lf 131407411962059) (lf 8412490002516081475612))) (node (node (node (lf 11074084997) (lf 1053944574500093992) (lf 11074084997) (lf 11074084997)) (node (lf 1532083) (lf 8265105225299742343240) (lf 1532083) (lf 1532083)) (node (lf 990910679573217476) (lf 7453232285785140805654) (lf 990910679573217476) (lf 990910679573217476)) (lf 135255903944894)) (node (node (lf 10537312389) (lf 7379562415175108132908) (lf 10537312389) (lf 10537312389)) (node (lf 35738356244535) (lf 9150593984532266614870) (lf 35738356244535) (lf 35738356244535)) (node (lf 50033349713947) (lf 7453367401470543560740) (lf 50033349713947) (lf 50033349713947)) (lf 3277113)) (node (node (lf 1826977) (lf 8633977046484216512566) (lf 1826977) (lf 1826977)) (node (lf 8412670172895966150788) (lf 6272631650169745866760) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15369789603) (lf 3359083)) (node (node (lf 31339370061861) (lf 9150593969139103825978) (lf 31339370061861) (lf 31339370061861)) (node (lf 114912724082885) (lf 7674521151578461880332) (lf 114912724082885) (lf 114912724082885)) (lf 15906480301) (lf 8486367050803601473564))) (node (node (node (lf 4899086345) (lf 1026930672914726952) (lf 4899086345) (lf 4899086345)) (node (lf 34638441930791) (lf 8634112164368642523208) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441748119) (lf 7969903249436533407766) (lf 119311441748119) (lf 119311441748119)) (lf 3244301)) (node (node (lf 5972959255) (lf 9150485875051465343020) (lf 5972959255) (lf 5972959255)) (node (lf 106115691323553) (lf 8486529217773582450784) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101305037) (lf 8191183122324250886182) (lf 15101305037) (lf 15101305037)) (lf 3342661)) (node (node (lf 15100813469) (lf 8634040096878999814198) (lf 15100813469) (lf 15100813469)) (node (lf 48933166964805) (lf 7231916385199915925512) (lf 48933166964805) (lf 48933166964805)) (lf 15369543845) (lf 3252619)) (node (node (lf 102266125508770) (lf 8043699256020504772672) (lf 102266125508770) (lf 102266125508770)) (node (lf 5436465227) (lf 6789149493632830849036) (lf 5436465227) (lf 5436465227)) (lf 1941681) (lf 8412670146501176623132))) (node (node (node (lf 81000833945388945089052676) (lf 1053958868151468072) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9076653868811560468630) (lf 9150593979034708475980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401685) (lf 6494001599448057430048) (lf 5973401685) (lf 5973401685)) (lf 3440925)) (node (node (lf 1269787) (lf 8412724198492798189612) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 7231754255613330292744) (lf 14161600707) (lf 14161600707)) (node (lf 14967070935) (lf 7969903260431649685546) (lf 14967070935) (lf 14967070935)) (lf 3211601)) (node (node (lf 12013887651) (lf 8265006138411358617658) (lf 12013887651) (lf 12013887651)) (node (lf 13490512009) (lf 8191246156226359771144) (lf 13490512009) (lf 13490512009)) (lf 131407143526567) (lf 900825483422728203)) (node (node (lf 97318390243469) (lf 8634040102376557953088) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206733) (lf 7231817312605183361044) (lf 15101206733) (lf 15101206733)) (lf 135255098540210) (lf 9150620974244193681436)))) (node (node (node (node (lf 1597587) (lf 981884780365135912) (lf 1597587) (lf 1597587)) (node (lf 26941055115281) (lf 8412634141893413404744) (lf 26941055115281) (lf 26941055115281)) (node (lf 1531270608053633044) (lf 6272586621870053474326) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 16711884985)) (node (node (lf 1812127763) (lf 7084369473998944649260) (lf 1812127763) (lf 1812127763)) (node (lf 32439015923739) (lf 8486529211176512684116) (lf 32439015923739) (lf 32439015923739)) (node (lf 136904298930391) (lf 6789149506826970382372) (lf 136904298930391) (lf 136904298930391)) (lf 3309867)) (node (node (lf 88521223348365) (lf 7896071254737473241142) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111747322053) (lf 7969669054559328321544) (lf 117111747322053) (lf 117111747322053)) (node (lf 1013431976714698912) (lf 7969930297422576746566) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3514795)) (node (node (lf 88859811084653856798556166) (lf 8634031091878768312378) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128656552321218) (lf 7969660049559096819724) (lf 128656552321218) (lf 128656552321218)) (lf 1071986469458690218) (lf 7822239228152575868956))) (node (node (node (lf 13221601413) (lf 954868679756480552) (lf 13221601413) (lf 13221601413)) (node (lf 12550824099) (lf 8265123239698251857992) (lf 12550824099) (lf 12550824099)) (node (lf 990910679573102740) (lf 7453277321781414592534) (lf 990910679573102740) (lf 990910679573102740)) (lf 3162371)) (node (node (lf 1237015) (lf 8265006130714777223212) (lf 1237015) (lf 1237015)) (node (lf 12953575611) (lf 8634112172065223917654) (lf 12953575611) (lf 12953575611)) (node (lf 1558295504352788506) (lf 8191327236412815376420) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3473723)) (node (node (lf 1564823) (lf 8412634131997808754742) (lf 1564823) (lf 1564823)) (node (lf 56630687899719) (lf 7305649318299359805448) (lf 56630687899719) (lf 56630687899719)) (lf 15772442819) (lf 3506539)) (node (node (lf 10920724719606218145828) (lf 9150620990736868098106) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 121509793849485) (lf 7305604284502109274124) (lf 121509793849485) (lf 121509793849485)) (lf 13503516619794991923246) (lf 7822320292945868685340))) (node (node (node (lf 13422895236) (lf 954875276826345512) (lf 13422895236) (lf 13422895236)) (node (lf 93694038668630720082395158) (lf 8265096220299510841420) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441649815) (lf 7231844337501482516506) (lf 119311441649815) (lf 119311441649815)) (lf 3244303)) (node (node (lf 2214764553) (lf 9150503889449974857772) (lf 2214764553) (lf 2214764553)) (node (lf 106115624206496) (lf 9150621011627589025888) (lf 106115624206496) (lf 106115624206496)) (node (lf 14832738461) (lf 7969876236634862157862) (lf 14832738461) (lf 14832738461)) (lf 3293511)) (node (node (lf 2617548835) (lf 8634058111277509328950) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964745) (lf 7231952413996934955016) (lf 48933166964745) (lf 48933166964745)) (lf 13208400242012121219142) (lf 3449251)) (node (node (lf 128655344099490) (lf 9150503900445091135552) (lf 128655344099490) (lf 128655344099490)) (node (lf 5302214727) (lf 7969759128750899150860) (lf 5302214727) (lf 5302214727)) (lf 974931) (lf 8412679153700431380508))) (node (node (node (lf 112161729912964) (lf 1026938369496236072) (lf 112161729912964) (lf 112161729912964)) (node (lf 66524816023607) (lf 9150621000632472748108) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973401673) (lf 7969759139746015428640) (lf 5973401673) (lf 5973401673)) (lf 3178785)) (node (node (lf 14698127515) (lf 9150611975841031946284) (lf 14698127515) (lf 14698127515)) (node (lf 8338874188302428700867) (lf 7969624018563054534664) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338137) (lf 7969876242132420296752) (lf 6510338137) (lf 6510338137)) (lf 3391829)) (node (node (lf 55528357437477) (lf 9150449853951027707962) (lf 55528357437477) (lf 55528357437477)) (node (lf 13490495625) (lf 8191291192222633558024) (lf 13490495625) (lf 13490495625)) (lf 1892581) (lf 837755296490520604)) (node (node (lf 1062946280693907620) (lf 8634058116775067467840) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5839167571) (lf 6789122476433113088020) (lf 5839167571) (lf 5839167571)) (lf 8121147447) (lf 864785690750451752))))) (node (node (node (node (node (lf 548869) (lf 1008900880973791272) (lf 548869) (lf 548869)) (node (lf 3288719399) (lf 9150593972437638709312) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 7969714097152671875092) (lf 14295916739) (lf 14295916739)) (lf 16712130775)) (node (node (lf 1140957193) (lf 1117012562409111592) (lf 1140957193) (lf 1140957193)) (node (lf 66524816023593) (lf 8486466160781729382484) (lf 66524816023593) (lf 66524816023593)) (node (lf 66526426865737) (lf 7969822190140798730272) (lf 66526426865737) (lf 66526426865737)) (lf 3326245)) (node (node (lf 18143888236565) (lf 7379535399074901999670) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042054213) (lf 6789068426640514777096) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510288929) (lf 7453367412465659838520) (lf 6510288929) (lf 6510288929)) (lf 3359063)) (node (node (lf 125905692565667) (lf 8265042167208377647162) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 5903624713299868942348) (lf 1663051) (lf 1663051)) (lf 2040009) (lf 963856087935942684))) (node (node (node (lf 2483101701) (lf 900822184887795752) (lf 2483101701) (lf 2483101701)) (node (lf 1466419) (lf 8043735289215570313288) (lf 1466419) (lf 1466419)) (node (lf 121510330785989) (lf 6272631657866327261206) (lf 121510330785989) (lf 121510330785989)) (lf 16577847487)) (node (node (lf 14161191059) (lf 8633895976193365557292) (lf 14161191059) (lf 14161191059)) (node (lf 105015911276715) (lf 9150639019429028773972) (lf 105015911276715) (lf 105015911276715)) (node (lf 1008925627905638600) (lf 6789167521225479897124) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3211569)) (node (node (lf 990879889489084564) (lf 9150449851752004452406) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117111747289221) (lf 6493974564656153624584) (lf 117111747289221) (lf 117111747289221)) (lf 7181475939) (lf 3506533)) (node (node (lf 15436529831) (lf 9150548933142830039098) (lf 15436529831) (lf 15436529831)) (node (lf 44535388921925) (lf 6051207673089068548108) (lf 44535388921925) (lf 44535388921925)) (lf 15906726093) (lf 7379535384781250838556))) (node (node (node (lf 188423) (lf 1053947873035026472) (lf 188423) (lf 188423)) (node (lf 12416491669) (lf 8412724213885960978504) (lf 12416491669) (lf 12416491669)) (node (lf 52232641470535) (lf 7969822184643240591382) (lf 52232641470535) (lf 52232641470535)) (lf 3514795)) (node (node (lf 117659959222418) (lf 7527172396562072010796) (lf 117659959222418) (lf 117659959222418)) (node (lf 1564859) (lf 8634085152666482901082) (lf 1564859) (lf 1564859)) (node (lf 990912328639266970) (lf 7969786164642314584102) (lf 990912328639266970) (lf 990912328639266970)) (lf 3350935)) (node (node (lf 2214830097) (lf 8265096208204882935862) (lf 2214830097) (lf 2214830097)) (node (lf 117661167575234) (lf 7231871349203642138632) (lf 117661167575234) (lf 117661167575234)) (lf 195719848542244) (lf 3482023)) (node (node (lf 58827026571307) (lf 8043681241621995257920) (lf 58827026571307) (lf 58827026571307)) (node (lf 130305886822541) (lf 6789122472035066576908) (lf 130305886822541) (lf 130305886822541)) (lf 1958125) (lf 8633977032190565351452))) (node (node (node (lf 221195) (lf 1053954470104891432) (lf 221195) (lf 221195)) (node (lf 105015777091751) (lf 8265105227498765598796) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076770979996205891734) (lf 7453232287984164061210) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277079)) (node (node (lf 5973155861) (lf 8634031084182186917932) (lf 5973155861) (lf 5973155861)) (node (lf 6644342851) (lf 5460866824533992112136) (lf 6644342851) (lf 6644342851)) (node (lf 1576312652513853518) (lf 7969786166841337839658) (lf 1576312652513853518) (lf 1576312652513853518)) (lf 3162443)) (node (node (lf 11208532131) (lf 8486529194683838267446) (lf 11208532131) (lf 11208532131)) (node (lf 12101460473106039095304) (lf 7305793433487435923464) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 16577847527) (lf 3416479)) (node (node (lf 26941055082509) (lf 8486457142587358347328) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 7969822179145682452492) (lf 7449862223) (lf 7449862223)) (lf 1666396739890462770) (lf 8486511165991677591580)))) (node (node (node (node (lf 548883) (lf 1116987273641295912) (lf 548883) (lf 548883)) (node (lf 4228243499) (lf 8634112159970596012096) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 7969741118750436147220) (lf 14698569923) (lf 14698569923)) (lf 2023607)) (node (node (lf 3288473609) (lf 1117015860944044072) (lf 3288473609) (lf 3288473609)) (node (lf 12953526455) (lf 8412697198885266473044) (lf 12953526455) (lf 12953526455)) (node (lf 6510288969) (lf 7969885240535582031904) (lf 6510288969) (lf 6510288969)) (lf 3260711)) (node (node (lf 1279039888305635348) (lf 8264979114614571089974) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 97926681115941660810297348) (lf 6051207670890045292552) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025212065) (lf 7969885253729721565240) (lf 123710025212065) (lf 123710025212065)) (lf 3391835)) (node (node (lf 125905692565637) (lf 9150485882748046737466) (lf 125905692565637) (lf 125905692565637)) (node (lf 99739700883462732043010058) (lf 6493920523659648335884) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1630363545429098570) (lf 7379472334386467536924))) (node (node (node (lf 4630683653) (lf 981886979388424232) (lf 4630683653) (lf 4630683653)) (node (lf 3959840803) (lf 8634031099575349706824) (lf 3959840803) (lf 3959840803)) (node (lf 121510599237781) (lf 7969732112650693017622) (lf 121510599237781) (lf 121510599237781)) (lf 16510730430)) (node (node (lf 5704491029) (lf 7822257251347178405932) (lf 5704491029) (lf 5704491029)) (node (lf 102816283967642) (lf 8412724221582542372950) (lf 102816283967642) (lf 102816283967642)) (node (lf 1117015867454554312) (lf 7969786163542802956324) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3424567)) (node (node (lf 1319067) (lf 8043681236124437119030) (lf 1319067) (lf 1319067)) (node (lf 7822338331541218279556) (lf 7674566185375712411656) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15504023779) (lf 3424615)) (node (node (lf 31339370061863) (lf 8412724206189379584058) (lf 31339370061863) (lf 31339370061863)) (node (lf 1495239061920104516) (lf 6789077436038792790028) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1941677) (lf 7896071240443822080028))) (node (node (node (lf 2751537157) (lf 963880277192015912) (lf 2751537157) (lf 2751537157)) (node (lf 11946721428) (lf 8486529204579442917448) (lf 11946721428) (lf 11946721428)) (node (lf 103367511432038939215151126) (lf 7969876227838769135638) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227913)) (node (node (lf 5972877333) (lf 8265042159511796252716) (lf 5972877333) (lf 5972877333)) (node (lf 11806208975238511067168) (lf 8634112174264247173210) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 14832853197) (lf 7453313359374526644262) (lf 14832853197) (lf 14832853197)) (lf 3195205)) (node (node (lf 6510092321) (lf 8265105215404137693238) (lf 6510092321) (lf 6510092321)) (node (lf 126458200121538) (lf 6494019600652427411464) (lf 126458200121538) (lf 126458200121538)) (lf 15369789637) (lf 3473779)) (node (node (lf 90068884478223274941366282) (lf 8633977051981774651456) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898132620) (lf 7969714092754625363980) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1958065) (lf 8633995046589074866204))) (node (node (node (lf 42333143932933) (lf 1008922871206674472) (lf 42333143932933) (lf 42333143932933)) (node (lf 9076653869361651925158) (lf 8412724216084984234060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 6125057710773940551712) (lf 53332287348821) (lf 53332287348821)) (lf 3195163)) (node (node (lf 5973155849) (lf 8265123224305089069100) (lf 5973155849) (lf 5973155849)) (node (lf 14161584323) (lf 6272523563778688778248) (lf 14161584323) (lf 14161584323)) (node (lf 15101321431) (lf 8191183124523274141738) (lf 15101321431) (lf 15101321431)) (lf 3457357)) (node (node (lf 11476983971) (lf 9150620988537844842550) (lf 11476983971) (lf 11476983971)) (node (lf 119311039013063) (lf 8191237149027105013768) (lf 119311039013063) (lf 119311039013063)) (lf 16577781927) (lf 900822184887795719)) (node (node (lf 1351106279510409228) (lf 8265105220901695832128) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12396576851988690042896) (lf 6789077440436839301140) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1859795) (lf 8634103132980131954716)))) (node (node (node (node (lf 1335429) (lf 918834384642424872) (lf 1335429) (lf 1335429)) (node (lf 1450033) (lf 7896125307828606435400) (lf 1450033) (lf 1450033)) (node (lf 48933972369477) (lf 7453367392674450538516) (lf 48933972369477) (lf 48933972369477)) (lf 1693419988264353848)) (node (node (lf 5436219409) (lf 1053968763756265512) (lf 5436219409) (lf 5436219409)) (node (lf 136352328261814) (lf 8486511196778003169364) (lf 136352328261814) (lf 136352328261814)) (node (lf 119311441764553) (lf 8781623044573571514400) (lf 119311441764553) (lf 119311441764553)) (lf 3408169)) (node (node (lf 88521223397525) (lf 7379562420672666271798) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111747289283) (lf 7231799291609604079624) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709622460577) (lf 7969930296323065118788) (lf 123709622460577) (lf 123709622460577)) (lf 3277151)) (node (node (lf 30239724216359) (lf 7896161328929044070458) (lf 30239724216359) (lf 30239724216359)) (node (lf 129206375243971) (lf 7305577262904345001996) (lf 129206375243971) (lf 129206375243971)) (lf 131407411962027) (lf 9150359765465805717532))) (node (node (node (lf 13221568645) (lf 1116994970222805032) (lf 13221568645) (lf 13221568645)) (node (lf 1466531) (lf 8412679177889687191624) (lf 1466531) (lf 1466531)) (node (lf 990910679573217428) (lf 7969741119849947774998) (lf 990910679573217428) (lf 990910679573217428)) (lf 991329)) (node (node (lf 14295474325) (lf 7527136367765052981292) (lf 14295474325) (lf 14295474325)) (node (lf 34638576148527) (lf 8486529212276024311894) (lf 34638576148527) (lf 34638576148527)) (node (lf 1558297154224275530) (lf 7969876235535350530084) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3359035)) (node (node (lf 1269911) (lf 9150485880549023481910) (lf 1269911) (lf 1269911)) (node (lf 8412670172896167501956) (lf 6493992579054663139336) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 15772475619) (lf 3391851)) (node (node (lf 26940786647049) (lf 8486529196882861523002) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510062301387) (lf 7969669056758351577100) (lf 121510062301387) (lf 121510062301387)) (lf 1957999) (lf 8633941003393546321948))) (node (node (node (lf 4899282953) (lf 1035937872303685672) (lf 4899282953) (lf 4899282953)) (node (lf 34638441930775) (lf 9150620998433449492552) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610110881991) (lf 8781623039076013375510) (lf 122610110881991) (lf 122610110881991)) (lf 3293453)) (node (node (lf 3825393673) (lf 8043699245025388494892) (lf 3825393673) (lf 3825393673)) (node (lf 106115288670369) (lf 8634103170363527299168) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101304989) (lf 8781478932684030279718) (lf 15101304989) (lf 15101304989)) (lf 3162439)) (node (node (lf 15101075617) (lf 9150548930943806783542) (lf 15101075617) (lf 15101075617)) (node (lf 40136939708425) (lf 7305703361494888349704) (lf 40136939708425) (lf 40136939708425)) (lf 1062975421309026468) (lf 3375481)) (node (node (lf 128654404575394) (lf 8265060184905422045248) (lf 128654404575394) (lf 128654404575394)) (node (lf 5436465223) (lf 7453232280287582666764) (lf 5436465223) (lf 5436465223)) (lf 15906513073) (lf 8634031075386093895708))) (node (node (node (lf 81000834017446539126980612) (lf 1117009263874179112) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1515577) (lf 8486529206778466173004) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 6789149504627947126816) (lf 66526963769431) (lf 66526963769431)) (lf 3473693)) (node (node (lf 50031738724379) (lf 8486511174787770613804) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235342531) (lf 7305541231908302716936) (lf 15235342531) (lf 15235342531)) (node (lf 1827035) (lf 7969822198936891752496) (lf 1827035) (lf 1827035)) (lf 3244369)) (node (node (lf 15235113123) (lf 8412580091001303466042) (lf 15235113123) (lf 15235113123)) (node (lf 14027399365) (lf 7674755336560062316552) (lf 14027399365) (lf 14027399365)) (lf 135805726941351) (lf 1026940568519524363)) (node (node (lf 130304007577741) (lf 9150548936441364922432) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101206729) (lf 7305604288900155785236) (lf 15101206729) (lf 15101206729)) (lf 2023543) (lf 9150638988642703196188)))) (node (node (node (node (lf 1597603) (lf 1008906378532012072) (lf 1597603) (lf 1597603)) (node (lf 11215841098488869093392) (lf 8486421118188385828936) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1531272257522401300) (lf 6789122477532624715798) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 136905708208312)) (node (node (lf 5570224147) (lf 7379517379178834346028) (lf 5570224147) (lf 5570224147)) (node (lf 1414164371814629418) (lf 8634103163766457532500) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123709622493385) (lf 7010510435711887654948) (lf 123709622493385) (lf 123709622493385)) (lf 3326251)) (node (node (lf 121506840682645) (lf 8265006136212335362102) (lf 121506840682645) (lf 121506840682645)) (node (lf 125908377215173) (lf 5903651732698609958920) (lf 125908377215173) (lf 125908377215173)) (lf 1013431976446263456) (lf 3375461)) (node (node (lf 88859811120685952352403462) (lf 9150539925943575281722) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128657491853515) (lf 8191020978444014092300) (lf 128657491853515) (lf 128657491853515)) (lf 1071986469458493610) (lf 8264961085922410414108))) (node (node (node (lf 11074183301) (lf 963875879145439272) (lf 11074183301) (lf 11074183301)) (node (lf 12550824083) (lf 8412697192288196706376) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 7969786155846221561878) (lf 1761367) (lf 1761367)) (lf 3187075)) (node (node (lf 3691175955) (lf 8412580083304722071596) (lf 3691175955) (lf 3691175955)) (node (lf 12953575607) (lf 9150621006130030886998) (lf 12953575607) (lf 12953575607)) (node (lf 122610379350219) (lf 6789167522324991524902) (lf 122610379350219) (lf 122610379350219)) (lf 3506491)) (node (node (lf 1826967) (lf 8633995060882726027318) (lf 1826967) (lf 1826967)) (node (lf 98530627489893313900199942) (lf 7674584199774221926408) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15772442787) (lf 3539307)) (node (node (lf 10920724715757726105608) (lf 9150639005135377612858) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 121510062301381) (lf 7453178237092054122508) (lf 121510062301381) (lf 121510062301381)) (lf 16040943847) (lf 7896107269240841109532))) (node (node (node (lf 13422895236) (lf 963882476215304232) (lf 13422895236) (lf 13422895236)) (node (lf 93696104730989123407855654) (lf 8412670172889455689804) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415255) (lf 7305631313796454940698) (lf 135804250415255) (lf 135804250415255)) (lf 3260687)) (node (node (lf 3825475605) (lf 7896161321232462676012) (lf 3825475605) (lf 3825475605)) (node (lf 106115221553312) (lf 9150639026026098540640) (lf 106115221553312) (lf 106115221553312)) (node (lf 8265136760400524181660) (lf 7674737338654227218470) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3342663)) (node (node (lf 2885984291) (lf 9150566945342316298294) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852101) (lf 7305739390291907379208) (lf 48933703852101) (lf 48933703852101)) (lf 13208400242012121219110) (lf 3473785)) (node (node (lf 1417261) (lf 7896161332227578953792) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 7969786150348663422988) (lf 6375989323) (lf 6375989323)) (lf 974899) (lf 9150548916650155622428))) (node (node (node (lf 112161730035853) (lf 1053959967663112232) (lf 112161730035853) (lf 112161730035853)) (node (lf 3825655849) (lf 9150639015030982262860) (lf 3825655849) (lf 3825655849)) (node (lf 8120901719) (lf 7969786161343779700768) (lf 8120901719) (lf 8120901719)) (lf 3359011)) (node (node (lf 120409073885339) (lf 8634112148975479734316) (lf 120409073885339) (lf 120409073885339)) (node (lf 1613893) (lf 5534689829625983565832) (lf 1613893) (lf 1613893)) (node (lf 6510338129) (lf 7674737344151785357360) (lf 6510338129) (lf 6510338129)) (lf 3424597)) (node (node (lf 55528357404677) (lf 7527172404258653405242) (lf 55528357404677) (lf 55528357404677)) (node (lf 14564335817) (lf 8191327221019652587528) (lf 14564335817) (lf 14564335817)) (lf 2040039) (lf 864776894657396764)) (node (node (lf 1062946280693907596) (lf 9150566950839874437184) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107603027) (lf 7231844334202947633172) (lf 6107603027) (lf 6107603027)) (lf 7986798679) (lf 900814488306286632))))) (node (node (node (node (node (lf 155659) (lf 1026915279751708712) (lf 155659) (lf 155659)) (node (lf 4228259887) (lf 8486529200181396406336) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 7969732111551181389844) (lf 14295916691) (lf 14295916691)) (lf 16712130743)) (node (node (lf 3288473613) (lf 1026943867054456872) (lf 3288473613) (lf 3288473613)) (node (lf 8120705081) (lf 8634040113371674230868) (lf 8120705081) (lf 8120705081)) (node (lf 5973385289) (lf 7453367399271520305184) (lf 5973385289) (lf 5973385289)) (lf 3162407)) (node (node (lf 18143888236557) (lf 7527109351664846848054) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 7674512142180183867400) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510223393) (lf 7674728341350577111096) (lf 6510223393) (lf 6510223393)) (lf 3408215)) (node (node (lf 15369281699) (lf 8412616119798322495546) (lf 15369281699) (lf 15369281699)) (node (lf 50033081294923) (lf 6051198665889813790732) (lf 50033081294923) (lf 50033081294923)) (lf 136354878750920) (lf 1008892084880736284))) (node (node (node (lf 4630585349) (lf 918836583665713192) (lf 4630585349) (lf 4630585349)) (node (lf 3959873587) (lf 8265096218100487585864) (lf 3959873587) (lf 3959873587)) (node (lf 121510330785941) (lf 6493992586751244533782) (lf 121510330785941) (lf 121510330785941)) (lf 16577716415)) (node (node (lf 14161240211) (lf 9150404810258172526636) (lf 14161240211) (lf 14161240211)) (node (lf 104466155454634) (lf 8265123247394833252438) (lf 104466155454634) (lf 104466155454634)) (node (lf 1117015867454570708) (lf 7969759141945038684196) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3244337)) (node (node (lf 990879889489084556) (lf 7527172402059630149686) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907840311429) (lf 6789122469836043321352) (lf 125907840311429) (lf 125907840311429)) (lf 7181492323) (lf 3539301)) (node (node (lf 26940786663461) (lf 8265123232001670463546) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921869) (lf 6124994649384040972300) (lf 44535388921869) (lf 44535388921869)) (lf 15906726061) (lf 8412553052910864777244))) (node (node (node (lf 319495) (lf 1116998268757737512) (lf 319495) (lf 319495)) (node (lf 12349489316) (lf 8486511190180933402696) (lf 12349489316) (lf 12349489316)) (node (lf 65427317907527) (lf 7305793441184017317910) (lf 65427317907527) (lf 65427317907527)) (lf 3547567)) (node (node (lf 2214780949) (lf 7822320301741961707564) (lf 2214780949) (lf 2214780949)) (node (lf 1564855) (lf 9150593986731289870426) (lf 1564855) (lf 1564855)) (node (lf 999919527894007962) (lf 7010591501604692099110) (lf 999919527894007962) (lf 999919527894007962)) (lf 3522881)) (node (node (lf 4362346525) (lf 8412670160794827784246) (lf 4362346525) (lf 4362346525)) (node (lf 126457260597442) (lf 7305658325498614562824) (lf 126457260597442) (lf 126457260597442)) (lf 1603336999258325028) (lf 3359091)) (node (node (lf 58826892337187) (lf 8265042170506912530496) (lf 58826892337187) (lf 58826892337187)) (node (lf 8707854109071898132676) (lf 7231844329804901122060) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040960209) (lf 9150485866255372320796))) (node (node (node (lf 352267) (lf 1117004865827602472) (lf 352267) (lf 352267)) (node (lf 105015777091735) (lf 9150548943038434689100) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061472918) (lf 6789167515727921758234) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326231)) (node (node (lf 3825475593) (lf 9150539918246993887276) (lf 3825475593) (lf 3825475593)) (node (lf 5033746499) (lf 5682227753418909384712) (lf 5033746499) (lf 5033746499)) (node (lf 123710025195735) (lf 7231952432688632627242) (lf 123710025195735) (lf 123710025195735)) (lf 3195211)) (node (node (lf 11476967587) (lf 8634103147273783115830) (lf 11476967587) (lf 11476967587)) (node (lf 12101460473106039078920) (lf 7453367386077380771848) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 16040911047) (lf 3383707)) (node (node (lf 1351106279510458404) (lf 8634031095177303195712) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1712209) (lf 7969876222341210996748) (lf 1712209) (lf 1712209)) (lf 2023651) (lf 8634085118581622439964)))) (node (node (node (node (lf 548899) (lf 837769590141796392) (lf 548899) (lf 548899)) (node (lf 4228243495) (lf 9150620994035402981440) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 7969786154746709934100) (lf 14698569875) (lf 14698569875)) (lf 16577781975)) (node (node (lf 5435957257) (lf 1035953265466703912) (lf 5435957257) (lf 5435957257)) (node (lf 16711622839) (lf 8634058127770183745620) (lf 16711622839) (lf 16711622839)) (node (lf 8120967257) (lf 8191264183819008819232) (lf 8120967257) (lf 8120967257)) (lf 3309863)) (node (node (lf 1279039888305635340) (lf 8412553067204515938358) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 97926681115943859833552900) (lf 6124994647185017716744) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123710025179297) (lf 7674755362948341383224) (lf 123710025179297) (lf 123710025179297)) (lf 3440987)) (node (node (lf 15369281669) (lf 8265060181606887161914) (lf 15369281669) (lf 15369281669)) (node (lf 99740291179273090748661770) (lf 6789068428839538032652) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1630363545429098538) (lf 7527046286976412385308))) (node (node (node (lf 9463472261) (lf 1008908577555300392) (lf 9463472261) (lf 9463472261)) (node (lf 3959840787) (lf 9150539933640156676168) (lf 3959840787) (lf 3959840787)) (node (lf 119311307415701) (lf 6272640665065582018582) (lf 119311307415701) (lf 119311307415701)) (lf 16510599358)) (node (node (lf 10537312403) (lf 8264979109117012951084) (lf 10537312403) (lf 10537312403)) (node (lf 855786745484361882) (lf 8486511197877514797142) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1794139) (lf 7010591500505180471332) (lf 1794139) (lf 1794139)) (lf 3506487)) (node (node (lf 1319063) (lf 8265042165009354391606) (lf 1319063) (lf 1319063)) (node (lf 8412634141899923931268) (lf 7969714090555602108424) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15772459235) (lf 3457383)) (node (node (lf 26940786663433) (lf 8486511182484352008250) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495239061920104460) (lf 7231799293808627335180) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 15906676941) (lf 8265006121918684200988))) (node (node (node (lf 4899020805) (lf 981894675969933352) (lf 4899020805) (lf 4899020805)) (node (lf 12349374612) (lf 8634103157169387765832) (lf 12349374612) (lf 12349374612)) (node (lf 103367511432038939215052822) (lf 7674737329858134196246) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3178765)) (node (node (lf 2214780937) (lf 8412616112101741101100) (lf 2214780937) (lf 2214780937)) (node (lf 106115691389105) (lf 9150621008329054142554) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832853149) (lf 7674674288259443916838) (lf 14832853149) (lf 14832853149)) (lf 3227973)) (node (node (lf 10625756967207516209168) (lf 8412679167994082541622) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1646665) (lf 7969759126551875895304) (lf 1646665) (lf 1646665)) (lf 15369789605) (lf 3506547)) (node (node (lf 129205167038635) (lf 9150485886046581620800) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854107422429315212) (lf 7969732107153134878732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16040730801) (lf 9150503880653881835548))) (node (node (node (lf 42334217805837) (lf 1026937269984591912) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651925142) (lf 8486511192379956658252) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603593) (lf 6493992592248802672672) (lf 48934106603593) (lf 48934106603593)) (lf 3375389)) (node (node (lf 10330573028833030750228) (lf 8486484153190006341676) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 15235326147) (lf 6493884492663606050824) (lf 15235326147) (lf 15235326147)) (node (lf 1843423) (lf 8781505956480817807402) (lf 1843423) (lf 1843423)) (lf 3490125)) (node (node (lf 12013854883) (lf 9150639002936354357302) (lf 12013854883) (lf 12013854883)) (node (lf 14564270279) (lf 7674737322161552801800) (lf 14564270279) (lf 14564270279)) (lf 15503777959) (lf 900822184887795723)) (node (node (lf 97318390292645) (lf 8412679173491640680512) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502259728) (lf 7674521155976508391444) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1859763) (lf 9150611967044938924060)))) (node (node (node (node (lf 1597573) (lf 954863182198259752) (lf 1597573) (lf 1597573)) (node (lf 26941189365801) (lf 8043699260418551283784) (lf 26941189365801) (lf 26941189365801)) (node (lf 1531272257522516036) (lf 7674728321559367811092) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 16712130777)) (node (node (lf 1204243) (lf 1117019159478976552) (lf 1204243) (lf 1204243)) (node (lf 34638576115739) (lf 8634085149367948017748) (lf 34638576115739) (lf 34638576115739)) (node (lf 136903762043093) (lf 6272640672762163413028) (lf 136903762043093) (lf 136903762043093)) (lf 3457321)) (node (node (lf 86322065875085) (lf 7527136373262611120182) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840311491) (lf 7305586267904576503816) (lf 125907840311491) (lf 125907840311491)) (node (lf 1013431976714764496) (lf 8781623064364780814404) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3318163)) (node (node (lf 56628540153895) (lf 8265096210403906191418) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314784459) (lf 7453151215494289850380) (lf 129207314784459) (lf 129207314784459)) (lf 131407411765419) (lf 7084369465202851627036))) (node (node (node (lf 10000375941) (lf 900825483422728232) (lf 10000375941) (lf 10000375941)) (node (lf 1466515) (lf 8634040106774604464200) (lf 1466515) (lf 1466515)) (node (lf 972894631594852500) (lf 6494019608349008805910) (lf 972894631594852500) (lf 972894631594852500)) (lf 991297)) (node (node (lf 14295408773) (lf 7822284272944942678060) (lf 14295408773) (lf 14295408773)) (node (lf 11732417495893935570990) (lf 8634103164865969160278) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1558297154224275482) (lf 7969885242734605287460) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3391803)) (node (node (lf 1564827) (lf 7822338321638029361206) (lf 1564827) (lf 1564827)) (node (lf 1630279) (lf 6789140484234552836104) (lf 1630279) (lf 1630279)) (lf 15504007363) (lf 3441003)) (node (node (lf 31338833158153) (lf 8634103149472806371386) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912724082829) (lf 5903651734897633214476) (lf 114912724082829) (lf 114912724082829)) (lf 13503516619794991923246) (lf 9150449837458353291292))) (node (node (node (lf 79791760605864921497911300) (lf 1053952271081603112) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339772698647) (lf 9150639012831959007304) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881943) (lf 6051252716781923729434) (lf 122610110881943) (lf 122610110881943)) (lf 3162383)) (node (node (lf 5972877321) (lf 8265060173910305767468) (lf 5972877321) (lf 5972877321)) (node (lf 106115624272048) (lf 9150612004428334268512) (lf 106115624272048) (lf 106115624272048)) (node (lf 14832804045) (lf 7305793449980110340134) (lf 14832804045) (lf 14832804045)) (lf 3211591)) (node (node (lf 123708011454621) (lf 8265123229802647207990) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933703852103) (lf 7674638242969750470664) (lf 48933703852103) (lf 48933703852103)) (lf 1892455) (lf 3408249)) (node (node (lf 128655344107691) (lf 8412634137495366893632) (lf 128655344107691) (lf 128655344107691)) (node (lf 6376005711) (lf 7969741114352389636108) (lf 6376005711) (lf 6376005711)) (lf 1712305) (lf 9150539909450900865052))) (node (node (node (lf 94568470126724) (lf 981902372551442472) (lf 94568470126724) (lf 94568470126724)) (node (lf 35737953558569) (lf 9150611993433217990732) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288983) (lf 7453232291282698944544) (lf 6510288983) (lf 6510288983)) (lf 3490077)) (node (node (lf 10404224881745549475850) (lf 8634085127377715462188) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 14161633475) (lf 7453115184498247565320) (lf 14161633475) (lf 14161633475)) (node (lf 1827031) (lf 7453367408067613327408) (lf 1827031) (lf 1827031)) (lf 3342673)) (node (node (lf 8338730055520019054755) (lf 8486367067296275890234) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270277) (lf 7969903241739952013320) (lf 14564270277) (lf 14564270277)) (lf 131407143297191) (lf 774704900767809564)) (node (node (lf 130303739076749) (lf 8265123235300205346880) (lf 130303739076749) (lf 130303739076749)) (node (lf 123159329734856) (lf 7674539170375017906196) (lf 123159329734856) (lf 123159329734856)) (lf 8121147495) (lf 819749693805658152)))) (node (node (node (node (lf 106663500726404) (lf 1026920777309929512) (lf 106663500726404) (lf 106663500726404)) (node (lf 11215908654132681310224) (lf 8633995070778330677320) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 121510599237843) (lf 7231844335302459260950) (lf 121510599237843) (lf 121510599237843)) (lf 1941725)) (node (node (lf 10134659219) (lf 7822239236948668891180) (lf 10134659219) (lf 10134659219)) (node (lf 1414164371814629402) (lf 9150611997831264501844) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136904298930389) (lf 7305658340891777351716) (lf 136904298930389) (lf 136904298930389)) (lf 3391789)) (node (node (lf 121506840682637) (lf 8412580088802280210486) (lf 121506840682637) (lf 121506840682637)) (node (lf 117111478853765) (lf 7969687068957837836296) (lf 117111478853765) (lf 117111478853765)) (lf 1013430876934635680) (lf 3391845)) (node (node (lf 12215181474) (lf 8043744288718243676218) (lf 12215181474) (lf 12215181474)) (node (lf 1053962173263995074) (lf 8781316788803793485836) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 1062978719843958954) (lf 8412535038512355262492))) (node (node (node (lf 13221666949) (lf 981890277923356712) (lf 13221666949) (lf 13221666949)) (node (lf 12416606373) (lf 8486484168583169130568) (lf 12416606373) (lf 12416606373)) (node (lf 52232775721031) (lf 7231952421693516349462) (lf 52232775721031) (lf 52232775721031)) (lf 3195139)) (node (node (lf 5838921751) (lf 8486367059599694495788) (lf 5838921751) (lf 5838921751)) (node (lf 12953575607) (lf 9150639020528540401750) (lf 12953575607) (lf 12953575607)) (node (lf 999920078253867210) (lf 7969759143044550311974) (lf 999920078253867210) (lf 999920078253867210)) (lf 3522875)) (node (node (lf 1827007) (lf 9150503894947532996662) (lf 1827007) (lf 1827007)) (node (lf 98531217785703672605851654) (lf 7969732104954111623176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8634112179769926238370) (lf 3285391)) (node (node (lf 10920724719606218145800) (lf 7527172407557188288576) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 114912724033677) (lf 7674539165976971395084) (lf 114912724033677) (lf 114912724033677)) (lf 1958123) (lf 8043681221830785957916))) (node (node (node (lf 13422895236) (lf 981896874993221672) (lf 13422895236) (lf 13422895236)) (node (lf 93696104730989123407855638) (lf 8634031101774372962380) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 7674566195271317061658) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293455)) (node (node (lf 5972959253) (lf 8043735273822407524396) (lf 5972959253) (lf 5972959253)) (node (lf 1597507) (lf 9150621013826612281444) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 7969885243834116915238) (lf 1826911) (lf 1826911)) (lf 3408201)) (node (node (lf 2886000675) (lf 8412724203990356328502) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 7674674271766769500168) (lf 44535120437257) (lf 44535120437257)) (lf 13208400238163494748198) (lf 3506553)) (node (node (lf 26941055131685) (lf 8043735284817523802176) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 7231952416195958210572) (lf 7449731147) (lf 7449731147)) (lf 811091) (lf 8412697168098940895260))) (node (node (node (lf 918828892453707908) (lf 1117010363385823272) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 66524279136297) (lf 8043744303011894837332) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332287332425) (lf 7231952427191074488352) (lf 53332287332425) (lf 53332287332425)) (lf 3178789)) (node (node (lf 14698373275) (lf 9150620983040286703660) (lf 14698373275) (lf 14698373275)) (node (lf 55530505150531) (lf 5682263782215928414216) (lf 55530505150531) (lf 55530505150531)) (node (lf 53332689952801) (lf 7969903263730184568880) (lf 53332689952801) (lf 53332689952801)) (lf 3473749)) (node (node (lf 10773096719422698307588) (lf 7822320309438543102010) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14027399305) (lf 8781623031379431981064) (lf 14027399305) (lf 14027399305)) (lf 1892553) (lf 900805692213231644)) (node (node (lf 1062944631225090188) (lf 8412724209487914467392) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107619411) (lf 7305631310497920057364) (lf 6107619411) (lf 6107619411)) (lf 7986798647) (lf 918828887084204072))))))
set_option maxRecDepth 524288 in
private def p22969 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x43a6fdc5250b2137e62d686209bef0ff425d4df580d20f7c3724df3899a13126f8c2e906d20d126cfcd9f0ab937be01d807885730a6415c4ded873a0e841758d389bd7194436b464b867e192c02b46c38a6a166215bc2070596197c36182b69bd313540954de7881212fa6f2c60b0c590dee01a837a9bc7064411a82489b67022401583ab00e914f629e8db29bc317243104ddf89b218826eec2f505e617ca07bc067041a03da1e3c4d3078d376e1e0811f00f13766396870f096905fe0ad817e9baf08c4123436b86d60d1a6eac60b09da18ba6e9c5d30c4137462d2859e9b9f1684310459d8b4216fc2ce41f59b0a00dc6dc81f49b9b16ac69641f583ea18826e5c0b90146091a358c49508021ac26e4c2e10679371e2d586208d231a446e2c6c50b6d370e17683309b830eac0394dbf89ae10d26dec61b052936ee2e886209b7304841e080789b6f00741974d9d8b5e0f1a6cdc1690321363e22480c09b0f347c33dc6bf0bc9053e33d814e9a8f0ba41a6476789ae18823b2c4d50c411d8e305862a8ec30484310475b8c8e17921e2c3bf00f50bb617782ed0be507de01c81f7078a01ea3a8c3c50c411d3e30584ed0c551d3622d874b86de0d2a3a4cd8f067d119e0318466800b012400241cb80ce072a3a2c08f1b391d0e1078d9a8e83136c6a3473f80c6361a02bc04300ad0666023819880eb018c03a41cd80ce073219fc049067d01c60318070871f01a41c7433d80920cf21a1c04906850d060248340833b011c0ce419b808e066a060c04501810e36034838c80e7018c039439180d20e42396c75b0e951c863ad872c8e131d6c38446ad8eb61ab238dc75b0e411bae3b286ea8d3f1d9434f46718eca19c2372c7610e9118ee3b0863a8d931d8437246c78d921b1a35fc6c90d7d1a8636486a08d331b2434c46798d9219e2335c6c90cd51c0638d87008ddf1c6c37746e38e361b8a33bc71b0ced1ce63a287388e5f1d1439746ed8e8a1bb2370c7450dc11c8e3a287228c871d9c32141638ece058a399c7670e651ca63b387288d8b1b143a147198d8a1c6237bc6c50ded1b4e36286d28e2f1c5c3a047158e7e1c52359c73f0d651b363b186cc8d031d8c34045e58ea217923a3c74f0bc919f63a685e48c871d1c2f241638cfa058a008c643002118ee31d80109adf13646b74d7d8c0a35f26dac2f10689016e01a805a9b6714ec00f4db18b4a18826d7c5b3078d144628886209b5b16fc31846c38e2e1b0a6d5c5e90c5d36a6031808703ca00a40384da780360cca6d2c16503211976019805c810719740414da3805e01626d0c03300b11bc600a805888cf119c03a46d58ad20682325c6d50c95195e04186f10cad367e367872a8cb3020c32c86e78ec61b9a36ec0430106195c3b0864b00ae000c36e4d9d86be0faa6cdc065013609643314d87804601d23a9c46700e1198633080828e93195c04146dd9b0e066a351c6a3043d1b3e3b287490bc91b0611082da8d1b1cfc360463f8022020c346863e8d371c5c34d43ef89fe0fba336c7530d9d18f636286dc88cf18f404140f78532020c33680f687df0f5c04183ef08ce195a6c5c1651b15072e14c81ca9b330ffc27084b68d6f1d9435b46558d361c5c32a41f383e6088a6cbc1f30d0d1a5e3a286968e1b1d9438647598eb61d6232fc65f01051bee3b286fa9b2b055c16d4d939b0a0b726c8c37f00c11a2e3a9868a8c9b1d4c3264663808a020c33180c08d6b1d9c35a46518ec619426adc5450d1f17946ad871c8d0f00e403b464182ae0b7231ec6570ec2193a10ec08703ca0872002c6870d1e18f4320864b0db6001232dc65b0105001600280568db31d4c36c4d8f8d1e1c5c36d46a58ca21d8c3524d8d80620162331c6630ea6196a002c005067d361608d8d849b1709940cf46f18c7a1bc41f646d58ec21b52336c66d0d1b1d8c32c46658cca1cfc3464d5b8ece1d1a691cd231ab61cda6c4c6410d1d1cd63b287349b0f1a3c04186410cbd361601b80769b0705940cf4d8182ca06826bfc5c10c591ac618d84d70865191e32386b09afb125c30e4d7b82de05c42f94d7981ea04326bbc5fd0676112a6bac231049135ce30382910c3935c60b4801e9adf100424b80b508691aa63b386a89adb0ff420c4d6b899a18826b4c0bf04bd1d2e3a585e48ce719cc37ec75b0df91c2e38587670cdd19a6301862c8c8b19143344d6780aa11ec58d46498c921c2c25a4713896e0a7c35ec7130e361af26b2c417096a358e37c8d618ece1c2a6afc4b71abb17943878d5b8eb61d2a382c6f905571d9c382423b85520aac11d81d49ab317143104d578032006c29f4d5582ea07526a9c60108ee02fc2264d5187f6105a6a7c01300360cb26a6c2ad1a97059c0ea4d4985760aa26a3c4d302b2351609882d69a870bc41cc46a38d0e1d843514d41868e183c1a24d3f868e158c2b585f29a7b08cc123416982d205ac2f943cd814a10421bcc4d30799016e1bc805a9a77027c05c4d3989a60f4269bc5b30c4134d6301861c86f70dec02e44678ec21bc2230c4670bd21182289c5130c4134ce285862087670bac1d94d3185d20d1a1d9c3b3073134be0c78187003d34b626d86209a5705b40e9471f8eca1c7a694c5b31a4f134c3104d25871612ea691c5250bc934862028407003d347e11382b30539347627083ff0969) (ReplayFast.packedGroup 6 0x15520c6c327031a155279bca990c6e278279ac63714053cce35f82a29e63164419a85449e5f18e431a89e89e5b11fc23689c29d4f180c317420388fe12042368a3882bf080c0af42f588b20bd2654c3031d4d087e04a821e8573083415c4075805201d20bfc1b119510096012817e9cb70f8c72d4dc181123702382c3fb0e09072e10681ca9d131344744438d87a60e3272bc08d1cad393e2678e4e8e7f021439f4e1184660a9a6dcc5a31c21355601b8db88b2b16546aa4f2b873a0e6c20182eb087138361ce839b003a0bdc70681d89e53149c2c840038ab2000a793c49d0a2d3c960ab8eb09e4716d4790c2bf0d213c7e0bd81bd1c7a3c7638f86949e3705940d14f199bba0d1a002c2330551000e00180049def182c20484f108bd39ae2788e2e98c30c1c7264afd9dee39ac630484989a210d2072c0e515f91e4e183830510911e46551830714f51e3e3c78793060e1e4278bc16703213c562648f1388061302788c5f305da3c3e29c801e9e1b0ba41a2438d85c60e941c64cab8ace0d1a64fcc9f035e32aa785c5a50a760e542cc4f0989aa37e2705ce0b13c211c45024e0b88da11d44f446cd82b606640c086810d110fae58480d517e10c261ae83ab005602241ea82e11c163b1436b86d90d9a1bd4184848307d5382e1ae83ab0056022423984770612382c1f5409b80ca026c31f4f0788e611dc23e8a989e0b005c1a24ec18ab23b02781c0db18413c0626b843896f70d445bd4eff89da3aea77ec3fd082d3bee0bc854a9df310442f94ef7821604145e04ef5878236ea655c1ab19553bce2f684389de32ca4596835116553bbe1a88b1880eb079403a475187861d42776c1c91a3d3bae2f885eb08d12dd65ba83a915f134b62d78d2c9dd317042bc4e198a1636ea63fc6150c861d5262ec5ed0bce119261fcd2d01712f265e481ab036a338c2eb8cc49793328c65c81af0bae32b25ddc4d71c312c7661f80cf18fd2bfe1aa8d068bc7178c62e81091791178e08581051775112e2f185dd089515462a8862095d3132c3104ae795ce2c04572810715fd2b9e5738ae902122c72573c10b020a2b9a773c5ab0b420e6a5aec42b0c41192e6818b5c8007003c001864a9dcb148c2a14ee384420b72681c35906be340a661c2931a69327e64f81b519853b860d381ab16b13b7e6168b3f019e31c276ecc35019e31e276dc5ff0d1d3b6658580d9164d3b5e0688afc9dab031c58946658cca039c06780db17d919963328bfb01aa2fa2332c0c901c23072060c19d0cca0302769c2bb05b53b462678620995306bc0d58ca89d9f16c40c58ecd9c4e091a765cc4316be033c6414ec987020182002c00503353b1e2f685f102ed3b16170835306793b0e0ad8ec18422066a743c02f00b9371600b801d1a4210da34ec2eb07311a46306862c8b6f35ec0cf42f985a20a9a10dc2f90be5057e024855900d2162c0af821b0d22066a10dc21b039a371434e421b84363a1c2db45938b263a5e17c839a9cdf124c737812f1d2d054e0a98eb09d7f1ce43884d5f844e03d46af4a758a4a149c53a470b8e16043a751c06f1d453af62e286689d771704304862a9d7300c402f4eb7880a0cba75ac3051d6714942a14eb189aa146a757c60d057e18ba756c409097e38ac2344eab8606150a754c61f024e049401b807a9d4f148c2a183ad0dde1c92714c5251c521632752c23701620932751c1130ce6106a6d3c0131b4d3a8601d807e993b2d0c66483551995095612a8c9c9d3f02b47414e9d89ae371a6bfc6091afd2ece0bd854a975f3a745d983a5175d3a761d383a918950b9e173863e9d3717143154e99893e34d274bc40109da182c2314e958b6a18c2749c3071d231d1c747c701082d3a3638087469d1716a43104e89893a10ca743c7170cbd3a160bd8e729ad318046b44e8387f611cc20c47058c0202fc23980ad089a1c1420c4e818a4a07241c585909cff0ffc6924e7d8ac217ca73dc1c90546163c73cc7390d7539de39185429ceb05ec71e4e738a4a1512634c1c918d139c635b86aa9cdf13b428c4bbf821604145df4e6d8b7e1762735c109179931ae6098c6b02122f92734c16d0341399e6c081650af60642732c03b00f5398e437885b0606212a730c17302ea17ca72fc5f302ea0ab272ec04702b618ea1b5c2e906d5396e2ac83409cb313347174e57810e0244574417f835605fa72ac1d50b421662729c1ef1ca3059c0e94e4f88123832726c5250a91392e0208dc29c930e9c1d28b928ae3148c293896684c72e6c06b8b8084b7096c2ee826285eb115417a862b0ae20d1a722c6051c89391e258838c977b0e2c5de4e45893613b423140998132026c5c14e438082007a720c455069538fe303828f0c3938f629185449c770fec23684189c731ca438e4e378a46190a71ac71f0a89356e2918d5a9c6713443104e3189a210ca717c409098138b620184329c570bc41a34e298a860cd638d873686570cac00b83349c4f17bc2aa4e258996100c21a4e238df61c7c2a185df082d388620184389c3f062c1264e1d8466093270dc401086d386620084349c2f08c41254e1586461552709c6fd0d71384629785989c1f055c16c4e0d81fa1302705c6cd0de538262998531003d381e20184be9c0b02d41264e038d6a19ba700c6ed0e2137fe11085d88eb31d6439b4dfd8296)) (q (ReplayFast.packedGroup 6 0x180c2c288b89517397c6e68367151623dc54b8a7115623f7c81e830707f62584445841704f2180405f817b0dfe1be439186a91f9a152415885e104bd2a2e1b382331b9a40ac8228e5f1fbe0e7411e8a8b207a38041fe8f910b0a40a47bf4e01954e29a444083fb060e3802545ca5b15162a044368945071640b610c80bf1877088c61d502b81fa0b140025029860a2862747c4a51502289c4368d671289397e1198dcd06ce280c4ea8e5f1c9e35bc4fb89e11f22121c2c289c69cbf0d9c6e68a031cbe357407e902c9cbf0d9c4f68dcd13aa280c4f083fb060e11cc7bf4e0182f6105c68ecf451c990eb670083ac93a71804371c3ff1a390d9e37183671a5a180c2c28233016a092445cc61b20511b8e1b384d91b8d1926324871c86cf397c45c8dcd0c721b8c2c283668dc718e4292858509061b8c1fe8e8e8dc71b8c4e94e5f9b9a180c07e88b90c7208cc72f83f90b0a120c1b38e8f8c723a3c7c989be917318e46e689d113ce22e44ef838b0b0a15f481548b99b9a18e44f38525095e161445c5039851e40e27e6cfcd1d4d388e1c58e22a08f0ff418284871efd411647688d711c223a4821c4731f2141065348303147540fe38e8e72a05b27dc81689d4a07b161480a503b93ee3e444ea4d5d89b208cc05a8fe8847b04d40628019047a1bba68ecd5d1a3940e605a8248a06f02a40bc824c8dc71b8c4e2503582f2091a819c0c9187940c6292858e9cbf397c3774f1d8d421c9a0e0cf1d0381405e0cb855c9f8b02fc3008f9b87fe13846cc844d9f8a1132711cdf71c1b3afc2c64719803a1042376c41b1e8a3aca008c71900211b7e4eb89c90dda28221f4c23313c640c44fc43679f36120c4e689d9108a0fa402a8e230dbe0d9a45cc2331172274481889d2917340cc11986e301fa133c37782ad002a405c70646e387d20c0c45c883f091a152402a87250dc60d9a819c23313822714818c4cb016a03f47f4502f82f6407a816c5250466136405a824d1fd205e4079854509721c727c8c38b060e3bf46b186ff01e61ce47c882aca057270465489e4a053136405a843b049a0104176832e9d1f11fc74750278a4623f2812c947017e2a0a384c3ff0e1122e645c817b107d1c2627087091b31408e6b0871ca04337741a644b99ac21ccc25c501f860e3bf47a2854a9fa702a423584189a5b34b479cc0f9047534b62c082331a5a3f4c7458f3902323f7c80ec2950491406e7b5863713a9406624684771445405e03d8133024d40562438473146538362678e0d0985404e2468a2e9e7316a42c18f38a02316d426f8f80a01f35847fd500d831e0932805cfff1aa700ec09445df87fe13846a944b98716349425c85df2013137c2c685b51f01401e2678e8a9e733ce415650058b6a18aa31dc63b0d960c2a801c5eb0c591bb61fe838b08fe0c041f48417075a1bb437f500187fa12da7ffc07b02513ff61c58d629ff70ff46924f399e7207547fcc015003a0cb27fbc9c50602274a727c4f11c9d3fd618b85549fe7120c2438a4a9fdb3fb44f04ff1958e0ff454c4fef88362a627f6c48b1381080e7f68203091e3c1c5444fed9fe23fbc7f64ff195022a6423c8a269fdf11c42428a329fdb292c2378ab29fd7180c7e68fd49fd30aa47f3c13102493f9623b88ea9fc711dc5554fe188fa12445194fdf81f23f227eec5fb0bf2246a7b2cf651fa93f6e15d82d89fb30e841e74fcd82723f3211dc2bb04753f5e2fc85fb1299165615385950be53f5615d862e9fa713647454fd181e634927e7c401092e10ca7e6c13f04753f2e07c82a89f9308e416182a89f8f08e416182a69e23182478847098e1e1c246a94fc58e121c3a5d1c0bf17453f0e4238fc18c7222327dfcac71f7b18e44fe45398a7217ca39dc57f09551bbe0ea82ac87631cf439d86790dde0ec27ddc4cb080610cc71282eb1f7300fc1974fb78c721fa27dac5a915d10ec603783b102220bf405484389f67132c2018041007a10e27d8c63713cd3ebe78e81ba9f5b2a4c4708e7510d93ce679c81d49f570ffc46e4dff8b5a37fa7d4c6371f4f18e454c4e8f860a3ad474787249f4b0ff47d1c3fb15553e8656b863914153e7e31a863713fd3e761838d629f071bb439c8c611f060ec27cdc307060a287a79cc5331e713e6602083309f2f0ff47c94f95860e388a7c9c3071eff3dfc37f84169f0b134c7c24f91838637ea7c7c3fb0c853dbe7b787249f1b0c1c7594f8b860e150a2adc0ff058a36ac2604337866e156a7c4c06b02253e1e1f9851a9f0b0fcc28b466b817e1c0c33580ee9f07078c6fd4f818c0618aa7bfc7231d653df601c807e84370bdc10d4f7b8afa16145264f7988e212045564f7780de07aa7bac5550b060cb27b9c03900f13dc631a86370f5d3dbe380841c9e9f3d3c79ac6351e693db63f486390f6d3dae4ed863914e53da62da82b10c613d9e264862099530fa46544f658bd635227b1c2c31ec318343174f5f860e35427aec2f107353d6e1fe83fb15513d662388ab09eaf04b428c4f558d7a0a8a7a9c8510c7220da7a8cf2f1e6d3d3e508863915b93d3639c8dfa9e930b0c7a44f4b8936181422f4f498c1a18ca7a3c41b1e8b1c043924f438c1215e27a0c1db003a0e826b3c0bf1acd0f361e685f29ac70ff46fb8d63082d3cfe04a86569e7b149c33d4f3b8e5a1cdc2c84f3982ce) (q (ReplayFast.packedGroup 6 0x25243d08473028e19ca70cc5cb1c3225bc27790550c61386670c8f80a0b708dc1244d9da0a61bec38690590a36137c274895b1dfa12d417e8301060a0e1449e8d9d12cd41662698417060224f2829d05309de415e098862ea0ab0b0482450538c0625bc0aa90488ce70ff405684190ce635e2828c2c1209f18bc826c13305b1412e274851aa09318dc491504787d6304c5b080c9188934ae2cd8d2b0af141162ba85f29bd3055c6f44fef86523fba584c53316112d460ed81fe890b063c5a841e78392079a23cc47908e212144e14fe589ce38ba76acfe511f12c9e3328b271daa2c12821c5a90ec9339618c840508712fc62de859a961316a45844bdb8b52155401f8bda97bb04fc1544bdb8b522fc47ba4bcf979e33945ee81e319592f3e5e781df03ca2f6a5e7cbcf03c2329a820c03500bd37060158dc0a07b059c0ec503b8466092275fc2d100090fae1f580e101962c6a67fcaab1d7e2afa670cce116ee06bc67f503785d6007a245c48b130a12144cb448b8902122a816c39f0a622fc617585549613005400e8f74818f031c6028b09019e2fc2815c86d032e2a52781c2210401031e0638f031635031e06380c9165d33f611081db03f50bde17b839899f309c409d826c99eb2d8467a81af19a12d5e5ab8cf906aa33f27d1cac51f462a4207dc0fb09812d46697900f015e092259bc5a9205207620bfcb51166e05fc64d4fe1891e3f82245c48b12fd40a60e9859ea03702bc00f5019852a091a807c235046e007a7f7c319201d0f1601d83c496a33fbc5a850138912123c513500f816a3fc2802c24f049a08c414a4ff39fe6404c54c4ff19d4a093411a801e9fdf06d40d38b429fdb02d41274fab8b9a07ea7c7cf8f1f5511fe7f689cf13d211fc5024fed9fda121424089c69fd7120c80c4b51998205fc5a8432d807e0cb411882ec933f267c7f4c279050620824cfc92504fa211a052c3fb133d028e05180a50be53f7e09981249fab373431084cf07313f462df859a9f9b3f442438fcc9fa3277423d89c09f573eac4f44f8f89123e3a53fc48914fd3f3623989c29f9710341cd4f9189123e427c7c47d13b929fe23e8a7e9bdb3e3c243847314710de66f683789f5711cc4fa4f9b8c6e270a46ec48908fa23727c8c47d150d11e64e0847913b93e3e544847b145d312e473847311d5311e6258b1506b2311a22fc465027a117a7c1c9c3017e245279cc923017e27ca755c5251d553cde6c683829e5f0ba41a44f1d8a4a1632787c2bb054d3afe1c58a669cbf0fec43b4e4f817e3112711c7570c2927ae1fe83fb13d5382e1198cb298c30c1c6304e01856237526fbc2bb1ba9359e26a86210b8a1d3a68ecd1d1df9357609885189a5b0fec7bf41ed9e3a07b2379c6e70de533de1fd8f9299670b147e54c61860a288261dc3fd1f552b161fe83ff15112a2e23e8aac94e33afc6924a5b88ea2a0a0e0c233038114de29b8f0e93ff0a0440e48d780820cbc37ec01d032107060e080b5049a03e46a646df88ea120446e459589be401225cc4df070a12d21d6cf8f0e3908ee1838f6f18c1070611d81c11e7234b47cf41c184763ce469681c11f4108ee79c8595047612e472783ad046607047a786370a4a37344fb901b07fa0c1c376854301521c741268d611fa235322cacf39075a070479b423b8972393c1d6860b03822b7454c8ac70b2a08ec0e08add0a4a0014079862d1b9a16d4711901a8b2b0aec1d681c115ba149454c84b91c9e2b1c47c8dcd20360e2c183859501e637dc38787110e363e0a2cac2331fe22b741568d4d038609342c880a90e6e1bf47f743ad8972165479c863507591b26364864e8a07403c38e44fb8c72230a1d6c2331c9e07047a786391f7e37341fe89db1f220e2c18384fb0a060eb425a46338e1a1cd425b903109be16d4319459583823ce4797423b846608ec15d8fd501e618b470884df0b6a16540e183f920623afc25b44b99e72070411984b90dbe3d3c6e6901b1e6e235c31b8ac720862aca46bca0313da382c81d48b98e3e1bec739903708311b7e25c823303823cbc31a86391b9a27f44fa8a1113b6382c7c844b98466070407e8d4d1f920fa614a8d3c847b0e146fd41c19fd608f46b781c107d234b44ff823d0b0a29146e68a6d15260c041958ad51c9e2b041c5839d11e6221c10c822319ed08f60e083e91a5a27fc25c8aad1b9a29b47ef895f11e62b546ae823d110e03f405f821915820e741c58c3a897334b40e083e9097227fc6e68a6d15aa2b041c5839d155a3f7c4af88f3047a40b444344b9899e03f40e083e91a5a2ab47ef895f046616147f4823d094a221c75c8d6714890fa60e08d2d0c7237341f48e4f1ade16144fc86df13c50fa60e08d2d0c723f7c48f89ef08ee180405f84b9082635741f480f31f3512e669681c11fbe18e448f89ef017e11dc11e8dcd0b0a278c4eb89c9065612941808c4c86cf0c1c81441c1917235bc7278e5f1b9a0d9c6968fdf038223dc54b8a71158a222c2c2817b1492121c80f41c18466161419581c111da235c4708a8b119907061ce84b90382255a25cca5b097221b44288a8b890e3e4225cc38b02f62a2c513830718c232cc38e8d4d01e612e2545c30300aa32cc6d08b6694b7296c8238a18838322048208a3b04f205ec10c8e4d00aa070245cc233151602d41248dcd1a5a) (ReplayFast.packedGroup 6 0x2e741f2812d1706019404186610d1a1b142dc8557034a39a412882b917150e3e2eb8b98833b067c00c80c481830f4c171838e804303045ca8ec5173e00240108ed881830dcc03040098b9a2e32003c04504b2001c32d86630d16002c0ce4007800e00240604d89a01e17ca4a9c0cf15c91bc60698b9a8db7081c372419980ce083432d409b85da390a04acec9173500863788b89040a0124764837b17362e4c1708da100b201845c3802106fe056c0d38b9907aa02544a9809b0db62e0c6c4819904b204dc5c846f19d8a2e7c2b486f103413b160978b8106f62e4c1f18ff31d922e6c76286db1b1236840308059170e0054849857f0341424e5c482110ab2056c0ce825902622e42809c2e117253fce7648b9b08863b660978b809cfb159473e4ea98b563aa268aced916d60d6468a4ed986a20d545bc4df79fe612448094c4b807a02e2610cf9f1f4113ee27d88f8983b30745978c8501aa308260eced901ae03b460e4c278a46157a5f4c0d701c603a45f44bab984e078c0ef8baa984f2e940f08c26983f312c6fb40fb899e03ea58ecb1d01ce035460f4c179c92305a60cd09318320ea45cc509387560e945cb509195ba120c552508f8af2161a3c8c79115bd423618383fb0dd9422e1f286e4a11318d4443508780820cca706c9c9164f18dc52840ff81fe0012156c2ad026e0a9a1e0c3c107ed1f463e8814d02921df23e8c841028e1e1a332c6650fa2121c3de466588f611cc3dd40dd8cca2c9c06e8b0101962c2a5fcc3b9097a1a725fac14b1af12d361fd847108312bf61fe80ad08312bbe57e8bf895db127442443db8716383425a42e787b60b9a2f1c5e317e92bae5768b4d15d6077c5774b4d83c2078c59a4b33885e0cc2576caed166607945a64ef389ae0c8c77980868a73182429c4df3881a37cc25fc139097d421603c81fe830b14cc0c280868ec713c43b141d19a7a40ec01e81d0a10718d448e50818c72258a83fc63913e91cc63238730a0fb1a3c2a1507b85823752007c00f033541e61df8deea0ef18e456d507592c641ce31c892483a3073c0e88190a02f17fc80b5071852641c27b2c133025a3d92838c2bb1d4e04cc7ed426b8af216dc13585f2a0df360c0cf816f048d41b622a8db49b6f00546db506b806e01fa834c235048d419e30584f70c5d2f7609c8bdc92ef065c113825c917f22fc50681c912ed4196021804500922c5a307c60f20c7114c2db50619f02417e09f8668a0bb187c0fe402f805e01ea324c3fd0a4a0c1c2a1838b0c91316e01f8432893314d424c4c4589b210e21e3c3f3078d30f62de86c2980b2af42398aa280070f8c0014057810a015a3b4c5ff032e1da25ffc2c10c5d2f1e26b843a97732ee40848105178d2ee65dc810b18b52fd65fa8b9497fb005c02e4bf997362fe40838c0497e72fcc0838bfc97eb2ffc0838bf4845b0f8c1164b11962230f406980d116c130f65888b1301d62c6a588c0e901ce033c6224b0d961a03a40678c3c961b417458848a5961a03a4452505d81a62d62586cb3f01a62c3282cce6103a541562fd85f9125540e62d685ab11a601bc5104ed7802640e214fc227053d037606e81430cca3b5c593505394ce02fc49f503980360cba129cc2904a6308a81bc7e5029a1eca7f2c79d0f0e065c3f24f4182da067a789c2f106993b066d28eb184620a3401e82489247168c49145bb87ca16ea74bc045008e0982737c5ad03f538e626484e9098138b604f80c49c33132c7354e158bda3a5c2624dfd8be217ac2314df791ce120c47c4c4b891e122447048dd91ba312a6cec23120710d9619d83649b330a346ba4d77851a375a2bbc5250e461ce42bb85448cdf089c6fe82b30cde1ad414f4d63808240da35ec6bd096d323e04a83ec879700142e485970796076c00e8d6b07352fc66bd81a292b740ec0e9495387aa110c762493d83ae05d60e981750b31248e297859a9223132c78948a5819e30b23d0c0f51b311dae71c855e81e3023c04980f08ed3089c159825c8e931c7c39a8e3d0aef40c40bc81c303f5146e2df8db88a1312f42cc44e58aee068210fc209043d12662d08bf0831b16cc0c643cb8b2e3d02043c5af1c2901d60438074879313247f24389899638b21c3c4d11cdd08be1e5861f079108b62ac87491d8100ce0198d7080db1d940e04011a0a63864643895b0a1225bc008806d09a213544a487a109120ff405684190e021d7c31b89231bee3f6c4a982750bf21852036d0531c3201b2008d0531c3200444a484d100db13bc28d40119222414c70c8c8712b614244b784f90ed61da424483fd114a254c6ea84ed0562146c758851d09a61e8424c893d015a03d4499841906021be43818d631ac21ad433c8387071212dc14f811109ca08bc116806d0021321e264904a914b244427783fb0a1225bc2448e1920a6146c75884d320aa1e8449e8923015a03d420c87030cf2044403788a50442300616082da8a13142449184ef0e0f0b047534509a0ba127c4a48e1920a6142428d84a11266126c4a983fb08d6367438384df1aed142682e849b12a6127c4a483fb094224cc2358e1920a6132426a84d30a1241644ad87a1127a0e7438180ad028e0c0433c810d0226323c2588c01190e324e01f8d4f0171323e64983a7191d417670c905309de14726bbcd770afa25aa82ac4d109aa)))) (q (q (ReplayFast.packedGroup 6 0x2e6623e8e4e972f0b042e58630972b134c7c34b939cee1bfa5c8c30707f602b4751416f82de346a5c7c4031f66366a279c4e91f0103ee27980fa971b183467c4b8b894e0fd42544b89831640125c3c49108fa12245114b859fd64054513847b15012cce01f8b328e631cc45d58ba89707065c5c0c0bf04c12d9e09e8ea6819f31d461880cf16852c96323875896470a3c6eb4b21865e18641764b1185262c42589c0f5028e0acc6bc8e03053d2c4612385eb0c392c1e459863911992c160ac80dc95cb0e2c538858c81c70afc07149538c6a2332010c5a30041218e11386ce90a711b47af4793993632bc12c8c288eb3148c2fe85e48e9b0b04833474b8ad2069225fc4bf02011d0e5b483a716cd1b765d78c4887430e8436e88628e6301ac5d58c2503ca30da38bc023005200ac59c47159bba0d12378c015003202e236ece6307420c0442943d1807e370a1d0c7931cc508be1e884cd074208ba36ac5bf1e411b16304862e8d1b38b409d90668ccf0f7472342e780d20b9a331c3070dd9195e4bb8731202d18f62c78e790539183e2d68ae88b7738240c580d88b7300dc03c4575832e2f422b9cddd069115663ac861481cf062c30f80e71c4e0932275c40f081a34ba272c4eb01f5138e00e81d288871824301858687d70e5c2ce43e587ca0fac59281ab18e50fae0da81a716450f966378b21035e31b21efc5ad1d510e3e00c8013032107b60f6854486e304fc6bf43418b56349a18dc5bf0c590bc6807824c85af17c480642b9864a3c02157ceb11aed0a6631b89f684c7070c14e40e3846235dc1468d9904da00f473340e19e0e0384244848f150103867838ab31e0e120c54440cb81962fbc62180e11631032e0658b0701aa3042065c0cb01922d7a040d0470102098c5f680e31625098e06b80cd1609067611082d682df34541af8b7082db2c4460e40e786320ca42188ff081cb0c6c5e340d98b62155204cc4711ebd025617e8efa811f02dc7d98e1c8107062405b824c81030fac06c80ed01c9017626683d0808f159c1a5404584620a3c12440218a5e1552007c2a903b500262b99044800f00245728007069e0182004c00702de2e6404a8b9506be2e4c1b58567001e2e7a003c16f1732001c1eb8b9d027a04cc5c08b8512a605bc5cc800707a62e5c1eb8b9d012a2e540048b9b06e241b2004c16f1732001c1eb8b9d027a2e0409980d31709001e0108b8500122b940038b910276098c5c0400782de2e64047804500122b940408021170a020c5c48047041e001c5c0813d07de2e72003c083171205bc5cc808f041e02545ca8007087a0174378408182de2e640478095172a020c5c4806900ca02045cb8b8305e204d409b813917022e445ce8007087a11041a28371173500260108b85001201945c18135013100260418b89001e2e7c07382050011039e0078b9f02de2e64047804501062e2436e81af001100860b78b99011e01140418b89004204b40988ae517062e44032820f0dba06bc0078b8d0b9a2e7a047c08f0126039a022c557012a2e540228ae506e602545ca8bfd068d01162ab8095172a05bc5cc80831712011c0b68045068e38ac1748b9700d2392432b416d81062e24107816c808b011404a836f172902560b78b9901062e240238095170204ec09a813d025e2e445c18b9d170a083c0328093033a2b941ac83ee833b067403041f986a237220cec16f173202545c08135170601940418b89008e04bc5c2809302762e44107813d173a0d3c1f7409583f22e140678ae5033a02520fcc16f17320f540418b89004204b4099813115ca2e0c5ce8b91011e11243a1419d82de2e641ea80831712110c0698b85004204b40988ae517062e44047874282df05bc6c88ae482db05b45c8416f801e172c5cf416d826204ec04c8b8481d739840ed40e7970a00845724083810604bc5c280eb010604bc5c2800f008a039c5cf8b8f04d206940ce857520c5020e04182b91701020e0418b9f001e2b92041c6d5002a01640418ae50133033c5c0408382ca05b45c5816f01062e14096813117060abc5c882990b9a2e2c5c38b8d03f2077c3fc405d86e23c1402e408381322e040978b85010603ae5728059002a067c1348b8f01d60252041c099170204bc5c2800f01ce2e7c5c7808304d2360a04cc38f04a20ae4572800f019e01545cf8b85010604b409981651b0202645ce84e50aae2e546c7844907c2199c31e8340871f067c00a816500b22b940078083173d0d0e09c862e857300845c2826381a60252041cb87036a0022007c00f008b2e6c13180e9025e2e12007c00f008a2e12007c0cf01ce2e045c7800f171209a40d2860f0339003e15c80cf1702039c5c7861b07be2e54045804302762e4410981351706019404187150cbe1c5c32d868b0db204f45ce838f0b761624007843d07ca0d3c1bb9013067d003e72d834300aa003a1f2cb9d170612ac25484f91e2a138c2588b9707420e7417584051e010f7e1b7845b1be20d1425584a905e6134421c438f8aae15643a68b94808b0ae4021812f025a04cc0988b8117062e745c8804517120e3c10980650cc21d0c362843d089216e45ca85570e950ae61f282b9173a04f413142b987c60f941ec83df172a2e745cc8b9706da41b2022c0cf170a011415c838f811a023c1c78b8c857304c45c882130266) (q (ReplayFast.packedGroup 6 0x2d3430a80a904ea0922818c2271c06249a36ac72d0c861cdc38e90311ce6070c0e4817918522312131ca21143a17dc50d852307fa168436a8927044e1cb435c826309be357c3dc87650c6a2862131c6d5124e089c2df8dad0c560ac42f382631849404e31b8a209a8735fc2e086090a6a350c5c3447988f23d342c34ffb844e17ec3964f4d858235fa25cca2d0a4a0e2c2da8f1d0e6e12e438cc3ff0e9a288a25cd01307b5122e31a8a2688ff148c11385ff20f911e623c8a430c6e271223cc48b1c1a12e481483fd060e3fec4e789cd1efe11fc23c87191c513466292838b07fa0c1c68c8f5f1d221bfc14d8f4c9ff70ff41839033071614943248eb31c52137c38e87230b6a18ac6b087330bea3fec2c8829b0cf940ce31b8a569c530e2c71444b9897240a65178637138112e62df84b90c1214d45c38d7f1a87350c17b826a8973383418385bf0972273c4e58b93138618d43a789c69acb179c18d44b9860e16fc31c8637149629543a78ee50e4a1c042cb8efc8917261c4bf8983131a0c1c1fe84b913160e2c81489890b823aec24584df1ac940a61838b931302406e3058594897325fc1fe85bf09163bf437c8d610c6a26143a789811726262475d84b9170d405631b8970a0271cb426f82271d5e24a2806c307071619248088e288b2b0e2c18386490b2a38a238cc5b50e9d006600c8718891725fc24584710e9e2602088c06f022140065288ff38c6a29127f5c63513093b6e7c582271db53fa62fe85230cf53f8e31b87aa98c328bc6308a509fab14f42f94fd189d235727d9c4e90c5536c62668db09f3b14ec1cc4ded9c0e37b2756c4a91c5f182c71781351d593e1e27485189b6713c42314d39825a04aa66cc5ab1a71195627489c682bb00a40f1815d00e219540e54449889236ca615c0b320351e4e143827912691d0e3a18af284ab0d5466c42538f2609541298c2a9eeb062c1004f3f8b5e349a79bc3fb10c52c06580824c856b02d470285f11889097605a8e050be210d20cac227032a0ad412e4f059e0a0932793c489015a37ca78ac0b90499096658d825916c52fae0568bea9e1f0b3c6bf4f0784663c3a782c5f1109138862648dce961f132c71048a5a066303a069c3e5161a03a406988a5034e2c3a585c75b04c12c062f88438824701ec09140cd961603345804f038a46366a73bc6ff0a4639da780c0b5188a3bee2f882489def2c745ad4b35835a2cd258acb1d162a2ca60688b289dcf0c1c5c94ed989a23c9a295c4d10a2d14a6294852a9d8b06d45a54d53807e354a758c60114713aa60208de28b3f41642cf4ea3827a04ec7534e6f89b210ea735c0ad169911963058d3108c9399e163906698070b046f246df8dbe23a423888e0979718d4428410995aa07244d64105820a04240838c02820b001c0828bca9cc71a840f34e5b8e52157a68cc38b1f39024e0448093179920f624e84d108750a16690843884f70a1413d89f504fe20f213dc27b04ee21fa142c81912aa0a1448d4cf387fe277a207c5f3081e103400f4c5198a225a440f8285123d3146628889304ee282a628c27f04f6210a5d7cbaf18a21e5c13f87b698a309dc14287a2975f1de43c5827b0ef91b765d786dd17620eac628406988e2120443c406780ce01a467943d387aa0f641e98d189c9f18142be8fcf08020dac22f451f8a3e04cc28b4e4987ea3cda6aecd5d0c5d37ae1e18dee9b6707e46f58db284ab095c12a4e47900a18d44064e439c8611cc24489549c87250423e894a9c570f6479f4e19827604bc16c8222990704cc3174c1199062d7c60880ca990736841274c119822036c0978c829c0f10f47f084771495380e75782bf051a41320f6c21902f607b26f9c3071ede3e2a6f6cfe1147212345594d9b87fe363e07a8ae49af31c542bc450181ea35e428090009ae3052424186729a9703d45f64d158b7e3e02689cbed1a2339c43b440a7820204d4053801b068e11a2685c639136533f631c8a3a8d4b160c4e343cf8c6e25ca10ec0750d4a0872035c06b079d32be29390168d7b0acc07a83fd0d7a0a7a647c15d02b632fa233c3a708cd31ce2008e3088cf0f4c2334bed85660a7a273c60508120f24273849b17d931be2f7857898db10242788e6b0c162fb609a8462841b083c1068cbc8fcf2fb450181470fcd31261bf85d88b87102427887631c32182c5fe813508d23ab42e18f5c988716fc3b14c3d8bd617c407544bf897e13121c9c3931be51da613b8768986f0f6464741f987aa07e216bc0b705ad142e2d98d6a8783142c1e043c78b560f1a614c2211cdd015e0118056984b16847e84c1d8b5a3c0a5fec4cb1c0d16e608d85b8970f168461e4b6f8b5a33f25b2c5a120512d462d68b508e8b3b9c7ea46f38b523dd215bc091056d0f8e2478fe282bf0f8c0af4597970e37b22adc2871fd113fe27a855a85e70ba41798438871b00f46b8436187ba0e9427f838d0de61d121aec5971a9505be0b78d1506b60d5c1a98b6882df05bc5b2836106ba2dba5b2cd1106c62d920b7c16f1a25192e3258d0a97df134424f85169727148c2388b9297db05240a687b497a313c42658ef71eba381a5e3c5ad1bbd18ee13c82b3173914ae291852b0c7525de2ff897697570dbc6554ba98b823c825c9cb931aa106fe0cb81be973f08943674b9d844e35a25cdc523202d) (ReplayFast.packedGroup 6 0x130e27887068973026413186c7091612e42728dcd0916130c07d85178c7226fc4e189cd1e5a33da272cd9504c5130e2678df9138e23346ca8a4910a2288c2be8a468917133c30184e91c4218bc09b84e51d620fae7e584c2813302642d58d6b04c50e5e2788ebb1c5d0cde2d585bf072e24f41f5409984c6026451790290a2e122a04cc263066e026430584f117fd02663e08747066e1b1c10190010132288451c8cf714ad026631a8a1906ce28cc5248b9307f602642fc852516ce1be411386428f830cdc131851789d2132475d8b970a2d1d1e3a383370656098c6218bf50406128c8008fd300fa1f0431a8a2118c2234c5f387c68f8328641b387c1119a2f9e0378be69fa716fc1fb8dfe9d5b36d42bc4bf589d20b046d6474784c61d1c07dc40901f51d1e13183371b2a175436382031d5a3f4c1488fd71472295c5fa893507f6149438082270c021d1a7ebc63506ce28cc524892f1fae0fec29282271d213f4e1318f21899e37e2756c5d5200136562678dce8bab133c2748f250c4217541608d949a2b3d742634337866e24a25faca211472214c52544c18b7e36b431585e9026e130219bc6c704c613a42648ebb1c5e37e470684e91d76388426483370c1a12a47e84ba98c1a0b1c3174337945a0cdc4df89cf13863b9c4e543378c6e28e449a8a5707f60acc19b4a2d916618dc4694a2b92a6234a514c4a5198525fe7c989cc866f14940e48336918f142c466451789d23ab428b47bb9f2a388a3adc4cd1b8d1b1e36382cd130e1b1c131875b12fa25c44c284e91d611d6e4b8897f130a180c26484f31fa216fc235849b131633dc4c0471989d21c1a363c263131a1b1c7f584cd09d23aec7568f848d8f098c4c386bf131a25f47f5897f060e26342748ebb13122e4c83d898087b71e848118e7484c71c8413182cd8c060a4c82842638e42098c1ed897f14522704522884b1b9a1eec2be8a2b0c06134c6fc88c7028e0a0c10c8e7514461c9c51686c706360ac416644b78a463c821edcba90e321c84709875b19fa12e41ed89c71ae21eaa1edcf4b01ea0ff414783db008a375c37f86f90e0602a40bc87231ac219e473984b717ea34545244f7b8c7221427a5c6390f811d6e2be8cfd07fa12e43ad89cb122a20dc3d58f238a46089c2ff81971abe40446cf475b8eb6391631c8a468eb70ff4291875b01ea3914790c2270bfe3c2e33d8bec8eb71dfc3cc82270bfe1d6c3b44d1589be3452758cea71d5f04c45ca4e8d81ea344a67eccfd1389398e48a8e458c7224ba709c971130b18e44c24d8782ce30926b9c5ef046a34ae0e98c249a3f18d44974ba99b9a098a5b3ca47175224ba572c2210b5616fc2ec8621076a0b046b28598944b18d43e04a1f8a4e3a3250ec635147524a649489cf0c72292a494c6370c6a271a39bcb870b0d1c862c3837186e23aea38cc34104c514d62d585bf1e161d3c1a28587088614d469546d59fc61f1a35fd015131919a607a8afd1c260a7a31eca1d1ce518a61138525039239ec15185b50d721d3c3968601138512e680989c887b738fc7e98044866f089c14e863d0d7216d4396874f1d610a4630680e284c7098c30183370c520f6c50f8a1712fa284c50d84b90522249a25cc3fd0e6e40c429286bf0bfe1b542da8669056240ca1edc263066e18a43908a2512fe28a451685250e323abc79084df0b6a0f6c2ed84b88e3324a438c838b0d7e411a390c263066e18a4301872115ca0a4614882bf209d2b9668f8ae5060e24b42be8a3f08fe0fec3a68a3095cb0c1c806885715ca24cc1488d73057e11ac0ce901f02f62342572c3fd08fe4112390ca3d130e293c1fe838b0e42137c7bd85270d7e0f6c79189308e433aec7578a4d12621afe2938ae48c53180c160831a866f098c19b8a1712fa284c50d89bf07fa3e7450f85250d7e1c84314905e944739d40bd8219143b398c39346298c52180c118828f16ce09ba35fc9bf12fa249c35f87378afa287235fc2b3044e1afc2ff8ae50b16361a390c52507fa3e047538ebb0b6a0ac450e86bf1c8a249a35fc2270bfe179431e86390d7e072450c8bed118a3c2407a87b88b1b24f417b9058866f098c2c68a2514523e74516904712fe270480483ff1446176c1fc838b209a14947c085b51e3a18e439b8a270e420cdc7a5504d89da2912804d009208f15f451550098a4a0e2c57289291c8a18e42778a269c8b0b1c7534ae5844e17fc3968dd90e6e4022522c639144d1636131858d1f3a347c5728a450afa28fa522cf9d1a3e2b945208a4507f20fec51889c51c8a13b467e4e45938a3a9c09d8e4519f92916183847f125a29147c94ae5860e403457290458afa294a572c3fd08fe2b944994d1f930640344c54ae59dca1c943808efd148b11ac71f458d8afa261c4e48a3d07fa29347ce8a4f0a4e1634830473d827e3e022c6c38b0b6a0f6c572858d09be03d439e8ea70f861afc31c8a451e12233c16381c91a3e24c2809c63914893e762df8f810c0604fc18d44798b3a3e74612426388f2285c510897d1426286c1fe9013137e40c413185c11d7635fc6a18f2109be0ac450f89270a4a17ec6ec90338a4a1cb435c90450da9098e81883fd1436288450e85230bee098c50f872d0e8e190c36a86b90e021d542da90330c5618b426f82b11bb241162c5829ca06717ac3058a1508e2))) (q (ReplayFast.packedGroup 6 0x13446fc88a9070e26042fc876d0ede0a441a08dcf160e24144be898b08fa02fc037852501e2260c20184e91c723aec5fe80f313120e141d88dfb1e3a18540e381c50b6a1d5c3aa86310e3e19c437586a905560ac473a8543021e0ebc12d8d6905fe05141f7822d089503c605f847d0bf21db43b783ff071603c44c48ebb09be113425a412580d60494047423d9a463a02115c08f1fe6261c498822700d613441c383411b9e37e451a8a1b149e233c0e481250f8608a451e840309d238e475d8bfd01e629341c2852707621642114c38b07fe03d47aa84ba824b13446fc834102ae02d438281250bd2131a0e1c0f51d7635fc26f82b10e25023e047892882fb08f45fe408f9c1a01ac1c384d104f237e40e183411c66373c04789cf2072051c27f8a57144228e40818a4307fe0e2c11480f31f9205f405f893484531c2c25d417d84660014377813b003a0e7c03e8bb0811f023c1438a28811f0e1c2688df902060d045168dcf09f218dc4df806f02fa100c32a8e39011e3d8c09a807f1f060a545d6417d945a05f42778f6282fb27344e289bf0716270c3b88773122a3e0c07889cb1d7604f414a839d188103c61ff838b0a4a17e423e86150eae1d7c38f86eb0e6a1b3c3228e731dca0ebc2c88f1d045208ac0be82ff01e20f640e2863e838709e4706806b070e070c4e788d3131a28e44e082a10f2618345d484f3080614d671c84e90ab113ce52b8a4307fe14d2150c06b04f226344e083871472234c1508e21080638e427484f3126a18342ac42a180d609e44c689c1070e28e44698a4307fe0a8452b85358d7e0d0451042a180d60e1c51c8a4307fe26344e785351752350c3068a55096e24d20e1ce0d04f201ac1c384f9145a070c1408b97050e18344e1897117520a8420186551c72156609b862e854327344e280f507fe1afc1a089be838701ac1c38e0d145a13e431b89c312e211f42fc81c31c4219544e68bfd0a4a07241c285590b21070e035838704f2383431b89c30bf211f44b88a2d138a03d41ff81c30c52273457b81c90c1a388c35b863305620a8235fca711d01070e0358387138627141ff89710b7e168429a8ba91a86179c30689cb0b36245429181c3044e1ab679985e484f309e4494443b89b202d46fc86210b5610ec255840108721c1c805427996ea1b5403584d11bf209e412880b51b9e098c1a08c45201603cc70586ac84f30a0413c89ce8d5b01ac1c387470d7e3834314ca2d09e713cc11384f9139a149431481c91cf60ffc15185b5138a1ae432a86ad0c620ac45ce4ba98b7e168471085350b1b163423c4b978f2624525bacaf716cf13bc5d44af795ee2452593c0f51f8924c670189308f33380c3cc49c181e603d44e08a42960f0a04701890495ef18dc49a450d80d62bdc1c384d1130e28d44988a3d0a1a089c15983ff01ea137c3894af789a2100c71c84e91ead291607a8d2494530a2441b49c1880638e24bfc1c91bf524f621c8b01118f101c20281890306007a3e0c4f11c5d1d1e7cd8a388e3303ac0fe43a785a6320a1d2c6dd0e86035438c8747074e0e945ef47479a0a0eac5f047438e862dd41d283ab15ed1c665f18d0f0752341a263c13709de18ba094cd39025110ee26c84350876101419784c7007634e2383c13720cd1c166f48e6518891b1e26c80b504ba39bc42480411d6d145e521847d146114363018d5c89e70acc5f68e711739122e2458ea6898f354c1974263816a098a261c5ed0be235e2245c1371fcd098e2f8901c80d701ac1319071091512e6378824c891701ac131847f85760fae6bf8586872f0aec0a882da84c7098c04c806a83db148c03781ec84c740a4035809904c624a21b3c5b50562379214dc72b202d098e035809900d6098c4e489cf1c161eac1a089bf060e1224056841d0dfe1c8c14d89c31dfe3b944e5429b9726272c75d8d7f09be0b0c382891484c72c9c03583410656382c31b8a2118c21f1c0a38263058a3752131ca390952165c5c88c8911a604bc6fc8c4d0a1a02fc7b18934813308cc1628bdd1d4d01ae035874d013107ae14982dc8133098c04c806b0e3228a2035c06b1382098c0f584c9148907ae03589c10132098c0f583eb148907ae4e08e21148901ae13180990c0601ac26681eb081213c46218ea7026e131c7ae813b08d107ae131806b09920a6c363809903d60d9c24582630d8e026414d806b099213340f584b906cd07ae2df84f51f0101ae131839705361b1c131809908fe0fac1b384c30afa122c23683fb0b5618e44e68837139614947bf82fd0a1622cc0e4817b1cea1c7439387330d4216440f5838500d5139e5298df91cea2342261c2630d8e026414d847f07d6145c1b344b988da0fec31c897f137d0d9e4e38a4906ce15f452388511446231a1b3c57d06cd0fae30184e90c5e04dc75884e907d638e223fc29b0d8e098c04c8e211b6215f41b3847f091718e44e1447f9bf22c1c31c89bf106e272c4298f451ce90d9e5198a1906ce291c1fd8ee508fe1c9449787011c7e11ac7af429b8d8e122c04c82631392404c3e189c90c0613a426484f31c42139c7e88ebb0b6a293c51a846b149a0fec29385fd028e02b420c86ff0df21c0c39c86430cf2043414d858e8917098c04c84b9098627042458a448bab0fec272c46d1f2512e613180990972130e26185d51451) (q (ReplayFast.packedGroup 6 0x2a1a362c2c517ba1b1242accf313b9212618f831107b2348457647d99ada2aa23e2c48f151519d60c384b8857f02d415a8c45031e19d20fbc49d09b202d415f825d107a37a40fb86208f8713a40a9479385022e6223ac4750f26251223ac48108ea25023dfc6130c6e3e3a3dec4ef1db103e607c80048f4b04ec31747998a4e3cda3c9c4711299172629387ea8453042411443df858205441ef82db02721724318478d9eca3f6a3b9c06f01ea2ef23b8c5270716096a23ccf7908f11dbe16290668edb059c25c46bb8bee1aea3b3c3fd14891d8e00e801b002e064478a475f863e0c44807445f8816117a3a3c5f108bd1ce6123824f0166403a38ccc2b04991c4e615900f04911c2e09f813b08c11c1e0aa904a8e0b0a5481d46eb81ea3ff236ac1c90ff51b1e1238249071e312a361c1d51e0d12e611a84b88d7f18dc841425b844e096a35dc5f90bf62542356c63515b113ce31a87e483f713cc0fd4675830e348232ac3290632007a31fc5b30ecd18ce18c823507b118a645e8a09039225d22e1c63512bd16c621b82850b27134425545918c6e163631a88ba84571834161822a8147028c05c412b807200f409545598ab2164c3b1455989e2379a2a1cd210865145e2d88f74889b14c429983d880d301a4226450d8a4e366a27fc41d015a1f6227ac99508ea265a279cf7303f9139e6ab80a2898b11f42448a828977122423e8a84896f007400b8190896b2ad45698e3b15350abe6bb82af032112be20184cb092712fc05084c4828334842f940c381860502245c4030be511fe31a882e88f3296c549444d90d211d4436443b802a10ea225c38f082110ee0c4824d07df00dc5a843d9816e0f621f5cc5b08690f6e050810087b302c400f43c189923f421d8c0a101710bfe2498c72857f02d4131884885433ab43614287844e08f60e48228811f16843b3406b80d60b34047423989c2357a116ce6103b103c61618f63047203c2115c239054e0aa4734813504e505f66ee8d3e80d7023c04c806b011e0bfc047806b045a08ac15f817d1c7e367424b857d050e08f44b889c3138a272c41b89c711660f6c3d5423d847a2612143c60304f30b1c18d422d811e01ac17f822c847b3dec31c88cd148e288c524422d80d6023c11582bf1c2609e41b883b1047a08b44e28287122909e6047806b092e0a8426b8e4e847b384c1b883b1045a08f431c8a47147609e449742a180d60afc1158e13011e35bc15043b189b202d424581391fbd0ebe2df85a10b1908ae047806b09de08aa11ec77f109e03d411e42bf9392404c047806b093e34d4147808f00d6127c4e4850d0f863734363417d80d6023c0be860f057d0bfe27a8ea7026e2442143c0f5050e09e411e42bf828a2f1c6fc84d71c260a84022842d1c7d0a862be8f9d19fa0e74116860301ea0a1c150840117e205647318f531a26065c4df89cd138e0e2c0a48c76854303d411e82791cc50a1e72289ca84f303d46898f2307fe270a11ec8371026213442a83ff096d08b67a587aa84573e042e58bee82fb2724809806b028b13446fc4125863636b42f580f182720aa2047c08f08fe01ac74e80f0821f13841ff8d5e81e303c40a288d302fa1f1c510806f024a292c4c68a51011e01ac148822b126a052452180f50e12043c51c867505fe1ce47408a5682fb049421d806a828b03c40928a4b131a2944047806b0c1e2f1c0a28a431d3a1f1c49a8a21044e05f452a85230582070c52b838b045a1d3451c422d844e274a0e1c6c1026636b20becd4303850496078898d14a2023c03584d1028a37e449a88d3044e04943e389c1070e28e426883411b9e288452b81c904520a8c52186bb09d21ce40be41c5871602fc0cb8c3281e3023c23f80f1038a0a1c081806b1d3a2874115c4030996170c2558e251f7602c425f41c5811e05140e241c39bf208842d681c2838b071425780f100d610ec11689531a3e08f407a82bf011e08ac0e280f1047a09e43a682a084f303d411385fb07fe09e215fc5a10ece01f417f82bf05410bfe305840120b211e215fc43d1c0e18d42558a19017e01bc5da8135178108f611e806a845b023c0e284af01e201ac2d682211bf21d9c68f8227050e08b42c381c38c12170475d81c31bfe0fe41e08718854318d4519428780d603c411ec43b144908b66a18586838b3fac078c22b024a03c4035808f09a237e41c382910682373c0e2822d050e089c15f82a11462285411e8a368543089c2688df90522373c116838720aa0bfc0e482a1044e145c14083af147e35fc1588d691ce20a721d7c6150eae1c7c73a884e85ff0e1c2688df9052241546e78a4108fa0a042748ebb0c2a1d5c38f84e710ad0afe3e287bf03920a8620184e91c722ff40798385054639e46fd428789a21e644938933125a08f60e4840309d238e45fe80f3070a0ec46fd422d870e415446588c911a2227423e8281080613a471c8bfd01e60e1430a87570d6e1cd414f8f691e3907166fc829120aa0714116823d0f7a285451b80f51d021afc1c583f9076108f611383ff047a03d413cc1c304f214940e486ac84f3294c23e82810a4631fa11ec7b9047a1f1212dc1c91e7508b63cc892b124e24cc0e3c0f507fe1afa0e2c78d11922314468889d01ea0ffc69285251ff61c3a078c125011e08ac07887a4828b0afc1f540f180d6) (ReplayFast.packedGroup 6 0xa0423581e8821b18dc0868095091e124423e86a5070e160c4e1410d8c6e0254248806b0f7a0254248806b08fa123c140810d08d6184c4f6860b08021ac44ea8bd113ee0e741c5876f117625cc11681c9052a33a20dfc3071c5104360df810d012a1224140846b0c2618dc3df81e98c163bfc1a081a507820a541ce829c837f0514086c0950912184c7a88637012a123c248847d050211ac30989ed138e100435889d50c162f442bf89f714020e741c5829510822fc408840fd83160c7406c40a189b202d41318434812b03f48248637012a03f414085fb0c2a1d5c37d86b70f6a02844bc810d13ce39ac57e89f313f63cd41e480f31c020a7a086c0fd014225e41138845050217ec30a87550d5204341c38f3904c2097c0cb82b11afe2832086c0fd1e69028607e8281012a07a42fd86150eae19c43098295046634f481d8d4d015203cc05081bf0f6a1f9c08640a181fa0a04422809503d217ec30a87570c260a5481d8d3d007a08cc6a680a1017205e446087550d521c7c5048f17176618d42a28e1105fa280c2f082b105fe3ce412f41e98c6e025414085fb0c2a1d5c37d867101fa184c14a87b503d2279c0568afd083a27ec17e8ecf14123e5418289d9139a16b41a0839307e21f9c7c4822e857f0f1c76741e98c2605147a740958c6e0a042fd80fd0c260a54309809520863d3a04ac0951411079e15f88b4812b18543ab871f012a279c7ca8dcd13b1025604a8fec81fb18dc07e83ef0abe1e5c4088289113618d448e8613052a163448f81bf0b52240c0e4857b124217dc29386150eae1d7434f86fb0e6a1b842c785b50e9e246c735891903ce08542ec858307ce245402a836483cf07240f381e902f201bc22689168b1b05ec73987230eba18542fb8fdd1dfe24822afc63707de03f4309829510220a2435f8dcd09aa3a2c48b88b5123e24643dd85db1f250fbe31b80fd0abe1e5c30982950b5a0fbc48f85250b1a38cc48c8f271a4e245a2c6c0fd2105157e07e8f090d7d0f1e3198246829f02440a742bf9e020c6424240fd8c6e03f20dfc5a91c66163207ec69701fa0afc309829507de0f1c2fd82810c2a1d7439781bf0abe1d5c37d857b034a3cfc74584c9073a0a740568afd1fee107234bc613052a03f415f83c707de1b540df455f8f561df42af857b0f65157e2938197202e157c2da833b0e9e1eb22c6c675046634f481d87b10ddd06fe1408613052a056445b81bf095a32144118149138e278402a80ad16c23ae460941bf8502184c14a8f710bf6185445b85a90eba1cbc34b858d0c6a271c02a88bd13aa01bc2bd8a010a4e405c0df85b5042a176403e8d9115e122f622681790af606f40cb8a00916f18d442048238c6a1eba3d8c18f07610fbe0c58b891d9e34f4123863307dd1d1e18c900e8dab16a471942bf81fa16a41408613052a1ec403683c71d161d9426c82bf095a40f4675857b1e36334431b88bf032e1b5441142bf8b52184c14a90190af60afc76690050bd608dc059858300be3a2c2568d31023a1d1c062816c8f630a540c58b89090a0fa4745801d0caf04845a84629844e2e0a1e3c58301f90a7641d89e5125e04460cb8ccc81fb17ec3098295078e314430a87570d6e03f445b8657022218dc3d889750c52089c14e82a3056203cc07a89f91c7213a46d541118bf618543ab8671046634f481d83411a9a02a407986370f6222f408889d6916f03f41e38637116d0fbe80284b907de372a45bc5ad0bf6184c62886150eae1bec3d88f9f1c66278c57e89f9107b13246fc4799832e31d207ec6370bf6184c1e38c510c2a1d5c37d86b7052a20f445a89e301fa25d43148227053a0ac44958d7f13de1e6450340fd916a278c1f482332076353405480fd1ada27e245acfed016a3aa4780483d8b5a1d9432bcf9f078f18dc49985fb050218543ab871f0e6a39cc75982fd0c6a254432b88b70b560fcc1e383851e3a16d441bc2230bb1195e2fd82810c2a1d5c38f8e730c260a5431a89511d660bf417f883d00d620dc32b83f3078e368c6da864b06a20d545af483d85fe15fc41e483780d620dc755817b1169254645d817b108124ce49985fb0c260a5414086150eae1c7c7398179200a091c69e823516a200dc6e5863f00f124ce31b85fb0c260a54140861512661d5c38f8e7302f23fb46e688b792a205ec45b87bb1169254641d87bb107124ce30985fb0c2a1d5c38f8e7302f2406480283e9046a2d440908df8906f20e47558836913f227c6b688a089cf139c05c4931936e1eec4c8492f93a20e2c4ef492d8bd61d1a495cd671f3d054e2e38152920b18dc4f94123826a38b40978122907b1274744883d080a0d34724444d810e113477945bb920a1e5a06ccea50b7603642f78082857317c415c47bd87ea1ef2383c4c90e0d0afe7f782be8a6b17ac29a465787e6336212ec4d904b90e4e2668392854b0a9461e42e78bfe195a024c04905cd24461048e2a8db7059c4ad409181221b6a25dc4bb1809000e1088002890b121439c4905829a1e72469c03f1b95233e716905b01892336244847d1329232e1cd84ae8a6b17c429a48c985da0cce01f8332828318240a0431f863e0c44752875f1fe210a4788484990923a22462c305126d025604a8f0091670fec1138c7e828314dc0a048a987fe218a15cc23507b20ae4807489d817e))))) (q (q (q (ReplayFast.packedGroup 6 0x30e20d7c3391dc22cfc0d78cac867333147628ca2817305bc2a680c7012f00fc051406785b205542e682cf00ce400c126406785b20a4c254859705f23a2c0aa8d77054a057c25c81d90b5215ec2e682cf0ac237ac2a68f2f05fa068c2a08275015238b401f8c930172028c79f83b9012e17d4027866b0c2a1d5c37d841d0c6a3a3a027c06720ca083c1058467191e00a422483bd009e014c0c0867f1cba1b9419c83d31a351126224880b0a4e2022014c39b0051119e59f8cb906b232da014c0551dbe2de457d8b77012600a423345618aaa179c316439b873606ac1decafb03c62d3a1cdcca317ae078c65f42f998020b641498f0f0b0d057e2eb82db05760be40aa8d770972175c16d819f05b204ec14984a90b2e36ec2e585d107ce09d415281d9077a15540af85ef0a6209341cd8d55179e1ff44688bc90b150ef61de8c93018d057e2bd834b0952165c6dd85d70b9617446bb8555117214842f78531049a0e6c6aa8bcf02be112640688030ff21fdc40086bb11650be60aa84b9054a1b0c16c85d705b604ec14984a90b2e0a9422482f90482031a224c2d90526161c0aa8d770972067c2e584490bd631ba224c2d9052605546bb806b054a12e40ec819f0952165c6dd824d0ec6355422484d3807e0cc2224c5d7179e0e6c2e588b902be0fce403880b0eee1a9440042d982aa35dc48182dd05b2091c69e824f07e6174c2e685d720de17ac2f78dcb1d9a188400b803708922c44264c587068a15e2224c2b108d612a4252857d0696134c264839f08920e943344449862a095445e88bf03520e8440842a582aa12e46148449054a0b440ed812d00090a96614819d054a091a224c15509722dbc15d86c082ab19740aa42f9868a0d2c2bd876283fb15ec1a54155924207f42b2823f123605542d485ab0ec60cac1a2892e85a7149479341558aca08fc49081fd0ac222dc49585870cea05540ea82f882ab246c16985d912560d2c490856503fa15842c3855302de153c0c78675051a1d2c2cb8621047e091413a88b7028640f40aa812f026601dc224877f114a35ac339477f869605bc03e859709ba19ac2078623089222945e54673904a213c3bf8673109511265bc8b5916d62c6c57d8b4f16e211245be48a5926606bc4524933981a032461a492b92360b4c2ec8565047e24840fe857b0ace39f41c78763082235ac493c06b065605ba48dc8b70aca0b442e5891e82bf01546708b59169e2dfc0af8b708acb22dc1698d448ac30a4c48d41fd92420b4c45b818b030606242d689270b0e18844958dff0aca15842b380a303fa08fc6e1892f82de01aa0fed03b03f924ae2898ddb20ba0fdc09681db1d7e1d02493ccc3124322dc3dcc4a9094a185c2878e9b0a2119a63dc892712fa284c3348a1685a722dc16985cd123f04cc318491b8b0218742f586c68a23144425248b792420b6c48d891f052612a42cb813b018d07f62d6806b03b622dc0fe892b02de159c6ff492b9dea01e2490c91f0526246c16785cd0b2e12a4063813d0c61247e48d890301b9246e122824312063b8c3638581095205b248ac5251b350ed61da83f690b324545a5485190a218d442c4917807a05a42f9838d0a62064248accdb06be338a224c1e108910e6e6dd83b5073524164828b4906ae2d1a482c35b06c633720dcccf5037206b40d88b5883732d2c0dc8cc4917324145a5420f9696337c1ac8ce28417082c108820f19dd095612a88b88dfb1bf4198490d8036005c05c490599b60d5466f4903919e08c42fb48d3868a05ba15ec2310c220af413648c1837206dc0d88c98917f2cec59e8351167122e645c8b48917b09d445a83a1163922e65a28351168d22de1958d3707870f0c82e48b58362095612a835f06b2335a12ac25519b9226e5798af906a22bd22c5cb4f16fe162c5bb4855869605ba411c0d50fce311a408cb29188d1f9e1af8355189d19c601f8041049d087e5bc8b59043e2dfa325ceb90cba4104580455189a2154218ac64b0ce22bfc5af410d885e0c54086447b891a11ec55947c7858218b23dfceb90cba093a3daceb90cba41043d9c24d0be210da3d8c5ef05f51eb61ec82488f5702fc43f4797817e25a23beca89017e252a370c13b0dab04f431746b190ce0e2c44246a5815a0c147b78eb48cd72e1451c87c7145e292c49a81491d3e02b4335469f817e258a34bc1c911cd19c6681835116b517e671d83fb0c02089c50f45f7848e092401e8d3a8bc30ac474a90168bb725ac05f8aba8b1f252443981971541163601f8b33003602e22afcecf03160fce469824e8647148c6f942858c1a0f020c2cef30646135c2d78ce51fb200e4142818500ed0de61f983788a8b17dc2fc89f08923275418389e0889b123c24489e087df18d448643c789923e1a1b2c4090c1636ca18ece3d15b106360c585b3049a06342f78ff4831b062c12682f10bde063217fc6150eae14945cf88b8853f09fc3dd429d969a2ab2131c18b1d9e091c1898321201d097e292871f0d9e39cc1129034845b27ac42a41e98a4a41f2073c323161d0366073818b01b2387c6728329201d043615c8248812b043404a84891f6207a404a848f0c6e04341c38a0283d3025423e8905021b043404a848903d218dc48c41e9812a123c23e810d0c6e246c1c3891c821b18dc08680950912123c4f086131f1e) (ReplayFast.packedGroup 6 0x1dc14980150f6a164c325401580ee0a4c0338015048a0504012419b880a01040afce9d065d05060c38553031e057a012c077002a08fc1498067004a05046fc8067002a009474e88d6828301042c384d7084a3b5c788402580ce01dc00a82450526161c01284390bd218842e28d7f1b16130a012c077002a0914033829309a212ac21b85e90b821f1a00ac14100ce3a9401283290632005400f414180ce0504012c02500d505061878256804b019c752807705260504012846b01da3c1405b8241085203b42688e8b1e22161a012c14100ce01dc1498025095610bc2108551049a17ac2f782d91be217142c3826b1afd00960a080671d3a00540128def1839005674e8015003a36dc7f884311d1500960a080671d4a1954033807705423a740a08ea11d4a0a4c16485870aae0a346e783eb0c4236ec21a801f0ba6171412082e905da119c2b681af041e056c0cd86890d161a04353821f004a07545e7428d80ee0a4c2c3806702820a34218824d0bd617bc16e819f068a3ba216ec2e9033e3ba20a0c141003a019c03b80151fe20b741498235061e161c211853886731eac41042dd82820b74187c5a90a66155216ec141002a019c03b801d1fe208d414982dd084e36ec46942dd8a72161a0a0c0770526019c12b858705423a9416e84ab028210da16ec0770526019c12b85871d4a13445808141816e09040a042578b5215542f7853104ad066e761819b040a340216ccb5d00cd0a862f8840504af0f64126415f9a4216c203bc7bf00ee019c0af8d77048e093c2f885eb0bde373c2db842d08622c4401085870b4216f4150415f80ee019c6e7815f008210c421582490bd608dc11a900f0c3a358c18c873682bf019c03b85a11c66057c25580d7016e02c412b853d05b2061c612878d03a50b662c38f170931095e74e85a11c663f4a0afc06700ee3a742d08e3307ee16040af84b71a6a16845748e9d1b9e185c20f842d207609242f783990b3d057e2df8dfe80ef01dc6bb824f00ce091c12b8633085e2c440af84d10c4202dc11a82f905d217bc2f585f10b6e0a2e2e2908e84af019c0af8077048e17c471884d10c42095c16e850f048e17ac74d425780ce057c2688dd283fb07f45a140e38dba1f3c4c988db14d6072407a8c1a80ef0ce4033815f01c601041a8804111ae01dc14540e382be038c6c1806709a2095c71885e90bda101430e8e331d161714264425782be0ce403384d105b2090c058842309a23a2c221891683d7095c62387e703d5038e033815f067236640d680e30516154c46b428b8b562ba41bc40e380ce057c2688e8b02be0ce4033828b1c6217a407142bd874a29f2145c06702be127c19c8ec1057a161a0d6cd971b25057e033815f048e093c2f581ad086218842e285d305ba04cc31541ad82be34f419c8247046a07640d68b110bde17c403384330c3e15540358e9d0bd60fdc0b785870ace1f1a0d6c067049e02dc1238e9d00fe08d46bb82f905be17bc2f888cf08260b24255842d0c2615f42c086211b76068c2e9834b05f601ac1c28315035a0a2c4118aeb0ffe20146548808855f23c445388b111f223ac593879481a33bc406888108517095441188bf113606a40ad871703021a0c34286b30da60a2c12b8c4716320eac18740d181a207ae7778b1682bf019c0af84ab03d6154c06b80b11a5e019c0af84ab03d6153c2a980d71d16109c74e85a915d215ec1a5839d05f507ae0338e9d067212dc0f58041065d07ae0af85870672019c2558e9d07ee035c05b819103d60b740998eba83d7174c310842702d215ac497415f9a6a15f419c8581096e0d2419c8581076a019c03585810c2e057c00a81690846378a0afc5810c2e2e3c25b83bd1d3a0e7c18a857d03220abc05b8039119e3c6c4118743074e07ac0d6813302bd0e9e1d380dc876b019c74e83f681db03b46f64351830e0c6417c415f876a057a0d6c255035a22d45aa8b5706a22d4a1dec041085e378a1dac86110ba138442f43399dc604c40ce42f9a01e1eb216ccefb087103b67f0847a81af3bec21b40d581aa334406b8c3081ab03b406a8c3483c7308c61781e3174d019e030806705f20ce46a2829305b10ce617c83b50972019c2d0822105aa17342888d3d1622074c19c42f980ce16fc03383b509720be41de82db02760a4c25485971b9e16842ec8339018e355460e82bb03a50ef603383b509720be414982210b9a0b3c19c812503a50be62d08ee305ba091c69e85cd03a60be21dac067116e159414982d505b316fc6e785a10bb2144c16c83b51b72161a19cc4991246161a17cc5ef0b350b662d085bd170e0ed42ec42a79e2e02e2152cdef0a2d07f66658359199d057e5b68b7b16e50556462893a817314f42cd406780c2055425c82a500ce02e4119812d0ddd02e603382a502aa12e46bb81d901722c442cb815f04ea0b540cf81af03fa16a42bd8e8b08922f3c6c2824d1bd6389a0fec59700d60fcc5e7807d00ee3bd400b803b11a5057e0aa80b91622165c15284b903b2019c6bb8903049e36140af8bcf033e06e440687f70f26200a0afc2470bd60e9a05cc7b900cf0a940aa84b905b2019c1198ed3059e0754153406782be0b6414984a90b2e0a940aa84b91aee076417c85a90af6068c03382db0bb204ec0fe8625017206bc409882510ae21343fe81c9017e)) (q (ReplayFast.packedGroup 6 0x11c66ea84ed1d5d08b63db80ad13d1054e3a784ed02a5045608a8c86841f08b42388fa508321bfc37c87230d6a124c25c820e83370cac2cb819b095233c4105821f1ede1152263c4d504923ffc2f584c68337066c6304499893226ea26dc9bb0fe62af4567896d14f60a1c47f413f8b7e04fa264cabd154629ec4298ada898726ec3f98acf1a9625b225ec9b9056625a210fc21f15c112e618384548927124c4b444af94ee2b844dc87ef12d22b2c47d8287157112663f98abd159e29ec11e88fe89272b844dc8eed11f5055e551852702ad122655e8aa308da2b6a0cfca7713721fbc4b48ad7159623ec037819e88d3232c10d84ae84df183436a826e887310cc21c83d288471bc415044099416249450789db13d225ec4fe8a05060e148c2ff822707fa120c74841878c1613c420482fb0c5e11a409b8186800f2ee45f98006822b13a408a842320ad12064898969114e2574740896e88e3252c5488a8915462a7c4ce8471158a089c7f4447b89aa11ac2778518845b230c4928a0f13b625ec11689fd142217fc3b8447192962a944738eed1339119e7b583071ea111562a48e4d0a462b8a226c52307f63a4a225c15911861edc49289db13ea06040378ba2887305a40ac8fb7029a01bc5db8fbf0c7203d44d944358bce3092219c8c30f6e24944ed89f512f627f41438a108857143c82b44298f2e2ae2212d077141d08066fc85ad02420802211c5e91c710fce2568df7018d0fae5878e2506ee12aa1eccad715962ae4384896887a7230c45888a70f2a2c4c47843cd826e0d0a1dec1d3003a0e621dac2ed1df10e9e2f885eb0b3e0bac29a8398874b188c1cc8598873718dc22643978c2618d431b8f51184227b42488b9314010e562eb816e86f314fc1e64365984a16742f38355897a18aa1a8cd6518490d161d785e71a5504fe18d813f0c550cc65a687d8865f148c2ae43298bd204b471c431992b20c3e3d0894e860b13d4238848113410bee278860b0f4a0d92179c403099602d424942ef899631b424a87c085b3148c16c42dd8b4a349a0a6c14d028e1fa216cc48907fa31fa168c53d0915000e5978c7d192a31e46468c891cae0d54001418183021eda150c1d505590a461838f471f150a36014874301921b72145cc8919220d7c597426b921a134a12cc0b70a85095e24f858c84ab0ca43a3421f9372072447d420f841e264a108c4bb1c8617fc71b420f93b624fc46d8eed14f9082e5528697133907fe2f485e705f507ae2f887b083631d840ff41ab862a07ac12a419f81ea19ba0cdc19b153e0c041828a7683370c0c1828a60830f115468a41818292051c50241698f9e264c49f8a6b1626276a0a8c233201e138c0a8415b8fae26744738a6115221df403780f5174105462f78151201d055e3eb8a91133a29846cd8a8882a30e546e8414188fa123c532412b8e72060c0c48712824723f4472832311b1043618a80d19046034205ec81b0ef2207440b8d71101d024e04981b703623282049cb3d03522d22036c6351271019e358889880a72c7c5b18b7915f62d3c59f8b2f0126041c0ae404f9dbe06ac76e403b80821bf2014cc19182e3052012c01b066100063a68061004a00040148581004a0054000802900763734195403b809e0a4c7f6810d1bf2235a014c015095212ac26c80b51bd23a2c01d8e9d065e0ba426c8e8b00523c2446b402989b23a2c05a8de900760cbc1778d991b6e067c70285eb051638ca000c025002a00a47868000809f136426d832a80530a4c30e85810bd6373412480b506550006012801500023a2c01480b504ba066c21a40299d1600946e3832a8003009400a84d9099e136c7fc832b0002062c1108c290d3a0e5c28d81da8003005426c802509b60cac2a98025002a136426d82910002353c0628151049d000600a84d9004a136c1958553002a136401284db06560a447fc857b034609d46a780c50a82165c26a84cf0c3e1534033812305aa0b3c2e686311cca2fe42cc8e5500da000476f8851073628aa000d06508ce083c027815b0416000401486cd0302096405e80530cfe31546fa8c5282471364267859709b63fe4195857b04ea15340d18d4f018a1a741cb81af16ca2cdc2248bcf0242047c06340678a9a068c1e285cb0bae0ecc1cb81af0b322cdc5e78448804b0094033812b0246005425480b505e60d12095c067004a005409582931e0212946e986408257005425484ab1d1602d415a8c4502ae24f42f485ed025618846d2828a824715f41a54067824600940338df91d1612dc1a24123804a36ec745892e80cf009400a82c9056a2c442cb8e8b0c4236ec2e985c50b5601ac0b785870aae15bc0d78859074232d45b58d1719f63b0c108808d0d45009600a84d909aa1294012857b0696005401280670316063c0c381410e26153c26d84cf024609242f882fb0db630941ce4123802a0094033818b0522063c26d81230282054608e816c82830054012858100ce062c148818f09b6091409184d509b2080c0a880c680ef0b4448f406789b6136430f8b090aaa17bc2988718804b019c0128d75119e0202012c067004a005426784d9015e02cc08e8ee3096e0644208844302d1019e0128015099e1364149823f0b0e019c035816f0ac615ac2b385f31bba37fc2254067802a136c26a83f6804b2c44390401580ce) (q (ReplayFast.packedGroup 6 0x10d631a8434883718543ab87351c8e422431a888b10c220bc7408880845f150c44641ed8a9614fa0adc9bb0f52264c0f6897a8247158401482451c5a09d4054829500020d0411783f520d60f6c316890d0de20ccc0d1834506f20e7c0ec85f502460a1c257815b08361bfc3918473116223ac46e890111b63464478441b9d06106c1838a6688e705ec2f484548247048c46e8e43098a12ec4668f910392187420ec17b032e325a091c6150eae1c7c37d8735083a11cc2b28123113e14943098c3b1ada218c456461391aa1eec46f456582f62ecc73a8e730aca0c1c53c4473866211ca20ec4490c263a0c437885b083a18ce4148e8110d518b614a87bd0001188e3f0806f14d5187623e86128c2f0cd4740461390ee1e1443e885d0ee620aa2f4ce750f21177605f81e3832e078a2dbc0950b6e13ea29fc0951ea21634610856d075b0eb446144e18b06080c251903d1e3614fc2708baf012a16f44fe88c312f6284407a8c688b7b09dc84044e1812a13846688925032e283a29fc53f012a2264423889710fe2084406883510ea149c2fe82271dda3e9433d4287850e20322ddcf5109f630842c685b7075b249450789f512f6089c2ff8523075a39d22b5c6390ad623e22dbc639136615ae2b58adc82e3068c7a08171184916c6034888d10fe11b443a45a58c6a167e44388610f7621b20bac5bf0b4205d42ce459b82de24a22c5c5bf0b16248a2c9c96315b6344c4d9458d812a3f0a2c5ce511612074a2bcc46d14cd15be29182388adb0254270456b95b6288c56b454b8b5616fc2c383f1106d067e2a480950866067c31c85528a9316842df83af0bce0ef661283bd0b3113862708fb71a1618e456389631d1a2b6a270c885111a21fc2708548850f221444c878b10fe208441a828710cd15062a089bc8a93221443a878b10421af441a446f8b522c2481681a308dd12663f087cf0fba1ea43f987a30fea2b141c585fd0ad911be27a810b09fe11bc11385411dda344424c446f926a24fc4aa895d12de0c0423786ea8a832b447468ae289ff26ec48989ab132626f40cb838b00de01f45ea44f5901a0a9e45388ff11621e5474688f082172a444a58aa310ea3a344ce402980520922071c38f054d023e0ac8be519a2304c64287d1021616ec0cb9036805300a4126875b1efa023c14a8001045e038425380e30aba05e413a84ff0a8213d43e787ef0fea1f7467b87d68a8301dc5778139058218c227fc4b7210e00042e5834d1b420e0a27ac6bb0c2a1d5c38f83651ce612ce31a87e286cb15ac3ea422f87ea1c1a071cdcf0b7e39441b2408f852a00047128377161d00a6124824d04ea0a540bc8f1b0002023c0148561071e12dc062841101c6394425380e10522371c1f884b3063a0f8c27f84f505fa1a1c11744ff81c213fa117c5ab045d13d677e8d1d0df226e46b084f489ff2a644ce894b15122c9c3eb431d8a922b72148c1790a82153a071c38f0202031425b8f1b02f20d041fa8f7d0a82421c81e839f07c62b140ad84af063a038c8298f93052212ea18ec15b07c612bc5718a7d0522407a0abc157154900a614a800102f209d435d8561071e12dc06284110052394425380e1063a371c2d583f1096618543ab871f0df613fc17e8687045d13fe27f8efd0a96158e31a8a9289ff158c6a884fe89670fc4612859d0bce3c4c1dc803307050c760bc8541063900a635d817906820fd47be8541073e421c01488dd1c86131425d8a7f119a3e4411385251c7a072438e86b50e66190c15184b31bf500a635d86150eae1c7c37d80290aca2bf41fe86150eae1bec77e871f0f1e15ac73987a70f961fac3b8879e8adb149c12d456b8fda1eec3e64565883a39cc239d0250dba297220ec01114be227436e40298c2a1d5c37d871f0ac611cc056841d05fa00a2239c7df0f761f22014c02908e5158e5478e731519158614a855d8b0600022abc8a1032e23ba239ca59169a298a148c3e302b62b142398ab90fba299c29180ad052112762ee84990bfa17fc4aa43e3952222144ae8acf15561f840cb80bf17d5023e12482950002093478d817904ea12740478e9d0b060e3c25b8101073e153c0a084af0aa60f8c23b887f157a25543ee89a519fe065c07a8c648aa7071c47c41418f8a18d42a88e730e3a1ccc0a0847d11d226847408aa68aa311f4558454f863a0abc25781c70a86152481f854d8d5215344ae8acf13562aac11385ff1705153639982ab0a9a3a0449f85df14cd153648985df134915264de8abf12de1fd45938ad0838f2acc4d98ac715ba1fa40e38a72863b1aec30a87570c6a1c7c38684351ce60c7221aca6d155a2b5456089ad086a1f8a2a1c88510fe20843c58b27106910d607a8e7e811f0934728808f086a0eba24ec4d115da12742f484ef1ab914fe297853e8a830ebc1a285e71b0d14fe7288c248a732a641838a7281ff0b1407f4533871632021e4cdd5026e0f22298c9bd00221fd45898ad08a3726f4008863b157d146649289db13ea25ec4fe8a111f1e27a43008d18863f3894587831f0955145e34f8ab28a273e9c4f44379921a1bc41bc4493941626e456f8a9f12d2124c5708fa50bfe089c79e44bd897a282a288c7f3157a2b3c3d08ada89eb1fbc5658ab90f422b5a271c7d70fba38ec3f4441b9f4a106a061c4f7058e030a25cc13f03ad) (ReplayFast.packedGroup 6 0x1bc047823f0486063c79f815101c63a2c266810109c1038e0738184811f16bc2f78555064e0c5c807406f805217c42f58bf100de038c7be80bf012a0424121823f0b06080c251899f011d04262d4823715d2160c1ce8d2f04aa0d2c0f540e380de00a46b980e3021202a412081e304a5042614a824e81c717bc2d482550aa901be01482370a6a0404037823f04863df405f8095050e10cc697812301c6156c2c184990b2e12a463540e389a2339205fcd73005101be01485350bde01bc04a82870866160c2d481230aaa0954237849880df17bc2d183a70041013e12a80208053013c071800100523a742c186c680db223444b8821106a21fc43a878b1132221429383fb047100a6071804f0052091c0d6803d02f2360c05f80a90212157425b8f1703220ccc0b58c2500da0a442d8821f02e239cc39287270cee1c0435084e304160b442828e3b022623ac0378a6685a32acc8468a7285230a4410f823b85a239cc39287270e021a84271820b047610641fd8a668417239c1058f7714c1087e10f8a770fde2b7c4b488fb00de15d2168caa515c60c8c53e429190ce224c43a823b113101b635d806d0b6211e423a86df060a09fc11386350522149473981c90e3a32f46738643082a40aa036c6bb0c6a0b44188827f00da25844a2823b12bd0c4631a86150eae1c7c37d8259068a39cc47b42d190c2222c436823b110d0a467ac8a968213038c0278029048e06b401e8001017e39442c184b7032205ac61288cb073e0b441a882870aa60a4476a847712aa299c4d28abf04fa07240844291809e038c1238001005200f42c184b7017e39440c8816b184a232c168828706a20a44157831d04fa136c49f8481066a39d2168c04f01c6091c0008029007a160c25b80bf1ca206440b58c25119605e40a080e3017e013c1238e51005200f40008583032205ac61284b711960a44167c63502eb0a244ff4171957e2b742368aa481c702fc0ba80e302e20b3c17982d1066e16dc2c642d181c605c4014804f017e05d416782d105e7282c42383ad13d10b467e085bd02990b3e04a8337072d05c60718175017e013c01480a902e202542c6825303c60e4c2c183490b7a128c1018253012a343431c892915b60cec5594253812a28144928a0f13ea25ec4f485f91421078e04a858d0b7a0254835858d1f6e078c7b5863900de258c56d8197034a2f4a0f1c09509f505c619b858a81c702fc027802901c6267c74e814d89f60564716906b1ed6112c7db814d00de2f12071c029009e02fc0ba8fb51c5a132c05b80b1012a16fc0b885a109820b4407186270c6e18d47cf8841117624740bd825282eb02fc0ba81e303da067a0f1c175017e00a405481e3012a160c1018fbf1ea235b437c87031ac219e42b68a050f6e14044bd42a7812a25bc50885410fe9078e2978c250de2074a0bac0bf00523a741ed80a920d6152404a843882d30f1c19483c0817f02fc02786c70f7a161a05fc55d017d042e08587d682470a9c46140bf9e7e013c01480a920d602fc2d48f67012a267c0b48433050e0f4c1ce8531034a075c08481c909fe1ea2084cbd919d20e2c31140bf8052168c710817500ef0e64719890c809f00a42b08123052a00040d2804f0eb601dc08480bf08d603841c48311119502fe83582451c5a02a405f86f1094e0764167833901de239c46d88eb211a2402077c17b096a329c0e483bc817f41ac1228e2d04ea02a417988cb08d20e1400e85f503b20b3c19c81e30a0e229c47f88b10f2a23ac1138197029202fc13080ef0c8a1aba283c17b077a149425a81c91e6112d64dd89130bba26921dec7f5157e25bc53e806f017e2e920f1c8f912c62b6c28b81e286732b7c55c8969043e065c05f8c2e859f0ce444c8867111a203441a878b0e6201bc0e4814905aa2f0a084c295009e1d6c03b82451c5a09d405486bb0212129c07086150eae1d5438f86fb0d52169412c829d877a123a12cc4b50c6a0a747d64109852a013c3ad80770d7609d426582f311960e1400e82eb04b211ac30a87570eaa1cd435482cf021213f61a2848f8c6a0f6647a88e9114618a445743458c2a1d5c38f817b1cea39cc35641098c6a2b4c47981091e522b52167c6150eae1cd472390890c6a222c4bf882e80ef16842df8ae900ee1bc416782c10bae0b6a027c2950002091471682750152013c74e85ab07e21bc425380e1059e0d14157822f06a205ec6168cb90a2e13f42838cbb026631c21a8c3d9159626e407a87ee868b038425386bb0c2a1d5c38f86fb068a0d441de863511da35b447043bd82f639d46168e730bb50d4625a83310c6a3eb21a2c6bb0c2a1d5c37d863510da2d3443c42cf8b7e176416781d306a1013e14a81a5048a09d41de86f1094e038426e83450c4214fc35d804f083600c42e981ae877b091413a8ea5016e123c1de84af050e14fc2a98ed508ee2af455f8e750a9a1c7229fc2af095e0a1c0bd854e891f02dc14a82451d4a069413a86bb0a7e0ef420d804f08fb05043e2817b00a7123c23e88e8809f09d435d841b20d60f6c716856505aa0b3c6c685d703ae013c029456580b206ba20dc41b0a87123c23e8878877b16842df853d077914fe35d829504ea11ac21686211b9e153c30a87570eaa1c34354841b086a05ec13a85d30b8a01dc16d82b10c6a23a44518b9d115d)))) (q (q (ReplayFast.packedGroup 6 0x24ec3cf89650a1a253a0b0c7c504fe18543ab870d086900ce2a180330c6a2204445878710c2245443c40fd88fe0fbc31a80fc82a30b0448f86c081fb269c4d889af134207144c740d9827604bc360401581b203f40c58015052a0afa017c0290b4e00bc0a88f671bf236c40b081ad05620b040f4808120ea07b60478227184207ac289820304160c1c24485231dca1c74354897703da41f2105c57914e5080e047822703d6144c7b584671f2a1aac21282270a4625dc74881ed87f609ea0f5c89710fe21d42d8844d10cd07a601485a702a237e40d682c1005e36c40b08f67072d078e31a881c839b18d443088791dce22220e1c63510d906b62df831b1b5a179c284419f905e0a7c4c741958c6a265a0b0c5bf031614bc6dc8bdb02b6387a055c08f1f462a8c54c87d712962a242b78a90805b11e435d861521121d5c3aa86fb0e1a1aa40c8833109661bec7ad8417005a1c3405581610632257a0b0c227032a3a5c11386fb0d6e105c43182e506161b4434d819f01ea0a8c0b081cc833f2b243ba852883232a4c54687d30f422a0a0a8c151005e00a42d38df90b7e1374572815b0322161c1f885d9027e179c61281ef203106460c58db907720082052c3fd0149063e31a89ac830b023c5518a8910ea1df43ac819704fa191c1304171811e2a7c44987ef15be2ae44b48197044e3a7c13e84290df21aa4130410b821627a20b5c7eb17061f6a0a8c15b02a200a401785870b7e0b742d383f50bb204fc2f38c250b3207bc1cc890d0499054601482dd005e169c0c5852f00420544000832104c60c4c1ba837705e2025c1d2851d05aa0a920a8c15102b717ac09f41518316406206bc0ef1f7e054404780d681df023c41080ef110902fe56588930fde2b7c4b48e8d1415020e05f89b2805f00a42d38ae9005d01fe041824703060be2017c029005e169c719807f06a201bc0a6c081017e41cc05f808f044e3efc077814d02a31edc3ee87f307fe2c943b4414d811e02fc7df80d78c72283c06b89f4821f052c0c040ef912e21fc3c580d78a46043a05fca05158e22343f480f50b250206685897a80ff00a403f806f0b4e38cc35f80810c6a09fc35d80bf079e089c14c863714021ebc4f68523032e0ffc2f28d5f0c8e110413040bf84fe18543ab87550d6e1aa41e780bf01ae28044f685231151035e5f6876901ea1f9205fc9f70ed22b0a040c6350c6e210203fc029005e169c7198c2100df0b040e1404f9352177c4d1403391061e24418887b103e2c9c443402f81fa062c00a8295009e091a014c02900de00bc03f8d731d3a1d6c0408032811f023c4aa85fd12d9023e2ff8601157900ce11a81d90be217ac5f88237018a129c0708351063a08bc157817b011e08fc1218032811f328c65381c91376065c4894081805201bc017807f1ae61aec74e85f10bd62fc411284a701c202fc040808f029a0a2435d8cd10c2a155c3ab8c3b0d9e097c813408f8d760a240474081859e020205fc0e1094e08dc06286bb04ea08fc30a87570eaa1c7c3548081053a023e30a87570df61c7c0a840818d76038430a87570df618d4436888115fa1e1a03fc02f00de00a403f80bf011e08d40ec85f10bd62fc411b8225018a129c07080d7067205240bd823b015203bc11f8033896e00cc040414991ce236c45388ff11d6240418385ff02270fec0f440ef80fa03ba06bc88d10ce203443f88750f16224c0a48b90811f00a406b806f0226023a06bc02f00fe01bc0148225017e035c070816a81af01fc01780bf00de12bc2a98287005208d40ec808f000217c42f58bf1046e08943af80c502b605ac2358ed508ee035c67f824320d6141a0b5c4af0aa60a1c18e853f0a4a127413e893f12aa25741c586e282b700043af85f104ea090421b846b0a7d01fe017802900de023c03f80bf0226038416786bb0b4a18543ab87550e3e1bec35484fd02a3096431a8a93015a1f8a089c0010bd62e3c265875f16020904828407f817e00bc037807f08fa150a03fc0bf005e01bc03f828900de00bc05f807f0052089435d811302a218543aa86a9091d054635d814d859e0d12089c63514da2ab43f188f3158226b41148ad480ff1aec167841a805f0d0404780290bd641440148535005e02fc143806f095e023c00082350be221242f58bf1046e089412080c507c62b14089847300fe084438e411391ce236c2ca890080ff12bc239849902f61c9439387010d422bf4105402f805214d4047800100de17c42f58bf1017e0fd41ce9051046a076435d80010be2212411b8101044a09d411f802f00fe3e4426288cd1c8612ec46e81c9083901fe30a87570eaa1c7c37d807f0226184c61d86430a4a409a089c17b1cea39cc3f88acd15fa2a8203fc10900fe238a084c33102120ff43218afd0b921fb2084c0ad0fbd01fe5468a5d0fa62a0c4cc823d153900be084846b11ba18740178ea100fe0e0c00b834c82131aec30a84490eae1bec39a80e702121eec42f8afd0f010426439863310b5039e437888315fa1e22047c06f0052023c05f809501ce04241c982b90b750426037808f01ce3a740f640e78682023e0378029011e02fc04a80e70b76025411b85f1099612fc7958241133e0532073c08f00de067a047c06f005214d405f8095095e10cc14384f5054e08640bd863d02b501be2ae8029046e) (q (ReplayFast.packedGroup 6 0x4404a829501063734050806d1e12124c01680d9133e007425b81d9203208940a4847302f60e7438e8ca502121aa40e4851a80b3006c0088095052a020c6e680a100da3c24249802d01b2267c39c839f210e05e481e88cf021202ac05480b3041e066c46e84bb08f60fd402c8a2302360af2055c4d5098e00e409440a180220a540418dcd003602542d48e8b0eca15ec24280d9003a160c6fb84ad0f7e02845c4818b0cad028614a802d044606e2041cbc703cd01b628c8a0a803701b414a8011010637346e785a10b7e135425385490256056c00d80170a76092480c80c50172166408e818b03de086c2ec844306fe05b2041c29503ce3c0405085a716b9004600880830c1613c43178c43026e04ec72c81868107004407380830e9a0042052c5a11cd9020e05e80110c1603f404a810b015611c40ac8083015a02544cf8295079a0292056c99f052a25ec3d480bf029602b40d186f117f502ae07e8095133e0a54008860b079a0e7408781590155043e07e8011073a02544cf8295017a182c3a784ed034a042408785ad024617340fd41238eda076a087c095079a12e403e802d054e048c0e48ce918ce2f6467684b10c4504264c989bb106a244c4d589bd032e0e2c66640fd80da004205ec011017a13c475d82ee817b004405e80e789ee3aea05ec0110e9a02f206bc5ff032e1dac73a40bd9d3a02f205fc97b137620d448987a902961e6205ec011070e056414a860b079a01b404a839d133e02ae04180a512f6264c3d489ab137a052c29940a59eda05640878c5901ea3ef2036c60b027d019e1408289101d00be26f818c805b225c4108835113221d44428067101a17fc29383fd04b500a67d18ad115562b1c54884e514d500560dc823f035d00461b88029005e005405f85ad044215740a885b5005a0044070806d017a05c4052875b063a02ac2bb81610dfe039a052c08f014a252c4aa896f19ee24fa052c227014a15dc0e286ff099102965528abf15c60fec06b406d811e224c0368821106a142c11381ea802300b4047802f002a00a405f855d044205442da85ad1a5220f47d180a5017a05c40ab80110aee149437f867d044e039e4aa8e9f0f4500460088ae3044e035e0cb85231b3d02f60a689b8814b219c4428893113206fc43a402d817e00a411081510b6a15742d68001069e005401786bb033a02f407080a502d61d5c3ae870d01ae1d6c01680e70aee25644af830f0f3d00b606b83a30d7605ac3aa86a90eba1cbc3ab870d0df60774113802d0aee04240c8402d84fe089c35d80fd005a2e6c2798e9f1575035e35d816b0eba035c07385770b8505ae167861481cf18d44b040d78d76089c13f86150eae1d743aa86fb0e5e1aa406b857702d6158c6578e6b1569035e35d827f0c2a1d54354875d0e5e1d5c37d836501fa082c74f8ab6814b1aec11081510b6a15742d680d7032a039c3ad818f014a0a2417f40e783da0fba06bc635136102f60ce802f0d7600a405f855d044216b400080150b6206b4108847f038607343ad83f101ae37fc2da80e7044e02f20e6c1cd211106b631a888a833b00bc35d8029017e08842d68001002a34a441e81510b0616d427781ad0406087c1148e43045e08d42bb875d0c2a09d48288625033908d67ad893b0f3e25944ac85271b1d08be4a38943126e250448a879a8453089c13f822f0c2a1d5c3ae875504521bec2bb8108845f13140e284ba84531d743aa872f0aee1aa40c68a9a843f1aec0088f91044e09fc30a87570eba1d5437d872f0d5203f4084820b97361eec53c42038d76080c10580d70422087c11388150ef220646cd881a843f19f40738577098908462928527111d039e321867d0df215dc073420b90e221a43c1885b0a1a21aa101c8731122219444a8ee710f906b635d88cd035a07b4008890b1212243c67b890683db09fc30a875d0e5e07a42bb8caf136907a6498899a835b20c441488330ef60b4c413418d8a4e17844bb40fd8b1e227413040d787fa397a05fc015005e00a405f80d7012a41d206bc029005e005405f809501fa142c041818d06a2020411380d6831b00a40178015017e025407e850b01060634054863904a503f604a803301de07b415984bd13d2276c50289f50baa2842077c9a5137a26e44d9899d0baa264a05fc095011e34a441e810b1f4603bc1538033017e03f448987a3127e257407a85031f1903f6292808f01fa07a411381ad0e5a283c35c84c283d30c1c29289bb134a26ac0cb8ee51f26192438e843f1cb506b6113852710c61cb4355870f0ed227f43b387b681fb264c3e78a7b13b63a3453540ef812a226444b8821106a1e2c42388850a4e089c07a8f0a80670a542af4015805e00a400a80331bf216b474e8e33099603f4110815106a216d4077814d02c225544b687a312de24fc4ae85711b3505860a68161035a07142bb87110a2106b655f84770639058656e81c515b505364dd8913038a26f2077c88d01de20d207ec0291bf2132c2d68e33006600540a680bf817e26e206cc1a31e3641a2019c029002a00bc04a86bb0c7e05140d285ad0c1e08841ce80d902a216d407e803302c206b431a895712c225343ce8915127106b6113863504fe06b43ae86150aa2149433e81c515860ffc55741c58a4a1d2414d41ad8e5e15dc5cd8ad882c31aec0b0896712b2) (ReplayFast.packedGroup 6 0x44118801d049a387c03780090bda1834142814500d240846d0858707ea0e0a00ec0111b32013c01a8077001217b40198c2507f203841cb80670c72282c508822d003901de01a804f0022366403780090bda00cc30682310806101c612801b02f23df46c08cf904ea01dc0a08c210aa611dc83f407782020564577806d1ed9014e0298ed4806b002403b84eb0b52004402780090bda08c43068077091610346cc806f00662c243798555034200d4026c223009901de027807709ba3a2a03bc04f00de00240198405080e160c0768d2f05ae17b42c1805f002236640ac823100ee05dc69040778022385c13480c680df01bc027873a80df002402784a7083e37e4004804f094e108420184050956006c0088d990462160c03b8e9d073e18340378d8104ea33e203bc033001217b4612406f88d612ac306837d070201b4610855300ee01ec31585b500dd01ee09e807d051901de46d8a7b14fa219c4ed8a23132501be040863913ea1edc50789db14223c0c4fe406d8b2218d431b8f9f0a8a0d1442040699b4e0ed202cc2c71afd01360708159035e1f440268c7118f6077c63e40518b7e0d542ce404f96ce0042026c7fb0c6e2032004c0110c1a08c40268d7b1aea0994004404d802208c401cc2c70c1a1b5413940098d2200240d04033802203c40088231049a059c0ed80110c1a09e200dc0111b324012008c0110ede006a017c5430065006e008802f003500ce43f8477111900be15d82331a9204b45ee82db0b9a18c2016cc9f168e069c5aa401b802203fc00882331966004411986c5005a004400d83411d3a00cc11982ad005e00e42d583e9007a09140f780951f8608cc1568f4106f20ec425380e1055206e43128c4900bd01267a88f4f0dda3082019c01b1d3a00cc01cc01100363a74119802d084600441628124805f004414a81d08037004411986c5003500b63828010803b276c33189e88037004411982952076006c716801d058a0d0c154401d9a7a062c2c3823320760ab40e781f103de0e746fc803d003a056426e807f086210b40ff837302d9007671983f50762176431282a88037004411982951a7a40ec1568167054200f478b85bf1b7216a471685830f7e01dc0ac84ab02d900460088dcd0022006c790801c8053060c0c4823f081d007600d801101f6007400d8011005a0164014802f094e03847a68295012a267c2898fa11ed613ec7e1830702f6342465884b7210d00be30487650f86171c7d94029803600440f3802901560a52014c609016a2e3c18f401d8022006c00e8039005e00a402c80fb009e03840778049127e252c4b4896f19ee2552024c08f044e01245718adf0f222af40898aa2809309f4113808f032e01a4293806d0292149c0cb827d044e07242398f1f02f6035c38e8051009a18f40b186a90e66190c10b82611bf60274024406d953e2ae421483fb161501a653e8ae1157e1134552406795322b5c56e8ab30a7234b2014c02f007200a4008801b099e000400e8821106a203444b8893044e17fc02c80fb113207ac0e480b5161e0bf4805875f01e6381415181790d721c6c22a40598022365400d40398022006c00e802f1b2a03ec02c80e100d2019c14486bb02d61d5435487570e3e18d401c40678d7605ac3ab871f00ce07a40c78e851d6622ac18388ac80d3038435d810e80b3004400d80fb003a013e05a83ea80731aec1ec80391cea042a01cc0bd12bd00be2ae8029803a004400d84cf052a079c014802d1b9e03ec7e1805905e500b60089007003500a6008801b099e373c04a401d80360044274801d00d2000200ec01100360f2414a853503ce09240b48b8b0229006e0088dcd003600042bf80110036013c056802d00de15745e38039003a16b4110806d005229ec49f8a7714fa07142da8150805300a41fe802f060e01ec7bf84171cee2b8a03dc0e10c161654848402f92d22b7c57082270bfe09f4293838b0d9e3764355872b005d01b611085ad12962a7c5518aa5044e071403685b5180501be00d806f005901b64a58fa3030900e6410883510ce21d4442889300da225a016c04f015a004401c8549014200b446d88e711e2240460f8f9711f500b605085490022006c0568039009e00042bf802d003a01ec05c8a7b127e29ac5308a7714ea39d42ff822707fa1a3a05cc07b039200a41c580b912d22b7c54f82270a4e17fc1fe8f3a8173185c2394029959625745678a91158e09f424180291f2a1aac395810880f729f45528ae115a242448174039816a1364094807b1cca00e2034c3f51e49013e0088dcd003600042bf801b0e9a028403480b9015a038414486bb009e18d4073895e809f1aec0b5875505561aa431a804f01fa089c05f404f809e02f611380bc80d3028405680b900361d340f185fb00d2043e31a81750b3d042e54a87bb14dd04264bb8367173503f62fd819f132d039e4a287bb127102fe05f87bb14de0b6453440bf950240ac5c040bd955a2e0c569404f809e26b205cc01b00220f7c6ef403980720ad2056c01100360f7c3b240ab83ee0002050c55d003501b629183fd1db500760778993133a26ac4dc901b1379006e1b8801b002202546e680a1003a0a54041899f01b210241ce8fc11e9e3dac7df86390716258c0888ada80b315ac077401d80221d940a9801d09de3aea00ec0590036))) (q (ReplayFast.packedGroup 6 0x4d463182311c5a01b400680790486028c043842f092a3274035400d809e332c21e8065198e00dc0818121001605cc00f82df001a0cf436c865b040e084c6608de119a900361a781fd193a0f141df807c8017332c0328cbd041a03dc0cc865f001a002c36c869b03960cf40ee81fd078a3272040c36f08b211440be407f827a033a023c047007a01da023c52b1f0a14741a7804d00c20d3c1958047069e0cac2c385670035011e00d804719561814205812f08c501ce17183a90cce1b24039407d9e120fda03dc07b00fa2cb41ab8b2e80fb0d641ad8c9080f7322c5958363191901de026806a80df0bb41c6406d88b60312010c02102fd01160e081d6807b161400440038012160478b803d002e059c0e98045207615f4001861b068e1c2c07c40698b0201aa033c13102663a9a02cc58500a1014e06981ae80a3000414a857d0005012641d884310722114806883e8007000414a861b000608fc000829500b201240288e9d1dae36dc30c809a80a301043018dc28093000c11f865d00020a5402c806b00a600962e590608007000414a8003004a186c12e40258006000414a80251d72410430d87b2804b000414a861b004900e62e79060804b00940018e9d00920fda012c0010092000c012829500b2014470e87b30c3200e426b83251a6e36fc69081a509723b1a01cc7b31e5e389470e800102b23b5c6db80c50202031c0d18159120a017401c8def0f6501762468fe480a3090405b80531d3a2c82024c049000613446dd404980020a5400184d1093e147a001c02500b2000c6e6806106560124252805c809301640018001052a37341958061004a186c26a8dbb10a9000e0308003009212940008159049a08dc06280508093000414a861b004a000414a805906960d0419580490ba205ba02ec34b07ee05ba024c34b02de006c6998f808007009402c8001052a090475c826b121a1bc41a481a300ba05645c284a500a6006c0248dbb1aaa06bc001405d80020a5430d8001052a009402c826b121a0d2475c824100a6006c30c85d11a6618aa012c05900d5004e009802480b300042c0829480a705bc30c857280a3031c7e68be90cca051c066403995ce00e41ac85e2809f332c1f08cd2809b160400440498bae215201cc10518be04145df8bf6800f001c57783530bc500c60188008806b184467c40338c7220ea018c275005f15f41188dd71b022e32014c5fd0676113a010c021005100b613a8b148053230459a8b30804306cc0d481b71681007604c80088033125c7274011993e00b459d40098022016400880090462360401c4009802208ac004801104620934702860d003a00846fc85ad0362133c08c811d03b603ac06180188043007400480110462093405980af0c1a169c6e685bf1da214f42cc82f70be500760048011046209340548e051aee013c0108dcd03ae00bc0148031003a133c76885591c2a129c07084fb022e174c5e7401d803a3d441fe8fbe80630044118860d0be60fe4027802f005200247028dcd004209340548d77003900be00880091b9a013c118824d015238146bb8029005e14841cd86351f3e3d4431b8df313a900be00882310c1a17cc1fc80091b9a0084014804f049a02a47028d770c6a3e7c31b8491009100a6008860d00123734118824d016602bc7028e090b52160c196855480430024008860d1b9a373c26783ae803b308423380488037172c0b740038fa2000a004c0091cce0042004c0110c1a0024118822b05863f2409a82730ad204e47a440098012004400d824504620b1c137401b80220024118801d0de2006c0d0802f1afd006e0088059003a0024008860d04620084014850b003609e41bc401b8042002400e804f002237e425386f11aee1834118858300363ae42b98b511aaa37ac2cd40298022183411882790b5a048c21d90848043013c004801d0de200446bb860d0462074c01485ab00420fc42c1854b09ce0de401f803700b900860088d77094e0084004402980221834004801d0de2074c02780290066002425380111aee18342738031009900ce1d780511b9d00a600e804f0022002437881d31aee129c2c180219d72013200ece9d002208c400e8d7f005e004400e82310012183405b80b10a6e00a200ec009002208c4306801d034235ec2138021005f099412340219ab21a4200ec01104621834004801d08d20f6c6bb804f00ce0084076802f00a6160c23e8c210066071a010c0110c1a0024118801d19f2019c027827508d20f6c6bb80210069019e05b8df90b5a421421380ea806b01b461085530067056431c808111861edc423818113fa05ec07a8c5680430044118860d016e02c474584271c1217ca00ec0b70162168429e8621084e17ca00dc52f012e0082004c01100663f1c0088d99046201bc00e80091aea16cc1268da11a4e05640338e9d01c2031a004c01100b20074004803500d2006c25b838f0eb61042034c035003a01bc0728586806b00446cc80090bda00cc612801d0682056430682310b06038c01a8d810cba33e41f98067827a099c7b04035801217b40198c25003a0044037834101c6160c6cc81590b56385c2aa9041009a09a41f9401d801217b4008860d046200746ba8d7f04ca00a62e08f430afe1c5200ec0090bda00443068231003a35d41268035118e37e401484dc806b) (q (ReplayFast.packedGroup 6 0xcac0048003005f3a8c582402d8b9a4182013c009001e0f9c01a82cd001234d430180259d4604342158158801f003c011c0250011007e0168ef6801f00242c0857d1a6a161401a82cd0046007c72080570062069409e802709da125c02d81ab005e04340078b6902b20c046e6815480b700242c287be804f00242c287bf001200d42c28d35004615f400f8e4100ae00c409e82cd004e143c0864027894a009c0ac810c80af015c608401f804600242be8d350b0a00d400f80310462304402780579d720c52027c0810695007e004857d1d4e008c2c2803500ce04ec00f8d7d009d007e00485851d4e019c09d80611d96002430180350b0a15f40118f81034a3a9c033813b003e160469a8061094a034417a8bab0102005c065802d0146090c6e680930741007e004801f009f01841a5810c804700242c08585009e3a9c033813b00463a645ca832a809708cc69e867105da0032011c009009e3e042e2857d0b0a34c42c08d350c06012c1958013094a000c7758022809f00242c08d350b0a016c09e804b0656004c2d580030195012e0048d3500b610bc06540479f3a0022021c4d7177610047e7868d08c900fe1bd8eb91c3500f6302824105da0f4474e8fb8806f12342438000803f180c6ea874f093613b42c2801e806b1614034402f8096208a015c139014d00a62508256804f35bc5e3805103cd008e725824a803f04ec2308dfd0ace3c6200ec5cb008d003e01889190506205a006c15f1f3100060048001000b0a3c0174001928a21b41b8902b0002002414980d9003d0006004857d152a0134549800d02f227844a2801d1e3640ac00788e10316062401e886d152600040048a2700be015430d80051695007e13e8000801f002400782cd13c1003e1648f5110da08640078945003a07742c0857d15262a54815817b1f5e3eb200ec27710d9003e7d4886d0432181c0078a97006216042be828f046238fc5498a950b0a11ac0bd8e75144e1c7439382ab0d3216fc0dd8f810326137c13880bb08ae00a4540400f85923d44007886d0b0215f45498a231529003e0788996801b148c00e899710da27847a88b23128a09dc15982e70b6a4182005c57d03490016235886d1bee289c2be8a951c7e148c4a281970bfe06f434a86930e3e1ca42a38353184d000e01f8c3e8003001463a80271686003c0058ccf06fa001463a800b199e1454001800102b1000e00f8103001a2f4c0138b430046021402180630016333c0028c750b96175c66a8cc10412000c038864f0266422c669400383ba07840f28cbd0006326a013c06100160dfc667400d800a31d4006811f001636ec667401f80160df4667400d9b462d0c021800b199e41e4664800518ea04b40998131025e318c6698cc7186201940648c0b03ea16e466083a3076e02341038ccd05c60f7432c86668017002c6d1800b07ce001463a8b43001a007c60585b91b0a16cc09780d5004e0eec31040279b0a00dc08d85b91b5e10b43a08d971b95007e00f8b42801b002c0028c75001a1d442dc400b801633240138c3100562d0c06a80c9181600fc217803505d20da46f884d31a820d1c228852d1b1100d60058cc9004e00ac5a180d507ce07f41bb80768057002c1bd8cc8804f00140978c74801f04bc06a400d801e302a005c00b069e0d7c0308b4280172f4c0068027000a31d400583ab01120fb437b800518ea04c46638b430086018c33082130b9a3352013c00d16862f4c660802b0cda00345a18cc117a6009c015c3ab0ca61ba437a873f00ea30dc0ee81e11936335465e816706ba075466685890181009e6608b4300860eac0158063000a31d436c864d00ae06d40138ccb025e03541b78076804f0b841ea833f03f20c2c2fe85231c6a1cac488832e803f001463a800f819204bc618400d97a601841c0837319a20c24665400b87ae04cc6694005800a2d0c0058c0b01be3b24668400b800a36345a140058286012c06d80e9019e302c668809f00fe334c006800508b601b409a803518c6351c789834b199233341b684b106c2333a002c00d0096050c0748cd100fe334c06d8c0b019e332c027801f001617dc209842f19923274013813b198e318c032809f0116010c002824702f2003c6cb8e191ca62f4c0ee820d020e1d4a007c2e1004e019404580431982081c048865b0d961b64186833d067e10f42228447018a356c1288297056d002e09d804f013e022c0218103048e02d4007807308a61174037800a80e70314253860704d9003e0818cc718c601940a184f909aa383c09381f319820b2c0a7400b809632746648cc718c6013c665809f008610f4229845d00e62f4c01b800b1faa3984007401f8096050c09a80ce801b08c40068bd30096050c0748cd100fe334c06d8c0b019e027c045813b026a38b40368cc718c610f4665804f020e007c07d8079069e01540fe8c9d0766333425882330002206c41682b3107d01e66318cc719a601cc664803f048608cc8078c9b05be0bac0ae833d199a32f436b84b1187a1b9c2c4839080e7318c663802300c6334c02180731b92333436c81990cb632f4103821319820f2c66a401f9996012c1218c9b003e332464e82e1067a1b5c3288da91b8233042eb8cce803f17bc2f5842f012d00362f785eb0096050c0748cd100fe036c60580cf013e022c02180370276) (ReplayFast.packedGroup 5 0x482cd00060a3c0068001009a16142be861b00a201ac0d2800702b200143e8800f004602940058037091a00640218861110e222c30f83030bb22ba444085b51c51002e6488c7118fa31e4102800b1d0e41045e68c8907560872005c07b06d60a2a003c61b09da00743a74005801200b40048003051e15f40d2800d0c360b3400081590016001c0d78585009a01ac008836b000a0d1c1208dc5006d004630d81af051e0144496801106a60d6c126803d16a62d140d38b38800f0024001828f0b0a0144026806b0c3615f4000800d0c063a1c75c805f2082387400b82fb00560d1c003400b8012000c166800102b20a3c2c2857d034a0034005800f00c20f92007c02d0011002e0048003051e15f40d285850c36003400580df005a01840d7400b8012000c166800102b20a3c2be81a5009a161403580510c3600340058215001e1a3475c8052801f01540078c07034e3032007c037091a00fc7f28b0280170024001828f0afa0694026858500d6186c000800b005a303c02e8c0880170134004858500d6000c14780510c3609043468eb9007a00141ca8b0c800300242c080010012171439e8ebc80033734006800900060a3c16687650c423b4400584d9001e093402385850c3600b4030806b000200dc00a400f9b9a000c12080090c06188426c88c901660a3c346800b0eca003c00685850c360164002805f00d6117c62e801b18561d142cc804502ed003e6e6800d000600242d68ddf0b02003c1208201007236342c2861b000a249a007c009001a16b43018e1d049a04fc8308c3d1f55000602480130c7200240008881110e4034445400d8012180c001800f047e0bb42c280410b020032007c0090b0a003a009c63910c1003e001823f001219740028077001e006c830400f8006002414782cd1b79001600486031bba15f41a34003801216143df80090afa000c0d081a502ca375a001c009000a00b400140059d460022001c0031b9a002400783e71a6a16142c08083065615f401a8005021a013c009802104860372009c32b0742007a002c0670011000e00485810afa34d43018025000a06940148009004a34d4166802d000610bc01740038012009400182cd0002004c0108032804b003c1f380091a6a00d430182cd004a00242be8d350b0a0b341a5845b068e126c24b80268007002469a857d0b0a0b3420980030696116c1a3849b004f243458240038012160469a8603004e000c014c6e1005210ac06e4013801e0f9c00486030b0a1604025802d014a0cac01d8e4b1bf230f41e140038012161420982cd0b02009c19585ab0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22969 : (runProg 6 (evenMask 217) (s22969,get4 s22969 0) p22969).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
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
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h12 h64 h76 h79 h84 h90 h94 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u26 := (R u90 Z1288 90)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s22969 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5063 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1128 u94 94),Z5633,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2112 121),Z7076,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z309 7),(R Z5165 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u12 Z1404 12),Z5754,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2254,Z7447,Z2254,Z2254⟩,Z3489⟩,⟨⟨(R Z650 u69 69),Z5308,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1723,Z6733,Z1723,Z1723⟩,⟨(R u64 Z2464 64),Z7729,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3713⟩,⟨⟨(R Z888 u26 26),Z5523,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u116 Z1864 116),Z6884,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u120 (R u116 Z2703 116) 120),(R Z4910 u84 84)⟩⟩,⟨⟨⟨Z35,(R Z5100 u84 84),Z35,Z35⟩,⟨(R u120 Z1223 120),Z5661,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2164,Z7198,Z2164,Z2164⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z418 65),Z5214,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5779,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2285,Z7496,Z2285,Z2285⟩,Z3534⟩,⟨⟨Z696,Z5438,Z696,Z696⟩,⟨Z1754,Z6779,Z1754,Z1754⟩,Z2507,Z3778⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5552,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R (R Z1923 u69 69) u103 103),Z6901,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R u126 (R u120 Z2800 120) 126),Z4962⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5120 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z1317 90),Z5683,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2196,Z7251,Z2196,Z2196⟩,Z3326⟩,⟨⟨(R Z519 u15 15),Z5243,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5817,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2344 u125 125),Z7578,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3610⟩,⟨⟨(R u79 Z754 79),Z5464,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1790,Z6807,Z1790,Z1790⟩,Z2560,Z3824⟩,⟨⟨(R Z996 u52 52),Z5588,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1965,Z6928,Z1965,Z1965⟩,(R u127 (R u120 Z2856 120) 127),Z4995⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R Z5141 u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1365,Z5715,Z1365,Z1365⟩,⟨Z2237,Z7303,Z2237,Z2237⟩,Z3390⟩,⟨⟨(R u12 Z560 12),Z5270,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u1 Z1663 1),Z5858,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2402,Z7619,Z2402,Z2402⟩,Z3656⟩,⟨⟨(R u1 Z830 1),Z5490,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1833,Z6844,Z1833,Z1833⟩,(R u116 Z2640 116),Z3866⟩,⟨⟨Z1079,Z5610,Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z6995,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2946 57),Z5034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5068 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1139 7),Z5639,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2121 121),Z7096,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u7 Z338 7),(R Z5173 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u12 Z1414 12),Z5759,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u12 Z2258 12),Z7464,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3500⟩,⟨⟨Z657,Z5421,Z657,Z657⟩,⟨Z1734,Z6744,Z1734,Z1734⟩,⟨Z2481,Z7744,Z2481,Z2481⟩,Z3719⟩,⟨⟨(R u90 Z907 90),Z5527,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1876,Z6888,Z1876,Z1876⟩,Z2719,(R Z4915 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5105 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 Z1250 57),Z5666,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2171,Z7205,Z2171,Z2171⟩,(R u127 Z3257 127)⟩,⟨⟨Z440,Z5223,Z440,Z440⟩,⟨(R (R Z1496 u94 94) u125 125),Z5790,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2292 u76 76),Z7512,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3572⟩,⟨⟨(R Z703 u94 94),Z5444,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1758,Z6785,Z1758,Z1758⟩,(R u57 Z2521 57),Z3784⟩,⟨⟨Z972,Z5560,Z972,Z972⟩,⟨Z1931,Z6905,Z1931,Z1931⟩,(R u126 (R u120 Z2809 120) 126),Z4977⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5127 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5689,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2207,Z7266,Z2207,Z2207⟩,Z3341⟩,⟨⟨(R u12 Z548 12),Z5249,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1606,Z5823,Z1606,Z1606⟩,⟨(R u126 Z2377 126),Z7589,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3620⟩,⟨⟨(R u12 Z771 12),Z5469,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1815 u67 67),Z6813,(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R (R Z2585 u54 54) u58 58),Z3835⟩,⟨⟨Z1032,Z5592,Z1032,Z1032⟩,⟨Z1972,Z6939,Z1972,Z1972⟩,(R u120 Z2908 120),Z5004⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5148 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1375,Z5725,Z1375,Z1375⟩,⟨Z2241,Z7339,Z2241,Z2241⟩,Z3437⟩,⟨⟨(R u12 Z564 12),Z5278,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u65 Z1689 65),Z6716,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 Z2430 127),Z7646,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3665⟩,⟨⟨(R u65 Z845 65),Z5497,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1846,Z6858,Z1846,Z1846⟩,(R u116 Z2646 116),Z4353⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z5615,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2041,Z7038,Z2041,Z2041⟩,(R u121 Z2956 121),Z5040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5089 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1148 7),Z5648,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2131,Z7132,Z2131,Z2131⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z342 7),(R Z5179 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1427,Z5766,Z1427,Z1427⟩,⟨(R u12 Z2262 12),Z7479,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3506⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5427,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1740,Z6753,Z1740,Z1740⟩,⟨Z2493,Z7798,Z2493,Z2493⟩,Z3738⟩,⟨⟨(R Z913 u84 84),Z5538,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1897,Z6892,Z1897,Z1897⟩,(R (R Z2744 u54 54) u61 61),Z4927⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5109 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5672,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2180,Z7217,Z2180,Z2180⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u90 Z476 90),Z5233,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1553,Z5798,Z1553,Z1553⟩,⟨Z2310,Z7527,Z2310,Z2310⟩,Z3579⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5448,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1762,Z6793,Z1762,Z1762⟩,(R u121 Z2541 121),Z3792⟩,⟨⟨Z978,Z5568,Z978,Z978⟩,⟨(R (R Z1949 u46 46) u54 54),Z6911,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 Z2816 126),Z4985⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z5131 u84 84),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1341,Z5696,Z1341,Z1341⟩,⟨Z2217,Z7278,Z2217,Z2217⟩,Z3373⟩,⟨⟨(R u12 Z552 12),Z5254,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1638,Z5833,Z1638,Z1638⟩,⟨(R u126 Z2386 126),Z7593,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3639⟩,⟨⟨(R u79 Z787 79),Z5476,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1819,Z6829,Z1819,Z1819⟩,(R u116 Z2598 116),Z3841⟩,⟨⟨Z1067,Z5598,Z1067,Z1067⟩,⟨Z1976,Z6959,Z1976,Z1976⟩,(R u120 (R u116 Z2916 116) 120),Z5012⟩⟩,⟨⟨⟨Z268,(R Z5152 u84 84),Z268,Z268⟩,⟨Z1391,Z5734,Z1391,Z1391⟩,⟨Z2245,Z7407,Z2245,Z2245⟩,Z3452⟩,⟨⟨(R u12 Z571 12),Z5290,(R u12 Z571 12),(R u12 Z571 12)⟩,⟨(R u65 Z1698 65),Z6721,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 Z2439 127),Z7663,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3689⟩,⟨⟨(R u65 Z853 65),Z5509,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1853,Z6865,Z1853,Z1853⟩,Z2651,Z4421⟩,⟨⟨Z1109,Z5620,Z1109,Z1109⟩,⟨(R u120 Z2068 120),Z7049,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u121 Z2963 121),Z5047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5093 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1193,Z5656,Z1193,Z1193⟩,⟨(R (R Z2159 u46 46) u58 58),Z7158,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u116 Z3106 116)⟩,⟨⟨(R u1 Z389 1),(R Z5188 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1461,Z5772,Z1461,Z1461⟩,⟨Z2273,Z7490,Z2273,Z2273⟩,Z3515⟩,⟨⟨Z685,Z5433,Z685,Z685⟩,⟨Z1746,Z6759,Z1746,Z1746⟩,⟨(R Z2503 u128 128),Z7822,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3757⟩,⟨⟨Z938,Z5545,Z938,Z938⟩,⟨(R (R Z1919 u69 69) u103 103),Z6896,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R Z2766 u125 125),Z4954⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5116 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1274 121),Z5678,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2187 u122 122),Z7234,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R Z488 u76 76),Z5239,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1579 u15 15) u63 63),Z5805,(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7557,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3593⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5457,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1766,Z6798,Z1766,Z1766⟩,(R u121 Z2548 121),Z3806⟩,⟨⟨Z987,Z5575,Z987,Z987⟩,⟨Z1955,Z6924,Z1955,Z1955⟩,(R (R Z2850 u56 56) u63 63),Z4991⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R Z5136 u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1358,Z5709,Z1358,Z1358⟩,⟨Z2223,Z7297,Z2223,Z2223⟩,Z3384⟩,⟨⟨(R u12 Z556 12),Z5264,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5843,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 Z2393 126),Z7607,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3645⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z5482,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1825,Z6835,Z1825,Z1825⟩,Z2632,Z3860⟩,⟨⟨(R Z1074 u69 69),Z5604,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1987 7),Z6972,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R u120 Z2928 120) u128 128),Z5021⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5158 u84 84),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u12 Z1400 12),Z5743,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2250,Z7419,Z2250,Z2250⟩,Z3458⟩,⟨⟨(R u79 Z628 79),Z5296,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u65 Z1704 65),Z6726,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2454,Z7707,Z2454,Z2454⟩,Z3707⟩,⟨⟨Z864,Z5517,Z864,Z864⟩,⟨Z1859,Z6874,Z1859,Z1859⟩,Z2665,(R Z4906 u84 84)⟩,⟨⟨(R Z1123 u94 94),Z5626,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2083,Z7064,Z2083,Z2083⟩,(R u57 Z3021 57),(R Z5059 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5064 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1132 7),Z5634,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),Z7077,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z5166 u84 84),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u12 Z1411 12),Z5755,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u12 Z2255 12),Z7448,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3493⟩,⟨⟨Z652,Z5418,Z652,Z652⟩,⟨Z1724,Z6735,Z1724,Z1724⟩,⟨(R u64 Z2471 64),Z7741,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3715⟩,⟨⟨(R u90 Z895 90),Z5524,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1866,Z6885,Z1866,Z1866⟩,(R u120 (R u116 Z2704 116) 120),(R Z4911 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5102 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),Z5663,(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2166,Z7202,Z2166,Z2166⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z421 65),Z5215,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5781,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2289,Z7497,Z2289,Z2289⟩,Z3545⟩,⟨⟨(R Z699 u94 94),Z5439,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1755,Z6780,Z1755,Z1755⟩,(R u57 Z2509 57),Z3780⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5553,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1924,Z6902,Z1924,Z1924⟩,(R u126 Z2803 126),Z4964⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5121 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u90 Z1322 90),Z5685,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2198,Z7252,Z2198,Z2198⟩,Z3327⟩,⟨⟨(R u79 Z538 79),Z5245,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u127 Z1592 127),Z5818,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2345 u125 125),Z7581,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3611⟩,⟨⟨Z758,Z5465,Z758,Z758⟩,⟨Z1791,Z6808,Z1791,Z1791⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3825⟩,⟨⟨Z1023,Z5589,Z1023,Z1023⟩,⟨Z1968,Z6934,Z1968,Z1968⟩,(R u127 Z2862 127),Z4996⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5142 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1366,Z5717,Z1366,Z1366⟩,⟨Z2238,Z7322,Z2238,Z2238⟩,Z3425⟩,⟨⟨(R u12 Z561 12),Z5271,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u1 Z1666 1),Z5864,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2425 u15 15) u63 63),Z7623,(R (R Z2425 u15 15) u63 63),(R (R Z2425 u15 15) u63 63)⟩,Z3658⟩,⟨⟨Z833,Z5492,Z833,Z833⟩,⟨Z1836,Z6852,Z1836,Z1836⟩,(R u116 Z2642 116),Z3868⟩,⟨⟨Z1082,Z5611,Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z6996,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2947 57),Z5036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5069 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1141 7),Z5641,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),Z7097,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u7 Z339 7),(R Z5174 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1416 u26 26),Z5761,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2259,Z7469,Z2259,Z2259⟩,Z3501⟩,⟨⟨Z663,Z5422,Z663,Z663⟩,⟨Z1735,Z6749,Z1735,Z1735⟩,⟨Z2482,Z7749,Z2482,Z2482⟩,Z3733⟩,⟨⟨(R u90 Z908 90),Z5528,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1879,Z6889,Z1879,Z1879⟩,Z2735,(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5106 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 Z1251 57),Z5667,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2173,Z7206,Z2173,Z2173⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨Z447,Z5224,Z447,Z447⟩,⟨(R (R Z1497 u94 94) u125 125),Z5794,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2293 u76 76),Z7515,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3574⟩,⟨⟨(R Z704 u94 94),Z5445,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1759,Z6786,Z1759,Z1759⟩,(R u57 Z2522 57),Z3786⟩,⟨⟨Z973,Z5564,Z973,Z973⟩,⟨Z1937,Z6906,Z1937,Z1937⟩,(R u126 (R u120 Z2812 120) 126),Z4979⟩⟩,⟨⟨⟨Z141,(R Z5128 u84 84),Z141,Z141⟩,⟨(R (R u90 Z1338 90) u122 122),Z5691,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2210,Z7267,Z2210,Z2210⟩,Z3351⟩,⟨⟨(R u12 Z549 12),Z5250,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1614,Z5826,Z1614,Z1614⟩,⟨(R u126 Z2380 126),Z7590,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3632⟩,⟨⟨Z774,Z5471,Z774,Z774⟩,⟨(R (R Z1816 u67 67) u103 103),Z6814,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3837⟩,⟨⟨Z1044,Z5593,Z1044,Z1044⟩,⟨Z1973,Z6941,Z1973,Z1973⟩,(R u120 (R u116 Z2910 116) 120),Z5006⟩⟩,⟨⟨⟨Z247,(R Z5149 u84 84),Z247,Z247⟩,⟨Z1378,Z5730,Z1378,Z1378⟩,⟨Z2242,Z7358,Z2242,Z2242⟩,Z3439⟩,⟨⟨(R u12 Z565 12),Z5283,(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R u65 Z1692 65),Z6717,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u79 Z2431 79),Z7648,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3672⟩,⟨⟨(R u65 Z847 65),Z5499,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1847 116),Z6859,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u116 Z2647 116),Z4355⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5617,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2052,Z7040,Z2052,Z2052⟩,(R u121 Z2957 121),Z5042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5090 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1149 7),Z5653,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,Z7133,Z2136,Z2136⟩,Z3071⟩,⟨⟨(R u7 Z343 7),(R Z5181 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u90 Z1433 90),Z5768,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2269,Z7480,Z2269,Z2269⟩,Z3508⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5429,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1741,Z6754,Z1741,Z1741⟩,⟨Z2495,Z7799,Z2495,Z2495⟩,Z3739⟩,⟨⟨Z917,Z5540,Z917,Z917⟩,⟨Z1902,Z6893,Z1902,Z1902⟩,Z2757,Z4931⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5111 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5673,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2183 u122 122),Z7221,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u90 Z483 90),Z5235,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1554,Z5800,Z1554,Z1554⟩,⟨Z2313,Z7540,Z2313,Z2313⟩,Z3585⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5450,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1763,Z6794,Z1763,Z1763⟩,(R u121 Z2542 121),Z3801⟩,⟨⟨Z981,Z5570,Z981,Z981⟩,⟨Z1951,Z6912,Z1951,Z1951⟩,(R u126 Z2818 126),Z4986⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z5132 u84 84),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1346,Z5698,Z1346,Z1346⟩,⟨Z2219,Z7279,Z2219,Z2219⟩,Z3375⟩,⟨⟨(R u12 Z553 12),Z5256,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1640,Z5838,Z1640,Z1640⟩,⟨(R u126 Z2388 126),Z7594,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3641⟩,⟨⟨(R u79 Z788 79),Z5477,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1820,Z6831,Z1820,Z1820⟩,(R u116 Z2602 116),Z3854⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z5600,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u7 Z1981 7),Z6961,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u120 (R u116 Z2917 116) 120),Z5015⟩⟩,⟨⟨⟨Z269,(R Z5153 u84 84),Z269,Z269⟩,⟨Z1393,Z5736,Z1393,Z1393⟩,⟨(R u12 Z2246 12),Z7412,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3454⟩,⟨⟨Z599,Z5292,Z599,Z599⟩,⟨(R u65 Z1700 65),Z6723,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u79 Z2440 79),Z7674,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3690⟩,⟨⟨(R u65 Z854 65),Z5514,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 Z1854 116),Z6866,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2652,Z4423⟩,⟨⟨Z1114,Z5621,Z1114,Z1114⟩,⟨(R u120 Z2070 120),Z7060,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z5049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5094 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1194,Z5657,Z1194,Z1194⟩,⟨(R (R Z2161 u46 46) u58 58),Z7176,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u116 Z3117 116)⟩,⟨⟨(R u1 Z398 1),Z5209,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1464,Z5774,Z1464,Z1464⟩,⟨Z2274,Z7491,Z2274,Z2274⟩,Z3524⟩,⟨⟨Z689,Z5434,Z689,Z689⟩,⟨Z1749,Z6760,Z1749,Z1749⟩,⟨(R Z2504 u128 128),Z7823,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3763⟩,⟨⟨Z940,Z5547,Z940,Z940⟩,⟨(R (R Z1920 u69 69) u103 103),Z6897,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R Z2767 u125 125),Z4956⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5117 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1279 121),Z5680,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2188 u122 122),Z7242,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3317⟩,⟨⟨Z493,Z5240,Z493,Z493⟩,⟨(R u127 Z1583 127),Z5807,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7561,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3594⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5458,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1773,Z6799,Z1773,Z1773⟩,(R u121 Z2550 121),Z3808⟩,⟨⟨(R Z992 u52 52),Z5579,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1959,Z6925,Z1959,Z1959⟩,(R Z2851 u63 63),Z4992⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z5138 u84 84),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1362,Z5710,Z1362,Z1362⟩,⟨Z2224,Z7299,Z2224,Z2224⟩,Z3385⟩,⟨⟨(R u12 Z557 12),Z5266,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5845,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u126 Z2394 126),Z7608,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3649⟩,⟨⟨(R u1 Z814 1),Z5484,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1827,Z6840,Z1827,Z1827⟩,(R Z2634 u52 52),Z3861⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z5606,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u7 Z1990 7),Z6978,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2940 57),Z5023⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5159 u84 84),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1401,Z5745,Z1401,Z1401⟩,⟨(R u12 Z2251 12),Z7430,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3469⟩,⟨⟨(R u79 Z629 79),Z5301,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1706,Z6727,Z1706,Z1706⟩,⟨(R u64 Z2460 64),Z7708,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3708⟩,⟨⟨Z877,Z5519,Z877,Z877⟩,⟨(R u116 Z1860 116),Z6875,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u120 (R u116 Z2693 116) 120),(R Z4907 u84 84)⟩,⟨⟨(R Z1124 u94 94),Z5628,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2086 57),Z7072,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3022 57),(R Z5060 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5066 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1135 7),Z5636,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z7078,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z335 7),(R Z5170 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1412,Z5756,Z1412,Z1412⟩,⟨Z2256,Z7449,Z2256,Z2256⟩,Z3496⟩,⟨⟨Z653,Z5419,Z653,Z653⟩,⟨Z1726,Z6738,Z1726,Z1726⟩,⟨(R u64 Z2473 64),Z7742,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3716⟩,⟨⟨Z897,Z5525,Z897,Z897⟩,⟨Z1871,Z6886,Z1871,Z1871⟩,(R u120 (R u116 Z2709 116) 120),(R Z4912 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5103 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1235,Z5664,Z1235,Z1235⟩,⟨Z2167,Z7203,Z2167,Z2167⟩,(R u127 Z3255 127)⟩,⟨⟨(R u65 Z422 65),Z5218,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1484,Z5784,Z1484,Z1484⟩,⟨(R Z2290 u76 76),Z7502,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3546⟩,⟨⟨(R Z701 u94 94),Z5441,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1756,Z6782,Z1756,Z1756⟩,(R u57 Z2512 57),Z3782⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5557,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1925,Z6903,Z1925,Z1925⟩,(R u126 Z2806 126),Z4967⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5123 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u90 Z1328 90),Z5687,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2200,Z7253,Z2200,Z2200⟩,Z3337⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5247,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5819,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2346 u125 125),Z7584,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3613⟩,⟨⟨(R u12 Z769 12),Z5466,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R (R Z1813 u67 67) u103 103),Z6810,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3830⟩,⟨⟨Z1027,Z5590,Z1027,Z1027⟩,⟨Z1969,Z6936,Z1969,Z1969⟩,(R u120 (R u116 Z2905 116) 120),Z4998⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5144 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1372,Z5718,Z1372,Z1372⟩,⟨Z2239,Z7326,Z2239,Z2239⟩,Z3427⟩,⟨⟨(R u12 Z562 12),Z5273,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R u1 Z1669 1),Z6713,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R Z2426 u15 15) u63 63),Z7639,(R (R Z2426 u15 15) u63 63),(R (R Z2426 u15 15) u63 63)⟩,Z3661⟩,⟨⟨(R u65 Z840 65),Z5494,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1843 u52 52),Z6856,(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u116 Z2644 116),Z3875⟩,⟨⟨Z1088,Z5612,Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z6997,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z5037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5071 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1143 7),Z5643,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),Z7103,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u7 Z340 7),(R Z5176 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1421 90),Z5762,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u12 Z2260 12),Z7470,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3503⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5424,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1736,Z6750,Z1736,Z1736⟩,⟨Z2484,Z7750,Z2484,Z2484⟩,Z3735⟩,⟨⟨Z909,Z5530,Z909,Z909⟩,⟨Z1893,Z6890,Z1893,Z1893⟩,(R (R Z2740 u54 54) u61 61),Z4925⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5107 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 Z1253 57),Z5668,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2175,Z7211,Z2175,Z2175⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u12 Z453 12),Z5225,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5796,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2294 u76 76),Z7518,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3575⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5446,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1760,Z6788,Z1760,Z1760⟩,(R u121 Z2535 121),Z3787⟩,⟨⟨Z975,Z5566,Z975,Z975⟩,⟨(R (R Z1945 u46 46) u54 54),Z6907,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u126 (R u120 Z2813 120) 126),Z4982⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z5129 u84 84),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5693,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2212,Z7268,Z2212,Z2212⟩,Z3353⟩,⟨⟨(R u12 Z550 12),Z5251,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1627 u30 30),Z5828,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u126 Z2382 126),Z7591,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3633⟩,⟨⟨(R u12 Z777 12),Z5474,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6818,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u116 Z2589 116),Z3839⟩,⟨⟨Z1046,Z5594,Z1046,Z1046⟩,⟨Z1974,Z6942,Z1974,Z1974⟩,(R u120 (R u116 Z2911 116) 120),Z5008⟩⟩,⟨⟨⟨Z265,(R Z5150 u84 84),Z265,Z265⟩,⟨Z1389,Z5732,Z1389,Z1389⟩,⟨Z2243,Z7398,Z2243,Z2243⟩,Z3443⟩,⟨⟨(R u12 Z566 12),Z5285,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u65 Z1694 65),Z6719,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 Z2433 127),Z7649,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3675⟩,⟨⟨(R u65 Z849 65),Z5501,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1849,Z6860,Z1849,Z1849⟩,(R u116 Z2648 116),Z4373⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z5618,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2053 u56 56),Z7043,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u121 Z2961 121),Z5043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5091 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1182,Z5654,Z1182,Z1182⟩,⟨Z2138,Z7146,Z2138,Z2138⟩,(R (R Z3095 u52 52) u58 58)⟩,⟨⟨(R u7 Z344 7),(R Z5183 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5769,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2270,Z7485,Z2270,Z2270⟩,Z3509⟩,⟨⟨Z679,Z5431,Z679,Z679⟩,⟨Z1743,Z6756,Z1743,Z1743⟩,⟨Z2498,Z7808,Z2498,Z2498⟩,Z3754⟩,⟨⟨Z922,Z5542,Z922,Z922⟩,⟨Z1903,Z6894,Z1903,Z1903⟩,Z2758,Z4935⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5113 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5674,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2185 u122 122),Z7223,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u90 Z485 90),Z5236,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1564,Z5802,Z1564,Z1564⟩,⟨(R (R Z2316 u46 46) u61 61),Z7542,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3589⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5452,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1764,Z6795,Z1764,Z1764⟩,(R u121 Z2544 121),Z3803⟩,⟨⟨Z982,Z5572,Z982,Z982⟩,⟨Z1952,Z6913,Z1952,Z1952⟩,Z2825,Z4987⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5133 u84 84),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1347,Z5700,Z1347,Z1347⟩,⟨Z2220,Z7289,Z2220,Z2220⟩,Z3378⟩,⟨⟨(R u12 Z554 12),Z5260,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1649,Z5839,Z1649,Z1649⟩,⟨(R u126 Z2390 126),Z7596,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3642⟩,⟨⟨(R u79 Z794 79),Z5479,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1822,Z6832,Z1822,Z1822⟩,(R Z2611 u122 122),Z3858⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z5601,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u7 Z1984 7),Z6965,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u120 Z2920 120),Z5017⟩⟩,⟨⟨⟨Z270,(R Z5155 u84 84),Z270,Z270⟩,⟨Z1394,Z5738,Z1394,Z1394⟩,⟨Z2248,Z7413,Z2248,Z2248⟩,Z3455⟩,⟨⟨Z609,Z5293,Z609,Z609⟩,⟨(R u65 Z1701 65),Z6724,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7693,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3691⟩,⟨⟨(R u65 Z856 65),Z5515,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1856 116),Z6869,(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z2657,Z4627⟩,⟨⟨Z1118,Z5623,Z1118,Z1118⟩,⟨(R u120 Z2073 120),Z7061,(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3018,Z5052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5095 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1205 u56 56),Z5658,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7192,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u1 Z402 1),Z5210,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5775,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2279,Z7492,Z2279,Z2279⟩,Z3525⟩,⟨⟨Z691,Z5436,Z691,Z691⟩,⟨Z1752,Z6764,Z1752,Z1752⟩,(R Z2505 u128 128),Z3775⟩,⟨⟨Z943,Z5549,Z943,Z943⟩,⟨(R (R Z1921 u69 69) u103 103),Z6898,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,(R Z2769 u125 125),Z4959⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5118 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 Z1280 121),Z5681,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,Z7244,Z2189,Z2189⟩,Z3318⟩,⟨⟨(R u12 Z496 12),Z5241,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u79 Z1585 79),Z5809,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2323,Z7568,Z2323,Z2323⟩,Z3595⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5460,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1787,Z6801,Z1787,Z1787⟩,(R u121 Z2551 121),Z3809⟩,⟨⟨(R Z994 u52 52),Z5582,(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1961,Z6926,Z1961,Z1961⟩,(R u120 Z2852 120),Z4993⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z5139 u84 84),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1363,Z5711,Z1363,Z1363⟩,⟨Z2225,Z7300,Z2225,Z2225⟩,Z3386⟩,⟨⟨(R u12 Z558 12),Z5268,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5848,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2396,Z7613,Z2396,Z2396⟩,Z3651⟩,⟨⟨(R u1 Z817 1),Z5486,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1829,Z6841,Z1829,Z1829⟩,(R Z2635 u52 52),Z3862⟩,⟨⟨Z1076,Z5608,Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z6988,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2941 57),Z5027⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5161 u84 84),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u12 Z1402 12),Z5748,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u12 Z2252 12),Z7440,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3477⟩,⟨⟨Z635,Z5303,Z635,Z635⟩,⟨Z1712,Z6731,Z1712,Z1712⟩,⟨(R u64 Z2462 64),Z7713,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3710⟩,⟨⟨Z883,Z5521,Z883,Z883⟩,⟨(R u116 Z1861 116),Z6878,(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u120 (R u116 Z2697 116) 120),(R Z4908 u84 84)⟩,⟨⟨(R Z1126 u94 94),Z5630,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2089 57),Z7074,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3032 57),(R Z5061 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5067 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1137 7),Z5638,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),Z7091,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z337 7),(R Z5172 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u12 Z1413 12),Z5757,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u12 Z2257 12),Z7462,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3498⟩,⟨⟨Z654,Z5420,Z654,Z654⟩,⟨Z1729,Z6743,Z1729,Z1729⟩,⟨(R u64 Z2474 64),Z7743,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3718⟩,⟨⟨(R u90 Z899 90),Z5526,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1873,Z6887,Z1873,Z1873⟩,(R u116 (R Z2716 u84 84) 116),(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5104 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1248 57),Z5665,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2169,Z7204,Z2169,Z2169⟩,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z431 65),Z5220,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5789,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2291 u76 76),Z7508,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3547⟩,⟨⟨(R Z702 u94 94),Z5443,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1757,Z6783,Z1757,Z1757⟩,(R u57 Z2518 57),Z3783⟩,⟨⟨Z971,Z5559,Z971,Z971⟩,⟨Z1928,Z6904,Z1928,Z1928⟩,(R u126 Z2807 126),Z4973⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5125 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5688,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2206,Z7265,Z2206,Z2206⟩,Z3339⟩,⟨⟨(R u12 Z547 12),Z5248,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5821,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2347 u125 125),Z7588,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3619⟩,⟨⟨(R u12 Z770 12),Z5467,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6811,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R (R Z2584 u52 52) u58 58),Z3833⟩,⟨⟨Z1030,Z5591,Z1030,Z1030⟩,⟨Z1971,Z6938,Z1971,Z1971⟩,(R u120 Z2907 120),Z5000⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5146 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1373,Z5723,Z1373,Z1373⟩,⟨Z2240,Z7333,Z2240,Z2240⟩,Z3430⟩,⟨⟨(R u12 Z563 12),Z5275,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u1 Z1672 1),Z6715,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2428,Z7644,Z2428,Z2428⟩,Z3663⟩,⟨⟨(R u65 Z843 65),Z5495,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1844 u52 52),Z6857,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u116 Z2645 116),Z3881⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5613,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2030,Z7012,Z2030,Z2030⟩,(R u121 Z2955 121),Z5038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5088 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1146 7),Z5645,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),Z7124,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z341 7),(R Z5178 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u90 Z1424 90),Z5764,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u12 Z2261 12),Z7476,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3505⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5425,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1737,Z6751,Z1737,Z1737⟩,⟨Z2487,Z7754,Z2487,Z2487⟩,Z3737⟩,⟨⟨(R u90 Z910 90),Z5535,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1894,Z6891,Z1894,Z1894⟩,(R (R Z2741 u54 54) u61 61),Z4926⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5108 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 Z1254 57),Z5670,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2177,Z7215,Z2177,Z2177⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u90 Z472 90),Z5228,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1499 u125 125),Z5797,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2295,Z7522,Z2295,Z2295⟩,Z3578⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5447,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1761,Z6789,Z1761,Z1761⟩,(R u121 Z2538 121),Z3789⟩,⟨⟨Z976,Z5567,Z976,Z976⟩,⟨(R (R Z1948 u46 46) u54 54),Z6909,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u126 Z2815 126),Z4984⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z5130 u84 84),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5694,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2214,Z7273,Z2214,Z2214⟩,Z3372⟩,⟨⟨(R u12 Z551 12),Z5252,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1637,Z5830,Z1637,Z1637⟩,⟨(R u126 Z2384 126),Z7592,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3635⟩,⟨⟨(R Z782 u15 15),Z5475,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1818,Z6825,Z1818,Z1818⟩,(R u116 Z2590 116),Z3840⟩,⟨⟨Z1058,Z5596,Z1058,Z1058⟩,⟨Z1975,Z6955,Z1975,Z1975⟩,(R u120 Z2914 120),Z5010⟩⟩,⟨⟨⟨Z267,(R Z5151 u84 84),Z267,Z267⟩,⟨Z1390,Z5733,Z1390,Z1390⟩,⟨Z2244,Z7400,Z2244,Z2244⟩,Z3451⟩,⟨⟨(R u12 Z569 12),Z5287,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u65 Z1695 65),Z6720,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7659,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3677⟩,⟨⟨(R u65 Z851 65),Z5504,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 Z1852 116),Z6864,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u116 Z2649 116),Z4375⟩,⟨⟨Z1103,Z5619,Z1103,Z1103⟩,⟨(R Z2055 u56 56),Z7048,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u121 Z2962 121),Z5045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5092 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1183,Z5655,Z1183,Z1183⟩,⟨(R (R Z2157 u46 46) u58 58),Z7147,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u116 Z3105 116)⟩,⟨⟨Z387,(R Z5185 u84 84),Z387,Z387⟩,⟨Z1459,Z5770,Z1459,Z1459⟩,⟨Z2271,Z7489,Z2271,Z2271⟩,Z3512⟩,⟨⟨Z683,Z5432,Z683,Z683⟩,⟨Z1744,Z6757,Z1744,Z1744⟩,⟨(R Z2501 u128 128),Z7814,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3756⟩,⟨⟨Z926,Z5544,Z926,Z926⟩,⟨Z1905,Z6895,Z1905,Z1905⟩,Z2761,Z4953⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5115 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5676,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2186 u122 122),Z7227,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u90 Z486 90),Z5237,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1574 u15 15),Z5803,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7548,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3591⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5454,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1765,Z6796,Z1765,Z1765⟩,(R u121 Z2547 121),Z3805⟩,⟨⟨Z984,Z5573,Z984,Z984⟩,⟨Z1954,Z6917,Z1954,Z1954⟩,(R Z2848 u56 56),Z4989⟩⟩,⟨⟨⟨Z164,(R Z5134 u84 84),Z164,Z164⟩,⟨Z1349,Z5703,Z1349,Z1349⟩,⟨Z2222,Z7293,Z2222,Z2222⟩,Z3382⟩,⟨⟨(R u12 Z555 12),Z5261,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5841,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 Z2391 126),Z7605,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3644⟩,⟨⟨Z800,Z5481,Z800,Z800⟩,⟨Z1823,Z6834,Z1823,Z1823⟩,Z2613,Z3859⟩,⟨⟨(R (R Z1073 u69 69) u87 87),Z5602,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u7 Z1986 7),Z6967,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u120 (R u116 Z2923 116) 120),Z5019⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5157 u84 84),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1399,Z5741,Z1399,Z1399⟩,⟨(R u12 Z2249 12),Z7417,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3456⟩,⟨⟨(R Z620 u15 15),Z5294,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u65 Z1703 65),Z6725,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7706,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3696⟩,⟨⟨Z859,Z5516,Z859,Z859⟩,⟨(R u116 Z1858 116),Z6870,(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z2658,(R Z4904 u84 84)⟩,⟨⟨Z1121,Z5625,Z1121,Z1121⟩,⟨(R (R Z2078 u72 72) u103 103),Z7063,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u57 Z3020 57),(R Z5058 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5096 u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1207 u56 56),Z5659,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2163,Z7194,Z2163,Z2163⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z415 65),Z5212,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5777,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2280,Z7494,Z2280,Z2280⟩,Z3528⟩,⟨⟨Z693,Z5437,Z693,Z693⟩,⟨Z1753,Z6775,Z1753,Z1753⟩,(R Z2506 u128 128),Z3776⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5551,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R Z1922 u69 69),Z6900,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R Z2770 u125 125),Z4960⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5119 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1316 90),Z5682,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2194,Z7249,Z2194,Z2194⟩,Z3319⟩,⟨⟨(R u12 Z503 12),Z5242,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u127 Z1586 127),Z5812,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2342 u125 125),Z7574,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3596⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5462,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1788,Z6802,Z1788,Z1788⟩,Z2556,Z3823⟩,⟨⟨(R Z995 u52 52),Z5587,(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z1963,Z6927,Z1963,Z1963⟩,(R u127 (R u120 Z2853 120) 127),Z4994⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z5140 u84 84),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1364,Z5713,Z1364,Z1364⟩,⟨Z2236,Z7302,Z2236,Z2236⟩,Z3388⟩,⟨⟨(R u12 Z559 12),Z5269,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1659,Z5855,Z1659,Z1659⟩,⟨Z2401,Z7614,Z2401,Z2401⟩,Z3653⟩,⟨⟨(R u1 Z823 1),Z5488,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,Z6843,Z1831,Z1831⟩,(R Z2637 u52 52),Z3863⟩,⟨⟨Z1077,Z5609,Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z6993,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2945 57),Z5030⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5163 u84 84),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1403,Z5753,Z1403,Z1403⟩,⟨Z2253,Z7445,Z2253,Z2253⟩,Z3488⟩,⟨⟨(R u79 Z641 79),Z5305,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1718,Z6732,Z1718,Z1718⟩,⟨Z2463,Z7719,Z2463,Z2463⟩,Z3712⟩,⟨⟨(R Z885 u26 26),Z5522,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u116 Z1863 116),Z6880,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u120 (R u116 Z2698 116) 120),(R Z4909 u84 84)⟩,⟨⟨(R Z1127 u94 94),Z5632,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2095 57),Z7075,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3033 57),(R Z5062 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22969 ok22969)
