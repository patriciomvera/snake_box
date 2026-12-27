import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s17526 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1103473178237517846) (lf 57349) (lf 57349)) (lf 55528357404677) (lf 14832803997) (lf 3490145)) (node (node (lf 647215) (lf 87965628104712) (lf 647215) (lf 647215)) (lf 11216124826914795126800) (lf 131407411962059) (lf 6845530123)) (node (node (lf 954846693886673028) (lf 720658408449245206) (lf 954846693886673028) (lf 954846693886673028)) (lf 4362592305) (lf 2105581) (lf 85769960456220)) (node (lf 990879889489084564) (lf 12396644407632502292496) (lf 3244315) (lf 1144037459110920244))) (node (node (node (lf 1204359) (lf 1103478676735262756) (lf 1204359) (lf 1204359)) (lf 1450151) (lf 140202833862875) (lf 3391859)) (node (node (lf 5435957261) (lf 6124985642184786214924) (lf 5435957261) (lf 5435957261)) (lf 1499191) (lf 61030076833839) (lf 9060532288)) (node (node (lf 7896026202252887867526) (lf 999900282413105174) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12027664488512300269574) (lf 140204310257855) (lf 139646432870444)) (node (lf 12819112095) (lf 14430134419) (lf 3195179) (lf 117654455763008))) (node (node (node (lf 11074183301) (lf 134702523826218) (lf 11074183301) (lf 11074183301)) (lf 26941055131661) (lf 53332689952801) (lf 3506559)) (node (node (lf 3422773267) (lf 675616914617319436) (lf 3422773267) (lf 3422773267)) (lf 9076653868811560468630) (lf 679987) (lf 702645111464624152)) (node (node (lf 10805780631) (lf 747685503637438496) (lf 10805780631) (lf 10805780631)) (lf 129207314784459) (lf 3514795) (lf 116556286296108)) (node (lf 53330676293649) (lf 12618104422856248672326) (lf 3350935) (lf 1008926171352268890))) (node (node (node (lf 352267) (lf 792714901499052040) (lf 352267) (lf 352267)) (lf 7449600047) (lf 15772442787) (lf 85770967187484)) (node (node (lf 46730922074117) (lf 828753600833699860) (lf 46730922074117) (lf 46730922074117)) (lf 368669) (lf 8121147495) (lf 83569729339416)) (node (node (lf 14698143899) (lf 101166210383910) (lf 14698143899) (lf 14698143899)) (lf 129757137707148) (lf 3260687) (lf 7516717108)) (node (lf 2885984291) (lf 52232909840411) (lf 3260753) (lf 16442228744)))) (node (node (node (node (lf 548869) (lf 1103512760656707606) (lf 548869) (lf 548869)) (lf 1368103) (lf 53332690034767) (lf 3506533)) (node (node (lf 1433745) (lf 91264163037192) (lf 1433745) (lf 1433745)) (lf 3691421747) (lf 1071986469458690250) (lf 100064618348598)) (node (node (lf 30238650343447) (lf 738672806958759958) (lf 30238650343447) (lf 30238650343447)) (lf 4765294659) (lf 140753864851676) (lf 100059182432300)) (node (lf 2214846491) (lf 5839167571) (lf 3178785) (lf 8053899316))) (node (node (node (lf 1597587) (lf 1103492970386636836) (lf 1597587) (lf 1597587)) (lf 1515685) (lf 122610245099727) (lf 3424633)) (node (node (lf 3288604689) (lf 7010429357724455305228) (lf 3288604689) (lf 3288604689)) (lf 11437512780695877238806) (lf 140203773485263) (lf 139647037456448)) (node (node (lf 18143619768341) (lf 999881586957139990) (lf 18143619768341) (lf 18143619768341)) (lf 1663051) (lf 1153061708849987774) (lf 116553870213164)) (node (lf 12819095703) (lf 46734814781461) (lf 3211569) (lf 119854284357696))) (node (node (node (lf 188423) (lf 134701986136112) (lf 188423) (lf 188423)) (lf 26941055082509) (lf 17248821471) (lf 9060220939)) (node (node (lf 14161191059) (lf 828753600296828940) (lf 14161191059) (lf 14161191059)) (lf 12819194011) (lf 2007251) (lf 83567179038744)) (node (node (lf 12416393365) (lf 8191102054232423186464) (lf 12416393365) (lf 12416393365)) (lf 1053955576194228418) (lf 3211529) (lf 8053981228)) (node (lf 87046201075363972919787536) (lf 14967038103) (lf 3162439) (lf 1144037459111116896))) (node (node (node (lf 81000833945388945089052676) (lf 720658405899026440) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 16040468655) (lf 61029808365639) (lf 9060220972)) (node (node (lf 83417800140907063963435012) (lf 101165002522644) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 69823216672799) (lf 8523800663) (lf 954846690732048408)) (node (node (lf 18143888236565) (lf 999900283486847014) (lf 18143888236565) (lf 18143888236565)) (lf 6376005711) (lf 3195157) (lf 112156897542196)) (node (lf 6644097059) (lf 122610245001371) (lf 3424597) (lf 134705073340424)))) (node (node (node (node (lf 286739) (lf 134702523695130) (lf 286739) (lf 286739)) (lf 10846928735012479320070) (lf 69825498701855) (lf 3391851)) (node (node (lf 1695879) (lf 12348686344) (lf 1695879) (lf 1695879)) (lf 11289650596080848748562) (lf 15906717900) (lf 100064618807350)) (node (node (lf 47832447049751) (lf 747680006884605974) (lf 47832447049751) (lf 47832447049751)) (lf 15235375299) (lf 1720444884563640382) (lf 117653515960364)) (node (lf 2080595991) (lf 5839151171) (lf 3195173) (lf 112157031759936))) (node (node (node (lf 1409359877) (lf 1103475378334548006) (lf 1409359877) (lf 1409359877)) (lf 10994466657705893576714) (lf 140202699612319) (lf 3539321)) (node (node (lf 11879456909) (lf 666609716033650700) (lf 11879456909) (lf 11879456909)) (lf 101717107859607) (lf 131407344681134) (lf 1144030862645379156)) (node (node (lf 1261025489527685140) (lf 828753601236353050) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 99739700883462732043010058) (lf 17249059040) (lf 6711410732)) (node (lf 35736342749209) (lf 1531270608053633044) (lf 3391797) (lf 981902373222563926))) (node (node (node (lf 1368199) (lf 16443179076) (lf 1368199) (lf 1368199)) (lf 3288719399) (lf 1153045214564941984) (lf 819738704125280280)) (node (node (lf 12013756563) (lf 6124994653782087483412) (lf 12013756563) (lf 12013756563)) (lf 12752076954) (lf 2023603) (lf 83567179104280)) (node (node (lf 10404098780955983101962) (lf 855785095008075808) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 44535388921925) (lf 3326217) (lf 112155286831156)) (node (lf 123705863938193) (lf 14430150809) (lf 3293511) (lf 134700509380616))) (node (node (node (lf 85771571798148) (lf 855766396733407240) (lf 85771571798148) (lf 85771571798148)) (lf 12819226791) (lf 13208400242012121219110) (lf 9060220980)) (node (node (lf 86321931657363) (lf 828747003898052630) (lf 86321931657363) (lf 86321931657363)) (lf 11732696719070564040734) (lf 17114783927) (lf 83570400739352)) (node (node (lf 2214830101) (lf 999890383050162214) (lf 2214830101) (lf 2214830101)) (lf 6375989319) (lf 3211543) (lf 116554944118836)) (node (lf 11476983971) (lf 990912328639266970) (lf 3391835) (lf 1103473177566429196)))) (node (node (node (node (lf 1106053) (lf 134702523744288) (lf 1106053) (lf 1106053)) (lf 819750800901554310) (lf 105784551419033653416149022) (lf 3408241)) (node (node (lf 927837191354318982) (lf 5534689831825006821388) (lf 927837191354318982) (lf 927837191354318982)) (lf 1466531) (lf 62129856929839) (lf 119855827861568)) (node (node (lf 118207768879251) (lf 792716003158392854) (lf 118207768879251) (lf 118207768879251)) (lf 55531042021381) (lf 141304358887615) (lf 6845530156)) (node (lf 6375596055) (lf 14295916739) (lf 3260711) (lf 116554944118848))) (node (node (node (lf 4630618117) (lf 134701315129382) (lf 4630618117) (lf 4630618117)) (lf 15771984035) (lf 9371954918371161129118) (lf 3359103)) (node (node (lf 1543675923) (lf 6124994649384040972300) (lf 1543675923) (lf 1543675923)) (lf 9076653869361651925158) (lf 202317723713616) (lf 1144031962157006934)) (node (node (lf 88520954929301) (lf 738678304382681120) (lf 88520954929301) (lf 88520954929301)) (lf 120410416455883) (lf 3227907) (lf 8053588012)) (node (lf 53330676293661) (lf 52232641470535) (lf 3162431) (lf 117655261184086))) (node (node (node (lf 1188963496369373188) (lf 134705074077790) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 4228243499) (lf 6913024067) (lf 83571944325144)) (node (node (lf 46730922074131) (lf 6125039689778361270292) (lf 46730922074131) (lf 46730922074131)) (lf 532525) (lf 1108019663920054450) (lf 83570937200664)) (node (node (lf 10671595675) (lf 828753601907441700) (lf 10671595675) (lf 10671595675)) (lf 121509793849485) (lf 3260685) (lf 123151745286196)) (node (lf 1008894837821472912) (lf 1745049) (lf 3244363) (lf 134701583253512))) (node (node (node (lf 253963) (lf 738678302235164680) (lf 253963) (lf 253963)) (lf 62126769446959) (lf 1630363545429098538) (lf 119855827861556)) (node (node (lf 117108525670533) (lf 6125039690877872898070) (lf 117108525670533) (lf 117108525670533)) (lf 17114325167) (lf 25233924214) (lf 85766202359836)) (node (node (lf 88521223397517) (lf 999895880608383024) (lf 88521223397517) (lf 88521223397517)) (lf 16040714443) (lf 3326231) (lf 1008923970718318644)) (node (lf 1351717) (lf 14832853149) (lf 3277151) (lf 1103473178103300116))))) (node (node (node (node (node (lf 90117) (lf 1103475377260806166) (lf 90117) (lf 90117)) (lf 10773132750418740527108) (lf 14832738461) (lf 3514795)) (node (node (lf 81605370723245044590002182) (lf 87966299193352) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 11216124835161333678096) (lf 131407411962027) (lf 9060614196)) (node (node (lf 954848892909928580) (lf 7453205264187376533526) (lf 954848892909928580) (lf 954848892909928580)) (lf 35738356162593) (lf 2007277) (lf 954848889621086236)) (node (lf 990879889489084556) (lf 12396716465226540220432) (lf 3277083) (lf 6845923380))) (node (node (node (lf 1335431) (lf 134702523777060) (lf 1335431) (lf 1335431)) (lf 1515687) (lf 123710025195679) (lf 3252619)) (node (node (lf 2214731785) (lf 6272559594774731063308) (lf 2214731785) (lf 2214731785)) (lf 34638307581975) (lf 69826438291535) (lf 6845628427)) (node (node (lf 7896026205551489900678) (lf 909809593067536406) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12027736546106338197510) (lf 140203773386943) (lf 100059853537324)) (node (lf 14966595743) (lf 14698569923) (lf 3244331) (lf 117654589980736))) (node (node (node (lf 90169886736517) (lf 134702523875376) (lf 90169886736517) (lf 90169886736517)) (lf 3020251173) (lf 193520556818512) (lf 83571943604235)) (node (node (lf 10134659219) (lf 7453160222693544607756) (lf 10134659219) (lf 10134659219)) (lf 12416639129) (lf 1666396739890462770) (lf 702645111598841880)) (node (node (lf 12416393367) (lf 747685503771656224) (lf 12416393367) (lf 12416393367)) (lf 120410416439491) (lf 3547567) (lf 981902372551442476)) (node (lf 87045020344130017658339344) (lf 12618104422856248672278) (lf 3522881) (lf 1144034160576069722))) (node (node (node (lf 614411) (lf 101165002031112) (lf 614411) (lf 614411)) (lf 11879702699) (lf 195719848542276) (lf 3490021383)) (node (node (lf 46732801155093) (lf 747678906701889556) (lf 46732801155093) (lf 46732801155093)) (lf 1564735) (lf 8121147479) (lf 83570937298968)) (node (node (lf 14698111123) (lf 101166210400294) (lf 14698111123) (lf 14698111123)) (lf 1695823) (lf 3293455) (lf 8053588020)) (node (lf 3422855203) (lf 1558297154224275530) (lf 3293521) (lf 16442245128)))) (node (node (node (node (lf 155659) (lf 1103472078994309146) (lf 155659) (lf 155659)) (lf 56628003266595) (lf 69825498701915) (lf 3359079)) (node (node (lf 1695889) (lf 91264834125832) (lf 1695889) (lf 1695889)) (lf 3557187619) (lf 1071986469458690218) (lf 954863185621057590)) (node (node (lf 47830836387863) (lf 738672807629848598) (lf 47830836387863) (lf 47830836387863)) (lf 5033730115) (lf 2089087) (lf 4295393324)) (node (lf 2214846487) (lf 6107603027) (lf 3244321) (lf 954863182198341686))) (node (node (node (lf 1597603) (lf 134701180911652) (lf 1597603) (lf 1597603)) (lf 1515697) (lf 140202699612375) (lf 3449251)) (node (node (lf 5436088337) (lf 666609715228344332) (lf 5436088337) (lf 5436088337)) (lf 101717107957911) (lf 140203773485231) (lf 963886877550231636)) (node (node (lf 13745439023113) (lf 909809593470238742) (lf 13745439023113) (lf 13745439023113)) (lf 58829979623499) (lf 1153061708313116862) (lf 117653516058668)) (node (lf 14966579351) (lf 186922681647172) (lf 3309873) (lf 1144034160575987776))) (node (node (node (lf 319495) (lf 134701986218032) (lf 319495) (lf 319495)) (lf 3288702989) (lf 15101321377) (lf 116557292929035)) (node (node (lf 10403111059) (lf 747674508655378444) (lf 10403111059) (lf 10403111059)) (lf 12013887643) (lf 2007219) (lf 954846689523761176)) (node (node (lf 12416458905) (lf 8781397864592202580000) (lf 12416458905) (lf 12416458905)) (lf 1053962173398221003) (lf 3227913) (lf 100059853537332)) (node (lf 123705863954589) (lf 16577650839) (lf 3211591) (lf 134699569741832))) (node (node (node (lf 81000834017446539126980612) (lf 747680004065902600) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 11745452199) (lf 56631493189671) (lf 4295327755)) (node (node (lf 83418980732527781374738436) (lf 999900282278887444) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11732417495893667069982) (lf 8523800631) (lf 954846691940007960)) (node (node (lf 18143888236557) (lf 1071957877524906022) (lf 18143888236557) (lf 18143888236557)) (lf 7449747535) (lf 3227925) (lf 112157031759924)) (node (lf 11476967587) (lf 999920078253867210) (lf 3490133) (lf 134706147213320)))) (node (node (node (node (lf 548883) (lf 1103472079396962336) (lf 548883) (lf 548883)) (lf 10847144907794593103878) (lf 52232909938767) (lf 3441003)) (node (node (lf 1433759) (lf 122058139484168) (lf 1433759) (lf 1433759)) (lf 1499315) (lf 1957999) (lf 1144014369970962486)) (node (node (lf 84022336846697872777953286) (lf 8191102048734865047574) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 124258908455107) (lf 1720444884563509310) (lf 119852807651372)) (node (lf 4228112411) (lf 5839151123) (lf 3162407) (lf 112158239719488))) (node (node (node (lf 2483101701) (lf 1103478676869480486) (lf 2483101701) (lf 2483101701)) (lf 90068884478223274941366282) (lf 9371954918371161194702) (lf 3187075)) (node (node (lf 11879587985) (lf 8191020978444014092300) (lf 11879587985) (lf 11879587985)) (lf 105015642841239) (lf 139654017433774) (lf 981902375571374166)) (node (node (lf 1261021641035644936) (lf 747682205236772890) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 99740291179273090748661770) (lf 3162371) (lf 6845628460)) (node (lf 53328528793625) (lf 186922681532436) (lf 3359031) (lf 981902374564741206))) (node (node (node (lf 9739988966106397196292) (lf 16443179078) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 4228259887) (lf 6913040483) (lf 83571943931928)) (node (node (lf 14161240211) (lf 6493929535256949604372) (lf 14161240211) (lf 14161240211)) (lf 11946770586) (lf 1859795) (lf 83569595023384)) (node (node (lf 85232590831888008332066826) (lf 999900283084193824) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 44535388921869) (lf 3178765) (lf 116553870213172)) (node (lf 725166411895472272) (lf 1843415) (lf 3342663) (lf 134700912082952))) (node (node (node (lf 918820095555379332) (lf 82468069883912) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040452263) (lf 1925227) (lf 4295393291)) (node (node (lf 117108525670547) (lf 693636810684973078) (lf 117108525670547) (lf 117108525670547)) (lf 12819292335) (lf 16577650871) (lf 85765396987932)) (node (node (lf 2214830093) (lf 8191264187117543702566) (lf 2214830093) (lf 2214830093)) (lf 7449731143) (lf 3227927) (lf 116555078336564)) (node (lf 12013887651) (lf 15101305051) (lf 3440987) (lf 1103475376589717516)))) (node (node (node (node (lf 1204357) (lf 134700912476192) (lf 1204357) (lf 1204357)) (lf 12416508069) (lf 105785658228184424664121374) (lf 3457393)) (node (node (lf 1187857) (lf 5682263784414951669772) (lf 1187857) (lf 1187857)) (lf 1466515) (lf 69826572574823) (lf 123154362794048)) (node (node (lf 118209782161559) (lf 101165136642070) (lf 118209782161559) (lf 118209782161559)) (lf 11953868503918561476612) (lf 141304358756543) (lf 128649974415404)) (node (lf 6375858207) (lf 14295916691) (lf 3309863) (lf 1053958868151468096))) (node (node (node (lf 4630683653) (lf 1103503965637296166) (lf 4630683653) (lf 4630683653)) (lf 128654538793122) (lf 9371954918370892693662) (lf 3383707)) (node (node (lf 1812111379) (lf 6272568601973985820684) (lf 1812111379) (lf 1812111379)) (lf 9076653869361651925142) (lf 202317723713584) (lf 1144031961552699403)) (node (node (lf 101715094462613) (lf 738678304516898848) (lf 101715094462613) (lf 101715094462613)) (lf 129206509478091) (lf 3260675) (lf 139646432968748)) (node (lf 35736342700049) (lf 47834326425623) (lf 3244351) (lf 1144031961552814166))) (node (node (node (lf 1188963496839159814) (lf 134706147819630) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 7449468971) (lf 6913024035) (lf 1143997877296545816)) (node (node (lf 46732801122323) (lf 828750302298767380) (lf 46732801122323) (lf 46732801122323)) (lf 532509) (lf 2007253) (lf 819738699360550936)) (node (node (lf 10537361555) (lf 828755801064947750) (lf 10537361555) (lf 10537361555)) (lf 130305886871693) (lf 3162383) (lf 6711410740)) (node (lf 1008894837687255184) (lf 1843353) (lf 3342667) (lf 134701985955848))) (node (node (node (lf 385035) (lf 747685501624123400) (lf 385035) (lf 385035)) (lf 62126769446957) (lf 1630361895557480490) (lf 123154362794036)) (node (node (lf 702645114753925252) (lf 6493974572352735019030) (lf 702645114753925252) (lf 702645114753925252)) (lf 17114325151) (lf 25233924214) (lf 85768618278940)) (node (node (lf 86322065875085) (lf 122058139484230) (lf 86322065875085) (lf 86322065875085)) (lf 16040845519) (lf 3490073) (lf 1144031961552699444)) (node (lf 55528357404707) (lf 15101305037) (lf 3318163) (lf 1103478675661520916))))) (node (node (node (node (node (lf 155653) (lf 1103478675795738646) (lf 155653) (lf 155653)) (lf 10773348923200854310916) (lf 1826911) (lf 3391845)) (node (node (lf 1187975) (lf 999887084514967560) (lf 1187975) (lf 1187975)) (lf 11879694480) (lf 131407411765419) (lf 9060679732)) (node (node (lf 954848893111279748) (lf 720658409120333846) (lf 954848893111279748) (lf 954848893111279748)) (lf 1441187619047604256) (lf 2007261) (lf 954848889755303964)) (node (lf 990878240020267148) (lf 12396716473473078771728) (lf 3293467) (lf 7517012020))) (node (node (node (lf 1597575) (lf 1103486373316771876) (lf 1597575) (lf 1597575)) (lf 12416589989) (lf 140202833862871) (lf 3375481)) (node (node (lf 3288473609) (lf 6493920523659648335884) (lf 3288473609) (lf 3288473609)) (lf 11437512784544503578662) (lf 110621361578709332567638062) (lf 9060614208)) (node (node (lf 7896026205551422750854) (lf 82468741349398) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12027736550504854511622) (lf 1153061708850118878) (lf 954863182198259756)) (node (lf 10671579287) (lf 14698569875) (lf 3309867) (lf 117655261069376))) (node (node (node (lf 1105927) (lf 1103486374122078256) (lf 1105927) (lf 1105927)) (lf 24741897609229) (lf 193520556818464) (lf 9060122635)) (node (node (lf 10403094675) (lf 675616915288408076) (lf 10403094675) (lf 10403094675)) (lf 12416630936) (lf 2023669) (lf 702645112806801432)) (node (node (lf 101715631349909) (lf 7453232291282698944544) (lf 101715631349909) (lf 101715631349909)) (lf 129207314768067) (lf 3383707) (lf 1144034160575987756)) (node (lf 87046200935750735069642768) (lf 12618104422856248573974) (lf 3547567) (lf 1144034160576233562))) (node (node (node (lf 1155085) (lf 81368558239752) (lf 1155085) (lf 1155085)) (lf 11879702695) (lf 195719848542244) (lf 9060122668)) (node (node (lf 46732801187861) (lf 8191102047635353419796) (lf 46732801187861) (lf 46732801187861)) (lf 35738356211743) (lf 8121147447) (lf 1143997876692058136)) (node (node (lf 981871590655615122) (lf 909828290939273254) (lf 981871590655615122) (lf 981871590655615122)) (lf 5436465227) (lf 3326223) (lf 139646432968756)) (node (lf 2886000675) (lf 1558297154224275482) (lf 3342673) (lf 134703730999304)))) (node (node (node (node (lf 286731) (lf 1103473178505953306) (lf 286731) (lf 286731)) (lf 56628540137507) (lf 53332690034719) (lf 3408231)) (node (node (lf 1302663) (lf 999890383049900040) (lf 1302663) (lf 1302663)) (lf 3691405347) (lf 1062978719843958954) (lf 963870384875814966)) (node (node (lf 47832447000599) (lf 828753600967917590) (lf 47832447000599) (lf 47832447000599)) (lf 5033746499) (lf 69826438225983) (lf 112155286732844)) (node (lf 4228128799) (lf 5704933443) (lf 3277089) (lf 963870381587300406))) (node (node (node (lf 873787397950718084) (lf 1103503965503078436) (lf 873787397950718084) (lf 873787397950718084)) (lf 101166882275492) (lf 122610245099679) (lf 3473785)) (node (node (lf 5436219409) (lf 666609715362562060) (lf 5436219409) (lf 5436219409)) (lf 105015777091751) (lf 139654017663182) (lf 981901276059746388)) (node (node (lf 18143619768329) (lf 8191264178321450680342) (lf 18143619768329) (lf 18143619768329)) (lf 58829979639883) (lf 1148553160883421374) (lf 119852807749676)) (node (lf 14966841503) (lf 186922681647124) (lf 3195187) (lf 8053899328))) (node (node (node (lf 581639) (lf 1103503966308384816) (lf 581639) (lf 581639)) (lf 1433647) (lf 141302345490593) (lf 117656804573195)) (node (node (lf 12013723795) (lf 8191102043237306908684) (lf 12013723795) (lf 12013723795)) (lf 12752142506) (lf 2023651) (lf 83570937135128)) (node (node (lf 828750302635278484) (lf 792721500045443104) (lf 828750302635278484) (lf 828750302635278484)) (lf 1053962173398212802) (lf 3260681) (lf 963870381587218484)) (node (lf 88521223381137) (lf 135804653068439) (lf 3227975) (lf 134700106678280))) (node (node (node (lf 112710479126669) (lf 792716001010696200) (lf 112710479126669) (lf 112710479126669)) (lf 12819226795) (lf 61029808136231) (lf 100064618266676)) (node (node (lf 83418980840616371454885892) (lf 999880487445512212) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11732696719620923834398) (lf 7986667575) (lf 83569729634328)) (node (node (lf 15944730714125) (lf 909818389160575014) (lf 15944730714125) (lf 15944730714125)) (lf 5302214727) (lf 3277077) (lf 112158239719476)) (node (lf 12013838499) (lf 999920078253867162) (lf 3359063) (lf 1103463281961631756)))) (node (node (node (node (lf 548899) (lf 1103473178908606496) (lf 548899) (lf 548899)) (lf 10847144912193109417990) (lf 69825364451415) (lf 3285391)) (node (node (lf 1695903) (lf 122052099489800) (lf 1695903) (lf 1695903)) (lf 12282388643) (lf 62129856929895) (lf 116557292929088)) (node (node (lf 84023517438318590189256710) (lf 8781415873493153955862) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 55531042021443) (lf 141304358953199) (lf 123151745187884)) (node (lf 6375596059) (lf 14430150867) (lf 3211559) (lf 963886874261880896))) (node (node (node (lf 4630585349) (lf 134702523793446) (lf 4630585349) (lf 4630585349)) (lf 11745452195) (lf 8265145767599913156766) (lf 3219847)) (node (node (lf 96767761850508) (lf 8781316788803793485836) (lf 96767761850508) (lf 96767761850508)) (lf 135802505322647) (lf 1144045712696787118) (lf 117656804704342)) (node (node (lf 1261025489527685128) (lf 8191102050933888303130) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 99740291233317385855918090) (lf 3187075) (lf 128649974513708)) (node (lf 53330676293663) (lf 1098999269653364884) (lf 3408183) (lf 1008923970986836054))) (node (node (node (lf 9739988966106397196292) (lf 134703731900490) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7449485359) (lf 7181475939) (lf 954846692946640920)) (node (node (lf 7748434236364146507923) (lf 828744804740546580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 104465551409306) (lf 1859763) (lf 83569729241112)) (node (node (lf 10404368996933625331722) (lf 87966299488288) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 42336231399437) (lf 3195149) (lf 117653516058676)) (node (lf 1008894837821505688) (lf 1761433) (lf 3162443) (lf 134701180551176))) (node (node (node (lf 112159850864772) (lf 1071939182068416520) (lf 112159850864772) (lf 112159850864772)) (lf 16040583343) (lf 61030076604459) (lf 116557292929076)) (node (node (lf 86321931657349) (lf 7453178242589612261398) (lf 86321931657349) (lf 86321931657349)) (lf 12819292319) (lf 139654554370230) (lf 85766202294300)) (node (node (lf 1946329101) (lf 999890383050244134) (lf 1946329101) (lf 1946329101)) (lf 7449862223) (lf 3277079) (lf 116556286296116)) (node (lf 15235113123) (lf 14832853205) (lf 3162463) (lf 1103478675124649996)))) (node (node (node (node (lf 1335429) (lf 1103473179177041956) (lf 1335429) (lf 1335429)) (lf 1368229) (lf 105785658223678075989245982) (lf 3482023)) (node (node (lf 1140957193) (lf 5903624713299868942348) (lf 1140957193) (lf 1140957193)) (lf 3557072917) (lf 62129856897071) (lf 9060515904)) (node (node (lf 6715326495144419672198) (lf 101165136658454) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 56630687883331) (lf 140204310388959) (lf 7516618796)) (node (lf 10805829787) (lf 14698602707) (lf 3326247) (lf 116555749425216))) (node (node (node (lf 4630814725) (lf 1103512761730449446) (lf 4630814725) (lf 4630814725)) (lf 26941055131685) (lf 9371950412022486253726) (lf 3408255)) (node (node (lf 3422724115) (lf 828744804203675660) (lf 3422724115) (lf 3422724115)) (lf 9076626847213796245654) (lf 202317723467824) (lf 139647037456486)) (node (node (lf 10268893333) (lf 6494001599448057430048) (lf 10268893333) (lf 10268893333)) (lf 120410282221763) (lf 3318163) (lf 112158239719468)) (node (lf 53328528744465) (lf 52232641372183) (lf 3277119) (lf 1144031961552978006))) (node (node (node (lf 106507) (lf 666609712007053320) (lf 106507) (lf 106507)) (lf 4228243495) (lf 7181459523) (lf 85770967089180)) (node (node (lf 29139004497941) (lf 720657308803399700) (lf 29139004497941) (lf 29139004497941)) (lf 434221) (lf 2023543) (lf 954846689523925016)) (node (node (lf 120407060603027) (lf 828759099599880230) (lf 120407060603027) (lf 120407060603027)) (lf 129757137707210) (lf 3211535) (lf 6845628468)) (node (lf 1335331) (lf 123159665344664) (lf 3178833) (lf 16443179016))) (node (node (node (lf 385031) (lf 101165807435784) (lf 385031) (lf 385031)) (lf 62126769446929) (lf 131407546245323) (lf 9060515892)) (node (node (lf 7822122132367603810436) (lf 828750302432985110) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 140200551833775) (lf 3080313) (lf 85768752496668)) (node (node (lf 88521223348365) (lf 122052099571782) (lf 88521223348365) (lf 88521223348365)) (lf 62128917192781) (lf 3162395) (lf 1008926169741606964)) (node (lf 55528894275619) (lf 15101304989) (lf 3342687) (lf 134702523645972))))) (node (node (node (node (node (lf 286725) (lf 134702523662358) (lf 286725) (lf 286725)) (lf 11074289796) (lf 53332690034775) (lf 3424613)) (node (node (lf 1302673) (lf 101166210138120) (lf 1302673) (lf 1302673)) (lf 1466419) (lf 129207851638955) (lf 139647037456436)) (node (node (lf 47830433718291) (lf 8781370837496880168982) (lf 47830433718291) (lf 47830433718291)) (lf 1597507) (lf 1941725) (lf 954848890963263516)) (node (lf 1302559) (lf 1728595) (lf 3326235) (lf 139646433263668))) (node (node (node (lf 1335443) (lf 134701180813348) (lf 1335443) (lf 1335443)) (lf 1450149) (lf 140202833862815) (lf 3408249)) (node (node (lf 5435957257) (lf 828743704692031500) (lf 5435957257) (lf 5435957257)) (lf 11437512784544503578646) (lf 110621361574202983892762670) (lf 9060679744)) (node (node (lf 1253401) (lf 82468741365782) (lf 1253401) (lf 1253401)) (lf 98531217821735768159698950) (lf 1153061708850118846) (lf 112155286831148)) (node (lf 14966579355) (lf 1744981) (lf 3178801) (lf 1053962166686400576))) (node (node (node (lf 73735) (lf 134701986119728) (lf 73735) (lf 73735)) (lf 3288703013) (lf 193520556703776) (lf 100064618266635)) (node (node (lf 12013707411) (lf 8781325796003048243212) (lf 12013707411) (lf 12013707411)) (lf 12819259563) (lf 2007267) (lf 83566373732376)) (node (node (lf 10805780629) (lf 747685504442744864) (lf 10805780629) (lf 10805780629)) (lf 981897982156300482) (lf 3178761) (lf 123153356161068)) (node (lf 87046201075363972919820304) (lf 14430134423) (lf 3195205) (lf 1144037459110953056))) (node (node (node (lf 80999653353768227677749252) (lf 693636807732150280) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 12819243183) (lf 195719848296484) (lf 3490021387)) (node (node (lf 46732801122309) (lf 101165002440724) (lf 46732801122309) (lf 46732801122309)) (lf 69823350956087) (lf 8523800679) (lf 954846690597830680)) (node (node (lf 1286173) (lf 101166210482214) (lf 1286173) (lf 1286173)) (lf 5436465223) (lf 3178773) (lf 954875276826345524)) (node (lf 3422871587) (lf 1558295504352788506) (lf 3391829) (lf 16442327048)))) (node (node (node (node (lf 548875) (lf 1103478676064174106) (lf 548875) (lf 548875)) (lf 56628540203047) (lf 69825498701911) (lf 3457383)) (node (node (lf 1433735) (lf 12348604424) (lf 1433735) (lf 1433735)) (lf 3691405331) (lf 15906726093) (lf 981884783385329718)) (node (node (lf 47832446984211) (lf 747680006213517334) (lf 47832446984211) (lf 47832446984211)) (lf 14161633475) (lf 1720444884563640414) (lf 116553870114860)) (node (lf 6375612447) (lf 6107619411) (lf 3178789) (lf 112156897542208))) (node (node (node (lf 872488965) (lf 1103512761596231716) (lf 872488965) (lf 872488965)) (lf 1400875) (lf 140202699612367) (lf 3506553)) (node (node (lf 10805715085) (lf 7453151215494289850380) (lf 10805715085) (lf 10805715085)) (lf 105015777091735) (lf 139654017663150) (lf 116557293076564)) (node (node (lf 18143619751945) (lf 999881586957221910) (lf 18143619751945) (lf 18143619751945)) (lf 58829979607107) (lf 17249067233) (lf 123151745286188)) (node (lf 1318945) (lf 1531270608053633044) (lf 3309875) (lf 116555749556308))) (node (node (node (lf 1237127) (lf 134702926594110) (lf 1237127) (lf 1237127)) (lf 3288719403) (lf 17248821409) (lf 83571943833624)) (node (node (lf 14161207443) (lf 5903633724897170210836) (lf 14161207443) (lf 14161207443)) (lf 12752142490) (lf 2023635) (lf 1143997876691894296)) (node (node (lf 1269787) (lf 8191147090228696973344) (lf 1269787) (lf 1269787)) (lf 1679437) (lf 3293449) (lf 981884780365135924)) (node (lf 123705863938201) (lf 1761493) (lf 3260743) (lf 134700240912392))) (node (node (node (lf 112710479093893) (lf 101165136265224) (lf 112710479093893) (lf 112710479093893)) (lf 16040452267) (lf 13208400242012121219142) (lf 4295393287)) (node (node (lf 83418980840616371656237060) (lf 6125012669280108625942) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 96114251527134608588390430) (lf 17114783959) (lf 83570400722968)) (node (node (lf 18143888187405) (lf 91264834388006) (lf 18143888187405) (lf 18143888187405)) (lf 6375989323) (lf 3162391) (lf 1144026463994478644)) (node (lf 15235063971) (lf 999920078253801626) (lf 3424599) (lf 1103472078054785036)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1103478676466827296) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12282355879) (lf 52232909938719) (lf 3309935)) (node (node (lf 1695919) (lf 1071978764487606280) (lf 1695919) (lf 1695919)) (lf 12282388627) (lf 69826572574827) (lf 117656804573248)) (node (node (lf 84023517546408279781031942) (lf 792716002487304214) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 55531042086981) (lf 141304358887647) (lf 6711312428)) (node (lf 4228112407) (lf 14698586323) (lf 3227943) (lf 981901273039798336))) (node (node (node (lf 2483134469) (lf 1103492970520854566) (lf 2483134469) (lf 2483134469)) (lf 15772016811) (lf 9371954918371161194654) (lf 3416479)) (node (node (lf 1204243) (lf 6051207673089068548108) (lf 1204243) (lf 1204243)) (lf 7010591510958326464662) (lf 62129856716849) (lf 117656804851798)) (node (node (lf 1261025489527668744) (lf 6125057710773940551712) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 99740291233317385788735498) (lf 3195139) (lf 7516717100)) (node (lf 53328528777241) (lf 1761367) (lf 3522871) (lf 1008923972329013334))) (node (node (node (lf 1188959098322862084) (lf 16443179088) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 3154468903) (lf 7181492323) (lf 83571944243224)) (node (node (lf 1220629) (lf 675621312663830548) (lf 1220629) (lf 1220629)) (lf 532533) (lf 1728691) (lf 83570400329752)) (node (node (lf 10404368998033136959498) (lf 999887084515278880) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 44535388872717) (lf 3244301) (lf 119852807749684)) (node (lf 1008894837821505680) (lf 1843413) (lf 3195211) (lf 134701314785288))) (node (node (node (lf 253969) (lf 720660604922314760) (lf 253969) (lf 253969)) (lf 1450033) (lf 1630363545429098570) (lf 117656804573236)) (node (node (lf 117108525703317) (lf 693636811356061718) (lf 117108525703317) (lf 117108525703317)) (lf 17114325175) (lf 25233924214) (lf 954848888547016732)) (node (node (lf 88521223397525) (lf 96762392526896) (lf 88521223397525) (lf 88521223397525)) (lf 14966972619) (lf 3293463) (lf 981902372551442484)) (node (lf 8338730055520019054755) (lf 14832853197) (lf 3244383) (lf 1103472078591655956)))) (node (node (node (node (lf 1597573) (lf 1103475378200330276) (lf 1597573) (lf 1597573)) (lf 12416589991) (lf 123710025195727) (lf 3359091)) (node (node (lf 3288473613) (lf 6051198665889813790732) (lf 3288473613) (lf 3288473613)) (lf 1387137825643986964) (lf 61030076833871) (lf 6845628423)) (node (node (lf 7895918115861830975622) (lf 101165136740374) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 56630687948871) (lf 140204310388927) (lf 8053489708)) (node (lf 10805829783) (lf 14430134467) (lf 3162411) (lf 981902372551442496))) (node (node (node (lf 10000375941) (lf 1103478677137915946) (lf 10000375941) (lf 10000375941)) (lf 3288703019) (lf 1843297) (lf 3441023)) (node (node (lf 1812127763) (lf 675616914483101708) (lf 1812127763) (lf 1812127763)) (lf 9076653869361651826838) (lf 811091) (lf 702645107706527768)) (node (node (lf 101715631349911) (lf 828753601639006240) (lf 101715631349911) (lf 101715631349911)) (lf 129206375243971) (lf 3482023) (lf 963886874261880876)) (node (lf 53330676293657) (lf 65426780905495) (lf 3309887) (lf 1008926170010091610))) (node (node (node (lf 221195) (lf 747678904554258440) (lf 221195) (lf 221195)) (lf 7449468967) (lf 15772442819) (lf 819740903148535836)) (node (node (lf 46731190542357) (lf 720657308937617428) (lf 46731190542357) (lf 46731190542357)) (lf 434205) (lf 8523817079) (lf 963853888912883736)) (node (node (lf 14698127515) (lf 855785095410728998) (lf 14698127515) (lf 14698127515)) (lf 1062970472097464460) (lf 3244303) (lf 128649974513716)) (node (lf 2617548835) (lf 1794139) (lf 3244369) (lf 134702925594632))) (node (node (node (lf 647199) (lf 87965493886984) (lf 647199) (lf 647199)) (lf 11215908654132681342992) (lf 130307900137643) (lf 9060532276)) (node (node (lf 954848893111279762) (lf 720658408315027478) (lf 954848893111279762) (lf 954848893111279762)) (lf 1144019320927797406) (lf 2105589) (lf 85769423585308)) (node (lf 121506840682637) (lf 62128917192721) (lf 3195163) (lf 1144034160575987764)) (node (lf 55528894341157) (lf 14832804045) (lf 3440993) (lf 1103472078725873686))))))
set_option maxRecDepth 524288 in
private def p17526 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7b60f6820693eb00cc02b49ed86120c8a4efc0c3023927462478508939f148c4e4c27505fd18ee4e780548c4706542ea409f814a093c019823d03c208cc31585a2806f094404f80370492188a15fc2bf023d18d609689de857f13cc15c42b7856e134415f463393ea0c8a315c54b00ad188e02e89ec8c3f012c4e4453d809614f230ec0ad145514d602685348c2f029c1c0457786d215da23ac06308e9185612e8a248c1f062c519460b83162872303c18b13a1180e1b38a2280d701740354057808e015a02cc04700b10156023805482a3017c0a8421180960842119c0610465054e02f815282af017c0ab4323809a0c8a033c05d00cd0cce0318332864301341904327809a0c9a192c04d064908560258214822f012408b411580920452089c04902250cc60318330866b018c19a406980ba01a219bc063066d055602f81548bdf18ac2f746018c56181a29cc6230a7115ae311856a8bab18cc50c45338c6614ca2e2c6330ba9170e2e285c28bfb180c30045eb8c0617aa2fdc61d0c1d130e31d84c28bf318ec30545c18b8217f22f2c5c10bc90a462fd82908b8f17ec30b45af8c2a17e22c6c6150b1914ee31a853a8a6f18d429b45ad8c6a171a2c8c6350b21130e30f84c2852316bc148453b8b5a0a4200bc53b002d14e629c80168a6f14dc00b45338a66005a029c0a3008e014a2ebc04b0bad277e05f804913bd283e0c48a40933701044cd421980a2086208ec04f0239048e0278122824b013c0924121809e048208fc04f023d0ed626d83b4827704ec507498180a22602521c52f0a1127a6027819f027e0472029c9e900a5290602f80bb02d2054251fc45f005928f629885088b53094c054830304fd16862d485a09413064c02582a3141128ee22581d4947310e421d839d07e116fe2fd85be946f103c3a145db8b82176a2bec6330af928d602e809f049200dc0334a33817204a40894a31833e02622b0c26f0969084e0258212810715840414a2f8bba0e02516c3d303b115b630a856c945712dc1c14a298606070a513c5c90a8d27ae2bf85ca938f0b0c15c460d8c42183223ac30d08e914f629e80828baf095c4e345cd8b9618d42eb455f810627ac08a455b8106156c2af86330c46151c2e6805500120c8231bc0830ab6157c31986230a8e173431b8320944b064c02f8a2480230a8c0084a25817e0a8c4f2406b805e01aa4f9c365008e27ca511c04706452886041855b0c6617741c14a1f808e002402a45658aca020a4f7c04713dd2876023812d022911d623a83369437152c2ef4a198ab6020a4f7c0830ab618cc2a380569393272410946378012015a310c6370c42130a30dc04713dd016e30d805a942f04b450ac0a31427011c02d49ef8066014a4e8c12d01460944008459b808e00d402a457788820e12008c0470aee17ec2cd82110022001c4e84577808e153c2bb89ee8a7b14f410a45bd8c2a16f24e9c08313a607224ecc0170106276429b45a58bf61692508c04f03560f2408f4a0d8326017c5064a0f818627ea2e9c5c10ba5283617581510b7e17ec2c2455d8aba020a4edc08313b605424f4c9e90385282e2a58556941302fc0894a07871e101c1f24a05880e1f1a118c0610461280e1c589c48a8315042f54a018bfe11124ffc63d0be318dc2f846298c5618a22b1c5630105179e31b85e693fb13a4207851293c702bc4f146398c7618e44de49fb809e06a4157811c8b3f18cc2cf45978c46165a4f4c58b0a97188c2a549e58092020c4f581168aab18d42aa45938b2a18d42d0453d93d2165a29ac5930b3614d429e85470ba227924fcc55f010527964f2805693ef188c2e649f58b3617ec2e849f3861a0c8a4f8c44b03b127be0298005022527b6033827f0aaa16a631a85a893cf279c04145738c4615ca4f5c57313d3188c2af49e78ac2265c08945ab8a7a16aa4f2c0090645278e0be85b68adf18cc2b749e180a6186e041861b0a8d160e30a8582939b27342c949df8322044a4eec6330b2515fe31a857e8b9318cc2e449db8afe276631a855c93af16240e249d58152070c04189d38c3616222bac5750c2a16624e8c11300a6273e2b789cd8c66151a2b4c6350ad1272e29e859a8c2318dc30849c98b36020c29e8562938f079410845a784fe020c2d3861b8c66156a2dbc03f00e114fe29f861a8a23137c28845438a8616da4e2c3ad138717ac27d85418a8218ba2a2c5450c7127060db8444937f01b41b049bd89be144a2d8c6370b6115162a2862509f526ee26f84fa937307b401649b7837e11124dac5e9075913ae27585128b6718ec2d949b3835e26c607b8180935f043415345e98c5617a22bdc5410af517b631d85ec935b0b3c1688299047526ae201806d03a2060a4d4c1f504de08ea4d3c4ed021a0f0a4d2c26b0475268e22185ff8c5218ac2ff49a187120eaa4cfc2cf05a607ac4cec26d0475266e06380fa8b7318cc2dc49998b9e265e30a857483df024401641ed83da07bc26c43fb86f602621afc3fb06bd26560d184348beb18cc2fa41db87f60d820eac1db010e07524c9c0b3050910de0d181d2886710dc04a84329323100c284498f89f211944c6c6270c0b18dc30240d38192034c0c0451189f214444c5c625131318ec31c498789c613ea4c2c4e509f5260e1cc839b005926060f8826b043125fe203838f07c5) (ReplayFast.packedGroup 6 0x17fe22285ff09ed1a8e20787b087ff0ffc3514b5787b203ea5aac0e3140507360e68100969f0bdc5a74b5388060d825a8c45709c22c025a7c4f10a5918a627386290c7d2d3624d8510969706940658164898313041d64b498c4e13f2287c2e3029e0b3a273c4e70936143a5a3c02d05360e8426c4b45881618e2510c0ad144127161c489c4828b0bfc0a282bc9687125c58a4b41892e14424e2c4e3138915162a289fc9317262c4c246298c5226ea300c19d013111963008464967b2cf416f82d70cc12cfe0ce81d6967b197416d86708dcf029c3734a5f8356297a504c193141126961bc89a49613139c5844a1f814e287a55ac04b156915d612e85748c3b0dac30e4a5d816629720abc19502ad2b4626d8ad0956700cc559432586e60c92519c0a114652abe1338aae957b068c55e4a51814229422bbc0ab0aed11d61b6847496730fe459c4b2587ea2c92591c36516452cee0d38abe966b113c57b4139833e04e2275c2e709d5273e0d689ce954b0fe45524a4f8166293a307c0490c1d01ae04e806a9353120c4d4447f88fe0d6c53dcb350a5601d21a5c34b06920c3c53d452b803a007c292c23b012e0d22280c5070a02149429584cf05920fb229ac46d0a692ce60af83ee966f141c0af83ed09ae0b4a59ac089011608ec015834896670dec1378098965f0df4221466b8cd62cba2a0c541130d270e27189c315a92c960af8b248cd70b7416b866a96630a4c15c497f94ea25fa597c66705b219ca2adc55b0006003c54e4b2d8baa003c1904b2b89ae0af2594c37904de1214258453594da14d221cc37b035a148c21c4b278a5e14a2592c39707d92c5626f8b1496470c2c1a88330934b121408241f183e22692590c0cb13f512be247845f067e1222256c4ad012e12ba58fc05f017e06444ec4b1d93ee0c8237dc46d0df52c6e1ff83b4963305e40394b1787160eaa58ac5450a1d05c60b881c4962716541084abf87d205922d2c2310b4a2afa588c199077a04522b5c1df04a215ac2ab859704222c3e15082c48ad7092403340eb81d615ac2c04b0d8546181a585c1df04212c2624d846e960f1a5c582c2d70ced18e631c89ba8e07057c3814ad989e22b62581c1e903ce130a580c4f70986189257fc5cf13ee265c4fc800b0229004612e801095ef02340428af695fb0d042444afb872e10d257cc2d70d052bde0a581d895eb0c341984ab983222ae2579c62f035e17f42224af1811a021409381d915cd2bbe546805494db00540038a6c95cf013c5734aed8a8e17241904a678612299a575c5ad06352b9e46d8ae710c6013c574c12910dd2b9e027887d11b7236c096812f11a9236e46d812b11f92b9609689528d7b1a8417386bc95c70a4c15e4ae187f2057c0c04adf8ca62b7616b864e95b70b5c33f4ad980a2013c17b8ad785260b0256ac0e31501287e2a685cf0ee3287c19045358a6a084a381c293059d1bee12f82128dcf0e0431585de8da7022c04485230969055e1f08156827304e408f43eb87ee0ce41f5431186f2120418883488d831b4c37386c101c61c0a373c0dd01ca1b9a369c6d30df6037c3b84ad389c213da568c39509e61362567c45508c52b361fe8450959700fc03a4477892a115c23b48bf8bda0f0a1aac355118a0d4445f435586a60d544924ac98bd60eaa563c45508c926be1c583ac8a8713b44d742a789ca0a9c27d85430c612b160178055141601aa561c1f303ea1362560c4d903ea0b4a55fc061049e158a55ec44b08752aee02581df0a652ae605f855e820b0d241a683f702092ade031836f0ba92ad612e819b13f12ace0ef8202956300fc5424aaf81662a2a556c0b31557068c04c46398c721892554c38b07c92a9e4c684f8954b0e7453d4aa386a60d444554a2d834228b2550c4bb0a7e18b254fc6270bce0eb254eca65064127fe4ff83e4953702bc4584a99847a08c254bc02f06a601a2192c46d06492a56020810082a3064405f8150952710fc1c04a91891e122a547c0b9017e226a546c5370a912a2e0d080988abf01242af4a898a5e14922d0c24f04fe16841184a87834a032c0924a85816201d2541c45308c92a061c483ac8bd30e242f44641881e27f422285fd0c8117a64fe83ad0bd218fa082c39d07d903fe082801b01fd184e13682fe8c0318043094a7f8bce181423184bf075526d61cb83b48be713cc15d43e780be018c1f3838b136a17ca53ec3f914f7057c1f646a381f20ed2340c68105ae1a8a0f5c1eb047511ee031806108f529e6314861294ef281c53ac5f30c5213ea23dc45508f50f9e1c583e694e7012c2e889f7139627e4006821294e302bc04c4a6f87ee0fc2306c60d08e129b61918a6b944e015a534c0a500ad0bae12983030ac616fc1754a67806a0c8c532ca2700a90fae214839d07d5298e181818d00a529860cb82a30225297e1e4812494bb067c0ec4a3f88c228fa52dc4010a1129662e983209413018412c89da8aeb0a8c50485750421295e0ef861b139b27341084a5586d21752529c04f03520262528c02f06ae01545058068949f067c526c13f03a5292e247848c9493163c1014a31809e28c2523c19302a10fee0d683fa948b0c241904a4186f629021fdc27507f529062918a2294670d5c0344a2b8a8e015a512c3bd022d275e2ea89d6944709d42594a1d804e081a50cc5c70949)) (q (ReplayFast.packedGroup 6 0x14ae24c85130a16141c09cc15f07f22f5c16782d30c2613245c881a107de04e40c1835b1479144e11a852b0b4a144c5b845a58a5608d4296c40916e114ae11a84eb0a0e144e592815f17721032275c235093310242834465837e043447e440982be1022206c42d0c25102616784db072e2c945eb852115810ffe3948725131613aa11ac11b0a0107361fc815f0236135c149829b17ae29f41f88429085a2f040478089143a03d41a4801f177601d451b411b8236119408d82d905ba1d6a08dc715039a2ee40b38b6316da0ffc20484ef046a0b5c396828f02361b245aa84e10e6508d6389871b071608d424c8708846b115427289850c4e188414382cf059a053c117823488130b8c17b801705ae0a3e39a872d0e4611541c581f4802f1c4c38d86670cc61c2c384838b08aa13944c286270c5e18c42f386210bfa170c58b83ad051a0a3c18b8315063214e400b85df0ada03a40df8305088a111c2068409015a0e0c13c89f889332e145c1814f045e08d45a443ff85b20b7438e837f8ebe08fc24a8718865f0b645ec424394ea2aa211fc23f0c3218143088ac7048611e2196c74309f908d62f8861107ca11e420284930a5907ee12785a483eb13945b941cd8e2a07d416b8b6303ea07ec1008b5b175e073416c87130e121c444c2897f080e0ffc313862f0656035c2f885fd179a281c22284031711073616b82df02be2e145d7845505b21c2438889850712189c31284c30bce0a1c1d581cd062e2daa0fdc1f50e722cda0fac1f516c614ac0fd820185ee13c45d182c30a2507ee0fd82dd0e561cd427183ff053a26320fdc70b0cde1d7c3b08baf0eaa1d5c1c4840712fe263427b832d065e090c10081fb048e189c31686250be2184429f85ed07ca11e425e83c309320dfc58f41f596c614ac0af8b8503ea0b7439587350e46138c1c4845516e507d60af8b850ebe2ebc3aa8455071213dc5e5862716d6188414381cc83e30b5c5bc41cd82be0fe42178b8f133e0b4c167899d03e20bec00e81f5039a08d24c6c4f70e87263456343ff89f6189c2f38a81075a0e2c3a1426d8802057c1cb826d07e20ffc5ea49ff810616bc20c451385262dec59844e989d20e3c20a89ff0a252e3e0138ba48eb30b743ac4715971e1c5251bc147030503d61fc815f067a03d45cf4a1d83b22f223bbc04114391cc651b82dd0eed17a63208b8b0bd111963988716847f115425d823f048e119423c4be185ba1d925efc2d70e392f7616b871097b71cdc3b04bd985ba1d5a51bc40b146d26b60c08b99012606844d6447988aa11e2560cac1133904e61fc815f02720fba5ebc3f902be29f41f88b91176d2f5619e8b9e81eb03d4037818495871c842f487108e6f0b7439b426d880610bc4ce82d3059e0074011802704da2b0c17d8099072e0732217c42f06720fba1a1c377086907be1a182d703dd0d0e1a1875a979f149416f4b6f979e2dba5e9c2d70e252dbe5b7875697a314943af4bcf85ae141a5b0cb610ea52f3616b8b6a97970c5c3044bc98302060c5e3c03f020129de2718a76873f0dec21a4313873e0c4a3a1c79f05b21d0a5e2c38f080e269a309c2d30c260b3a5e1c27b09752f0617f89ac977f18b42fd8470972f0b643a54b89829e2e2208dc11b172d2ef616b82dd0e4d268e4d184fa977706040c280af00e92ee62158aa496db1ce45b64b6396c62de25dbc37708752ed65cf82cc846b008c0fb823501312ece33282d90ce12dae5b5870c9763115c24a8478975f1394271874c975b0b64384477f8e220b643aa477b8eee1dfc203877a8eef103c20587768e3b1c745d5c2d90ec12ea65cc82cf034206025d3cb9f059d2e960ad899c97472e140ad8b85172e056408f4ba1811610d25cfc299053600b25cec2f7170313c45c082cc973713ec53dc4e509c61e32168c9ad05a2022453d81d903052e660c08185015e07625cbc29305ee13c45bd82c093530b344d484d8972b2a844dd4b93893612e25c8c093035a26b25c7c2dd05ae1cba5c6c1cd01312e2e06b8b89835e06025c3c14f170b0a4c17b82ce97070a4c17b82cc970307c44e346a388161a8a5bfc2e713f91ede20a840b0f6d2df60df85fe96f707c4166475985b21d62567c06f06c12676169899d059d26f616e87328f6b10543da450f8a1e26f239fc38f0e7d2a9e5538ace96f31d4c16c870e95930b5c16f4609959e2b2430449bf880626fa5bbc2d70e4d1cc616e873096eb0b5c39d47198eba0b6438c473985ae1ce25b6cb6d0e3d1c5638a87588f5b0b5c3d64b7385122c0253fc31714fd1ce616e873896e30b5c5b7c2dd0e592cde16c871e8e2b0b6438a45078eae0b6438945018a020b5c16e873a8a031c8416c87648697141c59b834b06f21402398c2d70e612db616c876296d70b643a84b6982c20bec1f684cf0a5117e62fc862496cf07fc5aec45309c2263a37ac09303a514ae39c82dd0ec5149616b8b5c86870b7439842df8e360b643af41ef85b21c5a0e6c06d030607340c2414585be051416e82d70de9051637982d90df104e6292852b14f607c41a5815f154a060c04b8095068607bc1f68185135a07cc2678101027205125b2c4c90a112d8e16b8b6185ba1ca25afc15f0a1213241f64b5d85ba1cd25adc2d90e350b7e16d82df05c21c2a292c027005214925acc2f709e214a23d8c09505fd) (ReplayFast.packedGroup 6 0x1374048804f086a17a427882c50a8a19b4490810d0c9d1516028804f124225ec4b4889312a60eec09686570a8a19422f4c6a916fa196a2d2c9870c5e17f44e086250bda0e3c53b83c3020e28322c2cb15093619622b5c4850691156e44a846d112d151623581f488fb0244047847d096114b631386250c5e179c2fe89a1088a00d405180550a8e14cc146852b88b6130a292c42f0cee1a1c2078051009e0244046843b12262234327851b825a1112289c4eb0cfd143e2498b1489d711b458a44e98c720a8c2758986896b013c15189208933103c34344978b362232248c68d081e1a4a121c40b048511e60fc8a82889b00cc55d8a2a8863029c0558134885f1a6c16b867a885b2a3402b4429877a04b443243ff82520ffa0c1c3f90305109e04e856a884701244f342eb831a0baa20fc04915fd102623686330df50ffe0c582cc87a304b450f89970c16004c0028a9c869714bc1f9834a873b109c228437f84d22ab21a5c42108a106e60dc8444867b0aec10d82c08233133c26880d481e32e7c01680f102b60e8408c432f825e04a4436432d8afe1522148cb9f0802260c148802c83e31edc0f887c0863300b40ad8ba68233046406a431591b621f45748862861f06b416742fb84c609a424542df834a047a01cc03914650b460d280cb02390b3605c8114857f0c3c1a342b784ea12d2155c3bd15710a5e15f82b6852b10040af839707da184c568843a852303cc0ad80d5030205045d4428f81762822136c0cf09b107fe14a81fe847f0aac26c42018112022c25a41ff852e00b20f8c40f0f65078e026855a8193031c06484d8839b022c04a81d88307057c1f841598112021c17f40f586a21b9a011c02307ae005a011cbcf16c6008c149828716da073407a82d708aa0b6438987090716078a07ac0230996005c1fe818309ae005c0ac80f4839b2d8c011829309960a1c26b8b6d002e0ff40e6815901ea060e24881830a1107360e68bd907160b7422a874b03c7139458041dd85ae1c320e6c28f0e15008e14d802303c62db40ee8ac905b20b5c0e6872083bb07745b0838b17a207c4385873b09be26ec4c6829d153d07c611f8be083c70a6c0118b6d03fe07c4564801705ae0b6422a86630cce1c4c1c5860906320c541e9871109c613dc4c686270bce18841d681e3017a09b20ffcb6d004607fc00b82910e160a3c1e9820085230b741bf41ff8ea61e6c39481ff0659008e5b6815f00460b3c171829105372f7c5ed429185360a44564429b97a20a465a0850083bb1eac3d387a9092e14444dd82e30c4e0774166426d8a6629220e7c38b07121e7a0e6c49716820c045ca4183802e14bc14984d707fa057c53e83f10846107c226834903062f0400f808900e903d6149829b09ae005c1fe815f14fa0fc42118bc1011e03d42258bc882b3108453e4139839e28b208dc2fb02b20b3a015c38b0e7d008e00b852f07fa057c21082cf133a2da459c8b5f05f2008c1a589ab085e026200bc1ef0e2a005c29282df002f04e41e7802b027207345b682930236005c1368b7116ea102c16b828f07fd09b616e8017823600ac09c81cd16da0a4c0b3826d0e42005c387426d805604e40e6811b16da0cbc280840b16862eaa0e6c33d039904e6148802b05262db4136813905a22ebc22a8287065e1dfc1c78b0085a31024389413982720a461368b6d08aa00ac1498b7105ba0a4209cc11b04da2db43bd81390a0109b601581cd09ae057c5eb8a7d07f20fc41ca80f705260e742188b6d09a2132c14382dd05ae1cac33487230d9209b408682d105c60a9a1cec02b09ae2f5c01581cd09ae057c53e83f907e20e5407b843109a2132c5d9826d05a2146c2488508867b0f44200829305360a6426b8b2502be0fc45dc842d135a2f0407c808f011200b40ec833d00ea060a1cac401076900ae0158714846b057c16740c1882a08ba015c02b0a4a0302015c0c100562db411a840b16860b5c39b4235846a0f3c060802b16da0e5422a82dd05222e742804395818200ac5b6845505ba0a445d1850085230a441c781f505ae1c8a148c2d70e5508fe24b823e84870e2c117c6270c4a17c44c4850f07c90776117861108f1030616f80c1079e00ac5b6823509be102c0ee82d90e1e18e417182cf029e090a0eec40b16861d82060c02b16da0e5410082a108aa0f7c3bd850109be1dfc214838f02ce13a44fe814f0c7a18fc4ce86210bde077406083c3052216140a8439580562db41ca839d081110a617182cf081b053c53b440988021c443848407071e261453b86250c5e053c2f685fd134e11144d986c6873b2e5c5d782d90eaa101c1c784f70c4a0f642f689a70da10e5601583df16da046c11a877b02732d0c38e40178e16005c1738708805704e420484f30056136c1ca8ac102be2dc41ca84f309b62b040af85068057102409c8b6f171e057c1ce8aa507f20b3c4ce83f1085a10a4179801d004600ac5c68348881310242068b7116da057c16782e305ba137c16b85450e55102609c8235081212643a282f717022e8a24cc2dd081b126420644eb917e1892206c4eb0a0e142c0af83f9059e0b8c20687110e1e19045c58ac2881b057c16782e307f20b643bf85e90ea504e6289850b0a5604e42068b70827314ac296852b0a26142c09c8b708a57144c285852b0a0e10360af840d1549))) (q (q (ReplayFast.packedGroup 6 0x48c44d88a5076e06540c988b3115228b445689cf01162a6c0ac88b5096e142c212842b03aa059c5d48403068e22bc23485cb0ba227dc2bf85c70bbe0554252832b0c3914960c4818f031a226c45988a905a22a1c09383b710ba22b429289f70a961dc2292c2c91146168c29288a10436087c44f88a503c22a62292ca870592228c45682d110ba0edc0938525139e22d2292c525064a0024532413985a2226c0c381890326048c44e88a90166293c09c8a5c8cf720ac41383570fdd199e3ed83030fbd198e33186670dee038c379466781ba037c38746638d961afc07286c68cc3100c1ae465d813a2b12081c03f0205124e1a884928aeb077c2ba465b82921f7232cc55f083e195e00983208ca71b0c38280e30df9194626a848305a5192607b8bba8c870df4223464187fa290a31fc02f144e15021f9c43b07e60fc231ec9eb02ad18ce31987748c7708241164633862e1db2315c3e91329187e05380a51095186616b86e28c270944109460f84521f72304ca2700b1166e053859a8bdf0b1442845e98e0e038c38045bb804e08622d2c4db14b50dfe1bd837e8b430d0459c430f834e0c3a2c2c191031221a20e3c441038d158602380a5049e020a2adc2d900cd151628281808a6b0dcc29a4541813a015a296c4ad09620dec294440986e6077c18484088a4b07941b98408822b02fc08a4521817e054a28dc18b025a014a289c25313a5143e186836d064510360d58122865f1034197886089df078411e85a089d32e64273c19f03010b7e06582de89bb003c00a861e86eb0dd41b58442894f0dd425344b5868229ba251c3f308420fb2090c0c3024112660d48122892f15044d0449386ca0e0a233cb770e190b9e1738510800b0ddc1a3400180be000400289da876318142f38467053a0ec211bc237002d05fe0bf8508892305ec0b2432d82a60cb402a446986da0c34190446583322892222c4850ac11036097812d11a50a9e4a7894d077a23ea11acb0715be08d406d850b021a0a84217808d010a014402781d9058a119447e886f121a0a240df81b3037a246c3538035054e0974176862b0b7508d606d823515b21a2211ac0db05ae2b6433640db81b610bc028804f021e2c1c4c386251312103434389fd05c608d456b866c846b10342178091011a10ec0878b070d0e11144c3862513122c3c11a4445930e18944c489fd081e2c5413086450c5e17f42f686270bce138c0288045024e0f6433a8389150226842ff844307860f04073818b01560d9c4fc84230a9613a424b440d960e043c048808d0876036c217840d0932124c22281270292052c1618491096a1a4a222c10f160e036c2068499092610bc048808d0876111423482c489270b5c3504469930e18bc2fe86250bda26242718051009e103c4fe8b1505c6124c13084a305820a1c234846d0ab624a41e08197072625f4053851b0c86108a25ac50f00a2013c2078b1509ba244c4a4888d096a239226ec04f08da156c4ab892911da12d6051860f006218ea24cc0db021e2c1c206842f130e18944c48091011a10ec222840f13fa2dfc24c8b0e88d301440278971122611a41dd84c28933138c29086bc881b0244046843b081a126416b8688893310bc4c38625131208d4222c2d70d5108d6028840f046a27f2206c051009e2b8a11ac4b512d1083e16b868481b7036c087c68505ae1a9a06dc0210032043c11a865301b61a5c27983cf058a040457840db821e036c202842f099e101c1078698846b043c06d8405099e083c2178699080e0f5434b410f85ae043a0fec68d07aa1942087c0db080a10bc267810f03fa1a1c2778677080e19e4107ca7d167907f6336842f011e0234042850b081e0b9c17f867707aa076432782c5037e2542087c4f309e2126433b40db885e1374048808d09f618944c48513076e036c278843b021e1a8435484e70d49043e27882d709ba13ec31785fd0372134426786870cba18e41718a7d059e103433c40e781720e4c1e140db885e137427d862f0bfa036c28986250bda18b42fd86270bce08d4073867f021e0f6433a410f8cda19140dc8127008a2a041c4844513420f0c1e081b5038200ec087831f01d2159c33e86830baa114c24e81c3841e11c2073c2d701b7144c26e842f046a1a8406d83d90d29036e324867109f618bc2fe86250bda189c2f38605024e011454083890bfe268406d844301ca039c1e183c103160c2405581c30b161a7429c81fd1505148632486250bda189c2f3812700a201141ec869515020e244d080db07860f0418482a30a5a2232289c235052b0f545834235852a08d42798b06846b0a5411a85210c72021404681d9004200641628ae702020f3c34b82e70d190a5629082350a16021404681d90122013c1db843b052a0b14266c92115ca224a14ac3b7012208d4285808d08760f741508521010a076421784dd099a134427d862f0bfa0a543388525037e144c4ab4295885e13ec31785fd138218e458a82610122142c04682d70cc2169414a86988a4308d42c28656846b08d429084ef160d148626e85e9085d08d611a84f10d520b5c34342358bde0edc042808d03b210bc04882c5046a1aa421d865b037e254a11ac42f010a02340ec8adf058a1344010801915ce03ec23285450a4208d2232c04f0ce2119433645ef876e021404681d9085e) (ReplayFast.packedGroup 6 0x22941908737001e279209fc081114204e444c819905421c9445288a70e6e086c42e889f00660b52040c3f30101046603e889b005204fa040c1391132066445683bd00fa226c03d8029010211b445a8119027f018403188a3115e0de424281630699046609c889900f6066445388ad077a02dc2af89e5024e2c3a040ca7309ba0c9a03ec07d06e622d40aa88a1027222640c8805f115a01ec05b80210c2a09a41f98081013202cc42e889d116204b41b382ab084622cc150832281030dcc45a81391132064402f88ad009201ec1b1837906f6159445788b30ba6020203ec373116a04e444c819100be22b4024807b114a1cdc21d85650ba601f41bc837b115e22cc040c30d077a0c8203ec14f0052006c01083fb115a04e444c87ed0c2a053c08c8373116a22941d282eb02aa228415188a9010222cc1de802101321cdc0c8807b00be012421d85650b8215742bf80b7005201f4285841d07be0f844578485069901f6100848500f9020601080990052006c01386d3027e2e7c5a3808105a510ee09c889902aa228417582a3115222941d28373116a053c45680290036008430a836306e20db404c88b3115e1b4c24283fb973e0b4a175c8a5074a055445088ad02722264010861505d60d8c1b3809915362174303889c85d7229417588a90e6e0dcc45a81391132064402f88ad00f602dc4f283bd079b290445942eb8e6e0dbc17543a58e6e0dcc45a8155114204e444c88ad04ea22a4151833505d50dce1f988ad06e60554450846d027222640c8805f009201ec2b185651396174c1d286fb10ba00540038327021a27821d2c8ad06e604e444c819100f6017c0aa88a108da14f21b7c8ad066b0d9c45842eb915a04e444c805f032202dc03d89e5077a22cc2118127009215742bf8a4702ce0bac51d889c86470a8c4e788a885ff0b2445142d580f62604451806113dd0ade02b80070421098e39288a082af0a8c10841398272055c45a826f04ea032c15b41578272055c45280cb04ce098c15bc0cd05a9055e45681571142217402380cb113604e413888a904d6228c39b8089016e18541b98a0902ce0adc181889d149a229a15bc73709de1b0a0abc7350e6e055c02580cb1136017c03d89f90d2a22b20abc1390112032c44d807b004201dc0ca8193116622a41fd8271116a21744508535115904e60ab88b50042185409c8099074a228403d88ad01360ad629a885c82af032c06780cd0fda0adc0ab865109b1055e0ab8615079a22a415a82fe856f055c09c83cd056e22a20abc0210c2a04e404c809b079a22a41d288a10096032c44d805f019e033403d80b700521fb428f852309b222cc0ca8323115e0dbc0ab4323890210ea09cc3f30271055e041858302ad04e61b183cd115201ec19188a7055e04e2191c363074a228402580cb1136017c03d80830ac627e42c189cb13ee0cd445a88ad08da1a4c1b18322866b02dc1bd8379066910ee1a6834907ee0fb21f9c73b11610f3606582e3019a0b3a1d2c69b0b750e8642e828184420a0219bcaad050101ee013824d00f60cdc10c41178c2a1194089811711660edc21d844b0e66227219bc07b0e4a22941298698866b22cc03ec157115d01ee12680271142095c451823b1142095c451825d11520b24014802100362e7c03d825f116a009c30a87ed090601f4459808107422d1c1e680d48103148c1f983a5087901f645082571146097c45a8485115e11cc12e88a90592226c4588081016e0f840ab85870bb62a8c19a407b9142097c45a8379115e22b4186837b1166008412b88a304ba22a4040807d00f602dc014801b173e0b2444d83e102ae16042c385db066e11cc4cf889f03be14e4019885c820b101430a87ed16420abc4fd889b024602dc06683a1076e0f2c45684d9020a22bc31e8468820b27ec0148615055e048c5908745114a041445a825f043e2282082c379090204123a2c255049e22d44d288a28e8700d4373473f86d609844fc441f883e0c8239dc0a710b9185645688b10c2a22640cf889d01560d9c0d2889b00be061c0aa88a1035222a412e885d13de1ce601a88aa8c2b22c41b381551142061c30a889d01561ce41de88b3035a069c454889b151e0974151805f0e66108a39cc8b10c2a22741b380ab07a2217230ac8b106ce0554450819d0346068442e889b116622a405383bd0c291cde052885c8d331a64454473586e622b2399c12d10b91c9610f88a68e43029c4f7471d8352049238dc1270226062c0a5889c8e270b0c453470b86ca0c2c199470984422292383c22b114d1c1625b8a208e031bdc0e4426d819a09b237bc127025a1bce08e88988dc7093c54c46a1876e0ef435046cb804e09c434c821887e706b4291848507e610f2361c8a70436227a35fc18d04a6175235ec06104b227e2354c143114d0ac645382b111311a9e0d5811e8d4b2a6c42e80330d391a8609288988d3b029c02b469b8562229a34cc2ad114d1a5e344885c8d2b11b41b989f70b2e0c8c349c0150df51a26056825f0a6919f6030805f0bbf228c292c2c9113512962918abc8857284c42e432b8272229a140c8a504aa02b429a88a105020a0e10d88a68503229412a84b7015a227c01980570a9e16ac14082d90505056645081558446229a09fc5230ca20ada09cc1870a4a22744f4813f005202dc06680cb0272)) (q (ReplayFast.packedGroup 6 0x22a40cb8003114a02cc44e812d00f61c24001c011002a2264454819710ba011c003809b000617542a388ab10ba00d40244003802222a400a88990006003405a889f115601242a389dd02ae0a0c4504049800e026c42e80490c2a072402a8a9b02c502d60088015113222a40cb80070136217409c889d1536055445082a3016904e642e805f1136018c457800b0006005444c8197000e026c0248615025a0c0c531861b02ce151c2a68b3b0b7215bc2c688b30c161c0420782ec802300440ac411188960802082c1c91155004600a88991152065c003809b10ba00441508015113222a40cb800701362174096889d153602d64558035039227bc2a3800d13ba084200ac0070136217402380490c2a04441db80150166227405a85c906de041437b813f114e228415788a9115a063412e8b2c820b001c0458089020a04e445081cd04be097445a88a905ee12ca0e6c139114202d44ee81050542175c4518007002a0444279836f0166227404d885d008e295c108889f001a08942ea8b310312149209cc69b020b005413188ad016a17240038015016622744588111076e026c42e804906ce0c9423488b5115e2ca4451825703c6063c09c40b5802a098c2a38007002a02cc44e88b102220edc04d885d079222b44598367031e284c0e6812704ba229c08288a8802b22b408883b7043e151c2e488a504362284128800713ba012445880b506ce0c8400a8211054227a4453421f90ba001c04d873900ad0736003809b10ba011c0e688b08437012430a86a90d3604720e6c63700061a72088c0490c2a0442003c0071159072601a869c82231aa408f41098542012430a812702121bca003c8b103920554450825110ba1cdc30a868902220d9c45a81cd114609bc04c804f1132086c0038063165222ba003c0470baa27e44f786370a8e165c0038a13021a084210dc197043e22a20e6c155114221740e48689116a04440e688a904ea086c10f8a531131087e0cc83cc8437055445081e500c20d9c42e81c904a21cdc02380490c2a17544fc86370a8e165c1db8a130422049c086821a839b055445081e500c20d9c42e81c904a21cdc02380490c2a07342ea89f90c6e151c2cb83b71426084409382a30437047c44c41cd86ce21740e481551142094439b80490c2a065c44c81cd042216744ee854714d2284c0048127023e0edc52c41cd832e22640e481551142094439b82a10655072638388a482c71bdc44e415d84aa27e208cc36713d9044645688a104a2013439d83630092185434b88b506f20dec45788b300c60c3408885630baa27e44e5854713ee0c8435082a1043d04460248615031e066444e88990222217423485d10ba6272c2a88a13056e049c08c413f825a0ac209cca5f11650466150811c822f050c08f811d078e0f2c11f4111809218541db80818282047a03ec18f156d01ee00888a0809322b419a88ad022222d404088b310ba04e444c807b009201f41f981190c6e065c52088a8822322b408b88a107e601ec15a407d87e622b409c8899076e045c4508081116601f444d80b7004204fc0c5819702222274454844b0436217410088b5115e11b4186815d11621a2430188a50b9e2ab44cb81cd0e36229a0aec44b0112025c4ca815d167d04fe09f811902c622d209fc139113204fc086804900f627e42a5842a827f09944548081116604fc0e488b506f6148c25942658272226408b88a1009201ec15181c9116a04644fc854b0b2e087e15b885c8393045c45088ad00f611b429e8163915a045c0b188a0827f045c45088ad027e0184451826f116a058e2368680827f045c45081391132012403d89f90b2e04fc45a826f0bae228a09fc8ad00f611b410a4117810222cc08b826b114609cc45a806100f6099445287370272226402482711152065c2b285db02c617542c485630b7e27e42b98097016e185409f889d06060724305885c8393065c1db8435087a10fc28581c9021a0bba0b1c07d113622b41ef83e908ea22ba09fc11704d6228c030807b04ca229439b81391132012413888a9032e15942ed8273116a025c04088b300fa226c456813f076e112c1008995115e0f7c23a413f822e099445287370272226413888a9032e09ac451806101120204459807b016e18542af812713e1045e09c889900f602dc01383f3022e04fc45a811904320a844f281970d9622a209fc8b110ba0a044564117916222b408b83a11169045e09c8899027e042c086808111660fcc03e889b01a222b4024807b016e0084013861502320dec10c85d5010602642a38997022e148c278833d0576227c10f86a5016904fe42e813911320edc458808111660fcc03d80b7004e058c09f818b032e2274454826901160204459844b004e185410c871303b109a61db88ad043622d4010833684370dec252420186ee18aa0b1c081116601f444d80290c2a018c00188af00aa0ddc1f483470aa210d41a785e5152504fe21182a10431020609f81630542009c04088a104e208620b1c13f027222640cc88ad077a01f444d807b016e0fcc4f2806105fd04fe1f988a902c622b405b8139113204fc2328573010222840cc83bd00fa226c068804900f6009c4f286bd114609ac08c8219116a0aec2f984f10a1a1aea0b1c13f115a02dc09c889908ca15e42e98081114206641de807b043e) (ReplayFast.packedGroup 6 0x234089808501b6043c27084fb0c5e15ec09a8131006211b423581c103ae076422586250c4e2cf40278045001624bc4928371061208ac48c825114d202942a385c9079a291447b83b902f22c0c31088c5017a0174299400b811a044c04280db021e103c27084fb0c5e15ec09a8131006211b423581c103ae076421f844b166a18942f6862d0a7e2cf40b3804f0032029c1b3869d0dce151c2a48551069e167c2e485550ad217941c282d900ce0b540bf826b16720bfc073872103ce11a4186800b00f1079e0278045125a0f3447a40e780c6017c47a40798062043c20784fb0c4e179c3128b3d02ce011403c853303ce0b5c07684c307522682005c0310016039c06c8721082e1ab20bfc091004a0d240bf8473046505fe027817f1012231c1e5891482ff013c23e8b291176200c0bf41d782260244047804f004a241c48288ff06ce0c2412f83b707ba10fc373834f06a2240c259834b068d070608984228373040457041b585b22aca0acc2350227036c1618112829b138424a82b082270534212840f02261a0c13d86648227103c10780db02260a5459e83db029610bc1c484ed02ce049c20789870c4e18b4312862f0c62179c29f85ed0bfa170c54083ab036a08ac0ac83c1056a110c07381c106ce075c0dc8ada83af2be420741b98076103c16b80450c8a03a42b382d50ba906d617281b5060905660278405054e11041f9891880ef01dc02a411387b6191c09380db081e0114217815903ae0edc1ec81490d221a2c4c384e3071207f431386250c5e179c2f685fd134200ec16d83fb07820f0c0dc844301ce06d418481130ae215e42b485370ba603a4145852b02310b6e21784070d1e0b6c570865e85b70b6c20741fd83ae2a042f5862f130e1a420ebc12703f9056657b80db82b2075c06d865507ae056406d81d70caa0f3c11a81d781b6053620783d9083d036e087842502b2193c06d83db085d036e21281590c9e053421f83d515b2036a0a6c14d084a056433b83d50c9d053621f83a7009e0edc4c383890c4e179c1d680d703ae06bc0a683dc83af0e244c386270bce0eb44d0803b01ae18bc2fe83b7087e10941d38159011a021402783fb088e0bb42cd854907ba15a40a681d702ce294407480b9017622f40bc88f087f70fec2ff42ed809e21bc1de888e82b3103c0468085009e008400c812708560e9c080831515e2074c22583d302b21a1435b80e311aa239c1de88ea82b3013c00c812700420e9c08083d3062a112c0ac82d7009e0144336867705da261c56c829314fa1a1c060867882b3013c00c812700420e9c080815907a6014402284e5130a189c312862f0bce15ec16b86450cee0e24086891d10de243446a84311606038406c89a1061210b2215c40f083e049c211442585ae103a211c3cf07ae08d220fc2d70ce910762298bbe881f19a416e8670881b125425c42cb859613621fdc4e309ca1a321e3c35300d50e3e3bd83c70ef9003e32c800f083d01f6220807c86ab0e3c3cb426b86aa09ac461835712550dae1b584b7070908ce0f2825704650fce4bc83bd12ed0f8e2c288770316219a1e8c3790ad50f3602f8622879711fc0bf407d86ca02ac03e8a2e878f1e0420a8778874b1ed43e343a195a629e45d8438386d61c121bfc52706fe14a2127c031014604bc02a406180c2093c4fc4373948a00d4304436f86561734234434d86fa12f206fc30904bd03761a685e901be03743ba434d8dd61b1407286d884b3097412c895a8687033438e433d871e10541e0433783e21f120abc25d02ad0cd6030856086570db457a432986a21c2a193c367148902060cf8080864b00bc2a0432386f2111211fc17d047d0bfe0578b1882ab0fa40aa42f7808226e208ac19102290bbe137848503d50bb62678b2a85d70f8c194866085ab09e424e84ba839b04340e642b795e613da15aca01130d0ac655084f8852f037c4e2411d852e0472156c93f121a04b444342ab891e2642151c36707050a0e1e482de85030d9c1e8427383160712138c3c9081909ae1aa892284d3022437a42658ca6099406f80e50da9099637480dd0ee5098e12e872084bf1a741b38aec847f02bc10fc03f00e5086e0f887c88403123c57e41e386fa12e20f0c31708c5073627e81310af618ba0cdc4250a5e2d620cbc029003e03ea0b1c7490e8e0df439e415d86ee2aaa0acc91f11d204ac4484155834e0d0a09fc4cf09ae0aea09cc293020903061c780c0820b29f40828182821311540fa4105861e2eda05ac3690336175203dc275151501a60628490809302a40ae401586d202841a983e102a6161c2c185db0ab20cc40048068802302ac52a4007895a12cc1bc848c80070564453800304a208ac452400386de001c45080030022049c45382ad05890046008807b0a8e167c00a88990322226c0018007114219f402488a50592228c361805b83c21b8a008c0030cfa0042003c0151132001c42e805b025a227454d80b50a8e041205ac00310ba005444c805b000e026c02389dd0cfa175408481910bae177a02dc05b114a000c00a8899000e217433e8011032206640c5889b1166227454d807b0a8e27744568689116a273c15085d705fd01ee003809b08550046008800680b7000c33e8049802a226400380b3113a062c008c09b10ba011c02d4003802a2264003809b10ba)))) (q (q (q (ReplayFast.packedGroup 6 0x270c3dc420b862e125a0ebc6a303ad080e0b0820307de135c187420382c20fc20ffc017028903f606186a68193032407e41fd89f6189c2f385b109820a7a0f3c2d70e3107864de875c83af0e943df41c185e60bd404c41bb89be102c4d141b981860af20dac08b012a074a004c009166505fe004860082bb002417b415980120dfa09bc00902b901ee004807a826700245da413180120c62078c00901e104a60048290822700240ff410f80122e7a085c0091559041e0048aae81db0024538409980120262016c0090059039e0af8b8481c3101c15a40db8556008a05ec2af0931029625f81e0812329fc5a4408f86f628e2046c4d9010b002451f407988422a22028c03501462bba027c0c3023d0116136811e804300d406f401986120c6a00ac89308822242006c3f513690026207811300122b72005c495178500260878b3d001600241e983d7002a189c2f38045035e04a400686ab135e1acc0898021003206e2006c00b008a04b4094800907ae0034087811300420064086804f0d5e1a2c080886508522b6427586b0809f043c00483d3002a189c2f3800b008a04a45404045881e00241eb841f081e043c006800907a6005431286270c62170c027800b021a271407080e30712041c27180450cfe1914028830504a22c0c10885950a6e14ec22c862080a3043c006800907a60054312804f001604344e280e30c8a19fc0708389020e042c27185ed008a0b8c12e80510cf22c0c0ab85950b3214dc2de831d067a0bc2028c11301b60b143818b3c809f103c00483d3160900964ee854714d1005627d898709c21ad2004c159002a103c21781bf011a044c04281d910fe0054207842f037e0234089808503b2002c0958425004a163c2c885c90a9225541e783b70226008434e80090066013c46f8a951275013e1b38320804b10bc0468113010a076420781bf002a0f3c005812b0042009449c8a9511b9009600681b5081d0056207842f037e0234089808503b2002c0108019002a220409588df046a0f3c0804015881e043c06d84fd0c5e17f42bd8625085e06fc0468113010a0764006800b167a059c00a8883026e035c05c803b004a0c9c2e585cf0b22265c02783a9136e038c23284e504522c0c16c820310f1013e2b4840f05ae03b2012c091011a0edc1de83dd110a2bec1ca4015822608d401a8309081e043c27e862f0bfa10bc0df83b704be111a006c113081e02340428051001a10bc0ec81bf128621ec4a38941006a0c2412f83b704690036028800b001a04b4089802107ae04a4052885e801b002c0068b3d07fa0f5c21f810f0226103c0288021002a01e405e812b004a251c46c8949102a029c54a84490a1224dc019869d0a8e15442e485e5070a023c4a284690216013a047c08f010a014423e894b050a12dc49e404f80c6143c4f784e104f212741584025887e059c0488051004a112c4ba88e502ee05f449a88cd032202fc01783250dce151c1a783530afa013c4b940bd80a221ec225888c80f3002c00683d707a610fc0878199077a1ad435584e109f6189c2f3807901c619da03cc9af083217dc4fb8a4506420e341d74015887e059c0488051004a25bc44489430256112c471897102ee05f40cc8933119602fc0178325002a1b9c2a3896d069e15f4027c34707be054a006c051001a0d9c1b4888912e204b42258942801b0144445896f025a0dc44a3844b12e9002e028804f001621ac20780790019029600c8100801b043c207800d09c213ec317857b0c5a14fc028804f001621ac4878b3d02ce044c0468085008a006447c813103b2112c018843f1222244c34e80a706ce151c2a485510dce15542f2834f070a0b6403382d511720f3417f88ee801b0144027800b10d6243c089808d010a011434080a5001a23e4313862f03b2112c2f3857b07a60f5c488891302621ad435780a706ce0ee401880d914da10b418483aa814b0144027800b10d6103c03cc113004200640df812f085e23441eb8100801b043c089808d010a013c0108019130e1ad41e783d30d5e0764080867f01c6233a005c00b15b6103a005c40f021e2cf406d8091011e013c27084fb0c5e15ec00581af037e10bc0068873026611b406b887504560cbc25983030a5e21c45208acc801b103c00581bf085e0f5c1e981b1037606bc087812f001a029421783d707a6043c03c8371063e13ac35c834b0d6501e6089804f0042006403c40a589c213ec31285ed14061aac18f8413078901e608088d6801b10bc1eb840f167a059c08980210032003403c80a50202000a052c0570a9215542ad40798226013c0108033005e000c54a88b6801b10bc1eb810f081e138427d86270bce003401a82d7076619d2006c42f07ae01e423683d3021e103c27084fb0c4a17b402b85470a9215444ee85f50b22179405289ef001a192c32683e704220e24173841b0785029621783d701b6043c20784e109f618b429f8113009e0084128820b05ae0b6416a8203070a242c54a822511a501e659e8113011e0214027802111ae2a540bd890911e600cc02f89ef04a20a1448b400b821e103c27084fb0c5e15ec316853f167a059c089808d010a013c0228019026204d4018800b12020764225843f124e24a405383690d3a1b9c2a385490aa20d3c2aa85e5070a0b6403382d511820f3417f88f28017) (ReplayFast.packedGroup 6 0x221c02380b312ba0da41088249048225644ad82ef03d625ac2398255096e09b430e84111432178a108c0870112022c4b38441127e03b44648887011f023c035420792ce110449f80b312ba021c044808b01da23244438369061a0d4c10383c70aae154c4fb85c508d2101c198420792ce0d4c0448249048225644ad81eb08e60ccc10885d881eb25a407a88c9005f221c017896706d21b9c0f3c96706ae258207ac96312d2079c4b2888712ce25a44b08369006a03d20f3c0af127e063c058895d009a259c1b4809b040e151c2a8854b0b92179403081e707020a544ad8307069e0f444b541e792ce02c44ae829512d60da404d8381069e0c44057893f031e221c0458087106a0c841db83bd121a2ca40f3895b0a160cd42d7841b07be0afc1a384d9005213c40924207910e081c4b342118a960c92103c1c912c1080e24286d28403059c0b58931018a2afa0fec13d009d03f609382ad025e0f2407e88e083f70f24486417f927e221c156812f13be238206ac1b504d205fc51880d483eb1eb43c441db8146275a002c3e90009075e270841d15a5000e001805480c70134031836d13f1073e1288b0a827304e40eb87ba83070434153400987f20d040c185a10406134c00441c386ca0d4430b41b98ade17241de83710cae2c420cbc03500aa166c05189468273075c0e74113832e03ec08981b8804f009c00d82068263258c1b8896881f303e41ca40f381f20032078c3970271034e1218506812f286c509408588062b3a021c04301e20b1421f800b028a100c1a78085089e112c4e8885710b20da42f787430fb9021602183d303f613d4079800b028a07d4078848f0806070c27f81db00de04c4087809709b2034c04241c38086051400582c5087e123c201834f02ce11442848271038507ee02183d3001603c40a282c5087e123c201834f02ce08cc09181c30c810026247835f0912292c03680088387215c40c8853100e02ac1b3818b070217842c681c5025a1f72079c043001605140fa848f09aa11840ed866100de121c016815b05a503c61ed8042810b02141088a230261036e19f802c811f282c1924043811e136c07882c50016051420184fd0c4e18144e8853103c211e406d80f90085036e24785a501b6134c1cd83990422146409840db891e26fc2d284db163603cc04281fb042212ac28c851513520a6410c822c811f002c0a280db00e301c404740db81e213f431385f10bce002c247814508061c540118b6309ca07f4283838b135e0bac5a980d70816101c03785010efe036c11b810f02622ea4164851902b6070a0fec2dd04be0b5c0fe80e30d9103c6078800b028a0804047c18309a6023a100c0f107aa1c54280829b03c21cc431440f187b2002c0a280f100e3123c201807116ca060a078c0f116ba0782078c14509fa189c2f886250016123c38a802316c60784272825f08a6141c4df838b05d6130c5a98407050e01bc3bf811b046e083c0788461040101c60af807084bf13f431385e705ae0b7414e89af0e59036e24780db0996131c08d89bf041e080211bc33f08be0c4a108c4af152208e401641838682060a100c48f1522122411b8210811f100c1a082010b42057c101808e8267030c5e44131826604c209dc13b16420602099c239026508d62e384a6846714bc1ce4051808e014209cc0e70271061e0c38434814b181418b80a4825308e40944231810e2e82112c4f105822844294421b8bae164c119421186760262107c4ab09520262038c34107ee12d41f784d30a2e080200ec01d00e108360d482ce83f70bec14241f5891e0cfc33041f182be0fe41d1834507e1025e04b87b083cf022404584b2839f28143e141cd83e2086c19b84070f79070e042848a800700c40178002836317e427c40a5814a0ec20a6c37d03c6190c59784bd06ea09540c789d4826b073c0f3400b80160f6c0ff410d85b20b5c3634023804608d43a5400b844a002c5e7410985ae1d32005c00b0422008e16b8bac8017002c10882d70efd002e10882a90712008c086800b0daa0424376400b930a18b429f8457001607d4363410d8de21b5c1448b5080470aa4108825f05ae0a5c09a810d0dfa008c3c141358dfe008c107410d821a2614317857b0c5a14fc2fd84e508ae070c14f800b074212540a6840d08e209f4025820d03f608c40d885a3039a04d42a580310d390aa612f8b62842329ec27b86270bce097c108878b0db61e3456a874a84ef0b74395421382462a1c09084e6842329ec12f82c509ee18b42fd86270c2208443ca87a30dbe1d543d287a114fe115c24a847716aa0dbc237421189ee18b42fd86270c22189415482110556263422a8aa708f607e401e8213092a053423882770c750aae3cc89c30eb50846108879c85531b74368838905122d4437042a78da20b7436442138eba1b8434f8212853f115c24f831f08dd070e22b84a103850a56056836a838f02ac0e3428181460a02133c26713250a46159834284c700cc131428b808e10b213dc02f084d09b612a838284d702a435f4011831e00420e3c18f038d097e1eb81fe846b0b7439142138512084c0fa404380de010a109c3930425079e1aa879483c3079c0f0420f841e1e12112c3d303fd084e2d9810d0a860aa40ef825d0426165429b845d0722130a108c76113861e92107c7af0dde)) (q (ReplayFast.packedGroup 6 0x55409b8931049a017c0c889f8805b006447080b7017200b202ac961002601fc2a3805480ff0edc4b085c9064e258a001c09300ca221c04e8887076e258400c88e10026258c00185470b9215bc522807f02620b340fd409380322384049893102da01aa049c08b121a04444b4801911c202e44b0801312ce258c1b3808f96220ef42bc85d31489022e06580808113043c1694087817605a40758a0e80d7259c4b0801314a2221a034c0a91451018e1f0815280c3006447080130356068c0d3890d127e24c40b4827280a7166c50d81c2803300641eb805307b603fa029c019087e004c0b38053119205f40bd893f126206244b089670156071402ec58b0a9601562cd888680a725840b38013110e29444b3404986f60262022c0ab0026025a00cc963003204f44868147127e259c44383670156004c0178961006a166c1848a670a8e15242a5856f02e62324022893102f616da022c28107760efc0c580470156017c05f86350a6e0a3422d86210c1a16d439f82a48033259c02288870092004c4b0859b0a9a163449f80ab0032059c52888c902f624c40c481c5088225a402a83dc8093006407f404592ce258444381d50026059c0be8a511191010618680630a1e0cac199824d093a0f7c239896b087214b200cc967074e2584020834f110e004c01a859b0a9216b400c8962808325844b383a70026258c1848045110e00d4020859a808b2584017835715962322020caeb0a91004e4b38041002624fc093802f008a074c009893f033e24340208127110e04ac47083d701fd01160208013127e049c0ea40418082004c49f8127005e05f44708887025624340cf81d912c20104009893f02f224c40be88e1110e112c4b48195087e04ac486819f006202ec02f89630612029c1b3805713de1b9c1458551049a0d4453685e501da25941c28379093a25aa020c9611192221c1ab81c90a92155401c82e100d500b6040890c8027221c00981af055a00b410681af01fa04c44b1812f11c20ab406180a3024e047c1db8961006a29ac522402d835e03f4098801312d2063c09788e1055a030c0518047024e00bc0d282d105be04741db8041119201740168167036e2d2c16483df0382256c4ff841904b616bc4b585e106f2259c4b28353070101060bd806903820fac10f402d92c60b7c1db8961148a172c2aa803912cd004e1498013119206bc07e812f11c20ab40938121076e258c0988961061218fc190401389aa13440d780fd12d2063c09788e1055a030c0518047024e20d401f80530352069449882930242004c1e780c8802704c44b183b700be257c049803f02ce004c0f9802d060e0c844fb89f904a6257455882370475004e4b1895b14121af40098b1c805f021c07a84d1009224fc01788c9110e01140b38041024e04bc0bf88e1007e044a020c02f1192221c058895d008225a4024893f12ce026c030808912b50186023818f06d201842a58a14811300bc4648887008e02c44ae804112d2012449f818f12ce11041b480f509aa134426b809b106a0b2c163893112be017c1818512808b221c02480450b16152c044819712c1022607a8049010e014e093829302fd011601788c9008a02c44ae804112d2012449f818f12ce110407a809b010e071c0e28303024e257c159817e8093021c044808b01da2324017c04112d2258c0f5802e808b259c0208969015e24fc220809b121a0ab4139858b0a960802020c0f512ce026c1038041127e05744b08887008a065c01a85470a9215342be85550b1a034449880490072014c0e288c9087e02c4118895d07be0c0c0a9895f017e042a024c08f1192010449f80d1126205a4470803f01ea031c0248b57020503464b08041008a221c0cb85470b8a012407a8967010e03440b28b3b0421023e4b08041008a221c0cb85470b8a012449f80f512ce021c0b5808f12622594068816507be2c8a024c16712c2259c443804514a20124464415d831a062c4af810b85222432047c16f03cd0116020820701ea13542688087106a049c02282ac8083258404580890216257404380ed1192221c07a84d109ae259c41a8357040624c40478a510cba05b412488e112b201040f6408f810e022404580ed1192221c085895d040e03d426a84d109ae20d40938045121a04ac22588e10462031c047824912b205744cd81f1002d023e4b38357011d080e0438089011603b4464896706ae042c4ae8887040e080c03585530b8a112c118815504230f7c108420381ea135426884d7106a0904101421196462592103c3b7004325844b388870042258a101c2cb12b5080650a888680ab01544b141e78402238207ac203119203d4443820703ce022c044893f0216257419285490aaa092c03541e78406079c46442079192221c4b381af01fa25840b9c17314a1080e07a80af01fa01244b04055876e0f24140890c809302bc49f80b112ba221c4b3896306ce013404d808b011200d402a85470aa2152c2e285e5009212dc4b58a410962257c239818d0d7a0ca44ad848512c901264b385c9064e0edc057893f016225741b3804d0136124c1c28965087e0554498805f031209ac024806112be25ac101895a81fb24fc07e888681eb03d44b181eb810e0224045896712d2110449f80ed1192079c1038965010e02240458967088224fc07688c900ba) (ReplayFast.packedGroup 6 0x514000801d005700240f7400181ce2dbc0368b85029e00042478293023613f43138075080a2d3c0158b52800300745b181ef0002024423340758be20f941c58b6280db07fc00ec3d3003a2d8c0f780550416010c5de8074805701b4107401d83362e142978b59080a007427e86270be2053c015814f09fa189c2f8801d05b204d41f28b6e80572dbc01583e480eb07bc5b5820b0efd01563bf82d704ed008624d8453054213f4002862900422d74288862d039e17ec29f859716122e4c1b380ad00bd00ee0c682530076163402a40738e2e1c3c388820b0e19017602e8b1280a319ac02840718cd6098a008c66b002101be33580b480d719ac4ec40698cd61132030c66b1575017e3358ab480bb19ac29b40558cd6020a011c66b0ba9006633585a6802b00541228249107d005640f8241104100363bb8a948017032c0d28849022d002600a80090032010c000872704161ca2004c015001a2e6c000872f0c4a17b40a2840100320054005800100121c8c3968a7701c22f140a781af13621b2200cc00d002a00043954015801a00640848019028a002c00a80090e2a0f6401182d70e9d008e07082d7037e003a00cc7150046261c31285ed028a002c00a8001001200645e28bd2804700340008bdc802b0b5c021805c801b0034000804308cd003604883cf16c5002607981f102be04a40444001800201542804001828a00241e780550012005c006840105ba0e3c31c82e30002005416784d7052603e402186490589005600482dd0e2a015400b800d029e1dfc53b85068003002416e871500aa005c006838f0c720b8c21983a705c2000414982cf002a03dc093889311d60b7426f803101de15b42a682b7049e254a00ac401001e0b7c09f83b502ee1332000c05505ba002400b800d071e10cc38a840109be0b84000800f042624842ff812d002900361cb81f1020a03e40874001874e049c07b800d09be13e431785fd0e2a0e3c2198639162a23ac130877f0046141c15a82e9037629dc1ba80ab0002021a004c05f05b2015416e871505c21be43b28753137607fc02e80090526034a02fc04305ba01765b1809116d5015616e81450eb213f431785fd0c5a14fc28582e105b207fc339866f08e601545b5829b03c60534597834d0c8609541ba81b3037a091c2b18b5d046901560218b83170a08e40ad8403091e19841b0806f01b5014e3fe85088093068c024404d820e0562022c17701fd010651680bc807f0a74007403b831a01a2017c0a1152d00b60c88520801300240384025806600940e7402189362e5200ec01d0695007e366871f01c61d0200ec01d003e108459384cf094606741ed815f03a5007600e801f83a2051200ec1a10842007400f807a803b068417c8079099e128c04c83db0039007e1bc8b3907b6074a00ec15f0369006e30c800e80330f640c14013807e03140bd80fa801f0434368400589c206c423840038042000c1db8005127e003c00c802f0102050406780cd01a9000e1db8005127e003c0cf800312ca0064470801302ce221c0188141005a022c498801b089625a44b3819507c2029c196401b800a24fc01781d8801f00644708887121a02e4001896512c60db4002893f00262584047800f12d20edc2258967000a24fc0d1800312ca0db4009859b014e151c2a88a670b8a17941948b23092612541ef839f12d5003e01d8a450b9e174c4cb855100ee0b32002c9610006259400289670882004c007400592d2258c00189650032238400d8005076e0f24234801f1219006e4b0800312ca004c21f8967001f014c443400592c2000c4b28963061a0db4009896701560d44443859b14ce151c2a8854b0b9217142f28b2306660a8c1ef8495086625ac28e851706f6061c020400380322384001893f000a23240b7806a800b258c001893f12ce02ac00c88e1009a0d9c007893100be062400280830b06283a002c005008a006c017824d013206b44af826104b225ac242801d0475001600c8003001e00141ac8180801f011400d800512ce0d9c001893f01560d6c1ac8013005e20d40d38099049a14242248155076e0f24486818b001d0116002896706ce000c49f80ab069e25a42208381008a221a00dc00512ce0d9c001893f01560d3c00c88e100260ddc19c896900aa063c22081c50702059c0b485dd126206e45a5890c800b000c49f896100322384009802f12ce02ac002809506c60ddc1bc896312d201544b5818f088207140b3816900e624c4443801b0b36299c02281650a8e15dc1ef85f50936106a002c967000624fc4b0801911c2017400283b70792258c4868367148a007e4cc83fe800b258c443896712c20174001893f00322384009859b0a8e15f4002843f02aa283c49840058026259c4b0859b0a9a16341b3804d00ba000c49f80ab0032238401780610132093403f8931000a007c03a407f80be06240b481da80bb000c49f896701560064470801312d2063c220817100ab2584009805c8007259c4b1801312c2221c2cd85510bca151c2e4854b014e011c02a8003119200bc08c807f121a02040a0808b033e048c00d893100be024c0ca819312d2257c1bb813705fa2af2049c367005e27e4126809906f225ac24e8255054625741a78a8480ff0d9c02a802d00262584443859b0a8e15bc2a580a7008e00bc58889690896))) (q (q (ReplayFast.packedGroup 6 0x2c3c01240038536007400c861f000e001426284cb09b608b40168857000612dc128885b0066151c2b780110046216452082b9001a141427f850300a609c4013402386d2008a013c003098a132c26d8807057a02e40958a610036213c00081a1139100460198547000a001c00c829b003a08b442b84b710b6000c1288047098a132c40c801110b2009c520884f0572297c58688068067006442b81c910a1008e023850509fe136c28183cd004620440cc8045100e014c16f8031076e01d2016c01d0c3e049c509854f0b5607e400e861f005a000c128827f03c20b743b18b5d0eb500b62a389dd03f209e442b8003005a07d410a861305ae13940f4898f0f0500b625b84db16da00045ae82d7060214443c3402989b600c401987f9001a2072005c4db0fe2002c3fc401985361f8400380050fae094402587e7015a007428284db0a0612dc3f580290fca0d741b283510032049c01687cd006e1f4c03e87e914821f7c333803b16c203943a840378032052c3ee402d8cb600663f387e100521f941a8830b06ca140c282835d000e12dc3f580050fae094402580ad003a1f74114803d0faa00dc3e6802d0fa601f43f48a410fbe199c0c687910f1e1e4c3a88b67003100de0ef804b09b60a743b38769001e18cc3b580d900020174035876f05d22d32016c7d50fce1f843f283510a0614141ae8007000a1f5c26d80ff047e059c3e5824903ba00da014c7e3005a140c282802906c2001c3f384b70fd62ca43ec860f0faa08f41bc80050fae012c05684db06ce00e405789e300f61f343ef866302ce05e414787d080731f8418487e706ce00b4281850500520d8400384b70fd62ca43ec860f0faa08f42638005099607dc00e803d045a1f5c0f28251009602b426d80390f9a2f1c00980b701860f8c035403986f2131426584db0a06035c00f8663000202142a28a23095a036c06582c1058900b6307803d003a001411687d7000e1f9c25b87eb16521f640f287e104a2012c05681490296050c3f187cd0fa61f3c1b3830901720132014c029000e1f9c25b87eb16521f6430787d5047a0074002822d0fae094402580ad09b60f541ed814b02861f8c0b187d30f9e0d9c03982d703160062014c0070fce12dc3f58b290fb2183c3ea823d003a001411683790fae132c27f82c50542086c2398349095a12c401482750449002e0be80fe800f007442587db0c3e001c2a485550a8e0014419800b028a059c4218149005a2084019801d09b6211c424803906121fd403080b7178d00b600e82291085002e00e884b0fb60014419861f009e002c0a2801d0fea059c5288846801700743fd884b0fb60014419861f0016051400e884b0fb60014419861f009e007442181670062001c2a485690286201405c80e90296022440b400b809e051400e87fb000e15342c685470afa15bc2a5800b100a00b408a83ff101e05e440b402d803a059c26d801b0002003c1db83dd087e09cc40b82d702f2112c372880f109a1054016400b803a210c0058167003a210c3fd857d101e151405d80af0082291c422404f800e15242aa854b0a8e011c00e8505024e210c02787fb025e04ac40b8805001601640578041108a0974037884d086e112c27440598a0a06140a2400b803a131c590800b050621141b3805f1099013e093801d09b603fc0b3804f0fea00e4423404f824e136c07f801d178e05f40618817025a2012003c01d09b627d402b8a13104200c4093800d0ff50016002822310ad0016111821d003a013c30f80051302210c411884113ea151c2cf805a800b082400e82171086208c5b6824713ea15242c885470b920a6c26d80010066007442184c70a0612dc42d80070646215442989f3000a075c22d820480a3007400a87f50fde08f43f9404f84461f7201ec0350fc200f43ea404d831601aa01ac0350066209a00ec22704420134115804f024e01dc1ed8059003a014440c80030fba208c427885310ae06341b3807080a301dc40c80030fba208c428885310ae077c184840906ce0dcc028885b016e273c0928859077a201a00ec1270a0a131426584ff0a060a844e382bd1032000c3ee882310a2214c0fe80a303be0074184805304ae014442080bb0592204202cc4c5099601e44e3812700b206ac0d38003104620444278575100d01660418858809f0134093822b0442089c3ee80031046077c01980590a8e2774133884f02ae0504403404d809e02cc03b822b0442089c02687dd0006208c0ec8033089601d4429885710a221641de80a70612201c03480b70101013e027822b044e1f7441180330fba20640b380770a0a13fc281808b00a601fc03688070112003a045c81902ce01dc28280d7025e060400782df100e022616b851a809f136c07f850509fe140c027800f011208ac029408989b60b74331404f89b603fc03b8089009e0f72044c22b0629013e28284ff08a201dc0d5822b009d01fe28284db05be04ca027c8190a0a13fc28187dd00da04bc0278052809b01dc28284c5099613fc26480950342068c0cf819d009a0aec42c83ed028a072c03f40878022151a041c4c5099613fc2028529059e058403fc1cd001204e203cc1ad1032216442b84410e2901b6036880680ef089c11583b710461f74019807590a6215c06f885080db1f740968818803b077c4e689f48003) (ReplayFast.packedGroup 4 0x2db2002c00305360064003800500160044114800d103620ac097803e801b007430f803100ae153c2d5800f102a0034409400f896e04bc26d801b0002003c16e85a90a221b3a008c0030452002c001829b003a006430f8007000a136c0088029103a1fe402b80ff0a8e15240b3857d0aaa28d43f88bc70026030c40681511001004626d801101fe00343fb401184a2004425b84c50996136c281800d102620bc3fb8015058a2094160830301862f1c08080850cf607843c78b5d0f25005640980470a0a04ec52087ff105a021c50b4011802220e2005c007000a002c41c8003003208a4008c00d1055002e003829b096e000c00c8005045200d4005883d001a20ba005c01d0c3e015c2a485550a8e15f426d8011103a005400587f9146a059c07f4015903a136c00a8167146a1fc40578179101a02ec0118831013e08f4239801f000212b2011c26f1652012441b883b032a018a00ac4db0d8203740eb82648023007430f80570a8e011c26d82510022005400687ef0fee008c36080dd16ba0992011c0af13ba05e44058023103e09bc5948049105220b40ca8ab680472c3c2eb401580ae15242aa800d0fee05d40328067005e008c028401180ae15242aa801d09b603fc0b3801104f6019c00a802f00472ca4414401189b603fc0be87ef001b)) (q (ReplayFast.packedGroup 2 0x10c0018b63000a29fc5b5400580062d8c0528004800f000c0008501053600840f0400387ae0f3c004814500aa000c0788b6e80071c540048003170e29da001c50107ae05140048715002e13f41498b4508160304171822f00aa0b3c1c384f302b603e40014005977a2daa001c08d000a0f6c00182c30056) (ReplayFast.packedGroup 0 0x16da07bc00180010a02137c27c80070c4e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17526 : (runProg 6 (evenMask 217) (s17526,get4 s17526 0) p17526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h84 h86 h90 h93 h96 h100 h108 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s17526 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6182,(R u1 Z3 1),(R u1 Z3 1)⟩,Z883,(R u126 Z2393 126),Z3762⟩,⟨⟨(R u7 Z316 7),(R (R Z6786 u68 68) u99 99),(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1205 u20 20),Z2757,(R (R Z4295 u90 90) u115 115)⟩,⟨⟨(R Z490 u90 90),(R Z7195 u99 99),(R Z490 u90 90),(R Z490 u90 90)⟩,(R u30 Z1608 30),(R u126 Z3201 126),(R (R Z4950 u90 90) u124 124)⟩,⟨(R Z701 u94 94),(R Z2052 u36 36),Z3445,(R Z5402 u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z6358,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u116 (R u84 Z1003 84) 116),Z2430,Z3835⟩,⟨⟨(R u7 Z338 7),Z6888,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1341,Z2838,(R (R Z4450 u96 96) u115 115)⟩,⟨⟨Z543,(R Z7254 u28 28),Z543,Z543⟩,(R Z1787 u36 36),Z3256,(R (R Z5207 u86 86) u90 90)⟩,⟨(R u71 Z739 71),(R u121 Z2125 121),Z3519,(R (R Z5619 u96 96) u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6454 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1079,Z2463,Z3885⟩,⟨⟨(R u1 Z404 1),(R Z6910 u99 99),(R u1 Z404 1),(R u1 Z404 1)⟩,Z1393,(R u57 Z2947 57),(R Z4745 u114 114)⟩,⟨⟨(R u108 Z579 108),(R Z7415 u98 98),(R u108 Z579 108),(R u108 Z579 108)⟩,Z1905,Z3337,(R (R Z5275 u86 86) u124 124)⟩,⟨Z778,(R Z2210 u44 44),Z3613,(R Z5821 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6737 u68 68),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u7 Z1149 7),(R u121 Z2551 121),(R Z4070 u96 96)⟩,⟨⟨Z455,(R Z7097 u28 28),Z455,Z455⟩,(R u62 (R u30 Z1520 30) 62),(R u57 Z3020 57),(R (R Z4833 u96 96) u115 115)⟩,⟨⟨(R u93 Z641 93),(R (R Z7589 u28 28) u98 98),(R u93 Z641 93),(R u93 Z641 93)⟩,(R (R Z1976 u98 98) u104 104),Z3386,(R (R (R Z5349 u90 90) u96 96) u120 120)⟩,⟨(R u1 Z817 1),Z2310,Z3692,(R (R Z5998 u68 68) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z6230,(R u1 Z7 1),(R u1 Z7 1)⟩,Z917,Z2403,Z3782⟩,⟨⟨(R u71 Z321 71),(R (R Z6811 u68 68) u99 99),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1239 57),(R Z2766 u125 125),(R Z4318 u96 96)⟩,⟨⟨Z499,(R Z7208 u99 99),Z499,Z499⟩,(R u1 Z1663 1),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R (R Z5193 u86 86) u90 90)⟩,⟨(R u7 Z707 7),(R u57 Z2086 57),Z3469,(R (R (R Z5410 u90 90) u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6378,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u116 (R u84 Z1011 84) 116),Z2438,Z3860⟩,⟨⟨(R u7 Z342 7),Z6892,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1365 u28 28),Z2865,(R Z4466 u96 96)⟩,⟨⟨Z547,(R Z7275 u99 99),Z547,Z547⟩,Z1871,(R Z3260 u125 125),(R (R Z5237 u86 86) u96 96)⟩,⟨(R u71 Z748 71),Z2145,Z3546,(R (R Z5629 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6506 u99 99),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1088,(R u108 Z2486 108),(R Z3923 u96 96)⟩,⟨⟨(R u65 Z422 65),(R Z6961 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u93 Z1487 93),(R u121 Z2952 121),(R (R Z4771 u86 86) u96 96)⟩,⟨⟨(R u108 Z588 108),Z7420,(R u108 Z588 108),(R u108 Z588 108)⟩,(R Z1920 u69 69),Z3352,(R (R (R Z5310 u86 86) u120 120) u124 124)⟩,⟨Z783,(R u108 Z2222 108),Z3642,(R Z5852 u124 124)⟩⟩,⟨⟨⟨Z269,(R Z6749 u68 68),Z269,Z269⟩,(R u71 Z1165 71),Z2625,(R (R Z4202 u86 86) u96 96)⟩,⟨⟨Z461,(R (R Z7132 u28 28) u104 104),Z461,Z461⟩,Z1572,(R u57 Z3030 57),(R Z4863 u115 115)⟩,⟨⟨Z653,(R Z7594 u28 28),Z653,Z653⟩,(R u7 Z1986 7),Z3413,(R (R Z5367 u90 90) u114 114)⟩,⟨(R u1 Z827 1),Z2336,Z3710,(R Z6018 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z6254 u28 28),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z938 u20 20),Z2411,Z3803⟩,⟨⟨(R u71 Z329 71),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u71 Z329 71),(R u71 Z329 71)⟩,(R Z1256 u29 29),(R (R (R Z2821 u86 86) u114 114) u120 120),(R Z4362 u124 124)⟩,⟨⟨Z512,(R Z7222 u104 104),Z512,Z512⟩,(R u65 Z1704 65),(R (R Z3233 u61 61) u64 64),(R (R Z5199 u86 86) u90 90)⟩,⟨(R u7 Z716 7),(R u57 Z2097 57),Z3489,(R (R Z5603 u96 96) u115 115)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6402,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1044 u29 29),Z2443,Z3864⟩,⟨⟨(R u71 Z363 71),(R Z6896 u104 104),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1375,(R (R Z2874 u115 115) u120 120),Z4586⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z7322 u28 28),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1893,(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z5241 u86 86) u96 96) u114 114)⟩,⟨Z764,(R (R Z2161 u46 46) u58 58),Z3564,(R Z5790 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z6538 u28 28) u98 98),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1135 7),(R Z2504 u104 104),Z3990⟩,⟨⟨(R u65 Z430 65),Z7040,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),(R u121 Z2957 121),(R (R Z4786 u90 90) u96 96)⟩,⟨⟨(R Z620 u29 29),(R Z7444 u28 28),(R Z620 u29 29),(R Z620 u29 29)⟩,Z1925,Z3359,(R (R Z5341 u90 90) u96 96)⟩,⟨Z799,(R u108 Z2272 108),Z3649,(R Z5966 u68 68)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u86 86),(R Z6755 u68 68),(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,(R u71 Z1172 71),(R Z2635 u52 52),(R (R Z4262 u90 90) u96 96)⟩,⟨⟨Z467,(R Z7178 u28 28),Z467,Z467⟩,(R Z1579 u29 29),(R u121 Z3057 121),(R (R Z4895 u115 115) u120 120)⟩,⟨⟨(R u30 Z664 30),(R Z7615 u99 99),(R u30 Z664 30),(R u30 Z664 30)⟩,(R u7 Z1995 7),Z3424,(R (R Z5376 u90 90) u114 114)⟩,⟨(R u65 Z849 65),(R Z2346 u125 125),Z3735,Z6050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6310 u28 28),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z969 u115 115),Z2423,Z3827⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z6884,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u121 (R u93 Z1279 93) 121),Z2829,(R Z4438 u96 96)⟩,⟨⟨Z523,(R Z7243 u104 104),Z523,Z523⟩,Z1732,Z3246,(R (R (R Z5203 u86 86) u90 90) u115 115)⟩,⟨(R u7 Z723 7),(R u121 Z2117 121),Z3503,(R (R Z5611 u96 96) u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6430 u104 104),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u93 Z1067 93),Z2451,Z3880⟩,⟨⟨(R u1 Z389 1),Z6904,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1389,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4618⟩,⟨⟨Z573,(R Z7403 u98 98),Z573,Z573⟩,Z1899,Z3321,(R (R (R Z5245 u86 86) u96 96) u124 124)⟩,⟨Z774,Z2200,Z3606,(R (R Z5804 u114 114) u120 120)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z6558 u28 28),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,(R u7 Z1143 7),(R u57 Z2521 57),(R Z4038 u120 120)⟩,⟨⟨Z444,Z7069,Z444,Z444⟩,(R u62 (R u30 Z1515 30) 62),(R (R u121 Z2964 121) u125 125),(R (R Z4797 u90 90) u124 124)⟩,⟨⟨(R u93 Z628 93),(R Z7491 u28 28),(R u93 Z628 93),(R u93 Z628 93)⟩,Z1959,Z3376,(R (R Z5345 u90 90) u96 96)⟩,⟨(R Z809 u96 96),(R u108 (R u100 Z2283 100) 108),Z3665,(R Z5982 u68 68)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z6779 u68 68),(R u7 Z308 7),(R u7 Z308 7)⟩,Z1191,(R (R Z2741 u54 54) u61 61),(R Z4282 u90 90)⟩,⟨⟨Z484,Z7189,Z484,Z484⟩,(R u93 Z1594 93),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4939 u90 90) u96 96)⟩,⟨⟨Z680,(R Z7724 u104 104),Z680,Z680⟩,(R u71 Z2019 71),Z3430,(R Z5383 u90 90)⟩,⟨Z864,(R u126 Z2384 126),Z3754,Z6118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6186,(R u1 Z4 1),(R u1 Z4 1)⟩,(R Z885 u20 20),(R u126 Z2394 126),Z3763⟩,⟨⟨(R u7 Z317 7),(R (R Z6788 u68 68) u104 104),(R u7 Z317 7),(R u7 Z317 7)⟩,(R Z1207 u20 20),Z2758,(R (R Z4302 u90 90) u120 120)⟩,⟨⟨(R Z491 u90 90),Z7196,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1614,(R u126 Z3204 126),(R Z5015 u114 114)⟩,⟨(R Z702 u94 94),(R Z2053 u36 36),Z3446,(R (R (R Z5403 u90 90) u114 114) u115 115)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z6362 u28 28),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u116 (R u84 Z1005 84) 116),Z2431,Z3854⟩,⟨⟨(R u7 Z339 7),Z6889,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1358,Z2842,(R (R Z4451 u96 96) u115 115)⟩,⟨⟨Z544,(R Z7266 u98 98),Z544,Z544⟩,(R Z1788 u36 36),Z3257,(R (R Z5209 u86 86) u96 96)⟩,⟨(R u71 Z740 71),(R u121 Z2126 121),Z3521,(R (R Z5620 u96 96) u115 115)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R Z6494 u28 28),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,(R u30 Z1081 30),(R (R (R Z2475 u44 44) u46 46) u64 64),Z3895⟩,⟨⟨(R u65 Z415 65),Z6911,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u84 Z1428 84),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4746 u115 115)⟩,⟨⟨(R u108 Z582 108),(R Z7416 u99 99),(R u108 Z582 108),(R u108 Z582 108)⟩,Z1908,Z3339,(R Z5277 u86 86)⟩,⟨Z779,(R Z2212 u44 44),Z3619,(R Z5827 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z6738 u28 28) u68 68),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u71 Z1158 71),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z4189 u86 86) u90 90)⟩,⟨⟨Z456,(R Z7100 u99 99),Z456,Z456⟩,Z1553,(R u57 Z3021 57),(R (R Z4836 u96 96) u124 124)⟩,⟨⟨(R u93 Z644 93),(R (R Z7590 u28 28) u99 99),(R u93 Z644 93),(R u93 Z644 93)⟩,Z1977,Z3388,(R (R (R Z5350 u90 90) u96 96) u124 124)⟩,⟨(R u1 Z819 1),(R (R Z2316 u46 46) u61 61),Z3694,(R (R Z6002 u68 68) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z6238,(R u1 Z12 1),(R u1 Z12 1)⟩,Z930,Z2404,Z3784⟩,⟨⟨(R u71 Z322 71),(R (R Z6813 u68 68) u104 104),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u57 Z1244 57),(R Z2767 u125 125),Z4330⟩,⟨⟨Z500,(R Z7210 u104 104),Z500,Z500⟩,(R u1 Z1666 1),Z3211,(R (R (R Z5195 u86 86) u90 90) u96 96)⟩,⟨(R u7 Z710 7),(R u57 Z2089 57),Z3471,(R Z5433 u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6382 u104 104),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u116 (R u84 Z1014 84) 116),Z2439,Z3861⟩,⟨⟨(R u7 Z343 7),(R Z6893 u98 98),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1370,Z2866,Z4554⟩,⟨⟨Z548,(R Z7278 u104 104),Z548,Z548⟩,Z1879,(R Z3261 u125 125),(R (R Z5238 u86 86) u96 96)⟩,⟨(R u71 Z749 71),(R (R (R Z2157 u44 44) u46 46) u58 58),Z3550,(R Z5631 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6514 u104 104),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u30 Z1090 30),(R u108 Z2487 108),Z3935⟩,⟨⟨(R u65 Z424 65),(R Z6964 u99 99),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u93 Z1490 93),(R u121 Z2953 121),(R Z4774 u86 86)⟩,⟨⟨(R u108 Z591 108),Z7422,(R u108 Z591 108),(R u108 Z591 108)⟩,(R Z1921 u69 69),Z3353,(R (R Z5314 u90 90) u96 96)⟩,⟨Z788,(R u108 Z2225 108),Z3644,(R Z5954 u68 68)⟩⟩,⟨⟨⟨Z270,(R Z6751 u68 68),Z270,Z270⟩,(R u71 Z1167 71),Z2629,(R (R Z4203 u86 86) u96 96)⟩,⟨⟨Z462,(R Z7134 u28 28),Z462,Z462⟩,(R Z1574 u29 29),(R u57 Z3031 57),(R Z4866 u124 124)⟩,⟨⟨Z654,(R Z7596 u28 28),Z654,Z654⟩,(R u7 Z1987 7),Z3415,(R (R Z5368 u90 90) u115 115)⟩,⟨(R u65 Z843 65),(R Z2342 u125 125),Z3713,(R Z6026 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6294,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z940 u20 20),Z2412,Z3805⟩,⟨⟨(R u71 Z330 71),(R (R Z6845 u28 28) u68 68),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 (R u93 Z1274 93) 121),Z2825,Z4366⟩,⟨⟨Z514,Z7224,Z514,Z514⟩,(R (R Z1706 u98 98) u99 99),(R (R Z3234 u61 61) u64 64),(R (R Z5200 u86 86) u90 90)⟩,⟨(R u7 Z719 7),(R u57 Z2099 57),Z3498,(R (R Z5606 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6406,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1046,Z2448,Z3866⟩,⟨⟨(R u71 Z368 71),Z6898,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1379,(R (R Z2876 u115 115) u120 120),Z4590⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z7325 u99 99),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1894,Z3317,(R (R (R Z5242 u86 86) u96 96) u115 115)⟩,⟨Z765,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3572,(R Z5794 u124 124)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z6542 u28 28) u99 99),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u7 Z1137 7),(R u57 Z2509 57),(R Z3998 u96 96)⟩,⟨⟨(R u65 Z431 65),Z7042,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R (R u93 Z1498 93) u94 94) u125 125),(R u121 Z2961 121),(R (R Z4793 u90 90) u114 114)⟩,⟨⟨Z621,(R Z7450 u28 28),Z621,Z621⟩,Z1928,Z3372,(R (R Z5342 u90 90) u96 96)⟩,⟨(R Z805 u96 96),(R u108 (R u100 Z2273 100) 108),Z3651,(R Z5970 u68 68)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z6757 u68 68) u99 99),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1174 71),Z2719,(R (R Z4263 u90 90) u96 96)⟩,⟨⟨Z473,(R Z7181 u99 99),Z473,Z473⟩,(R u93 Z1590 93),(R u121 Z3060 121),(R (R Z4921 u86 86) u90 90)⟩,⟨⟨(R u30 Z666 30),Z7620,(R u30 Z666 30),(R u30 Z666 30)⟩,(R u7 Z1996 7),Z3425,(R (R Z5377 u90 90) u115 115)⟩,⟨(R u65 Z854 65),(R u126 Z2377 126),Z3737,Z6054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6330 u104 104),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z998 84),Z2425,Z3829⟩,⟨⟨Z334,Z6885,Z334,Z334⟩,(R u121 (R u93 Z1280 93) 121),Z2830,(R Z4442 u96 96)⟩,⟨⟨Z529,(R (R Z7249 u28 28) u98 98),Z529,Z529⟩,(R Z1734 u36 36),Z3247,(R (R Z5204 u86 86) u90 90)⟩,⟨(R u7 Z725 7),(R u121 Z2119 121),Z3505,(R Z5613 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6438,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1072 u69 69) u86 86),Z2452,Z3881⟩,⟨⟨(R u1 Z392 1),Z6905,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1390,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4619⟩,⟨⟨Z575,(R Z7404 u99 99),Z575,Z575⟩,Z1900,Z3323,(R (R Z5246 u86 86) u96 96)⟩,⟨Z775,Z2204,Z3609,(R Z5806 u114 114)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z6566 u28 28),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,(R u7 Z1145 7),(R u57 Z2522 57),Z4046⟩,⟨⟨Z450,(R Z7072 u28 28),Z450,Z450⟩,(R u62 (R u30 Z1516 30) 62),(R u126 (R u121 Z2997 121) 126),(R Z4800 u96 96)⟩,⟨⟨(R u93 Z631 93),(R Z7568 u28 28),(R u93 Z631 93),(R u93 Z631 93)⟩,Z1960,Z3382,(R (R (R Z5346 u90 90) u96 96) u114 114)⟩,⟨(R Z810 u96 96),(R u108 (R u100 Z2286 100) 108),Z3670,(R Z5986 u68 68)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z6780 u68 68),(R u7 Z309 7),(R u7 Z309 7)⟩,Z1197,(R (R Z2744 u54 54) u61 61),(R Z4286 u90 90)⟩,⟨⟨(R Z487 u90 90),Z7191,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u93 Z1595 93),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4946 u90 90) u114 114)⟩,⟨⟨Z683,(R (R Z7751 u28 28) u99 99),Z683,Z683⟩,(R u71 Z2023 71),Z3437,(R Z5389 u90 90)⟩,⟨Z871,(R u126 Z2388 126),Z3756,Z6126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6190,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z887 u20 20),Z2401,Z3776⟩,⟨⟨(R u71 Z319 71),(R Z6790 u68 68),(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R (R Z1232 u86 86) u96 96) u120 120),Z2761,(R (R Z4306 u90 90) u124 124)⟩,⟨⟨(R Z492 u90 90),(R Z7197 u104 104),(R Z492 u90 90),(R Z492 u90 90)⟩,(R (R Z1631 u28 28) u64 64),(R u126 Z3205 126),(R Z5016 u115 115)⟩,⟨(R Z703 u94 94),(R Z2055 u36 36),Z3447,(R (R (R Z5405 u90 90) u114 114) u120 120)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z6366,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u84 Z1007 84),Z2433,Z3858⟩,⟨⟨(R u7 Z340 7),Z6890,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1363 u28 28),Z2849,(R (R Z4458 u96 96) u120 120)⟩,⟨⟨Z545,(R (R Z7267 u98 98) u104 104),Z545,Z545⟩,(R Z1790 u36 36),(R Z3258 u125 125),(R Z5212 u86 86)⟩,⟨(R u71 Z742 71),(R u121 Z2128 121),Z3524,(R (R Z5622 u96 96) u120 120)⟩⟩,⟨⟨⟨Z88,Z6498,Z88,Z88⟩,Z1082,(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z3911 u90 90)⟩,⟨⟨(R u65 Z418 65),(R Z6912 u104 104),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R Z1443 u90 90) u96 96) u124 124),(R u121 Z2949 121),(R Z4749 u124 124)⟩,⟨⟨Z584,Z7417,Z584,Z584⟩,Z1914,Z3341,(R Z5291 u86 86)⟩,⟨Z780,(R Z2214 u44 44),Z3620,(R Z5837 u124 124)⟩⟩,⟨⟨⟨Z247,(R (R Z6741 u68 68) u99 99),Z247,Z247⟩,(R u71 Z1161 71),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z4190 u86 86) u90 90)⟩,⟨⟨Z459,Z7104,Z459,Z459⟩,Z1559,(R u57 Z3022 57),(R Z4837 u96 96)⟩,⟨⟨(R Z647 u69 69),(R Z7591 u28 28),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u7 Z1981 7),Z3390,(R (R Z5351 u90 90) u96 96)⟩,⟨(R u1 Z823 1),(R (R Z2318 u46 46) u61 61),Z3696,(R Z6006 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z6242,(R u1 Z13 1),(R u1 Z13 1)⟩,Z932,Z2405,Z3786⟩,⟨⟨(R u71 Z327 71),(R Z6815 u68 68),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1250 57),(R Z2770 u125 125),Z4334⟩,⟨⟨Z503,(R Z7217 u28 28),Z503,Z503⟩,(R u1 Z1672 1),Z3231,(R (R Z5197 u86 86) u90 90)⟩,⟨(R u7 Z713 7),(R u57 Z2091 57),Z3472,(R Z5434 u96 96)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z6390,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 (R Z1017 u68 68) 84),Z2440,Z3862⟩,⟨⟨(R u7 Z344 7),(R Z6894 u99 99),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1372,(R (R Z2872 u115 115) u120 120),Z4558⟩,⟨⟨Z551,Z7280,Z551,Z551⟩,Z1885,(R Z3263 u125 125),(R (R Z5239 u86 86) u96 96)⟩,⟨(R u71 Z751 71),(R (R (R Z2159 u44 44) u46 46) u58 58),Z3555,(R (R (R Z5645 u96 96) u115 115) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6522,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1129,Z2490,Z3939⟩,⟨⟨(R u65 Z427 65),Z6968,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R (R u93 Z1495 93) u94 94) u125 125),(R u121 Z2955 121),(R (R Z4782 u86 86) u124 124)⟩,⟨⟨(R Z593 u68 68),(R Z7437 u99 99),(R Z593 u68 68),(R Z593 u68 68)⟩,(R Z1923 u69 69),Z3355,(R Z5318 u90 90)⟩,⟨Z795,Z2234,Z3645,(R Z5958 u68 68)⟩⟩,⟨⟨⟨Z288,(R Z6753 u68 68),Z288,Z288⟩,(R u71 Z1169 71),Z2632,(R Z4254 u90 90)⟩,⟨⟨Z465,(R Z7155 u99 99),Z465,Z465⟩,(R Z1577 u29 29),(R u57 Z3034 57),(R (R Z4889 u114 114) u115 115)⟩,⟨⟨Z657,(R Z7612 u99 99),Z657,Z657⟩,(R u7 Z1990 7),Z3417,(R (R Z5371 u90 90) u124 124)⟩,⟨(R u65 Z845 65),(R Z2344 u125 125),Z3716,Z6030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6298,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z942 u20 20),Z2413,Z3823⟩,⟨⟨(R u71 Z331 71),(R (R Z6866 u68 68) u99 99),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 Z1276 121),Z2826,(R Z4430 u96 96)⟩,⟨⟨Z515,Z7237,Z515,Z515⟩,Z1720,Z3242,(R (R Z5201 u86 86) u90 90)⟩,⟨(R u7 Z720 7),(R u121 Z2112 121),Z3500,(R Z5608 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6410 u28 28),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u93 Z1060 93),Z2449,Z3868⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z6900,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,Z1386,(R Z2877 u115 115),(R Z4602 u115 115)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z7329,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1895,Z3318,(R (R Z5243 u86 86) u96 96)⟩,⟨Z768,(R Z2187 u98 98),Z3574,(R Z5796 u114 114)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z6546 u28 28),(R Z163 u36 36),(R Z163 u36 36)⟩,(R u7 Z1139 7),(R u57 Z2512 57),Z4010⟩,⟨⟨Z436,(R Z7043 u28 28),Z436,Z436⟩,(R (R u93 Z1499 93) u125 125),(R u121 Z2962 121),(R (R Z4794 u90 90) u115 115)⟩,⟨⟨(R Z624 u29 29),(R (R Z7463 u98 98) u104 104),(R Z624 u29 29),(R Z624 u29 29)⟩,Z1931,Z3373,(R (R Z5343 u90 90) u96 96)⟩,⟨(R Z807 u96 96),(R u108 (R u100 Z2277 100) 108),Z3661,(R Z5974 u68 68)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u86 86),(R Z6763 u68 68),(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,(R u71 Z1175 71),Z2735,(R Z4274 u90 90)⟩,⟨⟨Z477,Z7182,Z477,Z477⟩,(R u93 Z1591 93),(R (R Z3069 u115 115) u124 124),(R (R Z4924 u86 86) u96 96)⟩,⟨⟨(R u30 Z669 30),(R Z7624 u104 104),(R u30 Z669 30),(R u30 Z669 30)⟩,(R u7 Z1997 7),Z3427,(R (R Z5380 u90 90) u124 124)⟩,⟨(R u65 Z856 65),(R u126 Z2380 126),Z3750,Z6058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6350,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u116 (R u84 Z1000 84) 116),Z2427,Z3830⟩,⟨⟨(R u7 Z335 7),Z6886,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u30 Z1305 30),Z2832,(R (R Z4446 u96 96) u114 114)⟩,⟨⟨Z540,(R (R Z7250 u28 28) u99 99),Z540,Z540⟩,Z1779,Z3254,(R (R (R Z5205 u86 86) u90 90) u120 120)⟩,⟨(R u71 Z733 71),(R u121 Z2121 121),Z3506,(R (R Z5614 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6446,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1077,Z2453,Z3882⟩,⟨⟨(R u1 Z395 1),(R Z6907 u28 28),(R u1 Z395 1),(R u1 Z395 1)⟩,Z1391,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4706 u115 115)⟩,⟨⟨(R u108 Z576 108),Z7412,(R u108 Z576 108),(R u108 Z576 108)⟩,Z1902,Z3326,(R (R Z5266 u86 86) u124 124)⟩,⟨Z776,Z2207,Z3610,(R Z5816 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6713 u68 68),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u7 Z1146 7),(R u57 Z2524 57),(R Z4058 u90 90)⟩,⟨⟨Z452,(R Z7074 u98 98),Z452,Z452⟩,(R u62 (R u30 Z1518 30) 62),Z3018,(R Z4828 u96 96)⟩,⟨⟨Z632,(R Z7578 u28 28),Z632,Z632⟩,(R (R Z1971 u98 98) u104 104),Z3384,(R (R (R Z5347 u90 90) u96 96) u115 115)⟩,⟨Z811,(R (R u108 Z2291 108) u124 124),Z3689,(R (R Z5990 u28 28) u68 68)⟩⟩,⟨⟨⟨(R u7 Z312 7),(R (R Z6783 u28 28) u68 68),(R u7 Z312 7),(R u7 Z312 7)⟩,Z1202,Z2748,(R (R Z4290 u90 90) u114 114)⟩,⟨⟨Z488,(R Z7192 u28 28),Z488,Z488⟩,Z1597,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z4947 u90 90) u115 115)⟩,⟨⟨Z689,(R (R Z7824 u99 99) u104 104),Z689,Z689⟩,Z2044,Z3441,(R Z5390 u90 90)⟩,⟨Z873,(R u126 Z2390 126),Z3757,(R Z6130 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6194 u28 28),(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R (R Z915 u86 86) u90 90) u114 114),Z2402,Z3778⟩,⟨⟨(R u71 Z320 71),(R (R Z6808 u28 28) u68 68),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1235,Z2764,(R Z4310 u90 90)⟩,⟨⟨Z497,Z7201,Z497,Z497⟩,Z1659,(R u126 Z3207 126),(R Z5019 u124 124)⟩,⟨Z705,Z2083,Z3449,(R (R Z5407 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6370 u98 98),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u116 (R u84 Z1009 84) 116),Z2437,Z3859⟩,⟨⟨(R u7 Z341 7),(R Z6891 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1364 u28 28),Z2851,(R (R Z4462 u96 96) u124 124)⟩,⟨⟨Z546,(R (R Z7273 u99 99) u104 104),Z546,Z546⟩,Z1791,(R Z3259 u125 125),(R (R Z5236 u86 86) u96 96)⟩,⟨(R u71 Z746 71),Z2136,Z3545,(R Z5628 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z6502 u98 98),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u30 Z1087 30),(R (R (R Z2480 u44 44) u46 46) u64 64),Z3915⟩,⟨⟨(R u65 Z421 65),Z6916,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u93 Z1484 93),(R u121 Z2951 121),(R (R Z4768 u86 86) u90 90)⟩,⟨⟨(R u108 Z585 108),(R Z7418 u104 104),(R u108 Z585 108),(R u108 Z585 108)⟩,(R Z1919 u69 69),Z3351,(R (R Z5296 u86 86) u124 124)⟩,⟨Z782,(R u108 Z2219 108),Z3633,(R Z5842 u114 114)⟩⟩,⟨⟨⟨Z268,(R Z6748 u68 68),Z268,Z268⟩,(R u71 Z1163 71),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z4191 u86 86) u90 90)⟩,⟨⟨Z460,(R (R Z7130 u28 28) u99 99),Z460,Z460⟩,Z1560,(R u57 Z3029 57),(R Z4862 u114 114)⟩,⟨⟨Z652,(R (R Z7592 u28 28) u104 104),Z652,Z652⟩,(R u7 Z1984 7),Z3412,(R Z5363 u90 90)⟩,⟨(R u1 Z825 1),(R (R Z2320 u46 46) u61 61),Z3708,(R (R Z6010 u68 68) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z6250,(R u1 Z14 1),(R u1 Z14 1)⟩,Z935,Z2407,Z3789⟩,⟨⟨(R u71 Z328 71),(R (R (R Z6841 u28 28) u68 68) u99 99),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1251 57),(R u126 Z2806 126),Z4338⟩,⟨⟨Z509,(R Z7220 u99 99),Z509,Z509⟩,(R u65 Z1703 65),(R (R Z3232 u61 61) u64 64),(R (R Z5198 u86 86) u90 90)⟩,⟨(R u7 Z714 7),(R u57 Z2095 57),Z3488,(R (R Z5602 u96 96) u114 114)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6398,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1023,Z2441,Z3863⟩,⟨⟨(R u71 Z362 71),Z6895,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1373,(R (R Z2873 u115 115) u120 120),(R Z4570 u115 115)⟩,⟨⟨Z557,(R Z7284 u104 104),Z557,Z557⟩,Z1888,(R u126 Z3293 126),(R (R Z5240 u86 86) u96 96)⟩,⟨Z758,(R (R Z2160 u44 44) u58 58),Z3560,(R (R Z5776 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6534 u28 28),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1132 7),(R u108 Z2499 108),(R Z3986 u90 90)⟩,⟨⟨(R u65 Z428 65),Z7038,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R (R u93 Z1496 93) u94 94) u125 125),(R u121 Z2956 121),(R Z4783 u86 86)⟩,⟨⟨Z599,Z7441,Z599,Z599⟩,Z1924,Z3357,(R Z5319 u90 90)⟩,⟨Z797,(R u108 (R u100 Z2270 100) 108),Z3647,(R Z5962 u68 68)⟩⟩,⟨⟨⟨Z291,(R (R Z6754 u28 28) u68 68),Z291,Z291⟩,(R u71 Z1171 71),(R Z2634 u52 52),(R (R Z4261 u90 90) u96 96)⟩,⟨⟨Z466,Z7175,Z466,Z466⟩,Z1578,(R u121 Z3056 121),(R (R Z4891 u114 114) u120 120)⟩,⟨⟨Z663,(R (R Z7613 u99 99) u104 104),Z663,Z663⟩,(R u7 Z1992 7),Z3422,(R Z5372 u90 90)⟩,⟨(R u65 Z847 65),(R Z2345 u125 125),Z3719,Z6046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6306,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u84 Z948 84),Z2414,Z3824⟩,⟨⟨(R u71 Z332 71),(R Z6882 u68 68),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 Z1277 121),Z2827,(R Z4434 u96 96)⟩,⟨⟨Z519,(R Z7241 u99 99),Z519,Z519⟩,Z1729,Z3245,(R (R (R Z5202 u86 86) u90 90) u114 114)⟩,⟨(R u7 Z722 7),(R u121 Z2115 121),Z3501,(R Z5609 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6426,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u93 Z1064 93),Z2450,Z3875⟩,⟨⟨Z387,Z6903,Z387,Z387⟩,Z1388,Z2888,(R Z4614 u124 124)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z7398,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1897,Z3319,(R (R (R Z5244 u86 86) u96 96) u120 120)⟩,⟨Z771,Z2189,Z3579,(R Z5800 u124 124)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z6550 u28 28) u104 104),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u7 Z1141 7),(R u57 Z2518 57),(R Z4030 u115 115)⟩,⟨⟨Z440,(R Z7046 u99 99),Z440,Z440⟩,(R u62 (R u30 Z1513 30) 62),(R u121 Z2963 121),(R (R Z4796 u90 90) u120 120)⟩,⟨⟨(R Z625 u29 29),(R Z7471 u99 99),(R Z625 u29 29),(R Z625 u29 29)⟩,Z1937,Z3375,(R (R Z5344 u90 90) u96 96)⟩,⟨(R Z808 u96 96),(R u108 (R u100 Z2279 100) 108),Z3663,(R Z5978 u68 68)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z6764 u68 68),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1182,(R (R Z2740 u54 54) u61 61),(R Z4278 u90 90)⟩,⟨⟨Z479,(R Z7183 u104 104),Z479,Z479⟩,(R u93 Z1592 93),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z4927 u86 86)⟩,⟨⟨Z679,(R (R Z7713 u99 99) u104 104),Z679,Z679⟩,(R u71 Z2018 71),Z3428,(R Z5382 u90 90)⟩,⟨Z859,(R u126 Z2382 126),Z3753,Z6114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6354,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z1001 84),Z2429,Z3833⟩,⟨⟨(R u7 Z337 7),Z6887,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1312 u28 28) u58 58),Z2837,(R (R Z4449 u96 96) u115 115)⟩,⟨⟨Z541,(R (R Z7252 u28 28) u104 104),Z541,Z541⟩,Z1782,Z3255,(R (R (R Z5206 u86 86) u90 90) u124 124)⟩,⟨(R u71 Z736 71),(R u121 Z2123 121),Z3517,(R Z5617 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6450,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u30 Z1078 30),Z2454,Z3883⟩,⟨⟨(R u1 Z398 1),(R Z6909 u98 98),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1392,(R u57 Z2945 57),(R Z4734 u86 86)⟩,⟨⟨Z578,(R Z7413 u28 28),Z578,Z578⟩,Z1903,Z3335,(R Z5268 u86 86)⟩,⟨Z777,Z2209,Z3611,(R Z5817 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6735 u68 68),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u7 Z1148 7),(R u121 Z2550 121),Z4062⟩,⟨⟨Z453,(R Z7075 u99 99),Z453,Z453⟩,(R u62 (R u30 Z1519 30) 62),(R u57 Z3019 57),(R Z4829 u96 96)⟩,⟨⟨(R u93 Z635 93),(R Z7588 u28 28),(R u93 Z635 93),(R u93 Z635 93)⟩,(R Z1974 u104 104),Z3385,(R (R Z5348 u90 90) u96 96)⟩,⟨(R u1 Z814 1),Z2295,Z3691,(R Z5994 u68 68)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z6785 u68 68) u98 98),(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1203 u20 20),Z2755,(R (R Z4294 u90 90) u115 115)⟩,⟨⟨(R Z489 u90 90),(R Z7194 u98 98),(R Z489 u90 90),(R Z489 u90 90)⟩,(R Z1604 u96 96),(R u126 Z3200 126),(R (R Z4949 u90 90) u120 120)⟩,⟨Z693,Z2050,Z3443,(R Z5396 u90 90)⟩,⟨Z882,(R u126 Z2391 126),Z3760,Z6178⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17526 ok17526)
